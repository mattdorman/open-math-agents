import StationaryInsertionSource

/-! # Closing a finite list of stationary triangle signs under the planar identities

Four signed areas give one linear identity. Six areas about one center give
the three-term determinant identity. Each rule infers a single strict
orientation from three or five other strict orientations.
-/
open private E107JointInsertion.normalize_sign from JointInsertionRules

namespace E107SeedTurnClosure
open E107ZeroCrossing (Label FixedRows)
open E107MutationSaturation (Point Signed orient)
open E107JointInsertion (Literal Rule demands normalize turn)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)

abbrev Lit := Literal 33

/-- Injective coding of the signed triple, with all three labels retained. -/
def key (l : Lit) := 2 * (l.1.1.val + 33 * (l.1.2.1.val + 33 * l.1.2.2.val)) + l.2.toNat

private theorem key_injective : Function.Injective key := by
  rintro ⟨⟨i,j,k⟩,p⟩ ⟨⟨a,b,c⟩,q⟩ eq
  have hi:=i.isLt;have hj:=j.isLt;have ha:=a.isLt;have hb:=b.isLt
  cases p <;> cases q <;> dsimp [key,Bool.toNat] at eq <;>
    simp only [Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
      and_false,and_true] <;>
    omega

def stamp (l : Lit) : ℕ := 1 <<< key (normalize l)
def literalMask (ls : List Lit) : ℕ := ls.foldr (fun l m => stamp l ||| m) 0
def demandsMask (rs : List (Rule 33)) : ℕ := rs.foldr (fun r m => literalMask (demands 20 r) ||| m) 0

def Sound (p : Label → Point) (m : ℕ) : Prop :=
  ∀ l : Lit, m.testBit (key l)=true → Signed l.2 (turn p l.1)

private theorem stamp_sound {p : Label → Point} {l : Lit} (hl : Signed l.2 (turn p l.1)) :
    Sound p (stamp l) := by
  intro t h
  have eq : key (normalize l) = key t := by
    simp [stamp,Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    omega
  rw [←key_injective eq]
  exact (E107JointInsertion.normalize_sign p l).mpr hl

private theorem merge {p : Label → Point} {m n : ℕ} (a : Sound p m) (b : Sound p n) :
    Sound p (m ||| n) := by
  intro l hl
  rcases Bool.or_eq_true_iff.mp (Nat.testBit_or .. ▸ hl) with hx|hx
  · exact a _ hx
  · exact b _ hx

private theorem list_sound {p : Label → Point} (ls : List Lit)
    (given : ∀ l∈ls, Signed l.2 (turn p l.1)) : Sound p (literalMask ls) := by
  induction ls with
  | nil => intro l nope; simp [literalMask] at nope
  | cons l rest ih =>
    exact merge (stamp_sound (given l (by simp))) (ih (fun t ht => given t (.tail _ ht)))

theorem demands_sound {p : Label → Point} (rs : List (Rule 33)) (given : FixedRows rs p) :
    Sound p (demandsMask rs) := by
  induction rs with
  | nil => intro l nope; simp [demandsMask] at nope
  | cons r rest ih =>
    exact merge (list_sound _ (given r (by simp))) (ih (fun q hq => given q (.tail _ hq)))

inductive Step where
  | affine (a b c d : Label) (sign : Bool)
  | radial (o a b c d : Label) (s t x y z w : Bool)
  deriving Lean.ToExpr

def target : Step → Lit
  | .affine a b c _ s => ((a,b,c),s)
  | .radial o a b _ _ s _ _ _ _ _ => ((o,a,b),s)

def needs : Step → List Lit
  | .affine a b c d s => [((a,b,d),s),((a,c,d),!s),((b,c,d),s)]
  | .radial o a b c d _ t x y z w => [((o,c,d),t),((o,a,c),x),((o,b,d),y),((o,a,d),z),((o,b,c),w)]

def valid : Step → Bool
  | .affine .. => true
  | .radial _ _ _ _ _ s t x y z w => ((s==t)==(x==y)) && ((s==t)!= (z==w))

private theorem signed_mul {a b : Bool} {x y : ℝ} (h : Signed a x) (k : Signed b y) :
    Signed (a == b) (x*y) := by
  cases a <;> cases b <;> first | exact mul_pos h k | exact mul_neg_of_pos_of_neg h k |
    exact mul_neg_of_neg_of_pos h k | exact mul_pos_of_neg_of_neg h k

private theorem signed_left {s t : Bool} {x y : ℝ} (h : Signed (s==t) (x*y)) (hy : Signed t y) :
    Signed s x := by
  cases s <;> cases t <;> simp_all [Signed,mul_pos_iff,mul_neg_iff] <;> rcases h with h|h <;> first | exact h | linarith [h.1,h.2]

private theorem step_sound (p : Label → Point) (r : Step) (ok : valid r=true)
    (hs : ∀ l ∈ needs r, Signed l.2 (turn p l.1)) : Signed (target r).2 (turn p (target r).1) := by
  let D (a b c : Label) := orient (p a) (p b) (p c)
  cases r with
  | affine a b c d s =>
    have e1 : Signed s (D a b d) := hs ((a,b,d),s) (by simp [needs])
    have e2 : Signed (!s) (D a c d) := hs ((a,c,d),!s) (by simp [needs])
    have e3 : Signed s (D b c d) := hs ((b,c,d),s) (by simp [needs])
    have identity : D a b c = D a b d - D a c d + D b c d := by dsimp [D,orient];ring
    change Signed s (D a b c)
    rw [identity]
    cases s <;> simp_all only [Signed,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] <;> linarith
  | radial o a b c d s t x y z w =>
    have tc : Signed t (D o c d) := hs ((o,c,d),t) (by simp [needs])
    have ac : Signed x (D o a c) := hs ((o,a,c),x) (by simp [needs])
    have bd : Signed y (D o b d) := hs ((o,b,d),y) (by simp [needs])
    have ad : Signed z (D o a d) := hs ((o,a,d),z) (by simp [needs])
    have bc : Signed w (D o b c) := hs ((o,b,c),w) (by simp [needs])
    have prod := signed_mul ac bd
    have other := signed_mul ad bc
    have ident : D o a b * D o c d = D o a c * D o b d - D o a d * D o b c := by dsimp [D,orient];ring
    change Signed s (D o a b)
    apply signed_left (y:=D o c d) _ tc
    rw [ident]
    change ((s==t)==(x==y) && (s==t)!=(z==w))=true at ok
    cases et : (s==t) <;> cases ex : (x==y) <;> cases ez : (z==w) <;>
      simp [et,ex,ez,Signed] at ok prod other ⊢ <;> linarith

def seen (m : ℕ) (l : Lit) := m.testBit (key (normalize l))

def advance (m : ℕ) (r : Step) : ℕ :=
  if valid r && (needs r).all (seen m) then stamp (target r) ||| m else m

private theorem advance_sound {p : Label → Point} {m : ℕ} (h : Sound p m) (r : Step) :
    Sound p (advance m r) := by
  unfold advance
  split
  · rename_i checked
    obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp checked
    apply merge (stamp_sound (step_sound p r ok ?_)) h
    intro l hl
    exact (E107JointInsertion.normalize_sign p l).mp (h _ (List.all_eq_true.mp all l hl))
  · exact h

theorem replay {p : Label → Point} {m : ℕ} (sound : Sound p m) (steps : List Step) :
    Sound p (steps.foldl advance m) := by
  induction steps generalizing m with
  | nil => exact sound
  | cons r rs ih => exact ih (advance_sound sound r)

def liftLabel (i : Fin 19) : Label := ⟨i.val,lt_trans i.isLt (by decide)⟩

noncomputable def covers (m : ℕ) := (List.finRange 19).all fun i => (List.finRange 19).all fun j =>
  (List.finRange 19).all fun k =>
    let t := referenceTurn coords (liftLabel i) (liftLabel j) (liftLabel k)
    t == 0 || seen m ((liftLabel i,liftLabel j,liftLabel k),decide (0<t))

theorem matches_of_covers {p : Label → Point} {m : ℕ} (h : Sound p m) (all : covers m=true) :
    E107ZeroCrossingSeed.MatchesSeed p := by
  intro i j k hi hj hk nz
  have ck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all ⟨i.val,hi⟩ (List.mem_finRange _))
    ⟨j.val,hj⟩ (List.mem_finRange _)) ⟨k.val,hk⟩ (List.mem_finRange _)
  change (referenceTurn coords i j k == 0 || seen m ((i,j,k),decide (0<referenceTurn coords i j k)))=true at ck
  have used := (Bool.or_eq_true_iff.mp ck).resolve_left (fun eq => nz (eq_of_beq eq))
  have signed := (E107JointInsertion.normalize_sign p ((i,j,k),decide (0<referenceTurn coords i j k))).mp (h _ used)
  rcases lt_or_gt_of_ne nz with neg|pos
  · have realneg : (referenceTurn coords i j k : ℝ)<0 := by exact_mod_cast neg
    exact mul_pos_of_neg_of_neg realneg (by simpa [neg.not_gt,Signed,turn] using signed)
  · have realpos : (0:ℝ)<referenceTurn coords i j k := by exact_mod_cast pos
    exact mul_pos realpos (by simpa [pos,Signed,turn] using signed)

#print axioms demands_sound
#print axioms replay
#print axioms matches_of_covers
end E107SeedTurnClosure
