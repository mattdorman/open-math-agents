import MutationGeometry

/-! # Real-plane meaning of the stationary chain exclusions

Along increasing abscissae the four triple signs change at most once.
A positive and a negative chain with shared endpoints enclose a convex
polygon. These facts justify the local orientation and polygon exclusions
in an ordered stationary-completion calculation. The four-point determinant
identities are the ones in the deformation reduction
Erdos107.erdos_107.R1.H1.R3. The induction on the index span follows
EdgeChainChart.turns_iff_consecutive.
-/

namespace E107StationaryChains
open E107MutationSaturation

abbrev Word (n : Nat) := Fin n → Fin n → Fin n → Bool

noncomputable def word {n} (p : Fin n → Point) : Word n :=
  fun i j k => decide (0 < orient (p i) (p j) (p k))

def Packet {n} (w : Word n) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    let A := w a b c
    let B := w a b d
    let C := w a c d
    let D := w b c d
    (A=C → A=B) ∧ (A=D → A=B) ∧ (A=D → A=C) ∧ (B=D → B=C)

private theorem between {u v w a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (eq : c*v=a*u+b*w) :
    decide (0 < u)=decide (0 < w) → decide (0 < u)=decide (0 < v) := by
  by_cases h : 0 < u
  · intro agree
    have hw : 0 < w := of_decide_eq_true ((decide_eq_true h).symm ▸ agree.symm)
    have hv : 0 < v := by
      by_contra! no
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le no, mul_pos ha h,mul_pos hb hw]
    simp [h,hv]
  · intro agree
    have hw : ¬0 < w := by
      intro yes
      simp [h,yes] at agree
    have hv : ¬0 < v := by
      intro pos
      linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt h),mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hw),mul_pos hc pos]
    simp [h,hv]

theorem packet {n} (p : Fin n → Point) (hx : StrictMono fun i => (p i).1) : Packet (word p) := by
  intro a b c d ab bc cd
  have x1 := hx ab
  have x2 := hx bc
  have x3 := hx cd
  dsimp only [word]
  refine ⟨between (a:=(p d).1-(p a).1) (b:=(p b).1-(p a).1) (c:=(p c).1-(p a).1) (by linarith) (by linarith) (by linarith) ?_,
    between (a:=(p d).1-(p b).1) (b:=(p b).1-(p a).1) (c:=(p c).1-(p b).1) (by linarith) (by linarith) (by linarith) ?_,
    between (a:=(p d).1-(p c).1) (b:=(p c).1-(p a).1) (c:=(p c).1-(p b).1) (by linarith) (by linarith) (by linarith) ?_,
    between (a:=(p d).1-(p c).1) (b:=(p d).1-(p a).1) (c:=(p d).1-(p b).1) (by linarith) (by linarith) (by linarith) ?_⟩
  all_goals unfold orient; ring

def Consecutive {m n} (w : Word n) (color : Bool) (f : Fin m → Fin n) : Prop :=
  ∀ i j k, j.val=i.val+1 → k.val=j.val+1 → w (f i) (f j) (f k)=color

def Homogeneous {m n} (w : Word n) (color : Bool) (f : Fin m → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → w (f i) (f j) (f k)=color

theorem all_turns {m n} {w : Word n} {color : Bool} (law : Packet w) {f : Fin m → Fin n}
    (inc : StrictMono f) (steps : Consecutive w color f) : Homogeneous w color f := by
  intro i j k ij jk
  suffices ∀ b : Nat, ∀ i j k : Fin m, k.val-i.val=b → i < j → j < k → w (f i) (f j) (f k)=color by
    exact this _ i j k rfl ij jk
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro i j k span ij jk
    have iv : i.val < j.val := ij
    have jv : j.val < k.val := jk
    by_cases next : j.val=i.val+1
    · by_cases last : k.val=j.val+1
      · exact steps _ _ _ next last
      · let u : Fin m := ⟨j.val+1,by omega⟩
        have ju : j < u := show j.val < j.val+1 by omega
        have uk : u < k := show j.val+1 < k.val by omega
        have x := ih (u.val-i.val) (by dsimp [u];omega) i j u rfl ij ju
        have y := ih (k.val-j.val) (by omega) j u k rfl ju uk
        exact ((law _ _ _ _ (inc ij) (inc ju) (inc uk)).2.1 (x.trans y.symm)).symm.trans x
    · let u : Fin m := ⟨i.val+1,by omega⟩
      have iu : i < u := show i.val < i.val+1 by omega
      have uj : u < j := show i.val+1 < j.val by omega
      have x := ih (j.val-i.val) (by omega) i u j rfl iu uj
      have y := ih (k.val-u.val) (by dsimp [u];omega) u j k rfl uj jk
      exact ((law _ _ _ _ (inc iu) (inc uj) (inc jk)).2.2.1 (x.trans y.symm)).symm.trans x

abbrev Positive {m} (p : Fin m → Point) := ∀ i j k, i < j → j < k → 0 < orient (p i) (p j) (p k)
abbrev Negative {m} (p : Fin m → Point) := ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) < 0

private theorem cycle (x y z : Point) : orient x y z=orient y z x := by unfold orient; ring
private theorem flip (x y z : Point) : orient x y z = -orient z y x := by unfold orient; ring

/-- A point above the endpoint chord lies above every lower-chain secant,
provided its abscissa lies between the endpoints. Multiplying by −1 gives
the upper-chain version. -/
private theorem past_secant {s : ℝ} {a c u v z : Point} (ac:a.1 < c.1) (uv:u.1 < v.1)
    (lo : a.1 ≤ z.1) (hi : z.1 ≤ c.1) (oldA : 0 ≤ s*orient u v a) (oldC : 0 ≤ s*orient u v c)
    (side : 0 < s*orient a c z) : 0 < s*orient u v z := by
  have eq : (c.1-a.1)*(s*orient u v z) =
      (c.1-z.1)*(s*orient u v a) + (z.1-a.1)*(s*orient u v c) + (v.1-u.1)*(s*orient a c z) := by
    unfold orient
    ring
  apply (mul_pos_iff_of_pos_left (sub_pos.mpr ac)).mp
  rw [eq]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hi) oldA) (mul_nonneg (sub_nonneg.mpr lo) oldC))
    (mul_pos (sub_pos.mpr uv) side)

private theorem end_signs {m} {w : Fin (m+1) → Point} {s : ℝ}
    (turn : ∀ i j k, i < j → j < k → 0 < s*orient (w i) (w j) (w k))
    (i j : Fin (m+1)) (lt : i < j) :
    0 ≤ s*orient (w i) (w j) (w 0) ∧ 0 ≤ s*orient (w i) (w j) (w (Fin.last m)) := by
  constructor
  · by_cases eq : i=0
    · rw [eq]; simp [orient]
    · rw [←cycle (w 0) (w i) (w j)]
      exact (turn _ _ _ (Fin.pos_iff_ne_zero.mpr eq) lt).le
  · rcases (Fin.le_last j).eq_or_lt with eq|last
    · rw [eq]; simp [orient,mul_comm]
    · exact (turn _ _ _ lt last).le

private def strictInterior {m} (k : Fin m) : Fin (m+2) := k.succ.castSucc
private theorem inside_left {m} (k : Fin m) : 0 < strictInterior k := by simp [strictInterior,Fin.lt_def]
private theorem inside_right {m} (k : Fin m) : strictInterior k < Fin.last (m+1) := by
  change k.val+1 < m+1
  omega

private theorem opposite_mixed {u v} {f : Fin (u+2) → Point} {g : Fin (v+2) → Point} {s : ℝ}
    (fx : StrictMono fun i => (f i).1) (gx : StrictMono fun i => (g i).1)
    (left : f 0 = g 0) (right : f (Fin.last (u+1)) = g (Fin.last (v+1)))
    (fturn : ∀ i j k, i < j → j < k → 0 < s*orient (f i) (f j) (f k))
    (gturn : ∀ i j k, i < j → j < k → s*orient (g i) (g j) (g k) < 0)
    (i j : Fin (u+2)) (k : Fin v) (ij : i < j) :
    0 < s*orient (f i) (f j) (g (strictInterior k)) := by
  obtain ⟨oldA,oldC⟩ := end_signs fturn i j ij
  have mid := gturn 0 (strictInterior k) (Fin.last (v+1)) (inside_left k) (inside_right k)
  have swap : orient (g 0) (g (Fin.last (v+1))) (g (strictInterior k)) =
    -orient (g 0) (g (strictInterior k)) (g (Fin.last (v+1))) := by unfold orient; ring
  have side : 0 < s*orient (f 0) (f (Fin.last (u+1))) (g (strictInterior k)) := by
    rw [left,right,swap,mul_neg]
    exact neg_pos.mpr mid
  apply past_secant (a:=f 0) (c:=f (Fin.last (u+1))) (z:=g (strictInterior k)) _ (fx ij) _ _ oldA oldC side
  · exact fx (show (0:Fin (u+2)) < Fin.last (u+1) by simp [Fin.lt_def])
  · rw [left]; exact (gx (inside_left k)).le
  · rw [right]; exact (gx (inside_right k)).le

private def joined {m n} {α : Type*} (lower : Fin m → α) (upper : Fin n → α) : Fin (m+n) → α :=
  Fin.addCases lower (fun k => upper k.rev)

private theorem joined_positive {m n} {lower : Fin m → Point} {upper : Fin n → Point}
    (pos : Positive lower) (neg : Negative upper)
    (lowerPair : ∀ i j k, i < j → 0 < orient (lower i) (lower j) (upper k))
    (upperPair : ∀ i j k, j < k → orient (lower i) (upper j) (upper k) < 0) :
    Positive (joined lower upper) := by
  intro i j k
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases
  all_goals simp only [joined,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left i j k => exact pos _ _ _ (ij) (jk)
  case left.left.right i j k => exact lowerPair _ _ _ (ij)
  case left.right.right i j k =>
    have rev : k.rev < j.rev := Fin.rev_lt_rev.mpr (Nat.lt_of_add_lt_add_left (show m+j.val < m+k.val from jk))
    have signed := upperPair i k.rev j.rev rev
    have eq : orient (lower i) (upper j.rev) (upper k.rev) =
      -orient (lower i) (upper k.rev) (upper j.rev) := by unfold orient; ring
    rw [eq]
    exact neg_pos.mpr signed
  case right.right.right i j k =>
    have hji : j.rev < i.rev := Fin.rev_lt_rev.mpr (Nat.lt_of_add_lt_add_left (show m+i.val < m+j.val from ij))
    have hkj : k.rev < j.rev := Fin.rev_lt_rev.mpr (Nat.lt_of_add_lt_add_left (show m+j.val < m+k.val from jk))
    rw [flip]
    exact neg_pos.mpr (neg _ _ _ hkj hji)
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk; omega


/-- A heptagon is given by seven labels in ordinary real convex position. -/
def HasSeven {n} (p : Fin n → Point) := ∃ f : Fin 7 → Fin n, ConvexIndependent ℝ (p ∘ f)

private theorem homogeneous_true {m n} {p : Fin n → Point} {f : Fin m → Fin n}
    (h : Homogeneous (word p) true f) : Positive (p ∘ f) := by
  intro i j k ij jk
  exact of_decide_eq_true (h _ _ _ ij jk)

private theorem homogeneous_false {m n} {p : Fin n → Point} {f : Fin m → Fin n}
    (nz : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0) (inc : StrictMono f)
    (h : Homogeneous (word p) false f) : Negative (p ∘ f) := by
  intro i j k ij jk
  have nonpos : ¬0 < orient (p (f i)) (p (f j)) (p (f k)) := of_decide_eq_false (h _ _ _ ij jk)
  exact lt_of_le_of_ne (le_of_not_gt nonpos) (nz _ _ _ (inc ij) (inc jk))

theorem seven_from_chain {n} {p : Fin n → Point} (hx : StrictMono fun i => (p i).1)
    (nz : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (color : Bool) (f : Fin 7 → Fin n) (inc : StrictMono f) (steps : Consecutive (word p) color f) :
    HasSeven p := by
  have h := all_turns (packet p hx) inc steps
  cases color
  · have cap := homogeneous_false nz inc h
    refine ⟨f ∘ Fin.rev,E107MutationSaturation.convex_of_order ?_⟩
    intro i j k ij jk
    change 0 < orient (p (f i.rev)) (p (f j.rev)) (p (f k.rev))
    rw [flip]
    exact neg_pos.mpr (cap _ _ _ (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij))
  · exact ⟨f,E107MutationSaturation.convex_of_order (homogeneous_true h)⟩

/-- The cap and the cup may have any of the four possible length pairs
with sum nine. Their interior labels need not be disjoint in the hypotheses. -/
theorem seven_from_shared_ends {n u v} {p : Fin n → Point} (hx : StrictMono fun i => (p i).1)
    (nz : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (f : Fin (u+2) → Fin n) (g : Fin (v+2) → Fin n) (incF : StrictMono f) (incG : StrictMono g)
    (cup : Consecutive (word p) true f) (cap : Consecutive (word p) false g)
    (first : f 0 = g 0) (last : f (Fin.last (u+1)) = g (Fin.last (v+1))) (size : (u+2)+v = 7) :
    HasSeven p := by
  let F := p ∘ f
  let G := p ∘ g
  have hxF : StrictMono fun i => (F i).1 := hx.comp incF
  have hxG : StrictMono fun i => (G i).1 := hx.comp incG
  have positive : Positive F := homogeneous_true (all_turns (packet p hx) incF cup)
  have negative : Negative G := homogeneous_false nz incG (all_turns (packet p hx) incG cap)
  have eq0 : F 0 = G 0 := congrArg p first
  have eq1 : F (Fin.last (u+1)) = G (Fin.last (v+1)) := congrArg p last
  let mid := fun i : Fin v => G (strictInterior i)
  have inside {i j : Fin v} (ij:i < j) : strictInterior i < strictInterior j := by
    change i.val+1 < j.val+1
    omega
  have midneg : Negative mid := fun _ _ _ ij jk => negative _ _ _ (inside ij) (inside jk)
  have lowerPair (i j : Fin (u+2)) (k : Fin v) (ij:i < j) :
      0 < orient (F i) (F j) (mid k) := by
    have h := opposite_mixed (s:=1) hxF hxG eq0 eq1
      (fun i j k ij jk => by simpa only [one_mul] using positive i j k ij jk)
      (fun i j k ij jk => by simpa only [one_mul] using negative i j k ij jk) i j k ij
    simpa only [one_mul] using h
  have upperPair (i : Fin (u+2)) (j k : Fin v) (jk:j < k) :
      orient (F i) (mid j) (mid k) < 0 := by
    by_cases left : i=0
    · subst i; rw [eq0]
      exact negative _ _ _ (inside_left j) (inside jk)
    by_cases right : i=Fin.last (u+1)
    · rw [right,eq1,cycle]
      exact negative _ _ _ (inside jk) (inside_right k)
    have ip : i.val ≠ 0 := fun e => left (Fin.ext e)
    have il : i.val ≠ u+1 := fun e => right (Fin.ext e)
    let x : Fin u := ⟨i.val-1,by omega⟩
    have ix : strictInterior x=i := Fin.ext (show i.val-1+1=i.val by omega)
    have h := opposite_mixed (s:=(-1)) hxG hxF eq0.symm eq1.symm
      (fun i j k ij jk => by simpa only [neg_one_mul,neg_pos] using negative i j k ij jk)
      (fun i j k ij jk => by simpa only [neg_one_mul,neg_lt_zero] using positive i j k ij jk)
      (strictInterior j) (strictInterior k) x (inside jk)
    rw [ix,neg_one_mul,neg_pos] at h
    rw [cycle]
    exact h
  have turns := joined_positive positive midneg lowerPair upperPair
  let indices := joined f (fun j : Fin v => g (strictInterior j))
  have applies (i : Fin ((u+2)+v)) : p (indices i) = joined F mid i := by
    induction i using Fin.addCases <;> simp only [indices,joined,Fin.addCases_left,Fin.addCases_right] <;> rfl
  let select := fun i : Fin 7 => indices (Fin.cast size.symm i)
  refine ⟨select,E107MutationSaturation.convex_of_order ?_⟩
  intro i j k ij jk
  change 0 < orient (p (indices (Fin.cast size.symm i))) (p (indices (Fin.cast size.symm j)))
    (p (indices (Fin.cast size.symm k)))
  rw [applies,applies,applies]
  exact turns _ _ _ ij jk

/-- The reachability atoms retain the initial vertex and the last pair.
The integer k counts the vertices beyond the initial three. -/
def Reach {n} (w : Word n) (s : Bool) (k : Nat) (a b c : Fin n) : Prop :=
  ∃ f : Fin (k+3) → Fin n, StrictMono f ∧ f 0 = a ∧ f (Fin.last (k+1)).castSucc = b ∧
    f (Fin.last (k+2)) = c ∧ Consecutive w s f

theorem reach_three {n} {w : Word n} {s : Bool} {a b c : Fin n} (ab : a < b) (bc : b < c) :
    Reach w s 0 a b c ↔ w a b c = s := by
  constructor
  · rintro ⟨f,_,ha,hb,hc,h⟩
    exact ha ▸ hb ▸ hc ▸ h 0 1 2 rfl rfl
  · intro t
    let f : Fin 3 → Fin n := ![a,b,c]
    have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> first | exact ab | exact bc)
    refine ⟨f,inc,rfl,rfl,rfl,?_⟩
    intro i j k ij jk
    have ei : i=0 := Fin.ext (by change i.val=0; omega)
    have ej : j=1 := Fin.ext (by change j.val=1;omega)
    have ek : k=2 := Fin.ext (by change k.val=2;omega)
    subst i; subst j; subst k
    exact t

theorem extend_reach {n k} {w : Word n} {s : Bool} {a b c d : Fin n}
    (path : Reach w s k a b c) (cd : c < d) (next : w b c d = s) :
    Reach w s (k+1) a c d := by
  obtain ⟨f,hf,ha,hb,hc,steps⟩ := path
  let g : Fin (k+4) → Fin n := Fin.snoc f d
  have inc : StrictMono g := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [g,hc] using cd
    | cast j =>
      simpa only [g,Fin.succ_castSucc,Fin.snoc_castSucc] using hf (Fin.castSucc_lt_succ (i:=j)))
  refine ⟨g,inc,by simpa only [g,Fin.snoc_apply_zero] using ha,
    by simpa only [g,Fin.snoc_castSucc] using hc,Fin.snoc_last ..,?_⟩
  intro i j l ij jl
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> cases l using Fin.lastCases
  all_goals simp only [g,Fin.val_last,Fin.val_castSucc,Fin.snoc_castSucc,Fin.snoc_last] at *
  all_goals try exact False.elim (by omega)
  all_goals try exact steps _ _ _ ij jl
  rename_i i j
  have ei : i=(Fin.last (k+1)).castSucc := Fin.ext (by simp only [Fin.val_castSucc,Fin.val_last];omega)
  have ej : j=Fin.last (k+2) := Fin.ext (by simp only [Fin.val_last];omega)
  rw [ei,ej,hb,hc]
  exact next

/-- Semantics of all chain and bound clauses in the stationary formula.
The orientation of a sorted triple is itself the length-three chain atom. -/
structure ChainModel {n} (w : Word n) where
  chain : Bool → Nat → Fin n → Fin n → Fin n → Prop
  peak : Bool → Nat → Fin n → Fin n → Prop
  initial : ∀ s a b c, a < b → b < c → (chain s 0 a b c ↔ w a b c=s)
  extend : ∀ s k a b c d, k < 3 → c < d → chain s k a b c → w b c d=s → chain s (k+1) a c d
  noSeven : ∀ s a b c d, c < d → chain s 3 a b c → w b c d≠s
  record : ∀ s k a b c, chain s k a b c → peak s k a c
  mixed : ∀ u v a c, u+v=3 → ¬(peak true u a c ∧ peak false v a c)

theorem model_of_avoidance {n} (p : Fin n → Point) (hx : StrictMono fun i => (p i).1)
    (nz : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (avoid : ¬HasSeven p) : Nonempty (ChainModel (word p)) := by
  refine ⟨⟨Reach (word p),fun s k a c => ∃ b, Reach (word p) s k a b c,
    fun _ _ _ _ => reach_three, fun _ _ _ _ _ _ _ => fun cd h t => extend_reach h cd t,?_,
    fun _ _ _ b _ h => ⟨b,h⟩,?_⟩⟩
  · intro s a b c d cd h t
    obtain ⟨f,inc,_,_,_,steps⟩ := extend_reach h cd t
    exact avoid (seven_from_chain hx nz s f inc steps)
  · rintro u v a c total ⟨⟨b,f,incF,firstF,_,lastF,cup⟩,⟨d,g,incG,firstG,_,lastG,cap⟩⟩
    exact avoid (seven_from_shared_ends hx nz f g incF incG cup cap (firstF.trans firstG.symm)
      (lastF.trans lastG.symm) (by omega))

/-- A Boolean refutation on a specified ordered seed family rules out every
real general-position drawing meeting those same hypotheses. -/
theorem of_no_model {n} (seedCondition : Word n → Prop)
    (refutation : ∀ w, seedCondition w → Packet w → ¬Nonempty (ChainModel w))
    (p : Fin n → Point) (hx : StrictMono fun i => (p i).1)
    (nz : ∀ i j k, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (seed : seedCondition (word p)) : HasSeven p := by
  by_contra no
  exact refutation (word p) seed (packet p hx) (model_of_avoidance p hx nz no)

/-- A finite lexicographic ordering of two real coordinates can be made
strict in a single projection by an arbitrarily small positive tilt. -/
theorem lexicographic_tilt {n} (x y : Fin n → ℝ)
    (order : ∀ i j, i < j → x i < x j ∨ (x i=x j ∧ y i < y j)) :
    ∃ ε : ℝ, 0<ε ∧ StrictMono (fun i => x i + ε*y i) := by
  classical
  let bound (q : Fin n × Fin n) := if x q.1 < x q.2 ∧ y q.2 < y q.1
    then (x q.2-x q.1)/(y q.1-y q.2) else 1
  have positive (q) : 0 < bound q := by
    dsimp only [bound]
    split
    · rename_i h
      exact div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    · exact zero_lt_one
  let values := insert 1 (Finset.univ.image bound)
  have nonempty : values.Nonempty := ⟨1,by simp [values]⟩
  let m := values.min' nonempty
  have mp : 0 < m := by
    have inside := values.min'_mem nonempty
    rcases Finset.mem_insert.mp inside with one|other
    · change 0 < values.min' nonempty
      rw [one]; exact zero_lt_one
    · obtain ⟨q,_,eq⟩ := Finset.mem_image.mp other
      change 0 < values.min' nonempty
      rw [←eq]
      exact positive q
  refine ⟨m/2,by linarith,?_⟩
  intro i j ij
  rcases order i j ij with diff|⟨eq,yl⟩
  · by_cases comp : y j < y i
    · have boundHere : m ≤ bound (i,j) := values.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem bound (Finset.mem_univ _)))
      simp only [bound,diff,comp,and_self,if_true] at boundHere
      have h : m/2 < (x j-x i)/(y i-y j) := by linarith
      have limit := (lt_div_iff₀ (sub_pos.mpr comp)).mp h
      linarith
    · exact add_lt_add_of_lt_of_le diff (mul_le_mul_of_nonneg_left (le_of_not_gt comp) (by linarith))
  · change x i + m/2*y i < x j + m/2*y j
    rw [eq]
    linarith [mul_lt_mul_of_pos_left yl (show 0 < m/2 by linarith)]

private def shear (t : ℝ) : Point →ₗ[ℝ] Point where
  toFun p := (p.1+t*p.2,p.2)
  map_add' p q := Prod.ext (by dsimp; ring) rfl
  map_smul' s p := Prod.ext (by dsimp; ring) rfl

private theorem shear_turn (t : ℝ) (a b c : Point) :
    orient (shear t a) (shear t b) (shear t c) = orient a b c := by unfold orient; dsimp [shear]; ring

/-- Equal first coordinates, including the tied anchors, may be ordered by
a fixed multiple of the second coordinate. The shear preserves every turn. -/
theorem of_no_model_lex {n} (condition : Word n → Prop)
    (exclusion : ∀ w, condition w → Packet w → ¬Nonempty (ChainModel w))
    (p : Fin n → Point) (d : ℝ)
    (order : ∀ i j, i<j → (p i).1 < (p j).1 ∨ ((p i).1=(p j).1 ∧ d*(p i).2 < d*(p j).2))
    (nz : ∀ i j k, i<j → j<k → orient (p i) (p j) (p k) ≠ 0)
    (seed : condition (word p)) : HasSeven p := by
  obtain ⟨ε,_,inc⟩ := lexicographic_tilt (fun i => (p i).1) (fun i => d*(p i).2) order
  let L := shear (ε*d)
  have mono : StrictMono (fun i => (L (p i)).1) := by
    simpa only [L,shear,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc] using inc
  have same : word (L ∘ p) = word p := by
    funext i j k
    simp only [word,Function.comp_apply,L,shear_turn]
  obtain ⟨f,ind⟩ := of_no_model condition exclusion (L ∘ p) mono
    (fun i j k ij jk => by simpa only [Function.comp_apply,L,shear_turn] using nz i j k ij jk)
    (same ▸ seed)
  refine ⟨f,?_⟩
  intro S i inside
  apply ind S i
  have images : ((⇑L ∘ p) ∘ f) '' S = L '' ((p ∘ f) '' S) := by rw [Set.image_image]; rfl
  rw [images,←L.image_convexHull]
  exact Set.mem_image_of_mem _ inside

#print axioms packet
#print axioms all_turns
#print axioms seven_from_shared_ends
#print axioms model_of_avoidance
#print axioms of_no_model
#print axioms of_no_model_lex
end E107StationaryChains
