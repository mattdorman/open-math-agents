import MutationGeometry
import FixedSwapRegistered

/-! # Geometric soundness for simultaneous insertions

A variable gives the orientation of a sorted triple containing at least
one inserted label. It can therefore compare two inserted points in
one clause. An impossible radial sign pattern contradicts the planar
three-term determinant identity at its center. A cyclic sign pattern
exhibits the convex seven itself.
-/
namespace E107JointInsertion
open Finset EuclideanGeometry
open E107MutationSaturation (Point orient Signed convex_of_order)
open E107RegisteredInsertion (coordinates)
open scoped Classical

abbrev Triple (N : ℕ) := Fin N × Fin N × Fin N
abbrev Literal (N : ℕ) := Triple N × Bool
abbrev Seven (N : ℕ) := Fin N × Fin N × Fin N × Fin N × Fin N × Fin N × Fin N

inductive Rule (N : ℕ) where
  | radial (o a b c d : Fin N) (pattern : Nat)
  | cyclic (vertices : Seven N)
  | halfplane (a b z : Fin N)
  deriving Lean.ToExpr

def vertex {N : ℕ} (s : Seven N) : Fin 7 → Fin N :=
  ![s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2]

def radialTriples {N : ℕ} (o a b c d : Fin N) : List (Triple N) :=
  [(o,a,b),(o,c,d),(o,a,c),(o,b,d),(o,a,d),(o,b,c)]

private def cycleTriples {N : ℕ} (s : Seven N) : List (Triple N) := do
  let i ← List.finRange 7
  let j ← List.finRange 7
  let k ← List.finRange 7
  if i < j ∧ j < k then [(vertex s i,vertex s j,vertex s k)] else []

/-- The comparisons requested by a forbidden sign pattern, in their original orientation. -/
def requests {N : ℕ} : Rule N → List (Literal N)
  | .radial o a b c d pattern =>
    (radialTriples o a b c d).zipWith (fun t k => (t,pattern.testBit k)) (List.range 6)
  | .cyclic s => (cycleTriples s).map fun t => (t,true)
  | .halfplane a b z => [((a,b,z),true)]

def unknown {N : ℕ} (base : ℕ) (t : Triple N) : Bool :=
  decide (base ≤ t.1.val ∨ base ≤ t.2.1.val ∨ base ≤ t.2.2.val)

private def sortFirst {N : ℕ} (l : Literal N) : Literal N :=
  if l.1.2.1 < l.1.1 then ((l.1.2.1,l.1.1,l.1.2.2),!l.2) else l

private def sortLast {N : ℕ} (l : Literal N) : Literal N :=
  if l.1.2.2 < l.1.2.1 then ((l.1.1,l.1.2.2,l.1.2.1),!l.2) else l

/-- Sort a triple and reverse its sign on each transposition. -/
def normalize {N : ℕ} (l : Literal N) : Literal N :=
  sortFirst (sortLast (sortFirst l))

def demands {N : ℕ} (base : ℕ) (r : Rule N) : List (Literal N) :=
  (requests r).filter fun l => !unknown base l.1

def row {N : ℕ} (base : ℕ) (r : Rule N) : List (Literal N) :=
  ((requests r).filter fun l => unknown base l.1).map fun l => normalize (l.1,!l.2)

private def distinctTriple {N : ℕ} (t : Triple N) : Bool :=
  decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

private def productBit (mask i j : Nat) := mask.testBit i == mask.testBit j

private def ruleShape {N : ℕ} (base : ℕ) : Rule N → Bool
  | .radial _ _ _ _ _ mask =>
    (productBit mask 0 1 != productBit mask 2 3) && (productBit mask 0 1 == productBit mask 4 5)
  | .cyclic s => (List.finRange 7).any fun i => decide (base ≤ (vertex s i).val)
  | .halfplane a b z => unknown base (a,b,z)

def valid {N : ℕ} (base : ℕ) (r : Rule N) : Bool :=
  ((requests r).all fun l => distinctTriple l.1) && ruleShape base r

def turn {N : ℕ} (p : Fin N → Point) (t : Triple N) :=
  orient (p t.1) (p t.2.1) (p t.2.2)

def SideOK {N : ℕ} (p : Fin N → Point) : Rule N → Prop
  | .halfplane a b z => orient (p a) (p b) (p z) < 0
  | _ => True

private noncomputable def evaluation {N : ℕ} (p : Fin N → Point) (t : Triple N) : Bool :=
  decide (0 < turn p t)

private theorem signed_flip {s : Bool} {x : ℝ} : Signed (!s) (-x) ↔ Signed s x := by
  cases s <;> simp [Signed]

private theorem sort_first_sign {N : ℕ} (p : Fin N → Point) (l : Literal N) :
    Signed (sortFirst l).2 (turn p (sortFirst l).1) ↔ Signed l.2 (turn p l.1) := by
  obtain ⟨⟨a,b,c⟩,s⟩ := l
  by_cases h : b<a
  · have eq : turn p (b,a,c) = -turn p (a,b,c) := by unfold turn orient; ring
    simpa only [sortFirst, h, if_true, eq] using (signed_flip (s:=s) (x:=turn p (a,b,c)))
  · simp only [sortFirst, h, if_false]

private theorem sort_last_sign {N : ℕ} (p : Fin N → Point) (l : Literal N) :
    Signed (sortLast l).2 (turn p (sortLast l).1) ↔ Signed l.2 (turn p l.1) := by
  obtain ⟨⟨a,b,c⟩,s⟩ := l
  by_cases h : c<b
  · have eq : turn p (a,c,b) = -turn p (a,b,c) := by unfold turn orient; ring
    simpa only [sortLast, h, if_true, eq] using (signed_flip (s:=s) (x:=turn p (a,b,c)))
  · simp only [sortLast, h, if_false]

private theorem normalize_sign {N : ℕ} (p : Fin N → Point) (l : Literal N) :
    Signed (normalize l).2 (turn p (normalize l).1) ↔ Signed l.2 (turn p l.1) :=
  (sort_first_sign p _).trans ((sort_last_sign p _).trans (sort_first_sign p l))

private theorem evaluated {N : ℕ} {p : Fin N → Point} {l : Literal N}
    (h : Signed l.2 (turn p l.1)) : evaluation p l.1 = l.2 := by
  rcases l with ⟨t,b⟩
  cases b
  · exact decide_eq_false (show turn p t < 0 from h).not_gt
  · exact decide_eq_true h

private theorem opposite {b : Bool} {v : ℝ} (nz : v ≠ 0) (no : ¬Signed b v) : Signed (!b) v := by
  cases b <;> simp only [Signed,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at no ⊢
  · exact lt_of_le_of_ne (le_of_not_gt no) nz.symm
  · exact lt_of_le_of_ne (le_of_not_gt no) nz

private theorem recover {N base : ℕ} {r : Rule N} {p : Fin N → Point}
    (check : valid base r = true)
    (fixed : ∀ l ∈ demands base r, Signed l.2 (turn p l.1))
    (off : ∀ i j k, i≠j → i≠k → j≠k → (base ≤ i.val ∨ base ≤ j.val ∨ base ≤ k.val) →
      orient (p i) (p j) (p k) ≠ 0)
    (denied : ¬∃ l ∈ row base r, evaluation p l.1 = l.2) :
    ∀ l ∈ requests r, Signed l.2 (turn p l.1) := by
  intro l member
  by_cases active : unknown base l.1 = true
  · by_contra no
    have three := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).1 l member)
    have nz := off _ _ _ three.1 three.2.1 three.2.2 (of_decide_eq_true active)
    have seen := (normalize_sign p (l.1,!l.2)).mpr (opposite nz no)
    apply denied
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨member,active⟩,rfl⟩,evaluated seen⟩
  · apply fixed
    exact List.mem_filter.mpr ⟨member,by simpa using active⟩

private theorem sign_mul {a b : Bool} {x y : ℝ} (h : Signed a x) (k : Signed b y) :
    Signed (a == b) (x*y) := by
  cases a <;> cases b <;> first | exact mul_pos h k | exact mul_neg_of_pos_of_neg h k |
    exact mul_neg_of_neg_of_pos h k | exact mul_pos_of_neg_of_neg h k

private theorem radial_impossible {N base : ℕ} {p : Fin N → Point} {o a b c d : Fin N} {m : Nat}
    (shape : ruleShape base (.radial o a b c d m) = true)
    (data : ∀ l ∈ requests (.radial o a b c d m), Signed l.2 (turn p l.1)) : False := by
  let X (i j : Fin N) := orient (p o) (p i) (p j)
  have a0 : Signed (m.testBit 0) (X a b) := data ((o,a,b),m.testBit 0) (by simp [requests,radialTriples,List.range_succ])
  have a1 : Signed (m.testBit 1) (X c d) := data ((o,c,d),m.testBit 1) (by simp [requests,radialTriples,List.range_succ])
  have a2 : Signed (m.testBit 2) (X a c) := data ((o,a,c),m.testBit 2) (by simp [requests,radialTriples,List.range_succ])
  have a3 : Signed (m.testBit 3) (X b d) := data ((o,b,d),m.testBit 3) (by simp [requests,radialTriples,List.range_succ])
  have a4 : Signed (m.testBit 4) (X a d) := data ((o,a,d),m.testBit 4) (by simp [requests,radialTriples,List.range_succ])
  have a5 : Signed (m.testBit 5) (X b c) := data ((o,b,c),m.testBit 5) (by simp [requests,radialTriples,List.range_succ])
  have one : Signed (productBit m 0 1) (X a b * X c d) := sign_mul a0 a1
  have two : Signed (productBit m 2 3) (X a c * X b d) := sign_mul a2 a3
  have three : Signed (productBit m 4 5) (X a d * X b c) := sign_mul a4 a5
  have eq : X a b * X c d - X a c * X b d + X a d * X b c = 0 := by dsimp [X,orient]; ring
  change ((productBit m 0 1 != productBit m 2 3) && (productBit m 0 1 == productBit m 4 5)) = true at shape
  cases h1 : productBit m 0 1 <;> cases h2 : productBit m 2 3 <;> cases h3 : productBit m 4 5 <;>
    simp [h1,h2,h3,Signed] at shape one two three <;> linarith

/-- An empty-clause proof for these signed rows forces an actual convex
seven using at least one inserted label. The orientations internal to the
fixed seed are required only when a certificate source requests them. -/
theorem insertions_force {N : ℕ} (base : ℕ) (rules : List (Rule N)) (p : Fin N → Point)
    (checked : ∀ r ∈ rules, valid base r = true)
    (refutation : ∀ d : Triple N → Bool, ¬∀ r ∈ rules, ∃ l ∈ row base r, d l.1 = l.2)
    (fixed : ∀ r ∈ rules, ∀ l ∈ demands base r, Signed l.2 (turn p l.1))
    (off : ∀ i j k, i≠j → i≠k → j≠k → (base ≤ i.val ∨ base ≤ j.val ∨ base ≤ k.val) →
      orient (p i) (p j) (p k) ≠ 0)
    (side : ∀ r ∈ rules, SideOK p r) :
    ∃ f : Fin 7 → Fin N, Function.Injective f ∧ (∃ j, base ≤ (f j).val) ∧
      ConvexIndependent ℝ (p ∘ f) := by
  classical
  obtain ⟨r,hr,denied⟩ : ∃ r ∈ rules, ¬∃ l ∈ row base r, evaluation p l.1 = l.2 := by
    simpa only [not_forall,exists_prop] using refutation (evaluation p)
  have data := recover (checked r hr) (fixed r hr) off denied
  have shape := (Bool.and_eq_true_iff.mp (checked r hr)).2
  cases r with
  | halfplane a b z =>
    exact False.elim ((side _ hr).not_gt (data ((a,b,z),true) (by simp [requests])))
  | radial o a b c d mask => exact False.elim (radial_impossible shape data)
  | cyclic s =>
    obtain ⟨j,_,new⟩ := List.any_eq_true.mp shape
    have turns (i j k : Fin 7) (ij : i < j) (jk : j < k) :
        0 < orient (p (vertex s i)) (p (vertex s j)) (p (vertex s k)) := by
      apply data ((vertex s i,vertex s j,vertex s k),true)
      simp only [requests, List.mem_map, cycleTriples, List.bind_eq_flatMap, List.mem_flatMap]
      exact ⟨_,⟨i,List.mem_finRange _,j,List.mem_finRange _,k,List.mem_finRange _,by simp [ij,jk]⟩,rfl⟩
    have ind : ConvexIndependent ℝ (p ∘ vertex s) := convex_of_order turns
    exact ⟨vertex s,fun i k same => ind.injective (congrArg p same),⟨j,of_decide_eq_true new⟩,ind⟩

/-- The label set of the witness retains one of the inserted labels. -/
theorem label_witness {N base : ℕ} {p : Fin N → Point} {f : Fin 7 → Fin N}
    (new : ∃ j, base ≤ (f j).val) (ind : ConvexIndependent ℝ (p ∘ f)) :
    ∃ T : Finset (Fin N), T.card=7 ∧ (∃ i ∈ T, base ≤ i.val) ∧
      ConvexIndependent ℝ ((↑) : ↥(T.image p : Set Point) → Point) := by
  classical
  let T := univ.image f
  have inject : Function.Injective f := fun i j same => ind.injective (congrArg p same)
  have setEq : (T.image p : Set Point) = Set.range (p ∘ f) := by
    simp [T,image_image,Function.comp_def]
  obtain ⟨j,hj⟩ := new
  refine ⟨T,by simp [T,card_image_of_injective _ inject],⟨_,mem_image_of_mem _ (mem_univ j),hj⟩,?_⟩
  rw [setEq]
  exact ind.range

/-- The Euclidean convex seven contains an inserted point after conversion to
the registered problem's predicate. -/
theorem registered_witness {N base : ℕ} {p : Fin N → ℝ²} {f : Fin 7 → Fin N}
    (new : ∃ j, base ≤ (f j).val)
    (ind : ConvexIndependent ℝ ((coordinates ∘ p) ∘ f)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧
      ∃ i, base ≤ i.val ∧ p i ∈ H := by
  classical
  let S := univ.image (p ∘ f)
  let G := univ.image ((coordinates ∘ p) ∘ f)
  have inject : Function.Injective (p ∘ f) := fun i j h => ind.injective (congrArg coordinates h)
  have card : S.card=7 := by simp [S,card_image_of_injective _ inject]
  have rangeEq : (G : Set Point) = Set.range ((coordinates ∘ p) ∘ f) := by simp [G,Function.comp_def]
  have actual : HasConvexNGon 7 (S : Set ℝ²) := by
    apply E107FixedSwapRegistered.registered_output (H:=G)
    · simp [G,card_image_of_injective _ ind.injective]
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      change coordinates.symm (coordinates (p (f i))) ∈ S
      rw [LinearEquiv.symm_apply_apply]
      exact mem_image_of_mem (p ∘ f) (mem_univ i)
    · change ConvexIndependent ℝ ((↑) : ↥(G : Set Point) → Point)
      rw [rangeEq]
      exact ind.range
  obtain ⟨H,seven,sub,convex⟩ := actual
  have eq : H=S := eq_of_subset_of_card_le (coe_subset.mp sub) (card.trans seven.symm).le
  subst H
  obtain ⟨j,hj⟩ := new
  refine ⟨S,?_,card,convex,f j,hj,mem_image_of_mem (p ∘ f) (mem_univ j)⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_image_of_mem p (mem_univ _)

#print axioms insertions_force
#print axioms label_witness
#print axioms registered_witness

end E107JointInsertion
