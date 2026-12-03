import PairExtensions

/-! # Unmarked heptagons from rooted repair data

A triple can have its own four-point core containing a fixed root. Three
convex pair extensions of that core certify either a heptagon through the root
or a negative rooted quadruple. Convex polygons containing the root supply
positive quadruples. Even negative parity on every four-set then certifies
convexity of the entire prescribed set away from the root.
-/

namespace E107RootedRepairClosure

open Finset E107AdjacentHull E107RepairClique
open scoped Classical

/-- The Boolean is true exactly for a strictly negative determinant product. -/
def Signed (negative : Bool) (t : ℚ) : Prop := if negative then t<0 else 0<t

/-- On each four-set, the XORs of the first and last two flags agree exactly
when an even number of its four triples carry the negative flag. -/
def EvenOnQuads (H : Finset Point) (negative : Finset Point→Bool) : Prop :=
  ∀i∈H, ∀j∈H, ∀k∈H, ∀l∈H, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
    Bool.xor (negative {i,j,k}) (negative {i,j,l}) = Bool.xor (negative {i,k,l}) (negative {j,k,l})

/-- The given unordered-triple flags record the actual signs at the root. -/
def RootSigns (r : Point) (H : Finset Point) (negative : Finset Point→Bool) : Prop :=
  ∀i∈H, ∀j∈H, ∀k∈H, i≠j → i≠k → j≠k → Signed (negative {i,j,k}) (four r i j k)

/-- A rooted quartet outside T that admits every two members of T together. -/
def RepairQuartet (M : Finset Point) (r : Point) (T : Finset Point) : Prop :=
  ∃K⊆M, r∈K ∧ K.card=4 ∧ Disjoint K T ∧
    ∀P⊆T, P.card=2 → E107AdjacentHull.Poly (K∪P)

/-- A convex repair hexagon containing the indicated triple and the root. -/
def PositiveHexagon (M : Finset Point) (r : Point) (T : Finset Point) : Prop :=
  ∃R⊆M, R.card=6 ∧ insert r T⊆R ∧ E107AdjacentHull.Poly R

/-- A heptagon containing the prescribed root. -/
def MarkedHeptagon (M : Finset Point) (r : Point) : Prop :=
  ∃S⊆M, r∈S ∧ S.card=7 ∧ E107AdjacentHull.Poly S

private theorem signed_ne {b : Bool} {x : ℚ} (hx : Signed b x) : x≠0 := by
  cases b
  · exact ne_of_gt hx
  · exact ne_of_lt hx

private theorem signed_mul {b c : Bool} {x y : ℚ} (hx : Signed b x) (hy : Signed c y) :
    Signed (Bool.xor b c) (x*y) := by
  cases b <;> cases c <;> first | exact mul_pos hx hy | exact mul_neg_of_pos_of_neg hx hy |
    exact mul_neg_of_neg_of_pos hx hy | exact mul_pos_of_neg_of_neg hx hy

private theorem mul_positive_iff {b c : Bool} {x y : ℚ} (hx : Signed b x) (hy : Signed c y) :
    0<x*y ↔ b=c := by
  cases b <;> cases c
  · exact iff_of_true (mul_pos hx hy) rfl
  · exact iff_of_false (mul_neg_of_pos_of_neg hx hy).not_gt (by decide)
  · exact iff_of_false (mul_neg_of_neg_of_pos hx hy).not_gt (by decide)
  · exact iff_of_true (mul_pos_of_neg_of_neg hx hy) rfl

private theorem product_parity {a b c d : Bool} {x y z w : ℚ}
    (hx : Signed a x) (hy : Signed b y) (hz : Signed c z) (hw : Signed d w) :
    0<x*y*z*w ↔ Bool.xor a b=Bool.xor c d := by
  simpa only [mul_assoc] using mul_positive_iff (signed_mul hx hy) (signed_mul hz hw)

/-- The four strict root tests determine the ordinary quadruple. Their
strictness already excludes every degeneracy needed by the pentad identity. -/
theorem four_iff_even {r i j k l : Point} {a b c d : Bool}
    (t₁ : Signed a (four r i j k)) (t₂ : Signed b (four r i j l))
    (t₃ : Signed c (four r i k l)) (t₄ : Signed d (four r j k l)) :
    0≤four i j k l ↔ Bool.xor a b=Bool.xor c d := by
  have tail {u v w : Point} {flag : Bool} (h : Signed flag (four r u v w)) : area u v w≠0 :=
    (mul_ne_zero_iff.mp (signed_ne h)).2
  have nonflat : four i j k l≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (tail t₁) (tail t₂)) (tail t₃)) (tail t₄)
  have parity := product_parity t₁ t₂ t₃ t₄
  have product := pentad r i j k l
  constructor
  · intro good
    have nonneg := (mul_nonneg_iff_of_pos_right (lt_of_le_of_ne good nonflat.symm)).mp product
    have nz := mul_ne_zero (mul_ne_zero (mul_ne_zero (signed_ne t₁) (signed_ne t₂)) (signed_ne t₃)) (signed_ne t₄)
    exact parity.mp (lt_of_le_of_ne nonneg nz.symm)
  · exact fun even => (mul_nonneg_iff_of_pos_left (parity.mpr even)).mp product

/-- For actual rooted signs, even parity on all four-sets is necessary and
sufficient for ordinary convex position of H. -/
theorem poly_iff_even {H : Finset Point} {r : Point} {negative : Finset Point→Bool}
    (signs : RootSigns r H negative) :
    E107AdjacentHull.Poly H ↔ EvenOnQuads H negative := by
  constructor
  · intro poly i hi j hj k hk l hl ij ik il jk jl kl
    have t₁ := signs i hi j hj k hk ij ik jk
    have t₂ := signs i hi j hj l hl ij il jl
    have t₃ := signs i hi k hk l hl ik il kl
    have t₄ := signs j hj k hk l hl jk jl kl
    exact (four_iff_even t₁ t₂ t₃ t₄).mp (poly i hi j hj k hk l hl)
  · intro even i hi j hj k hk l hl
    by_contra! bad
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := distinct_of_four_neg bad
    have good := (four_iff_even (signs i hi j hj k hk ij ik jk) (signs i hi j hj l hl ij il jl)
      (signs i hi k hk l hl ik il kl) (signs j hj k hk l hl jk jl kl)).mpr
      (even i hi j hj k hk l hl ij ik il jk jl kl)
    exact good.not_gt bad

/-- A triple's own repair quartet certifies a negative root test unless its
three one-pair extensions join into a heptagon containing the root. -/
theorem marked_or_negative {M : Finset Point} {r i j k : Point}
    (gp : GP M) (im : i∈M) (jm : j∈M) (km : k∈M) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (witness : RepairQuartet M r {i,j,k}) : MarkedHeptagon M r ∨ four r i j k<0 := by
  classical
  by_cases good : 0≤four r i j k
  · left
    obtain ⟨K,ks,rk,size,dis,pairs⟩ := witness
    let T : Finset Point := {i,j,k}
    have ts : T⊆M := insert_subset im (insert_subset jm (singleton_subset_iff.mpr km))
    have small := union_subset ks ts
    have localGP : GP (K∪T) := fun a ha b hb c hc => gp a (small ha) b (small hb) c (small hc)
    have allPairs (a : Point) (ha : a∈T) (b : Point) (hb : b∈T) (ab : a≠b) :
        E107AdjacentHull.Poly (insert a (insert b K)) := by
      have checked := pairs {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (card_pair ab)
      rwa [union_comm K _,insert_union,singleton_union] at checked
    have ti : i∈T := by simp [T]
    have tj : j∈T := by simp [T]
    have tk : k∈T := by simp [T]
    have full := (triple_iff_at localGP dis rk allPairs ti tj tk ij ik jk).mpr good
    have fresh {x} (hx : x∈T) : x∉K := fun h => disjoint_left.mp dis h hx
    refine ⟨_,insert_subset im (insert_subset jm (insert_subset km ks)),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem rk)),?_,full⟩
    rw [card_insert_of_notMem (by simp [ij,ik,fresh ti]),card_insert_of_notMem (by simp [jk,fresh tj]),
      card_insert_of_notMem (fresh tk),size]
  · exact Or.inr (lt_of_not_ge good)

/-- Each local negative prediction may use a different quartet. Positive
predictions may be supplied directly as rooted four-point inequalities. -/
theorem marked_or_convex {M H : Finset Point} {r : Point} {negative : Finset Point→Bool}
    (gp : GP M) (rm : r∈M) (sub : H⊆M) (away : r∉H) (even : EvenOnQuads H negative)
    (evidence : ∀i∈H, ∀j∈H, ∀k∈H, i≠j → i≠k → j≠k →
      if negative {i,j,k} then RepairQuartet M r {i,j,k} else 0≤four r i j k) :
    MarkedHeptagon M r ∨ E107AdjacentHull.Poly H := by
  classical
  by_cases marked : MarkedHeptagon M r
  · exact Or.inl marked
  right
  apply (poly_iff_even (r:=r) _).mpr even
  intro i hi j hj k hk ij ik jk
  have info := evidence i hi j hj k hk ij ik jk
  have distinct {x : Point} (hx : x∈H) : r≠x := fun eq => away (eq.symm ▸ hx)
  cases flag : negative {i,j,k} <;> simp only [flag,Bool.false_eq_true,if_false,if_true,Signed] at info ⊢
  · exact quad_pos_of_gp gp rm (sub hi) (sub hj) (sub hk) (distinct hi) (distinct hj) (distinct hk) ij ik jk info
  · exact (marked_or_negative gp (sub hi) (sub hj) (sub hk) ij ik jk info).resolve_left marked

/-- With seven prescribed unmarked vertices, evidence consisting entirely of
convex repair hexagons forces either those seven or a heptagon through r. -/
theorem heptagon_from_repair_hexagons {M H : Finset Point} {r : Point} {negative : Finset Point→Bool}
    (gp : GP M) (rm : r∈M) (sub : H⊆M) (away : r∉H) (seven : H.card=7)
    (even : EvenOnQuads H negative)
    (evidence : ∀T⊆H, T.card=3 → if negative T then RepairQuartet M r T else PositiveHexagon M r T) :
    ∃S⊆M, S.card=7 ∧ E107AdjacentHull.Poly S ∧ (r∈S ∨ S=H) := by
  classical
  have localFacts (i : Point) (hi : i∈H) (j : Point) (hj : j∈H) (k : Point) (hk : k∈H)
      (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      if negative {i,j,k} then RepairQuartet M r {i,j,k} else 0≤four r i j k := by
    let T : Finset Point := {i,j,k}
    have ts : T⊆H := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    have info := evidence T ts (by simp [T,ij,ik,jk])
    change if negative T then RepairQuartet M r T else 0≤four r i j k
    cases flag : negative T <;> simp only [flag,Bool.false_eq_true,if_false,if_true] at info ⊢
    · obtain ⟨R,_,_,included,polygon⟩ := info
      exact polygon r (included (mem_insert_self ..)) i (included (by simp [T]))
        j (included (by simp [T])) k (included (by simp [T]))
    · exact info
  rcases marked_or_convex gp rm sub away even localFacts with ⟨S,sm,rs,ct,poly⟩|poly
  · exact ⟨S,sm,ct,poly,Or.inl rs⟩
  · exact ⟨H,sub,seven,poly,Or.inr rfl⟩

/-- If every triple has its own rooted repair quartet, the all-negative
prediction already has even parity on each four-set. -/
theorem all_negative_heptagon {M H : Finset Point} {r : Point}
    (gp : GP M) (rm : r∈M) (sub : H⊆M) (away : r∉H) (seven : H.card=7)
    (repairs : ∀T⊆H, T.card=3 → RepairQuartet M r T) :
    ∃S⊆M, S.card=7 ∧ E107AdjacentHull.Poly S ∧ (r∈S ∨ S=H) := by
  apply heptagon_from_repair_hexagons (negative:=fun _ => true) gp rm sub away seven
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl
  · exact repairs

#print axioms four_iff_even
#print axioms poly_iff_even
#print axioms marked_or_negative
#print axioms marked_or_convex
#print axioms heptagon_from_repair_hexagons
#print axioms all_negative_heptagon
end E107RootedRepairClosure
