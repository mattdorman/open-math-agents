import TotalOldCrossings

/-! # Counting the missing crossings of several supported old fours

If a supported four admits at most q of its 68 crossings, its missing
segments contribute to a lower bound for the missing segments on all
thirteen old labels. Nonnegative weights account for overlaps.
-/
namespace E107CrossingPacking
open Finset E107ArbitraryOldCoverage E107TotalOldCrossings
noncomputable section

private def misses {α : Type*} [DecidableEq α] (N : Fin 17 → Finset α) (z : α) : ℕ :=
  (univ.filter fun i => z ∉ N i).card

/-- Missing and present incidences account for the complete 17-by-S rectangle. -/
private theorem rectangle {α : Type*} [DecidableEq α] (N : Fin 17 → Finset α) (S : Finset α) :
    (∑ z ∈ S, misses N z) + ∑ i, (N i ∩ S).card = 17*S.card := by
  classical
  have missing (z : α) : misses N z = ∑ i : Fin 17, if z ∈ N i then 0 else 1 := by
    unfold misses
    rw [←Nat.cast_id ((univ.filter fun i => z ∉ N i).card)]
    rw [←sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases h : z ∈ N i <;> simp [h]
  have present (i : Fin 17) : (N i ∩ S).card = ∑ z ∈ S, if z ∈ N i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext z; simp [and_comm]
  simp_rw [missing,present]
  rw [sum_comm (s:=S) (t:=univ),←sum_add_distrib]
  calc
    _ = ∑ _i : Fin 17, ∑ _z ∈ S, 1 := by
      apply sum_congr rfl
      intro i _
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro z _
      by_cases mem : z ∈ N i <;> simp [mem]
    _ = _ := by simp

/-- Total weight of the listed fours containing a given old label. Family
indices distinguish repeated occurrences of the same four. -/
def load {α ι : Type*} [DecidableEq α] [Fintype ι] (F : ι → Finset α) (w : ι → ℝ) (z : α) : ℝ :=
  ∑ j, if z ∈ F j then w j else 0

private theorem interchange {α ι : Type*} [DecidableEq α] [Fintype ι] (A : Finset α)
    (F : ι → Finset α) (sub : ∀ j, F j ⊆ A) (w : ι → ℝ) (d : α → ℝ) :
    ∑ j, w j * (∑ z ∈ F j, d z) = ∑ z ∈ A, load F w z * d z := by
  classical
  calc
    _ = ∑ j, ∑ z ∈ A, (if z ∈ F j then w j else 0) * d z := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      calc
        _ = ∑ z ∈ F j, (if z ∈ F j then w j else 0) * d z := by
          apply sum_congr rfl;intro z hz;simp [hz]
        _ = _ := sum_subset (sub j) (by intro z _ hz;simp [hz])
    _ = _ := by rw [sum_comm];simp only [load,sum_mul]

/-- At cap q, a four contributes at least 68 − q missing segments.
At most r units of its weighted contribution are charged to any one segment. -/
theorem weighted_deficit_of_cap {α ι : Type*} [DecidableEq α] [Fintype ι] {q : ℕ}
    (A : Finset α) (size : A.card=13) (N : Fin 17 → Finset α) (contained : ∀ i, N i ⊆ A)
    (F : ι → Finset α) (sub : ∀ j, F j ⊆ A) (four : ∀ j, (F j).card=4)
    (cap : ∀ j, ∑ i, (N i ∩ F j).card ≤ q)
    (w : ι → ℝ) (nonneg : ∀ j, 0 ≤ w j) (r : ℝ) (bounded : ∀ z ∈ A, load F w z ≤ r) :
    (68 - (q : ℝ)) * (∑ j, w j) ≤ r * (221 - ∑ i, ((N i).card : ℝ)) := by
  classical
  let d (z : α) : ℝ := misses N z
  have lost (j : ι) : 68 - (q : ℝ) ≤ ∑ z ∈ F j, d z := by
    have counts := rectangle N (F j)
    rw [four j] at counts
    have small := cap j
    have enough : 68 ≤ (∑ z ∈ F j, misses N z) + q := by omega
    apply sub_le_iff_le_add.mpr
    dsimp [d]
    exact_mod_cast enough
  have identity : (∑ z ∈ A, d z) = 221 - ∑ i, ((N i).card : ℝ) := by
    have counts := rectangle N A
    simp only [inter_eq_left.mpr (contained _),size] at counts
    have realCounts : (∑ z ∈ A, d z) + ∑ i, ((N i).card : ℝ) = (221:ℝ) := by
      dsimp [d];exact_mod_cast counts
    linarith
  calc
    (68 - (q : ℝ)) * (∑ j, w j) = ∑ j, w j * (68 - q) := by rw [←sum_mul,mul_comm]
    _ ≤ ∑ j, w j * (∑ z ∈ F j, d z) := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (lost i) (nonneg i))
    _ = ∑ z ∈ A, load F w z * d z := interchange A F sub w d
    _ ≤ ∑ z ∈ A, r * d z := sum_le_sum (fun z hz => mul_le_mul_of_nonneg_right (bounded z hz) (Nat.cast_nonneg _))
    _ = _ := by rw [←mul_sum,identity]

/-- The original weighted bound for cap 34. -/
theorem weighted_deficit {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : Finset α) (size : A.card=13) (N : Fin 17 → Finset α) (contained : ∀ i, N i ⊆ A)
    (F : ι → Finset α) (sub : ∀ j, F j ⊆ A) (four : ∀ j, (F j).card=4)
    (cap : ∀ j, ∑ i, (N i ∩ F j).card ≤ 34)
    (w : ι → ℝ) (nonneg : ∀ j, 0 ≤ w j) (r : ℝ) (bounded : ∀ z ∈ A, load F w z ≤ r) :
    34 * (∑ j, w j) ≤ r * (221 - ∑ i, ((N i).card : ℝ)) := by
  convert weighted_deficit_of_cap A size N contained F sub four cap w nonneg r bounded using 1
  norm_num

/-- With unit weight, vertex multiplicity at most r charges each missing
segment at most r times. -/
theorem multiplicity_deficit_of_cap {α : Type*} [DecidableEq α] {q d t r : ℕ} (complement : q+d=68)
    (A : Finset α) (size : A.card=13) (N : Fin 17 → Finset α) (contained : ∀ i, N i ⊆ A)
    (F : Fin t → Finset α) (sub : ∀ j, F j ⊆ A) (four : ∀ j, (F j).card=4)
    (cap : ∀ j, ∑ i, (N i ∩ F j).card ≤ q)
    (bounded : ∀ z ∈ A, (univ.filter (fun j => z∈F j)).card ≤ r) :
    d*t ≤ r*(221 - ∑ i, (N i).card) := by
  classical
  have bnd (z) (hz : z∈A) : load F (fun _ => 1) z ≤ (r : ℝ) := by
    simpa only [load,sum_boole] using (show ((univ.filter (fun j => z∈F j)).card:ℝ) ≤ r by exact_mod_cast bounded z hz)
  have bound := weighted_deficit_of_cap A size N contained F sub four cap (fun _ => 1) (fun _ => zero_le_one) r bnd
  have sum_eq : (q : ℝ) + d = 68 := by exact_mod_cast complement
  rw [show (68 : ℝ) - q = d by linarith only [sum_eq]] at bound
  have total : (∑ i, (N i).card) ≤ 221 := calc
    _ ≤ ∑ _i : Fin 17, A.card := sum_le_sum (fun i _ => card_le_card (contained i))
    _ = _ := by simp [size]
  have natAsReal : ((221 - ∑ i, (N i).card : ℕ) : ℝ) = (221:ℝ) - ∑ i, ((N i).card : ℝ) := by
    rw [Nat.cast_sub total];push_cast;rfl
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←natAsReal] at bound
  exact_mod_cast bound

/-- The original multiplicity bound for cap 34. -/
theorem multiplicity_deficit {α : Type*} [DecidableEq α] {t r : ℕ}
    (A : Finset α) (size : A.card=13) (N : Fin 17 → Finset α) (contained : ∀ i, N i ⊆ A)
    (F : Fin t → Finset α) (sub : ∀ j, F j ⊆ A) (four : ∀ j, (F j).card=4)
    (cap : ∀ j, ∑ i, (N i ∩ F j).card ≤ 34)
    (bounded : ∀ z ∈ A, (univ.filter (fun j => z∈F j)).card ≤ r) :
    34*t ≤ r*(221 - ∑ i, (N i).card) :=
  multiplicity_deficit_of_cap rfl A size N contained F sub four cap bounded

/-- In a fractional perfect cover every old vertex has load one.
Its total weight 13/4 converts the cap on four labels to a bound on all thirteen. -/
theorem perfect_cover_of_cap {α ι : Type*} [DecidableEq α] [Fintype ι] {q : ℕ}
    (A : Finset α) (size : A.card=13) (N : Fin 17 → Finset α) (contained : ∀ i, N i ⊆ A)
    (F : ι → Finset α) (sub : ∀ j, F j ⊆ A) (four : ∀ j, (F j).card=4)
    (cap : ∀ j, ∑ i, (N i ∩ F j).card ≤ q) (w : ι → ℝ) (nonneg : ∀ j, 0 ≤ w j)
    (perfect : ∀ z ∈ A, load F w z = 1) : 4 * (∑ i, (N i).card) ≤ 13*q := by
  classical
  have mass := interchange A F sub w (fun _ => 1)
  have eq : ∀ z ∈ A, load F w z * 1 = 1 := fun z hz => by simp [perfect z hz]
  rw [sum_congr rfl eq] at mass
  simp only [sum_const,nsmul_eq_mul,mul_one,four,size,Nat.cast_ofNat,←sum_mul] at mass
  have charge := weighted_deficit_of_cap A size N contained F sub four cap w nonneg 1 (fun z hz => (perfect z hz).le)
  have totalWeight : ∑ j, w j = (13:ℝ)/4 := by linarith only [mass]
  rw [totalWeight,one_mul] at charge
  have realBound : 4 * (∑ i, ((N i).card : ℝ)) ≤ 13*q := by linarith only [charge]
  exact_mod_cast realBound

/-- At cap 34, integrality rounds the fractional-cover bound down to 110. -/
theorem perfect_cover_deficit {α ι : Type*} [DecidableEq α] [Fintype ι]
    (A : Finset α) (size : A.card=13) (N : Fin 17 → Finset α) (contained : ∀ i, N i ⊆ A)
    (F : ι → Finset α) (sub : ∀ j, F j ⊆ A) (four : ∀ j, (F j).card=4)
    (cap : ∀ j, ∑ i, (N i ∩ F j).card ≤ 34) (w : ι → ℝ) (nonneg : ∀ j, 0 ≤ w j)
    (perfect : ∀ z ∈ A, load F w z = 1) : ∑ i, (N i).card ≤ 110 := by
  have bound := perfect_cover_of_cap A size N contained F sub four cap w nonneg perfect
  omega

#print axioms weighted_deficit
#print axioms multiplicity_deficit
#print axioms perfect_cover_deficit
open E107RealIntervalCoverage E107RationalWall E107RealWallEdge E107MutationWall

/-- The geometric assumptions used by the one-four capacity: one legal
vertical wall, seventeen rays ordered after one omission, and thirteen
opposite stationary labels. -/
structure CrossingWall (m : ℕ) where
  a : Fin m
  b : Fin m
  c : Fin m
  x : Fin m → ℝ
  y : Fin m → ℝ
  v : ℝ
  P : Fin 17 → Fin m
  discard : Fin 17
  order : StrictMono x
  ab : a < b
  bc : b < c
  rise : y b < v
  positive : 0 < turn b false (x,y,v) a b c
  single : Single b (x,y,v) {a,b,c}
  stationary : ∀ i, P i ≠ b
  side : ∀ i, 0 < turn b false (x,y,v) c a (P i)
  first : ∀ i j, i < j → 0 < turn b false (x,y,v) c (P i) (P j)
  second : ∀ i j, i ≠ discard → j ≠ discard → i < j → 0 < turn b false (x,y,v) a (P i) (P j)
  thirteen : (oldSide a b c (turn b false (x,y,v))).card = 13

def CrossingWall.old {m} (W : CrossingWall m) := oldSide W.a W.b W.c (turn W.b false (W.x,W.y,W.v))
def CrossingWall.reached {m} (W : CrossingWall m) (i : Fin 17) :=
  neighbors W.a W.b W.c (turn W.b false (W.x,W.y,W.v)) (W.P i)
def CrossingWall.crossings {m} (W : CrossingWall m) : ℕ := ∑ i, (W.reached i).card
def CrossingWall.outcome {m} (W : CrossingWall m) : Prop := SurvivesOrGains W.a W.b W.c W.x W.y W.v

/-- Four distinct old labels in common angular order that, with the two
anchors, form one convex hexagon in the old drawing. -/
structure SupportedFour {m} (W : CrossingWall m) where
  labels : Fin 4 ↪ Fin m
  ground : ∀ j, labels j ∈ W.old
  first : ∀ i j, i < j → 0 < turn W.b false (W.x,W.y,W.v) W.c (labels i) (labels j)
  second : ∀ i j, i < j → 0 < turn W.b false (W.x,W.y,W.v) W.a (labels i) (labels j)
  hexagon : Polygon W.b (W.x,W.y,W.v) (insert W.a (insert W.c (univ.map labels)))

def SupportedFour.vertices {m} {W : CrossingWall m} (Q : SupportedFour W) : Finset (Fin m) :=
  univ.map Q.labels

/-- A bound on crossings incident to any supported four on a losing wall. -/
def FourCap {m} (W : CrossingWall m) (q : ℕ) : Prop :=
  ∀ Q : SupportedFour W, ¬W.outcome → ∑ i, (W.reached i ∩ Q.vertices).card ≤ q

private theorem allowed {m} (W : CrossingWall m) (i : Fin 17) : W.reached i ⊆ W.old := by
  classical exact filter_subset _ _

private theorem four_within {m} {W : CrossingWall m} (Q : SupportedFour W) : Q.vertices ⊆ W.old := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := mem_map.mp hz
  exact Q.ground j

private theorem four_size {m} {W : CrossingWall m} (Q : SupportedFour W) : Q.vertices.card = 4 := by
  simp [SupportedFour.vertices]

/-- Counting the four label positions gives the cardinality of the same
set of reached wall vertices. -/
theorem four_hits_card {m} (W : CrossingWall m) (Q : SupportedFour W) (i : Fin 17) :
    (fourHits W.c W.a (turn W.b false (W.x,W.y,W.v)) (W.P i) Q.labels).card =
      (W.reached i ∩ Q.vertices).card := by
  classical
  let D := turn W.b false (W.x,W.y,W.v)
  have eq : (fourHits W.c W.a D (W.P i) Q.labels).map Q.labels = W.reached i ∩ Q.vertices := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨Q.ground j,(mem_filter.mp hj).2⟩,mem_map_of_mem _ (mem_univ j)⟩
    · intro hz
      obtain ⟨inside,inFour⟩ := mem_inter.mp hz
      obtain ⟨j,_,rfl⟩ := mem_map.mp inFour
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp inside).2⟩,rfl⟩
  rw [←eq,card_map]

private theorem four_capacity {m} (W : CrossingWall m) (Q : SupportedFour W) (absent : ¬W.outcome) :
    ∑ i, (W.reached i ∩ Q.vertices).card ≤ 34 := by
  simpa only [four_hits_card] using four_incidence_bound W.order W.ab W.bc W.rise W.positive W.single W.P W.discard
    W.stationary W.side W.first W.second Q.labels Q.ground Q.first Q.second Q.hexagon absent

/-- Arbitrary fractional packings also apply directly to the geometric
wall. A dual load bound of r limits the charge to any one missing segment. -/
theorem weighted_wall_deficit_of_cap {m t q : ℕ} (W : CrossingWall m) (cap : FourCap W q) (Q : Fin t → SupportedFour W)
    (w : Fin t → ℝ) (nonneg : ∀ j, 0 ≤ w j) (r : ℝ)
    (bounded : ∀ z ∈ W.old, load (fun j => (Q j).vertices) w z ≤ r) (absent : ¬W.outcome) :
    (68 - (q : ℝ)) * (∑ j, w j) ≤ r * (221 - (W.crossings : ℝ)) := by
  simpa only [CrossingWall.crossings,Nat.cast_sum] using
    weighted_deficit_of_cap W.old W.thirteen W.reached (allowed W) (fun j => (Q j).vertices)
      (fun j => four_within (Q j)) (fun j => four_size (Q j)) (fun j => cap (Q j) absent)
      w nonneg r bounded

/-- The weighted wall deficit for the universal cap of 34. -/
theorem weighted_wall_deficit {m t : ℕ} (W : CrossingWall m) (Q : Fin t → SupportedFour W)
    (w : Fin t → ℝ) (nonneg : ∀ j, 0 ≤ w j) (r : ℝ)
    (bounded : ∀ z ∈ W.old, load (fun j => (Q j).vertices) w z ≤ r) (absent : ¬W.outcome) :
    34 * (∑ j, w j) ≤ r * (221 - (W.crossings : ℝ)) := by
  convert weighted_wall_deficit_of_cap W (four_capacity W) Q w nonneg r bounded absent using 1
  norm_num

/-- Repeated family members are allowed. The multiplicity cap counts them
at each individual old vertex. These are actual crossings of a real wall. -/
theorem packing_deficit_of_cap {m t r q d : ℕ} (W : CrossingWall m) (cap : FourCap W q)
    (complement : q+d=68) (Q : Fin t → SupportedFour W)
    (bounded : ∀ z ∈ W.old, (univ.filter (fun j => z ∈ (Q j).vertices)).card ≤ r) (absent : ¬W.outcome) :
    d*t ≤ r*(221-W.crossings) :=
  multiplicity_deficit_of_cap complement W.old W.thirteen W.reached (allowed W) (fun j => (Q j).vertices)
    (fun j => four_within (Q j)) (fun j => four_size (Q j)) (fun j => cap (Q j) absent) bounded

theorem packing_deficit {m t r : ℕ} (W : CrossingWall m) (Q : Fin t → SupportedFour W)
    (bounded : ∀ z ∈ W.old, (univ.filter (fun j => z ∈ (Q j).vertices)).card ≤ r) (absent : ¬W.outcome) :
    34*t ≤ r*(221-W.crossings) :=
  packing_deficit_of_cap W (four_capacity W) rfl Q bounded absent

theorem disjoint_fours_of_cap {m t q d : ℕ} (W : CrossingWall m) (cap : FourCap W q)
    (complement : q+d=68) (Q : Fin t → SupportedFour W)
    (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 221 < W.crossings + d*t) : W.outcome := by
  classical
  by_contra absent
  have bounded (z : Fin m) (_ : z ∈ W.old) : (univ.filter (fun j => z ∈ (Q j).vertices)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact disjoint_left.mp (disjoint ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have budget := packing_deficit_of_cap W cap complement Q bounded absent
  have total : W.crossings ≤ 221 := calc
    _ ≤ ∑ _i : Fin 17, W.old.card := sum_le_sum (fun i _ => card_le_card (allowed W i))
    _ = _ := by simp [CrossingWall.old,W.thirteen]
  omega

theorem disjoint_fours {m t : ℕ} (W : CrossingWall m) (Q : Fin t → SupportedFour W)
    (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 221 < W.crossings + 34*t) : W.outcome :=
  disjoint_fours_of_cap W (four_capacity W) rfl Q disjoint many

theorem two_disjoint_154 {m : ℕ} (W : CrossingWall m) (Q : Fin 2 → SupportedFour W)
    (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 154 ≤ W.crossings) : W.outcome := disjoint_fours W Q disjoint (by omega)

theorem three_disjoint_120 {m : ℕ} (W : CrossingWall m) (Q : Fin 3 → SupportedFour W)
    (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 120 ≤ W.crossings) : W.outcome := disjoint_fours W Q disjoint (by omega)

theorem fractional_cover_bound {m t q : ℕ} (W : CrossingWall m) (cap : FourCap W q)
    (Q : Fin t → SupportedFour W) (w : Fin t → ℝ) (nonneg : ∀ j, 0 ≤ w j)
    (perfect : ∀ z ∈ W.old, load (fun j => (Q j).vertices) w z = 1) (absent : ¬W.outcome) :
    4*W.crossings ≤ 13*q :=
  perfect_cover_of_cap W.old W.thirteen W.reached (allowed W)
    (fun j => (Q j).vertices) (fun j => four_within (Q j)) (fun j => four_size (Q j))
    (fun j => cap (Q j) absent) w nonneg perfect

/-- Weights summing to one at every old vertex make 111 crossings sufficient.
Existence of such a fractional perfect cover is a geometric hypothesis. -/
theorem fractional_cover_111 {m t : ℕ} (W : CrossingWall m) (Q : Fin t → SupportedFour W)
    (w : Fin t → ℝ) (nonneg : ∀ j, 0 ≤ w j)
    (perfect : ∀ z ∈ W.old, load (fun j => (Q j).vertices) w z = 1)
    (many : 111 ≤ W.crossings) : W.outcome := by
  by_contra absent
  have bound := fractional_cover_bound W (four_capacity W) Q w nonneg perfect absent
  omega

theorem packing_deficit_36 {m t r : ℕ} (W : CrossingWall m) (cap : FourCap W 32)
    (Q : Fin t → SupportedFour W)
    (bounded : ∀ z ∈ W.old, (univ.filter (fun j => z ∈ (Q j).vertices)).card ≤ r) (absent : ¬W.outcome) :
    36*t ≤ r*(221-W.crossings) :=
  packing_deficit_of_cap W cap rfl Q bounded absent

theorem one_four_186 {m : ℕ} (W : CrossingWall m) (cap : FourCap W 32)
    (Q : SupportedFour W) (many : 186 ≤ W.crossings) : W.outcome :=
  disjoint_fours_of_cap (d:=36) W cap rfl (fun _ : Fin 1 => Q)
    (fun i j ne => (ne (Subsingleton.elim i j)).elim) (by omega)

theorem two_disjoint_150 {m : ℕ} (W : CrossingWall m) (cap : FourCap W 32) (Q : Fin 2 → SupportedFour W)
    (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 150 ≤ W.crossings) : W.outcome :=
  disjoint_fours_of_cap (d:=36) W cap rfl Q disjoint (by omega)

theorem three_disjoint_114 {m : ℕ} (W : CrossingWall m) (cap : FourCap W 32) (Q : Fin 3 → SupportedFour W)
    (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 114 ≤ W.crossings) : W.outcome :=
  disjoint_fours_of_cap (d:=36) W cap rfl Q disjoint (by omega)

theorem fractional_cover_105 {m t : ℕ} (W : CrossingWall m) (cap : FourCap W 32)
    (Q : Fin t → SupportedFour W) (w : Fin t → ℝ) (nonneg : ∀ j, 0 ≤ w j)
    (perfect : ∀ z ∈ W.old, load (fun j => (Q j).vertices) w z = 1)
    (many : 105 ≤ W.crossings) : W.outcome := by
  by_contra absent
  have bound := fractional_cover_bound W cap Q w nonneg perfect absent
  omega

#print axioms weighted_wall_deficit
#print axioms packing_deficit
#print axioms disjoint_fours
#print axioms two_disjoint_154
#print axioms three_disjoint_120
#print axioms fractional_cover_111
#print axioms weighted_deficit_of_cap
#print axioms multiplicity_deficit_of_cap
#print axioms perfect_cover_of_cap
#print axioms four_hits_card
#print axioms weighted_wall_deficit_of_cap
#print axioms packing_deficit_of_cap
#print axioms disjoint_fours_of_cap
#print axioms fractional_cover_bound
#print axioms packing_deficit_36
#print axioms one_four_186
#print axioms two_disjoint_150
#print axioms three_disjoint_114
#print axioms fractional_cover_105
end
end E107CrossingPacking
