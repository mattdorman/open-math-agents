import PentagonCut

/-! # Six stationary labels at the common cut of two obstructed four-cups

The original endpoint words differ by a single interior swap. Both
exceptional four-cups occur, the six old labels pass the joint sector
test, and all seven-subsets of the fourteen actual points fail convexity.
-/
namespace E107OpposingCupExample

open Finset E107AdjacentHull E107EdgeChainChart

def a : Point := (-126976,2048)
def c : Point := (-143360,-2048)
def w : Fin 6 → Point := ![(0,0),(6144,-61440),(12288,-32768),(16384,0),(20480,2048),(24576,8192)]
def y : Fin 6 → Point := ![(14336,40960),(14335,43008),(14332,45056),(14352,47104),(14353,49152),(14356,51200)]
def atA : Fin 6 → Fin 6 := ![1,2,0,3,4,5]
def atC : Fin 6 → Fin 6 := ![1,2,3,0,4,5]
def cupL : Fin 4 → Fin 6 := ![1,2,3,0]
def cupR : Fin 4 → Fin 6 := ![0,3,4,5]

def left : Finset Point := {a,c,w 0,w 1,w 2}
def right : Finset Point := {w 3,w 4,w 5}
def roots := left ∪ right
def old := points y
def allPoints := roots ∪ old

private instance (S : Finset Point) : Decidable (E107AdjacentHull.Poly S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, 0 ≤ four i j k l))
private instance (S : Finset Point) : Decidable (GP S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → area i j k ≠ 0))

set_option maxRecDepth 20000 in
theorem geometry : GP allPoints ∧ allPoints.card=14 ∧
    (∀ i, 0 < area a c (w i)) ∧ (∀ i, area a c (y i)<0) ∧
    E107ChainForcing.Angular a (w ∘ atA) ∧ E107ChainForcing.Angular c (w ∘ atC) ∧
    (∀ f ∈ ({cupL,cupR} : Finset (Fin 4 → Fin 6)), ∀ i j k, i<j → j<k →
      0 < area (w (f i)) (w (f j)) (w (f k))) := by decide +kernel

theorem six_at_joint_cut : E107PentagonCut.MiddleRayCut w y := by
  constructor <;> decide +kernel

set_option maxRecDepth 20000 in
theorem no_supported_hexagon :
    ∀ T ∈ (points w).powersetCard 4, ¬E107AdjacentHull.Poly (insert a (insert c T)) := by decide +kernel

set_option maxRecDepth 20000 in
private theorem root_tests : ∀ T ∈ roots.powersetCard 6, ¬E107AdjacentHull.Poly T := by decide +kernel

set_option maxRecDepth 20000 in
private theorem old_tests : ∀ s ∈ roots, ∀ T ∈ old.powersetCard 4, ¬E107AdjacentHull.Poly (insert s T) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem left_tests : ∀ s ∈ old, ∀ T ∈ left.powersetCard 4, ¬E107AdjacentHull.Poly (insert s T) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem cross_tests : ∀ u ∈ left, ∀ v ∈ right, ∀ i ∈ old, ∀ j ∈ old, i ≠ j → four u v i j < 0 := by
  decide +kernel

private theorem downward {S X : Finset Point} (poly : E107AdjacentHull.Poly S) (sub : X ⊆ S) :
    E107AdjacentHull.Poly X := fun i hi j hj k hk l hl => poly i (sub hi) j (sub hj) k (sub hk) l (sub hl)

private theorem bound {S B : Finset Point} {k : ℕ}
    (row : ∀ T ∈ B.powersetCard k, T ⊆ S → False) : (S ∩ B).card < k := by
  by_contra! enough
  obtain ⟨T,sub,ct⟩ := (S ∩ B).exists_subset_card_eq enough
  exact row T (mem_powersetCard.mpr ⟨sub.trans inter_subset_right,ct⟩) (sub.trans inter_subset_left)

/-- All seven-point subsets fail, including those spanning both sides. -/
theorem six_can_fail {S : Finset Point} (sub : S ⊆ allPoints) (seven : S.card=7) :
    ¬E107AdjacentHull.Poly S := by
  intro poly
  have card_split {B G : Finset Point} (cover : S ⊆ B ∪ G) : S.card ≤ (S∩B).card+(S∩G).card := by
    have h : S ⊆ (S∩B) ∪ (S∩G) := by
      intro x hx
      rcases mem_union.mp (cover hx) with b|g
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,b⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,g⟩)
    exact (card_le_card h).trans (card_union_le ..)
  have total := card_split (B := roots) (G := old) sub
  have oldSize : old.card=6 := by decide +kernel
  have oldBound := card_le_card (show S∩old ⊆ old from inter_subset_right)
  have hasRoot : (S∩roots).Nonempty := card_pos.mp (by omega)
  obtain ⟨b,hb⟩ := hasRoot
  have rs : (S∩roots).card<6 := bound (fun T h t => root_tests T h (downward poly t))
  have ys : (S∩old).card<4 := bound (fun T h t => old_tests b (mem_inter.mp hb).2 T h
    (downward poly (insert_subset (mem_inter.mp hb).1 t)))
  have two : 2 ≤ (S∩old).card := by omega
  obtain ⟨T,t,ct⟩ := (S∩old).exists_subset_card_eq two
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ct
  have hi := mem_inter.mp (t (mem_insert_self i _))
  have hj := mem_inter.mp (t (mem_insert_of_mem (mem_singleton_self j)))
  by_cases lm : (S ∩ left).Nonempty
  · obtain ⟨u,hu⟩ := lm
    have cover : S ⊆ left ∪ old := by
      intro x hx
      rcases (show (x∈left ∨ x∈right) ∨ x∈old by simpa only [allPoints,roots,mem_union] using sub hx)
        with (l|r)|o
      · exact mem_union_left _ l
      · exact ((cross_tests u (mem_inter.mp hu).2 x r i hi.2 j hj.2 ij).not_ge
          (poly u (mem_inter.mp hu).1 x hx i hi.1 j hj.1)).elim
      · exact mem_union_right _ o
    have small : (S∩left).card<4 := bound (fun W h w => left_tests i hi.2 W h
      (downward poly (insert_subset hi.1 w)))
    have bd := card_split cover
    omega
  · have cover : S ⊆ right ∪ old := by
      intro x hx
      rcases (show (x∈left ∨ x∈right) ∨ x∈old by simpa only [allPoints,roots,mem_union] using sub hx)
        with (l|r)|o
      · exact (lm ⟨x,mem_inter.mpr ⟨hx,l⟩⟩).elim
      · exact mem_union_left _ r
      · exact mem_union_right _ o
    have small := (card_le_card (show S∩right ⊆ right from inter_subset_right)).trans
      (show right.card≤3 by decide +kernel)
    have bd := card_split cover
    omega

#print axioms geometry
#print axioms six_at_joint_cut
#print axioms no_supported_hexagon
#print axioms six_can_fail
end E107OpposingCupExample
