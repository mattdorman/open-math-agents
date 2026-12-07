import CrossingWindowMasks
import LostCorePentagons
import CrossingPacking

/-! # A 32-incidence budget for supported fours on a four-pentagon wall

Four convex pentagons with the anchor chord as their first edge suffice.
The relative angular orders at the two anchors exchange the third and
fourth flanks. The orientations among the other triples are free.
-/
namespace E107WindowWall
open Finset E107RationalWall E107RealWallEdge E107MutationWall
open E107ArbitraryOldCoverage (compulsory_old_four)
open E107MutationSaturation (Point)
open E107OpposedTriples (Positive)
open E107WallInterpolation (place old_turn)
open E107RealIntervalCoverage (Reaches)
open E107TotalOldCrossings (fourHits four_row_bounds)
open E107CrossingPacking (CrossingWall SupportedFour FourCap)
open E107WindowIncidence (gate Covers window row)
open E107CrossingWindowGeometry (label swapRank)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)
noncomputable section

private def mid : Fin 4 → Fin 17 := ![1,4,7,11]

/-- Points of the seed in stationary order: the two anchors followed by the flanks. -/
def seed {m : ℕ} (W : CrossingWall m) : I → Point :=
  Fin.cases (place W.x W.y W.c) (Fin.cases (place W.x W.y W.a) (place W.x W.y ∘ W.P))

/-- The geometric inputs beyond the ordinary single-crossing wall hypotheses. -/
structure FourPentagons {m : ℕ} (W : CrossingWall m) : Prop where
  far : ∀ i j, swapRank i < swapRank j →
    0 < turn W.b false (W.x,W.y,W.v) W.a (W.P i) (W.P j)
  convex : ∀ g, Positive ![place W.x W.y W.c, place W.x W.y W.a,
    place W.x W.y (W.P (gate g).1), place W.x W.y (W.P (mid g)), place W.x W.y (W.P (gate g).2)]

/-- Every realization of the fourteen-sign family meets these weaker hypotheses. -/
theorem four_pentagons_of_fit {m : ℕ} (W : CrossingWall m) {s : Word} (fit : Fits (seed W) s) :
    FourPentagons W := by
  constructor
  · intro i j ij
    rw [old_turn]
    exact E107ResidualPentagons.far_order fit (label i) (label j) (by dsimp [label]; omega)
      (by dsimp [label]; omega) (E107CrossingWindowGeometry.rank_conversion i j ij)
  · intro g
    have eq : E107ResidualPentagons.pentagon (seed W) (E107ResidualPentagons.front g) =
        ![place W.x W.y W.c, place W.x W.y W.a, place W.x W.y (W.P (gate g).1),
          place W.x W.y (W.P (mid g)), place W.x W.y (W.P (gate g).2)] := by
      fin_cases g <;> rfl
    exact eq ▸ E107ResidualPentagons.front_positive fit g

private theorem add_discard {α : Type*} [Fintype α] [DecidableEq α] (d : α) (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card ≤ ((univ.erase d).filter p).card + 1 := by
  have subset : univ.filter p ⊆ insert d ((univ.erase d).filter p) := by
    intro i hi
    by_cases e : i=d
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,(mem_filter.mp hi).2⟩)
  exact (card_le_card subset).trans (card_insert_le _ _)

set_option maxHeartbeats 1000000 in
/-- Every actual supported old four receives at most 32 crossings in a
configuration that has neither a survivor nor a replacement. -/
theorem four_cap {m : ℕ} (W : CrossingWall m) (shape : FourPentagons W) : FourCap W 32 := by
  classical
  intro Q absent
  let D := turn W.b false (W.x,W.y,W.v)
  let M (j : Fin 4) := univ.filter fun i : Fin 17 => Reaches D W.c W.a (W.P i) (Q.labels j)
  have byRow (i : Fin 17) : row M i = fourHits W.c W.a D (W.P i) Q.labels := by
    ext j
    simp [row,M,fourHits]
  have windows (j : Fin 4) : ∃ l r, M j = window l r := by
    exact E107CrossingWindowGeometry.turn_window (z := Q.labels j) W.P (M j) (fun i => by simp [M,D])
      W.side (mem_filter.mp (Q.ground j)).2 W.first shape.far
  have exclusive (g : Fin 4) (j k : Fin 4) (ne : j≠k) (one : Covers g (M j)) (two : Covers g (M k)) : False := by
    have cap := E107LostCorePentagons.capacity_for_pentagon W.order W.ab W.bc W.single (shape.convex g)
      ⟨W.stationary _,W.stationary _,W.stationary _⟩ Q.labels Q.ground Q.first Q.second absent
    have hit (z : Fin 4) (h : Covers g (M z)) : E107LostCorePentagons.EndHits D W.c W.a
        (W.P (gate g).1) (W.P (gate g).2) (Q.labels z) :=
      ⟨(mem_filter.mp h.1).2,(mem_filter.mp h.2).2⟩
    exact ne (card_le_one.mp cap _ (mem_filter.mpr ⟨mem_univ _,hit j one⟩) _
      (mem_filter.mpr ⟨mem_univ _,hit k two⟩))
  obtain ⟨short,_,triples⟩ := four_row_bounds W.order W.ab W.bc W.rise W.positive W.single
    W.P W.discard W.stationary W.side W.first W.second Q.labels Q.ground Q.first Q.second Q.hexagon absent
  have notFull (i : Fin 17) : (row M i).card ≤ 3 := by rw [byRow]; exact short i
  have few : (univ.filter fun i => 3 ≤ (row M i).card).card ≤ 3 := by
    have below : ((univ.erase W.discard).filter fun i => 3 ≤ (row M i).card).card ≤ 2 := by
      simpa only [byRow] using triples
    have all := add_discard W.discard (fun i => 3 ≤ (row M i).card)
    exact all.trans (Nat.add_le_add_right below 1)
  have total := E107WindowIncidence.four_window_bound M windows exclusive notFull few
  calc
    ∑ i, (W.reached i ∩ Q.vertices).card = ∑ i, (row M i).card := by
      apply sum_congr rfl
      intro i _
      rw [byRow]
      exact (E107CrossingPacking.four_hits_card W Q i).symm
    _ = ∑ j, (M j).card := E107WindowIncidence.sum_rows M
    _ ≤ 32 := total

/-- A legal wall with a preexisting heptagon has a common or newly
convex seven whenever at least 186 of the 221 cross-side segments meet
the open chord. No angular order on the thirteen old points is assumed. -/
theorem total_186 {m : ℕ} (W : CrossingWall m) (shape : FourPentagons W) (many : 186 ≤ W.crossings)
    (prior : ∃ S, S.card=7 ∧ Polygon W.b (W.x,W.y,W.v) S) : W.outcome := by
  obtain ⟨S,size,hept⟩ := prior
  by_cases contained : ({W.a,W.b,W.c} : Finset (Fin m)) ⊆ S
  · obtain ⟨Z,ground,front,back,hex⟩ := compulsory_old_four W.order W.ab W.bc W.rise W.positive W.single
      size contained hept
    exact E107CrossingPacking.one_four_186 W (four_cap W shape) ⟨Z,ground,front,back,hex⟩ many
  · obtain ⟨p,q,wall,_,old,new⟩ := rational_model W.order W.ab W.bc W.rise W.positive W.single
    exact Or.inl ⟨S,size,hept,(new S).mpr ((convex_unchanged wall.single (subset_univ S) contained).mp
      ((old S).mp hept))⟩

/-- Two disjoint supported fours leave only five unrestricted old points. -/
theorem two_fours_150 {m : ℕ} (W : CrossingWall m) (shape : FourPentagons W)
    (Q : Fin 2 → SupportedFour W) (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 150 ≤ W.crossings) : W.outcome :=
  E107CrossingPacking.two_disjoint_150 W (four_cap W shape) Q disjoint many

/-- Three disjoint supported fours leave only one unrestricted old point. -/
theorem three_fours_114 {m : ℕ} (W : CrossingWall m) (shape : FourPentagons W)
    (Q : Fin 3 → SupportedFour W) (disjoint : Pairwise fun i j => Disjoint (Q i).vertices (Q j).vertices)
    (many : 114 ≤ W.crossings) : W.outcome :=
  E107CrossingPacking.three_disjoint_114 W (four_cap W shape) Q disjoint many

/-- A fractional perfect cover of the thirteen old points by supported
fours bounds the total number of crossings on a losing wall by 104. -/
theorem covered_105 {m h : ℕ} (W : CrossingWall m) (shape : FourPentagons W)
    (Q : Fin h → SupportedFour W) (w : Fin h → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (perfect : ∀ z ∈ W.old, E107CrossingPacking.load (fun i => (Q i).vertices) w z = 1)
    (many : 105 ≤ W.crossings) : W.outcome :=
  E107CrossingPacking.fractional_cover_105 W (four_cap W shape) Q w nonneg perfect many

#print axioms four_pentagons_of_fit
#print axioms four_cap
#print axioms total_186
#print axioms two_fours_150
#print axioms three_fours_114
#print axioms covered_105
end
end E107WindowWall
