import TenObserverInsertion
import ThreeCrossingSharp

/-! # Three is the sharp minimum for an avoiding eleventh insertion

The ten designated old points and nineteen seed labels retain their
full order type. The three-crossing control supplies the minimum in the
real plane with opposite placement and ordinary positions.
-/
namespace E107TenObserverGate
open Finset
open E107MutationSaturation (Point orient)
open E107ThreeCrossingSharp (stationary coords)
open E107WedgeTen (afterPoint pt plane zdet)
open scoped Classical

noncomputable def crossingSet (p : Label→Point) : Finset Label := univ.filter (fun i=>Wing i ∧ Crosses p i)

/-- Two physical crossings at most cannot accommodate an avoiding insertion. -/
theorem at_most_two {p : Label→Point} (same : MatchesTen p) (gp : Ordinary p)
    (lo : orient (p 0) (p 1) (p 29)<0) (few : (crossingSet p).card≤2) : Witness p := by
  by_contra no
  have first:= (avoiding_prefix same gp lo no).1
  have sub : ({2,3,4}:Finset Label)⊆crossingSet p := by
    intro i hi
    have test : ∀ i : Label, i∈({2,3,4}:Finset Label) → Wing i ∧ i ≤ 4 := by decide +kernel
    obtain ⟨wing,bound⟩:=test i hi
    exact mem_filter.mpr ⟨mem_univ _,wing,first i wing bound⟩
  have := card_le_card sub
  have count : ({2,3,4}:Finset Label).card=3 := by decide
  omega

private theorem reference_check : ∀ i : Label, i.val<29 → coords i=afterPoint (original i) := by decide +kernel
private theorem point_cast (i j k : Label) : orient (stationary i) (stationary j) (stationary k) =
    (zdet (coords i) (coords j) (coords k):ℝ) := E107WedgeTen.cast_det _ _ _

theorem sharp_signature : MatchesTen stationary := by
  intro i j k hi hj hk nz
  rw [point_cast,reference_check i hi,reference_check j hj,reference_check k hk]
  exact mul_self_pos.mpr (by exact_mod_cast nz)

set_option maxHeartbeats 0 in
private theorem numeric : (∀ i j k : Label, i≠j → i≠k → j≠k → zdet (coords i) (coords j) (coords k)≠0) ∧
    zdet (coords 0) (coords 1) (coords 29)<0 ∧ ∀ i : Label, Wing i → 0<zdet (coords 0) (coords 1) (coords i) ∧
      ((zdet (coords 0) (coords i) (coords 29)<0 ∧ 0<zdet (coords 1) (coords i) (coords 29)) ↔
        i∈({2,3,4}:Finset Label)) := by decide +kernel

theorem sharp_example : Ordinary stationary ∧ orient (stationary 0) (stationary 1) (stationary 29)<0 ∧
    crossingSet stationary={2,3,4} ∧ ¬Witness stationary := by
  have below : orient (stationary 0) (stationary 1) (stationary 29)<0 := by rw [point_cast]; exact_mod_cast numeric.2.1
  refine ⟨?_,below,?_,?_⟩
  · intro i j k ij ik jk;rw [point_cast];exact_mod_cast numeric.1 i j k ij ik jk
  · ext i
    constructor
    · intro h
      obtain ⟨wi,hit⟩:=(mem_filter.mp h).2
      obtain ⟨hi,cmp⟩:=numeric.2.2 i wi
      have above : 0<orient (stationary 0) (stationary 1) (stationary i) := by rw [point_cast];exact_mod_cast hi
      have s:=(E107ZeroCrossing.segments_meet_iff above below).mp hit
      change orient _ _ _<0 ∧ 0<orient _ _ _ at s
      simp only [point_cast,Int.cast_lt_zero,Int.cast_pos] at s
      exact cmp.mp s
    · intro early
      have test : ∀ i : Label, i∈({2,3,4}:Finset Label) → Wing i := by decide +kernel
      have wi:=test i early
      obtain ⟨hi,cmp⟩:=numeric.2.2 i wi
      have above : 0<orient (stationary 0) (stationary 1) (stationary i) := by rw [point_cast];exact_mod_cast hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,wi,(E107ZeroCrossing.segments_meet_iff above below).mpr ?_⟩
      simpa only [E107RealIntervalCoverage.Reaches,point_cast,Int.cast_lt_zero,Int.cast_pos] using cmp.mpr early
  · rintro ⟨g,_,_,ind⟩
    apply E107ThreeCrossingSharp.no_stationary_seven
    refine ⟨univ.image (stationary ∘ g),?_,?_,?_⟩
    · intro v hv
      obtain ⟨j,_,rfl⟩:=mem_image.mp hv
      exact mem_image_of_mem stationary (mem_univ (g j))
    · rw [card_image_of_injective _ ind.injective,card_univ,Fintype.card_fin]
    · have eq : (univ.image (stationary ∘ g) : Set Point)=Set.range (stationary ∘ g) := by
        ext a
        constructor
        · intro ha
          obtain ⟨j,_,eq⟩:=mem_image.mp (show a∈univ.image (stationary ∘ g) from ha)
          exact ⟨j,eq⟩
        · rintro ⟨j,rfl⟩; exact mem_image_of_mem _ (mem_univ j)
      rw [eq]; exact ind.range

/-- The exact physical minimum is attained by labels 2,3,4 at the reference insertion. -/
theorem exact_minimum : IsLeast {n : ℕ | ∃ p : Label→Point, MatchesTen p ∧ Ordinary p ∧
    orient (p 0) (p 1) (p 29)<0 ∧ ¬Witness p ∧ (crossingSet p).card=n} 3 := by
  obtain ⟨gp,lo,count,avoids⟩:=sharp_example
  refine ⟨⟨stationary,sharp_signature,gp,lo,avoids,?_⟩,?_⟩
  · rw [count];decide
  · rintro n ⟨p,same,ordinary,below,no,rfl⟩
    exact Nat.le_of_not_lt (fun h => no (at_most_two same ordinary below (by omega)))

#print axioms at_most_two
#print axioms sharp_signature
#print axioms sharp_example
#print axioms exact_minimum
end E107TenObserverGate
