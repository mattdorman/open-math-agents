import StationaryWitnessTransport

/-! # Exact crossing counts when a spare label is inserted or old labels are sorted

A crossing is indexed by its flank and its opposite point. Coincident
intersection locations of several open segments still give distinct pairs.
-/
namespace E107StationaryLabels
open Finset EuclideanGeometry
open E107ZeroCrossing (Label Wing Extra Ordinary)
open E107OneCrossing (crossings Crosses mem_crossings FixesSeed old_iff)
open E107RegisteredInsertion (coordinates)
open scoped Classical

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- The crossed open segments among the seventeen-by-thirteen stationary pairs. -/
noncomputable def crossingPairs (p : FixedLabel → V) : Finset (FixedLabel × FixedLabel) :=
  univ.filter fun rz => Flank rz.1 ∧ Old rz.2 ∧
    ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p rz.1) (p rz.2))

theorem mem_crossingPairs {p : FixedLabel → V} {r z : FixedLabel} :
    (r,z) ∈ crossingPairs p ↔ Flank r ∧ Old z ∧
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) := by
  simp [crossingPairs]

def fullEmbedding : FixedLabel ↪ Label :=
  ⟨full,fun i j h => ((down_full i).symm.trans (congrArg down h)).trans (down_full j)⟩

/-- Inserting any point at the spare label leaves exactly the same crossed segments. -/
theorem lift_pairs {p : FixedLabel → V} {q : Label → V} (same : ∀ i, q (full i)=p i) :
    (crossingPairs p).map (fullEmbedding.prodMap fullEmbedding) = crossings q := by
  have first : q 0 = p 0 := same 0
  have second : q 1 = p 1 := same 1
  have hit (r z : FixedLabel) : (full r,full z) ∈ crossings q ↔ (r,z) ∈ crossingPairs p := by
    simp only [mem_crossings,mem_crossingPairs,full_flank,full_old,Crosses,first,second,same]
  ext ⟨r,z⟩
  constructor
  · intro belongs
    obtain ⟨⟨a,b⟩,inside,eq⟩ := mem_map.mp belongs
    change (full a,full b)=(r,z) at eq
    exact eq ▸ (hit a b).mpr inside
  · intro belongs
    obtain ⟨wr,ez,_⟩ := mem_crossings.mp belongs
    have fr := full_down r (by rintro rfl; exact (by decide : ¬Wing 19) wr)
    have fz := full_down z (by rintro rfl; exact (by decide : ¬Extra 19) ez)
    exact mem_map.mpr ⟨(down r,down z),(hit _ _).mp (by simpa only [fr,fz] using belongs),Prod.ext fr fz⟩

theorem lift_count {p : FixedLabel → V} {q : Label → V} (same : ∀ i, q (full i)=p i) :
    (crossings q).card=(crossingPairs p).card := by rw [←lift_pairs same,card_map]

/-- Relabeling just the opposite points permutes the incidence pairs bijectively. -/
theorem sorted_count (p : Label → V) {π : Equiv.Perm Label} (fixes : FixesSeed π) :
    (crossings (p ∘ π)).card=(crossings p).card := by
  apply card_equiv ((Equiv.refl Label).prodCongr π)
  rintro ⟨r,z⟩
  change (r,z) ∈ crossings (p ∘ π) ↔ (r,π z) ∈ crossings p
  rw [mem_crossings,mem_crossings,old_iff fixes]
  by_cases wr : Wing r
  · simp only [Crosses,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),fixes r (by omega)]
  · simp only [wr,false_and]

theorem registered_pairs (p : FixedLabel → ℝ²) : crossingPairs (coordinates ∘ p)=crossingPairs p := by
  have segment (a b : ℝ²) : coordinates '' openSegment ℝ a b = openSegment ℝ (coordinates a) (coordinates b) :=
    image_openSegment ℝ coordinates.toLinearMap.toAffineMap a b
  ext ⟨r,z⟩
  simp only [mem_crossingPairs,Function.comp_apply,←segment,Set.disjoint_image_iff coordinates.injective]

#print axioms lift_pairs
#print axioms lift_count
#print axioms sorted_count
#print axioms registered_pairs
end E107StationaryLabels
