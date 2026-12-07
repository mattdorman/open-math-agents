import StationaryCrossingExceptions
import StationaryWallWitness
import WedgeTenData

/-! # Two or three full columns of crossing segments

In two neighboring drawings, every active observer crosses the open chord
from every one of the seventeen flanks. They differ at one stationary
vertex. The same seed and moving point apply in both. The angularly
sorted active labels are the final two or three old labels.
-/
namespace E107FullObserverColumns
open Finset E107ZeroCrossing E107OneCrossing
open E107MutationSaturation (Point orient convex_of_order)
open E107StationaryLabels (FixedLabel full crossingPairs)
open E107StationaryCrossingExceptions (SortedOld)
open E107WedgeTen (afterPoint beforePoint plane zdet)
open scoped Classical

/-- The active observers are infinitesimally separated on a concave
parabola about the point of the earlier one-full-column example. -/
def raw (three moved : Bool) (i : Label) : ℤ×ℤ :=
  if i.val<19 then afterPoint i else if i=19 then
    (if moved then afterPoint 32 else beforePoint 32) else
  if (if three then 30 else 31) ≤ i.val then
    let j : ℤ := 32-(i.val:ℤ)
    (-35427271139737016*10^44+j*10^24,6*10^44-j*j)
  else if three then afterPoint (Fin.ofNat 33 (if i=20 then 19 else i.val+2))
  else afterPoint (Fin.ofNat 33 (if i.val≤21 then i.val-1 else i.val+1))

noncomputable def point (three moved : Bool) : Label→Point := plane ∘ raw three moved
noncomputable def cloud (three : Bool) : FixedLabel→Point := point three false ∘ full

def D (three moved : Bool) (i j k : Label) := zdet (raw three moved i) (raw three moved j) (raw three moved k)
theorem castD (three moved : Bool) (i j k : Label) :
    orient (point three moved i) (point three moved j) (point three moved k)=(D three moved i j k:ℝ) :=
  E107WedgeTen.cast_det _ _ _

def seven (three : Bool) : Fin 7→Label :=
  if three then ![2,3,4,0,30,31,1] else ![2,3,4,0,31,32,1]
def active (three : Bool) : Finset FixedLabel :=
  if three then {29,30,31} else {30,31}
def flanks : Finset FixedLabel := univ.filter E107StationaryLabels.Flank

set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false

private theorem reference_data : ∀ i : Label, i.val<19 →
    afterPoint i=E107ManyWedgeCertificate.coordinate E107ZeroCrossingSources.coords i := by decide +kernel

theorem signature (three moved : Bool) : E107ZeroCrossingSeed.MatchesSeed (point three moved) := by
  intro i j k hi hj hk ne
  rw [castD]
  have equal : D three moved i j k = E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords i j k := by
    simp only [D,raw,if_pos hi,if_pos hj,if_pos hk,reference_data i hi,reference_data j hj,reference_data k hk,
      E107ManyWedgeCertificate.referenceTurn,zdet]
  rw [equal]
  exact mul_self_pos.mpr (by exact_mod_cast ne)

private theorem checks (three : Bool) :
    (∀ z : Label, Extra z → D three false 0 1 z < 0) ∧
    (∀ z w : Label, Extra z → z<w → 0 < D three false 0 z w) ∧
    (∀ r z : FixedLabel, E107StationaryLabels.Flank r → E107StationaryLabels.Old z →
      ((D three false 0 (full r) (full z)<0 ∧ 0<D three false 1 (full r) (full z)) ↔ z∈active three)) ∧
    (∀ z : FixedLabel, z∈active three → E107StationaryLabels.Old z) ∧
    (∀ moved i j k, i<j → j<k → 0<D three moved (seven three i) (seven three j) (seven three k)) := by
  cases three <;> decide +kernel

theorem side_order (three : Bool) : Below (point three false) ∧ Ordered (point three false) := by
  refine ⟨?_,?_⟩
  · intro z ez; rw [castD];exact_mod_cast (checks three).1 z ez
  · intro z w ez zw; rw [castD];exact_mod_cast (checks three).2.1 z w ez zw

/-- The two physical crossing sets attain the entire corresponding rectangles. -/
theorem crossing_rectangle (three : Bool) : crossingPairs (cloud three)=flanks ×ˢ active three := by
  ext ⟨r,z⟩
  simp only [E107StationaryLabels.mem_crossingPairs,mem_product,flanks,mem_filter,mem_univ,true_and]
  by_cases flank : E107StationaryLabels.Flank r
  · have both (old : E107StationaryLabels.Old z) :
        (¬Disjoint (openSegment ℝ (cloud three 0) (cloud three 1))
          (openSegment ℝ (cloud three r) (cloud three z))) ↔ z∈active three := by
      have hi:=E107ZeroCrossingSeed.above_of_seed (signature three false) (full r) ((E107StationaryLabels.full_flank r).mpr flank)
      have lo:=(side_order three).1 (full z) ((E107StationaryLabels.full_old z).mpr old)
      change (¬Disjoint (openSegment ℝ (point three false 0) (point three false 1))
        (openSegment ℝ (point three false (full r)) (point three false (full z)))) ↔ _
      rw [segments_meet_iff hi lo]
      simp only [E107RealIntervalCoverage.Reaches,castD,Int.cast_lt_zero,Int.cast_pos]
      exact (checks three).2.2.1 r z flank old
    constructor
    · rintro ⟨_,old,hit⟩;exact ⟨flank,(both old).mp hit⟩
    · rintro ⟨_,member⟩
      have old:=(checks three).2.2.2.1 z member
      exact ⟨flank,old,(both old).mpr member⟩
  · simp [flank]

theorem active_endpoints (three : Bool) : (crossingPairs (cloud three)).image Prod.snd=active three := by
  rw [crossing_rectangle]
  ext z
  constructor
  · intro hz
    obtain ⟨⟨r,w⟩,hw,rfl⟩:=mem_image.mp hz
    exact (mem_product.mp hw).2
  · intro hz
    exact mem_image.mpr ⟨(2,z),mem_product.mpr ⟨(by decide : (2:FixedLabel)∈flanks),hz⟩,rfl⟩

theorem full_counts (three : Bool) : (crossingPairs (cloud three)).card=(if three then 51 else 34) ∧
    ((crossingPairs (cloud three)).image Prod.snd).card=(if three then 3 else 2) := by
  rw [active_endpoints,crossing_rectangle,card_product]
  cases three <;> decide +kernel

theorem common_cycle (three moved : Bool) : ConvexIndependent ℝ (point three moved ∘ seven three) := by
  apply convex_of_order
  intro i j k ij jk
  change 0<orient (point three moved (seven three i)) (point three moved (seven three j)) (point three moved (seven three k))
  rw [castD];exact_mod_cast (checks three).2.2.2.2 moved i j k ij jk

theorem stationary_seven (three : Bool) : E107StationaryLabels.HasSeven (cloud three) := by
  refine ⟨E107StationaryLabels.down ∘ seven three,⟨4,?_⟩,?_⟩
  · cases three <;> decide +kernel
  · have restored : ∀ i, full (E107StationaryLabels.down (seven three i))=seven three i := by cases three <;> decide +kernel
    have eq : cloud three ∘ (E107StationaryLabels.down ∘ seven three) = point three false ∘ seven three := by
      funext i; simp only [Function.comp_apply,cloud,restored]
    rw [eq];exact common_cycle three false

#print axioms signature
#print axioms side_order
#print axioms crossing_rectangle
#print axioms active_endpoints
#print axioms full_counts
#print axioms common_cycle
#print axioms stationary_seven
end E107FullObserverColumns
