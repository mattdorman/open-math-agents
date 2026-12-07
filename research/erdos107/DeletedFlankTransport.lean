import DeletedFlankCrossings

/-! # A supported orientation theorem descends to 31 real points

One angular numbering is enough to test the eleven exceptions. The
seven witnesses are returned in the input numbering. A 32nd point,
or two arbitrary outside points, may be introduced afterward.
-/
namespace E107DeletedFlank
open Finset EuclideanGeometry
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107DeletedSupport (RetainedOrder Witness omitted)
open E107RegisteredInsertion (coordinates)
open scoped Classical

def OrderedBound (n : ℕ) : Prop := ∀q : Label → Point,
  RetainedOrder q → Ordinary q → Above q → Below q → Ordered q →
  (E107OneCrossing.crossings q \ E107UnqueriedCrossingPairs.exceptionPairs).card≤n → Witness omitted q

theorem sorted_of_bound {n : ℕ} (force : OrderedBound n) (p : I → Point)
    (seed : Matches p) (gp : General p) (lo : Opposite p) (sort : Sorted p)
    (few : (crossingPairs p \ exceptions).card≤n) : HasSeven p := by
  obtain ⟨q,reg,same,hi8,sides⟩ := extend p gp lo
  have hi := lift_high same seed hi8
  have low := lift_low same lo
  have charged := lift_charged same hi low (fun z old => (sides z old).1)
  exact restrict_witness same (force q (lift_order same seed) reg hi low (lift_sorted same sort) (charged.trans_le few))

theorem ranked_of_bound {n : ℕ} (force : OrderedBound n) (p : I → Point)
    (seed : Matches p) (gp : General p) (lo : Opposite p) (few : RankedAt n p) : HasSeven p := by
  obtain ⟨π,keeps,sort,count⟩ := few
  have seed' : Matches (p ∘ π) := by
    intro i j k hi hj hk nz
    simpa only [Function.comp_apply,keeps i hi,keeps j hj,keeps k hk] using seed i j k hi hj hk nz
  have gp' : General (p ∘ π) := fun _ _ _ ij ik jk => gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk)
  have lo' : Opposite (p ∘ π) := by
    intro z ez
    simpa only [Function.comp_apply,keeps 0 (by decide),keeps 1 (by decide)] using lo (π z) ((old_iff keeps z).mpr ez)
  obtain ⟨g,⟨j,old⟩,convex⟩ := sorted_of_bound force (p ∘ π) seed' gp' lo' sort count
  exact ⟨π ∘ g,⟨j,(old_iff keeps _).mpr old⟩,convex⟩

theorem total_of_bound {n : ℕ} (force : OrderedBound n) (p : I → Point)
    (seed : Matches p) (gp : General p) (lo : Opposite p) (few : (crossingPairs p).card≤n) : HasSeven p :=
  ranked_of_bound force p seed gp lo (ranked_of_total p gp lo few)

theorem planar_set {p : I → Point} (found : HasSeven p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point) ∧ ∃ i, Old i ∧ p i∈H := by
  classical
  obtain ⟨g,⟨j,old⟩,convex⟩ := found
  let H := univ.image (p ∘ g)
  have eq : (H : Set Point)=Set.range (p ∘ g) := by simp [H,Function.comp_def]
  refine ⟨H,?_,by simp [H,card_image_of_injective _ convex.injective],eq ▸ convex.range,
    g j,old,mem_image_of_mem (p ∘ g) (mem_univ j)⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact mem_image_of_mem p (mem_univ _)

theorem registered_crossings (p : I → ℝ²) : crossingPairs (coordinates ∘ p)=crossingPairs p := by
  have mapped (u v : ℝ²) : coordinates '' openSegment ℝ u v=openSegment ℝ (coordinates u) (coordinates v) :=
    image_openSegment ℝ coordinates.toLinearMap.toAffineMap u v
  ext ⟨r,z⟩
  simp only [member,Cross,Function.comp_apply,←mapped,Set.disjoint_image_iff coordinates.injective]

def EuclideanRanked (n : ℕ) (p : I → ℝ²) : Prop :=
  ∃ π : Equiv.Perm I, Fixes π ∧ Sorted (coordinates ∘ p ∘ π) ∧ (crossingPairs (p ∘ π) \ exceptions).card≤n

theorem registered_of_bound {n : ℕ} (force : OrderedBound n) (p : I → ℝ²)
    (seed : Matches (coordinates ∘ p)) (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (few : EuclideanRanked n p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H := by
  obtain ⟨π,keeps,sort,count⟩ := few
  have ranked : RankedAt n (coordinates ∘ p) :=
    ⟨π,keeps,sort,(registered_crossings (p ∘ π)).symm ▸ count⟩
  obtain ⟨g,new,polygon⟩ := ranked_of_bound force _ seed gp lo ranked
  exact E107JointInsertion.registered_witness (base:=18) new polygon

/-- An arbitrary point at stationary-32 label 8 is absent from the
selected seven labels, even if that outside point is degenerate. -/
theorem add_flank (p : E107StationaryLabels.FixedLabel → Point) (found : HasSeven (p ∘ keep)) :
    ∃ g : Fin 7 → E107StationaryLabels.FixedLabel, (∀i, g i≠8) ∧
      (∃j, E107StationaryLabels.Old (g j)) ∧ ConvexIndependent ℝ (p ∘ g) := by
  obtain ⟨g,⟨j,old⟩,poly⟩ := found
  exact ⟨keep ∘ g,fun i => (by decide +kernel : ∀ i : I, keep i≠8) _,
    ⟨j,(by decide +kernel : ∀ i : I, Old i → E107StationaryLabels.Old (keep i)) _ old⟩,poly⟩

/-- The very same seven labels tolerate arbitrary, simultaneous changes
of both outside points. Neither outside label enters the premises. -/
theorem add_two (p : Label → Point) (found : HasSeven (p ∘ full)) :
    ∃ g : Fin 7 → Label, (∀ i, Kept (g i)) ∧ (∃j, E107ZeroCrossing.Extra (g j)) ∧
      ∀ q : Label → Point, (∀ i, Kept i → q i=p i) → ConvexIndependent ℝ (q ∘ g) := by
  obtain ⟨g,⟨j,old⟩,poly⟩ := found
  refine ⟨full ∘ g,fun i => full_kept _,⟨j,(full_old _).mpr old⟩,?_⟩
  intro q same
  have eq : q ∘ (full ∘ g)=(p ∘ full) ∘ g := funext fun i => same _ (full_kept (g i))
  exact eq ▸ poly

#print axioms sorted_of_bound
#print axioms ranked_of_bound
#print axioms total_of_bound
#print axioms registered_of_bound
#print axioms add_flank
#print axioms add_two
end E107DeletedFlank
