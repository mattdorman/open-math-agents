import CrossingCapacityWalls
import RankedCrossingCapacity

/-! # Sharp physical crossing capacities on the original 32 points

The two attaining configurations have the prescribed nineteen-point
order type, ordinary positions, and thirteen points across the chord in
increasing angular order. Exactly three incidences are outside the eleven
exceptions. The unmarked maximum is twelve. Requiring a crossing at the
first swapped flank lowers the maximum to ten.
-/
namespace E107SharpRankedCrossingCapacity
open Finset E107StationaryLabels E107CrossingCapacityWalls
open E107StationaryCrossingExceptions (SortedOld stationaryExceptions outside_count_lift)
open E107MutationSaturation (Point)
open E107CrossingCapacityExamples (point seven matches_seed stationary_side attained common_cycle)
open E107WallInterpolation (place old_turn)
open scoped Classical

noncomputable def drawing (ten : Bool) : FixedLabel→Point := point ten false ∘ full

def cycle : Fin 7 → FixedLabel := down ∘ seven

theorem intrinsic_cycle (ten : Bool) : ConvexIndependent ℝ (drawing ten ∘ cycle) := by
  have labels : ∀ i, full (down (seven i))=seven i := by decide +kernel
  have eq : drawing ten ∘ cycle = point ten false ∘ seven := by
    funext i; simp only [drawing,cycle,Function.comp_apply,labels]
  rw [eq];exact common_cycle ten false

/-- Both exact controls satisfy the geometric hypotheses after deleting
the moving vertex. The condition on flank 4 is witnessed by old label 19. -/
theorem attainers (ten : Bool) : Matches (drawing ten) ∧ General (drawing ten) ∧
    Opposite (drawing ten) ∧ SortedOld (drawing ten) ∧
    (crossingPairs (drawing ten) \ stationaryExceptions).card=3 ∧
    (ten=true → ((4:FixedLabel),(19:FixedLabel))∈crossingPairs (drawing ten)) ∧
    (crossingPairs (drawing ten)).card=(if ten then 10 else 12) := by
  have same (i) : point ten false (full i)=drawing ten i := rfl
  have full_inj : Function.Injective full :=
    fun i j eq=>(down_full i).symm.trans ((congrArg down eq).trans (down_full j))
  have seedIdx : ∀ i : FixedLabel, i.val<19 → (full i).val<19 := by decide +kernel
  have increasing : ∀i j : FixedLabel, i<j → full i<full j := by decide +kernel
  have old:=stationary_side ten
  have counts:=attained ten
  refine ⟨?_,?_,?_,?_,(outside_count_lift same).trans counts.2,?_,(lift_count same).symm.trans counts.1⟩
  · intro i j k hi hj hk ref
    exact matches_seed ten false _ _ _ (seedIdx i hi) (seedIdx j hj) (seedIdx k hk) ref
  · intro i j k ij ik jk
    have regular := (E107ManyWedgeWall.regular (single ten) _ _ _
      ((embed ten).injective.ne (full_inj.ne ij)) ((embed ten).injective.ne (full_inj.ne ik))
      ((embed ten).injective.ne (full_inj.ne jk))).1
    change E107MutationSaturation.orient (point ten false (full i)) (point ten false (full j))
      (point ten false (full k))≠0
    rw [←prior_points]
    exact (old_turn (embed ten 19) (x ten) (y ten) (v ten) ..) ▸ regular
  · intro z ez
    exact old.2.1 _ ((full_old z).mpr ez)
  · intro i j ei ij
    exact old.2.2 _ _ ((full_old i).mpr ei) (increasing i j ij)
  · rintro rfl
    exact mem_crossingPairs.mpr ⟨by decide,by decide,E107CrossingCapacityExamples.first_twin_active⟩

/-- Attainable totals for this prescribed stationary signature and budget. -/
def totals (requireFour : Bool) : Set ℕ := {n | ∃ p : FixedLabel→Point,
  Matches p ∧ General p ∧ Opposite p ∧ SortedOld p ∧
  (crossingPairs p \ stationaryExceptions).card ≤ 3 ∧
  (requireFour=true → ∃ z, (4,z)∈crossingPairs p) ∧ (crossingPairs p).card=n}

/-- The maximum over actual ordinary 32-point configurations is twelve,
or ten when the first swapped flank must meet the open chord. -/
theorem exact_maximum (requireFour : Bool) : IsGreatest (totals requireFour) (if requireFour then 10 else 12) := by
  refine ⟨?_,?_⟩
  · obtain ⟨seed,gp,lo,ranked,paid,first,total⟩:=attainers requireFour
    exact ⟨drawing requireFour,seed,gp,lo,ranked,paid.le,fun req=>⟨19,first req⟩,total⟩
  · rintro n ⟨p,seed,_,lo,ranked,paid,first,hits⟩
    obtain ⟨general,marked⟩:=E107RankedCrossingCapacity.stationary_bounds p seed lo ranked paid
    rw [←hits]
    cases requireFour
    · exact general
    · exact marked (first rfl)

#print axioms intrinsic_cycle
#print axioms attainers
#print axioms exact_maximum
end E107SharpRankedCrossingCapacity
