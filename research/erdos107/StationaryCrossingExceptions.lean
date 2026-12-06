import UnqueriedCrossingPairs
import TwoCrossingPhysicalPrefix
import TwoCrossingSourceMatch
import StationaryCountWall

/-! # Two crossings beyond the eleven unqueried observer ranks

The thirteen opposite points are numbered by angular order at anchor 0.
Crossings on eleven specified flank/rank pairs may be discarded when
testing the two-crossing bound. The proof reuses the existing
stationary two-crossing refutation. -/
namespace E107StationaryCrossingExceptions
open Finset EuclideanGeometry
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107ZeroCrossingSeed (MatchesSeed)
open E107OneCrossing (crossings)
open E107NormalizedInsertion (actual)
open E107SingleCrossingInsertion (values)
open E107TwoCrossingCounter (mismatches AtMostTwo)
open E107TwoCrossingInsertion (segment RegularMixed)
open E107TwoCrossSources (geometryPrefix demandRules)
open E107UnqueriedCrossingPairs (exceptionPairs exceptions patched)
open E107SupportedConvexSeven (Witness)
open E107StationaryLabels (FixedLabel Old Matches General Opposite HasSeven crossingPairs)
open E107RegisteredInsertion (coordinates)
open scoped Classical

/-- Precisely the nonexceptional physical crossings remain after the sign patch. -/
theorem patched_count (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p) :
    (mismatches (patched (values E107TwoCrossSources.ordinary.variables (actual p)))).card =
      ((crossings p) \ exceptionPairs).card := by
  let v := values E107TwoCrossSources.ordinary.variables (actual p)
  have reg : RegularMixed p := fun r z wr ez => gp 0 r z
    (by rintro rfl; exact (by decide : ¬E107ZeroCrossing.Wing 0) wr)
    (by rintro rfl; exact (by decide : ¬E107ZeroCrossing.Extra 0) ez)
    (by rintro rfl;have := wr.2;unfold E107ZeroCrossing.Extra at ez;omega)
  have real := E107TwoCrossingInsertion.mismatch_segments
    (E107SingleCrossingInsertion.grid_of_check E107TwoCrossSources.crossing_grid) p reg hi lo
  have result : (mismatches (patched v)).map segment = crossings p \ exceptionPairs := by
    rw [E107UnqueriedCrossingPairs.remaining_mismatches,Finset.map_sdiff,real,E107UnqueriedCrossingPairs.ranks.1]
  simpa only [card_map] using congrArg Finset.card result

theorem ordered_stationary (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (ranked : Ordered p)
    (few : ((crossings p) \ exceptionPairs).card ≤ 2) : Witness 19 p := by
  by_contra absent
  let v := values E107TwoCrossSources.ordinary.variables (actual p)
  have before : v.satisfies_fmla geometryPrefix :=
    E107TwoCrossSources.physical_prefix p (E107TwoCrossSources.fixed_from_seed seed) gp lo ranked absent
  have two : AtMostTwo (patched v) := (patched_count p gp hi lo).trans_le few
  exact E107TwoCrossingCounter.excludes E107TwoCrossSources.prefix_bounded
    (E107InsertionFormulaMatch.refutation_from_match E107TwoCrossSources.all_rows_match
      E107TwoCrossCertificate.certificate) (patched v) two (E107UnqueriedCrossingPairs.preserved v before)

/-- On the 32 stationary labels the old indices run from 19 through 31. -/
def stationaryExceptions : Finset (FixedLabel × FixedLabel) :=
  {(11,19),(14,19),(16,19),(16,22),(15,26),(15,29),(13,30),(15,30),(16,30),(15,31),(16,31)}

private theorem exception_lift : stationaryExceptions.map
    (E107StationaryLabels.fullEmbedding.prodMap E107StationaryLabels.fullEmbedding)=exceptionPairs := by
  decide +kernel

def SortedOld (p : FixedLabel → Point) : Prop :=
  ∀ i j, Old i → i<j → 0<orient (p 0) (p i) (p j)

private theorem lift_order {p : FixedLabel → Point} {q : Label → Point}
    (same : ∀ i, q (E107StationaryLabels.full i)=p i) (s : SortedOld p) : Ordered q := by
  intro i j old ij
  have step : ∀ i j : Label, E107ZeroCrossing.Extra i → i<j →
      E107ZeroCrossing.Extra j ∧ E107StationaryLabels.down i < E107StationaryLabels.down j := by decide +kernel
  obtain ⟨oldj,lt⟩ := step i j old ij
  have ni : i≠19 := by rintro rfl;exact (by decide : ¬E107ZeroCrossing.Extra 19) old
  have nj : j≠19 := by rintro rfl;exact (by decide : ¬E107ZeroCrossing.Extra 19) oldj
  rw [E107StationaryLabels.on_stationary same 0 (by decide),E107StationaryLabels.on_stationary same i ni,
    E107StationaryLabels.on_stationary same j nj]
  exact s _ _ (E107StationaryLabels.down_old _ old) lt

/-- Inserting the spare point preserves the number of crossings outside the eleven
specified pairs. The equality also holds when the drawing is degenerate. -/
theorem outside_count_lift {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {p : FixedLabel → V} {q : Label → V} (same : ∀ i, q (E107StationaryLabels.full i)=p i) :
    (crossingPairs p \ stationaryExceptions).card = (crossings q \ exceptionPairs).card := by
  have lift : ((crossingPairs p) \ stationaryExceptions).map
      (E107StationaryLabels.fullEmbedding.prodMap E107StationaryLabels.fullEmbedding) =
      crossings q \ exceptionPairs := by
    rw [Finset.map_sdiff,E107StationaryLabels.lift_pairs same,exception_lift]
  simpa only [card_map] using congrArg Finset.card lift

/-- A bound for the 33-label, angularly ordered certificate transfers to the original
32 stationary points for every natural crossing budget. -/
theorem sorted_of_bound {budget : ℕ}
    (force : ∀ q : Label → Point, MatchesSeed q → Ordinary q → Above q → Below q → Ordered q →
      (crossings q \ exceptionPairs).card ≤ budget → Witness 19 q)
    (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (ranked : SortedOld p)
    (few : ((crossingPairs p) \ stationaryExceptions).card ≤ budget) : HasSeven p := by
  obtain ⟨q,ord,same⟩ := E107StationaryLabels.extend p gp
  have seed' := E107StationaryLabels.lift_seed same seed
  obtain ⟨g,omits,⟨j,old⟩,poly⟩ := force q seed' ord (E107ZeroCrossingSeed.above_of_seed seed')
    (E107StationaryLabels.lift_below same lo) (lift_order same ranked) ((outside_count_lift same).symm.trans_le few)
  have points : p ∘ (E107StationaryLabels.down ∘ g) = q ∘ g :=
    funext (fun i => (E107StationaryLabels.on_stationary same _ (omits i)).symm)
  exact ⟨E107StationaryLabels.down ∘ g,⟨j,E107StationaryLabels.down_old _ old⟩,points ▸ poly⟩

theorem sorted_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (ranked : SortedOld p)
    (few : ((crossingPairs p) \ stationaryExceptions).card ≤ 2) : HasSeven p :=
  sorted_of_bound ordered_stationary p seed gp lo ranked few

/-- An avoiding sorted configuration requires at least three crossings
among the 210 remaining pairs, regardless of its other crossings. -/
theorem three_outside_required (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (ranked : SortedOld p) (avoids : ¬HasSeven p) :
    3 ≤ ((crossingPairs p) \ stationaryExceptions).card :=
  Nat.lt_of_not_ge (fun few => avoids (sorted_stationary_seven p seed gp lo ranked few))

/-- For an arbitrary numbering, the exception list applies after sorting
the old rays. The fixed nineteen-point configuration retains its labels. -/
def RankedAllowanceAt (budget : ℕ) (p : FixedLabel → Point) : Prop :=
  ∃ π : Equiv.Perm FixedLabel, (∀ i : FixedLabel, i.val<19 → π i=i) ∧ SortedOld (p ∘ π) ∧
    ((crossingPairs (p ∘ π)) \ stationaryExceptions).card ≤ budget

def RankedAllowance (p : FixedLabel → Point) : Prop := RankedAllowanceAt 2 p

private theorem old_iff {π : Equiv.Perm FixedLabel} (fixes : ∀ i : FixedLabel, i.val<19 → π i=i)
    (i : FixedLabel) : Old (π i) ↔ Old i := by
  constructor
  · intro h
    by_contra small
    have low : i.val<19 := lt_of_not_ge small
    exact small (fixes i low ▸ h)
  · intro h
    by_contra small
    have low : (π i).val<19 := lt_of_not_ge small
    have eq : π i=i := π.injective (fixes (π i) low)
    exact small (eq.symm ▸ h)

theorem ranked_of_bound {budget : ℕ}
    (force : ∀ p : FixedLabel → Point, Matches p → General p → Opposite p → SortedOld p →
      (crossingPairs p \ stationaryExceptions).card ≤ budget → HasSeven p)
    (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (few : RankedAllowanceAt budget p) : HasSeven p := by
  obtain ⟨π,fixes,sorted,count⟩:=few
  have seed' : Matches (p ∘ π) := by
    intro i j k hi hj hk nz
    simpa only [Function.comp_apply,fixes i hi,fixes j hj,fixes k hk] using seed i j k hi hj hk nz
  have gp' : General (p ∘ π) := fun i j k ij ik jk => gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk)
  have lo' : Opposite (p ∘ π) := by
    intro z oz
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide)] using lo _ ((old_iff fixes _).mpr oz)
  obtain ⟨g,⟨j,oz⟩,poly⟩ := force _ seed' gp' lo' sorted count
  exact ⟨π ∘ g,⟨j,(old_iff fixes _).mpr oz⟩,poly⟩

theorem ranked_stationary_seven (p : FixedLabel → Point) (seed : Matches p) (gp : General p)
    (lo : Opposite p) (few : RankedAllowance p) : HasSeven p :=
  ranked_of_bound sorted_stationary_seven p seed gp lo few

theorem registered_of_bound {budget : ℕ}
    (force : ∀ p : FixedLabel → Point, Matches p → General p → Opposite p → RankedAllowanceAt budget p → HasSeven p)
    (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (few : RankedAllowanceAt budget (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H := by
  obtain ⟨g,old,ind⟩ := force _ seed gp lo few
  exact E107JointInsertion.registered_witness (base:=19) old ind

theorem registered_seven (p : FixedLabel → ℝ²) (seed : Matches (coordinates ∘ p))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (few : RankedAllowance (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃i, Old i ∧ p i∈H :=
  registered_of_bound ranked_stationary_seven p seed gp lo few

#print axioms outside_count_lift
#print axioms sorted_of_bound
#print axioms ranked_of_bound
#print axioms registered_of_bound
#print axioms patched_count
#print axioms ordered_stationary
#print axioms sorted_stationary_seven
#print axioms three_outside_required
#print axioms ranked_stationary_seven
#print axioms registered_seven
end E107StationaryCrossingExceptions
