import ThreeCrossingCounter

/-! # Geometric interpretation of the masked three-crossing formula

Each counted difference identifies a flank-to-opposite segment that meets
the open anchor chord outside the eleven exempt rank pairs. When the sorted geometric
prefix is satisfied under avoidance, a refutation of its concatenation
with the three-crossing counter proves the specified geometric conclusion. -/
namespace E107ThreeCrossingInsertion
open Finset
open E107ZeroCrossing (Label Ordinary Above Below)
open E107OneCrossing (crossings)
open E107TwoCrossingInsertion (RegularMixed segment)
open E107ThreeCrossingCounter (counted AtMostThree assumptions extend)
open E107SingleCrossingCounter (bounded)
open E107SingleCrossingInsertion (values Grid gridCheck)
open E107NormalizedInsertion (actual)
open E107UnqueriedCrossingPairs (exceptions exceptionPairs)
open E107ManyWedgeCertificate (Atoms)
open E107MutationSaturation (Point)
open E107InsertionFormulaMatch (sameRows)

theorem counted_segments {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p) :
    (counted (values vars (actual p))).map segment = crossings p \ exceptionPairs := by
  classical
  rw [counted,Finset.map_sdiff,E107TwoCrossingInsertion.mismatch_segments grid p regular hi lo,
    E107UnqueriedCrossingPairs.ranks.1]

theorem counted_card {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p) :
    (counted (values vars (actual p))).card = ((crossings p) \ exceptionPairs).card := by
  simpa only [card_map] using congrArg Finset.card (counted_segments grid p regular hi lo)

theorem physical_extension {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p)
    (few : ((crossings p) \ exceptionPairs).card ≤ 3) :
    (extend (values vars (actual p))).satisfies_fmla assumptions :=
  E107ThreeCrossingCounter.extend_satisfies _ ((counted_card grid p regular hi lo).trans_le few)

/-- The geometric prefix may use both anchor signs even at an exempt pair.
Only the associated difference bit is discarded. -/
theorem force_any_checked {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matched : sameRows full (geometry.and assumptions)=true) (grid : gridCheck vars=true)
    (bound : bounded geometry=true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (few : ((crossings p) \ exceptionPairs).card ≤ 3)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  have regular : RegularMixed p := fun r z wr ez => gp 0 r z
    (by rintro rfl;exact (by decide : ¬E107ZeroCrossing.Wing 0) wr)
    (by rintro rfl;exact (by decide : ¬E107ZeroCrossing.Extra 0) ez)
    (by rintro rfl;have := wr.2;unfold E107ZeroCrossing.Extra at ez;omega)
  exact E107ThreeCrossingCounter.excludes bound
    (E107InsertionFormulaMatch.refutation_from_match matched refutation) (values vars (actual p))
    ((counted_card (E107SingleCrossingInsertion.grid_of_check grid) p regular hi lo).trans_le few)
    (source absent)

#print axioms counted_segments
#print axioms counted_card
#print axioms physical_extension
#print axioms force_any_checked
end E107ThreeCrossingInsertion
