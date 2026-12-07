import GuardedSeedSourceData
import GuardedStationaryPrefix
import ThreeCrossingInsertion

/-! # Stationary support, signed affine clauses and orientation bounds

Every request reaches the physical orientation projection before any known
seed sign is discharged. Every cyclic source must also contain an old
vertex, and every used label is distinct from the moving position 19.
-/
namespace E107GuardedSeedSources
open E107JointInsertion (Rule)
open E107GuardedSeedProjection (projection hasOld)
open E107NormalizedInsertion (decodedFormula)
open E107SingleCrossingInsertion (gridCheck)
open E107SingleCrossingCounter (bounded)
open E107SupportedConvexSeven (Avoids)
set_option maxHeartbeats 0
set_option maxRecDepth 160000

private theorem ordinary_flags : ordinary.rules.all (fun r => Avoids 19 r && hasOld r) = true := by decide +kernel

theorem ordinary_avoids : ordinary.rules.all (Avoids 19)=true :=
  List.all_eq_true.mpr fun _ hr => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ordinary_flags _ hr)).1

theorem old_if_cyclic {r : Rule 33} (hr : r ∈ ordinary.rules) : hasOld r=true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ordinary_flags _ hr)).2

theorem ranked_halfplanes : E107GuardedStationaryPrefix.RankedHalfplanes ordinary.rules := by
  intro a b z hr
  exact Bool.noConfusion (old_if_cyclic hr)

theorem affine_avoids_mover :
    cuts.all (fun q => q.a != 19 && q.b != 19 && q.c != 19 && q.d != 19) = true := by decide +kernel

theorem affine_rows : decodedFormula ordinary.variables affineFormula = cuts.map (E107AffineCircuit.reduced projection 0) := by rfl

theorem affine_checked_zero : cuts.all (E107AffineCircuit.check 0 ordinary.coords) = true := by decide +kernel

theorem crossing_grid : gridCheck ordinary.variables = true := by decide +kernel
theorem prefix_bounded : bounded geometryPrefix = true := by decide +kernel

#print axioms ordinary_avoids
#print axioms old_if_cyclic
#print axioms ranked_halfplanes
#print axioms affine_avoids_mover
#print axioms affine_rows
#print axioms affine_checked_zero
#print axioms crossing_grid
#print axioms prefix_bounded
end E107GuardedSeedSources
