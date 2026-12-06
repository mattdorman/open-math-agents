import ThreeCrossingSourceData
import StationaryInsertionSource
import OneCrossingAuditReader

/-! # Seed support, affine clauses, and physical variable bounds

The fixed coordinate signs and stationary support are checked on this
capsule. The orientation grid retains the two anchor comparisons for
every old-to-flank pair, including the eleven uncharged ranks.
-/
namespace E107ThreeCrossSources
open E107ZeroCrossing (Label FixedRows)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (decodedFormula)
open E107SingleCrossingInsertion (constants gridCheck)
open E107SingleCrossingCounter (bounded)
open E107SupportedConvexSeven (Avoids)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem reference_matches : ordinary.coords = E107ZeroCrossingSources.coords := by decide +kernel
theorem avoids_mover : demandRules.all (Avoids 19) = true := by decide +kernel
theorem affine_avoids_mover :
    cuts.all (fun q => q.a != 19 && q.b != 19 && q.c != 19 && q.d != 19) = true := by decide +kernel

theorem ordinary_avoids : ordinary.rules.all (Avoids 19) = true :=
  (Bool.and_eq_true_iff.mp ((List.all_append ..) ▸ avoids_mover)).1

set_option Elab.async false in
check_single_crossing_seed E107ThreeCrossSources.demandRules as checked_seed

theorem fixed_from_seed {p : Label → Point} (seed : E107ZeroCrossingSeed.MatchesSeed p) :
    FixedRows demandRules p :=
  E107StationaryInsertionSource.fixed_from_seed checked_seed.facts.1 avoids_mover seed

theorem affine_rows : decodedFormula ordinary.variables affineFormula = cuts.map (E107AffineCircuit.reduced constants 20) := by rfl
theorem affine_checked : cuts.all (E107AffineCircuit.check 20 ordinary.coords) = true := by decide +kernel

theorem crossing_grid : gridCheck ordinary.variables = true := by decide +kernel
theorem prefix_bounded : bounded geometryPrefix = true := by decide +kernel

#print axioms reference_matches
#print axioms avoids_mover
#print axioms affine_avoids_mover
#print axioms fixed_from_seed
#print axioms affine_rows
#print axioms affine_checked
#print axioms crossing_grid
#print axioms prefix_bounded
end E107ThreeCrossSources
