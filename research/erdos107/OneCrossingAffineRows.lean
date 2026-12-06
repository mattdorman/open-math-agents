import OneCrossingPrefixData
import AffineCircuitRealization

/-! # Exact comparison of the 208 affine source rows -/
namespace E107OneCrossSources
open E107AffineCircuit (Cut check reduced)
open E107NormalizedInsertion (actual decodedFormula)
open E107SingleCrossingInsertion (constants values)
open E107ZeroCrossing (Label FixedRows Ordinary Below Ordered)
open E107MutationSaturation (Point)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem affine_rows : decodedFormula E107OneCrossSources.variables affineFormula = cuts.map (reduced constants 20) := by rfl

theorem affine_checked : cuts.all (check 20 coords) = true := by decide +kernel

theorem affine_reference {q : Cut 33} (hq : q∈cuts) (small : q.c.val<20) :
    if q.sign then 0<E107ManyWedgeCertificate.referenceTurn coords q.a q.b q.c
    else E107ManyWedgeCertificate.referenceTurn coords q.a q.b q.c<0 := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp affine_checked _ hq)).2
  cases bit : q.sign <;> simpa only [small,if_true,E107ManyWedgeCertificate.correct,bit,
    Bool.false_eq_true,if_false,decide_eq_true_eq] using h

/-- No fixed first triple is the moving point with the swapped pair. -/
theorem affine_omits_twins : cuts.all (fun q => !(q.a==4 && q.b==5 && q.c==19)) = true := by decide +kernel

theorem affine_satisfied (p : Label → Point) (given : FixedRows affinePins p)
    (gp : Ordinary p) (lo : Below p) (ranked : Ordered p) :
    (values E107OneCrossSources.variables (actual p)).satisfies_fmla affineFormula := by
  apply E107AffineCircuit.block_satisfied (coords:=coords) affine_rows affine_checked p _ gp lo ranked
  simpa only [pins_exact] using given

#print axioms affine_rows
#print axioms affine_checked
#print axioms affine_reference
#print axioms affine_omits_twins
#print axioms affine_satisfied
end E107OneCrossSources
