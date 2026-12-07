import GuardedSeedProjection
import GuardedStationaryPrefix
import ThreeCrossingInsertion

/-! # Physical orientation assignments with nine free seed triangles

The drawing supplies the nine free signs and all mixed signs. Only
increasing fixed seed triples and the known side and order signs are
substituted. The crossed-segment counter therefore keeps its physical
interpretation even when any of the nine stationary signs changes. -/
namespace E107GuardedSeedPhysical
open E107ZeroCrossing (Label Wing Above Below Ordered Ordinary)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (actual Compatible Holds Inputs decodedFormula)
open E107GuardedSeedProjection (free reference projection)
open E107JointInsertion (Rule valid)
open E107ManyWedgeCertificate (Atoms)
open E107SupportedConvexSeven (Avoids Witness)
open E107GuardedStationaryPrefix (RankedHalfplanes)

def Agrees (p : Label → Point) : Prop :=
  ∀ i j k : Label, i<j → j<k → k.val<19 → free (i,j,k)=false →
    actual p (i,j,k) = reference (i,j,k)

theorem compatible (p : Label → Point) (agrees : Agrees p) (lo : Below p) (ranked : Ordered p) :
    Compatible projection (actual p) := by
  rintro ⟨⟨i,j,k⟩,s⟩ yes
  dsimp only [projection]
  split
  · rename_i fixedTurn
    obtain ⟨ij,jk,small,known⟩ := fixedTurn
    have eq : s = reference (i,j,k) := yes.symm.trans (agrees i j k ij jk small known)
    simp [Holds,eq]
  · exact E107SingleCrossingInsertion.compatible p lo ranked _ yes

theorem above_of_agrees {p : Label → Point} (agreement : Agrees p) : Above p := by
  have pins : ∀ r : Label, Wing r → free (0,1,r)=false ∧ reference (0,1,r)=true := by decide +kernel
  intro r wr
  have sign := agreement 0 1 r (by decide) (show (1:Label)<r by have := wr.1; change 1<r.val; omega)
    wr.2 (pins r wr).1
  exact of_decide_eq_true (sign.trans (pins r wr).2)

theorem force_checked {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {full ordinary affine : Sat.Fmla}
    {rules : List (Rule 33)} {cuts : List (E107AffineCircuit.Cut 33)}
    (source : Inputs 0 coords vars projection ordinary rules)
    (valid20 : ∀ r∈rules, valid 20 r=true) (safe : rules.all (Avoids 19)=true)
    (sides : RankedHalfplanes rules)
    (rows : decodedFormula vars affine = cuts.map (E107AffineCircuit.reduced projection 0))
    (checked : cuts.all (E107AffineCircuit.check 0 coords)=true)
    (matched : E107InsertionFormulaMatch.sameRows full
      ((ordinary.and affine).and E107ThreeCrossingCounter.assumptions)=true)
    (grid : E107SingleCrossingInsertion.gridCheck vars=true)
    (bound : E107SingleCrossingCounter.bounded (ordinary.and affine)=true)
    (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (agreement : Agrees p) (gp : Ordinary p) (hi : Above p)
    (lo : Below p) (ranked : Ordered p)
    (few : (E107OneCrossing.crossings p \ E107UnqueriedCrossingPairs.exceptionPairs).card ≤ 3) :
    Witness 19 p :=
  E107ThreeCrossingInsertion.force_any_checked matched grid bound refutation p gp hi lo few
    (E107GuardedStationaryPrefix.physical_prefix source valid20 safe sides rows checked p
      (compatible p agreement lo ranked) gp lo ranked)

#print axioms compatible
#print axioms above_of_agrees
#print axioms force_checked
end E107GuardedSeedPhysical
