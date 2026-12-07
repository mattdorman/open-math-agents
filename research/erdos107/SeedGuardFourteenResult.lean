import GuardedSeedResult
import ChordWallFrontier
import SeedGuardNineTransfer

/-! # A stationary heptagon for the full fourteen-guard seed family

The checked nine-guard mixed certificate covers the branch where the five
pure triggers keep their original signs. Flipping any trigger gives a
heptagon already within the nineteen seed points. The resulting 32-point
witness avoids the moving vertex and survives every one of its heights.
-/
namespace E107SeedGuardFourteen
open Finset EuclideanGeometry
open E107MutationSaturation (Point)
open E107SeedFamily (I small large ref)
open E107SeedRepair (AgreesOutside guards canonical Flipped cycle)
open E107StationaryLabels (FixedLabel General Opposite HasSeven)
open E107StationaryCrossingExceptions (RankedAllowanceAt)
open E107RegisteredInsertion (coordinates)
open E107WallInterpolation (place)
open E107RationalWall (height)
open E107RealWallGeometry (InConvexPosition)

private theorem source_tables : ∀a b c : I, a<b → b<c →
    E107GuardedSeedProjection.free (large a,large b,large c)=false →
    canonical (a,b,c)∉nine ∧
    E107GuardedSeedProjection.reference (large a,large b,large c)=decide (0<ref a b c) := by
  have names : ∀a b c : I, a<b → b<c → E107GuardedSeedProjection.free (large a,large b,large c)=false →
      canonical (a,b,c)∉nine := by decide +kernel
  exact fun a b c ab bc h=>⟨names a b c ab bc h,rfl⟩

theorem mixed_nine : NineForces 3 := by
  apply nine_forces_of_ordered
  intro q seed gp high lo ranked few
  exact E107GuardedSeedResult.ordered_stationary q
    (agreement_from_projection seed _ _ source_tables) gp high lo ranked few

/-- A concrete pure seed cycle or an old-bearing heptagon on the stationary labels. -/
theorem stationary_alternatives (p : FixedLabel → Point) (seed : AgreesOutside guards (p ∘ small))
    (gp : General p) (lo : Opposite p) (few : RankedAllowanceAt 3 p) :
    (∃a, Flipped (p ∘ small) a ∧ ConvexIndependent ℝ ((p ∘ small) ∘ cycle a)) ∨ HasSeven p :=
  alternatives_of_nine mixed_nine p seed gp lo few

theorem stationary_heptagon (p : FixedLabel → Point) (seed : AgreesOutside guards (p ∘ small))
    (gp : General p) (lo : Opposite p) (few : RankedAllowanceAt 3 p) :
    ∃g : Fin 7 → FixedLabel, ConvexIndependent ℝ (p ∘ g) :=
  stationary_of_nine mixed_nine p seed gp lo few

/-- The original registered convex-polygon predicate on the 32-point family. -/
theorem registered (p : FixedLabel → ℝ²) (seed : AgreesOutside guards ((coordinates ∘ p) ∘ small))
    (gp : General (coordinates ∘ p)) (lo : Opposite (coordinates ∘ p))
    (few : RankedAllowanceAt 3 (coordinates ∘ p)) : HasConvexNGon 7 (↑(univ.image p) : Set ℝ²) :=
  registered_of_nine mixed_nine p seed gp lo few

/-- One stationary seven survives every height of an external moving label. -/
theorem survives {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m) (away : ∀i, f i≠b) (x y : Fin m → ℝ)
    (seed : AgreesOutside guards ((place x y ∘ f) ∘ small)) (gp : General (place x y ∘ f))
    (lo : Opposite (place x y ∘ f)) (few : RankedAllowanceAt 3 (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, b∉S ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀v : ℝ, InConvexPosition x (height b true (x,y,v)) S :=
  survives_of_nine mixed_nine f b away x y seed gp lo few

#print axioms mixed_nine
#print axioms stationary_alternatives
#print axioms stationary_heptagon
#print axioms registered
#print axioms survives
/-- A post-wall drawing in the fourteen-sign family with no convex seven must
have one of the 48 unresolved seed profiles and at least four nonexempt
crossings in its angular sorting. -/
theorem remaining_wall {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m)
    (away : ∀ i, f i ≠ b) (x y : Fin m → ℝ) (v : ℝ)
    (order : StrictMono x) (ab : f 1 < b) (bc : b < f 0) (rise : y b < v)
    (positive : 0 < E107RationalWall.turn b false (x,y,v) (f 1) b (f 0))
    (single : E107RealWallEdge.Single b (x,y,v) {f 1,b,f 0})
    {w : E107SeedRepair.Word} (fit : E107SeedRepair.Fits ((place x y ∘ f) ∘ small) w)
    (gp : General (place x y ∘ f)) (lo : Opposite (place x y ∘ f))
    (absent : ¬ ∃ S : Finset (Fin m), S.card = 7 ∧ InConvexPosition x (height b true (x,y,v)) S) :
    E107SeedGuardCensus.encode w ∈ E107ChordCensus.noHexCodes ∧
      ∀ π : Equiv.Perm FixedLabel, (∀ i : FixedLabel, i.val < 19 → π i = i) →
        E107StationaryCrossingExceptions.SortedOld ((place x y ∘ f) ∘ π) →
        4 ≤ (E107StationaryLabels.crossingPairs ((place x y ∘ f) ∘ π) \
          E107StationaryCrossingExceptions.stationaryExceptions).card := by
  let seedLabels : E107SeedFamily.I ↪ FixedLabel :=
    ⟨small, fun i j eq => Fin.ext (congrArg (fun z : FixedLabel => z.val) eq)⟩
  refine ⟨E107ChordCensus.post_avoider_code (seedLabels.trans f) b order ab bc rise positive single
    (fun i => away (small i)) fit absent, ?_⟩
  intro π fixes sorted
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨S, _, _, card, _, after⟩ := survives f b away x y
    (E107SeedRepair.outside_of_fits fit) gp lo ⟨π, fixes, sorted, few⟩
  exact absent ⟨S, card, after v⟩

#print axioms remaining_wall
end E107SeedGuardFourteen
