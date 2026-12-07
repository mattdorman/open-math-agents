import GuardedSeedAvoidance
import SeedFamilyMixedExample

/-! # Thirteen fixed opposite points for every realized guarded seed

Each of the 200 seeds extends using exactly the thirteen opposite points of
`SeedFamilyMixedExample`. All extensions are in general position, have the
same three genuine crossings, and contain the same labeled mixed heptagon.
-/
namespace E107GuardedExtensions
open Finset
open E107MutationSaturation (Point orient convex_of_order)
open E107StationaryLabels (FixedLabel Flank Old General Opposite crossingPairs)
open E107StationaryCrossingExceptions (SortedOld RankedExactly stationaryExceptions)
open E107GuardedModels (Row ZPoint zdet integerSeed options chosen_option)
open E107SeedFamilyExample (seven)
open E107SeedFamily (I small)

private def fixedOld (i : FixedLabel) := E107SeedFamilyExample.integerCloud (false,false,false) i

def integerCloud (r : Row) (i : FixedLabel) : ZPoint :=
  if h : i.val < 19 then integerSeed r ⟨i.val,h⟩ else fixedOld i

noncomputable def cloud (r : Row) (i : FixedLabel) : Point :=
  ((integerCloud r i).1,(integerCloud r i).2)

private def pool (i : FixedLabel) : List ZPoint :=
  if h : i.val < 19 then options ⟨i.val,h⟩ else [fixedOld i]

private theorem chosen (r : Row) (i : FixedLabel) : integerCloud r i ∈ pool i := by
  by_cases h : i.val < 19
  · simpa only [pool,integerCloud,dif_pos h] using chosen_option r ⟨i.val,h⟩
  · simp [pool,integerCloud,h]

theorem seed_restriction (r : Row) (i : I) : cloud r (small i)=E107GuardedModels.plane r i := by
  simp [cloud,integerCloud,small,i.isLt,E107GuardedModels.plane]

private theorem turn (r : Row) (i j k : FixedLabel) :
    orient (cloud r i) (cloud r j) (cloud r k)=
      (zdet (integerCloud r i) (integerCloud r j) (integerCloud r k) : ℝ) := by
  simp [cloud,orient,zdet]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem mixed_regular : ∀ i j k : FixedLabel,
    (Old i ∨ Old j ∨ Old k) → i≠j → i≠k → j≠k →
      ∀ a∈pool i,∀ b∈pool j,∀ c∈pool k,zdet a b c≠0 := by decide +kernel

theorem general (r : Row) : General (cloud r) := by
  intro i j k ij ik jk
  by_cases mixed : Old i ∨ Old j ∨ Old k
  · rw [turn]
    exact_mod_cast mixed_regular i j k mixed ij ik jk _ (chosen r i) _ (chosen r j) _ (chosen r k)
  · push Not at mixed
    let i' : I := ⟨i.val,by have h:=mixed.1;omega⟩
    let j' : I := ⟨j.val,by have h:=mixed.2.1;omega⟩
    let k' : I := ⟨k.val,by have h:=mixed.2.2;omega⟩
    change orient (cloud r (small i')) (cloud r (small j')) (cloud r (small k')) ≠ 0
    rw [seed_restriction,seed_restriction,seed_restriction]
    apply E107GuardedModels.general_of_fits (E107GuardedModels.fits r)
    · intro eq;exact ij (congrArg small eq)
    · intro eq;exact ik (congrArg small eq)
    · intro eq;exact jk (congrArg small eq)

private theorem signs :
    (∀i : FixedLabel, Flank i → ∀a∈pool 0,∀b∈pool 1,∀c∈pool i,0<zdet a b c) ∧
    (∀i : FixedLabel, Old i → ∀a∈pool 0,∀b∈pool 1,∀c∈pool i,zdet a b c<0) ∧
    (∀i j : FixedLabel, Old i → i<j → ∀a∈pool 0,∀b∈pool i,∀c∈pool j,0<zdet a b c) ∧
    (∀f z : FixedLabel, Flank f → Old z → ∀a∈pool 0,∀b∈pool 1,∀x∈pool f,∀y∈pool z,
       (zdet a x y<0 ∧ 0<zdet b x y ↔ f=2 ∧ (z=29 ∨ z=30 ∨ z=31))) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem opposite (r : Row) : Opposite (cloud r) := by
  intro i hi;rw [turn]
  exact_mod_cast signs.2.1 i hi _ (chosen r 0) _ (chosen r 1) _ (chosen r i)

theorem sorted (r : Row) : SortedOld (cloud r) := by
  intro i j hi ij;rw [turn]
  exact_mod_cast signs.2.2.1 i j hi ij _ (chosen r 0) _ (chosen r i) _ (chosen r j)

theorem crossings (r : Row) : crossingPairs (cloud r)={(2,29),(2,30),(2,31)} := by
  ext ⟨f,z⟩
  rw [E107StationaryLabels.mem_crossingPairs,mem_insert,mem_insert,mem_singleton,
    Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq]
  have meet_at (hf : Flank f) (hz : Old z) :
      ¬Disjoint (openSegment ℝ (cloud r 0) (cloud r 1)) (openSegment ℝ (cloud r f) (cloud r z)) ↔
        f=2 ∧ (z=29 ∨ z=30 ∨ z=31) := by
    have hi : 0<orient (cloud r 0) (cloud r 1) (cloud r f) := by
      rw [turn]
      exact_mod_cast signs.1 f hf _ (chosen r 0) _ (chosen r 1) _ (chosen r f)
    rw [E107ZeroCrossing.segments_meet_iff hi (opposite r z hz)]
    change (orient (cloud r 0) (cloud r f) (cloud r z)<0 ∧ 0<orient (cloud r 1) (cloud r f) (cloud r z)) ↔ _
    rw [turn,turn]
    exact_mod_cast signs.2.2.2 f z hf hz _ (chosen r 0) _ (chosen r 1) _ (chosen r f) _ (chosen r z)
  constructor
  · rintro ⟨hf,hz,meet⟩
    rcases (meet_at hf hz).mp meet with ⟨rfl,h|h|h⟩ <;> subst z <;> simp
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      exact ⟨by decide,by decide,(meet_at (by decide) (by decide)).mpr (by decide)⟩

theorem three_outside (r : Row) : RankedExactly 3 (cloud r) := by
  refine ⟨Equiv.refl _,fun _ _ => rfl,sorted r,?_⟩
  change (crossingPairs (cloud r) \ stationaryExceptions).card=3
  rw [crossings]
  decide +kernel

private theorem seven_positive : ∀i j k : Fin 7,i<j → j<k →
    ∀a∈pool (seven i),∀b∈pool (seven j),∀c∈pool (seven k),0<zdet a b c := by decide +kernel

theorem common_heptagon (r : Row) : ConvexIndependent ℝ (cloud r ∘ seven) := by
  apply convex_of_order
  intro i j k ij jk
  change 0<orient (cloud r (seven i)) (cloud r (seven j)) (cloud r (seven k))
  rw [turn]
  exact_mod_cast seven_positive i j k ij jk _ (chosen r _) _ (chosen r _) _ (chosen r _)

/-- Each avoiding code has an explicit 32-point extension with a pure-seed
exclusion and a fixed mixed convex seven. The three crossings use old labels
29, 30 and 31 on the same flank. -/
theorem extended_realization (n : ℕ) (allowed : n∈E107SeedGuardCensus.avoidingCodes) :
    ∃r : Row, E107GuardedModels.code r=n ∧
      E107SeedRepair.Fits (cloud r ∘ small) (E107SeedGuardCensus.decode n) ∧
      ¬E107OldChainCriterion.HasSeven (univ.image (cloud r ∘ small)) ∧
      General (cloud r) ∧ Opposite (cloud r) ∧ RankedExactly 3 (cloud r) ∧
      crossingPairs (cloud r)={(2,29),(2,30),(2,31)} ∧ ConvexIndependent ℝ (cloud r ∘ seven) := by
  obtain ⟨r,eq,_,fit,noSeven⟩:=E107GuardedModels.realized_avoiders n allowed
  have same : cloud r ∘ small=E107GuardedModels.plane r := funext (seed_restriction r)
  exact ⟨r,eq,same.symm ▸ fit,same.symm ▸ noSeven,general r,opposite r,three_outside r,crossings r,common_heptagon r⟩

#print axioms extended_realization
#print axioms general
#print axioms three_outside
#print axioms common_heptagon
end E107GuardedExtensions
