import SeedGuardRepair

/-! # Completing the fourteen-guarded-turn argument from the nine mixed turns

Any of five changed guard signs gives a pure heptagon on the nineteen
stationary seed points. If those signs are unchanged, the remaining nine
are exactly the input to a mixed-seed crossing theorem. A witness of either
kind lies on the 32 fixed labels and persists at every height of the mover.
-/
open private E107SeedRepair.product_canonical E107SeedRepair.guard_data from SeedGuardRepair

namespace E107SeedGuardFourteen
open Finset EuclideanGeometry
open E107MutationSaturation (Point)
open E107SeedFamily (I small)
open E107SeedRepair (SeedTriple guard guards key cycle trigger Flipped AgreesOutside OrdinarySeed
  canonical reference product pure_of_flip)
open E107StationaryLabels (FixedLabel General Opposite HasSeven)
open E107StationaryCrossingExceptions (RankedAllowanceAt)
open E107RegisteredInsertion (coordinates)
open E107RationalWall (height)
open E107RealWallGeometry (vertices InConvexPosition)
open E107WallInterpolation (place)

/-- Exactly the nine guarded triples outside the five pure-repair triggers. -/
def nine : Finset SeedTriple := (Finset.Icc (1 : Fin 14) 9).image guard

private theorem partition_guards : ∀i : Fin 14, guard i∈nine ∨ ∃a, guard i=key a := by decide +kernel

/-- A trigger flip certifies its own heptagon without reference to the old
side. Otherwise only the nine mixed guard signs can differ from the seed. -/
theorem pure_or_nine (s : I → Point) (free : AgreesOutside guards s) (gp : OrdinarySeed s) :
    (∃a, Flipped s a ∧ ConvexIndependent ℝ (s ∘ cycle a)) ∨ AgreesOutside nine s := by
  by_cases changed : ∃a, Flipped s a
  · obtain ⟨a,flipped⟩ := changed
    exact Or.inl ⟨a,flipped,pure_of_flip s free a flipped⟩
  · right
    intro t outside nz
    by_cases hit : canonical t ∈ guards
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hit
      rcases partition_guards i with inNine | ⟨a,atKey⟩
      · exact False.elim (outside (eq ▸ inNine))
      · rw [←E107SeedRepair.product_canonical s t,←eq,atKey]
        have valid := E107SeedRepair.guard_data.2.2 a
        have r : (reference (key a):ℝ)≠0 := by exact_mod_cast valid.1
        have nonzero : product s (key a) ≠ 0 := mul_ne_zero r
          (gp _ _ _ valid.2.1 valid.2.2.1 valid.2.2.2)
        exact lt_of_le_of_ne (le_of_not_gt (fun h=>changed ⟨a,h⟩)) nonzero.symm
    · exact free t hit nz

/-- The nine-guarded mixed theorem is the sole input concerning the old side. -/
def NineForces (budget : ℕ) : Prop := ∀p : FixedLabel → Point,
  AgreesOutside nine (p ∘ small) → General p → Opposite p → RankedAllowanceAt budget p → HasSeven p

theorem alternatives_of_nine {budget : ℕ} (hard : NineForces budget) (p : FixedLabel → Point)
    (seed : AgreesOutside guards (p ∘ small)) (gp : General p) (lo : Opposite p)
    (few : RankedAllowanceAt budget p) :
    (∃a, Flipped (p ∘ small) a ∧ ConvexIndependent ℝ ((p ∘ small) ∘ cycle a)) ∨ HasSeven p := by
  have inj : Function.Injective small := fun _ _ e=>Fin.ext (congrArg (fun t : FixedLabel=>t.val) e)
  rcases pure_or_nine (p ∘ small) seed (fun i j k ij ik jk=>gp _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk))
    with pure | agree
  · exact Or.inl pure
  · exact Or.inr (hard p agree gp lo few)

theorem stationary_of_nine {budget : ℕ} (hard : NineForces budget) (p : FixedLabel → Point)
    (seed : AgreesOutside guards (p ∘ small)) (gp : General p) (lo : Opposite p)
    (few : RankedAllowanceAt budget p) : ∃g : Fin 7 → FixedLabel, ConvexIndependent ℝ (p ∘ g) := by
  rcases alternatives_of_nine hard p seed gp lo few with ⟨a,_,ind⟩|⟨g,_,ind⟩
  · exact ⟨small ∘ cycle a,ind⟩
  · exact ⟨g,ind⟩

theorem registered_of_nine {budget : ℕ} (hard : NineForces budget) (p : FixedLabel → ℝ²)
    (seed : AgreesOutside guards ((coordinates ∘ p) ∘ small)) (gp : General (coordinates ∘ p))
    (lo : Opposite (coordinates ∘ p)) (few : RankedAllowanceAt budget (coordinates ∘ p)) :
    HasConvexNGon 7 (↑(univ.image p) : Set ℝ²) := by
  obtain ⟨g,ind⟩ := stationary_of_nine hard (coordinates ∘ p) seed gp lo few
  obtain ⟨H,sub,card,convex,_⟩ := E107JointInsertion.registered_witness (base:=0)
    (show ∃j, 0≤(g j).val from ⟨0,Nat.zero_le _⟩) ind
  exact ⟨H,card,Finset.coe_subset.mpr sub,convex⟩

/-- The seven image labels are fixed for every height, including heights
where the moving point is collinear with old points. -/
private theorem survives_stationary {m : ℕ} (f : FixedLabel ↪ Fin m) (b : Fin m)
    (away : ∀i,f i≠b) (x y : Fin m → ℝ) {g : Fin 7 → FixedLabel}
    (ind : ConvexIndependent ℝ ((place x y ∘ f) ∘ g)) :
    ∃ S ⊆ univ.map f, b∉S ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀v : ℝ, InConvexPosition x (height b true (x,y,v)) S := by
  classical
  let S := univ.image (f ∘ g)
  have inject : Function.Injective (f ∘ g) := fun _ _ e=>ind.injective (congrArg (place x y) e)
  have draw (h : Fin m → ℝ) (same : ∀i, place x h (f i)=place x y (f i)) : InConvexPosition x h S := by
    have eq : (vertices x h S : Set Point)=Set.range ((place x y ∘ f) ∘ g) := by
      change (S.image (place x h) : Set Point)=_
      simp [S,image_image,Function.comp_def,same]
    unfold InConvexPosition
    rw [eq]
    exact ind.range
  refine ⟨S,?_,?_,?_,draw y (fun _=>rfl),fun v=>draw _ (fun i=>E107WallInterpolation.fixed x y v (away i))⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_map.mpr ⟨g i,mem_univ _,rfl⟩
  · rintro inside
    obtain ⟨i,_,eq⟩ := mem_image.mp inside
    exact away (g i) eq
  · simp [S,card_image_of_injective _ inject]

theorem survives_of_nine {budget : ℕ} (hard : NineForces budget) {m : ℕ} (f : FixedLabel ↪ Fin m)
    (b : Fin m) (away : ∀i, f i≠b) (x y : Fin m → ℝ)
    (seed : AgreesOutside guards ((place x y ∘ f) ∘ small)) (gp : General (place x y ∘ f))
    (lo : Opposite (place x y ∘ f)) (few : RankedAllowanceAt budget (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, b∉S ∧ S.card=7 ∧ InConvexPosition x y S ∧
      ∀v : ℝ, InConvexPosition x (height b true (x,y,v)) S := by
  obtain ⟨g,ind⟩ := stationary_of_nine hard (place x y ∘ f) seed gp lo few
  exact survives_stationary f b away x y ind

#print axioms pure_or_nine
#print axioms alternatives_of_nine
#print axioms registered_of_nine
#print axioms survives_of_nine
end E107SeedGuardFourteen
