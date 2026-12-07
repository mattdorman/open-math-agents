import SeedGuardCompatibility
import SeedGuardReadback

/-! # The residual fourteen-triangle seed signatures

A seed without a convex seven must lie in a set of 200 candidate
signatures. Under the usual three-crossing hypothesis, eight of those
signatures are already settled by the stationary cube theorem.
-/
open private E107SeedRepair.product_of_fits E107SeedRepair.changed_iff from SeedGuardRepair

namespace E107SeedGuardCensus
open Finset
open E107MutationSaturation (Point)
open E107SeedFamily (I large small omitted Agrees)
open E107SeedRepair (Word Fits guard trigger canonical)
open E107StationaryLabels (FixedLabel General Opposite)
open E107StationaryCrossingExceptions (RankedAllowanceAt)

set_option maxHeartbeats 0
set_option maxRecDepth 200000

/-- Binary codes below 2^14 and fourteen-bit profiles are inverse descriptions. -/
theorem encode_decode {n : ℕ} (hn : n<16384) : encode (decode n)=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<14
  · exact congrFun (decode_encode (decode n)) ⟨i,hi⟩
  · have bound : 2^14 ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((encode_lt _).trans_le bound),Nat.testBit_lt_two_pow (hn.trans_le bound)]

theorem candidate_profile_count : (avoidingCodes.image decode).card=200 := by
  classical
  apply (card_image_of_injOn ?_).trans avoiding_count
  intro a ha b hb eq
  have bounded (i : ℕ) (h : i∈avoidingCodes) : i<16384 :=
    mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1
  exact ((encode_decode (bounded a ha)).symm.trans (congrArg encode eq)).trans (encode_decode (bounded b hb))

private theorem no_triggers {p : I → Point} {w : Word} (h : Fits p w)
    (avoid : ¬∃g : Fin 7 → I, ConvexIndependent ℝ (p ∘ g)) : triggerFree w=true := by
  have none := E107SeedRepair.no_trigger h avoid
  apply List.all_eq_true.mpr
  intro j hj
  have table : ∀ j : Fin 14, j∈[0,10,11,12,13] → ∃i : Fin 5, trigger i=j := by decide +kernel
  obtain ⟨i,rfl⟩ := table _ hj
  simp [none i]

theorem avoiding_member {p : I → Point} {w : Word} (h : Fits p w)
    (avoid : ¬∃g : Fin 7 → I, ConvexIndependent ℝ (p ∘ g)) : encode w∈avoidingCodes := by
  simp [avoidingCodes,graphCodes,encode_lt,decode_encode,independent_of_fits h,no_triggers h avoid]

theorem cube_agrees {p : I → Point} {w : Word} (h : Fits p w) (inside : inCube w=true) : Agrees p := by
  intro i j k stay refnz
  have routed : ∀i j k : I, ∀ t : Fin 14, guard t=canonical (i,j,k) →
      (t=2 ∨ t=5 ∨ t=7) → omitted (large i,large j,large k)=true := by decide +kernel
  have off : E107SeedRepair.changed w (i,j,k)=false := by
    apply Bool.eq_false_iff.mpr
    intro bit
    obtain ⟨t,eq,yes⟩ := (E107SeedRepair.changed_iff w (i,j,k)).mp bit
    have cube := List.all_eq_true.mp inside t (List.mem_finRange _)
    have inThree : t=2 ∨ t=5 ∨ t=7 := by
      simpa [yes,or_assoc] using cube
    have conflict := routed i j k t eq inThree
    simp [stay] at conflict
  change 0 < E107SeedRepair.product p (i,j,k)
  simpa only [off,Bool.false_eq_true,if_false] using E107SeedRepair.product_of_fits h (i,j,k) refnz

/-- Before applying the nine-free certificate, the earlier three-triangle cube alone excludes eight of the 200 candidate signatures in the ranked stationary problem. -/
theorem remaining_member {p : FixedLabel → Point} {w : Word} (h : Fits (p ∘ small) w)
    (gp : General p) (lo : Opposite p) (few : RankedAllowanceAt 3 p)
    (avoid : ¬ ∃g : Fin 7 → FixedLabel, ConvexIndependent ℝ (p ∘ g)) : encode w∈remainingCodes := by
  have omitSeed : ¬ ∃g : Fin 7 → I, ConvexIndependent ℝ ((p ∘ small) ∘ g) := by
    rintro ⟨g,convex⟩;exact avoid ⟨small ∘ g,convex⟩
  have out : inCube w=false := by
    apply Bool.eq_false_iff.mpr
    intro eight
    obtain ⟨g,_,convex⟩ := E107SeedFamily.stationary_heptagon p (cube_agrees h eight) gp lo few
    exact avoid ⟨g,convex⟩
  simp [remainingCodes,avoiding_member h omitSeed,decode_encode,out]

/-- At most 200 distinct fourteen-bit profiles can be realized by avoiding nineteen-point seeds. -/
theorem at_most_two_hundred (words : Finset Word)
    (real : ∀ w∈words, ∃p : I → Point, Fits p w ∧ ¬∃g : Fin 7 → I, ConvexIndependent ℝ (p ∘ g)) :
    words.card ≤ 200 := by
  rw [←avoiding_count]
  apply card_bound
  intro w hw
  obtain ⟨p,h,no⟩ := real w hw
  exact avoiding_member h no

/-- This counts candidate words, with the 32-point crossing and avoidance hypotheses explicit. -/
theorem at_most_one_ninety_two (words : Finset Word)
    (real : ∀ w∈words, ∃p : FixedLabel → Point, Fits (p ∘ small) w ∧ General p ∧ Opposite p ∧
      RankedAllowanceAt 3 p ∧ ¬∃g : Fin 7 → FixedLabel, ConvexIndependent ℝ (p ∘ g)) : words.card ≤ 192 := by
  rw [←remaining_count]
  apply card_bound
  intro w hw
  obtain ⟨p,h,gp,lo,few,no⟩ := real w hw
  exact remaining_member h gp lo few no

/-- Every ordinary seed agreeing off the fourteen guards has its actual signed profile in the census. -/
theorem seed_readback_member (p : I → Point) (gp : E107SeedRepair.OrdinarySeed p)
    (free : E107SeedRepair.AgreesOutside E107SeedRepair.guards p)
    (avoid : ¬∃ g : Fin 7 → I, ConvexIndependent ℝ (p ∘ g)) :
    encode (E107SeedRepair.readWord p) ∈ avoidingCodes :=
  avoiding_member (E107SeedRepair.fits_readWord p gp free) avoid

theorem stationary_readback_member (p : FixedLabel → Point) (gp : General p) (lo : Opposite p)
    (free : E107SeedRepair.AgreesOutside E107SeedRepair.guards (p ∘ small)) (few : RankedAllowanceAt 3 p)
    (avoid : ¬∃ g : Fin 7 → FixedLabel, ConvexIndependent ℝ (p ∘ g)) :
    encode (E107SeedRepair.readWord (p ∘ small)) ∈ remainingCodes := by
  have inject : Function.Injective small := fun _ _ eq => Fin.ext (congrArg (fun x : FixedLabel => x.val) eq)
  have sub : E107SeedRepair.OrdinarySeed (p ∘ small) := fun _ _ _ ij ik jk =>
    gp _ _ _ (inject.ne ij) (inject.ne ik) (inject.ne jk)
  exact remaining_member (E107SeedRepair.fits_readWord _ sub free) gp lo few avoid

#print axioms candidate_profile_count
#print axioms seed_readback_member
#print axioms stationary_readback_member
#print axioms avoiding_member
#print axioms cube_agrees
#print axioms remaining_member
#print axioms at_most_two_hundred
#print axioms at_most_one_ninety_two
end E107SeedGuardCensus
