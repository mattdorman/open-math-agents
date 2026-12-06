import StationaryCrossingExceptions
import Mathlib.Order.Preorder.Finite

/-! # The angularly ranked crossing count is an intrinsic natural number

Only the thirteen opposite points are relabeled. Strict orientation at the first
anchor determines their sorting permutation uniquely. Thus a prescribed exception
list removes the same geometric segments under every valid angular sorting.
-/
open private E107StationaryCrossingExceptions.old_iff from StationaryCrossingExceptions

namespace E107StationaryCrossingExceptions
open Finset
open E107MutationSaturation (Point orient)
open E107StationaryLabels (FixedLabel Old Opposite General full down crossingPairs)

/-- Exact cardinality after the old points are sorted at the first anchor. -/
def RankedExactly (n : ℕ) (p : FixedLabel → Point) : Prop :=
  ∃ π : Equiv.Perm FixedLabel, (∀ i : FixedLabel, i.val<19 → π i=i) ∧ SortedOld (p ∘ π) ∧
    (crossingPairs (p ∘ π) \ stationaryExceptions).card = n

theorem allowance_of_exact {p : FixedLabel → Point} {n k : ℕ}
    (h : RankedExactly n p) (le : n ≤ k) : RankedAllowanceAt k p := by
  obtain ⟨π,keeps,angular,count⟩ := h
  exact ⟨π,keeps,angular,count.trans_le le⟩

/-- There is an angular sorting permutation even when the points arrive with arbitrary labels. -/
theorem angular_sort (p : FixedLabel → Point) (gp : General p) (lo : Opposite p) :
    ∃ π : Equiv.Perm FixedLabel, (∀i : FixedLabel, i.val<19 → π i=i) ∧ SortedOld (p ∘ π) := by
  obtain ⟨q,reg,same⟩ := E107StationaryLabels.extend p gp
  obtain ⟨π,keeps,angle⟩ := E107OneCrossing.sort_old reg (E107StationaryLabels.lift_below same lo)
  have mid : π 19=19 := keeps 19 (by decide)
  have invMid : π.symm 19=19 := π.injective (by simp [mid])
  let forward (i : FixedLabel) := down (π (full i))
  let backward (i : FixedLabel) := down (π.symm (full i))
  have first (i : FixedLabel) : full (forward i)=π (full i) :=
    E107StationaryLabels.full_down _ (fun eq => E107StationaryLabels.full_fixed i (π.injective (eq.trans mid.symm)))
  have second (i : FixedLabel) : full (backward i)=π.symm (full i) :=
    E107StationaryLabels.full_down _ (fun eq => E107StationaryLabels.full_fixed i (π.symm.injective (eq.trans invMid.symm)))
  let σ : Equiv.Perm FixedLabel := ⟨forward,backward,fun i => by
    change down (π.symm (full (forward i)))=i
    rw [first,Equiv.symm_apply_apply,E107StationaryLabels.down_full],fun i => by
    change down (π (full (backward i)))=i
    rw [second,Equiv.apply_symm_apply,E107StationaryLabels.down_full]⟩
  have before : ∀ i : FixedLabel, i.val<19 → (full i).val<20 := by decide +kernel
  have inc : ∀ i j : FixedLabel, i<j → full i<full j := by decide +kernel
  have points (i : FixedLabel) : p (σ i)=q (π (full i)) := (same (forward i)).symm.trans (congrArg q (first i))
  refine ⟨σ,?_,?_⟩
  · intro i hi
    change down (π (full i))=i
    rw [keeps _ (before i hi),E107StationaryLabels.down_full]
  · intro i j oi ij
    change 0 < orient (p (σ 0)) (p (σ i)) (p (σ j))
    rw [points,points,points]
    exact angle (full i) (full j) ((E107StationaryLabels.full_old i).mpr oi) (inc i j ij)

/-- Strict angular order leaves no choice of which opposite point has a given rank. -/
theorem angular_sort_unique {p : FixedLabel → Point} {π σ : Equiv.Perm FixedLabel}
    (hp : ∀ i : FixedLabel, i.val<19 → π i=i) (ap : SortedOld (p ∘ π))
    (hs : ∀ i : FixedLabel, i.val<19 → σ i=i) (asort : SortedOld (p ∘ σ)) : π=σ := by
  let e := π.trans σ.symm
  have unroll (i : FixedLabel) : σ (e i)=π i := σ.apply_symm_apply _
  have keep (i : FixedLabel) (hi : i.val<19) : e i=i := σ.injective ((unroll i).trans ((hp i hi).trans (hs i hi).symm))
  have strict : StrictMono e := by
    intro i j ij
    by_cases oi : Old i
    · have oj : Old j := oi.trans (show i.val ≤ j.val from ij.le)
      by_contra h
      have backwards : e j < e i := lt_of_le_of_ne (le_of_not_gt h) (e.injective.ne ij.ne).symm
      have a := ap i j oi ij
      have b := asort (e j) (e i) ((E107StationaryCrossingExceptions.old_iff keep j).mpr oj) backwards
      change 0<orient (p (π 0)) (p (π i)) (p (π j)) at a
      change 0<orient (p (σ 0)) (p (σ (e j))) (p (σ (e i))) at b
      rw [hp 0 (by decide)] at a
      rw [hs 0 (by decide),unroll,unroll] at b
      have flip : orient (p 0) (p (π j)) (p (π i)) = -orient (p 0) (p (π i)) (p (π j)) := by unfold orient;ring
      exact (neg_pos.mp (flip ▸ b)).not_gt a
    · have small : i.val<19 := lt_of_not_ge oi
      rw [keep i small]
      by_cases oj : Old j
      · exact (show i.val < (e j).val from small.trans_le ((E107StationaryCrossingExceptions.old_iff keep j).mpr oj))
      · rwa [keep j (lt_of_not_ge oj)]
  apply Equiv.ext
  intro i
  exact (unroll i).symm.trans (congrArg σ (congrFun strict.eq_id i))

theorem unique_ranked_count (p : FixedLabel → Point) (gp : General p) (lo : Opposite p) :
    ∃! n : ℕ, RankedExactly n p := by
  obtain ⟨π,hπ,sπ⟩ := angular_sort p gp lo
  refine ⟨_,⟨π,hπ,sπ,rfl⟩,?_⟩
  rintro n ⟨σ,hσ,sσ,eq⟩
  obtain rfl := angular_sort_unique hπ sπ hσ sσ
  exact eq.symm

#print axioms angular_sort_unique
#print axioms unique_ranked_count
end E107StationaryCrossingExceptions
