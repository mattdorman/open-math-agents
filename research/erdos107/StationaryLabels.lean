import FiniteSecantExtension
import ZeroCrossingGeometry
import SingleCrossingInsertion
import ZeroCrossingSurvival

/-! # A 32-label configuration with no moving vertex -/
namespace E107StationaryLabels
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Wing Extra Ordinary Above Below)
open Finset EuclideanGeometry

abbrev FixedLabel := Fin 32
abbrev Old (i : FixedLabel) : Prop := 19 ≤ i.val
abbrev Flank (i : FixedLabel) : Prop := 2 ≤ i.val ∧ i.val<19

def full (i : FixedLabel) : Label := ⟨if i.val<19 then i.val else i.val+1,by split <;> omega⟩
def down (i : Label) : FixedLabel := ⟨if i.val<19 then i.val else i.val-1,by split <;> omega⟩

theorem down_full : ∀i, down (full i)=i := by decide +kernel
theorem full_down : ∀i : Label, i≠19 → full (down i)=i := by decide +kernel
theorem full_fixed : ∀i : FixedLabel, full i≠19 := by decide +kernel
theorem full_old : ∀i : FixedLabel, Extra (full i) ↔ Old i := by decide +kernel
theorem full_flank : ∀i : FixedLabel, Wing (full i) ↔ Flank i := by decide +kernel
theorem down_old : ∀i : Label, Extra i → Old (down i) := by decide +kernel
theorem down_flank : ∀i : Label, Wing i → Flank (down i) := by decide +kernel

def General (p : FixedLabel → Point) : Prop :=
  ∀ i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k) ≠ 0

/-- Extend an ordinary configuration by a single unused position. -/
theorem extend (p : FixedLabel → Point) (gp : General p) :
    ∃ q : Label → Point, Ordinary q ∧ ∀ i, q (full i)=p i := by
  have inj : Function.Injective p := by
    intro i j e
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (show ∀i j : FixedLabel, ∃k, i≠k ∧ j≠k by decide +kernel) i j
    have h := gp _ _ _ ne ik jk
    simp [e,orient] at h
  obtain ⟨b,off⟩ := E107SecantExtension.off_secants p inj
  let q (i : Label) := if i=19 then b else p (down i)
  have same (i : Label) (hi : i≠19) : q i = p (down i) := if_neg hi
  have mid : q 19=b := if_pos rfl
  have neDown {i j : Label} (hi : i≠19) (hj : j≠19) (ij : i≠j) : down i≠down j := by
    intro e
    exact ij (((full_down i hi).symm.trans (congrArg full e)).trans (full_down j hj))
  refine ⟨q,?_,fun i => (same _ (full_fixed i)).trans (congrArg p (down_full i))⟩
  intro i j k ij ik jk
  by_cases a : i=19
  · subst i
    rw [mid,same j ij.symm,same k ik.symm]
    have cycle (u v : Point) : orient b u v=orient u v b := by unfold orient;ring
    rw [cycle]
    exact off _ _ (neDown ij.symm ik.symm jk)
  by_cases c : j=19
  · subst j
    rw [same i a,mid,same k jk.symm]
    have opposite (u v : Point) : orient u b v = -orient u v b := by unfold orient;ring
    rw [opposite]
    exact neg_ne_zero.mpr (off _ _ (neDown a jk.symm ik))
  by_cases d : k=19
  · subst k
    rw [same i a,same j c,mid]
    exact off _ _ (neDown a c ij)
  rw [same _ a,same _ c,same _ d]
  exact gp _ _ _ (neDown a c ij) (neDown a d ik) (neDown c d jk)

/-- Match all orientations on the two anchors and seventeen fixed flanks. -/
def Matches (p : FixedLabel → Point) : Prop := ∀ i j k : FixedLabel,
  i.val<19 → j.val<19 → k.val<19 →
    E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords (full i) (full j) (full k)≠0 →
    0 < (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords (full i) (full j) (full k) : ℝ) *
      orient (p i) (p j) (p k)

def Opposite (p : FixedLabel → Point) : Prop := ∀ z, Old z → orient (p 0) (p 1) (p z)<0

def OneCrossing {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : FixedLabel → V) : Prop :=
  ∀ r z s w, Flank r → Old z → ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) →
    Flank s → Old w → ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p s) (p w)) → r=s ∧ z=w

theorem on_stationary {V : Type*} {p : FixedLabel → V} {q : Label → V}
    (same : ∀i, q (full i)=p i) (i : Label) (hi : i≠19) : q i=p (down i) := by
  rw [←same,full_down i hi]

#print axioms extend
end E107StationaryLabels
