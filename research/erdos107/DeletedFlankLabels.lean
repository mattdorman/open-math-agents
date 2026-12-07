import ExteriorSecantExtension
import DeletedFlankSupport
import StationaryWitnessTransport

/-! # Thirty-one independent labels

Compact labels 0 and 1 are the anchors, 2 through 17 the retained
flanks, and 18 through 30 the opposite points. The inclusion in the
certificate's historical numbering skips exactly 8 and 19.
-/
namespace E107DeletedFlank
open Finset
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Ordinary Above Below)
open E107StationaryLabels (FixedLabel)
open E107ManyWedgeCertificate (referenceTurn)
open scoped Classical

abbrev I := Fin 31
abbrev Old (i : I) := 18 ≤ i.val
abbrev Flank (i : I) := 2 ≤ i.val ∧ i.val<18

def keep (i : I) : FixedLabel := ⟨if i.val<8 then i.val else i.val+1,by split <;> omega⟩
def lower (i : FixedLabel) : I := ⟨if i.val<8 then i.val else i.val-1,by split <;> omega⟩
def full (i : I) : Label := E107StationaryLabels.full (keep i)
def down (i : Label) : I := lower (E107StationaryLabels.down i)
abbrev Kept (i : Label) : Prop := i≠8 ∧ i≠19

theorem down_full : ∀ i, down (full i)=i := by decide +kernel
theorem full_down : ∀ i : Label, Kept i → full (down i)=i := by decide +kernel
theorem full_kept : ∀ i, Kept (full i) := by decide +kernel
theorem full_old : ∀ i, E107ZeroCrossing.Extra (full i) ↔ Old i := by decide +kernel
theorem down_old : ∀ i, E107ZeroCrossing.Extra i → Old (down i) := by decide +kernel
theorem full_flank : ∀ i, E107ZeroCrossing.Wing (full i) ↔ Flank i := by decide +kernel
theorem down_flank : ∀ i, E107ZeroCrossing.Wing i → i≠8 → Flank (down i) := by decide +kernel
theorem full_strict : StrictMono full := by intro i j; exact (by decide +kernel : ∀i j : I, i<j → full i<full j) i j

def General (p : I → Point) : Prop := ∀ i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0
def Opposite (p : I → Point) : Prop := ∀ z, Old z → orient (p 0) (p 1) (p z)<0
def Sorted (p : I → Point) : Prop := ∀ i j, Old i → i<j → 0<orient (p 0) (p i) (p j)
def Matches (p : I → Point) : Prop := ∀ i j k : I, i.val<18 → j.val<18 → k.val<18 →
    referenceTurn E107ZeroCrossingSources.coords (full i) (full j) (full k)≠0 →
    0<(referenceTurn E107ZeroCrossingSources.coords (full i) (full j) (full k) : ℝ)*orient (p i) (p j) (p k)
def HasSeven (p : I → Point) : Prop :=
  ∃ g : Fin 7 → I, (∃j, Old (g j)) ∧ ConvexIndependent ℝ (p ∘ g)

theorem on_retained {V : Type*} {p : I → V} {q : Label → V} (same : ∀ i, q (full i)=p i)
    {i : Label} (kept : Kept i) : q i=p (down i) := by rw [←same,full_down i kept]

/-- General position on the 31 inputs gives two ordinary spare labels.
The first spare is high and crosses no opposite point; only its
incidence signs, not an extended seed order type, are prescribed. -/
theorem extend (p : I → Point) (gp : General p) (lo : Opposite p) :
    ∃ q : Label → Point, Ordinary q ∧ (∀i, q (full i)=p i) ∧ 0<orient (q 0) (q 1) (q 8) ∧
      ∀z, E107ZeroCrossing.Extra z → 0<orient (q 0) (q 8) (q z) ∧ 0<orient (q 1) (q 8) (q z) := by
  classical
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (by decide +kernel : ∀ i j : I, ∃k, i≠k ∧ j≠k) i j
    have bad := gp i j k ne ik jk
    simp [eq,orient] at bad
  obtain ⟨w,off,high,sides⟩ := E107ExteriorSecant.clean_point p inj 0 1 (by decide) Old lo
  let t (i : FixedLabel) := if i=8 then w else p (lower i)
  have atEight : t 8=w := if_pos rfl
  have away (i : FixedLabel) (ne : i≠8) : t i=p (lower i) := if_neg ne
  have round : ∀i, lower (keep i)=i := by decide +kernel
  have back : ∀i : FixedLabel, i≠8 → keep (lower i)=i := by decide +kernel
  have neLower {i j : FixedLabel} (ni : i≠8) (nj : j≠8) (ij : i≠j) : lower i≠lower j := by
    intro equality
    exact ij (((back i ni).symm.trans (congrArg keep equality)).trans (back j nj))
  have framed : E107StationaryLabels.General t := by
    intro i j k ij ik jk
    by_cases hi : i=8
    · subst i; rw [atEight,away _ ij.symm,away _ ik.symm]
      have rev (u v : Point) : orient w u v=orient u v w := by unfold orient; ring
      rw [rev]; exact off _ _ (neLower ij.symm ik.symm jk)
    by_cases hj : j=8
    · subst j; rw [away _ hi,atEight,away _ jk.symm]
      have rev (u v : Point) : orient u w v= -orient u v w := by unfold orient; ring
      rw [rev]; exact neg_ne_zero.mpr (off _ _ (neLower hi jk.symm ik))
    by_cases hk : k=8
    · subst k; rw [away _ hi,away _ hj,atEight]; exact off _ _ (neLower hi hj ij)
    rw [away _ hi,away _ hj,away _ hk]
    exact gp _ _ _ (neLower hi hj ij) (neLower hi hk ik) (neLower hj hk jk)
  obtain ⟨q,ordinary,same⟩ := E107StationaryLabels.extend t framed
  have kept (i : I) : q (full i)=p i := by
    rw [full,same,away _ ((by decide +kernel : ∀ i : I, keep i≠8) i),round]
  have c : q 0=p 0 := kept 0
  have a : q 1=p 1 := kept 1
  have f8 : q 8=w := (same 8).trans atEight
  refine ⟨q,ordinary,kept,?_,?_⟩
  · rw [c,a,f8]; exact high
  · intro z ez
    have kz : Kept z := by constructor <;> rintro rfl <;> exact (by decide : ¬E107ZeroCrossing.Extra _) ez
    rw [c,a,f8,on_retained kept kz]
    exact sides _ (down_old _ ez)

theorem lift_order {p : I → Point} {q : Label → Point} (same : ∀ i, q (full i)=p i) (seed : Matches p) :
    E107DeletedSupport.RetainedOrder q := by
  intro i j k hi hj hk ni nj nk
  have below : ∀ u : Label, u.val<19 → u≠8 → (down u).val<18 := by decide +kernel
  have kept (u : Label) (hu : u.val<19) (nu : u≠8) : Kept u := ⟨nu,fun e=>by subst u; exact hu.false⟩
  have s := seed (down i) (down j) (down k) (below i hi ni) (below j hj nj) (below k hk nk)
  rw [full_down i (kept i hi ni),full_down j (kept j hj nj),full_down k (kept k hk nk)] at s
  simpa only [on_retained same (kept i hi ni),on_retained same (kept j hj nj),on_retained same (kept k hk nk)] using s

private theorem high_seeds : ∀r : I, Flank r →
    0<referenceTurn E107ZeroCrossingSources.coords (full 0) (full 1) (full r) := by decide +kernel

theorem lift_high {p : I → Point} {q : Label → Point} (same : ∀i, q (full i)=p i) (seed : Matches p)
    (high8 : 0<orient (q 0) (q 1) (q 8)) : Above q := by
  intro r wr
  by_cases eq : r=8
  · exact eq ▸ high8
  have kept : Kept r := ⟨eq,fun e=>by subst r; exact (by decide : ¬E107ZeroCrossing.Wing 19) wr⟩
  have wing := down_flank r wr eq
  have hz := high_seeds _ wing
  have pos : (0:ℝ)<referenceTurn E107ZeroCrossingSources.coords (full 0) (full 1) (full (down r)) := by exact_mod_cast hz
  rw [show q 0=p 0 from same 0,show q 1=p 1 from same 1,on_retained same kept]
  exact (mul_pos_iff_of_pos_left pos).mp (seed 0 1 (down r) (by decide) (by decide) wing.2 hz.ne')

theorem lift_low {p : I → Point} {q : Label → Point} (same : ∀i, q (full i)=p i) (lo : Opposite p) : Below q := by
  intro z ez
  have kept : Kept z := by constructor <;> rintro rfl <;> exact (by decide : ¬E107ZeroCrossing.Extra _) ez
  rw [show q 0=p 0 from same 0,show q 1=p 1 from same 1,on_retained same kept]
  exact lo _ (down_old _ ez)

theorem lift_sorted {p : I → Point} {q : Label → Point} (same : ∀i, q (full i)=p i) (sorted : Sorted p) :
    E107ZeroCrossing.Ordered q := by
  intro i j oi ij
  have oj : E107ZeroCrossing.Extra j := oi.trans ij.le
  have kept (u : Label) (eu : E107ZeroCrossing.Extra u) : Kept u := by
    constructor <;> rintro rfl <;> exact (by decide : ¬E107ZeroCrossing.Extra _) eu
  have inc : ∀ i j : Label, E107ZeroCrossing.Extra i → i<j → down i<down j := by decide +kernel
  rw [show q 0=p 0 from same 0,on_retained same (kept i oi),on_retained same (kept j oj)]
  exact sorted _ _ (down_old _ oi) (inc i j oi ij)

theorem restrict_witness {p : I → Point} {q : Label → Point} (same : ∀i, q (full i)=p i)
    (witness : E107DeletedSupport.Witness E107DeletedSupport.omitted q) : HasSeven p := by
  obtain ⟨g,avoid,⟨j,old⟩,convex⟩ := witness
  have ke (i) : Kept (g i) := by simpa only [E107DeletedSupport.omitted,mem_insert,mem_singleton,not_or] using avoid i
  have eq : p ∘ (down ∘ g)=q ∘ g := funext fun i => (on_retained same (ke i)).symm
  exact ⟨down ∘ g,⟨j,down_old _ old⟩,eq ▸ convex⟩

#print axioms extend
#print axioms lift_order
#print axioms lift_high
#print axioms restrict_witness
end E107DeletedFlank
