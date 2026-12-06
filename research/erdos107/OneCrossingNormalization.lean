import ZeroCrossingGeometry
import ZeroCrossingTwins
import Mathlib.GroupTheory.Perm.Fin

/-! # Pointing one old vertex and sorting the other twelve

There are 221 pairs between the seventeen flanks and the thirteen old
vertices. A unique crossing singles out one old vertex and one flank.
The old vertex may be named 32 while the other twelve retain increasing
angular order at anchor 0. The sixteen unaffected signs at the marked
vertex still agree at the two anchors.
-/
namespace E107OneCrossing
open Finset E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107RealIntervalCoverage (Reaches)
open scoped Classical

def pairs : Finset (Label × Label) := (univ.filter Wing) ×ˢ (univ.filter Extra)

theorem pair_count : pairs.card=221 := by decide +kernel

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

def Crosses (p : Label → V) (r z : Label) : Prop :=
  ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z))

noncomputable def crossings (p : Label → V) : Finset (Label × Label) :=
  pairs.filter fun rz => Crosses p rz.1 rz.2

def AtMostOne (p : Label → V) : Prop := (crossings p).card≤1
def Agrees (p : Label → Point) (r z : Label) : Prop := 0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z)
def IncreasingRest (p : Label → Point) : Prop :=
  ∀ i j : Label, Extra i → i<j → j<32 → 0<orient (p 0) (p i) (p j)

def otherRank : Equiv.Perm Label := Equiv.swap 4 5

def FlankOrders (p : Label → Point) : Prop :=
  ∀ i j, Wing i → Wing j →
    (i<j → 0<orient (p 0) (p i) (p j)) ∧ (otherRank i<otherRank j → 0<orient (p 1) (p i) (p j))

/-- The marked point has a single crossed flank. All the remaining
anchor-orientation comparisons, including sixteen at label 32, agree. -/
def PointedCase (p : Label → Point) : Prop :=
  ∃ t : Label, Wing t ∧ orient (p 0) (p t) (p 32)<0 ∧ 0<orient (p 1) (p t) (p 32) ∧
    ∀ r z, Wing r → Extra z → (r≠t ∨ z≠32) → Agrees p r z

theorem mem_crossings {p : Label → V} {r z : Label} :
    (r,z)∈crossings p ↔ Wing r ∧ Extra z ∧ Crosses p r z := by
  simp [crossings,pairs,and_assoc]

theorem at_most_one_iff {p : Label → V} : AtMostOne p ↔
    ∀ r z s w, Wing r → Extra z → Crosses p r z → Wing s → Extra w → Crosses p s w → r=s ∧ z=w := by
  constructor
  · intro h r z s w hr hz hx hs hw hy
    have eq := card_le_one_iff.mp h (mem_crossings.mpr ⟨hr,hz,hx⟩) (mem_crossings.mpr ⟨hs,hw,hy⟩)
    exact Prod.mk.inj eq
  · intro h
    apply card_le_one_iff.mpr
    rintro ⟨r,z⟩ ⟨s,w⟩ hx hy
    obtain ⟨hr,hz,x⟩ := mem_crossings.mp hx
    obtain ⟨hs,hw,y⟩ := mem_crossings.mp hy
    have eq := h r z s w hr hz x hs hw y
    exact Prod.ext eq.1 eq.2

theorem zero_or_single {p : Label → Point} (one : AtMostOne p) :
    NoCross p ∨ ∃ r z, Wing r ∧ Extra z ∧ Crosses p r z ∧
      ∀ s w, Wing s → Extra w → (s≠r ∨ w≠z) → ¬Crosses p s w := by
  classical
  by_cases empty : NoCross p
  · exact Or.inl empty
  · unfold NoCross at empty
    push Not at empty
    obtain ⟨r,z,hr,hz,hit⟩ := empty
    refine Or.inr ⟨r,z,hr,hz,hit,?_⟩
    intro s w hs hw diff other
    have eq := at_most_one_iff.mp one s w r z hs hw other hr hz hit
    exact diff.elim (fun n => n eq.1) (fun n => n eq.2)

theorem agrees_away {p : Label → Point} (gp : Ordinary p) (hi : Above p) (lo : Below p)
    {r z : Label} (wr : Wing r) (ez : Extra z) (missed : ¬Crosses p r z) : Agrees p r z := by
  apply (zero_crossing_iff (hi r wr) (lo z ez) (gp 0 r z
    (by rintro rfl; exact (by decide : ¬Wing 0) wr)
    (by rintro rfl; exact (by decide : ¬Extra 0) ez)
    (by rintro rfl; have := wr.2; unfold Extra at ez; omega))).mp
  exact Classical.byContradiction missed

/-- The inverted second twin cannot be the unique crossing at a wall. -/
theorem unique_excludes_second_twin {p : Label → Point} (one : AtMostOne p) (hi : Above p) (lo : Below p)
    (forward : 0<orient (p 0) (p 4) (p 5)) (reverse : orient (p 1) (p 4) (p 5)<0) {z : Label} (ez : Extra z) :
    ¬Crosses p 5 z := by
  intro hit
  have first := inverted_crossings_nested (hi 4 (by decide)) (hi 5 (by decide)) (lo z ez) forward reverse hit
  have eq := (at_most_one_iff.mp one 4 z 5 z (by decide) ez first (by decide) ez hit).1
  exact (by decide : (4:Label)≠5) eq

def FixesSeed (π : Equiv.Perm Label) : Prop := ∀ i : Label, i.val<20 → π i=i

theorem old_iff {π : Equiv.Perm Label} (fixes : FixesSeed π) (i : Label) : Extra (π i) ↔ Extra i := by
  by_cases hi : i.val<20
  · rw [fixes i hi]
  · constructor
    · intro _; exact le_of_not_gt hi
    · intro old
      by_contra ho
      have eq := π.injective (fixes (π i) (lt_of_not_ge ho))
      rw [eq] at ho
      exact ho old

/-- A chart built from any one old point aligns the anchor chord with
the horizontal axis. Its determinant is the strict old-side height. -/
theorem sort_old {p : Label → Point} (gp : Ordinary p) (lo : Below p) :
    ∃ π : Equiv.Perm Label, FixesSeed π ∧ Ordered (p ∘ π) := by
  let scale := -orient (p 0) (p 1) (p 20)
  let q (i : Label) : Point := (-orient (p 0) (p 20) (p i), -orient (p 0) (p 1) (p i))
  have pos : 0<scale := neg_pos.mpr (lo 20 (by decide))
  have horizontal : (q 1).1<(q 0).1 := sub_pos.mp
    ((show (q 0).1-(q 1).1=scale by dsimp [q,scale,orient]; ring).trans_gt pos)
  have scaled (i j k : Label) : orient (q i) (q j) (q k)=scale*orient (p i) (p j) (p k) := by
    dsimp [q,scale,orient]; ring
  obtain ⟨π,fixes,_,sorted⟩ := E107ManyWedgeWall.sort_extras 20 (0:Label) 1 q horizontal
    (fun i ei => (scaled ..).trans_lt (mul_neg_of_pos_of_neg pos (lo i ei))) (by
      intro i j ei ej ne
      rw [scaled]
      exact mul_ne_zero pos.ne' (gp 0 i j (by rintro rfl; exact (by decide : ¬Extra 0) ei)
        (by rintro rfl; exact (by decide : ¬Extra 0) ej) ne))
  refine ⟨π,fixes,?_⟩
  intro i j ei ij
  simp only [Function.comp_apply,fixes 0 (by decide)]
  exact (mul_pos_iff_of_pos_left pos).mp ((scaled ..) ▸ sorted i j ei ij)

private theorem skip_value (k i : Label) (last : i<32) :
    (Fin.cycleIcc k 32 i).val = if i<k then i.val else i.val+1 := by
  by_cases before : i<k
  · rw [Fin.cycleIcc_of_lt before,if_pos before]
  · rw [Fin.cycleIcc_of_ge_of_lt (le_of_not_gt before) last,if_neg before]
    have inc : ∀ i : Label, i<32 → (i+1).val=i.val+1 := by decide +kernel
    exact inc i last

private theorem skip_strict (a b k : ℕ) (h : a<b) :
    (if a<k then a else a+1)<(if b<k then b else b+1) := by split_ifs <;> omega

/-- Put any chosen old point last without changing the relative order
of the other twelve. The position of the chosen ray is unrestricted. -/
theorem point_and_sort {p : Label → Point} (gp : Ordinary p) (lo : Below p) (z : Label) (ez : Extra z) :
    ∃ π : Equiv.Perm Label, FixesSeed π ∧ π 32=z ∧ IncreasingRest (p ∘ π) := by
  obtain ⟨σ,fixes,sorted⟩ := sort_old gp lo
  let k := σ.symm z
  have ek : Extra k := (old_iff fixes k).mp (by simpa [k] using ez)
  let τ := Fin.cycleIcc k 32
  have fixed (i : Label) (small : i.val<20) : τ i=i := Fin.cycleIcc_of_lt (show i<k from small.trans_le ek)
  have last : τ 32=k := Fin.cycleIcc_of_last (show k≤32 from Fin.le_last k)
  refine ⟨τ.trans σ,fun i hi => (congrArg σ (fixed i hi)).trans (fixes i hi),?_,?_⟩
  · exact (congrArg σ last).trans (σ.apply_symm_apply z)
  · intro i j ei ij hj
    have vi := skip_value k i (ij.trans hj)
    have vj := skip_value k j hj
    change (τ i).val=_ at vi
    change (τ j).val=_ at vj
    have asc : τ i<τ j := by
      change (τ i).val<(τ j).val
      rw [vi,vj]
      exact skip_strict i.val j.val k.val ij
    have old : Extra (τ i) := by unfold Extra; rw [vi]; split <;> omega
    have turn := sorted (τ i) (τ j) old asc
    change 0<orient (p (σ (τ 0))) (p (σ (τ i))) (p (σ (τ j)))
    rw [fixed 0 (by decide)]
    exact turn

#print axioms pair_count
#print axioms at_most_one_iff
#print axioms zero_or_single
#print axioms unique_excludes_second_twin
#print axioms sort_old
#print axioms point_and_sort
end E107OneCrossing
