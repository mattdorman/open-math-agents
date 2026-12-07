import SeedSplitMinor
import SeedFamilyTransfer

/-! # The split obstruction persists across the eight seed types

The six labels 0, 1, 2, 4, 5, 6 avoid label 8. All of their triples
also avoid the three seed entries allowed to vary. Thus neither freedom
can repair this obstruction, even in a larger signed split host.
-/
namespace E107RetainedSplitMinor
open Finset E107SignedSplit E107SixPointSplit E107WindowCriterion
open E107MutationSaturation (Point orient)
open E107SeedFamily (I ref large omitted Agrees)
open E107SeedSplitMinor (InSplit)
open scoped Classical

def labels : Role→I := ![0,1,2,4,5,6]
private noncomputable def raw (a b c : Role) := ref (labels a) (labels b) (labels c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem data :
    Function.Injective labels ∧ (∀i,labels i≠8) ∧
    (∀i j k,omitted (large (labels i),large (labels j),large (labels k))=false) ∧
    (∀r,0 < raw 0 1 (ray r)) ∧ (∀r t,r < t → 0 < raw 0 (ray r) (ray t)) ∧
    (∀r t,r < t → 0 < raw 1 (ray (exchange 1 r)) (ray (exchange 1 t))) ∧
    raw 2 3 5 < 0 := by decide +kernel

/-- Any choice of the point numbered 8 is immaterial here. Only the fixed
signed triples on the retained labels are assumed. -/
def AgreesOffEight (p : I→Point) := ∀i j k : I,i≠8 → j≠8 → k≠8 →
  omitted (large i,large j,large k)=false → ref i j k≠0 →
  0 < (ref i j k : ℝ)*orient (p i) (p j) (p k)

theorem forbids {p : I→Point} (given : AgreesOffEight p) : ¬Separated (p ∘ labels) := by
  obtain ⟨_,kept,anchored,high,left,right,down⟩:=data
  have scaled (i j k : Role) (nz : raw i j k ≠ 0) :
      0 < (raw i j k:ℝ)*area (p (labels i)) (p (labels j)) (p (labels k)) :=
    given _ _ _ (kept i) (kept j) (kept k) (anchored _ _ _) nz
  have positive (i j k : Role) (h : 0 < raw i j k) :=
    (mul_pos_iff_of_pos_left (show 0 < (raw i j k:ℝ) by exact_mod_cast h)).mp (scaled i j k h.ne')
  have frame : Frame (p ∘ labels) 1 :=
    ⟨fun r=>positive _ _ _ (high r),fun r t rt=>positive _ _ _ (left r t rt),
      fun r t rt=>positive _ _ _ (right r t rt)⟩
  have miss : determining (p ∘ labels) 1 < 0 := by
    change area (p (labels 2)) (p (labels 3)) (p (labels 5)) < 0
    by_contra! no
    exact (mul_nonpos_of_nonpos_of_nonneg (show (raw 2 3 5:ℝ) ≤ 0 by exact_mod_cast down.le) no).not_gt
      (scaled _ _ _ down.ne)
  exact fun split=>miss.not_gt ((cut_iff frame miss.ne).mp split)

theorem retained_eighteen {p : I→Point} (given : AgreesOffEight p) :
    ¬InSplit p ((univ : Finset I).erase 8) := by
  rintro ⟨T,z,y,h,fit,part⟩
  let f : Role ↪ ℕ := ⟨fun i=>h (labels i),h.injective.comp data.1⟩
  have present i := part (labels i) (mem_erase.mpr ⟨data.2.1 i,mem_univ _⟩)
  apply forbids given
  apply E107SplitInheritance.six_inherits T (turnColor y) z fit _ f (fun i=>(present i).1)
  intro i j k
  change decide (0 < area (y (h (labels i))) (y (h (labels j))) (y (h (labels k)))) = _
  rw [(present i).2,(present j).2,(present k).2]
  rfl

theorem eight_types {p : I→Point} (given : Agrees p) : ¬InSplit p univ := by
  rintro ⟨T,z,y,h,fit,part⟩
  apply retained_eighteen (p:=p) (fun i j k _ _ _=>given i j k)
  exact ⟨T,z,y,h,fit,fun i _=>part i (mem_univ _)⟩

#print axioms forbids
#print axioms retained_eighteen
#print axioms eight_types
end E107RetainedSplitMinor
