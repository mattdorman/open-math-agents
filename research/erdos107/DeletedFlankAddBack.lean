import DeletedFlankExample
import StationaryCrossingCount

/-! # Adding a high flank that crosses every opposite vertex

Place the spare flank at the supplied point just above the chord in
the positive-flank orientation. This yields 32 ordinary points and
23 actual crossings. The added flank is first at anchor 0 and last at anchor 1, while
the old angular twins remain inverted.
-/
open private E107DeletedExample.coord from DeletedFlankExample
namespace E107DeletedAddBack
open Lean Elab Term Finset E107DeletedFlank
open E107StationaryLabels (FixedLabel)
open E107MutationSaturation (Point orient)
open E107ManyWedgeCertificate (referenceTurn)
open scoped Classical

private meta def readOutside : TermElabM (ℤ×ℤ) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok data := Json.parse (←IO.FS.readFile (dir / "deleted_flank_eight_example.json")) | throwError "invalid example"
  let .ok [x,y] := data.getObjValAs? (List Int) "before" | throwError "missing outside point"
  return (x,y)

elab "outsideFlankPoint%" : term => return toExpr (←readOutside)
private def added : ℤ×ℤ := outsideFlankPoint%
private def pos (i : FixedLabel) := if i=8 then added else E107DeletedExample.coord (lower i)
noncomputable def point (i : FixedLabel) : Point := (((pos i).1 : ℝ),((pos i).2 : ℝ))
private def D (i j k : FixedLabel) := ((pos j).1-(pos i).1)*((pos k).2-(pos i).2) -
  ((pos j).2-(pos i).2)*((pos k).1-(pos i).1)

private theorem castD (i j k) : orient (point i) (point j) (point k)=(D i j k : ℝ) := by
  simp only [orient,point,D,Int.cast_mul,Int.cast_sub]

theorem keeps_control (i : I) : point (keep i)=E107DeletedExample.point i := by
  have ne := (by decide +kernel : ∀ i : I, keep i≠8) i
  have eq := (by decide +kernel : ∀ i : I, lower (keep i)=i) i
  simp only [point,pos,if_neg ne,eq,E107DeletedExample.point]

set_option maxHeartbeats 0 in
private theorem regular_data : ∀ i j k : FixedLabel, i≠j → i≠k → j≠k → D i j k≠0 := by
  intro i; fin_cases i <;> as_aux_lemma => decide +kernel

theorem ordinary : E107StationaryLabels.General point := by
  intro i j k ij ik jk; rw [castD]; exact_mod_cast regular_data i j k ij ik jk

private def hits : Finset (FixedLabel × FixedLabel) := univ.filter fun t =>
  E107StationaryLabels.Flank t.1 ∧ E107StationaryLabels.Old t.2 ∧ D 0 t.1 t.2<0 ∧ 0<D 1 t.1 t.2

set_option maxHeartbeats 0 in
private theorem incidence_data :
    (∀ r, E107StationaryLabels.Flank r → 0<D 0 1 r) ∧
    (∀ z, E107StationaryLabels.Old z → D 0 1 z<0) ∧ hits.card=23 ∧
    (∀ z, E107StationaryLabels.Old z → (8,z)∈hits) := by decide +kernel

private theorem hit_set : E107StationaryLabels.crossingPairs point=hits := by
  ext ⟨r,z⟩
  rw [E107StationaryLabels.mem_crossingPairs]
  simp only [hits,mem_filter,mem_univ,true_and]
  refine and_congr_right (fun fl => and_congr_right fun old => ?_)
  have hi : 0<orient (point 0) (point 1) (point r) := by rw [castD]; exact_mod_cast incidence_data.1 r fl
  have lo : orient (point 0) (point 1) (point z)<0 := by rw [castD]; exact_mod_cast incidence_data.2.1 z old
  rw [E107ZeroCrossing.segments_meet_iff hi lo]
  change (orient (point 0) (point r) (point z)<0 ∧ 0<orient (point 1) (point r) (point z)) ↔ _
  rw [castD,castD]; exact_mod_cast Iff.rfl

theorem twenty_three : (E107StationaryLabels.crossingPairs point).card=23 ∧
    0<orient (point 0) (point 1) (point 8) ∧
    ∀ z, E107StationaryLabels.Old z → (8,z)∈E107StationaryLabels.crossingPairs point := by
  rw [hit_set,castD]
  exact ⟨incidence_data.2.2.1,by exact_mod_cast incidence_data.1 8 (by decide),incidence_data.2.2.2⟩

set_option maxHeartbeats 0 in
private theorem ray_data :
    (∀ r : FixedLabel, E107StationaryLabels.Flank r → r≠8 → 0<D 0 8 r ∧ 0<D 1 r 8) ∧
    (∀ i j : FixedLabel, E107StationaryLabels.Flank i → E107StationaryLabels.Flank j → i<j →
      (D 0 i j*D 1 i j<0 ↔ i=8 ∨ j=8 ∨ (i=4 ∧ j=5))) ∧
    referenceTurn E107ZeroCrossingSources.coords (0:E107ZeroCrossing.Label) 2 8 * D 0 2 8<0 := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · intro i; fin_cases i <;> as_aux_lemma => decide +kernel
  · decide +kernel

theorem angular_orders :
    (∀ r, E107StationaryLabels.Flank r → r≠8 →
      0<orient (point 0) (point 8) (point r) ∧ 0<orient (point 1) (point r) (point 8)) ∧
    ∀ i j, E107StationaryLabels.Flank i → E107StationaryLabels.Flank j → i<j →
      (orient (point 0) (point i) (point j)*orient (point 1) (point i) (point j)<0 ↔
        i=8 ∨ j=8 ∨ (i=4 ∧ j=5)) := by
  constructor
  · intro r fl ne; rw [castD,castD]; exact_mod_cast ray_data.1 r fl ne
  · intro i j fi fj ij; rw [castD,castD]; exact_mod_cast ray_data.2.1 i j fi fj ij

theorem violates_original_order :
    (referenceTurn E107ZeroCrossingSources.coords (0:E107ZeroCrossing.Label) 2 8 : ℝ) *
        orient (point 0) (point 2) (point 8)<0 := by
  rw [castD]; exact_mod_cast ray_data.2.2

theorem surviving_cycle : ConvexIndependent ℝ (point ∘ keep ∘ E107DeletedExample.cycle) := by
  have eq : point ∘ keep ∘ E107DeletedExample.cycle = E107DeletedExample.point ∘ E107DeletedExample.cycle :=
    funext fun i => keeps_control _
  exact eq ▸ E107DeletedExample.exhibited_seven.2

#print axioms ordinary
#print axioms twenty_three
#print axioms angular_orders
#print axioms violates_original_order
#print axioms surviving_cycle
end E107DeletedAddBack
