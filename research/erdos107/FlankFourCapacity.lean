import FlankAgreement
import OneCrossingProfiles

/-! # Sharp crossing capacity when flank 4 stays clear

Each old label sees crossings only among flanks 2 and 3, or only
among flanks 6 through 18. The alternative may depend on the old label.
-/
namespace E107FlankFour
open E107ZeroCrossing (Label Extra Wing Ordinary Above Below)
open E107OneCrossing (Crosses crossings mem_crossings FlankOrders otherRank)
open E107FlankAgreement (Clear)
open E107MutationSaturation (Point orient)

private theorem before_four : ∀ r : Label, Wing r → r.val < 6 → r≠4 → otherRank r<otherRank 4 := by decide +kernel

theorem observer_sides (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (ord : FlankOrders p) (clear : Clear 4 p) (z : Label) (ez : Extra z) :
    (∀ r, Wing r → Crosses p r z → r.val<4) ∨ (∀ r, Wing r → Crosses p r z → 6≤r.val) := by
  have w4 : Wing 4 := by decide
  have same := (E107ZeroCrossing.zero_crossing_iff (hi 4 w4) (lo z ez) (gp 0 4 z (by decide)
    (by intro e;rw [←e] at ez;exact (by decide : ¬Extra 0) ez)
    (by intro e;rw [←e] at ez;exact (by decide : ¬Extra 4) ez))).mp (clear z ez)
  by_cases positive : 0<orient (p 0) (p 4) (p z)
  · left
    intro r wr crossed
    obtain ⟨near,_⟩ := (E107ZeroCrossing.segments_meet_iff (hi r wr) (lo z ez)).mp crossed
    by_contra! wrong
    have ne : r≠4 := by rintro rfl;exact crossed (clear z ez)
    have nval : r.val≠4 := fun eq => ne (Fin.ext eq)
    have later : (4:Label)<r := by change 4<r.val;omega
    have neg := E107OneCrossing.earlier_negative (hi r wr) (hi 4 w4) (lo z ez) ((ord 4 r w4 wr).1 later) near
    exact neg.not_gt positive
  · right
    intro r wr crossed
    obtain ⟨_,far⟩ := (E107ZeroCrossing.segments_meet_iff (hi r wr) (lo z ez)).mp crossed
    by_contra! wrong
    have ne : r≠4 := by rintro rfl;exact crossed (clear z ez)
    have first := before_four r wr wrong ne
    have pos := E107OneCrossing.later_positive (hi r wr) (hi 4 w4) (lo z ez) ((ord r 4 wr w4).2 first) far
    exact positive (same.mpr pos)

private def slot (r : Label) := if r.val<4 then r.val-2 else r.val-6

private theorem slot_bound {r : Label} (wr : Wing r) : slot r<13 := by
  have high : r.val < 19 := wr.2
  unfold slot
  split <;> omega

theorem capacity (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (ord : FlankOrders p) (clear : Clear 4 p) : (crossings p).card≤169 := by
  let encode : ↥(crossings p) → Fin 13 × Fin 13 := fun t =>
    ⟨⟨slot t.1.1,slot_bound (mem_crossings.mp t.2).1⟩,
     ⟨t.1.2.val-20,by have upper := t.1.2.isLt;omega⟩⟩
  have injective : Function.Injective encode := by
    rintro ⟨⟨r,z⟩,hr⟩ ⟨⟨s,w⟩,hs⟩ equ
    obtain ⟨wr,ez,rx⟩ := mem_crossings.mp hr
    obtain ⟨ws,ew,sx⟩ := mem_crossings.mp hs
    have h_old := congrArg (fun t : Fin 13 × Fin 13 => t.2.val) equ
    change z.val-20 = w.val-20 at h_old
    have zw : z=w := Fin.ext (by unfold Extra at ez ew;omega)
    subst w
    have hslt := congrArg (fun t : Fin 13 × Fin 13 => t.1.val) equ
    change slot r=slot s at hslt
    have equal : r=s := by
      apply Fin.ext
      obtain early|late := observer_sides p gp hi lo ord clear z ez
      · have re := early r wr rx;have se := early s ws sx
        simp only [slot,if_pos re,if_pos se] at hslt
        have rl:=wr.1;have sl:=ws.1;omega
      · have rl := late r wr rx;have sl := late s ws sx
        simp only [slot,if_neg (show ¬r.val<4 by omega),if_neg (show ¬s.val<4 by omega)] at hslt
        omega
    subst s;rfl
  simpa using Fintype.card_le_of_injective encode injective
#print axioms observer_sides
#print axioms capacity
end E107FlankFour
