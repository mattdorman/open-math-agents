import RaisedCapPacking
import RaisedShortStride
import FriedlandRaisedDouble
import Batteries.Tactic.OpenPrivate

/-! Coverage by small mixed caps at the first three surplus widths. -/

namespace FriedlandFinitePacking

open FriedlandRaisedFull (Full)
open private FriedlandRaisedDouble.two_special FriedlandRaisedDouble.square from FriedlandRaisedDouble
open private copy from RaisedCapPacking

abbrev UnitCaps : Prop := ∀ j a, 1≤a → a≤j → j≤7 → Cap 1 j a
abbrev DoubleCaps : Prop := ∀ j a, Odd j → 1≤a → a≤j → j≤7 → Cap 2 j a

private theorem bonus_grid {h k δ u j l A U x : ℕ} (dp : 0<δ) (jp : 0<j) (short : j≤7)
    (divides : δ*(8/δ)=8) (surplus : k=u*δ) (small : k≤1520) (unitsTotal : δ*U=200+k)
    (link : h+8=8*l+u*(j+8)) (pay : δ*l+A=25*(j+8)+δ) (bonus : A=δ*U+x)
    (regular : Piece δ (j+8) j δ δ) (templates : ∀ a, 1≤a → a≤j → Cap δ j a)
    (fit : (x/j)*units δ j j+units δ j (x%j)≤U) : Full (192+k) h := by
  obtain ⟨v,scaled,packet⟩ := packed_row δ j U x jp divides regular templates fit (by omega) short
  rw [←bonus,unitsTotal] at scaled packet
  have factor:=congrArg (u*·) pay
  have cover:=congrArg (δ*·) link
  have seg:=congrArg (·*(j+8)) surplus
  have edge : δ*v=δ*h := by nlinarith only [scaled,cover,congrArg (8*·) pay,seg]
  have vh:=Nat.eq_of_mul_eq_mul_left dp edge
  rw [vh] at packet
  exact full_of_piece h k δ u (j+8) l A surplus small link pay packet

private def Fine (k h f : ℕ) : Prop :=
  let l:=(h+8-k*f)/8
  let A:=25*f+1-l
  let j:=f-8
  let x:=A-(200+k)
  8≤f ∧ 0<l ∧ h+8=8*l+k*f ∧ l+A=25*f+1 ∧
    (A≤200+k ∨ (0<j ∧ j≤7 ∧ (x/j)*units 1 j j+units 1 j (x%j)≤200+k))

private instance (k h f : ℕ) : Decidable (Fine k h f) := by unfold Fine; dsimp only; infer_instance

private theorem single_grid {k h f : ℕ} (one : 1≤k) (cap : k≤1520) (caps : UnitCaps)
    (ok : Fine k h f) : Full (192+k) h := by
  let l:=(h+8-k*f)/8
  let A:=25*f+1-l
  let j:=f-8
  let x:=A-(200+k)
  obtain ⟨hf,lp,link,pay,choice⟩:=ok
  change 0<l at lp
  change h+8=8*l+k*f at link
  change l+A=25*f+1 at pay
  rcases choice with cheap | ⟨jp,js,fit⟩
  · exact FriedlandRaisedFull.grid h k f l A one cap hf lp pay cheap link
  by_cases low : A≤200+k
  · exact FriedlandRaisedFull.grid h k f l A one cap hf lp pay low link
  have restore : j+8=f := Nat.sub_add_cancel hf
  rw [← restore] at link pay
  have regular : Piece 1 (j+8) j 1 1 := by
    simpa only [Piece, Nat.add_sub_cancel, Nat.one_mul, show 215*(j+8)+9*1-1=215*(j+8)+8 by omega] using
      FriedlandRaisedFull.special (j+8) (by omega)
  apply bonus_grid (δ:=1) (u:=k) (U:=200+k) (x:=x) (A:=A) (l:=l) (j:=j) (by decide) jp js
    (by decide) (by simp) cap (by simp) link (by simpa using pay) (by dsimp only [x]; omega) regular
    (fun a a₀ a₁ => caps j a a₀ a₁ js) fit

private abbrev chooseF (k h : ℕ) :=
  let j:=if k=2 then (h/2)%4 else (k*h)%8
  let f:=8+j
  if 25*f+1<(h+8-k*f)/8 then f+8 else f

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
private theorem single_census :
    (∀ h : Fin 1608, 172<h.val → Fine 1 h.val (chooseF 1 h.val)) ∧
    (∀ h : Fin 1616, 172<h.val → h.val%2=0 → Fine 2 h.val (chooseF 2 h.val)) ∧
    (∀ h : Fin 1827, 172<h.val → Fine 3 h.val (chooseF 3 h.val)) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem all_193 (caps : UnitCaps) (h : ℕ) : Full 193 h := by
  by_cases small:h≤172
  · exact FriedlandRaisedFull.short_stride 193 h (by decide) (by decide) small
  by_cases large:1608≤h
  · exact FriedlandRaisedFull.full_packet h large
  exact single_grid (k:=1) (by decide) (by decide) caps (single_census.1 ⟨h,by omega⟩ (by change 172<h; omega))

theorem all_194_even (caps : UnitCaps) (h : ℕ) (even : Even h) : Full 194 h := by
  by_cases small:h≤172
  · exact FriedlandRaisedFull.short_stride 194 h (by decide) (by decide) small
  by_cases large:1616≤h
  · exact FriedlandRaisedFull.full_packet_194_even h large even
  obtain ⟨p,eq⟩:=even
  exact single_grid (k:=2) (by decide) (by decide) caps (single_census.2.1 ⟨h,by omega⟩ (by change 172<h; omega) (by change h%2=0;omega))

theorem all_195 (caps : UnitCaps) (h : ℕ) : Full 195 h := by
  by_cases small:h≤172
  · exact FriedlandRaisedFull.short_stride 195 h (by decide) (by decide) small
  by_cases large:1827≤h
  · exact FriedlandRaisedFull.full_packet_195 h large
  exact single_grid (k:=3) (by decide) (by decide) caps (single_census.2.2 ⟨h,by omega⟩ (by change 172<h; omega))

end FriedlandFinitePacking

#print axioms FriedlandFinitePacking.all_193
#print axioms FriedlandFinitePacking.all_194_even
#print axioms FriedlandFinitePacking.all_195
