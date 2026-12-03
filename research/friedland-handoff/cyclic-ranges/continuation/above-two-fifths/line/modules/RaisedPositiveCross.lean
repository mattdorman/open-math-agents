import RaisedPositiveSquare
import RaisedDonorTypes

/-! Matched positive rectangular surpluses support arbitrary positive-mass donor blocks. -/

namespace FriedlandRaisedDonors

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

/-- One surplus coordinate on each side, at any saving f and at least f
extra middle fibres. Only the square needs the switched elimination law. -/
theorem unit_cross (f k : ℕ) (fit : f≤k) :
    Aug 10 (24*f+1) (24*k+1) 0 0 (25*k+1) (215*f+9) := by
  have sq:=positive_square 22 f
  change Aug 10 (24*f+1) (24*f+1) 0 0 (24*f+1+f) (9*(24*f+1)-f) at sq
  rw [show 9*(24*f+1)-f=215*f+9 by omega] at sq
  have tile : Aug 10 (24*f+1) 24 0 0 25 (215*f+9) := by
    have basic:=FriedlandCyclicRectangle.rectangle 8 (24*f+1) 24 f 1
      (by omega) (by decide) (by omega) (by omega)
    change Aug 10 (24*f+1) 24 0 0 25 (9*(24*f+1)-f) at basic
    rwa [show 9*(24*f+1)-f=215*f+9 by omega] at basic
  have res:=repeat_third (L:=215*f+9) (r₀:=0) (m:=0) sq tile (k-f) (by simp)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.zero_add,
    show 24*f+1+(k-f)*24=24*k+1 by omega,
    show 24*f+1+f+(k-f)*25=25*k+1 by omega] using res

private theorem third_strips (f v k : ℕ) (pos : 0<v) (room : v*f≤k) :
    Aug 10 (24*f+1) (24*k+v) 0 0 (25*k+v) (215*f+9) := by
  induction v generalizing k with
  | zero => omega
  | succ v ih =>
    by_cases none : v=0
    · subst v;simp only [Nat.zero_add,Nat.one_mul] at room ⊢;exact unit_cross f k room
    rw [Nat.succ_mul] at room
    have prev:=ih (k-f) (by omega) (by omega)
    have tile:=unit_cross f f le_rfl
    have both:=split_third (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0)
      (β₁:=25*(k-f)+v) (β₂:=25*f+1) (γ:=215*f+9)
      (by simpa only [Nat.add_zero] using prev) (by simpa only [Nat.add_zero] using tile)
    simpa only [Nat.add_zero,
      show 24*(k-f)+v+(24*f+1)=24*k+(v+1) by omega,
      show 25*(k-f)+v+(25*f+1)=25*k+(v+1) by omega] using both

private theorem middle_strips (u f F k v : ℕ) (positive : 0<v) (saving : f≤u*F) (room : v*F≤k) :
    Aug 10 (24*f+u) (24*k+v) 0 0 (25*k+v) (215*f+9*u) := by
  induction u generalizing f with
  | zero =>
    simp only [Nat.zero_mul,Nat.le_zero] at saving;subst f
    simpa only [Nat.mul_zero,Nat.zero_add] using empty_middle 10 (24*k+v) 0 0 (25*k+v) 0
  | succ u ih =>
    let h:=min f F
    have hf : h≤f := Nat.min_le_left _ _
    have hF : h≤F := Nat.min_le_right _ _
    have rest : f-h≤u*F := by
      rw [Nat.succ_mul] at saving
      by_cases small : f≤F
      · rw [show h=f from Nat.min_eq_left small];omega
      · rw [show h=F from Nat.min_eq_right (by omega)];omega
    have old:=ih (f-h) rest
    have one:=third_strips h v k positive ((Nat.mul_le_mul_left v hF).trans room)
    have both:=split_second (r₁:=0) (r₂:=0) (α₁:=0) (α₂:=0) (β:=25*k+v)
      (γ₁:=215*(f-h)+9*u) (γ₂:=215*h+9)
      (by simpa only [Nat.add_zero] using old) (by simpa only [Nat.add_zero] using one)
    simpa only [Nat.zero_add,Nat.add_zero,
      show 24*(f-h)+u+(24*h+1)=24*f+(u+1) by omega,
      show 215*(f-h)+9*u+(215*h+9)=215*f+9*(u+1) by omega] using both

/-- Partition the saving as evenly as possible over the u surplus rows. -/
theorem positive_cross (f u k v : ℕ) (up : 0<u) (vp : 0<v) (capacity : v*(f ⌈/⌉ u)≤k) :
    Aug 10 (24*f+u) (24*k+v) 0 0 (25*k+v) (215*f+9*u) :=
  middle_strips u f (f ⌈/⌉ u) k v vp ((ceilDiv_le_iff_le_mul up).mp le_rfl) capacity

theorem cross_of_fits {i c r C R : ℕ} (fit : CrossFits i c r C R) :
    Aug 10 i (C-c) 0 0 (R-r) r := by
  obtain ⟨f,u,k,v,up,_,vp,space,side,points,depth,money⟩:=fit
  rw [depth,money,side,points]
  exact positive_cross f u k v up vp space

end FriedlandRaisedDonors

#print axioms FriedlandRaisedDonors.unit_cross
#print axioms FriedlandRaisedDonors.positive_cross
#print axioms FriedlandRaisedDonors.cross_of_fits
