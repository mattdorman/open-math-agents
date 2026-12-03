import FriedlandMultiway
import Batteries.Tactic.OpenPrivate

/-! The fractional packet updates for neighboring whole slices.
After eight full packets have been set aside, one fixed finite cap suffices
as long as the remaining slice and point counts satisfy the stated budget. -/

namespace FriedlandRaisedResidual

open FriedlandPeriodCore CriticalAugmented CriticalFourGap
open private FriedlandMultiway.save_one_many from FriedlandMultiway
open private FriedlandMarkedPackets.trim from FriedlandTwoFifthsPropagation

abbrev B (K h : ℕ) := 24*h+K
abbrev Z (K h : ℕ) := 215*h+9*K-8
abbrev S (K h : ℕ) := 24*h+K+8
abbrev D (K h : ℕ) := 25*h+K+8
abbrev Full (K h : ℕ) := Aug 10 (B K h) (S K h) (D K h) 0 0 (Z K h-D K h)
abbrev Partial (K h j m : ℕ) := Aug 10 (B K h) j m 0 0 (Z K h-m)
abbrev Cap := Aug 10 240 192 150 0 45 2000

/-- A zero-width auxiliary block spends extra ordinary marks without
changing an already spanned third dimension. -/
theorem promote {a b j m r : ℕ} (from_ : Aug a b j m 0 0 (r-m))
    (n : ℕ) (small : m ≤ n) (room : n ≤ r) : Aug a b j n 0 0 (r-n) := by
  have empty : Aug a b 0 (n-m) 0 0 (r-(n-m)) := swap_last_two (empty_middle a b (n-m) 0 (r-(n-m)) 0)
  have back : r-n+(n-m)=r-m := by omega
  have back' : r-n+m=r-(n-m) := by omega
  have out:=split_third (a:=a) (b:=b) (c₁:=j) (c₂:=0) (r₁:=m) (r₂:=n-m)
    (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=0) (γ:=r-n) (by simpa only [back] using from_)
    (by simpa only [back'] using empty)
  simpa only [Nat.add_zero, Nat.add_sub_of_le small] using out

private theorem zero_seed (K j m : ℕ) (large : 192 ≤ K) (jm : j ≤ m) (mr : m ≤ Z K 0) :
    Partial K 0 j m := by
  let z:=Z K 0
  have pos : 1≤z := by dsimp [z,Z];omega
  have empty : Aug 10 K 0 0 0 0 (z-0) := swap_last_two (empty_middle 10 K 0 0 (z-0) 0)
  have one : Aug 10 K 1 1 0 0 (z-1) := third_leaf (by dsimp [z,Z]; omega)
  have jz : j≤z := jm.trans mr
  have all:=repeat_third (L:=z) (r₀:=0) (m:=1) empty one j (by simpa only [Nat.mul_one,Nat.zero_add] using jz)
  apply promote (m:=j) (r:=z) (n:=m) _ jm mr
  simpa only [B,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one] using all

private theorem one_seed (K j m : ℕ) (large : 192 ≤ K) (jm : j+1 ≤ m)
    (cap : j+1 ≤ B K 1+9) (mr : m ≤ Z K 1) : Partial K 1 j m := by
  have order : 10 ≤ B K 1-1 := by unfold B;omega
  have mark := CriticalShiftedOneNormal.one_normal_aug (a:=10) (b:=B K 1) (c:=j) (w:=Z K 1)
    (by decide) (by omega) (by unfold Z B; omega)
    (by rw [Nat.min_eq_left order];omega) (by omega)
  exact promote mark m jm mr

private theorem ordinary_seed (K h j m : ℕ) (large : 192 ≤ K) (positive : 2 ≤ h)
    (jm : j ≤ m) (slots : (m-j)*(1+S K h/h) ≤ Z K h)
    (capacity : m ≤ (m-j)*(1+S K h/h)) :
    Partial K h j m := by
  let v:=1+S K h/h
  let u:=m-j
  have one : CriticalLargeAxes.OrdinarySpecimen 10 (B K h) (Z K h) v := by
    have raw:=CriticalLargeAxis.ordinary_linear_raw h 10 (B K h) positive (by decide)
      (by unfold B;omega) (by unfold B;omega)
    have dim : 10+B K h-2=S K h := by unfold B S;omega
    have level : (10-1)*(B K h-1)+1-h=Z K h := by unfold B Z;omega
    dsimp only at raw
    rw [dim,level] at raw
    exact raw
  have packet := CriticalLargeAxes.packet_zero_of_ordinary (u:=u) slots one
  have made := FriedlandMarkedPackets.room_of_packet packet
  have room : u*v ≤ Z K h := slots
  have cnt : m ≤ u*v := capacity
  have width : u*v-m ≤ u*v-u := by dsimp only [u]; omega
  have before : Aug 10 (B K h) (u*v-u) (u*v) 0 0 (Z K h-u*v) := by
    simpa only [Nat.add_zero] using made
  have left:=FriedlandMarkedPackets.trim room before (u*v-m) width (by omega)
  have exactu : u+j=m := by dsimp only [u];omega
  simpa only [show u*v-u-(u*v-m)=j by omega,
              show u*v-(u*v-m)=m by omega] using left

def Start (K h j m : ℕ) : Prop :=
  192 ≤ K ∧ j ≤ m ∧ m ≤ Z K h ∧
  (h=0 ∨ (h=1 ∧ j+1 ≤ m ∧ j+1 ≤ B K 1+9) ∨
    (2 ≤ h ∧ (m-j)*(1+S K h/h) ≤ Z K h ∧ m ≤ (m-j)*(1+S K h/h)))

instance (K h j m : ℕ) : Decidable (Start K h j m) := by unfold Start; infer_instance

theorem seed (K h j m : ℕ) (ready : Start K h j m) : Partial K h j m := by
  rcases ready with ⟨big,jm,mr,z|one|many⟩
  · subst h; exact zero_seed _ _ _ big jm mr
  · obtain ⟨eq,left,right⟩:=one
    subst h; exact one_seed _ _ _ big left right mr
  · exact ordinary_seed _ _ _ _ big many.1 jm many.2.1 many.2.2

/-- The same finite right cap works for every starting height and phase. -/
theorem right (cap : Cap) (j m : ℕ) (length : 48 ≤ j) (marks : 45 ≤ m)
    (budget : 25*j ≤ 24*m+120) : Aug 10 240 (j+144) 150 0 m 2000 := by
  have cost : 25*(j-48) ≤ 24*(m-45) := by omega
  have piece : Aug 10 240 (j-48) 0 0 (m-45) 2150 := FriedlandMultiway.save_one_many 10 _ _ cost
  have joined:=split_third (a:=10) (b:=240) (r₁:=150) (r₂:=0) (α₁:=0) (α₂:=0)
    (β₁:=45) (β₂:=m-45) (γ:=2000) cap piece
  simpa only [Nat.add_zero, show 192+(j-48)=j+144 by omega, Nat.add_sub_of_le marks] using joined

/-- A two-period step spends every ordinary point on the new middle block. -/
theorem step (cap : Cap) (K h j m : ℕ) (large : 192 ≤ K)
    (length : 48 ≤ j) (minMarks : 45 ≤ m) (room : m ≤ Z K h)
    (budget : 25*j ≤ 24*m+120) (old : Partial K h j m) :
    Partial K (h+10) (j+144) (m+150) := by
  have paid : Aug 10 (B K h) 144 0 0 150 (Z K h) := by
    have v:=FriedlandCyclicRectangle.pure_rectangle 10 (B K h) 144 (h+8) 6 (by decide)
      (by unfold B;omega) (by decide) (by decide) (by unfold B;omega) (by unfold B;omega)
    simpa only [show (10-1)*B K h-(h+8)=Z K h by unfold B Z;omega] using v
  have one:=repeat_third (L:=Z K h) (r₀:=m) (m:=0) old paid 1 (by simpa only [Nat.one_mul,Nat.add_zero] using room)
  have left : Aug 10 (B K h) (j+144) m 0 150 (Z K h-m) := by
    simpa only [Nat.one_mul,Nat.zero_add,Nat.add_zero] using one
  have joined:=split_second (a:=10) (r₁:=m) (r₂:=150) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=Z K h-m) (γ₂:=2000) (by simpa only [Nat.zero_add] using left)
                                (by simpa only [Nat.zero_add] using right cap j m length minMarks budget)
  simpa only [Partial,show B K h+240=B K (h+10) by unfold B;omega,Nat.add_zero,
    show Z K h-m+2000=Z K (h+10)-(m+150) by unfold Z at *;omega] using joined

/-- Eight full packets together with the residual packet give the actual spanning tangent. -/
theorem assemble (K h j m : ℕ) (mr : m+8*D K h=Z K h) (full : Full K h)
    (fraction : Partial K h j m) : Aug 10 (B K h) (j+8*S K h) (Z K h) 0 0 0 := by
  have joined:=repeat_third (L:=Z K h) (r₀:=m) (m:=D K h) fraction full 8 mr.le
  simpa only [mr,Nat.sub_self,Nat.zero_add,Nat.mul_zero] using joined

end FriedlandRaisedResidual

#print axioms FriedlandRaisedResidual.seed
#print axioms FriedlandRaisedResidual.right
#print axioms FriedlandRaisedResidual.step
#print axioms FriedlandRaisedResidual.assemble
