import FriedlandRaisedFull
import Batteries.Tactic.OpenPrivate

/-! Short heights on the first two raised lines use a change of integer stride.
A different starting width for the known exact stride is enough at these heights. -/

namespace FriedlandRaisedFull

open FriedlandPeriodCore CriticalAugmented CriticalFourGap
open private FriedlandThirdCutStride.starter from FriedlandTwoFifthsPropagation

set_option maxRecDepth 25000

private theorem at_stride (L k e : ℕ) (enough : 5 ≤ L) (base : 10 ≤ k)
    (upper : k ≤ 8*L) (paid : 8*L+8 ≤ 10*k) : FriedlandStride.Packet 8 L k e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases initial : e < 8
    · let j:=e+1
      have jpos : 0 < j := by dsimp only [j]; omega
      have budget : 5*j ≤ j*L := (Nat.mul_comm 5 j).trans_le (Nat.mul_le_mul_left j enough)
      have rows : 5*j ≤ k+j*L := by omega
      have wide : 8+2+2*j ≤ k+j*L+1 := by omega
      have start:=FriedlandThirdCutStride.starter 8 L k j (by decide) (by omega) (by omega)
        jpos (by dsimp only [j];omega) rows wide
      simpa only [j,Nat.add_sub_cancel] using start
    · have old:=ih (e-8) (by omega)
      have next:=FriedlandThirdCutStride.packet_step 8 L k (e-8) (by decide) (by omega) (by omega)
        upper paid (FriedlandCyclicRectangle.unrestricted_square 8 k (by omega)) old
      simpa only [Nat.sub_add_cancel (by omega : 8≤e)] using next

/-- A perfect packet at height h can be built at stride L whenever the
adjusted starting width k fits the existing stride inequalities. -/
theorem change_stride (K h L k : ℕ) (positive : 0<h) (enough : 5 ≤ L)
    (base : 10 ≤ k) (upper : k ≤ 8*L) (paid : 8*L+8 ≤ 10*k)
    (width : 24*h+K=k+h*L) (original : 192≤K) : Full K h := by
  have old:=at_stride L k (h-1) enough base upper paid
  unfold FriedlandStride.Packet at old
  dsimp only at old
  rw [Nat.sub_add_cancel positive] at old
  have lp : 1 ≤ 9*L := by omega
  have bck:=congrArg (h*·) (Nat.sub_add_cancel lp)
  rw [Nat.mul_add,Nat.mul_one] at bck
  have kp : 8 ≤ 9*k := by omega
  have zp : 8 ≤ 215*h+9*K := by omega
  have z : 9*k-8+h*(9*L-1)=215*h+9*K-8 := by
    nlinarith only [bck,width,Nat.sub_add_cancel kp,Nat.sub_add_cancel zp]
  rw [←width] at old
  have cost : 24*h+K+8+(h-1)+1=25*h+K+8 := by omega
  simpa only [Nat.reduceAdd,Nat.reduceMul, z,cost] using old

private def chooseStride (K h : ℕ) : ℕ := (24*h+K+h+7)/(h+8)

set_option maxHeartbeats 7000000 in
private theorem choices : ∀ i : Fin 29, ∀ j : Fin 172,
    let K:=193+i.val
    let h:=j.val+1
    let L:=chooseStride K h
    let k:=24*h+K-h*L
    5≤L ∧ 10≤k ∧ k≤8*L ∧ 8*L+8≤10*k ∧ 24*h+K=k+h*L := by decide

/-- All 29 relevant intercepts have unconditional exact full packets at
every height from zero through 172. -/
theorem short_stride (K h : ℕ) (lower : 193 ≤ K) (upper : K ≤ 221) (short : h ≤ 172) : Full K h := by
  by_cases zero : h=0
  · subst h
    have empty : Aug 10 K 0 0 0 0 ((9*K-8)-0) := swap_last_two (empty_middle 10 K 0 0 ((9*K-8)-0) 0)
    have one : Aug 10 K 1 1 0 0 ((9*K-8)-1) := third_leaf (by omega)
    have all:=repeat_third (L:=9*K-8) (r₀:=0) (m:=1) empty one (K+8) (by simp;omega)
    simpa only [Full,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one] using all
  · have row:=choices ⟨K-193,by omega⟩ ⟨h-1,by omega⟩
    dsimp only at row
    rw [show 193+(K-193)=K by omega, Nat.sub_add_cancel (by omega : 1≤h)] at row
    exact change_stride K h _ _ (by omega) row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2 (by omega)

end FriedlandRaisedFull

#print axioms FriedlandRaisedFull.change_stride
#print axioms FriedlandRaisedFull.short_stride
