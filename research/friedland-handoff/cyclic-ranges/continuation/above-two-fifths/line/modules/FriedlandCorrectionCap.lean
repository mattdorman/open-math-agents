import FriedlandTwoFifthsPropagation

/-! Exact one-relation mixed strips from a scalar block and repeated neutral squares. -/

namespace FriedlandCorrectionCap

open FriedlandPeriodCore CriticalAugmented CriticalFourGap

/-- For n+2 first coordinates, take the base middle width n*t and a third
side r+t. The common exterior budget at the base has normal height zero.
A single perfect n-saving pure rectangle absorbs all t remaining third
coordinates. Each appended square of side r+t increases the normal
height by one, preserving the single relation. -/
theorem one_relation (n t r h : ℕ) (np : 1 ≤ n) (tp : 1 ≤ t) (wide : 2 ≤ r+t)
    (budget : r ≤ (n+1)*(n*t-1)+1) :
    let b:=n*t
    let z:=(n+1)*(b-1)+1
    let c:=r+t
    Aug (n+2) (b+h*c) c r 0 (t+1) ((z-r)+h*((n+1)*c-1)) := by
  intro b z c
  have bpos : 0<b := Nat.mul_pos np tp
  have fit : n ≤ b := Nat.le_mul_of_pos_right n tp
  have cost : (n+1)*b-n=z := by
    have e := congrArg ((n+1)*·) (Nat.sub_add_cancel (show 1 ≤ b by omega))
    rw [Nat.mul_add,Nat.mul_one] at e
    dsimp only [z];omega
  have none : Aug (n+2) b 0 0 0 0 (z-0) := swap_last_two (empty_middle (n+2) b 0 0 (z-0) 0)
  have one : Aug (n+2) b 1 1 0 0 (z-1) := third_leaf (by
    simp only [Nat.sub_zero,show n+2-1=n+1 by omega,z,Nat.add_sub_cancel];exact le_rfl)
  have start : Aug (n+2) b r r 0 0 (z-r) := by
    have run:=repeat_third (L:=z) (r₀:=0) (m:=1) none one r (by
      simpa only [Nat.mul_one,Nat.zero_add] using budget)
    simpa only [Nat.zero_add,Nat.mul_one,Nat.mul_zero] using run
  have core : Aug (n+2) b t 0 0 (t+1) z := by
    have pure:=FriedlandCyclicRectangle.rectangle n b t n 1 bpos np fit
      (by rw [Nat.one_mul])
    simpa only [cost] using pure
  have base : Aug (n+2) b c r 0 (c+1-r) (z-r) := by
    have dense : z-r+r=z := Nat.sub_add_cancel budget
    have both:=split_third (r₁:=r) (r₂:=0) (α₁:=0) (α₂:=0) (β₁:=0) (β₂:=t+1) (γ:=z-r)
      (by simpa only [Nat.add_zero] using start) (by simpa only [dense] using core)
    simpa only [c,Nat.zero_add,Nat.add_zero,show r+t+1-r=t+1 by omega] using both
  have square : Aug (n+2) c c 0 0 (c+1-0) ((n+1)*c-1) := by
    have sq:=FriedlandRationalSlopes.square (n+2) c 1 (by decide) (by omega) (by omega)
    simpa only [Nat.sub_zero,show n+2-1=n+1 by omega] using sq
  have advance:=repeat_middle (L:=c+1) (r₀:=r) (m:=0) base square h (by
    dsimp only [c];omega)
  simpa only [Nat.mul_zero,Nat.add_zero,show c+1-r=t+1 by dsimp only [c];omega] using advance

/-- The 288-by-26 odd correction for K=194 is already in this family. -/
theorem verified : Aug 10 288 26 3 0 24 2577 :=
  one_relation 8 23 3 4 (by decide) (by decide) (by decide) (by decide)

/-- The higher correction family used by the K=196 grid, including s=5,6,7. -/
theorem plus_four (s : ℕ) (lo : 4 ≤ s) (hi : s ≤ 27) :
    Aug 10 (48*s) 28 s 0 (29-s) (429*s) := by
  have w:=one_relation 8 (28-s) s (2*s-8) (by decide) (by omega) (by omega) (by omega)
  dsimp only at w
  rw [show s+(28-s)=28 by omega] at w
  convert w using 1 <;> omega

/-- The larger 303-ordinary-point alternative follows by appending a full
288-column height-four packet. -/
theorem coreCap : Aug 10 288 322 303 0 24 2277 := by
  have full : Aug 10 288 296 300 0 0 (2580-300) :=
    FriedlandMarkedPackets.partial_marked_packet 4 10 288 4 300
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have both:=split_third (r₁:=3) (r₂:=300) (α₁:=0) (α₂:=0) (β₁:=24) (β₂:=0)
    (γ:=2277) verified full
  exact both

end FriedlandCorrectionCap

#print axioms FriedlandCorrectionCap.one_relation
#print axioms FriedlandCorrectionCap.verified
#print axioms FriedlandCorrectionCap.plus_four
#print axioms FriedlandCorrectionCap.coreCap
