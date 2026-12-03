import FriedlandRaisedFull

/-! Complete marked packets above the two-fifths line from balanced middle widths. -/

namespace FriedlandRaisedFull

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap

private theorem scalar (w m : ℕ) (wp : 1 ≤ w) (fit : m ≤ 9*w-8) :
    Aug 10 w m m 0 0 (9*w-8-m) := by
  let z := 9*w-8
  have empty : Aug 10 w 0 0 0 0 (z-0) := swap_last_two (empty_middle 10 w 0 0 (z-0) 0)
  have one : Aug 10 w 1 1 0 0 (z-1) := by
    apply third_leaf
    simp only [Nat.sub_zero, show 10-1=9 by decide]
    have count := congrArg (9*·) (Nat.sub_add_cancel wp)
    rw [Nat.mul_add, Nat.mul_one] at count
    dsimp only [z]
    omega
  have tiles :=  repeat_third (L := z) (r₀ := 0) (m := 1) empty one m (by simpa using fit)
  simpa only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, z] using tiles

/-- m scalar blocks and t pure squares give a perfect intermediate child of the full packet. -/
theorem scalar_squares (w m t : ℕ) (wp : 1 ≤ w) (fit : m ≤ 9*w-8) :
    Aug 10 w (m+t*w) m 0 (t*(w+8)) (9*w-8-m) := by
  let z := 9*w-8
  have square : Aug 10 w w 0 0 (w+8) (z-0) := by
    simpa only [Nat.sub_zero] using FriedlandCyclicRectangle.unrestricted_square 8 w wp
  have grow := repeat_third (L := z) (r₀ := m) (m := 0) (scalar w m wp fit) square t
    (by simpa only [Nat.mul_zero, Nat.add_zero] using fit)
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using grow

/-- A balanced two-size seed works whenever H=8t, the width has t+1 blocks of size 192 or
193, and each of the blocks of size 193 can afford its scalar marks. -/
theorem balanced (k t : ℕ) (slots : k ≤ t+1) (afford : t ≤ 200+k) (cap : k ≤ 1520) :
    Full (192+k) (8*t) := by
  let P := 200+k
  let b := 192*t+192+k
  let c := 192*t+P
  let D := 200*t+P
  let n := t+1-k
  have tally : n+k=t+1 := Nat.sub_add_cancel slots
  have paid : P-t+t=P := Nat.sub_add_cancel afford
  have price : P ≤ 1720 := by dsimp only [P]; omega
  have term : n*P+k*(P-t)=D := by
    have chosen := congrArg (·*P) tally
    have extra := congrArg (k*·) paid
    dsimp only [D, P] at *
    nlinarith only [chosen, extra]
  have mark₀ : D-P=t*200 := by dsimp only [D]; omega
  have mark₁ : D-(P-t)=t*201 := by dsimp only [D]; omega
  have old : Aug 10 192 c P 0 (D-P) (1720-P) := by
    simpa only [show P+t*192=c by dsimp only [c];omega, mark₀] using
      scalar_squares 192 P t (by decide) price
  have next : Aug 10 193 c (P-t) 0 (D-(P-t)) (1729-(P-t)) := by
    simpa only [show P-t+t*193=c by dsimp only [c];omega, mark₁] using
      scalar_squares 193 (P-t) t (by decide) (by change P-t≤1729;omega)
  have empty := empty_middle 10 c 0 0 (D-0) 0
  have first := repeat_middle (L := D) (r₀ := 0) (m := P) empty old n (by simp only [Nat.zero_add];omega)
  have second := repeat_middle (L := D) (r₀ := n*P) (m := P-t)
    (by simpa only [Nat.zero_add] using first) next k term.le
  have total : n*(1720-P)+k*(1729-(P-t)) + D = 1720*t+1720+9*k := by
    have p₀ := congrArg (n*·) (Nat.sub_add_cancel price)
    have p₁ := congrArg (k*·) (Nat.sub_add_cancel (show P-t ≤ 1729 by omega))
    simp only [Nat.mul_add] at p₀ p₁
    nlinarith only [p₀, p₁, tally, term]
  have widths : n*192+k*193 = b := by dsimp only [b]; omega
  change Aug 10 (24*(8*t)+(192+k)) (24*(8*t)+(192+k)+8) (25*(8*t)+(192+k)+8)
    0 0 ((215*(8*t)+9*(192+k)-8)-(25*(8*t)+(192+k)+8))
  rw [show 24*(8*t)+(192+k)=b by dsimp only [b];omega,
    show b+8=c by dsimp only [b,c,P];omega, show 25*(8*t)+(192+k)+8=D by dsimp only [P,D];omega]
  simpa only [widths, term, Nat.sub_self, show n*(1720-P)+k*(1729-(P-t)) =
    (215*(8*t)+9*(192+k)-8)-D by omega] using second

end FriedlandRaisedFull

#print axioms FriedlandRaisedFull.scalar_squares
#print axioms FriedlandRaisedFull.balanced
