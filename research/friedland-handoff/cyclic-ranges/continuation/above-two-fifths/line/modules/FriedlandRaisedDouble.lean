import FriedlandRaisedFull
import FriedlandPositiveSquareTwo
import Batteries.Tactic.OpenPrivate

/-! The odd heights at residual middle surplus two. Exactly one small
finite cap is needed to replace an odd number of ordinary points. -/

namespace FriedlandRaisedDouble

set_option maxRecDepth 12000

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open private FriedlandRaisedFull.scalar192 FriedlandRaisedFull.core from FriedlandRaisedFull

abbrev Cap := Aug 10 288 26 3 0 24 2577
private abbrev W (d : ℕ) := 24*d+2
private abbrev P (d : ℕ) := 25*d+2
private abbrev G (d : ℕ) := 215*d+18

private theorem square (d : ℕ) : Aug 10 (W d) (W d) 0 0 (P d) (G d) := by
  have w:=FriedlandRaisedDonors.positive_square2 22 d
  change Aug 10 (24*d+2) (24*d+2) 0 0 (24*d+2+d) (9*(24*d+2)-d) at w
  simpa only [W,P,G,show 24*d+2+d=25*d+2 by omega,show 9*(24*d+2)-d=215*d+18 by omega] using w

private theorem neutral (t : ℕ) : Aug 10 (24*t) 24 0 0 25 (215*t) := by
  have sq : Aug 10 24 24 0 0 25 215 :=
    FriedlandRationalSlopes.square 10 24 1 (by decide) (by decide) (by decide)
  exact FriedlandMidpointGluing.cross (a:=10) (b₀:=24) (c₀:=24) (r₀:=25) (e₀:=190) sq t 1

theorem double_strip (d : ℕ) : Aug 10 192 (W d) 2 0 (25*d) 1718 := by
  have run:=repeat_third (L:=1720) (r₀:=2) (m:=0) (FriedlandRaisedFull.scalar192 2 (by decide))
    (neutral 8) d (by simp)
  simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero,show 2+d*24=W d by dsimp only [W];omega,Nat.mul_comm d 25] using run

private theorem two_special (d : ℕ) (e : 8≤d) :
    Aug 10 (W d) (W (d-8)) 2 0 (25*(d-8)) (G d-2) := by
  let g:=d-8
  have out:=split_second (r₁:=2) (r₂:=0) (α₁:=0) (α₂:=0) (β:=25*g) (γ₁:=1718) (γ₂:=G g)
    (by simpa only [Nat.add_zero] using double_strip g) (square g)
  simpa only [Nat.add_zero,Nat.zero_add,show 192+W g=W d by dsimp only [W,g];omega,
              show 1718+G g=G d-2 by dsimp only [G,g];omega] using out

theorem three_special (cap : Cap) (d : ℕ) (e : 13≤d) :
    Aug 10 (W d) (W (d-12)) 3 0 (25*(d-12)-1) (G d-3) := by
  let g:=d-12
  have gp : 1≤g := by dsimp only [g];omega
  have line:=repeat_third (L:=2580) (r₀:=3) (m:=0) cap (neutral 12) (g-1) (by simp)
  have base : Aug 10 288 (W g) 3 0 (25*g-1) 2577 := by
    simpa only [Nat.mul_zero,Nat.add_zero,show 26+(g-1)*24=W g by dsimp only [W];omega,
                show 24+(g-1)*25=25*g-1 by omega] using line
  have pure : Aug 10 (W g) (W g) 0 0 ((25*g-1)+3) (G g) := by
    simpa only [P,show 25*g-1+3=25*g+2 by omega] using square g
  have out:=split_second (r₁:=3) (r₂:=0) (α₁:=0) (α₂:=0) (β:=25*g-1) (γ₁:=2577) (γ₂:=G g)
    (by simpa only [Nat.add_zero] using base) pure
  simpa only [Nat.zero_add,Nat.add_zero,show 288+W g=W d by dsimp only [W,g];omega,
              show 2577+G g=G d-3 by dsimp only [G,g];omega] using out

private theorem right (cap : Cap) (d l j : ℕ) (wide : 13≤d) (bound : j≤100)
    (pay : 2*l+(2*j+3)=P d) :
    Aug 10 (W d) (192*l+8+W d) (2*j+3) 0 (202*l) (G d-(2*j+3)) := by
  let p:=100-j
  have nback : p+j=100 := Nat.sub_add_cancel bound
  have fit : 2*j+3≤G d := by dsimp only [P] at pay;unfold G;omega
  have start:=swap_last_two (empty_middle 10 (W d) 0 0 (G d-0) 0)
  have pure0:=repeat_third (L:=G d) (r₀:=0) (m:=0) start (square d) p (by simp)
  have pure : Aug 10 (W d) (p*W d) 0 0 (p*P d) (G d-0) := by
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.sub_zero] using pure0
  have two0:=repeat_third (L:=G d) (r₀:=0) (m:=2) pure (two_special d (by omega)) j
    (by rw [Nat.zero_add,Nat.mul_comm j 2];omega)
  have roll:=repeat_third (L:=G d) (r₀:=j*2) (m:=3)
    (by simpa only [Nat.zero_add] using two0) (three_special cap d wide) 1
    (by rw [Nat.one_mul,Nat.mul_comm j 2];omega)
  have w2 : W (d-8)+192=W d := by unfold W;omega
  have w3 : W (d-12)+288=W d := by unfold W;omega
  have p2 : 25*(d-8)+202=P d := by unfold P;omega
  have p3 : 25*(d-12)-1+303=P d := by unfold P;omega
  have slope : 100*W d=96*P d+8 := by unfold W P;ring
  have width : p*W d+j*W (d-8)+W (d-12)=192*l+8+W d := by
    nlinarith only [congrArg (·*W d) nback,congrArg (j*·) w2,w3,slope,congrArg (96*·) pay]
  have beta : p*P d+j*(25*(d-8))+(25*(d-12)-1)=202*l := by
    nlinarith only [congrArg (·*P d) nback,congrArg (j*·) p2,p3,congrArg (101*·) pay]
  simpa only [Nat.one_mul,Nat.zero_add,width,beta,Nat.mul_comm j 2] using roll

private theorem left (d l j : ℕ) (lp : 0<l) (pay : 2*l+(2*j+3)=P d) :
    Aug 10 (192*l) (192*l+8+W d) (202*l) 0 (2*j+3) (1720*l-202*l) := by
  have empty:=empty_middle 10 (W d) 0 0 (P d-0) 0
  have block : Aug 10 192 (W d) 2 0 (P d-2) 1718 := by simpa only [P,Nat.add_sub_cancel] using double_strip d
  have run:=repeat_middle (L:=P d) (r₀:=0) (m:=2) empty block l (by rw [Nat.zero_add,Nat.mul_comm l 2];omega)
  have cross : Aug 10 (192*l) (W d) (2*l) 0 (2*j+3) (1720*l-2*l) := by
    simpa only [Nat.zero_add,Nat.mul_zero,Nat.mul_comm l 192,Nat.mul_comm l 2,
      show P d-2*l=2*j+3 by omega,show l*1718=1720*l-2*l by omega] using run
  have core : Aug 10 (192*l) (192*l+8) (200*l) 0 0 (1720*l-200*l) := by
    simpa only [show 1720*l-200*l=1520*l by omega] using FriedlandRaisedFull.core l lp
  have done:=repeat_third (L:=1720*l) (r₀:=200*l) (m:=2*l) core cross 1 (by simp only [Nat.one_mul];omega)
  simpa only [Nat.one_mul,Nat.zero_add,show 200*l+2*l=202*l by omega] using done

theorem odd_grid (cap : Cap) (h d l j : ℕ) (wide : 13≤d) (lp : 0<l)
    (bound : j≤100) (pay : 2*l+(2*j+3)=25*d+2) (link : h+8=8*l+d) :
    FriedlandRaisedFull.Full 194 h := by
  have lhs:=left d l j lp pay
  have rhs:=right cap d l j wide bound pay
  have out:=split_second (r₁:=202*l) (r₂:=2*j+3) (α₁:=0) (α₂:=0) (β:=0)
    (γ₁:=1720*l-202*l) (γ₂:=G d-(2*j+3)) (by simpa only [Nat.zero_add] using lhs)
                                        (by simpa only [Nat.zero_add] using rhs)
  simpa only [FriedlandRaisedFull.Full,Nat.zero_add,
    show 192*l+W d=24*h+194 by dsimp only [W];omega,
    show 192*l+8+W d=24*h+194+8 by dsimp only [W];omega,
    show 202*l+(2*j+3)=25*h+194+8 by omega,
    show 1720*l-202*l+(G d-(2*j+3))=215*h+9*194-8-(25*h+194+8) by unfold G;omega] using out

theorem full_packet_194_odd (cap : Cap) (h : ℕ) (large : 1313≤h) (odd : Odd h) :
    FriedlandRaisedFull.Full 194 h := by
  obtain ⟨u,hu⟩:=odd
  have eq : h=2*u+1 := by omega
  subst h
  let t:=63*(2*u+13)/101
  let j:=63*(2*u+13)%101
  let d:=5*(2*u+13)-8*t
  let l:=t-u-7
  have div:=Nat.div_add_mod (63*(2*u+13)) 101
  change 101*t+j=63*(2*u+13) at div
  have jm : j<101 := Nat.mod_lt _ (by decide)
  apply odd_grid cap (2*u+1) d l j (by dsimp only [d];omega) (by dsimp only [l];omega) (by omega)
    (by dsimp only [d,l];omega) (by dsimp only [d,l];omega)

theorem full_packet_194 (cap : Cap) (h : ℕ) (large : 1616≤h) :
    FriedlandRaisedFull.Full 194 h := by
  rcases Nat.even_or_odd h with even|odd
  · exact FriedlandRaisedFull.full_packet_194_even h large even
  · exact full_packet_194_odd cap h (by omega) odd

end FriedlandRaisedDouble

#print axioms FriedlandRaisedDouble.three_special
#print axioms FriedlandRaisedDouble.odd_grid
#print axioms FriedlandRaisedDouble.full_packet_194
