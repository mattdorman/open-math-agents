import FriedlandThreeSliceBand

/-! A full intercept-200 packet from 26 one-relation correction strips and two pure squares. -/

namespace FriedlandEightPacking

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open FriedlandFinitePacking (Piece full_of_piece)
open FriedlandRaisedFull (Full)
open private FriedlandFinitePacking.copy from RaisedCapPacking
open private FriedlandRaisedGrid.neutral FriedlandRaisedGrid.square from FriedlandRaisedGrid

abbrev Square (g : ℕ) := Aug 10 (24*g+8) (24*g+8) 0 0 (25*g+8) (215*g+72)

theorem small_square (g : ℕ) (short : g ≤ 8) : Square g := by
  have cert := FriedlandCyclicRectangle.rectangle 8 (24*g+8) (24*g+8) g g
    (by omega) short (by omega) le_rfl
  simpa only [show 24*g+8+g=25*g+8 by omega,show (8+1)*(24*g+8)-g=215*g+72 by omega] using cert

theorem even_square (g : ℕ) (even : Even g) : Square g := by
  obtain ⟨j,rfl⟩ := even
  have base := FriedlandRaisedGrid.square j 4 (by decide) (by decide)
  change Aug 10 (24*j+4) (24*j+4) 0 0 (25*j+4) (215*j+36) at base
  have tile : Aug 10 (24*j+4) (24*j+4) 0 0 (25*j+4) ((190*j+32)+(25*j+4)) := by
    simpa only [show (190*j+32)+(25*j+4)=215*j+36 by omega] using base
  have doubled := FriedlandMidpointGluing.cross tile 2 2
  convert doubled using 1 <;> omega

private theorem correction (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 16) :
    Aug 10 (24*m) 32 m 0 (33-m) (215*m-m) := by
  have cert := FriedlandCorrectionCap.one_relation 8 (32-m) m (m-8)
    (by decide) (by omega) (by omega) (by omega)
  dsimp only at cert
  rw [show m+(32-m)=32 by omega] at cert
  convert cert using 1 <;> omega

private theorem tile (f g m : ℕ) (height : 1 ≤ g) (lo : 8 ≤ m) (hi : m ≤ 16)
    (width : f=g+m) (sq : Square g) : Piece 8 f g 8 m := by
  have strip := repeat_third (L:=215*m) (r₀:=m) (m:=0)
    (correction m lo hi) (FriedlandRaisedGrid.neutral m) (g-1) (by simp;omega)
  have cover : Aug 10 (24*m) (24*g+8) m 0 (25*g+8-m) (215*m-m) := by
    simpa only [Nat.mul_zero,Nat.add_zero,show 32+(g-1)*24=24*g+8 by omega,
      show 33-m+(g-1)*25=25*g+8-m by omega] using strip
  have part : Aug 10 (24*g+8) (24*g+8) 0 0 (25*g+8-m+m) (215*g+72) := by
    simpa only [Nat.sub_add_cancel (show m ≤ 25*g+8 by omega)] using sq
  have out := split_second (r₁:=m) (r₂:=0) (α₁:=0) (α₂:=0)
    (β:=25*g+8-m) (γ₁:=215*m-m) (γ₂:=215*g+72)
    (by simpa only [Nat.add_zero] using cover) part
  simpa only [Piece,Nat.add_zero,Nat.zero_add,show 24*m+(24*g+8)=24*f+8 by omega,
    show 215*m-m+(215*g+72)=215*f+9*8-m by omega] using out

/-- Balance the two relation heights across 26 equal surplus-eight tiles.
The marking congruence chooses eight through sixteen points on each tile. -/
theorem of_squares (h : ℕ) (large : 173 ≤ h) (low : Square (h/26)) (high : Square (h/26+1)) :
    Full 200 h := by
  let g := h/26
  let r := h%26
  let m := 9+(h-g-9)%8
  let f := g+m
  let l := (h-g-9)/8+1
  let A := 26*m-r
  have split := Nat.div_add_mod h 26
  change 26*g+r=h at split
  have rb : r<26 := Nat.mod_lt _ (by decide)
  have gb : 1 ≤ g := by omega
  have mb : 9 ≤ m ∧ m ≤ 16 := by dsimp only [m];omega
  have link : h+8=8*l+1*f := by dsimp only [l,f,m];omega
  have pay : 8*l+A=25*f+8 := by dsimp only [A,f] at *;omega
  have cap : r ≤ 26*m := by omega
  have shapes : (26-r)*g+r*(g+1)=h := by
    nlinarith only [split,congrArg (·*g) (Nat.sub_add_cancel rb.le)]
  have money : (26-r)*m+r*(m-1)=A := by
    dsimp only [A]
    nlinarith only [congrArg (·*m) (Nat.sub_add_cancel rb.le),congrArg (r*·) (Nat.sub_add_cancel (by omega : 1 ≤ m)),Nat.sub_add_cancel cap]
  have empty : Piece 8 f 0 0 0 := by
    simpa only [Piece,Nat.mul_zero,Nat.zero_add,Nat.sub_zero] using
      swap_last_two (empty_middle 10 (24*f+8) 0 0 (215*f+9*8) 0)
  have first := FriedlandFinitePacking.copy (26-r) empty
    (tile f g m gb (by omega) mb.2 rfl low) (by omega) (by omega) (by
      simp only [Nat.zero_add]; omega)
  have second := FriedlandFinitePacking.copy r first
    (tile f (g+1) (m-1) (by omega) (by omega) (by omega) (by dsimp only [f];omega) high)
    (by
      simp only [Nat.zero_add]
      have paid := Nat.mul_le_mul_left (26-r) (by omega : m ≤ 25*g+8)
      nlinarith only [paid]) (by omega) (by simp only [Nat.zero_add];omega)
  have piece : Piece 8 f h 208 A := by
    simpa only [Nat.zero_add,shapes,money,show (26-r)*8+r*8=208 by omega] using second
  exact full_of_piece h 8 8 1 f l A (by decide) (by decide) link pay piece

end FriedlandEightPacking

#print axioms FriedlandEightPacking.of_squares
