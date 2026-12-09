import FriedlandRaisedGrid
import FriedlandRaisedDouble
import FriedlandCorrectionCap

/-! Large-height full packets at the six offsets K=193 through K=198.
The quarter and half surplus cases use fixed one-relation analytic caps. -/

namespace FriedlandRaisedAllFull

open FriedlandRaisedFull (Full)
open FriedlandRaisedGrid (Cap)

theorem full194 (h : ℕ) (large : 1616 ≤ h) : Full 194 h :=
  FriedlandRaisedDouble.full_packet_194 FriedlandCorrectionCap.verified h large

/-- Quarter-surplus row: one of four last pieces carries four, five,
six or seven ordinary points according to the height residue. -/
theorem full196 (h : ℕ) (large : 765 ≤ h) : Full 196 h := by
  let e:=h%4
  let s:=4+e
  let T:=h+2*s
  let x:=19*T/51
  let j:=19*T%51
  let f:=3*T-8*x
  let l:=x-h/4-e-2
  have hr:=Nat.div_add_mod h 4
  change 4*(h/4)+e=h at hr
  have small : e < 4 := Nat.mod_lt _ (by decide)
  have div:=Nat.div_add_mod (19*T) 51
  change 51*x+j=19*T at div
  have jm : j < 51 := Nat.mod_lt _ (by decide)
  have cap : Cap 4 2 s := by
    have cert:=FriedlandCorrectionCap.plus_four s (by dsimp only [s];omega) (by dsimp only [s];omega)
    unfold Cap
    rw [show 24*(2*s)=48*s by ring,show 215*(2*s)-s=429*s by omega]
    exact cert
  have sf : 4 ≤ s ∧ s ≤ 7 := by dsimp only [s];omega
  have fbound : 2*s+1 ≤ f := by dsimp only [f,T,s] at *;omega
  have pos : 0 < l := by dsimp only [l,T,s] at *;omega
  have price : 4*l+(4*j+s)=25*f+4 := by dsimp only [l,f,T,s] at *;omega
  have shape : h+8=8*l+1*f := by dsimp only [l,f,T,s] at *;omega
  exact FriedlandRaisedGrid.grid (t:=1) (by decide) (by decide) (by decide) (by decide)
    (by omega) fbound sf.1 (by omega) cap (by omega) price shape pos (by decide)

theorem full197 (h : ℕ) (large : 1845 ≤ h) : Full 197 h := by
  let m:=128*h/205
  let A:=128*h%205
  let f:=5*h-8*m
  let l:=25*f+1-A
  have split:=Nat.div_add_mod (128*h) 205
  change 205*m+A=128*h at split
  have am : A < 205 := Nat.mod_lt _ (by decide)
  exact FriedlandRaisedFull.grid h 5 f l A (by decide) (by decide) (by dsimp only [f];omega)
    (by dsimp only [l,f];omega) (by dsimp only [l,f];omega) (by omega) (by dsimp only [l,f];omega)

theorem full198 (h : ℕ) (large : 1339 ≤ h) : Full 198 h := by
  let e:=h%2
  let s:=2+e
  let T:=h+4*s
  let x:=90*T/103
  let j:=90*T%103
  let f:=7*T-8*x
  let l:=3*x-5*(h/2)-13*e-20
  have hr:=Nat.div_add_mod h 2
  change 2*(h/2)+e=h at hr
  have small : e < 2 := Nat.mod_lt _ (by decide)
  have div:=Nat.div_add_mod (90*T) 103
  change 103*x+j=90*T at div
  have jm : j < 103 := Nat.mod_lt _ (by decide)
  have sf : 2 ≤ s ∧ s ≤ 3 := by dsimp only [s];omega
  have cap : Cap 2 4 s := by
    rcases (show s=2 ∨ s=3 by omega) with eq|eq
    · rw [eq];exact FriedlandRaisedGrid.default_cap 2 4 (by decide) (by decide)
    · rw [eq];exact FriedlandCorrectionCap.verified
  have fbound : 4*s+1 ≤ f := by dsimp only [f,T,s] at *;omega
  have pos : 0 < l := by dsimp only [l,T,s] at *;omega
  have price : 2*l+(2*j+s)=25*f+2 := by dsimp only [l,f,T,s] at *;omega
  have shape : h+8=8*l+3*f := by dsimp only [l,f,T,s] at *;omega
  exact FriedlandRaisedGrid.grid (t:=3) (by decide) (by decide) (by decide) (by decide)
    (by omega) fbound sf.1 (by omega) cap (by omega) price shape pos (by decide)

/-- A single cutoff suffices throughout all six post-stride offsets. -/
theorem all_six (K h : ℕ) (lo : 193 ≤ K) (hi : K ≤ 198) (large : 1845 ≤ h) : Full K h := by
  interval_cases K
  · exact FriedlandRaisedFull.full_packet h (by omega)
  · exact full194 h (by omega)
  · exact FriedlandRaisedFull.full_packet_195 h (by omega)
  · exact full196 h (by omega)
  · exact full197 h large
  · exact full198 h (by omega)

end FriedlandRaisedAllFull

#print axioms FriedlandRaisedAllFull.full194
#print axioms FriedlandRaisedAllFull.full196
#print axioms FriedlandRaisedAllFull.full197
#print axioms FriedlandRaisedAllFull.full198
#print axioms FriedlandRaisedAllFull.all_six
