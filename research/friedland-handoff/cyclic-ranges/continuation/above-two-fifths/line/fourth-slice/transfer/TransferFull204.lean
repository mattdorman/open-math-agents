import FriedlandRaisedGrid
import FriedlandCorrectionCap

/-! A cofinite quarter-surplus grid at intercept 204. -/

namespace FriedlandTransferFull

/-- Every height from 570 onward has a full intercept-204 packet.
Three rows of surplus four use the existing four-, five-, six-, or seven-mark correction. -/
theorem full204 (h : ℕ) (large : 570 ≤ h) : FriedlandRaisedFull.Full 204 h := by
  let s := 4+(3*h)%4
  let T := h+2*s
  let x := 33*T/53
  let j := 33*T%53
  let f := 5*T-8*x
  let l := (h+8-3*f)/8
  have split := Nat.div_add_mod (33*T) 53
  change 53*x+j=33*T at split
  have jm : j<53 := Nat.mod_lt _ (by decide)
  have sf : 4 ≤ s ∧ s ≤ 7 := by dsimp only [s]; omega
  have total : 53*f=h+2*s+8*j := by dsimp only [f,T] at *; omega
  have residue : f%4=s%4 := by dsimp only [f,T,s] at *; omega
  have compatible : (3*f)%8=h%8 := by dsimp only [f,T,s] at *; omega
  have width : 2*s+1 ≤ f := by
    rcases (show s=4 ∨ s=5 ∨ s=6 ∨ s=7 by omega) with hs|hs|hs|hs <;> omega
  have link : h+8=8*l+3*f := by dsimp only [l]; omega
  have pay : 4*l+(4*j+s)=25*f+4 := by omega
  have pos : 0<l := by omega
  have cap : FriedlandRaisedGrid.Cap 4 2 s := by
    unfold FriedlandRaisedGrid.Cap
    rw [show 24*(2*s)=48*s by omega,show 215*(2*s)-s=429*s by omega]
    exact FriedlandCorrectionCap.plus_four s sf.1 (by omega)
  exact FriedlandRaisedGrid.grid (u:=4) (n:=2) (t:=3) (by decide) (by decide) (by decide)
    (by decide) (by omega) width sf.1 (by omega) cap (by omega) pay link pos (by decide)

/-- On the offset-five stress ray, every parameter from 114 onward meets the common cutoff. -/
theorem stress_packet (t : ℕ) (large : 114 ≤ t) : FriedlandRaisedFull.Full 204 (5*t+3) :=
  full204 _ (by omega)

end FriedlandTransferFull

#print axioms FriedlandTransferFull.full204
#print axioms FriedlandTransferFull.stress_packet
