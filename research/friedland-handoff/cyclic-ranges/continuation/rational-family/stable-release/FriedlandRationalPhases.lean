import FriedlandRationalLines
import FriedlandStableResidues
import FriedlandTwoFifthsPropagation

/-! A width-independent periodic arithmetic test for exact cofinite generic ranks. -/

namespace FriedlandRationalPhases

open Arxiv.«0805.3777» FriedlandRationalMultiway

/-- Beyond the stated size cutoff this test selects the normalized count.
It needs only the two residues of b modulo h and L. -/
abbrev Paid (p h d b : ℕ) : Prop :=
  let a:=p*d
  let L:=h*d-1
  let q:=h*(a-1)-p
  (q*(b+a-2))%h < p*(L-b%L)

theorem periodic (p h d b k : ℕ) (side : 2 ≤ p*d) :
    Paid p h d (b+h*(h*d-1)*k) ↔ Paid p h d b := by
  let a:=p*d
  let L:=h*d-1
  let q:=h*(a-1)-p
  let S:=b+a-2
  change (q*(b+h*L*k+a-2))%h < p*(L-(b+h*L*k)%L) ↔ (q*S)%h < p*(L-b%L)
  have dims : b+h*L*k+a-2=S+h*L*k := by dsimp only [S,a];omega
  have res : q*(S+h*L*k)=h*(q*L*k)+q*S := by ring
  have width_mod : (b+h*L*k)%L=b%L := by rw [show b+h*L*k=L*(h*k)+b by ring,Nat.mul_add_mod]
  rw [dims,res,Nat.mul_add_mod,width_mod]

/-- Exact generic rank on every selected period class at every large width.
A simple uniform cutoff suffices; it need not be optimal. -/
theorem exact_on_period (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h) (hd : 5 ≤ d)
    (side : h+4 ≤ p*d) (large : threshold p h d ≤ b)
    (stable : p*(h*d-1)*(h*d-1)*(p*d-2)<b) (matchPhase : Paid p h d b) :
    IsGenericRank [p*d,b,width p h d b] (predicted p h d b) ∧
      predicted p h d b=charge p h d b := by
  let a:=p*d
  let L:=h*d-1
  let q:=h*(a-1)-p
  let S:=b+a-2
  have count:=FriedlandStableResidues.eventual_count p h d b hp hh hd stable
  change a*b*(q*(a+b-2)/h) ⌈/⌉ ((a+b-2)+q*(a+b-2)/h) =
    (if (q*(a+b-2))%h < p*(L-b%L) then charge p h d b else charge p h d b-1) at count
  rw [show a+b-2=S by dsimp only [S];omega] at count
  change (q*S)%h < p*(L-b%L) at matchPhase
  rw [if_pos matchPhase] at count
  have actual : predicted p h d b=charge p h d b := by
    change a*b*(q*S/h) ⌈/⌉ (a+b+q*S/h-2)=_
    have first : 2 ≤ a := by dsimp only [a];omega
    have mass : 2 ≤ a+b := first.trans (Nat.le_add_right a b)
    rw [Nat.sub_add_comm (n:=a+b) (m:=q*S/h) mass,show a+b-2=S by dsimp only [S];omega]
    exact count
  exact ⟨exact_of_count p h d b hp hh hd side large actual,actual⟩

/-- Every width except the final floor((h-1)/p) residue values modulo L
automatically meets the strict arithmetic test. -/
theorem interior_phase (p h d b : ℕ) (hp : 1 ≤ p) (hh : 3 ≤ h)
    (inside : (h-1)/p < (h*d-1)-b%(h*d-1)) : Paid p h d b := by
  let L:=h*d-1
  change (h-1)/p < L-b%L at inside
  have enough := (Nat.div_lt_iff_lt_mul hp).mp inside
  have small:=Nat.mod_lt ((h*(p*d-1)-p)*(b+p*d-2)) (by omega : 0<h)
  change _ < p*(L-b%L)
  rw [Nat.mul_comm p (L-b%L)]
  omega

/-- In the two-fifths case the stable test excludes precisely the four
residues isolated by the separate all-critical-width gluing argument. -/
theorem two_fifths (b : ℕ) : Paid 2 5 5 b ↔ ¬FriedlandPeriod120.lowCharge (b%120) := by
  let phase:=b%120
  have small : phase<120 := Nat.mod_lt _ (by decide)
  have table : ∀ j : Fin 120, Paid 2 5 5 j.val ↔ ¬FriedlandPeriod120.lowCharge j.val := by
    unfold Paid FriedlandPeriod120.lowCharge
    decide
  have transfer:=periodic 2 5 5 phase (b/120) (by decide)
  have rebuild : phase+5*(5*5-1)*(b/120)=b := by
    dsimp only [phase]
    omega
  rw [rebuild] at transfer
  exact transfer.trans (table ⟨phase,small⟩)

end FriedlandRationalPhases

#print axioms FriedlandRationalPhases.periodic
#print axioms FriedlandRationalPhases.exact_on_period
#print axioms FriedlandRationalPhases.interior_phase
#print axioms FriedlandRationalPhases.two_fifths
