import FriedlandFinalArithmetic
import Batteries.Tactic.OpenPrivate

/-! Exact arithmetic for the first raised parallel of the ten-dimensional two-fifths line. -/

namespace FriedlandRaised

open FriedlandTwoFifths (third price)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq
  from FriedlandTwoFifthsPropagation

/-- Dimension-count prediction at an arbitrary nonnegative displacement above the rounded line. -/
abbrev predicted (b d : ℕ) := 10*b*(third b+d) ⌈/⌉ (10+b+(third b+d)-2)

abbrev highCharge (s : ℕ) : Prop :=
  s=0 ∨ s=1 ∨ s=2 ∨ s=24 ∨ s=48 ∨ s=49 ∨ s=72 ∨ s=73 ∨ s=74 ∨ s=96 ∨ s=97

abbrev jump (s : ℕ) : Prop := highCharge s ∨ FriedlandPeriod120.lowCharge s
abbrev bonus (s : ℕ) := if highCharge s then 1 else 0
abbrev baseline (b : ℕ) := 9*b-b/24
abbrev affine (b : ℕ) := baseline b+bonus (b%120)
abbrev chargeException (b : ℕ) : Prop := b=0 ∨ b=1 ∨ b=2 ∨ b=73 ∨ b=74 ∨ b=193 ∨ b=194
abbrev jumpException (b : ℕ) : Prop := chargeException b ∨ b=70 ∨ b=71

/-- The full critical test for every vertical shift. In particular the first
critical middle width for one added slice is 195. -/
theorem critical_iff (b d : ℕ) (ordered : 10 ≤ b) :
    third b + d ≤ 9*(b-1) ↔ 384+5*d < 2*b := by
  unfold third
  omega

theorem critical_one (b : ℕ) (ordered : 10 ≤ b) : third b+1 ≤ 9*(b-1) ↔ 195 ≤ b := by
  rw [critical_iff b 1 ordered];omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem balances : ∀ i : Fin 120, FriedlandPeriod120.Balanced i.val (FriedlandPeriod120.rise i.val+1)
    (baseline i.val+bonus i.val) := by decide

/-- Affine count on every residue, starting at the second full 120-period. -/
theorem price_in_periods (m s : ℕ) (early : 2 ≤ m) (size : s < 120) :
    predicted (120*m+s) 1 = 1075*m+baseline s+bonus s := by
  have formula:=FriedlandPeriod120.price_exact m s (FriedlandPeriod120.rise s+1) (baseline s+bonus s)
    early (balances ⟨s,size⟩)
  unfold predicted
  rw [FriedlandPeriod120.rise_eq m s]
  simpa only [Nat.add_assoc] using formula

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem finite_prefix :
    ∀ i : Fin 240, predicted i.val 1=affine i.val-(if chargeException i.val then 1 else 0) := by decide

/-- Exactly seven finite widths in the full natural domain miss the residue formula.
They all lie to the left of the first critical width. -/
theorem all_counts (b : ℕ) :
    predicted b 1=affine b-(if chargeException b then 1 else 0) := by
  by_cases pre : b < 240
  · exact finite_prefix ⟨b,pre⟩
  let m:=b/120
  let s:=b%120
  have size : s < 120 := Nat.mod_lt _ (by decide)
  have bs : 120*m+s=b := Nat.div_add_mod b 120
  have main:=price_in_periods m s (by dsimp only [m];omega) size
  rw [bs] at main
  have no : ¬chargeException b := by unfold chargeException;omega
  simp only [if_neg no,Nat.sub_zero,affine]
  change predicted b 1=baseline b+bonus s
  rw [main]
  dsimp only [baseline];omega

theorem critical_count (b : ℕ) (critical : 195 ≤ b) : predicted b 1=affine b := by
  rw [all_counts,if_neg (show ¬chargeException b by unfold chargeException;omega),Nat.sub_zero]

private theorem disjoint_charges (s : ℕ) :
    ¬(highCharge s ∧ FriedlandPeriod120.lowCharge s) := by
  unfold highCharge FriedlandPeriod120.lowCharge;omega

/-- A raised slice increases the old count precisely on the 15 distinct jump residues
in the critical range. -/
theorem price_one (b : ℕ) (critical : 195 ≤ b) :
    predicted b 1=price b + (if jump (b%120) then 1 else 0) := by
  rw [critical_count b critical,FriedlandCompleteLine.count_eq b (by omega)]
  unfold affine baseline FriedlandCompleteLine.closedRank jump bonus
  have excl:=disjoint_charges (b%120)
  by_cases h : highCharge (b%120) <;> by_cases l : FriedlandPeriod120.lowCharge (b%120) <;> 
    simp [h,l] at *
  all_goals omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem jump_prefix : ∀ i : Fin 195, predicted i.val 1=price i.val+
      (if jump (i.val%120) ∧ ¬jumpException i.val then 1 else 0) := by decide

/-- Complete old-to-new comparison, including the two additional finite
exceptions at b=70 and b=71 caused by the old ray's own initial behavior. -/
theorem all_jumps (b : ℕ) : predicted b 1=price b+
    (if jump (b%120) ∧ ¬jumpException b then 1 else 0) := by
  by_cases critical : 195 ≤ b
  · have no : ¬jumpException b := by unfold jumpException chargeException;omega
    simpa only [no,not_false_eq_true,and_true] using price_one b critical
  · exact jump_prefix ⟨b,by omega⟩

theorem period (b : ℕ) (critical : 195 ≤ b) : predicted (b+120) 1=predicted b 1+1075 := by
  rw [critical_count b critical,critical_count (b+120) (by omega)]
  unfold affine baseline
  rw [show (b+120)%120=b%120 by omega]
  omega

abbrev normalHeight (b : ℕ) := 9*(b-1)+1-predicted b 1
abbrev seedWidth (s : ℕ) := 192+s%24+24*bonus s

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private theorem heights_table : ∀ s : Fin 120, 193 ≤ seedWidth s.val ∧ seedWidth s.val ≤ 218 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem seed_widths_attained : ∀ i : Fin 26, ∃ s : Fin 120, seedWidth s.val=193+i.val := by decide

/-- The finite arithmetic interface for normal-height inductions, including
every critical width in the initial incomplete period. -/
theorem coordinates (b : ℕ) (critical : 195 ≤ b) :
    let s:=b%120
    let K:=seedWidth s
    let H:=normalHeight b
    193 ≤ K ∧ K ≤ 218 ∧ b=24*H+K ∧ H=b/24-8-bonus s ∧
      predicted b 1=215*H+9*K-8 ∧ third b+1=43*(b+8)/5+1 := by
  intro s K H
  have size : s < 120 := Nat.mod_lt _ (by decide)
  have bound:=heights_table ⟨s,size⟩
  have cnt:=critical_count b critical
  have qr:=Nat.div_add_mod b 24
  have modEq : s%24=b%24 := by dsimp only [s];omega
  have room : 8+bonus s ≤ b/24 := by
    by_cases later : 216 ≤ b
    · unfold bonus;split <;> omega
    · dsimp only [s,bonus,highCharge];split <;> omega
  change predicted b 1=9*b-b/24+bonus s at cnt
  have width : b=24*H+K := by
    dsimp only [H,normalHeight,K,seedWidth]
    rw [modEq];omega
  have ht : H=b/24-8-bonus s := by dsimp only [H,normalHeight];omega
  refine ⟨bound.1,bound.2,width,ht,?_,rfl⟩
  dsimp only [H,normalHeight]; omega

end FriedlandRaised

#print axioms FriedlandRaised.critical_iff
#print axioms FriedlandRaised.all_counts
#print axioms FriedlandRaised.all_jumps
#print axioms FriedlandRaised.period
#print axioms FriedlandRaised.coordinates
