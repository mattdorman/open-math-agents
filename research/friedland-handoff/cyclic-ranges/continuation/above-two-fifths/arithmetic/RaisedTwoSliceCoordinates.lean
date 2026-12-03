import RaisedSeedCoordinates
import Batteries.Tactic.OpenPrivate

/-! Common rank and packet arithmetic at the first two positive displacements
above the ten-dimensional two-fifths line. -/

namespace FriedlandRaisedTwo

open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted baseline)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq
  from FriedlandTwoFifthsPropagation

abbrev highTwo (s : ℕ) : Prop :=
  s ≤ 4 ∨ (24 ≤ s ∧ s ≤ 27) ∨ (48 ≤ s ∧ s ≤ 52) ∨
  (72 ≤ s ∧ s ≤ 77) ∨ (96 ≤ s ∧ s ≤ 99)
abbrev eTwo (s : ℕ) := if highTwo s then 1 else 0
abbrev exceptionsTwo (b : ℕ) : Prop :=
  b ≤ 4 ∨ (75 ≤ b ∧ b ≤ 77) ∨ (195 ≤ b ∧ b ≤ 197)
abbrev affineTwo (b : ℕ) := baseline b+eTwo (b%120)
abbrev cutoff (d : ℕ) := if d=1 then 195 else 198
abbrev critical (b d : ℕ) := cutoff d ≤ b
abbrev B (b : ℕ) := b
abbrev C (b d : ℕ) := third b+d
abbrev R (b d : ℕ) := predicted b d
abbrev H (b d : ℕ) := 9*(b-1)+1-R b d
abbrev K (b d : ℕ) := b-24*H b d
abbrev S (b : ℕ) := b+8
abbrev D (b d : ℕ) := 10*b-R b d
abbrev M (b d : ℕ) := R b d-8*D b d
abbrev J (b d : ℕ) := C b d-8*S b
abbrev bonus (s d : ℕ) := if d=1 then FriedlandRaised.bonus s else eTwo s
abbrev seed (s d : ℕ) := 192+s%24+24*bonus s d

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem second_balances : ∀ i : Fin 120,
    FriedlandPeriod120.Balanced i.val (FriedlandPeriod120.rise i.val+2) (baseline i.val+eTwo i.val) := by decide

theorem second_period (m s : ℕ) (large : 2 ≤ m) (size : s < 120) :
    R (120*m+s) 2=1075*m+baseline s+eTwo s := by
  have eq:=FriedlandPeriod120.price_exact m s (FriedlandPeriod120.rise s+2) (baseline s+eTwo s)
    large (second_balances ⟨s,size⟩)
  unfold R predicted
  rw [FriedlandPeriod120.rise_eq m s]
  simpa only [Nat.add_assoc] using eq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem prefixTwo : ∀ b : Fin 240,
    R b.val 2=affineTwo b.val-(if exceptionsTwo b.val then 1 else 0) := by decide

theorem all_counts_two (b : ℕ) :
    R b 2=affineTwo b-(if exceptionsTwo b then 1 else 0) := by
  by_cases early : b < 240
  · exact prefixTwo ⟨b,early⟩
  let s:=b%120
  let n:=b/120
  have bound : s < 120 := Nat.mod_lt _ (by decide)
  have rep : 120*n+s=b := Nat.div_add_mod b 120
  have eq:=second_period n s (by dsimp only [n];omega) bound
  rw [rep] at eq
  have no : ¬exceptionsTwo b := by unfold exceptionsTwo;omega
  rw [if_neg no,Nat.sub_zero]
  change R b 2=baseline b+eTwo s
  rw [eq];dsimp only [baseline];omega

theorem critical_domain (b d : ℕ) (level : d=1 ∨ d=2) (order : 10 ≤ b) :
    C b d ≤ 9*(b-1) ↔ critical b d := by
  rw [show C b d=third b+d by rfl,FriedlandRaised.critical_iff b d order]
  rcases level with rfl|rfl <;> unfold critical cutoff <;> norm_num <;> omega

theorem price_eq (b d : ℕ) (level : d=1 ∨ d=2) (criticalB : critical b d) :
    R b d=baseline b+bonus (b%120) d := by
  rcases level with rfl|rfl
  · exact FriedlandRaised.critical_count b criticalB
  · have lower : 198 ≤ b := criticalB
    have no : ¬exceptionsTwo b := by unfold exceptionsTwo;omega
    exact (all_counts_two b).trans (by rw [if_neg no,Nat.sub_zero];rfl)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem seed_table : ∀ s : Fin 120, ∀ d : Fin 3, 1 ≤ d.val →
    let k:=seed s.val d.val
    let e:=(43*(s.val+8))%5
    192 ≤ k ∧ k ≤ 221 ∧ 384+5*d.val < 2*k+e ∧ 1728+25*d.val ≤ 9*k+5*e := by decide

/-- Fields are written with the actual coordinate functions, for direct use
in the mixed-packet induction. -/
structure Coordinates (b d : ℕ) : Prop where
  ordered : 10 ≤ b ∧ b ≤ C b d
  inRange : C b d ≤ 9*(b-1)
  level : R b d+H b d=9*(b-1)+1
  height : H b d=b/24-8-bonus (b%120) d
  residue : K b d=seed (b%120) d
  width : b=24*H b d+K b d
  seedRange : 192 ≤ K b d ∧ K b d ≤ 221
  rankLine : R b d=215*H b d+9*K b d-8
  priceGap : D b d=S b+H b d
  total : R b d+D b d=10*b
  full : 8*S b+J b d=C b d ∧ 8*D b d+M b d=R b d
  partialThird : J b d=3*S b/5+d
  partialMarks : M b d=15*H b d+K b d-72
  active : J b d < M b d
  enough : H b d*M b d ≤ (M b d-J b d)*D b d
  capBalance : 25*J b d ≤ 24*M b d+120

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem small_room : ∀ b : Fin 216, ∀ d : Fin 3, 1 ≤ d.val → critical b.val d.val →
    8+bonus (b.val%120) d.val ≤ b.val/24 := by decide

set_option maxHeartbeats 700000 in
theorem coordinates (b d : ℕ) (level : d=1 ∨ d=2) (criticalB : critical b d) :
    Coordinates b d := by
  let H' := H b d
  let K' := K b d
  let R' := R b d
  let C' := C b d
  let D' := D b d
  let M' := M b d
  let J' := J b d
  let s:=b%120
  let cost:=bonus s d
  let f:=(43*(s+8))%5
  have crit : 195 ≤ b := by rcases level with rfl|rfl <;> change _ ≤ b at criticalB <;> norm_num [cutoff] at criticalB <;> omega
  have bound : s < 120 := Nat.mod_lt _ (by decide)
  have one : 1 ≤ d := by omega
  have dt : d < 3 := by omega
  obtain ⟨lo,hi,pin,charge⟩ := seed_table ⟨s,bound⟩ ⟨d,dt⟩ one
  change 192 ≤ seed s d at lo
  change seed s d ≤ 221 at hi
  change 384+5*d < 2*seed s d+f at pin
  change 1728+25*d ≤ 9*seed s d+5*f at charge
  have cnt := price_eq b d level criticalB
  change R'=9*b-b/24+cost at cnt
  have old : 8+cost ≤ b/24 := by
    by_cases late : 216 ≤ b
    · have e : cost ≤ 1 := by dsimp only [cost,bonus,FriedlandRaised.bonus,eTwo];split_ifs <;> decide
      omega
    · exact small_room ⟨b,by omega⟩ ⟨d,dt⟩ one criticalB
  have qr:=Nat.div_add_mod b 24
  have ht : H'=b/24-8-cost := by clear * - old cnt crit;change 9*(b-1)+1-R'=_;omega
  have lvl : R'+H'=9*(b-1)+1 := by clear * - old cnt crit ht;omega
  have kr : K'=seed s d := by
    change b-24*H'=192+s%24+24*cost
    have md : s%24=b%24 := by dsimp only [s];omega
    rw [md];clear * - ht old qr;omega
  rw [←kr] at lo hi pin charge
  have width : b=24*H'+K' := by clear * - ht qr; change b=24*H'+(b-24*H');omega
  have rank : R'=215*H'+9*K'-8 := by clear * - width lvl lo;omega
  have gap : D'=S b+H' := by clear * - lvl crit;change 10*b-R'=b+8+H';omega
  have cap : R'+D'=10*b  := by clear * - gap lvl crit;dsimp only [S] at gap;omega
  have marks : M'=15*H'+K'-72 := by clear * - width gap rank lo;change R'-8*D'=_;dsimp only [S] at gap;omega
  have depths : J'=3*S b/5+d := by
    clear * - b d
    change 43*(b+8)/5+d-8*(b+8)=3*(b+8)/5+d
    omega
  have fullC : 8*S b+J'=C' := by
    clear * - depths
    change 8*(b+8)+J'=43*(b+8)/5+d
    dsimp only [S] at depths;omega
  have fullR : 8*D'+M'=R' := by clear * - gap rank width lo marks;dsimp only [S] at gap;omega
  have fLocal : (3*S b)%5=f := by clear * - b;dsimp only [S,f,s];omega
  have core : 5*J'+f=3*S b+5*d := by
    clear * - depths fLocal
    have v:=Nat.div_add_mod (3*S b) 5
    rw [fLocal] at v;omega
  have positive : J' < M' := by clear * - core marks width pin lo;dsimp only [S] at core;omega
  have balance : 25*J' ≤ 24*M'+120 := by clear * - core marks width charge lo;dsimp only [S] at core;omega
  have nonempty : b ≤ C' := by clear * - b d;change b ≤ 43*(b+8)/5+d;omega
  have ordered : 10 ≤ b := by clear * - crit;omega
  have denpos : 0 < 10+b+C'-2 := by clear * - ordered;omega
  have cvol := (ceilDiv_le_iff_le_mul denpos).mp
    (show 10*b*C' ⌈/⌉ (10+b+C'-2) ≤ R' from le_rfl)
  rw [show 10+b+C'-2=S b+C' by clear * - ordered;dsimp only [S];omega] at cvol
  have add : R'=C'+(8*H'+(M'-J')) := by clear * - fullR fullC gap positive;omega
  have volume:=congrArg (·*C') cap
  have budget:=congrArg (·*D') add
  have dsum:=congrArg (R'*·) gap
  have pay : H'*R' ≤ (8*H'+(M'-J'))*D' := by nlinarith only [cvol,volume,budget,dsum]
  have portion:=congrArg (H'*·) fullR
  have finalPay : H'*M' ≤ (M'-J')*D' := by nlinarith only [pay,portion]
  exact ⟨⟨ordered,nonempty⟩,(critical_domain b d level ordered).2 criticalB,lvl,ht,kr,width,⟨lo,hi⟩,
    rank,gap,cap,⟨fullC,fullR⟩,depths,marks,positive,finalPay,balance⟩

theorem partial_balance (b d : ℕ) (level : d=1 ∨ d=2) (criticalB : critical b d) :
    25*J b d ≤ 24*M b d+120 := (coordinates b d level criticalB).capBalance

theorem partial_budget (b d : ℕ) (level : d=1 ∨ d=2) (criticalB : critical b d) :
    H b d*M b d ≤ (M b d-J b d)*D b d := (coordinates b d level criticalB).enough

/-- Exact change under the geometric induction's two-period move. -/
structure TwoPeriod (b d : ℕ) : Prop where
  width : b+240=b+2*120
  slices : C (b+240) d=C b d+2064
  rank : R (b+240) d=R b d+2150
  height : H (b+240) d=H b d+10
  seed : K (b+240) d=K b d
  axes : S (b+240)=S b+240
  normal : D (b+240) d=D b d+250
  partialThird : J (b+240) d=J b d+144
  partialMarks : M (b+240) d=M b d+150
  partialRelations : M (b+240) d-J (b+240) d=(M b d-J b d)+6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
theorem shift_two (b d : ℕ) (levels : d=1 ∨ d=2) (ok : critical b d) : TwoPeriod b d := by
  have next : critical (b+240) d := by dsimp only [critical] at ok ⊢;omega
  have old:=coordinates b d levels ok
  have new:=coordinates (b+240) d levels next
  have same : (b+240)%120=b%120 := by omega
  have axes : S (b+240)=S b+240 := by unfold S;omega
  have seedEq : K (b+240) d=K b d := by rw [new.residue,old.residue,same]
  have ht : H (b+240) d=H b d+10 := by
    have before:=old.width;have later:=new.width;omega
  have thirdEq : C (b+240) d=C b d+2064 := by unfold C third;omega
  have paid : R (b+240) d=R b d+2150 := by
    have shape:=old.rankLine;have shape':=new.rankLine;have size:=old.seedRange.1;omega
  have norm : D (b+240) d=D b d+250 := by rw [old.priceGap,new.priceGap,axes,ht];omega
  have partialC : J (b+240) d=J b d+144 := by
    have lhs:=new.partialThird
    have rhs:=old.partialThird
    rw [axes] at lhs
    clear * - lhs rhs
    omega
  have partialR : M (b+240) d=M b d+150 := by
    have first:=old.partialMarks;have last:=new.partialMarks;have size:=old.seedRange.1;omega
  have enough:=old.active
  exact ⟨rfl,thirdEq,paid,ht,seedEq,axes,norm,partialC,partialR,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem heights_prefix : ∀ i : Fin 438, ∀ d : Fin 3, 1≤d.val → critical i.val d.val →
    (H i.val d.val<10 ↔ i.val<cutoff d.val+240) := by decide

/-- Height below ten occurs at exactly the first 240 critical widths on each level. -/
theorem initial_height (b d : ℕ) (levels : d=1 ∨ d=2) (ok : critical b d) :
    H b d<10 ↔ b<cutoff d+240 := by
  by_cases small : b<438
  · exact heights_prefix ⟨b,small⟩ ⟨d,by omega⟩ (by change 1≤d;omega) ok
  · have geom:=coordinates b d levels ok
    have width:=geom.width
    have cap:=geom.seedRange.2
    have limit : cutoff d≤198 := by unfold cutoff;split <;> decide
    omega

theorem predecessor (b d : ℕ) (levels : d=1 ∨ d=2) (ok : critical b d) (large : 10≤H b d) :
    critical (b-240) d ∧ (b-240)+240=b ∧ TwoPeriod (b-240) d := by
  have far : cutoff d+240≤ b := by
    by_contra! close
    have small:=(initial_height b d levels ok).2 close
    omega
  have prev : critical (b-240) d := by dsimp only [critical];omega
  exact ⟨prev,by omega,shift_two (b-240) d levels prev⟩

/-- The two critical cutoffs and the complete second-level charge pattern.
Equality at b=197 is the last unbalanced exception. -/
theorem second_count (b : ℕ) (ok : 198≤ b) :
    R b 2=baseline b+(if highTwo (b%120) then 1 else 0) :=
  price_eq b 2 (Or.inr rfl) ok

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem second_tally : ((List.range 120).filter (fun s => decide (highTwo s))).length=24 ∧
    ((List.range 120).filter (fun s => decide (highTwo s ∨ FriedlandPeriod120.lowCharge s))).length=28 := by decide

end FriedlandRaisedTwo

#print axioms FriedlandRaisedTwo.all_counts_two
#print axioms FriedlandRaisedTwo.price_eq
#print axioms FriedlandRaisedTwo.coordinates
#print axioms FriedlandRaisedTwo.partial_balance
#print axioms FriedlandRaisedTwo.partial_budget
#print axioms FriedlandRaisedTwo.shift_two
#print axioms FriedlandRaisedTwo.initial_height
#print axioms FriedlandRaisedTwo.predecessor
#print axioms FriedlandRaisedTwo.second_tally
