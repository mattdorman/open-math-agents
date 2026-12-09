import FourthResidualGeometry
import RaisedBandFraction
import Batteries.Tactic.OpenPrivate

/-! The three residual packets whose two-period right block is below
its dimension bound on the fourth parallel. -/

namespace FriedlandFourthFraction

open FriedlandRaisedResidual (Partial Start B Z)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq
  from FriedlandTwoFifthsPropagation

private abbrev U (t : ℕ) := 3*t+2
private abbrev S (e : ℕ) := 121+e
private abbrev H (t : ℕ) := 5*t+3
private abbrev K (e : ℕ) := 198+e
private abbrev J (e t : ℕ) := 24*U t+S e
private abbrev M (e t : ℕ) := 25*U t+S e

/-- Assign the short tail the least width that pays for a fully pure row.
Divide the other widths as evenly as possible and put excess points on
one row of the smaller width. -/
private def plan (e t : ℕ) : List Row :=
  let b:=B (K e) (H t)
  let u:=U t
  let j:=J e t
  let m:=M e t
  let n:=(H t+8)/8
  let f:=(H t+8)%8
  let tail:=(f*j+u-1)/u
  let w:=(b-tail)/n
  let extra:=(b-tail)%n
  let low:=j-u*w/8
  let high:=j-u*(w+1)/8
  let cost:=(n-extra)*low+extra*high
  [⟨1,w,8,low+(m-cost)⟩, ⟨n-extra-1,w,8,low⟩,
   ⟨extra,w+1,8,high⟩, ⟨1,tail,f,0⟩]

private def PlanFits (e t : ℕ) : Prop :=
  ((plan e t).all (fun x=>decide (x.Ready (J e t) (U t))))=true ∧
  total (plan e t)=⟨B (K e) (H t), Z (K e) (H t), M e t⟩

private instance (e t : ℕ) : Decidable (PlanFits e t) := by unfold PlanFits;infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem finite_table : ∀ e : Fin 3, ∀ t : Fin 400, 0 < t.val → PlanFits e.val t.val := by decide

private theorem finite_case (e t : ℕ) (ok : PlanFits e t) : Partial (K e) (H t) (J e t) (M e t) := by
  obtain ⟨rows,totalEq⟩:=ok
  rw [List.all_eq_true] at rows
  have money : J e t+U t=M e t := by unfold J M;omega
  have made:=(build (plan e t) (J e t) (U t) (fun x hx=>of_decide_eq_true (rows x hx))
    (by rw [totalEq,money])).1
  rw [totalEq,money] at made
  simpa only [Witness,Nat.sub_self] using made

private def TailFits (k s h u : ℕ) : Prop :=
  let m:=25*u+s
  let l:=m/s
  let a:=m%s
  let f:=h-8*l
  8*l ≤ h ∧ 8*(s-a) ≤ u ∧ f ≤ (k-1)*(u/s)

set_option maxHeartbeats 800000 in
private theorem tail_budget (e t : ℕ) (range : e<3) (large : 400 ≤ t) :
    TailFits (6+e) (S e) (H t) (U t) := by
  interval_cases e <;> unfold TailFits S H U <;> dsimp only <;> omega

private theorem large_case (e t : ℕ) (range : e<3) (large : 400 ≤ t) :
    Partial (K e) (H t) (J e t) (M e t) := by
  let k:=6+e
  let s:=S e
  let u:=U t
  let h:=H t
  let l:=(25*u+s)/s
  let a:=(25*u+s)%s
  let f:=h-8*l
  have sp : 0<s := by dsimp only [s,S];omega
  have kp : 1<k := by dsimp only [k];omega
  obtain ⟨height,first,last⟩:=tail_budget e t range large
  change 8*l ≤ h at height
  change 8*(s-a) ≤ u at first
  change f ≤ (k-1)*(u/s) at last
  have smallA : a<s := Nat.mod_lt _ sp
  have accounting : l*s+a=25*u+s := Nat.div_add_mod' _ _
  have ceil : (f ⌈/⌉ (k-1)) ≤ u/s := (ceilDiv_le_iff_le_mul (by omega : 0<k-1)).2 last
  have spent:=Nat.mul_le_mul_left s ceil
  have rest:=Nat.div_add_mod u s
  have built:=cofinite_grid k s h u l a f kp sp (by dsimp only [s,S];omega)
    smallA.le (by dsimp only [f];omega) accounting first (by omega)
  simpa only [k,show 192+(6+e)=K e by dsimp only [K];omega] using built

private theorem seed_zero (e : ℕ) (range : e<3) :
    Start (K e) (H 0) (J e 0) (M e 0) := by interval_cases e <;> decide

/-- Every missing phase, beginning at b=270,271,272 and advancing by 120,
has its actual complex residual packet. -/
theorem packet (e t : ℕ) (range : e<3) :
    Partial (198+e) (5*t+3) (72*t+169+e) (75*t+171+e) := by
  have actual : Partial (K e) (H t) (J e t) (M e t) := by
    by_cases zero : t=0
    · subst t; exact FriedlandRaisedResidual.seed _ _ _ _ (seed_zero e range)
    by_cases finite : t<400
    · exact finite_case e t (finite_table ⟨e,range⟩ ⟨t,finite⟩ (show 0<t by omega))
    · exact large_case e t range (by omega)
  simpa only [J,M,show 24*U t+S e=72*t+169+e by dsimp only [U,S];omega,
    show 25*U t+S e=75*t+171+e by dsimp only [U,S];omega] using actual

private theorem balances (e : ℕ) (range : e<3) :
    FriedlandPeriod120.Balanced (30+e) (FriedlandPeriod120.rise (30+e)+3) (269+9*e) := by
  interval_cases e <;> decide

private theorem charge (e t : ℕ) (range : e<3) :
    FriedlandRaisedTwo.R (120*t+270+e) 3=1075*t+2419+9*e := by
  have made:=FriedlandPeriod120.price_exact (t+2) (30+e)
    (FriedlandPeriod120.rise (30+e)+3) (269+9*e) (by omega) (balances e range)
  have width : 120*(t+2)+(30+e)=120*t+270+e := by omega
  rw [←width]
  unfold FriedlandRaisedTwo.R FriedlandRaised.predicted
  rw [FriedlandPeriod120.rise_eq]
  simpa only [Nat.add_assoc,show 1075*(t+2)+(269+9*e)=1075*t+2419+9*e by omega] using made

/-- The packet in the standard physical coordinates of the raised band. -/
theorem exceptional (b : ℕ) (large : 200 ≤ b) (phase : 30 ≤ b%120 ∧ b%120 ≤ 32) :
    FriedlandRaisedBand.PartialAt b 3 := by
  let e:=b%120-30
  let t:=b/120-2
  have qr:=Nat.div_add_mod b 120
  have er : e<3 := by dsimp only [e];omega
  have width : b=120*t+270+e := by dsimp only [t,e];omega
  have r:=charge e t er
  rw [←width] at r
  have h : FriedlandRaisedTwo.H b 3=5*t+3 := by unfold FriedlandRaisedTwo.H;rw [r];omega
  have k : FriedlandRaisedTwo.K b 3=198+e := by unfold FriedlandRaisedTwo.K;rw [h];omega
  have depth : FriedlandRaisedTwo.J b 3=72*t+169+e := by
    unfold FriedlandRaisedTwo.J FriedlandRaisedTwo.C FriedlandRaisedTwo.S FriedlandTwoFifths.third
    omega
  have points : FriedlandRaisedTwo.M b 3=75*t+171+e := by
    unfold FriedlandRaisedTwo.M FriedlandRaisedTwo.D;rw [r];omega
  unfold FriedlandRaisedBand.PartialAt
  rw [h,k,depth,points]
  exact packet e t er

end FriedlandFourthFraction

#print axioms FriedlandFourthFraction.packet
#print axioms FriedlandFourthFraction.exceptional
