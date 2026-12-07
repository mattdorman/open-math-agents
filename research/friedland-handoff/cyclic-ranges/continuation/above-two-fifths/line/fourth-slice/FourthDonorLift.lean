import FriedlandThreeSliceBand
import SecondSelectorCore

/-! Positive donor rectangles for ranks three slices above the two-fifths boundary. -/

namespace FriedlandFourthDonors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted)
open FriedlandSecondAnchors (Seed Plan localSeed)
open FriedlandRaisedDonors (CrossFits cross_of_fits)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq
  from FriedlandTwoFifthsPropagation
open private FriedlandAnchorTable.cross_advance FriedlandAnchorTable.price_adv
  FriedlandAnchorTable.raised_adv FriedlandAnchorTable.third_adv from RaisedAnchorLift
open private FriedlandSecondAnchors.advance FriedlandSecondAnchors.sum_width
  FriedlandSecondAnchors.second_adv FriedlandSecondAnchors.join from SecondAnchorLift
open private FriedlandMultiway.extend from FriedlandMultiway

private abbrev cost₃ (b : ℕ) :=
  9*b-b/24 + if 48*(b%24)<25*(15-(43*(b+8))%5) then 1 else 0

set_option maxRecDepth 22000 in
set_option maxHeartbeats 3600000 in
private theorem balances : ∀ i : Fin 120, FriedlandPeriod120.Balanced i.val
    (FriedlandPeriod120.rise i.val+3) (cost₃ i.val) := by decide +kernel

private theorem periodic_price (m s : ℕ) (early : 2 ≤ m) (small : s<120) :
    predicted (120*m+s) 3=1075*m+cost₃ s := by
  have priceLaw:=FriedlandPeriod120.price_exact m s (FriedlandPeriod120.rise s+3) (cost₃ s)
    early (balances ⟨s,small⟩)
  unfold predicted
  rw [FriedlandPeriod120.rise_eq m s]
  simpa only [Nat.add_assoc] using priceLaw

private theorem target_step (b t : ℕ) (large : 240 ≤ b) :
    predicted (b+120*t) 3=predicted b 3+1075*t := by
  let m:=b/120
  let s:=b%120
  have small : s<120 := Nat.mod_lt b (by decide)
  have decomp : 120*m+s=b := Nat.div_add_mod b 120
  have initial:=periodic_price m s (by dsimp only [m];omega) small
  have step:=periodic_price (m+t) s (by dsimp only [m];omega) small
  rw [decomp] at initial
  rw [show 120*(m+t)+s=b+120*t by omega] at step
  omega

private theorem source_step (b l t : ℕ) (large : 240 ≤ b) (level : l ≤ 2) :
    predicted (b+120*t) l=predicted b l+1075*t := by
  rcases (show l=0 ∨ l=1 ∨ l=2 by omega) with h|h|h <;> subst l
  · change price (b+120*t)=price b+1075*t
    rw [FriedlandAnchorTable.price_adv _ (by omega),FriedlandCompleteLine.count_eq _ (by omega)]
  · rw [FriedlandAnchorTable.raised_adv _ (by omega),FriedlandRaised.critical_count _ (by omega)]
  · rw [FriedlandSecondAnchors.second_adv _ _ (by omega),FriedlandSecondAnchors.exact_second _ (by omega)]

abbrev Usable (B P : ℕ) (x : Seed) : Prop :=
  let i:=x.1
  let d:=x.2.1
  let tag:=x.2.2
  let c:=third i+tag
  let r:=predicted i tag
  let C:=third B+3
  let R:=predicted B 3
  let f:=9*i-r
  let u:=i-24*f
  let k:=(R-r)-(C-c)
  let v:=(C-c)-24*k
  240 ≤ i ∧ tag ≤ 2 ∧ d ≤ P ∧ c ≤ C ∧ r ≤ R ∧ 0<u ∧ u ≤ f ∧ 0<v ∧
    i=24*f+u ∧ r=215*f+9*u ∧ C-c=24*k+v ∧ R-r=25*k+v ∧
    v*(f+u-1) ≤ u*k ∧ 5*d*v ≤ 43*(P-d)*u

abbrev SeedOK (B P : ℕ) (xs : List Seed) : Prop :=
  240 ≤ B ∧ (xs.map Prod.fst).sum=B ∧ (xs.map (fun x=>x.2.1)).sum=P ∧
    (xs.map (fun x=>predicted x.1 x.2.2)).sum=predicted B 3 ∧
    xs.all (fun x=>decide (Usable B P x))=true

private abbrev marks (t : ℕ) (x : Seed) := predicted (FriedlandSecondAnchors.advance t x) x.2.2

private lemma cross (B P t : ℕ) (large : 240 ≤ B) (x : Seed) (ready : Usable B P x) :
    CrossFits (FriedlandSecondAnchors.advance t x) (third (FriedlandSecondAnchors.advance t x)+x.2.2)
      (marks t x) (third (B+120*P*t)+3) (predicted (B+120*P*t) 3) := by
  obtain ⟨start,layers,dp,cC,rR,up,uf,vp,width,count,opw,opcount,credit,slope⟩:=ready
  have paid:=FriedlandAnchorTable.cross_advance dp cC rR up uf vp width count opw opcount credit slope t
  unfold marks FriedlandSecondAnchors.advance
  rw [show x.1+120*x.2.1*t=x.1+120*(x.2.1*t) by ring,
    show B+120*P*t=B+120*(P*t) by ring,FriedlandAnchorTable.third_adv,
    source_step _ _ _ start layers,FriedlandAnchorTable.third_adv,target_step _ _ large]
  simpa only [Nat.mul_assoc,Nat.add_right_comm (third B),Nat.add_right_comm (third x.1),Nat.add_assoc] using paid

private lemma sum_marks (xs : List Seed) (t : ℕ) (live : ∀ x∈xs, 240 ≤ x.1 ∧ x.2.2 ≤ 2) :
    (xs.map (marks t)).sum=(xs.map (fun x=>predicted x.1 x.2.2)).sum+1075*(xs.map (fun x=>x.2.1)).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one:=live x (by simp)
    have rest:=ih (fun y mem=>live y (by simp [mem]))
    simp only [List.map_cons,List.sum_cons,rest,marks,FriedlandSecondAnchors.advance]
    rw [show x.1+120*x.2.1*t=x.1+120*(x.2.1*t) by ring,source_step _ _ _ one.1 one.2]
    ring

/-- Grow each certified donor at its assigned speed, then take the middle-axis direct sum. -/
theorem of_seed (B P t : ℕ) (xs : List Seed) (record : SeedOK B P xs) :
    IsGenericRank [10,B+120*P*t,third (B+120*P*t)+3] (predicted (B+120*P*t) 3) := by
  obtain ⟨large,width,speeds,priceSum,table⟩:=record
  have each (x : Seed) (mem : x∈xs) : Usable B P x := of_decide_eq_true ((List.all_eq_true.mp table) x mem)
  let W:=B+120*P*t
  let C:=third W+3
  let R:=predicted W 3
  have totalW : (xs.map (FriedlandSecondAnchors.advance t)).sum=W := by
    rw [FriedlandSecondAnchors.sum_width,width,speeds]
  have totalR : (xs.map (marks t)).sum=R := by
    rw [sum_marks _ _ (fun x mem=>⟨(each x mem).1,(each x mem).2.1⟩),priceSum,speeds]
    dsimp only [R,W]
    rw [show B+120*P*t=B+120*(P*t) by ring,target_step _ _ large]
    ring
  have span:=FriedlandSecondAnchors.join xs (FriedlandSecondAnchors.advance t) (marks t) totalR.le (by
    intro x mem
    obtain ⟨initial,layers,dp,cC,_,_,_,_,_,_,_,_,_,_⟩:=each x mem
    have wide : 240 ≤ FriedlandSecondAnchors.advance t x := initial.trans (Nat.le_add_right _ _)
    have valid : IsGenericRank [10,FriedlandSecondAnchors.advance t x,
        third (FriedlandSecondAnchors.advance t x)+x.2.2] (marks t x) :=
      FriedlandThreeSliceBand.band _ _ (by omega) (by omega) (by omega)
        ((FriedlandRaised.critical_iff _ _ (by omega)).2 (by omega))
    have donor:=zero_iff_spans.mpr (FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic valid)
    have cut : third (FriedlandSecondAnchors.advance t x)+x.2.2 ≤ C := by
      dsimp only [C,W,FriedlandSecondAnchors.advance]
      have speed:=Nat.mul_le_mul_right t dp
      rw [show x.1+120*x.2.1*t=x.1+120*(x.2.1*t) by ring,
        show B+120*P*t=B+120*(P*t) by ring,FriedlandAnchorTable.third_adv,FriedlandAnchorTable.third_adv]
      omega
    exact FriedlandMultiway.extend cut donor (cross_of_fits (cross B P t large x (each x mem))))
  rw [totalW,totalR,Nat.sub_self] at span
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by unfold third;omega) rfl (zero_iff_spans.mp span)

/-- Check every phase in a rational speed allocation and cover its full residue class. -/
theorem of_plan (p : Plan) (b s : ℕ) (phase : b%120=s) (alive : 0<p.period)
    (large : p.threshold ≤ b/120)
    (cells : ∀ e : Fin p.period, SeedOK (120*(p.threshold+e.val)+s) p.period (localSeed p s e.val)) :
    IsGenericRank [10,b,third b+3] (predicted b 3) := by
  let m:=b/120
  let e:=(m-p.threshold)%p.period
  let t:=(m-p.threshold)/p.period
  have es : e<p.period := Nat.mod_lt _ alive
  have equation:=Nat.div_add_mod (m-p.threshold) p.period
  change p.period*t+e=m-p.threshold at equation
  have back:=Nat.div_add_mod b 120
  change 120*m+b%120=b at back
  have ready:=of_seed (120*(p.threshold+e)+s) p.period t (localSeed p s e) (cells ⟨e,es⟩)
  have reg : 120*(p.threshold+e)+s+120*p.period*t=b := by rw [Nat.mul_assoc];dsimp only [m] at *;omega
  rwa [reg] at ready

end FriedlandFourthDonors

#print axioms FriedlandFourthDonors.of_seed
#print axioms FriedlandFourthDonors.of_plan
