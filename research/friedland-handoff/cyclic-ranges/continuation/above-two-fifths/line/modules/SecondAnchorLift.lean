import RaisedPositiveDonors
import RaisedAnchorLift
import Batteries.Tactic.OpenPrivate

/-! Generic source lists from the original and first-raised lines for targets two slices above. -/

namespace FriedlandSecondAnchors

open Arxiv.«0805.3777» FriedlandPeriodCore CriticalAugmented CriticalFourGap
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted affine)
open FriedlandCompleteLine (closedRank)
open FriedlandRaisedDonors (CrossFits cross_of_fits)
open private FriedlandPeriod120.Balanced FriedlandPeriod120.price_exact FriedlandPeriod120.rise_eq from FriedlandTwoFifthsPropagation
open private FriedlandAnchorTable.cross_advance FriedlandAnchorTable.price_adv FriedlandAnchorTable.raised_adv FriedlandAnchorTable.third_adv from RaisedAnchorLift
open private FriedlandMultiway.extend from FriedlandMultiway

/-- The rounded-affine count at the second raised coordinate. -/
abbrev second (b : ℕ) :=
  9*b-b/24 + if 48*(b%24)<25*(10-(43*(b+8))%5) then 1 else 0

set_option maxRecDepth 22000 in
set_option maxHeartbeats 3600000 in
private theorem arithmetic_cells : ∀ i : Fin 120, FriedlandPeriod120.Balanced i.val
    (FriedlandPeriod120.rise i.val+2) (second i.val) := by decide +kernel

private theorem arithmetic (m s : ℕ) (early : 2 ≤ m) (small : s<120) :
    predicted (120*m+s) 2=1075*m+second s := by
  have result:=FriedlandPeriod120.price_exact m s (FriedlandPeriod120.rise s+2) (second s)
    early (arithmetic_cells ⟨s,small⟩)
  unfold predicted
  rw [FriedlandPeriod120.rise_eq m s]
  simpa only [Nat.add_assoc] using result

private theorem shift (b t : ℕ) : second (b+120*t)=second b+1075*t := by
  unfold second
  rw [show (b+120*t)%24=b%24 by omega,show 43*(b+120*t+8)%5=43*(b+8)%5 by omega]
  split_ifs <;> omega

private theorem prefix_cells : ∀ i : Fin 42, predicted (198+i.val) 2=second (198+i.val) := by decide +kernel

/-- The second layer starts in the critical range at b=198. -/
theorem exact_second (b : ℕ) (critical : 198 ≤ b) : predicted b 2=second b := by
  by_cases begin : b<240
  · have line:=prefix_cells ⟨b-198,by omega⟩
    rwa [show 198+(b-198)=b by omega] at line
  let m:=b/120;let s:=b%120
  have size : s<120 := Nat.mod_lt _ (by decide)
  have base : 120*m+s=b := Nat.div_add_mod _ _
  rw [←base,arithmetic m s (by dsimp only [m];omega) size,Nat.add_comm (120*m) s,shift]
  omega

private theorem second_adv (b t : ℕ) (critical : 198 ≤ b) :
    predicted (b+120*t) 2=second b+1075*t := by rw [exact_second _ (by omega),shift]

/-- Physical source width, speed in periods, and source layer (0 or 1). -/
abbrev Seed := ℕ × ℕ × ℕ
abbrev sourceRank (b layer : ℕ) := if layer=0 then closedRank b else affine b
abbrev At1 (b : ℕ) := IsGenericRank [10,b,third b+1] (predicted b 1)

abbrev Usable (B P : ℕ) (x : Seed) : Prop :=
  let i:=x.1
  let d:=x.2.1
  let tag:=x.2.2
  let c:=third i+tag
  let r:=sourceRank i tag
  let C:=third B+2
  let R:=second B
  let f:=9*i-r
  let u:=i-24*f
  let k:=(R-r)-(C-c)
  let v:=(C-c)-24*k
  240 ≤ i ∧ tag≤1 ∧ d≤P ∧ c≤C ∧ r≤R ∧ 0<u ∧ u≤f ∧ 0<v ∧
    i=24*f+u ∧ r=215*f+9*u ∧ C-c=24*k+v ∧ R-r=25*k+v ∧
    v*(f+u-1)≤u*k ∧ 5*d*v≤43*(P-d)*u

abbrev SeedOK (B P : ℕ) (xs : List Seed) : Prop :=
  240≤B ∧ (xs.map Prod.fst).sum=B ∧ (xs.map (fun x=>x.2.1)).sum=P ∧
    (xs.map (fun x=>sourceRank x.1 x.2.2)).sum=second B ∧
    xs.all (fun x=>decide (Usable B P x))=true

private abbrev advance (t : ℕ) (x : Seed) := x.1+120*x.2.1*t
private abbrev marksAt (t : ℕ) (x : Seed) := sourceRank (advance t x) x.2.2

private lemma rank_advance (i layer t : ℕ) (critical : 240 ≤ i) :
    sourceRank (i+120*t) layer=sourceRank i layer+1075*t := by
  unfold sourceRank
  by_cases zero : layer=0
  · simp only [if_pos zero]
    rw [←FriedlandCompleteLine.count_eq _ (by omega : 193 ≤ i+120*t)]
    exact FriedlandAnchorTable.price_adv _ (by omega) _
  · simp only [if_neg zero]
    rw [←FriedlandRaised.critical_count _ (by omega : 195 ≤ i+120*t)]
    exact FriedlandAnchorTable.raised_adv _ (by omega) _

private lemma local_cross (B P t : ℕ) (large : 240≤B) (x : Seed) (ready : Usable B P x) :
    CrossFits (advance t x) (third (advance t x)+x.2.2) (marksAt t x)
      (third (B+120*P*t)+2) (predicted (B+120*P*t) 2) := by
  obtain ⟨start,_,dp,cC,rR,up,uf,vp,width,count,opw,opcount,credit,slope⟩:=ready
  have paid:=FriedlandAnchorTable.cross_advance dp cC rR up uf vp width count opw opcount credit slope t
  unfold marksAt advance
  rw [show x.1+120*x.2.1*t=x.1+120*(x.2.1*t) by ring,
      show B+120*P*t=B+120*(P*t) by ring,FriedlandAnchorTable.third_adv,
      rank_advance _ _ _ start,FriedlandAnchorTable.third_adv,second_adv _ _ (by omega)]
  simpa only [Nat.mul_assoc,Nat.add_right_comm (third B),Nat.add_right_comm (third x.1),Nat.add_assoc] using paid

private lemma sum_width (xs : List Seed) (t : ℕ) :
    (xs.map (advance t)).sum=(xs.map Prod.fst).sum+120*(xs.map (fun x=>x.2.1)).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,advance];ring

private lemma sum_marks (xs : List Seed) (t : ℕ) (crit : ∀ x∈xs, 240 ≤ x.1) :
    (xs.map (marksAt t)).sum=(xs.map (fun x=>sourceRank x.1 x.2.2)).sum+1075*(xs.map (fun x=>x.2.1)).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one:=crit x (by simp)
    have rest:=ih (fun y mem => crit y (by simp [mem]))
    simp only [List.map_cons,List.sum_cons,rest,marksAt,advance]
    rw [show x.1+120*x.2.1*t=x.1+120*(x.2.1*t) by ring,rank_advance _ _ _ one]
    ring

/-- Join an arbitrary list of possibly tagged geometries without identifying
different sources solely because their middle dimensions happen to agree. -/
private theorem join {C R : ℕ} (xs : List Seed) (w r : Seed→ℕ)
    (paid : (xs.map r).sum≤R) (each : ∀ x∈xs, Aug 10 (w x) C (r x) 0 (R-r x) 0) :
    Aug 10 (xs.map w).sum C (xs.map r).sum 0 (R-(xs.map r).sum) 0 := by
  induction xs with
  | nil => simpa only [List.map_nil,List.sum_nil,Nat.sub_zero] using empty_middle 10 C 0 0 R 0
  | cons x rest ih =>
    simp only [List.map_cons,List.sum_cons] at paid ⊢
    have head:=each x (by simp)
    have tail:=ih (by omega) (fun i mem=>each i (List.mem_cons_of_mem _ mem))
    let spare:=R-(r x+(rest.map r).sum)
    have front : spare+(rest.map r).sum=R-r x := by dsimp only [spare];omega
    have back : spare+r x=R-(rest.map r).sum := by dsimp only [spare];omega
    rw [←front] at head;rw [←back] at tail
    exact split_second (r₁:=r x) (r₂:=(rest.map r).sum) (α₁:=0) (α₂:=0) (β:=spare) (γ₁:=0) (γ₂:=0) head tail

/-- A finite seed gives a whole affine progression. Only sources actually
tagged as raised invoke a rank at T+1. -/
theorem of_seed (B P t : ℕ) (xs : List Seed) (record : SeedOK B P xs)
    (raised : ∀ x∈xs, x.2.2=1 → At1 (advance t x)) :
    IsGenericRank [10,B+120*P*t,third (B+120*P*t)+2] (predicted (B+120*P*t) 2) := by
  obtain ⟨large,width,speeds,priceSum,table⟩:=record
  have each (x : Seed) (mem : x∈xs) : Usable B P x := of_decide_eq_true ((List.all_eq_true.mp table) x mem)
  let W:=B+120*P*t
  let C:=third W+2
  let R:=predicted W 2
  have totalW : (xs.map (advance t)).sum=W := by rw [sum_width,width,speeds]
  have totalR : (xs.map (marksAt t)).sum=R := by
    rw [sum_marks _ _ (fun x h=>(each x h).1),priceSum,speeds]
    dsimp only [R,W]
    rw [show B+120*P*t=B+120*(P*t) by ring,second_adv _ _ (by omega)]
    ring
  have span:=join xs (advance t) (marksAt t) totalR.le (by
    intro x mem
    obtain ⟨initial,layers,_,cC,_,_,_,_,_,_,_,_,_,_⟩:=each x mem
    have iLarge : 240≤advance t x := initial.trans (Nat.le_add_right _ _)
    have valid : IsGenericRank [10,advance t x,third (advance t x)+x.2.2] (marksAt t x) := by
      by_cases onOld : x.2.2=0
      · simp only [marksAt,sourceRank,onOld,if_pos,Nat.add_zero]
        exact FriedlandCompleteLine.explicit_rank _ (by omega)
      · have tag : x.2.2=1 := by omega
        have high:=raised x mem tag
        unfold At1 at high
        rw [FriedlandRaised.critical_count _ (by omega)] at high
        simpa only [marksAt,sourceRank,tag,if_neg (by decide : (1:ℕ)≠0)] using high
    have one:=zero_iff_spans.mpr (FriedlandSeventyConverse.CriticalHigher.GenericTangent.of_generic valid)
    have cut : third (advance t x)+x.2.2≤C := by
      dsimp only [C,W,advance]
      have faster:=Nat.mul_le_mul_right t (each x mem).2.2.1
      rw [show x.1+120*x.2.1*t=x.1+120*(x.2.1*t) by ring,
        show B+120*P*t=B+120*(P*t) by ring,FriedlandAnchorTable.third_adv,FriedlandAnchorTable.third_adv]
      omega
    exact FriedlandMultiway.extend cut one (cross_of_fits (local_cross B P t large x (each x mem))))
  rw [totalW,totalR,Nat.sub_self] at span
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega)
    (by unfold third;omega) rfl (zero_iff_spans.mp span)

end FriedlandSecondAnchors

#print axioms FriedlandSecondAnchors.exact_second
#print axioms FriedlandSecondAnchors.of_seed
