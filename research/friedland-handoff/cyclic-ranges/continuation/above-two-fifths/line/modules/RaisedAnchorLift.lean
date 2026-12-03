import RaisedPositiveDonors

/-! Exact period arithmetic for finite lists of positive-mass source anchors. -/

namespace FriedlandAnchorTable

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted affine)
open FriedlandCompleteLine (closedRank)
open FriedlandRaisedDonors (CrossFits rank_from_list)

abbrev Seed := ℕ × ℕ

/-- A source width at one phase and its speed in 120-periods. Capacity is
checked at this phase and at the level of the two linear slopes. -/
abbrev Usable (B P : ℕ) (x : Seed) : Prop :=
  let i:=x.1
  let d:=x.2
  let c:=third i
  let r:=closedRank i
  let C:=third B+1
  let R:=affine B
  let f:=9*i-r
  let u:=i-24*f
  let k:=(R-r)-(C-c)
  let v:=(C-c)-24*k
  193 ≤ i ∧ d ≤ P ∧ c ≤ C ∧ r ≤ R ∧ 0<u ∧ u ≤ f ∧ 0<v ∧
    i=24*f+u ∧ r=215*f+9*u ∧ C-c=24*k+v ∧ R-r=25*k+v ∧
    v*(f+u-1) ≤ u*k ∧ 5*d*v ≤ 43*(P-d)*u

abbrev SeedOK (B P : ℕ) (xs : List Seed) : Prop :=
  195 ≤ B ∧ (xs.map Prod.fst).sum=B ∧ (xs.map Prod.snd).sum=P ∧
    (xs.map (fun x=>closedRank x.1)).sum=affine B ∧
    xs.all (fun x=>decide (Usable B P x))=true

private theorem third_adv (b t : ℕ) : third (b+120*t)=third b+1032*t := by
  unfold third
  rw [show 43*(b+120*t+8)=5*(1032*t)+43*(b+8) by ring,Nat.mul_add_div (by decide : 0<5)]
  omega

private theorem price_adv (b : ℕ) (hb : 193 ≤ b) (t : ℕ) :
    price (b+120*t)=closedRank b+1075*t := by
  induction t with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using FriedlandCompleteLine.count_eq b hb
  | succ t ih =>
    rw [show b+120*(t+1)=(b+120*t)+120 by ring,FriedlandCompleteLine.count_period _ (by omega),ih]
    ring

private theorem raised_adv (b : ℕ) (hb : 195 ≤ b) (t : ℕ) :
    predicted (b+120*t) 1=affine b+1075*t := by
  induction t with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using FriedlandRaised.critical_count b hb
  | succ t ih =>
    rw [show b+120*(t+1)=(b+120*t)+120 by ring,FriedlandRaised.period _ (by omega),ih]
    ring

private theorem cross_advance {i c r C R P d f u k v : ℕ} (dp : d ≤ P)
    (cC : c ≤ C) (rR : r ≤ R) (up : 0<u) (uf : u ≤ f) (vp : 0<v)
    (width : i=24*f+u) (count : r=215*f+9*u) (opw : C-c=24*k+v) (opcount : R-r=25*k+v)
    (seed : v*(f+u-1) ≤ u*k) (slope : 5*d*v ≤ 43*(P-d)*u) (q : ℕ) :
    CrossFits (i+120*d*q) (c+1032*d*q) (r+1075*d*q) (C+1032*P*q) (R+1075*P*q) := by
  have split := Nat.sub_add_cancel dp
  have grow (j : ℕ) : j*P*q=j*(P-d)*q+j*d*q := by
    calc j*P*q = j*((P-d)+d)*q := by rw [split]
         _ = _ := by ring
  have hC : (C+1032*P*q)-(c+1032*d*q)=(C-c)+1032*(P-d)*q := by rw [grow 1032];omega
  have hR : (R+1075*P*q)-(r+1075*d*q)=(R-r)+1075*(P-d)*q := by rw [grow 1075];omega
  let F:=f+5*d*q
  let K:=k+43*(P-d)*q
  have credit : v*(F+u-1) ≤ u*K := calc
    v*(F+u-1) = v*((f+u-1)+5*d*q) := by dsimp only [F];congr 1;omega
    _ = v*(f+u-1)+(5*d*v)*q := by ring
    _ ≤ u*k+(43*(P-d)*u)*q := Nat.add_le_add seed (Nat.mul_le_mul_right q slope)
    _ = u*K := by dsimp only [K];ring
  have roof : u*(F ⌈/⌉ u) ≤ F+u-1 := (Nat.mul_comm u _).trans_le (Nat.div_mul_le_self _ _)
  have budget : v*(F ⌈/⌉ u) ≤ K := by
    apply Nat.le_of_mul_le_mul_left (c:=u) _ up
    calc u*(v*(F ⌈/⌉ u)) = v*(u*(F ⌈/⌉ u)) := by ring
         _ ≤ _ := (Nat.mul_le_mul_left v roof).trans credit
  refine ⟨F,u,K,v,up,(uf.trans (Nat.le_add_right _ _)),vp,budget,?_,?_,?_,?_⟩
  · dsimp only [F];rw [width];ring
  · dsimp only [F];rw [count];ring
  · dsimp only [K];rw [hC,opw];ring
  · dsimp only [K];rw [hR,opcount];ring

private def advance (t : ℕ) (x : Seed) := x.1+120*x.2*t

private theorem local_cross (B P t : ℕ) (critical : 195 ≤ B) (x : Seed) (data : Usable B P x) :
    193 ≤ advance t x ∧ CrossFits (advance t x) (third (advance t x)) (price (advance t x))
      (third (B+120*P*t)+1) (predicted (B+120*P*t) 1) := by
  obtain ⟨initial,dp,cC,rR,up,uf,vp,width,count,opw,opcount,credit,slope⟩ := data
  have geometry:=cross_advance dp cC rR up uf vp width count opw opcount credit slope t
  unfold advance
  refine ⟨initial.trans (Nat.le_add_right _ _),?_⟩
  rw [show x.1+120*x.2*t=x.1+120*(x.2*t) by ring,
    show B+120*P*t=B+120*(P*t) by ring,
    third_adv,price_adv _ initial,third_adv,raised_adv _ critical]
  simpa only [Nat.mul_assoc, Nat.add_right_comm (third B),Nat.add_assoc] using geometry

private theorem sum_adv (xs : List Seed) (t : ℕ) :
    (xs.map (advance t)).sum=(xs.map Prod.fst).sum+120*(xs.map Prod.snd).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,advance]
    ring

private theorem price_sum (xs : List Seed) (t : ℕ) (crit : ∀ x∈xs, 193 ≤ x.1) :
    ((xs.map (advance t)).map price).sum=
      (xs.map (fun x=>closedRank x.1)).sum+1075*(xs.map Prod.snd).sum*t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have initial:=crit x (by simp)
    have rest:=ih (fun y hy=>crit y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,rest,advance]
    rw [show x.1+120*x.2*t=x.1+120*(x.2*t) by ring,price_adv _ initial]
    ring

/-- A checked finite list gives an infinite progression of actual generic ranks. -/
theorem of_seed (B P t : ℕ) (xs : List Seed) (good : SeedOK B P xs) :
    IsGenericRank [10,B+120*P*t,third (B+120*P*t)+1] (predicted (B+120*P*t) 1) := by
  obtain ⟨bc,width,speed,priceSum,ok⟩ := good
  have each (x : Seed) (mem : x∈xs) : Usable B P x := of_decide_eq_true ((List.all_eq_true.mp ok) x mem)
  apply rank_from_list _ (xs.map (advance t)) (by omega)
  · rw [sum_adv,width,speed]
  · rw [price_sum _ _ (fun x hx=>(each x hx).1),priceSum,speed]
    rw [show B+120*P*t=B+120*(P*t) by ring,raised_adv _ bc]
    ring
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact local_cross B P t bc x (each x hx)

end FriedlandAnchorTable

#print axioms FriedlandAnchorTable.of_seed
