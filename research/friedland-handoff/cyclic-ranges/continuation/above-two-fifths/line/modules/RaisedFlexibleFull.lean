import RaisedCapGrid
import FriedlandRaisedAllFull
import Batteries.Tactic.OpenPrivate

/-! A common finite-height selector for all six intercepts above the integral stride. -/

namespace FriedlandFinitePacking

open FriedlandPeriodCore.CriticalAugmented FriedlandPeriodCore.CriticalFourGap
open FriedlandRaisedFull (Full)
open private copy from RaisedCapPacking
open private FriedlandRaisedFull.scalar from RaisedFiniteFull
open private FriedlandRaisedGrid.square from FriedlandRaisedGrid

abbrev FourCaps : Prop := ∀ j a, Odd j → 1≤a → a≤j → j≤7 → Cap 4 j a
private abbrev Allowed (δ : ℕ) := δ=1 ∨ δ=2 ∨ δ=4
private abbrev Ready (δ f s m : ℕ) := ∃ v, δ*v+8*m=f*s ∧ m≤25*v+s ∧ Piece δ f v s m

private theorem append {δ f s m S M t : ℕ} (base : Ready δ f s m) (unit : 0<t → Ready δ f S M)
    (fit : m+t*M ≤ 215*f+9*δ) : Ready δ f (s+t*S) (m+t*M) := by
  by_cases zero:t=0
  · simpa only [zero,Nat.zero_mul,Nat.add_zero] using base
  obtain ⟨v,eq,paid,old⟩ := base
  obtain ⟨V,eq₂,paid₂,tile⟩ := unit (by omega)
  exact ⟨v+t*V,by nlinarith only [eq, congrArg (t*·) eq₂],
    by nlinarith only [paid, Nat.mul_le_mul_left t paid₂], copy t old tile paid paid₂ fit⟩

private theorem pure (δ f : ℕ) (good : Allowed δ) : Ready δ f δ 0 := by
  have dp : 0<δ := by rcases good with h|h|h <;> omega
  have le : δ≤5 := by rcases good with h|h|h <;> omega
  exact ⟨f,by ring,by omega,by simpa only [Piece,Nat.sub_zero] using FriedlandRaisedGrid.square f δ dp le⟩

private theorem empty (δ f : ℕ) : Ready δ f 0 0 := by
  refine ⟨0,by simp,by omega,?_⟩
  simpa only [Piece,Nat.mul_zero,Nat.zero_add,Nat.sub_zero] using
    swap_last_two (empty_middle 10 (24*f+δ) 0 0 (215*f+9*δ) 0)

private theorem correction {δ m : ℕ} (type : Allowed δ) (low : δ ≤ m) (hi : m < 2*δ) :
    FriedlandRaisedGrid.Cap δ (8/δ) m := by
  rcases type with d | d | d <;> subst δ
  · rw [show m=1 by omega]
    exact FriedlandRaisedGrid.default_cap _ _ (by decide) (by decide)
  · by_cases two:m=2
    · subst m; exact FriedlandRaisedGrid.default_cap _ _ (by decide) (by decide)
    · rw [show m=3 by omega]
      exact FriedlandCorrectionCap.verified
  · unfold FriedlandRaisedGrid.Cap
    change Aug 10 (24*(2*m)) 28 m 0 (29-m) (215*(2*m)-m)
    rw [show 24*(2*m)=48*m by omega,show 215*(2*m)-m=429*m by omega]
    exact FriedlandCorrectionCap.plus_four m low (by omega)

private def One (δ f m : ℕ) : Prop := δ ≤ m ∧ m < 2*δ ∧
  ((f=8 ∧ m=δ) ∨ (8/δ)*m+1≤f)
private instance (δ f m : ℕ) : Decidable (One δ f m) := by unfold One; infer_instance

private theorem small_unit {δ f m : ℕ} (type : Allowed δ) (ok : One δ f m) : Ready δ f δ m := by
  obtain ⟨lo,hi,room⟩:=ok
  have dp : 0<δ := by rcases type with h|h|h <;> omega
  have db : δ≤4 := by rcases type with h|h|h <;> omega
  have scale : δ*(8/δ)=8 := by rcases type with h|h|h <;> subst δ <;> decide
  rcases room with ⟨hf,hm⟩ | wide
  · subst f
    subst m
    refine ⟨0,by ring,by omega,?_⟩
    rcases type with e|e|e <;> subst δ <;>
      exact FriedlandRaisedFull.scalar _ _ (by decide) (by decide)
  let n:=8/δ
  let v:=f-n*m
  change n*m+1 ≤ f at wide
  have back : v+n*m=f := Nat.sub_add_cancel (by omega)
  have rank : δ*v+8*m=f*δ := by
    have e:=congrArg (δ*·) back
    have bar:=congrArg (·*m) scale
    change δ*n*m=8*m at bar
    nlinarith only [e,bar]
  have np : 1≤n := by rcases type with d|d|d <;> dsimp only [n] <;> rw [d] <;> decide
  have cash : m≤215*(n*m) := by have :=Nat.le_mul_of_pos_left m np;omega
  have bound : m ≤ 25*v+δ := by
    have positive : 0 < v := by dsimp only [v];omega
    omega
  exact ⟨v,rank,bound,FriedlandRaisedGrid.special f δ n m dp (by omega)
    (by omega) wide cash (correction type lo hi)⟩

private def Native (δ f N A : ℕ) : Prop :=
  let used:=min N (A/δ)
  let m:=A/used
  let r:=A%used
  r≤used ∧ (0<used-r → One δ f m) ∧ (0<r → One δ f (m+1))
private instance (δ f N A : ℕ) : Decidable (Native δ f N A) := by unfold Native; dsimp only; infer_instance

private theorem native_row {δ f N A : ℕ} (type : Allowed δ) (ok : Native δ f N A)
    (fit : A≤215*f+9*δ) : Ready δ f (δ*N) A := by
  let u:=min N (A/δ)
  let m:=A/u
  let r:=A%u
  obtain ⟨small,one,two⟩:=ok
  change r≤u at small
  change 0 < u-r → One δ f m at one
  change 0 < r → One δ f (m+1) at two
  have ub : u≤N := Nat.min_le_left _ _
  have div : u*m+r=A := Nat.div_add_mod _ _
  have spend : (u-r)*m+r*(m+1)=A := by
    nlinarith only [div,congrArg (·*m) (Nat.sub_add_cancel small)]
  have total : (N-u)*δ+(u-r)*δ+r*δ=δ*N := by
    nlinarith only [congrArg (·*δ) (Nat.sub_add_cancel ub),congrArg (·*δ) (Nat.sub_add_cancel small)]
  have start := append (t:=N-u) (empty δ f) (fun _=>pure δ f type) (by simp)
  have mid := append (t:=u-r) start (fun pos=>small_unit type (one pos)) (by simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add];omega)
  have done := append (t:=r) mid (fun pos=>small_unit type (two pos)) (by simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add];omega)
  simpa only [Nat.zero_add,Nat.mul_zero,total,spend] using done

private def Bonus (δ f N A : ℕ) : Prop :=
  let j:=f-8
  let U:=min N ((A-1)/δ)
  let x:=A-δ*U
  0<j ∧ j≤7 ∧ (δ=1 ∨ j%2=1) ∧ δ*U≤A ∧
    (x/j)*units δ j j+units δ j (x%j)≤U ∧ x≤25*(j*U-(8/δ)*x)
private instance (δ f N A : ℕ) : Decidable (Bonus δ f N A) := by unfold Bonus; dsimp only; infer_instance

private theorem bonus_row {δ f N A : ℕ} (type : Allowed δ) (caps₁ : UnitCaps) (caps₂ : DoubleCaps)
    (caps₄ : FourCaps) (ok : Bonus δ f N A) (fit : A≤215*f+9*δ) : Ready δ f (δ*N) A := by
  let j:=f-8
  let U:=min N ((A-1)/δ)
  let x:=A-δ*U
  obtain ⟨jp,small,phase,room,budget,rowsBound⟩:=ok
  change 0<j at jp
  change j≤7 at small
  change δ=1 ∨ j%2=1 at phase
  change δ*U≤A at room
  change (x/j)*units δ j j+units δ j (x%j) ≤ U at budget
  change x≤25*(j*U-(8/δ)*x) at rowsBound
  have up : U≤N := Nat.min_le_left _ _
  have back : j+8=f := by dsimp only [j] at *; omega
  have marks : δ*U+x=A := Nat.add_sub_of_le room
  have dp : 0<δ := by rcases type with d|d|d <;> omega
  have scale : δ*(8/δ)=8 := by rcases type with d|d|d <;> subst δ <;> decide
  have unit := small_unit (f:=j+8) (m:=δ) type (by
    refine ⟨le_rfl,by omega,Or.inr ?_⟩
    rw [Nat.mul_comm (8/δ) δ,scale];omega)
  obtain ⟨v,one,p1,reg⟩:=unit
  have vj : v=j := by
    apply Nat.eq_of_mul_eq_mul_left dp
    nlinarith only [one]
  rw [vj] at reg
  have templates (a : ℕ) (ap : 1≤a) (aj : a≤j) : Cap δ j a := by
    rcases type with d|d|d <;> subst δ
    · exact caps₁ j a ap aj small
    · exact caps₂ j a (Nat.odd_iff.mpr (by omega)) ap aj small
    · exact caps₄ j a (Nat.odd_iff.mpr (by omega)) ap aj small
  obtain ⟨v,charge,made⟩:=packed_row δ j U x jp scale reg templates budget (by rw [marks,back]; exact fit) small
  have vcount : v+(8/δ)*x=j*U := by
    apply Nat.eq_of_mul_eq_mul_left dp
    nlinarith only [charge,congrArg (·*x) scale]
  have fund : δ*U+x≤25*v+δ*U := by omega
  rw [back,marks] at charge made
  rw [marks] at fund
  have start : Ready δ f (δ*U) A := ⟨v,charge,fund,made⟩
  have done := append (t:=N-U) start (fun _=>pure δ f type) (by simpa only [Nat.mul_zero,Nat.add_zero] using fit)
  have dim : δ*U+(N-U)*δ=δ*N := by nlinarith only [congrArg (δ*·) (Nat.sub_add_cancel up)]
  simpa only [dim,Nat.mul_zero,Nat.add_zero] using done

private def Good (k h δ f : ℕ) : Prop :=
  let u:=k/δ
  let l:=(h+8-u*f)/8
  let A:=25*f+δ-δ*l
  let N:=(200+k)/δ
  Allowed δ ∧ k=u*δ ∧ δ*N=200+k ∧ h+8=8*l+u*f ∧ δ*l+A=25*f+δ ∧
    (Native δ f N A ∨ Bonus δ f N A)
private instance (k h δ f : ℕ) : Decidable (Good k h δ f) := by unfold Good Allowed; dsimp only; infer_instance

private theorem selected_full {k h δ f : ℕ} (tiny : k≤1520) (one : UnitCaps) (two : DoubleCaps)
    (four : FourCaps) (ok : Good k h δ f) : Full (192+k) h := by
  let u:=k/δ
  let l:=(h+8-u*f)/8
  let A:=25*f+δ-δ*l
  let N:=(200+k)/δ
  obtain ⟨type,surplus,units0,link,pay,cases⟩:=ok
  change k=u*δ at surplus
  change δ*N=200+k at units0
  change h+8=8*l+u*f at link
  change δ*l+A=25*f+δ at pay
  have fit : A≤215*f+9*δ := by omega
  have ready : Ready δ f (δ*N) A := cases.elim (fun low=>native_row type low fit)
    (fun high=>bonus_row type one two four high fit)
  obtain ⟨v,charge,_,packet⟩:=ready
  rw [units0] at charge packet
  have dp : 0<δ := by rcases type with d|d|d <;> omega
  have exactRows : v=h := Nat.eq_of_mul_eq_mul_left dp (by
    nlinarith only [charge,congrArg (δ*·) link,congrArg (8*·) pay,congrArg (·*f) surplus])
  rw [exactRows] at packet
  exact full_of_piece h k δ u f l A surplus tiny link pay packet

private def chooseDelta (k h : ℕ) :=
  if k=4 then (if h%4=0 then 1 else if h%2=0 then 2 else 4)
  else if k%2=0 ∧ h%2=1 then 2 else 1

private def chooseBase (k h δ : ℕ) :=
  let u:=k/δ
  if u%2=1 then 8+(u*h)%8 else
    if u=2 then 8+(h/2)%4 else if u=4 then 8+(h/4)%2 else 8+(3*(h/2))%4

private def Found (k h : ℕ) : Prop :=
  let δ:=chooseDelta k h
  let f:=chooseBase k h δ
  Good k h δ f ∨ Good k h δ (f+8)
private instance (k h : ℕ) : Decidable (Found k h) := by unfold Found; dsimp only; infer_instance

private theorem use_found {k h : ℕ} (ks : k≤1520) (one : UnitCaps) (two : DoubleCaps)
    (four : FourCaps) (found : Found k h) : Full (192+k) h :=
  found.elim (selected_full ks one two four) (selected_full ks one two four)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private theorem finite_routes :
    (∀ h : Fin 1616, 172<h.val → Found 2 h.val) ∧
    (∀ h : Fin 765, 172<h.val → Found 4 h.val) ∧
    (∀ h : Fin 1845, 172<h.val → Found 5 h.val) ∧
    (∀ h : Fin 1339, 172<h.val → Found 6 h.val) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Every height at all six intercepts follows from the three bounded families of small mixed caps. -/
theorem all_six (one : UnitCaps) (two : DoubleCaps) (four : FourCaps)
    (K h : ℕ) (lo : 193≤K) (hi : K≤198) : Full K h := by
  by_cases height : h≤172
  · exact FriedlandRaisedFull.short_stride K h lo (by omega) height
  interval_cases K
  · exact all_193 one h
  · by_cases above : 1616≤h
    · exact FriedlandRaisedAllFull.full194 h above
    exact use_found (k:=2) (by decide) one two four (finite_routes.1 ⟨h,by omega⟩ (by change 172<h;omega))
  · exact all_195 one h
  · by_cases above : 765≤h
    · exact FriedlandRaisedAllFull.full196 h above
    exact use_found (k:=4) (by decide) one two four (finite_routes.2.1 ⟨h,by omega⟩ (by change 172<h;omega))
  · by_cases above : 1845≤h
    · exact FriedlandRaisedAllFull.full197 h above
    exact use_found (k:=5) (by decide) one two four (finite_routes.2.2.1 ⟨h,by omega⟩ (by change 172<h;omega))
  · by_cases above : 1339≤h
    · exact FriedlandRaisedAllFull.full198 h above
    exact use_found (k:=6) (by decide) one two four (finite_routes.2.2.2 ⟨h,by omega⟩ (by change 172<h;omega))

end FriedlandFinitePacking

#print axioms FriedlandFinitePacking.all_six
