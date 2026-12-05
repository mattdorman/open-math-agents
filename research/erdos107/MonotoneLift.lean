import Mathlib

/-! # A generic fixed-abscissa lift to convex position

For sufficiently large integer B, adding t B^i to the i-th ordinate makes
every increasing triple's orientation strictly increasing with t. The isolated
crossing times are distinct for all triples. -/

namespace E107MonotoneLift
open Finset Filter Polynomial
noncomputable section

abbrev Triple (n : ℕ) := {s : Finset (Fin n) // s.card=3}
def lab {n} (s : Triple n) (i : Fin 3) : Fin n := s.val.orderEmbOfFin s.property i
private theorem in_support {n} (s : Triple n) (i : Fin 3) : lab s i∈s.val :=
  s.val.orderEmbOfFin_mem s.property i
theorem ordered {n} (s : Triple n) : lab s 0 < lab s 1 ∧ lab s 1 < lab s 2 :=
  ⟨(s.val.orderEmbOfFin s.property).strictMono (by decide : (0:Fin 3)<1),
   (s.val.orderEmbOfFin s.property).strictMono (by decide : (1:Fin 3)<2)⟩

private theorem labels {n} (s : Triple n) : ({lab s 0,lab s 1,lab s 2}:Finset (Fin n))=s.val := by
  have o:=ordered s
  apply eq_of_subset_of_card_le (insert_subset (in_support s 0)
    (insert_subset (in_support s 1) (singleton_subset_iff.mpr (in_support s 2))))
  rw [s.property]
  simp [o.1.ne,o.2.ne,(o.1.trans o.2).ne]

/-- Standard signed area on an increasing labeled triple. -/
def det {n} (x y : Fin n→ℝ) (s : Triple n) : ℝ :=
  let i:=lab s 0;let j:=lab s 1;let k:=lab s 2
  (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)

def powers {n} (b : ℝ) (i : Fin n) := b^i.val

def velocity {n} (x : Fin n→ℝ) (s : Triple n) : ℝ[X] :=
  let i:=lab s 0;let j:=lab s 1;let k:=lab s 2
  monomial i.val (x k-x j) + monomial j.val (x i-x k) + monomial k.val (x j-x i)

theorem eval_velocity {n} (x : Fin n→ℝ) (s : Triple n) (b : ℝ) :
    (velocity x s).eval b=det x (powers b) s := by
  simp only [velocity,eval_add,eval_monomial,det,powers]
  ring

private theorem coeff_eq {n} (x : Fin n→ℝ) (s : Triple n) (u : Fin n) :
    (velocity x s).coeff u.val=
      (if lab s 0=u then x (lab s 2)-x (lab s 1) else 0)+
      (if lab s 1=u then x (lab s 0)-x (lab s 2) else 0)+
      (if lab s 2=u then x (lab s 1)-x (lab s 0) else 0) := by
  by_cases e₀ : lab s 0=u <;> by_cases e₁ : lab s 1=u <;> by_cases e₂ : lab s 2=u <;>
    simp [velocity,coeff_monomial,Fin.val_inj,e₀,e₁,e₂]
private theorem coeff_outside {n} (x : Fin n→ℝ) (s : Triple n) {u : Fin n} (outside : u∉s.val) :
    (velocity x s).coeff u.val=0 := by
  have ne (j : Fin 3) : lab s j≠u := fun eq=>outside (eq ▸ in_support s j)
  simp [coeff_eq,ne]
private theorem coeff_inside {n} (x : Fin n→ℝ) (hx : StrictMono x) (s : Triple n) {u : Fin n} (mem : u∈s.val) :
    (velocity x s).coeff u.val≠0 := by
  rw [←labels s] at mem
  simp only [mem_insert,mem_singleton] at mem
  obtain ⟨p,q⟩ := ordered s
  have a:=hx p; have b:=hx q; have c:=a.trans b
  rcases mem with e|e|e <;> subst u <;>
    simp [coeff_eq,p.ne,p.ne',q.ne,q.ne',(p.trans q).ne,(p.trans q).ne',
      sub_ne_zero.mpr a.ne',sub_ne_zero.mpr b.ne',sub_ne_zero.mpr c.ne]

private theorem collision_polynomial {n} (x : Fin n→ℝ) (hx : StrictMono x) (a : Triple n→ℝ)
    (nz : ∀t,a t≠0) {s t : Triple n} (diff : s≠t) :
    C (a s)*velocity x t-C (a t)*velocity x s≠0 := by
  classical
  have miss : ¬t.val⊆s.val := by
    intro sub
    exact diff (Subtype.ext (eq_of_subset_of_card_le sub (by rw [s.property,t.property])).symm)
  obtain ⟨u,ut,us⟩:=not_subset.mp miss
  intro zero
  have eq:=congrArg (fun p : ℝ[X]=>p.coeff u.val) zero
  simp only [coeff_sub,coeff_C_mul,coeff_zero,coeff_outside x s us,mul_zero,sub_zero] at eq
  exact (mul_ne_zero (nz s) (coeff_inside x hx t ut)) eq

private theorem eventually_positive {n} (x : Fin n→ℝ) (hx : StrictMono x) (s : Triple n) :
    ∀ᶠ b : ℝ in atTop, 0<det x (powers b) s := by
  let i:=lab s 0;let j:=lab s 1;let k:=lab s 2
  have ij : i<j := (ordered s).1
  have jk : j<k := (ordered s).2
  have one:=sub_pos.mpr (hx ij)
  have two:=sub_pos.mpr (hx jk)
  filter_upwards [eventually_gt_atTop (max 1 ((x k-x i)/(x j-x i)))] with b hb
  have bh : 1<b := (le_max_left ..).trans_lt hb
  have rel := (div_lt_iff₀ one).mp ((le_max_right ..).trans_lt hb)
  have power : b^(j.val+1)≤b^k.val := pow_le_pow_right₀ bh.le (show j.val+1≤k.val from jk)
  have pp : 0<b^j.val := pow_pos (by linarith) _
  have lhs := mul_lt_mul_of_pos_right rel pp
  have rhs := mul_le_mul_of_nonneg_left power one.le
  have extra := mul_pos two (pow_pos (by linarith : 0<b) i.val)
  change 0 < (x j-x i)*(b^k.val-b^i.val)-(b^j.val-b^i.val)*(x k-x i)
  rw [pow_succ] at rhs
  linarith only [lhs,rhs,extra]

/-- The same integer base separates every pair of orientation zeros and makes
every orientation velocity positive. Distinct abscissae suffice for all n. -/
theorem generic_base {n} (x y : Fin n→ℝ) (hx : StrictMono x) (general : ∀s,det x y s≠0) :
    ∃ B : ℕ, 1<B ∧ (∀s,0<det x (powers (B:ℝ)) s) ∧
      ∀s t:Triple n,s≠t → det x y s*det x (powers (B:ℝ)) t≠det x y t*det x (powers (B:ℝ)) s := by
  classical
  have pos : ∀ᶠ b : ℝ in atTop, ∀s : Triple n,0<det x (powers b) s :=
    eventually_all.mpr (eventually_positive x hx)
  have apart : ∀ᶠ b : ℝ in atTop, ∀s t:Triple n,s≠t →
      det x y s*det x (powers b) t≠det x y t*det x (powers b) s := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro t
    by_cases same:s=t
    · exact Eventually.of_forall (fun _ neq=>False.elim (neq same))
    let p:=C (det x y s)*velocity x t-C (det x y t)*velocity x s
    have nonzero : p≠0 := collision_polynomial x hx (det x y) general same
    obtain ⟨m,bound⟩:=exists_max_root p nonzero
    filter_upwards [eventually_gt_atTop m] with b hb
    intro _ eq
    have z : p.IsRoot b := by
      simp [p,IsRoot,eval_velocity,eq]
    exact hb.not_ge (bound b z)
  obtain ⟨k,after⟩:=eventually_atTop.mp (pos.and apart)
  obtain ⟨B,hB⟩:=exists_nat_gt (max 1 k)
  have hi : 1<(B:ℝ) := (le_max_left ..).trans_lt hB
  exact ⟨B,by exact_mod_cast hi,after (B:ℝ) ((le_max_right ..).trans_lt hB).le⟩

def lift {n} (y : Fin n→ℝ) (B : ℕ) (t : ℝ) (i : Fin n) := y i+t*powers (B:ℝ) i

theorem det_lift {n} (x y : Fin n→ℝ) (B : ℕ) (t : ℝ) (s : Triple n) :
    det x (lift y B t) s=det x y s+t*det x (powers (B:ℝ)) s := by
  unfold det lift;ring

/-- An explicit monotone lift with a distinct real crossing time for every
labeled triple. After time zero only initially negative orientations cross. -/
theorem monotone_lift {n} (x y : Fin n→ℝ) (hx : StrictMono x) (general : ∀s,det x y s≠0) :
    ∃ (B : ℕ) (wall : Triple n→ℝ) (finish : ℝ), 1<B ∧
      Function.Injective wall ∧ 0<finish ∧ (∀s,wall s<finish) ∧
      (∀s,wall s≠0) ∧ (∀s,0<wall s ↔ det x y s<0) ∧
      (∀s, 0<det x (powers (B:ℝ)) s) ∧
      (∀s t,det x (lift y B t) s=det x (powers (B:ℝ)) s*(t-wall s)) ∧
      (∀s,0<det x (lift y B finish) s) := by
  classical
  obtain ⟨B,big,pos,dist⟩:=generic_base x y hx general
  let v:=fun s=>det x (powers (B:ℝ)) s
  let wall:=fun s=> -det x y s/v s
  have root (s) : v s*wall s= -det x y s := by
    dsimp only [wall]
    exact mul_div_cancel₀ _ (pos s).ne'
  have divide (s t) : det x (lift y B t) s=v s*(t-wall s) := by
    rw [det_lift,mul_sub,root];dsimp only [v];ring
  have inj : Function.Injective wall := by
    intro s t eq
    by_contra neq
    exact dist s t neq (by
      change -det x y s/v s= -det x y t/v t at eq
      have cross:= (div_eq_div_iff (pos s).ne' (pos t).ne').mp eq
      linarith only [cross])
  let finish : ℝ := (∑s : Triple n, |wall s|)+1
  have sum_nonneg : 0 ≤ ∑s : Triple n, |wall s| := sum_nonneg (fun s _=>abs_nonneg (wall s))
  have larger (s : Triple n) : wall s<finish := by
    have v₁ := single_le_sum (f:=fun q:Triple n=>|wall q|) (fun q _=>abs_nonneg (wall q)) (mem_univ s)
    have v₂:=le_abs_self (wall s)
    dsimp only [finish]
    linarith
  refine ⟨B,wall,finish,big,inj,by dsimp only [finish];linarith,larger,?_,?_,pos,divide,?_⟩
  · intro s
    exact div_ne_zero (neg_ne_zero.mpr (general s)) (pos s).ne'
  · intro s
    change 0 < -det x y s/v s ↔ _
    rw [div_pos_iff_of_pos_right (pos s),neg_pos]
  · intro s
    rw [divide];exact mul_pos (pos s) (sub_pos.mpr (larger s))

#print axioms generic_base
#print axioms monotone_lift
end
end E107MonotoneLift
