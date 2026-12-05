import PositiveBoundary

/-! # Rightmost-label blocks in the monotone lift

The degree of a triple's velocity polynomial is its rightmost label.
A sufficiently large integer base processes all positive-time walls
in decreasing order of that label. -/

namespace E107MonotoneLift
open Finset Filter Polynomial
open scoped Topology Classical
noncomputable section

private theorem degree_velocity {n} (x : Fin n→ℝ) (hx : StrictMono x) (s : Triple n) :
    (velocity x s).natDegree=(lab s 2).val ∧
    (velocity x s).leadingCoeff=x (lab s 1)-x (lab s 0) := by
  let i:=lab s 0; let j:=lab s 1; let k:=lab s 2
  let small : ℝ[X] := monomial i.val (x k-x j)+monomial j.val (x i-x k)
  let top : ℝ[X] := monomial k.val (x j-x i)
  have ij : i<j := (ordered s).1
  have jk : j<k := (ordered s).2
  have lo : small.natDegree≤j.val := (natDegree_add_le _ _).trans
    (max_le ((natDegree_monomial_le _).trans (show i.val≤j.val from ij.le)) (natDegree_monomial_le _))
  have high : top.natDegree=k.val := natDegree_monomial_eq _ (sub_pos.mpr (hx ij)).ne'
  have gap : small.natDegree<top.natDegree := high ▸ (lo.trans_lt (show j.val<k.val from jk))
  exact ⟨(natDegree_add_eq_right_of_natDegree_lt gap).trans high,
    (leadingCoeff_add_of_degree_lt (degree_lt_degree gap)).trans (leadingCoeff_monomial ..)⟩

private theorem positive_velocity {n} (x : Fin n→ℝ) (hx : StrictMono x) (s : Triple n) :
    ∀ᶠ b : ℝ in atTop, 0<det x (powers b) s := by
  obtain ⟨deg,lc⟩ := degree_velocity x hx s
  have ht : 0<(velocity x s).natDegree := deg ▸
    (show 0<(lab s 2).val from (Nat.zero_le _).trans_lt (ordered s).2)
  have p := (velocity x s).tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp ht)
    (lc ▸ (sub_nonneg.mpr (hx (ordered s).1).le))
  simpa only [eval_velocity] using p.eventually (eventually_gt_atTop 0)

private theorem right_before {n} (x y : Fin n→ℝ) (hx : StrictMono x) {s t : Triple n}
    (order : lab s 2<lab t 2) (hs : det x y s<0) (ht : det x y t<0) :
    ∀ᶠ b : ℝ in atTop, -det x y t/det x (powers b) t < -det x y s/det x (powers b) s := by
  have gap : (velocity x s).degree<(velocity x t).degree := degree_lt_degree (by
    rw [(degree_velocity x hx s).1,(degree_velocity x hx t).1];exact order)
  have ratio := div_tendsto_atTop_zero_of_degree_lt (velocity x s) (velocity x t) gap
  have limit := ratio.eventually (gt_mem_nhds (div_pos (neg_pos.mpr hs) (neg_pos.mpr ht)))
  filter_upwards [limit,positive_velocity x hx s,positive_velocity x hx t] with b bound ps pt
  simp only [eval_velocity] at bound
  have cross := (div_lt_div_iff₀ pt (neg_pos.mpr ht)).mp bound
  apply (div_lt_div_iff₀ pt ps).mpr
  linarith only [cross]

/-- An integer base with distinct orientation walls, all positive velocities,
and all future walls in decreasing blocks by their rightmost label. -/
theorem block_lift {n} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q,det x y q≠0) :
    ∃ (B : ℕ) (τ : Triple n→ℝ), 1<B ∧ Function.Injective τ ∧
      (∀s, 0<det x (powers (B:ℝ)) s) ∧ (∀s, τ s≠0) ∧
      (∀s t, det x (lift y B t) s=det x (powers (B:ℝ)) s*(t-τ s)) ∧
      (∀s, 0<τ s ↔ det x y s<0) ∧
      ∀s t, 0<τ s → 0<τ t → lab s 2<lab t 2 → τ t<τ s := by
  classical
  obtain ⟨seed,_,_,apart⟩ := generic_base x y hx gp
  have regular : ∀ᶠ b : ℝ in atTop, ∀s t : Triple n, s≠t →
      det x y s*det x (powers b) t≠det x y t*det x (powers b) s := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro t
    by_cases eq:s=t
    · exact Eventually.of_forall (fun _ ne=>False.elim (ne eq))
    let p := C (det x y s)*velocity x t-C (det x y t)*velocity x s
    have value (b : ℝ) : p.eval b=det x y s*det x (powers b) t-det x y t*det x (powers b) s := by
      simp [p,eval_velocity]
    have nz : p≠0 := by
      intro zero
      exact (sub_ne_zero.mpr (apart s t eq)) (by rw [←value (seed:ℝ),zero,eval_zero])
    obtain ⟨M,upper⟩ := exists_max_root p nz
    filter_upwards [eventually_gt_atTop M] with b large
    intro _ equal
    exact large.not_ge (upper b (by rw [IsRoot,value,equal,sub_self]))
  have block : ∀ᶠ b : ℝ in atTop, ∀s t : Triple n,
      lab s 2<lab t 2 → det x y s<0 → det x y t<0 →
        -det x y t/det x (powers b) t < -det x y s/det x (powers b) s := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro t
    by_cases h : lab s 2<lab t 2 ∧ det x y s<0 ∧ det x y t<0
    · exact (right_before x y hx h.1 h.2.1 h.2.2).mono (fun _ hit _ _ _=>hit)
    · exact Eventually.of_forall (fun _ a b c=>False.elim (h ⟨a,b,c⟩))
  have pos := eventually_all.mpr (positive_velocity x hx)
  obtain ⟨M,holds⟩ := eventually_atTop.mp (pos.and (regular.and block))
  obtain ⟨B,big⟩ := exists_nat_gt (max 1 M)
  obtain ⟨pv,dist,right⟩ := holds (B:ℝ) ((le_max_right ..).trans_lt big).le
  have high : 1<(B:ℝ) := (le_max_left ..).trans_lt big
  let τ := fun s=> -det x y s/det x (powers (B:ℝ)) s
  have future (s : Triple n) : 0<τ s ↔ det x y s<0 := by
    dsimp only [τ]
    rw [div_pos_iff_of_pos_right (pv s),neg_pos]
  refine ⟨B,τ,by exact_mod_cast high,?_,pv,
    fun s=>div_ne_zero (neg_ne_zero.mpr (gp s)) (pv s).ne',?_,future,
    fun s t a b order=>right s t order ((future s).mp a) ((future t).mp b)⟩
  · intro s t equal
    by_contra ne
    have cross := (div_eq_div_iff (pv s).ne' (pv t).ne').mp equal
    exact dist s t ne (by linarith only [cross])
  · intro s t
    rw [det_lift,mul_sub,show det x (powers (B:ℝ)) s*τ s = -det x y s from mul_div_cancel₀ _ (pv s).ne']
    ring

/-- Every polygon touching a processed suffix is a cup. -/
theorem polygon_in_suffix {n} {w : Word n} {k : Fin n}
    (tail : ∀q : Triple n, k<lab q 2 → w q) (U : Finset (Fin n)) (poly : Polygon w U)
    (meets : ∃r∈U, k<r) : ∀q : Triple n, q.val⊆U → w q := by
  obtain ⟨r,rm,kr⟩:=meets
  let R := U.max' ⟨r,rm⟩
  have last : k<R := kr.trans_le (le_max' _ _ rm)
  intro q inc
  obtain ⟨ij,jk⟩:=ordered q
  have right : lab q 1<R := jk.trans_le (le_max' _ _ (inc (label_mem q 2)))
  let t := trip ij right
  have v : t.val⊆U := trip_in ij right (inc (label_mem q 0)) (inc (label_mem q 1)) (max'_mem ..)
  obtain ⟨_,mid,top⟩:=trip_labels ij right
  have turn := tail t (top ▸ last)
  exact ((poly _ (inc (label_mem q 1))).resolve_right (fun upper=>upper t v mid turn)) q inc rfl

#print axioms block_lift
#print axioms polygon_in_suffix
end
end E107MonotoneLift
