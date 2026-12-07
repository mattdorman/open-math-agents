import FiniteSecantExtension

/-! # An unused ordinary point outside the old crossing windows

Continue the chord from its left anchor past the right anchor. At a
point on this exterior ray, every old point has a positive turn from
both anchors. A small displacement to the flank side preserves those
strict signs. The direction is chosen to avoid all finitely many
secants of the original configuration.
-/
namespace E107ExteriorSecant
open Filter Topology E107MutationSaturation
open scoped Topology

/-- Adding a spare flank can preserve a zero crossing degree, regardless
of the order type on the given points. -/
theorem clean_point {ι : Type*} [Fintype ι] (p : ι → Point) (inject : Function.Injective p)
    (c a : ι) (ca : c≠a) (old : ι → Prop)
    (low : ∀ z, old z → orient (p c) (p a) (p z)<0) :
    ∃ w : Point, (∀ i j, i≠j → orient (p i) (p j) w≠0) ∧ 0<orient (p c) (p a) w ∧
      ∀ z, old z → 0<orient (p c) w (p z) ∧ 0<orient (p a) w (p z) := by
  classical
  obtain ⟨u,off⟩ := E107SecantExtension.off_secants p inject
  let t : Point := (2*(p c).1-(p a).1,2*(p c).2-(p a).2)
  let h := orient (p c) (p a) u
  let w (s : ℝ) : Point := (t.1+s*h*(u.1-t.1), t.2+s*h*(u.2-t.2))
  have hne : h≠0 := off c a ca
  have evpos {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0<f 0) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), 0<f s :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds h0)
  have positive : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s := self_mem_nhdsWithin
  have ht : w 0=t := by dsimp [w]; simp
  have interp (i j : ι) (s : ℝ) : orient (p i) (p j) (w s) =
      orient (p i) (p j) t + s*h*(orient (p i) (p j) u-orient (p i) (p j) t) := by
    dsimp [w,orient]; ring
  have above : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<orient (p c) (p a) (w s) := by
    have zero : orient (p c) (p a) t=0 := by dsimp [orient,t]; ring
    filter_upwards [positive] with s hs
    rw [interp,zero,zero_add,sub_zero]
    exact (show s*h*h = s*h^2 by ring) ▸ mul_pos hs (sq_pos_of_ne_zero hne)
  have regular : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i j, i≠j → orient (p i) (p j) (w s)≠0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases ij : i=j
    · exact Filter.Eventually.of_forall (fun _ ne => (ne ij).elim)
    have cont : Continuous (fun s => orient (p i) (p j) (w s)) := by dsimp [orient,w]; fun_prop
    by_cases zero : orient (p i) (p j) t=0
    · filter_upwards [positive] with s hs _
      rw [interp,zero,zero_add,sub_zero]
      exact mul_ne_zero (mul_ne_zero hs.ne' hne) (off i j ij)
    · have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), orient (p i) (p j) (w s)≠0 :=
        (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (isOpen_ne.mem_nhds (by simpa only [ht] using zero : orient (p i) (p j) (w 0)≠0))
      exact ev.mono fun _ ne _ => ne
  have anchors : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ z, old z →
      0<orient (p c) (w s) (p z) ∧ 0<orient (p a) (w s) (p z) := by
    apply Filter.eventually_all.mpr
    intro z
    by_cases oz : old z
    · have eqC : orient (p c) t (p z) = -orient (p c) (p a) (p z) := by dsimp [t,orient]; ring
      have eqA : orient (p a) t (p z) = -2*orient (p c) (p a) (p z) := by dsimp [t,orient]; ring
      have pc : 0<orient (p c) (w 0) (p z) := by rw [ht,eqC]; exact neg_pos.mpr (low z oz)
      have pa : 0<orient (p a) (w 0) (p z) := by rw [ht,eqA]; exact mul_pos_of_neg_of_neg (by norm_num) (low z oz)
      have ec := evpos (f:=fun s=>orient (p c) (w s) (p z)) (by dsimp [w,orient]; fun_prop) pc
      have ea := evpos (f:=fun s=>orient (p a) (w s) (p z)) (by dsimp [w,orient]; fun_prop) pa
      filter_upwards [ec,ea] with s left right _
      exact ⟨left,right⟩
    · exact Filter.Eventually.of_forall (fun _ yes => (oz yes).elim)
  obtain ⟨s,rg,up,ac⟩ := (regular.and (above.and anchors)).exists
  exact ⟨w s,rg,up,ac⟩

#print axioms clean_point
end E107ExteriorSecant
