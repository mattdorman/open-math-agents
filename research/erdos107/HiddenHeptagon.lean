import HullChord
import CornerObstruction

/-! # A heptagon hidden behind a single hull edge

In the 33-point control, adjoining any one of the 26 other points to the
specified heptagon hides the same five vertices in a triangle. The remaining
two are joined by a supporting edge even in the full configuration.
-/

namespace E107HiddenHeptagon
open Finset E107AdjacentHull E107HullChord E107UnanchoredExample
open scoped Classical

/-- A point strictly inside a triangle of M cannot lie on a supporting edge of M. -/
theorem inside_not_supported {M : Finset Point} {i j k x : Point} (im : i∈M) (jm : j∈M) (km : k∈M)
    (front : 0<area i j x) (right : 0<area j k x) (left : 0<area k i x) : ¬Supported M x := by
  intro support
  obtain ⟨d,f,fd,strict,sum⟩ :
      ∃d : Point, ∃f : Point→ℚ, f d=0 ∧ (∀z∈M,z≠x → z≠d → 0<f z) ∧
        area j k x * f i + area k i x * f j + area i j x * f k = 0 := by
    obtain ⟨d,h|h⟩:=support
    · exact ⟨d,area x d,by simp [area,mul_comm],h.2.2.2,by unfold area; ring⟩
    · exact ⟨d,area d x,by simp [area],fun z hz zx zd=>h.2.2.2 z hz zd zx,by unfold area; ring⟩
  have distinct {p q r : Point} (pos : 0<area p q r) : p≠q ∧ p≠r ∧ q≠r := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [area,mul_comm] at pos
  obtain ⟨ij,ix,jx⟩:=distinct front
  have kx:=(distinct left).2.1
  have nonneg {t : Point} (ht : t∈M) (tx : t≠x) : 0≤f t := by
    by_cases e : t=d
    · simp [e,fd]
    exact (strict t ht tx e).le
  have last := mul_nonneg front.le (nonneg km kx)
  have firstTwo : 0<area j k x * f i + area k i x * f j := by
    by_cases id : i=d
    · have jd : j≠d := fun eq=>ij (id.trans eq.symm)
      exact add_pos_of_nonneg_of_pos (mul_nonneg right.le (nonneg im ix)) (mul_pos left (strict j jm jx jd))
    · exact add_pos_of_pos_of_nonneg (mul_pos right (strict i im ix id)) (mul_nonneg left.le (nonneg jm jx))
  exact (add_pos_of_pos_of_nonneg firstTwo last).ne' sum

noncomputable def seven := actualSeven.toFinset.map emb

/-- Every outside point forms a strict enclosing triangle on the same
two heptagon endpoints. These endpoints support the whole 33-point set. -/
theorem triangles_on_same_edge : Edge S (emb 21) (emb 27) ∧
    ∀w∈S, w∉seven → ∀p∈seven, p≠emb 21 → p≠emb 27 →
      0<area (emb 21) (emb 27) p ∧ 0<area (emb 27) w p ∧ 0<area w (emb 21) p := by
  have sign : ∀i:I,i≠21 → i≠27 → 0<ar 21 27 i := by decide +kernel
  have tri : ∀j:I, j∉actualSeven.toFinset → ∀i∈actualSeven.toFinset,i≠21 → i≠27 →
      0<ar 27 j i ∧ 0<ar j 21 i := by decide +kernel
  have all (i:I) : emb i∈S := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  constructor
  · refine ⟨all _,all _,emb.injective.ne (by decide),?_⟩
    intro p hp pl pr
    obtain ⟨i,_,rfl⟩:=mem_map.mp hp
    rw [forms]
    exact_mod_cast sign i (fun e=>pl (congrArg emb e)) (fun e=>pr (congrArg emb e))
  · intro w hw away p hp pl pr
    obtain ⟨j,_,rfl⟩:=mem_map.mp hw
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hp
    have il := fun e=>pl (congrArg emb e)
    have ir := fun e=>pr (congrArg emb e)
    obtain ⟨two,three⟩:=tri j (fun h=>away (mem_map.mpr ⟨j,h,rfl⟩)) i hi il ir
    simp only [forms]
    exact_mod_cast And.intro (sign i il ir) (And.intro two three)

/-- In every intermediate set containing this heptagon and any extra point,
its only supported vertices are the two endpoints of the same supporting edge. -/
theorem only_two_visible {M : Finset Point} (ms : M⊆S) (hs : seven⊆M) (extra : ∃w∈M,w∉seven) :
    Edge M (emb 21) (emb 27) ∧
      ∀p∈seven, Supported M p ↔ p=emb 21 ∨ p=emb 27 := by
  obtain ⟨w,wm,away⟩:=extra
  obtain ⟨full,triangle⟩:=triangles_on_same_edge
  have endmem (i:I) (hi : i∈actualSeven.toFinset) : emb i∈M := hs (mem_map.mpr ⟨i,hi,rfl⟩)
  have edge : Edge M (emb 21) (emb 27) := ⟨endmem 21 (by decide),endmem 27 (by decide),full.2.2.1,
    fun z hz=>full.2.2.2 z (ms hz)⟩
  refine ⟨edge,?_⟩
  intro p hp
  constructor
  · intro supported
    by_contra! missing
    obtain ⟨a,b,c⟩:=triangle w (ms wm) away p hp missing.1 missing.2
    exact inside_not_supported edge.1 edge.2.1 wm a b c supported
  · rintro (rfl|rfl)
    exacts [⟨_,Or.inl edge⟩,⟨_,Or.inr edge⟩]

#print axioms inside_not_supported
#print axioms triangles_on_same_edge
#print axioms only_two_visible
end E107HiddenHeptagon
