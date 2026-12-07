import GuardedChordClassification
import Mathlib.Data.Fin.Embedding

/-! # Excluding a heptagon through both anchors

If the seed has no convex six through the two anchors, an anchored seven
must use two points outside the seed. A negative quartet on the anchors
and either such pair rules this out. The extra points may include the
moving vertex at the wall's final height.
-/
namespace E107NestedAnchor
open Finset
open E107MutationSaturation (Point)
open E107SeedFamily (I)
open E107ChordCensus (AnchoredHex)
open E107QuartetNecessity (four)
open scoped Classical

/-- A convex seven with prescribed first two vertices would leave a
convex seed six after deleting its only possible nonseed vertex. -/
theorem no_anchored_cycle {p : I→Point} {extra : Set Point} (noHex : ¬AnchoredHex p)
    (nested : ∀ x∈extra, ∀ y∈extra, x≠y → four (p 0) (p 1) x y<0)
    (v : Fin 7→Point) (a : v 0=p 0) (b : v 1=p 1)
    (inside : ∀ i, v i∈Set.range p ∪ extra) : ¬ConvexIndependent ℝ v := by
  classical
  intro ind
  have first : v 0∈Set.range p := ⟨0,a.symm⟩
  have second : v 1∈Set.range p := ⟨1,b.symm⟩
  have unique {i j : Fin 7} (xi : v i∉Set.range p) (xj : v j∉Set.range p) : i=j := by
    by_contra ne
    have mark := nested _ ((inside i).resolve_left xi) _ ((inside j).resolve_left xj) (ind.injective.ne ne)
    have good := E107QuartetNecessity.nonnegative ind.range (Set.mem_range_self 0) (Set.mem_range_self 1)
      (Set.mem_range_self i) (Set.mem_range_self j)
    rw [a,b] at good
    exact good.not_gt mark
  have drop : ∃ d : Fin 7, 1 < d ∧ ∀ i, i≠d → v i∈Set.range p := by
    by_cases allSeed : ∀ i, v i∈Set.range p
    · exact ⟨6,by decide,fun i _=> allSeed i⟩
    · push Not at allSeed
      obtain ⟨d,outside⟩:=allSeed
      have n0 : d≠0 := by rintro rfl;exact outside first
      have n1 : d≠1 := by rintro rfl;exact outside second
      refine ⟨d,by omega,?_⟩
      intro i diff
      exact Classical.byContradiction (fun nonseed=>diff (unique nonseed outside))
  obtain ⟨d,late,remaining⟩:=drop
  have inSeed (j : Fin 6) : ∃ k, p k=v (d.succAbove j) := remaining _ (Fin.succAbove_ne _ _)
  let pick (j : Fin 6) : I := if j=0 then 0 else if j=1 then 1 else Classical.choose (inSeed j)
  have at0 : d.succAbove 0=0 := Fin.succAbove_of_castSucc_lt _ _ (show (0:Fin 7)<d by omega)
  have at1 : d.succAbove 1=1 := Fin.succAbove_of_castSucc_lt _ _ late
  have agrees : p ∘ pick = v ∘ d.succAboveEmb := by
    funext j
    change p (pick j)=v (d.succAbove j)
    by_cases j0 : j=0
    · subst j;simpa only [pick,if_true,at0] using a.symm
    · by_cases j1 : j=1
      · subst j;simpa only [pick,if_neg j0,if_true,at1] using b.symm
      · simpa only [pick,if_neg j0,if_neg j1] using Classical.choose_spec (inSeed j)
  apply noHex
  exact ⟨pick,by simp [pick],by simp [pick],agrees ▸ ind.comp_embedding d.succAboveEmb⟩

/-- Any numbering of any convex seven in the whole configuration omits
at least one anchor. -/
theorem no_both {p : I→Point} {extra : Set Point} (different : p 0≠p 1) (noHex : ¬AnchoredHex p)
    (nested : ∀ x∈extra, ∀ y∈extra, x≠y → four (p 0) (p 1) x y<0)
    {v : Fin 7→Point} (inside : ∀ i, v i∈Set.range p ∪ extra) (ind : ConvexIndependent ℝ v) :
    ¬(p 0∈Set.range v ∧ p 1∈Set.range v) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have diff : i≠j := fun eq=>different (hi.symm.trans ((congrArg v eq).trans hj))
  let first := Equiv.swap (0:Fin 7) i
  let k := first.symm j
  have zero : first 0=i := Equiv.swap_apply_left ..
  have nz : (0:Fin 7)≠k := by
    intro eq
    have hit := congrArg first eq
    exact diff (zero.symm.trans (hit.trans (first.apply_symm_apply j)))
  let e := (Equiv.swap (1:Fin 7) k).trans first
  have start : e 0=i := by simpa only [e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 7)≠1) nz] using zero
  have next : e 1=j := by simp [e,k]
  apply no_anchored_cycle noHex nested (v ∘ e) ((congrArg v start).trans hi) ((congrArg v next).trans hj)
    (fun t=>inside (e t))
  exact ind.comp_embedding e.toEmbedding

/-- Set formulation on the actual seven vertices of the polygon. -/
theorem no_both_in_set {p : I→Point} {extra : Set Point} (different : p 0≠p 1) (noHex : ¬AnchoredHex p)
    (nested : ∀ x∈extra, ∀ y∈extra, x≠y → four (p 0) (p 1) x y<0)
    {H : Finset Point} (size : H.card=7) (cover : (H : Set Point) ⊆ Set.range p ∪ extra)
    (ind : ConvexIndependent ℝ ((↑) : ↥(H:Set Point)→Point)) :
    ¬(p 0∈H ∧ p 1∈H) := by
  let e : (↥(H:Set Point)) ≃ Fin 7 := Fintype.equivFinOfCardEq (by simpa using size)
  let v : Fin 7→Point := ((↑) : ↥(H:Set Point)→Point) ∘ e.symm
  have member {x : Point} (h : x∈H) : x∈Set.range v := ⟨e ⟨x,h⟩,by simp [v]⟩
  exact fun h=>no_both different noHex nested (fun t=>cover (e.symm t).property)
    (ind.comp_embedding e.symm.toEmbedding) ⟨member h.1,member h.2⟩

#print axioms no_anchored_cycle
#print axioms no_both
#print axioms no_both_in_set
end E107NestedAnchor
