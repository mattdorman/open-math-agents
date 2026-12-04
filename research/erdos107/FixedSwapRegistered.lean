import FixedSwapStationary
import RegisteredInsertion

/-! # Stationary exclusions in the registered Euclidean plane

The two coordinate families use the independently checked finite
exclusions as explicit premises. The output below is the project's
HasConvexNGon predicate on the physical point set.
-/

namespace E107FixedSwapRegistered
open Finset EuclideanGeometry E107MutationSaturation E107RegisteredInsertion E107FixedSwapStationary

private theorem scalar_of_zero {a b c : Point} (ab : a≠b) (zero : orient a b c = 0) :
    ∃ t : ℝ, c-a=t • (b-a) := by
  unfold orient at zero
  by_cases horizontal : b.1-a.1=0
  · have dy : b.2-a.2≠0 := fun eq => ab (Prod.ext (by linarith) (by linarith))
    have vert : c.1-a.1=0 := by
      rw [horizontal,zero_mul,zero_sub,neg_eq_zero] at zero
      exact (mul_eq_zero.mp zero).resolve_left dy
    refine ⟨(c.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩
    · change c.1-a.1 = _*(b.1-a.1)
      simp [vert,horizontal]
    · change c.2-a.2 = _*(b.2-a.2)
      rw [div_mul_cancel₀ _ dy]
  · refine ⟨(c.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩
    · change c.1-a.1 = _*(b.1-a.1)
      rw [div_mul_cancel₀ _ horizontal]
    · change c.2-a.2 = _*(b.2-a.2)
      field_simp [horizontal]
      linarith

private theorem coordinate_general {S : Set ℝ²} (gp : NonTrilinear S) : GeneralOn (coordinates '' S) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ ab ac bc zero
  apply gp ha hb hc (fun e => ab (congrArg _ e)) (fun e => bc (congrArg _ e)) (fun e => ac (congrArg _ e))
  obtain ⟨t,scalar⟩ := scalar_of_zero ab zero
  have eq : c-a=t • (b-a) := coordinates.injective (by simpa only [map_sub,map_smul] using scalar)
  apply (collinear_iff_of_mem (show a ∈ ({a,b,c} : Set ℝ²) by simp)).mpr
  refine ⟨b-a,?_⟩
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with same|same|same
  · subst z; exact ⟨0,by simp⟩
  · subst z; exact ⟨1,by simp⟩
  · subst z; exact ⟨t,by change c=t • (b-a)+a;rw [←eq];abel⟩

private theorem registered_output {S : Finset ℝ²} {H : Finset Point} (size : H.card=7)
    (sub : ∀ z ∈ H, coordinates.symm z ∈ S)
    (ind : ConvexIndependent ℝ ((↑) : H → Point)) : HasConvexNGon 7 (S : Set ℝ²) := by
  let K := H.map coordinates.symm.toEmbedding
  let v := fun i : H => coordinates.symm i.val
  have mapped : ConvexIndependent ℝ (coordinates ∘ v) := by
    simpa only [v,Function.comp_def,LinearEquiv.apply_symm_apply] using ind
  have poly : ConvexIndependent ℝ v := by
    intro T j inside
    apply mapped T j
    have images : (coordinates ∘ v) '' T = coordinates.toLinearMap '' (v '' T) := by rw [Set.image_image];rfl
    rw [images,←coordinates.toLinearMap.image_convexHull]
    exact Set.mem_image_of_mem _ inside
  have hset : (K : Set ℝ²) = Set.range v := by
    ext z
    constructor
    · intro mem
      obtain ⟨p,hp,e⟩ := mem_map.mp mem
      exact ⟨⟨p,hp⟩,e⟩
    · rintro ⟨p,rfl⟩
      exact mem_map_of_mem _ p.property
  refine ⟨K,by simpa only [K,card_map] using size,coe_subset.mpr ?_,?_⟩
  · intro z mem
    obtain ⟨p,hp,rfl⟩ := mem_map.mp mem
    exact sub p hp
  · rw [hset]
    exact convexIndependent_set_iff_notMem_convexHull_sdiff.mp poly.range

/-- An arbitrary real realization of the prescribed ordered seed, together
with an unsorted 13-point finset strictly below its anchor line, forces an
actual registered heptagon whenever the corresponding Boolean exclusion holds. -/
theorem registered_completion {base : E107StationaryChains.Word 19}
    (refutation : NoModel base) (seed : Fin 19 → ℝ²) (X : Finset ℝ²) (size : X.card=13)
    (order : NormalOrder (coordinates ∘ seed))
    (fixed : ∀ i j k, i<j → j<k → E107StationaryChains.word (coordinates ∘ seed) i j k = base i j k)
    (side : ∀ z ∈ X, orient (coordinates (seed 0)) (coordinates (seed 1)) (coordinates z) < 0)
    (general : NonTrilinear ((X ∪ univ.image seed : Finset ℝ²) : Set ℝ²)) :
    HasConvexNGon 7 ((X ∪ univ.image seed : Finset ℝ²) : Set ℝ²) := by
  classical
  let Y := X.map coordinates.toEmbedding
  let p := coordinates ∘ seed
  let S := X ∪ univ.image seed
  have gp : GeneralOn ((Y : Set Point) ∪ Set.range p) := by
    have lift (z : Point) (hz : z ∈ (Y : Set Point) ∪ Set.range p) : z ∈ coordinates '' (S : Set ℝ²) := by
      rcases hz with h|⟨j,rfl⟩
      · obtain ⟨t,ht,eq⟩ := mem_map.mp h
        exact ⟨t,mem_union_left _ ht,eq⟩
      · exact ⟨seed j,mem_union_right _ (mem_image_of_mem seed (mem_univ _)),rfl⟩
    exact fun a ha b hb c hc => coordinate_general general _ (lift _ ha) _ (lift _ hb) _ (lift _ hc)
  have ac : p 0 ≠ p 1 := fun eq => (order (show (0:Fin 19)<1 by decide)).ne (congrArg (key (p 0) (p 1)) eq)
  obtain ⟨H,subset,seven,ind⟩ := completion_of_refutation refutation p Y
    (by simpa only [Y,card_map] using size) ac order fixed
    (fun z hz => by obtain ⟨x,hx,rfl⟩ := mem_map.mp hz;exact side x hx) gp
  apply registered_output seven _ ind
  intro z hz
  rcases mem_union.mp (subset hz) with left|right
  · obtain ⟨x,hx,rfl⟩ := mem_map.mp left
    exact mem_union_left _ (by change coordinates.symm (coordinates x) ∈ X;rwa [coordinates.symm_apply_apply])
  · obtain ⟨j,_,rfl⟩ := mem_image.mp right
    apply mem_union_right
    change coordinates.symm (coordinates (seed j)) ∈ univ.image seed
    rw [coordinates.symm_apply_apply]
    exact mem_image_of_mem _ (mem_univ _)

/-- Pull either integer seed into the registered Euclidean plane. -/
noncomputable def euclideanSeed (slotFive : Bool) : Fin 19 → ℝ² :=
  coordinates.symm ∘ (if slotFive then secondPoints else referencePoints)

theorem registered_seed (slotFive : Bool) (refutation : NoModel (if slotFive then secondReference else reference))
    (X : Finset ℝ²) (size : X.card=13)
    (side : ∀ z ∈ X, orient (E107FixedSwapGate.point 0) (E107FixedSwapGate.point 1) (coordinates z) < 0)
    (general : NonTrilinear ((X ∪ univ.image (euclideanSeed slotFive) : Finset ℝ²) : Set ℝ²)) :
    HasConvexNGon 7 ((X ∪ univ.image (euclideanSeed slotFive) : Finset ℝ²) : Set ℝ²) := by
  let p := if slotFive then secondPoints else referencePoints
  have equal : coordinates ∘ euclideanSeed slotFive = p := by
    funext i
    exact coordinates.apply_symm_apply (p i)
  apply registered_completion refutation (euclideanSeed slotFive) X size
  · rw [equal]
    cases slotFive <;> first | exact reference_order | exact second_reference_order
  · intro i j k _ _
    rw [equal]
    cases slotFive <;> first | exact reference_turn i j k | exact second_reference_turn i j k
  · intro z hz
    change orient ((coordinates ∘ euclideanSeed slotFive) 0) ((coordinates ∘ euclideanSeed slotFive) 1) (coordinates z) < 0
    rw [equal]
    cases slotFive <;> exact side z hz
  · exact general

#print axioms registered_completion
#print axioms registered_seed
end E107FixedSwapRegistered
