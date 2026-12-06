import WedgeTenWall
import FixedSwapRegistered
import OppositeWallEdge

/-! # The legal five- and ten-observer obstructions in the registered plane -/
namespace E107WedgeTen
open Finset EuclideanGeometry E107RegisteredInsertion E107FixedSwapRegistered E107OldChainCriterion
open E107MutationSaturation (Point)
open E107MutationWall E107OppositeWallEdge
open scoped Classical
noncomputable section

/-- The finite seven-point predicate used for the wedge examples agrees
with the original Erdős 107 predicate on the Euclidean coordinate image. -/
theorem registered_iff (P : Finset Point) :
    HasConvexNGon 7 ((P.map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) ↔ HasSeven P := by
  classical
  constructor
  · rintro ⟨K,sz,inside,ind⟩
    let h : ↥(K : Set ℝ²) → Point := fun z=>coordinates z.val
    have old : ConvexIndependent ℝ ((↑) : ↥(K : Set ℝ²) → ℝ²) :=
      convexIndependent_set_iff_notMem_convexHull_sdiff.mpr ind
    have mapped : ConvexIndependent ℝ h := by
      intro U j member
      apply old U j
      have eq : h '' U = coordinates.toLinearMap '' (((↑) : ↥(K:Set ℝ²) → ℝ²) '' U) := by
        rw [Set.image_image];rfl
      rw [eq,←coordinates.toLinearMap.image_convexHull] at member
      obtain ⟨z,hz,same⟩:=member
      exact coordinates.injective same ▸ hz
    let H := K.map coordinates.toEmbedding
    have ranges : Set.range h = (H : Set Point) := by
      ext z
      constructor
      · rintro ⟨k,rfl⟩;exact mem_map_of_mem coordinates.toEmbedding k.property
      · rintro hz;obtain ⟨k,hk,rfl⟩:=mem_map.mp hz;exact ⟨⟨k,hk⟩,rfl⟩
    refine ⟨H,?_,by simpa only [H,card_map] using sz,ranges ▸ mapped.range⟩
    intro z hz
    obtain ⟨k,hk,rfl⟩:=mem_map.mp hz
    obtain ⟨x,hx,eq⟩:=mem_map.mp (inside hk)
    change coordinates k ∈ P
    change coordinates.symm x = k at eq
    rwa [←eq,coordinates.apply_symm_apply]
  · rintro ⟨H,sub,sz,ind⟩
    exact registered_output sz (fun z hz => mem_map_of_mem coordinates.symm.toEmbedding (sub hz)) ind

theorem registered_ten :
    HasConvexNGon 7 ((((drawingLabels ten).image priorPt).map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) ∧
    ¬HasConvexNGon 7 ((((drawingLabels ten).image pt).map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) :=
  ⟨(registered_iff _).mpr ten_lose.2.2.1,mt (registered_iff _).mp ten_lose.2.2.2⟩

theorem registered_five :
    HasConvexNGon 7 ((((drawingLabels five).image priorPt).map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) ∧
    ¬HasConvexNGon 7 ((((drawingLabels five).image pt).map coordinates.symm.toEmbedding : Finset ℝ²) : Set ℝ²) :=
  ⟨(registered_iff _).mpr five_lose.2.2.1,mt (registered_iff _).mp five_lose.2.2.2⟩

private def integerAt (post : Bool) := if post then afterPoint else beforePoint
private def rationalPoint (post : Bool) (i : I) : E107AdjacentHull.Point :=
  (((integerAt post i).1 : ℚ), ((integerAt post i).2 : ℚ))
private def ar (post : Bool) (i j k : I) :=
  zdet (integerAt post i) (integerAt post j) (integerAt post k)
private theorem determinant_value (post : Bool) (i j k : I) :
    E107AdjacentHull.area (rationalPoint post i) (rationalPoint post j) (rationalPoint post k) =
      (ar post i j k : ℚ) := by
  simp [rationalPoint,E107AdjacentHull.area,ar,zdet]

set_option maxHeartbeats 0 in
private theorem fixed_abscissae : ∀ i : I, (beforePoint i).1=(afterPoint i).1 := by decide +kernel

def placement (post : Bool) : I ↪ E107AdjacentHull.Point where
  toFun := rationalPoint post
  inj' := by
    intro i j same
    have h:=congrArg Prod.fst same
    change ((integerAt post i).1 : ℚ)=((integerAt post j).1 : ℚ) at h
    have h' : (integerAt post i).1=(integerAt post j).1 := by exact_mod_cast h
    apply vertical_data.1
    cases post
    · simpa only [integerAt,Bool.false_eq_true,if_false,fixed_abscissae] using h'
    · exact h'

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem signed : ∀ i j k : I,i≠j → i≠k → j≠k →
    if ({i,j,k} : Finset I)={1,32,0} then ar false i j k * ar true i j k < 0
    else 0 < ar false i j k * ar true i j k := by decide +kernel

/-- Every restriction retaining the anchors and the moving vertex gives
an actual one-point vertical flip under the project's geometric definition. -/
theorem legal_on (M : Finset I) (vertices : ({1,32,0} : Finset I) ⊆ M) :
    VerticalFlip (placement false) (placement true) M 1 32 0 := by
  have nz {i j k} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      ar false i j k * ar true i j k ≠ 0 := by
    have h:=signed i j k ij ik jk
    split at h <;> first | exact h.ne | exact h.ne'
  have general (post : Bool) : General (placement post) M := by
    intro p hp q hq r hr pq pr qr
    obtain ⟨i,_,rfl⟩:=mem_map.mp hp
    obtain ⟨j,_,rfl⟩:=mem_map.mp hq
    obtain ⟨k,_,rfl⟩:=mem_map.mp hr
    have h:=mul_ne_zero_iff.mp (nz (fun e=>pq (congrArg _ e)) (fun e=>pr (congrArg _ e)) (fun e=>qr (congrArg _ e)))
    change E107AdjacentHull.area (rationalPoint post i) (rationalPoint post j) (rationalPoint post k)≠0
    rw [determinant_value]
    exact_mod_cast (by cases post <;> first | exact h.1 | exact h.2 : ar post i j k≠0)
  refine ⟨general false,general true,?_,vertices,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  · intro i _ j _ k _ ij ik jk
    have h:=signed i j k ij ik jk
    change if _ then E107AdjacentHull.area (rationalPoint false i) (rationalPoint false j) (rationalPoint false k) *
      E107AdjacentHull.area (rationalPoint true i) (rationalPoint true j) (rationalPoint true k)<0
      else 0<E107AdjacentHull.area (rationalPoint false i) (rationalPoint false j) (rationalPoint false k) *
        E107AdjacentHull.area (rationalPoint true i) (rationalPoint true j) (rationalPoint true k)
    simp only [determinant_value]
    split at h <;> rename_i cond <;> simp only [cond,ite_true,ite_false] <;> exact_mod_cast h
  · intro i _ ne
    change rationalPoint true i=rationalPoint false i
    simp [rationalPoint,integerAt,beforePoint,ne]

theorem legal_restriction (A : Finset I) :
    VerticalFlip (placement false) (placement true) (drawingLabels A) 1 32 0 := by
  apply legal_on
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact mem_insert_of_mem (mem_union_left _ (by decide +kernel : (1:I)∈seedLabels))
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_union_left _ (by decide +kernel : (0:I)∈seedLabels))

#print axioms registered_five
#print axioms registered_ten
#print axioms legal_restriction
end
end E107WedgeTen
