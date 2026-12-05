import WedgeWallPattern
import WedgeInsertionGeometry

/-! # A surviving seven after any further opposite-side insertion

Only stationary signs of the original wedge drawing are prescribed.
The interpolation theorem supplies all rule comparisons through the
moving vertex. The extra point may be anywhere on the opposite side
in general position. The same seven real labels are convex at both
ends of the legal wall.
-/
namespace E107WedgeWallLift
open Finset E107WallInterpolation E107RationalWall E107RealWallEdge E107RealWallGeometry
open E107MutationSaturation (Point orient)
open E107WedgeInsertion (Label Retained)
open E107WedgeWallPattern (MatchesStationary)
open scoped Classical

/-- The six partners of the additional old point always come from the
retained 27 labels of the certificate; the three unused flank labels
need no orientation constraints. -/
theorem old_insertion_survives {m} (f : Label ↪ Fin m) (e : Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 29) (bc : f 29 < f 0) (rise : y (f 29)<v)
    (positive : 0 < turn (f 29) false (x,y,v) (f 1) (f 29) (f 0))
    (single : Single (f 29) (x,y,v) {f 1,f 29,f 0})
    (pattern : MatchesStationary (place x y ∘ f)) (fresh : ∀ i, e≠f i)
    (below : turn (f 29) false (x,y,v) (f 0) (f 1) e < 0) :
    ∃ S ⊆ insert e ((univ.filter Retained).map f), e∈S ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 29) true (x,y,v)) S := by
  classical
  let b:=f 29
  let z:=height b true (x,y,v)
  let q:=place x z
  have regular (i j k : Fin m) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      turn b false (x,y,v) i j k ≠ 0 ∧ turn b true (x,y,v) i j k ≠ 0 := by
    have sign:=single i j k ij ik jk
    have ne : turn b false (x,y,v) i j k * turn b true (x,y,v) i j k ≠ 0 := by
      change (if _ then _ else _) at sign
      split at sign <;> first | exact sign.ne | exact sign.ne'
    exact mul_ne_zero_iff.mp ne
  have off : E107WedgeInsertion.OffRetained (q ∘ f) (q e) := by
    intro i j _ _ ij
    exact (new_turn b x y v _ _ _) ▸ (regular (f i) (f j) e
      (f.injective.ne ij) (fresh i).symm (fresh j).symm).2
  have oldSide : orient (q (f 0)) (q (f 1)) (q e) < 0 := by
    dsimp only [q,z,b]
    rw [fixed x y v (f.injective.ne (by decide : (0:Label)≠29)),
      fixed x y v (f.injective.ne (by decide : (1:Label)≠29)),fixed x y v (fresh 29),←old_turn (f 29) x y v]
    exact below
  have matchAll : E107WedgeInsertion.Matches (q ∘ f) :=
    E107WedgeWallPattern.after_signs f order ab bc rise positive single pattern
  obtain ⟨g,_,kept,ind⟩ := E107WedgeInsertion.insertion_supported matchAll off oldSide
  let chosen : Fin 7 → Fin m := Fin.snoc (fun i => f (g i)) e
  let S:=univ.image chosen
  have pointwise : q ∘ chosen = Fin.snoc (fun i => q (f (g i))) (q e) := by
    funext i
    cases i using Fin.lastCases <;> simp only [chosen,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  have convex : ConvexIndependent ℝ (q ∘ chosen) := pointwise ▸ ind
  have inject : Function.Injective chosen := fun _ _ same=>convex.injective (congrArg q same)
  have count : S.card=7 := by simp [S,card_image_of_injective _ inject]
  have incl : S⊆insert e ((univ.filter Retained).map f) := by
    intro j hj
    obtain ⟨i,_,rfl⟩:=mem_image.mp hj
    cases i using Fin.lastCases with
    | last => simpa only [chosen,Fin.snoc_last] using (mem_insert_self e ((univ.filter Retained).map f))
    | cast i =>
      apply mem_insert_of_mem
      simpa only [chosen,Fin.snoc_castSucc] using mem_map_of_mem f (mem_filter.mpr ⟨mem_univ _,kept i⟩)
  have membership : e∈S := by
    apply mem_image.mpr
    exact ⟨Fin.last 6,mem_univ _,Fin.snoc_last ..⟩
  have rangeEq : (vertices x z S : Set Point) = Set.range (q ∘ chosen) := by
    change (↑((univ.image chosen).image q) : Set Point) = _
    rw [image_image]
    simp only [coe_image,coe_univ,Set.image_univ,Function.comp_def]
  have afterGeom : InConvexPosition x z S := by
    unfold InConvexPosition
    rw [rangeEq]
    exact convex.range
  have afterPoly := (polygon_iff_convex b x z v S count order (by
    intro i j k ij ik jk
    simpa [turn,height,z] using (regular i j k ij ik jk).2)).mpr afterGeom
  have before := survives_with_old order ab bc rise positive single (fresh 29) below membership afterPoly
  exact ⟨S,incl,membership,count,(polygon_iff_convex b x y v S count order
    (fun i j k ij ik jk=>(regular i j k ij ik jk).1)).mp before,afterGeom⟩

#print axioms old_insertion_survives
end E107WedgeWallLift
