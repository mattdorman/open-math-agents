import JointWedgeWallPattern

/-! # Two opposite-side points with nine fixed observers at a real wall

Only stationary orientations are prescribed. Either of the new vertices
may supply the particular surviving heptagon, and their relative angles
and the locations of their secants are unrestricted in general position.
-/
namespace E107JointWedgeWallLift
open Finset E107WallInterpolation E107RationalWall E107RealWallEdge E107RealWallGeometry
open E107JointWedgeCertificate (Label base)
open E107JointWedgeWallPattern (MatchesStationary)
open E107MutationSaturation (Point orient)
open scoped Classical

/-- There is a single seven-label subset convex at both real drawings, and
it contains at least one of the two arbitrary opposite-side insertions. -/
theorem two_insertions_survive {m} (f : Label ↪ Fin m) {x y : Fin m→ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 28) (bc : f 28 < f 0) (rise : y (f 28)<v)
    (positive : 0 < turn (f 28) false (x,y,v) (f 1) (f 28) (f 0))
    (single : Single (f 28) (x,y,v) {f 1,f 28,f 0})
    (pattern : MatchesStationary (place x y ∘ f))
    (left : turn (f 28) false (x,y,v) (f 0) (f 1) (f 29) < 0)
    (right : turn (f 28) false (x,y,v) (f 0) (f 1) (f 30) < 0) :
    ∃ S ⊆ univ.map f, (f 29∈S ∨ f 30∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 28) true (x,y,v)) S := by
  classical
  let b:=f 28
  let z:=height b true (x,y,v)
  let q:=place x z
  have regular (i j k : Fin m) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      turn b false (x,y,v) i j k≠0 ∧ turn b true (x,y,v) i j k≠0 := by
    have h:=single i j k ij ik jk
    have ne : turn b false (x,y,v) i j k * turn b true (x,y,v) i j k ≠ 0 := by
      change (if _ then _ else _) at h
      split at h <;> first | exact h.ne | exact h.ne'
    exact mul_ne_zero_iff.mp ne
  have available : E107JointWedgeCertificate.RegularExtras (q ∘ f) := by
    intro i j k ij ik jk _
    exact (new_turn b x y v _ _ _) ▸ (regular _ _ _ (f.injective.ne ij) (f.injective.ne ik) (f.injective.ne jk)).2
  have past (i : Label) (other : i≠28) (below : turn b false (x,y,v) (f 0) (f 1) (f i)<0) :
      orient (q (f 0)) (q (f 1)) (q (f i))<0 := by
    dsimp only [q,z,b]
    rw [fixed x y v (f.injective.ne (by decide : (0:Label)≠28)),
      fixed x y v (f.injective.ne (by decide : (1:Label)≠28)),fixed x y v (f.injective.ne other),
      ← old_turn (f 28) x y v]
    exact below
  have agrees : E107JointWedgeCertificate.Matches (q ∘ f) :=
    E107JointWedgeWallPattern.after_signs f order ab bc rise positive single pattern
  obtain ⟨g,_,newLabel,ind⟩ := E107JointWedgeCertificate.joint_post agrees available
    (past 29 (by decide) left) (past 30 (by decide) right)
  obtain ⟨T,sz,⟨i,im,big⟩,convex⟩ := E107JointInsertion.label_witness newLabel ind
  let S:=T.map f
  have count : S.card=7 := by simpa only [S,card_map] using sz
  have imageEq : vertices x z S = T.image (q ∘ f) := by
    change (T.map f).image q = T.image (q ∘ f)
    simp only [map_eq_image,image_image,Function.comp_def]
  have afterGeom : InConvexPosition x z S := by
    unfold InConvexPosition
    rwa [imageEq]
  have afterPoly := (polygon_iff_convex b x z v S count order (by
    intro a c d ac ad cd
    simpa [turn,height,z] using (regular a c d ac ad cd).2)).mpr afterGeom
  have mem : f i∈S := mem_map_of_mem f im
  have which : i=29 ∨ i=30 := by
    have hi:=i.isLt
    change 29 ≤ i.val at big
    by_cases eq:i.val=29
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext (by change i.val=30;omega))
  have oldSide : turn b false (x,y,v) (f 0) (f 1) (f i)<0 := by
    rcases which with h|h
    · simpa only [h] using left
    · simpa only [h] using right
  have fresh : f i≠b := f.injective.ne (show i≠28 from fun h=>by subst i;exact (by decide : ¬ 29 ≤ (28:Label).val) big)
  have before := survives_with_old order ab bc rise positive single fresh oldSide mem afterPoly
  refine ⟨S,map_subset_map.mpr (subset_univ T),which.elim (fun h=>Or.inl (h ▸ mem)) (fun h=>Or.inr (h ▸ mem)),count,?_,afterGeom⟩
  exact (polygon_iff_convex b x y v S count order (fun i j k ij ik jk=>(regular i j k ij ik jk).1)).mp before

#print axioms two_insertions_survive
end E107JointWedgeWallLift
