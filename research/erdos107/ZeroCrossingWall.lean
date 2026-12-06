import ZeroCrossingGeometry

/-! # A single real wall with seventeen fixed flanks and thirteen free points

Only stationary turns of the two anchors and the seventeen flanks are
prescribed. All segment tests take place in the original drawing. The
witness is a single set of seven labels, convex before and after the
moving point crosses the anchor line.
-/
namespace E107ZeroCrossing
open Finset E107WallInterpolation E107RealWallEdge E107RationalWall E107RealWallGeometry
open E107JointInsertion (Rule)
open E107MutationSaturation (Point orient)
open scoped Classical

theorem survives {rules : List (Rule 33)} {ref : Label → Label → Label → ℤ}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19 ref 20 rules) (force : OrderedPost rules)
    {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 19) (bc : f 19 < f 0) (rise : y (f 19)<v)
    (positive : 0 < turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (pattern : E107ManyWedgeWall.MatchesStationary 0 1 19 20 rules (place x y ∘ f))
    (hi : Above (place x y ∘ f)) (lo : Below (place x y ∘ f)) (empty : NoCross (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S := by
  classical
  let h := height (f 19) true (x,y,v)
  let p := place x y ∘ f
  let q := place x h ∘ f
  have same (i : Label) (ne : i≠19) : q i=p i := fixed x y v (f.injective.ne ne)
  have old (z : Label) (ex : Extra z) : z≠19 := by rintro rfl; exact (by decide : ¬Extra 19) ex
  have flank (r : Label) (wr : Wing r) : r≠19 := by rintro rfl; exact (by decide : ¬Wing 19) wr
  have c := same 0 (by decide)
  have a := same 1 (by decide)
  have fixedSigns : FixedRows rules q := E107ManyWedgeWall.after_signs checked f order ab bc rise positive single pattern
  have gp : Ordinary q := by
    intro i j k ij ik jk
    exact (new_turn (f 19) x y v ..) ▸ (E107ManyWedgeWall.regular single _ _ _
      (f.injective.ne ij) (f.injective.ne ik) (f.injective.ne jk)).2
  have high : Above q := by
    intro r wr
    rw [c,a,same r (flank r wr)]
    exact hi r wr
  have low : Below q := by
    intro z ex
    rw [c,a,same z (old z ex)]
    exact lo z ex
  have now : NoCross q := by
    intro r z wr ex
    rw [c,a,same r (flank r wr),same z (old z ex)]
    exact empty r z wr ex
  obtain ⟨g,_,new,ind⟩ := unordered_post force q fixedSigns gp high low now
  obtain ⟨T,sz,⟨i,im,ex⟩,convex⟩ := E107JointInsertion.label_witness (base:=20) new ind
  let S := T.map f
  have seven : S.card=7 := by simpa only [S,card_map] using sz
  have imageEq : vertices x h S = T.image q := by
    change (T.map f).image (place x h) = T.image (place x h ∘ f)
    simp only [map_eq_image,image_image,Function.comp_def]
  have afterGeom : InConvexPosition x h S := by unfold InConvexPosition; rwa [imageEq]
  have afterPoly := (polygon_iff_convex (f 19) x h v S seven order (by
    intro i j k ij ik jk
    simpa [turn,height,h] using (E107ManyWedgeWall.regular single i j k ij ik jk).2)).mpr afterGeom
  have mem : f i∈S := mem_map_of_mem f im
  have before := survives_with_old order ab bc rise positive single (f.injective.ne (old i ex))
    ((old_turn (f 19) x y v ..).symm ▸ lo i ex) mem afterPoly
  refine ⟨S,map_subset_map.mpr (subset_univ T),⟨i,ex,mem⟩,seven,?_,afterGeom⟩
  exact (polygon_iff_convex (f 19) x y v S seven order
    (fun i j k ij ik jk => (E107ManyWedgeWall.regular single i j k ij ik jk).1)).mp before

#print axioms survives
end E107ZeroCrossing
