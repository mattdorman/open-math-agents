import ChordRepairHexagons
import WallSideInterpolation
import ManyWedgeWall

/-! # A chord-supported hexagon gains the moving vertex

The anchors are labeled 1 on the left and 0 on the right. The mover
rises across their open chord, changing the oriented triple
(left, mover, right) from positive to negative. For each of the three
triggered hexagons the mover and its six named stationary vertices
form a convex seven at the second endpoint only.
-/
namespace E107ChordRepair
open Finset SignType E107RationalWall E107RealWallEdge E107RealWallGeometry
open E107WallInterpolation (place old_turn)
open E107MutationSaturation (Point)
open E107SeedRepair (Fits Word)
open E107SeedFamily (I)
open scoped Classical

/-- A supporting stationary chord gives a replacement at this very
wall: the four flank labels in the core are preserved. -/
theorem supported_core_gains {m : ℕ} {a b c : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    {K : Finset (Fin m)} (sep : Disjoint K {a,b,c}) (four : K.card=4)
    (hex : Polygon b (x,y,v) (insert a (insert c K)))
    (side : ∀ i ∈ K, turn b false (x,y,v) a c i<0) :
    (K ∪ {a,b,c}).card=7 ∧ InConvexPosition x (height b true (x,y,v)) (K ∪ {a,b,c}) ∧
      ¬InConvexPosition x y (K ∪ {a,b,c}) := by
  obtain ⟨p,q,wall,signs,old,new⟩ := rational_model order ab bc rise positive single
  have nonempty : K.Nonempty := card_pos.mp (by omega)
  have three : ({a,b,c}:Finset (Fin m)).card=3 := by simp [ab.ne,bc.ne,(ab.trans bc).ne]
  have count : (K ∪ {a,b,c}).card=7 := by rw [card_union_of_disjoint sep,four,three]
  have rationalSide (i : Fin m) (hi : i∈K) : E107AdjacentHull.area (p a) (p c) (p i)<0 :=
    sign_eq_neg_one_iff.mp ((signs a c i).symm.trans (sign_neg (side i hi)))
  have core := (E107OppositeWallEdge.competing_core_iff wall (subset_univ K) sep nonempty).mpr
    ⟨(old _).mp hex,rationalSide⟩
  have gain := (E107MutationWall.switch_core wall.before wall.after wall.single three sep
    (subset_univ _) nonempty).mpr core
  have post := (new _).mpr gain
  have pre := mt (old _).mp core.2
  refine ⟨count,?_,?_⟩
  · apply (polygon_iff_convex b x (height b true (x,y,v)) v _ count order ?_).mp post
    intro i j k ij ik jk
    simpa [turn,height] using (E107ManyWedgeWall.regular single i j k ij ik jk).2
  · exact mt (polygon_iff_convex b x y v _ count order
      (fun i j k ij ik jk => (E107ManyWedgeWall.regular single i j k ij ik jk).1)).mpr pre

private theorem old_polygon {m n : ℕ} (b : Fin m) (x y : Fin m → ℝ) (v : ℝ) (f : Fin n → Fin m)
    (convex : ConvexIndependent ℝ (place x y ∘ f)) : Polygon b (x,y,v) (univ.image f) := by
  have mem {i : Fin m} (hi : i∈univ.image f) : place x y i∈Set.range (place x y ∘ f) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j,rfl⟩
  intro i hi j hj k hk l hl
  simpa only [old_turn,E107QuartetNecessity.four] using
    E107QuartetNecessity.nonnegative convex.range (mem hi) (mem hj) (mem hk) (mem hl)

def repairSet {m : ℕ} (f : I ↪ Fin m) (b : Fin m) (g : Gate) : Finset (Fin m) :=
  (univ.image (four g)).map f ∪ {f 1,b,f 0}

theorem gain_at_bit {m : ℕ} (f : I ↪ Fin m) (b : Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<b) (bc : b<f 0) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) (f 1) b (f 0)) (single : Single b (x,y,v) {f 1,b,f 0})
    (away : ∀ i, f i≠b) {w : Word} (fit : Fits (place x y ∘ f) w) (g : Gate) (on : w (trigger g)=true) :
    (repairSet f b g).card=7 ∧ InConvexPosition x (height b true (x,y,v)) (repairSet f b g) ∧
      ¬InConvexPosition x y (repairSet f b g) := by
  let K := (univ.image (four g)).map f
  obtain ⟨convex,above⟩ := anchored_hexagon fit g on
  obtain ⟨_,_,setEq,num,apart⟩ := layout g
  have hexSet : univ.image (f ∘ corners g) = insert (f 1) (insert (f 0) K) := by
    calc
      _ = (univ.image (corners g)).map f := by simp only [map_eq_image,image_image,Function.comp_def]
      _ = _ := by rw [setEq,map_insert,map_insert]
  change (K ∪ {f 1,b,f 0}).card=7 ∧ _
  apply supported_core_gains order ab bc rise positive single
  · apply disjoint_left.mpr
    intro i inside boundary
    obtain ⟨j,jm,rfl⟩ := mem_map.mp inside
    obtain ⟨s,_,rfl⟩ := mem_image.mp jm
    rcases mem_insert.mp boundary with eq|rest
    · exact (apart s).2 (f.injective eq)
    · rcases mem_insert.mp rest with eq|last
      · exact away _ eq
      · exact (apart s).1 (f.injective (mem_singleton.mp last))
  · exact (card_map f).trans num
  · rw [←hexSet]
    exact old_polygon b x y v (f ∘ corners g) convex
  · intro r hr
    obtain ⟨j,jm,rfl⟩ := mem_map.mp hr
    obtain ⟨s,_,rfl⟩ := mem_image.mp jm
    rw [old_turn]
    have swap (a c u : Point) : E107MutationSaturation.orient a c u = -E107MutationSaturation.orient c a u :=
      by unfold E107MutationSaturation.orient; ring
    rw [swap]; exact neg_lt_zero.mpr (above s)

/-- Across the upward wall, one of the three changed guard signs gives
a genuine gain independently of the old points or their crossing count. -/
theorem real_replacement {m : ℕ} (f : I ↪ Fin m) (b : Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<b) (bc : b<f 0) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) (f 1) b (f 0)) (single : Single b (x,y,v) {f 1,b,f 0})
    (away : ∀ i, f i≠b) {w : Word} (fit : Fits (place x y ∘ f) w) (on : Active w) :
    ∃ S : Finset (Fin m), S.card=7 ∧ {f 1,b,f 0}⊆S ∧
      InConvexPosition x (height b true (x,y,v)) S ∧ ¬InConvexPosition x y S := by
  obtain ⟨g,active⟩ := select on
  obtain ⟨size,after,before⟩ := gain_at_bit f b order ab bc rise positive single away fit g active
  exact ⟨repairSet f b g,size,subset_union_right,after,before⟩

private theorem stationary_seven {m : ℕ} (f : I ↪ Fin m) (b : Fin m) (x y : Fin m → ℝ) (v : ℝ)
    (away : ∀ i, f i≠b) {u : Fin 7 → I} (convex : ConvexIndependent ℝ ((place x y ∘ f) ∘ u)) :
    ∃ S : Finset (Fin m), S.card=7 ∧ InConvexPosition x (height b true (x,y,v)) S := by
  classical
  let S := univ.image (f ∘ u)
  have inj : Function.Injective (f ∘ u) := fun i j eq => convex.injective (congrArg (place x y) eq)
  have eq : (vertices x (height b true (x,y,v)) S : Set Point)=Set.range ((place x y ∘ f) ∘ u) := by
    change (S.image (place x (height b true (x,y,v))) : Set Point)=_
    simp only [S,image_image,Function.comp_def,E107WallInterpolation.fixed x y v (away _)]
    simp
  refine ⟨S,by simp [S,card_image_of_injective _ inj],?_⟩
  unfold InConvexPosition
  rw [eq]
  exact convex.range

/-- Any post-wall drawing without a heptagon must turn off all five
stationary repair bits and all three chord repair bits. -/
theorem eight_bits_off {m : ℕ} (f : I ↪ Fin m) (b : Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<b) (bc : b<f 0) (rise : y b<v)
    (positive : 0<turn b false (x,y,v) (f 1) b (f 0)) (single : Single b (x,y,v) {f 1,b,f 0})
    (away : ∀ i, f i≠b) {w : Word} (fit : Fits (place x y ∘ f) w)
    (absent : ¬∃ S : Finset (Fin m), S.card=7 ∧ InConvexPosition x (height b true (x,y,v)) S) :
    (∀ a : E107SeedRepair.Repair, w (E107SeedRepair.trigger a)=false) ∧ w 6=false ∧ w 8=false ∧ w 9=false := by
  have noChord : ¬Active w := by
    intro on
    obtain ⟨S,size,_,after,_⟩ := real_replacement f b order ab bc rise positive single away fit on
    exact absent ⟨S,size,after⟩
  have noPure := E107SeedRepair.no_trigger fit (by
    rintro ⟨u,convex⟩
    exact absent (stationary_seven f b x y v away convex))
  exact ⟨noPure,Bool.eq_false_iff.mpr (fun h => noChord (Or.inl h)),
    Bool.eq_false_iff.mpr (fun h => noChord (Or.inr (Or.inl h))),
    Bool.eq_false_iff.mpr (fun h => noChord (Or.inr (Or.inr h)))⟩

#print axioms supported_core_gains
#print axioms gain_at_bit
#print axioms real_replacement
#print axioms eight_bits_off
end E107ChordRepair
