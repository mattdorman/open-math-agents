import OneCrossingProfiles

/-! # Transferring a one-crossing post-wall exclusion to the real endpoints

The crossing incidences depend only on stationary points. Any forced
post-wall heptagon containing an old point survives at the first endpoint.
A positive-crossing exclusion can therefore be combined with the checked
zero-crossing theorem.
-/
namespace E107OneCrossing
open Finset EuclideanGeometry E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107ZeroCrossing (Label Wing Extra FixedRows Ordinary Above Below NoCross Witness)
open E107ZeroCrossingSeed (MatchesSeed)
open E107MutationSaturation (Point orient)
open E107JointInsertion (Rule)
open E107RegisteredInsertion (coordinates)

def StationaryCondition (P : (Label → Point) → Prop) : Prop :=
  ∀ p q, (∀ i : Label, i≠19 → q i=p i) → P p → P q

def PostUnder (P : (Label → Point) → Prop) (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → FlankOrders p → P p → Witness p

theorem old_fixed {i : Label} (hi : Extra i) : i≠19 := by rintro rfl; exact (by decide : ¬Extra 19) hi
theorem flank_fixed {i : Label} (hi : Wing i) : i≠19 := by rintro rfl; exact (by decide : ¬Wing 19) hi

theorem same_crossings {p q : Label → Point} (same : ∀ i : Label, i≠19 → q i=p i) {r z : Label}
    (wr : Wing r) (ez : Extra z) : Crosses q r z ↔ Crosses p r z := by
  simp only [Crosses,same 0 (by decide),same 1 (by decide),same r (flank_fixed wr),same z (old_fixed ez)]

theorem count_stays : StationaryCondition AtMostOne := by
  intro p q same one
  apply at_most_one_iff.mpr
  intro r z s w wr ez x ws ew y
  exact at_most_one_iff.mp one r z s w wr ez ((same_crossings same wr ez).mp x)
    ws ew ((same_crossings same ws ew).mp y)

theorem positive_stays : StationaryCondition (fun p => AtMostOne p ∧ ¬NoCross p) := by
  intro p q same data
  constructor
  · exact count_stays p q same data.1
  · intro missed
    apply data.2
    intro r z wr ez
    exact Classical.byContradiction (fun crossed => ((same_crossings same wr ez).mpr crossed) (missed r z wr ez))

/-- A stationary condition and a geometric post-wall certificate yield
a common seven-label set in the two ordinary drawings. -/
theorem survives_under {rules : List (Rule 33)} {P : (Label → Point) → Prop}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19
      (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 rules)
    (force : PostUnder P rules) (stable : StationaryCondition P)
    {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f)) (allowed : P (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S := by
  classical
  let h := height (f 19) true (x,y,v)
  let p := place x y ∘ f
  let q := place x h ∘ f
  have same (i : Label) (ne : i≠19) : q i=p i := E107WallInterpolation.fixed x y v (f.injective.ne ne)
  have seed' : MatchesSeed q := by
    intro i j k si sj sk nz
    rw [same i (fun eq=>by subst i; exact si.false),same j (fun eq=>by subst j; exact sj.false),
      same k (fun eq=>by subst k; exact sk.false)]
    exact seed _ _ _ si sj sk nz
  have rows : FixedRows rules q := E107ManyWedgeWall.after_signs checked f order ab bc rise positive single
    (E107ManyWedgeWall.matches_stationary_of_type checked _ seed)
  have gp : Ordinary q := by
    intro i j k ij ik jk
    exact (new_turn (f 19) x y v ..) ▸ (E107ManyWedgeWall.regular single _ _ _
      (f.injective.ne ij) (f.injective.ne ik) (f.injective.ne jk)).2
  have lo' : Below q := by
    intro i ex
    rw [same 0 (by decide),same 1 (by decide),same i (old_fixed ex)]
    exact lo i ex
  obtain ⟨g,_,new,convex⟩ := force q rows gp (E107ZeroCrossingSeed.above_of_seed seed') lo'
    (flank_orders_of_seed seed') (stable p q same allowed)
  obtain ⟨T,count,⟨i,im,ex⟩,ind⟩ := E107JointInsertion.label_witness (base:=20) new convex
  let S := T.map f
  have seven : S.card=7 := by simpa only [S,card_map] using count
  have images : vertices x h S=T.image q := by
    change (T.map f).image (place x h)=T.image (place x h ∘ f)
    simp only [map_eq_image,image_image,Function.comp_def]
  have after : InConvexPosition x h S := by unfold InConvexPosition; rwa [images]
  have polygon := (polygon_iff_convex (f 19) x h v S seven order (by
    intro i j k ij ik jk
    simpa [turn,height,h] using (E107ManyWedgeWall.regular single i j k ij ik jk).2)).mpr after
  have mem : f i∈S := mem_map_of_mem f im
  have before := survives_with_old order ab bc rise positive single (f.injective.ne (old_fixed ex))
    ((old_turn (f 19) x y v ..).symm ▸ lo i ex) mem polygon
  refine ⟨S,map_subset_map.mpr (subset_univ T),⟨i,ex,mem⟩,seven,?_,after⟩
  exact (polygon_iff_convex (f 19) x y v S seven order
    (fun i j k ij ik jk => (E107ManyWedgeWall.regular single i j k ij ik jk).1)).mp before

theorem at_most_one_survives {rules : List (Rule 33)}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19
      (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 rules)
    (force : PositivePost rules) {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f)) (one : AtMostOne (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S := by
  by_cases empty : NoCross (place x y ∘ f)
  · exact E107ZeroCrossingSeed.zero_crossing_survives f order ab bc rise positive single seed lo empty
  · exact survives_under checked (fun p given gp hi low os h => force p given gp hi low os h.1 h.2)
      positive_stays f order ab bc rise positive single seed lo ⟨one,empty⟩

theorem registered_segments (p : Label → ℝ²) (r z : Label) :
    Crosses (coordinates ∘ p) r z ↔ Crosses p r z := by
  have mapped (u w : ℝ²) : coordinates '' openSegment ℝ u w=openSegment ℝ (coordinates u) (coordinates w) :=
    image_openSegment ℝ coordinates.toLinearMap.toAffineMap u w
  unfold Crosses
  simp only [Function.comp_apply,←mapped,Set.disjoint_image_iff coordinates.injective]

theorem registered_count (p : Label → ℝ²) : crossings (coordinates ∘ p) = crossings p := by
  ext ⟨r,z⟩
  simp only [mem_crossings,registered_segments]

theorem registered_sorted {rules : List (Rule 33)} (force : SortedPost rules) (p : Label → ℝ²)
    (given : FixedRows rules (coordinates ∘ p)) (gp : Ordinary (coordinates ∘ p))
    (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p)) (one : AtMostOne p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  have low : AtMostOne (coordinates ∘ p) := by change (crossings _).card≤1; rwa [registered_count]
  obtain ⟨g,_,new,heptagon⟩ := unordered_of_sorted force _ given gp hi lo low
  exact E107JointInsertion.registered_witness (base:=20) new heptagon

theorem registered_at_most_one {rules : List (Rule 33)} (force : PositivePost rules) (p : Label → ℝ²)
    (given : FixedRows rules (coordinates ∘ p))
    (zeroRows : FixedRows E107ZeroCrossingSources.rules (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (seed : MatchesSeed (coordinates ∘ p))
    (lo : Below (coordinates ∘ p)) (one : AtMostOne p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  have hi := E107ZeroCrossingSeed.above_of_seed seed
  by_cases empty : NoCross (coordinates ∘ p)
  · exact E107ZeroCrossing.registered_post E107ZeroCrossingSeed.ordered_post p zeroRows gp hi lo empty
  · have low : AtMostOne (coordinates ∘ p) := by change (crossings _).card≤1; rwa [registered_count]
    obtain ⟨g,_,new,heptagon⟩ := force _ given gp hi lo (flank_orders_of_seed seed) low empty
    exact E107JointInsertion.registered_witness (base:=20) new heptagon

#print axioms survives_under
#print axioms at_most_one_survives
#print axioms registered_count
#print axioms registered_sorted
#print axioms registered_at_most_one
end E107OneCrossing
