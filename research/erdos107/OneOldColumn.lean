import OneCrossingWall

/-! # All crossings may be incident to one old point

Only the other twelve old rays are sorted. The marked point has no
prescribed angular rank, anchor signs, or number of crossed flanks.
-/
namespace E107OneOldColumn
open Finset EuclideanGeometry E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107JointInsertion (Rule)
open E107RegisteredInsertion (coordinates)
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation

def OneColumn {V : Type*} [AddCommMonoid V] [Module ℝ V] (p : Label → V) : Prop :=
  ∃ e, Extra e ∧ ∀ r z, Wing r → Extra z → z≠e → ¬Crosses p r z

theorem of_at_most_one {V : Type*} [AddCommMonoid V] [Module ℝ V] {p : Label → V}
    (one : AtMostOne p) : OneColumn p := by
  by_cases hit : (crossings p).Nonempty
  · obtain ⟨⟨s,e⟩,hm⟩ := hit
    obtain ⟨ws,ee,cross⟩ := mem_crossings.mp hm
    exact ⟨e,ee,fun r z wr ez ne found => ne ((at_most_one_iff.mp one r z s e wr ez found ws ee cross).2)⟩
  · exact ⟨20,by decide,fun r z wr ez _ cross => hit ⟨(r,z),mem_crossings.mpr ⟨wr,ez,cross⟩⟩⟩

theorem crossing_bound {V : Type*} [AddCommMonoid V] [Module ℝ V] {p : Label → V}
    (only : OneColumn p) : (crossings p).card≤17 := by
  classical
  obtain ⟨e,_,away⟩ := only
  have wings : (univ.filter Wing).card=17 := by decide +kernel
  calc
    _ ≤ ((univ.filter Wing) ×ˢ ({e}:Finset Label)).card := by
      apply card_le_card
      rintro ⟨r,z⟩ mem
      obtain ⟨wr,ez,hit⟩ := mem_crossings.mp mem
      have eq : z=e := Classical.byContradiction (fun ne => away r z wr ez ne hit)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,wr⟩,mem_singleton.mpr eq⟩
    _ = 17 := by simp only [card_product,wings,card_singleton,mul_one]

def ColumnPost (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Below p → IncreasingRest p →
    (∀ r z, Wing r → Extra z → z≠32 → Agrees p r z) → Witness p

theorem unordered_column {rules : List (Rule 33)} (force : ColumnPost rules) (p : Label → Point)
    (given : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p) (only : OneColumn p) : Witness p := by
  obtain ⟨e,ee,away⟩ := only
  obtain ⟨π,fixes,last,sorted⟩ := point_and_sort gp lo e ee
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  apply back (force _ given' gp' lo' sorted ?_)
  intro r z wr ez ne
  have old := (old_iff fixes z).mpr ez
  have nz : π z≠e := fun eq => ne (π.injective (eq.trans last.symm))
  have signs := agrees_away gp hi lo wr old (away r (π z) wr old nz)
  simpa only [Agrees,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
    fixes r (lt_trans wr.2 (by decide))] using signs

theorem column_stays : StationaryCondition OneColumn := by
  rintro p q same ⟨e,ee,away⟩
  exact ⟨e,ee,fun r z wr ez ne cross => away r z wr ez ne ((same_crossings same wr ez).mp cross)⟩

theorem column_survives {rules : List (Rule 33)}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19
      (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 rules)
    (force : ColumnPost rules) {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f))
    (lo : Below (place x y ∘ f)) (only : OneColumn (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  survives_under checked (fun p given gp hi low _ => unordered_column force p given gp hi low)
    column_stays f order ab bc rise positive single seed lo only

theorem registered_column {rules : List (Rule 33)} (force : ColumnPost rules) (p : Label → ℝ²)
    (given : FixedRows rules (coordinates ∘ p)) (gp : Ordinary (coordinates ∘ p))
    (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p)) (only : OneColumn p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  obtain ⟨e,ee,away⟩ := only
  have col : OneColumn (coordinates ∘ p) := ⟨e,ee,
    fun r z wr ez ne cross => away r z wr ez ne ((registered_segments p r z).mp cross)⟩
  obtain ⟨g,_,new,heptagon⟩ := unordered_column force _ given gp hi lo col
  exact E107JointInsertion.registered_witness (base:=20) new heptagon

#print axioms of_at_most_one
#print axioms crossing_bound
#print axioms unordered_column
#print axioms column_survives
#print axioms registered_column
end E107OneOldColumn
