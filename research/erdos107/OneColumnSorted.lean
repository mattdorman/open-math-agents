import OneOldColumn

/-! # Recognizing a single active old point in a fully sorted drawing

An alternative certificate may sort all thirteen old rays and record
which old columns are active. No rank need be designated in advance.
-/
namespace E107OneOldColumn
open Finset EuclideanGeometry E107OneCrossing E107ZeroCrossing
open E107JointInsertion (Rule)
open E107MutationSaturation (Point)
open E107RegisteredInsertion (coordinates)
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation

theorem one_column_iff {V : Type*} [AddCommMonoid V] [Module ℝ V] {p : Label → V} : OneColumn p ↔
    ∀ r z s w, Wing r → Extra z → Crosses p r z → Wing s → Extra w → Crosses p s w → z=w := by
  constructor
  · rintro ⟨e,_,away⟩ r z s w wr ez a ws ew b
    have ze : z=e := Classical.byContradiction (fun ne => away r z wr ez ne a)
    have we : w=e := Classical.byContradiction (fun ne => away s w ws ew ne b)
    exact ze.trans we.symm
  · intro unique
    by_cases nonempty : (crossings p).Nonempty
    · obtain ⟨⟨s,e⟩,membership⟩ := nonempty
      obtain ⟨ws,ee,cross⟩ := mem_crossings.mp membership
      exact ⟨e,ee,fun r z wr ez ne hit => ne (unique r z s e wr ez hit ws ee cross)⟩
    · exact ⟨20,by decide,fun r z wr ez _ hit => nonempty ⟨(r,z),mem_crossings.mpr ⟨wr,ez,hit⟩⟩⟩

def SortedColumnPost (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → Ordered p → OneColumn p → Witness p

theorem column_comp {p : Label → Point} {π : Equiv.Perm Label} (fixes : FixesSeed π) (only : OneColumn p) :
    OneColumn (p ∘ π) := by
  have move (r z : Label) (wr : Wing r) : Crosses (p ∘ π) r z ↔ Crosses p r (π z) := by
    simp only [Crosses,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
      fixes r (lt_trans wr.2 (by decide))]
  apply one_column_iff.mpr
  intro r z s w wr ez a ws ew b
  exact π.injective (one_column_iff.mp only r (π z) s (π w) wr ((old_iff fixes z).mpr ez) ((move r z wr).mp a)
    ws ((old_iff fixes w).mpr ew) ((move s w ws).mp b))

theorem unordered_sorted_column {rules : List (Rule 33)} (force : SortedColumnPost rules) (p : Label → Point)
    (given : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p) (only : OneColumn p) : Witness p := by
  obtain ⟨π,fixes,sorted⟩ := sort_old gp lo
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  have hi' : Above (p ∘ π) := by
    intro r wr
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
      fixes r (lt_trans wr.2 (by decide))] using hi r wr
  exact back (force _ given' gp' hi' lo' sorted (column_comp fixes only))

theorem sorted_column_survives {rules : List (Rule 33)}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19
      (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 rules)
    (force : SortedColumnPost rules) {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f))
    (lo : Below (place x y ∘ f)) (only : OneColumn (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  survives_under checked (fun p given gp hi low _ => unordered_sorted_column force p given gp hi low)
    column_stays f order ab bc rise positive single seed lo only

theorem registered_sorted_column {rules : List (Rule 33)} (force : SortedColumnPost rules) (p : Label → ℝ²)
    (given : FixedRows rules (coordinates ∘ p)) (gp : Ordinary (coordinates ∘ p))
    (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p)) (only : OneColumn p) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  obtain ⟨e,ee,away⟩ := only
  have col : OneColumn (coordinates ∘ p) := ⟨e,ee,
    fun r z wr ez ne cross => away r z wr ez ne ((registered_segments p r z).mp cross)⟩
  obtain ⟨g,_,new,heptagon⟩ := unordered_sorted_column force _ given gp hi lo col
  exact E107JointInsertion.registered_witness (base:=20) new heptagon

#print axioms one_column_iff
#print axioms unordered_sorted_column
#print axioms sorted_column_survives
#print axioms registered_sorted_column
end E107OneOldColumn
