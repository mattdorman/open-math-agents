import OneCrossingWall

/-! # A sorted active-observer bound on arbitrary real and Euclidean drawings

Sorting the old rays permutes their active endpoint labels. Moving label
19 preserves their entire incidence set. A post-wall heptagon through
one old point can therefore be transported to both endpoints, using
the same seven labels in the ordinary convex-independence predicate. -/
namespace E107GroupedObserverWall
open Finset EuclideanGeometry E107OneCrossing E107ZeroCrossing
open E107JointInsertion (Rule)
open E107MutationSaturation (Point)
open E107RegisteredInsertion (coordinates)
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open scoped Classical

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

noncomputable def endpoints (p : Label → V) : Finset Label := (crossings p).image Prod.snd

theorem mem_endpoints {p : Label → V} {z : Label} :
    z∈endpoints p ↔ Extra z ∧ ∃ r, Wing r ∧ Crosses p r z := by
  constructor
  · intro h
    obtain ⟨⟨r,w⟩,hx,e⟩ := mem_image.mp h
    change w=z at e
    subst w
    obtain ⟨wr,ez,hit⟩ := mem_crossings.mp hx
    exact ⟨ez,r,wr,hit⟩
  · rintro ⟨ez,r,wr,hit⟩
    exact mem_image.mpr ⟨(r,z),mem_crossings.mpr ⟨wr,ez,hit⟩,rfl⟩

private theorem contained (p : Label → V) :
    crossings p ⊆ (univ.filter Wing) ×ˢ endpoints p := by
  rintro ⟨r,z⟩ h
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_crossings.mp h).1⟩,mem_image_of_mem _ h⟩

/-- At limit thirteen the observer budget holds for every placement. -/
theorem at_most_thirteen (p : Label → V) : (endpoints p).card ≤ 13 := by
  have sub : endpoints p ⊆ (univ.filter Extra) := fun z hz =>
    mem_filter.mpr ⟨mem_univ _,(mem_endpoints.mp hz).1⟩
  have size : ((univ : Finset Label).filter Extra).card=13 := by decide +kernel
  exact (card_le_card sub).trans_eq size

/-- Each active observer contributes at most seventeen distinct segments. -/
theorem segment_bound {limit : ℕ} {p : Label → V} (few : (endpoints p).card ≤ limit) :
    (crossings p).card ≤ 17 * limit := by
  have size : ((univ : Finset Label).filter Wing).card=17 := by decide +kernel
  have h := card_le_card (contained p)
  rw [card_product,size] at h
  exact h.trans (Nat.mul_le_mul_left 17 few)

/-- Saturation means that every flank-to-observer pair in the product crosses. -/
theorem saturated_iff (p : Label → V) :
    (crossings p).card = 17 * (endpoints p).card ↔
      crossings p = (univ.filter Wing) ×ˢ endpoints p := by
  have size : ((univ : Finset Label).filter Wing).card=17 := by decide +kernel
  constructor
  · intro eq; apply eq_of_subset_of_card_le (contained p); rw [card_product,size,eq]
  · intro eq
    exact (congrArg Finset.card eq).trans (by rw [card_product,size])

/-- Reindexing the thirteen old labels preserves exactly which physical
points are active, with their names changed by the same permutation. -/
theorem active_reindex {p : Label → V} {π : Equiv.Perm Label} (fixes : FixesSeed π) (z : Label) :
    z∈endpoints (p ∘ π) ↔ π z∈endpoints p := by
  rw [mem_endpoints,mem_endpoints,old_iff fixes]
  apply and_congr_right; intro _
  apply exists_congr; intro r
  apply and_congr_right; intro wr
  simp only [Crosses,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),
    fixes r (lt_trans wr.2 (by decide))]

theorem sorted_count {p : Label → V} {π : Equiv.Perm Label} (fixes : FixesSeed π) :
    (endpoints (p ∘ π)).card=(endpoints p).card := card_equiv π (active_reindex fixes)

theorem endpoints_stay {p q : Label → Point} (same : ∀ i : Label, i≠19 → q i=p i) :
    endpoints q=endpoints p := by
  ext z
  rw [mem_endpoints,mem_endpoints]
  apply and_congr_right; intro ez
  apply exists_congr; intro r
  exact and_congr_right (fun wr => same_crossings same wr ez)

theorem budget_stays (limit : ℕ) : StationaryCondition (fun p => (endpoints p).card ≤ limit) := by
  intro p q same few
  rwa [endpoints_stay same]

def SortedPost (limit : ℕ) (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Above p → Below p → Ordered p →
    (endpoints p).card ≤ limit → Witness p

theorem unordered {limit : ℕ} {rules : List (Rule 33)} (force : SortedPost limit rules)
    (p : Label → Point) (given : FixedRows rules p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (few : (endpoints p).card ≤ limit) : Witness p := by
  obtain ⟨π,fixes,ranked⟩ := sort_old gp lo
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  have hi' : Above (p ∘ π) := by
    intro r wr
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide),fixes r (lt_trans wr.2 (by decide))] using hi r wr
  exact back (force _ given' gp' hi' lo' ranked ((sorted_count fixes).trans_le few))

/-- An audited post certificate for the sorted labels yields the same
seven convex labels before and after any legal real wall move with the
fixed nineteen-point seed and the indicated active-observer budget. -/
theorem common_seven {limit : ℕ} {rules : List (Rule 33)}
    (checked : E107ManyWedgeWall.Audit (0:Label) 1 19
      (E107ManyWedgeCertificate.referenceTurn E107ZeroCrossingSources.coords) 20 rules)
    (force : SortedPost limit rules) {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1 < f 19) (bc : f 19 < f 0) (rise : y (f 19)<v)
    (positive : 0 < turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f)) (lo : Below (place x y ∘ f))
    (few : (endpoints (place x y ∘ f)).card ≤ limit) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  survives_under checked (fun p given gp hi lo _ => unordered force p given gp hi lo)
    (budget_stays limit) f order ab bc rise positive single seed lo few

theorem registered_post {limit : ℕ} {rules : List (Rule 33)} (force : SortedPost limit rules)
    (p : Label → ℝ²) (given : FixedRows rules (coordinates ∘ p)) (gp : Ordinary (coordinates ∘ p))
    (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p))
    (few : (endpoints p).card ≤ limit) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  have mapped : (endpoints (coordinates ∘ p)).card ≤ limit := by
    simpa only [endpoints,registered_count] using few
  obtain ⟨g,_,old,ind⟩ := unordered force (coordinates ∘ p) given gp hi lo mapped
  exact E107JointInsertion.registered_witness (base:=20) old ind

#print axioms at_most_thirteen
#print axioms segment_bound
#print axioms saturated_iff
#print axioms sorted_count
#print axioms endpoints_stay
#print axioms unordered
#print axioms common_seven
#print axioms registered_post
end E107GroupedObserverWall
