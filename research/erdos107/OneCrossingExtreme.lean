import OneCrossingWall
import OneOmittedComparison

/-! # The last old ray may cross the anchor chord at flank 16

The actual input labels may occur in any order. Only the segment from
flank 16 to the angularly last old point may meet the open chord. The
original empty-clause proof forces a heptagon using an old point and
the same seven labels survive the wall.
-/
namespace E107OneCrossingExtreme
open Finset EuclideanGeometry E107OneCrossing E107ZeroCrossing
open E107MutationSaturation (Point orient)
open E107RegisteredInsertion (coordinates)
open E107RationalWall E107RealWallEdge E107RealWallGeometry E107WallInterpolation
open E107ZeroCrossingSources (rules)

def LastRay (p : Label → Point) (e : Label) : Prop :=
  ∀ z, Extra z → z≠e → 0<orient (p 0) (p z) (p e)

def Allowed (p : Label → Point) : Prop :=
  ∃ e, Extra e ∧ LastRay p e ∧ ∀ r z, Wing r → Extra z → (r≠16 ∨ z≠e) → ¬Crosses p r z

theorem stays : StationaryCondition Allowed := by
  rintro p q same ⟨e,ee,last,away⟩
  refine ⟨e,ee,?_,?_⟩
  · intro z ez ne
    rw [same 0 (by decide),same z (old_fixed ez),same e (old_fixed ee)]
    exact last z ez ne
  · intro r z wr ez diff crosses
    exact away r z wr ez diff ((same_crossings same wr ez).mp crosses)

theorem last_ray_post (p : Label → Point) (given : FixedRows rules p) (gp : Ordinary p)
    (hi : Above p) (lo : Below p) (allowed : Allowed p) : Witness p := by
  obtain ⟨e,ee,last,away⟩ := allowed
  obtain ⟨π,fixes,ending,sorted⟩ := point_and_sort gp lo e ee
  obtain ⟨given',gp',lo',back⟩ := reindex fixes given gp lo
  have sortedAll : Ordered (p ∘ π) := by
    intro i j ei ij
    by_cases atEnd : j=32
    · subst j
      have ne : π i≠e := fun eq => ij.ne (π.injective (eq.trans ending.symm))
      simpa only [Function.comp_apply,fixes 0 (by decide),ending] using last (π i) ((old_iff fixes i).mpr ei) ne
    · exact sorted i j ei ij (lt_of_le_of_ne (Fin.le_last j) atEnd)
  apply back (E107OneOmittedComparison.ordered_post _ given' gp' lo' sortedAll ?_)
  intro r z wr ez diff
  have old := (old_iff fixes z).mpr ez
  have others : r≠16 ∨ π z≠e := diff.imp id (fun ne eq => ne (π.injective (eq.trans ending.symm)))
  have same := agrees_away gp hi lo wr old (away r (π z) wr old others)
  simpa only [Function.comp_apply,Agrees,fixes 0 (by decide),fixes 1 (by decide),
    fixes r (lt_trans wr.2 (by decide))] using same

theorem last_ray_survives {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : f 1<f 19) (bc : f 19<f 0) (rise : y (f 19)<v)
    (positive : 0<turn (f 19) false (x,y,v) (f 1) (f 19) (f 0))
    (single : Single (f 19) (x,y,v) {f 1,f 19,f 0})
    (seed : E107ZeroCrossingSeed.MatchesSeed (place x y ∘ f))
    (lo : Below (place x y ∘ f)) (allowed : Allowed (place x y ∘ f)) :
    ∃ S ⊆ univ.map f, (∃ i : Label, Extra i ∧ f i∈S) ∧ S.card=7 ∧
      InConvexPosition x y S ∧ InConvexPosition x (height (f 19) true (x,y,v)) S :=
  survives_under E107ZeroCrossingSeed.checked (fun p rows gp hi low _ => last_ray_post p rows gp hi low)
    stays f order ab bc rise positive single seed lo allowed

theorem registered_last_ray (p : Label → ℝ²) (given : FixedRows rules (coordinates ∘ p))
    (gp : Ordinary (coordinates ∘ p)) (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p))
    (allowed : ∃ e, Extra e ∧ LastRay (coordinates ∘ p) e ∧
      ∀ r z, Wing r → Extra z → (r≠16 ∨ z≠e) → ¬Crosses p r z) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  obtain ⟨e,ee,last,away⟩ := allowed
  have cond : Allowed (coordinates ∘ p) := ⟨e,ee,last,
    fun r z wr ez diff cross => away r z wr ez diff ((registered_segments p r z).mp cross)⟩
  obtain ⟨g,_,new,heptagon⟩ := last_ray_post _ given gp hi lo cond
  exact E107JointInsertion.registered_witness (base:=20) new heptagon

#print axioms last_ray_post
#print axioms last_ray_survives
#print axioms registered_last_ray
end E107OneCrossingExtreme
