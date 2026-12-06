import ManyWedgeRayOrder
import ZeroCrossingSegments

/-! # Thirteen unordered points with no chord crossings

The stationary seed consists of the anchors, seventeen replacement
points, and the moving label 19. All thirteen labels 20 through 32
are free. A certificate may sort these labels around anchor 0 and
identify the two anchor signs of each mixed pair.
-/
namespace E107ZeroCrossing
open Finset EuclideanGeometry
open E107JointInsertion (Rule)
open E107MutationSaturation (Point orient Signed)
open E107RealIntervalCoverage (Reaches)
open E107RegisteredInsertion (coordinates)
open scoped Classical

abbrev Label := Fin 33
abbrev Wing (r : Label) : Prop := 2 ≤ r.val ∧ r.val<19
abbrev Extra (z : Label) : Prop := 20 ≤ z.val

def FixedRows (rules : List (Rule 33)) (p : Label → Point) : Prop :=
  ∀ r ∈ rules, ∀ d ∈ E107JointInsertion.demands 20 r, Signed d.2 (E107JointInsertion.turn p d.1)

def Ordinary (p : Label → Point) : Prop :=
  ∀ i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0

def Above (p : Label → Point) : Prop := ∀ r, Wing r → 0<orient (p 0) (p 1) (p r)
def Below (p : Label → Point) : Prop := ∀ z, Extra z → orient (p 0) (p 1) (p z)<0
def Ordered (p : Label → Point) : Prop := ∀ i j, Extra i → i<j → 0<orient (p 0) (p i) (p j)

def Agreement (p : Label → Point) : Prop :=
  ∀ r z, Wing r → Extra z → (0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z))

def NoCross (p : Label → Point) : Prop :=
  ∀ r z, Wing r → Extra z → Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z))

def Witness (p : Label → Point) : Prop :=
  ∃ g : Fin 7 → Label, Function.Injective g ∧ (∃j, Extra (g j)) ∧ ConvexIndependent ℝ (p ∘ g)

def OrderedPost (rules : List (Rule 33)) : Prop :=
  ∀ p, FixedRows rules p → Ordinary p → Below p → Ordered p → Agreement p → Witness p

/-- The full family of geometric segment tests recovers exactly the
anchor sign identifications needed for the orientation certificate. -/
theorem no_cross_iff_agreement {p : Label → Point} (gp : Ordinary p) (hi : Above p) (lo : Below p) :
    NoCross p ↔ Agreement p := by
  have iffAt (r z : Label) (wr : Wing r) (ez : Extra z) :=
    zero_crossing_iff (hi r wr) (lo z ez) (gp 0 r z
      (by intro h; subst r; exact (by decide : ¬Wing 0) wr)
      (by intro h; subst z; exact (by decide : ¬Extra 0) ez)
      (by intro h; subst z; unfold Extra at ez; have := wr.2; omega))
  exact ⟨fun h r z wr ez => (iffAt r z wr ez).mp (h r z wr ez),
    fun h r z wr ez => (iffAt r z wr ez).mpr (h r z wr ez)⟩

/-- An equivalent form using the endpoint predicate from the interval coverage theorem. -/
theorem no_cross_iff_no_reaches {p : Label → Point} (hi : Above p) (lo : Below p) :
    NoCross p ↔ ∀ r z, Wing r → Extra z → ¬Reaches (fun i j k => orient (p i) (p j) (p k)) 0 1 r z := by
  have iffAt (r z : Label) (wr : Wing r) (ez : Extra z) :
      Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) ↔
        ¬Reaches orient (p 0) (p 1) (p r) (p z) := by
    simpa only [not_not] using not_congr (segments_meet_iff (hi r wr) (lo z ez))
  exact ⟨fun h r z wr ez => (iffAt r z wr ez).mp (h r z wr ez),
    fun h r z wr ez => (iffAt r z wr ez).mpr (h r z wr ez)⟩

/-- Choose a horizontal direction along the anchor chord, then sort only the
thirteen free rays. This construction works for vertical anchor chords too. -/
private theorem order_extras {p : Label → Point} (gp : Ordinary p) (lo : Below p) :
    ∃ π : Equiv.Perm Label, (∀ i : Label, i.val<20 → π i=i) ∧
      (∀ i, Extra i → Extra (π i)) ∧ ∀ i j, Extra i → i<j → 0<orient (p 0) (p (π i)) (p (π j)) := by
  let u := (p 0).1-(p 1).1
  let v := (p 0).2-(p 1).2
  let sq := u^2+v^2
  let q (i : Label) : Point := (u*(p i).1+v*(p i).2,u*(p i).2-v*(p i).1)
  have apart : p 0≠p 1 := by
    intro eq
    have h := lo 20 (by decide : Extra 20)
    simp [eq,orient] at h
  have sqPos : 0<sq := by
    by_cases hu : u=0
    · have hv : v≠0 := fun zero => apart (Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp zero))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
  have increasing : (q 1).1 < (q 0).1 := by
    apply sub_pos.mp
    rwa [show (q 0).1-(q 1).1=sq by dsimp [q,sq,u,v]; ring]
  have turns (i j k) : orient (q i) (q j) (q k)=sq*orient (p i) (p j) (p k) := by dsimp [q,sq,orient]; ring
  obtain ⟨π,fixes,keeps,ordered⟩ := E107ManyWedgeWall.sort_extras 20 (0:Label) 1 q increasing
    (fun i ex => (turns ..).trans_lt (mul_neg_of_pos_of_neg sqPos (lo i ex))) (by
      intro i j hi hj ne
      rw [turns]
      exact mul_ne_zero sqPos.ne' (gp 0 i j (by rintro rfl; exact (by decide : ¬Extra 0) hi)
        (by rintro rfl; exact (by decide : ¬Extra 0) hj) ne))
  refine ⟨π,fixes,keeps,?_⟩
  intro i j ex ij
  exact (mul_pos_iff_of_pos_left sqPos).mp ((turns ..) ▸ ordered i j ex ij)

/-- A certificate for angularly sorted free labels forces the same type
of heptagon with the thirteen indices supplied in arbitrary order. -/
theorem unordered_agreement {rules : List (Rule 33)} (force : OrderedPost rules) (p : Label → Point)
    (fixed : FixedRows rules p) (gp : Ordinary p) (lo : Below p) (agrees : Agreement p) : Witness p := by
  obtain ⟨π,fixes,keeps,sorted⟩ := order_extras gp lo
  let q := p ∘ π
  have f0 := fixes 0 (by decide)
  have f1 := fixes 1 (by decide)
  have same (i : Label) (hi : i.val<20) : q i=p i := congrArg p (fixes i hi)
  have fixed' : FixedRows rules q := by
    intro r hr d hd
    have inside : d.1.1.val<20 ∧ d.1.2.1.val<20 ∧ d.1.2.2.val<20 := by
      simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
    change Signed d.2 (orient (q d.1.1) (q d.1.2.1) (q d.1.2.2))
    rw [same _ inside.1,same _ inside.2.1,same _ inside.2.2]
    exact fixed _ hr _ hd
  have gp' : Ordinary q := fun _ _ _ ij ik jk => gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk)
  have lo' : Below q := by
    intro z ez
    simpa only [q,Function.comp_apply,f0,f1] using lo (π z) (keeps z ez)
  have ordered : Ordered q := by
    intro i j ex ij
    simpa only [q,Function.comp_apply,f0] using sorted i j ex ij
  have ag' : Agreement q := by
    intro r z wr ez
    have fr := fixes r (lt_trans wr.2 (by decide))
    simpa only [q,Function.comp_apply,f0,f1,fr] using agrees r (π z) wr (keeps z ez)
  obtain ⟨g,gi,⟨j,new⟩,polygon⟩ := force q fixed' gp' lo' ordered ag'
  exact ⟨π ∘ g,π.injective.comp gi,⟨j,keeps _ new⟩,polygon⟩

theorem unordered_post {rules : List (Rule 33)} (force : OrderedPost rules) (p : Label → Point)
    (fixed : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p) (empty : NoCross p) :
    Witness p := unordered_agreement force p fixed gp lo ((no_cross_iff_agreement gp hi lo).mp empty)

/-- The resulting polygon meets the registered Euclidean convex-position
predicate and comprises at least one of the thirteen opposite-side points. -/
theorem registered_post {rules : List (Rule 33)} (force : OrderedPost rules) (p : Label → ℝ²)
    (fixed : FixedRows rules (coordinates ∘ p)) (gp : Ordinary (coordinates ∘ p))
    (hi : Above (coordinates ∘ p)) (lo : Below (coordinates ∘ p)) (empty : NoCross (coordinates ∘ p)) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ ∃ z, Extra z ∧ p z∈H := by
  obtain ⟨g,_,new,ind⟩ := unordered_post force (coordinates ∘ p) fixed gp hi lo empty
  exact E107JointInsertion.registered_witness (base:=20) new ind

#print axioms no_cross_iff_agreement
#print axioms no_cross_iff_no_reaches
#print axioms unordered_agreement
#print axioms registered_post
end E107ZeroCrossing
