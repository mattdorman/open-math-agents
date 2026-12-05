import WedgeInsertionCertificate
import FixedSwapRegistered

/-! # Adding an arbitrary opposite-side point to the wedge obstruction

The hard ten-observer drawing has no seven after its move. Every further
general-position point across the anchor line, regardless of its
angular order, completes a real convex seven. The certificate only uses
specified signs of triples of the existing drawing.
-/

namespace E107WedgeInsertion

open Finset EuclideanGeometry
open E107MutationCertificate (Rule Demand vert row demands)
open E107MutationSaturation (Point orient Signed)
open E107RegisteredInsertion (coordinates)
open scoped Classical

def Matches (p : Label → Point) : Prop :=
  ∀ r, some r ∈ rules → ∀ d ∈ demands r,
    Signed d.2 (orient (p (label d.1.1)) (p (label d.1.2.1)) (p (label d.1.2.2)))

def OffSecants (p : Label → Point) (x : Point) : Prop :=
  ∀ i j, i ≠ j → orient (p i) (p j) x ≠ 0

def OffRetained (p : Label → Point) (x : Point) : Prop :=
  ∀ i j, Retained i → Retained j → i ≠ j → orient (p i) (p j) x ≠ 0

def SameOrderType (p : Label → Point) : Prop :=
  ∀ i j k, intOrient i j k ≠ 0 →
    0 < (intOrient i j k : ℝ) * orient (p i) (p j) (p k)

theorem matches_of_order_type {p : Label → Point} (order : SameOrderType p) : Matches p := by
  intro r member d hd
  have checked := (rule_checks r member).2 d hd
  rcases d with ⟨⟨i,j,k⟩,b⟩
  cases b
  · have sign : intOrient (label i) (label j) (label k) < 0 := of_decide_eq_true checked
    have product := order _ _ _ sign.ne
    exact ((mul_pos_iff.mp product).resolve_left
      (fun h => (show (intOrient (label i) (label j) (label k) : ℝ) < 0 by exact_mod_cast sign).not_gt h.1)).2
  · have sign : 0 < intOrient (label i) (label j) (label k) := of_decide_eq_true checked
    have product := order _ _ _ sign.ne'
    exact (mul_pos_iff_of_pos_left (show 0 < (intOrient (label i) (label j) (label k) : ℝ) by exact_mod_cast sign)).mp product

private theorem off_rule {p : Label → Point} {x : Point} (off : OffRetained p x)
    (r : Rule) (member : some r ∈ rules) : E107MutationSaturation.OffRule (p ∘ label) x r := by
  have good := (rule_checks r member).1
  have kept := retained_rule r member
  cases r with
  | radial o a b c da db dc t =>
    have ne : label o ≠ label a ∧ label o ≠ label b ∧ label o ≠ label c := of_decide_eq_true good
    exact ⟨off _ _ kept.1 kept.2.1 ne.1, off _ _ kept.1 kept.2.2.1 ne.2.1,
      off _ _ kept.1 kept.2.2.2 ne.2.2⟩
  | cyclic s =>
    intro i j ij
    have pm : (vert s i, vert s j) ∈ E107MutationCertificate.pairs s := by
      simp only [E107MutationCertificate.pairs, List.bind_eq_flatMap, List.mem_flatMap]
      exact ⟨i,List.mem_finRange _,j,List.mem_finRange _,by simp [ij]⟩
    exact off _ _ (kept i) (kept j) (of_decide_eq_true (List.all_eq_true.mp good _ pm))

/-- Any opposite-side insertion completes a six from the retained labels.
Only secants and triple orientations of those labels are required. -/
theorem insertion_supported {p : Label → Point} {x : Point} (old : Matches p)
    (off : OffRetained p x) (below : orient (p 0) (p 1) x < 0) :
    ∃ f : Fin 6 → Label, Function.Injective f ∧ (∀ i, Retained (f i)) ∧
      ConvexIndependent ℝ (Fin.snoc (fun i => p (f i)) x : Fin 7 → Point) := by
  classical
  let q := p ∘ label
  let d := E107MutationSaturation.physical q x
  obtain ⟨r,hr,denied⟩ : ∃ r ∈ rules, ¬∃ l ∈ clause r, d l.1 = l.2 := by
    simpa only [not_forall,exists_prop] using no_assignment d
  cases r with
  | none =>
    exfalso
    apply denied
    refine ⟨E107MutationCertificate.directed 0 1 false, by simp [clause],?_⟩
    change decide (0 < orient (p 0) (p 1) x) = false
    exact decide_eq_false below.not_gt
  | some r =>
    obtain ⟨s,eq,ind⟩ := E107MutationSaturation.denied_rule (p:=q) (x:=x) (r:=r) (old r hr) (off_rule off r hr) denied
    subst r
    let f := label ∘ vert s
    refine ⟨f,?_,retained_rule (.cyclic s) hr,ind⟩
    intro i j eq
    apply Fin.castSucc_injective
    apply ind.injective
    simp only [Fin.snoc_castSucc]
    exact congrArg p eq

/-- In particular the added point belongs to a heptagon in every drawing
with these source signs. -/
theorem every_insertion {p : Label → Point} {x : Point} (old : Matches p)
    (off : OffSecants p x) (below : orient (p 0) (p 1) x < 0) :
    ∃ f : Fin 6 → Label, Function.Injective f ∧
      ConvexIndependent ℝ (Fin.snoc (fun i => p (f i)) x : Fin 7 → Point) := by
  obtain ⟨f,inj,_,hept⟩ := insertion_supported old (fun i j _ _ ne => off i j ne) below
  exact ⟨f,inj,hept⟩

/-- The integer drawing in the finite certificate, realized in the real plane. -/
noncomputable def reference (i : Label) : Point :=
  ((coords[i.val]!.1 : ℝ),(coords[i.val]!.2 : ℝ))

private theorem reference_turn (i j k : Label) :
    orient (reference i) (reference j) (reference k) = (intOrient i j k : ℝ) := by
  simp only [reference, intOrient, orient, Int.cast_sub, Int.cast_mul]

theorem reference_matches : Matches reference := by
  apply matches_of_order_type
  intro i j k h
  rw [reference_turn]
  exact mul_self_pos.mpr (Int.cast_ne_zero.mpr h)

/-- A general-position point in the old half-plane of the displayed integer
configuration can be placed anywhere there. It participates in a convex seven. -/
theorem reference_insertion (x : Point) (off : OffRetained reference x)
    (below : orient (reference 0) (reference 1) x < 0) :
    ∃ f : Fin 6 → Label, Function.Injective f ∧ (∀ i, Retained (f i)) ∧
      ConvexIndependent ℝ (Fin.snoc (fun i => reference (f i)) x : Fin 7 → Point) :=
  insertion_supported reference_matches off below

/-- A certified heptagon in the registered Euclidean plane. -/
theorem registered_seven (p : Label → ℝ²) (x : ℝ²)
    (old : Matches (coordinates ∘ p)) (off : OffRetained (coordinates ∘ p) (coordinates x))
    (below : orient (coordinates (p 0)) (coordinates (p 1)) (coordinates x) < 0) :
    HasConvexNGon 7 ((insert x (univ.image p) : Finset ℝ²) : Set ℝ²) := by
  classical
  obtain ⟨f,_,_,hept⟩ := insertion_supported old off below
  let v : Fin 7 → Point := Fin.snoc (fun i => coordinates (p (f i))) (coordinates x)
  let H := univ.image v
  have independent : ConvexIndependent ℝ v := hept
  have rangeEq : (H : Set Point) = Set.range v := by simp [H]
  apply E107FixedSwapRegistered.registered_output (H:=H)
  · simp [H,card_image_of_injective _ independent.injective]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    cases i using Fin.lastCases with
    | last => simp only [v,Fin.snoc_last,LinearEquiv.symm_apply_apply,mem_insert_self]
    | cast j =>
      simp only [v,Fin.snoc_castSucc,LinearEquiv.symm_apply_apply]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  · change ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point)
    rw [rangeEq]
    exact independent.range

#print axioms matches_of_order_type
#print axioms insertion_supported
#print axioms every_insertion
#print axioms reference_insertion
#print axioms registered_seven

end E107WedgeInsertion
