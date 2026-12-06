import JointWedgeCertificate
import FixedSwapRegistered

/-! # A heptagon after two opposite-side insertions

The first 29 points include the two anchors and the post-wall moving
label. This conclusion constrains both additional points only by their
half-plane and general position. At least one of the two is a vertex
of the resulting heptagon.
-/
namespace E107JointWedgeCertificate
open Finset EuclideanGeometry
open E107JointInsertion (Rule demands SideOK)
open E107MutationSaturation (Point orient Signed)
open E107RegisteredInsertion (coordinates)
open scoped Classical

def Matches (p : Label→Point) := ∀r∈rules, ∀t∈demands base r,
  Signed t.2 (E107JointInsertion.turn p t.1)

def RegularExtras (p : Label→Point) := ∀i j k : Label, i≠j → i≠k → j≠k →
  (base ≤ i.val ∨ base ≤ j.val ∨ base ≤ k.val) → orient (p i) (p j) (p k)≠0

theorem joint_post {p : Label→Point} (fixed : Matches p) (off : RegularExtras p)
    (one : orient (p 0) (p 1) (p 29)<0) (two : orient (p 0) (p 1) (p 30)<0) :
    ∃g : Fin 7→Label, Function.Injective g ∧ (∃ j,29≤(g j).val) ∧ ConvexIndependent ℝ (p ∘ g) := by
  apply E107JointInsertion.insertions_force base rules p sources_valid no_assignment fixed off
  intro r member
  cases r with
  | radial o a b c d mask => trivial
  | cyclic s => trivial
  | halfplane a b z =>
    obtain ⟨rfl,rfl,side⟩:=only_old_halfplanes member
    rcases side with rfl|rfl
    · exact one
    · exact two

theorem matches_of_fixed_order (p : Label→Point)
    (agree : ∀ i j k : Label, i.val<base → j.val<base → k.val<base → referenceTurn i j k≠0 →
      0 < (referenceTurn i j k : ℝ) * orient (p i) (p j) (p k)) : Matches p := by
  intro r hr t ht
  have h:=reference_checks r hr t ht
  have mem:=List.mem_filter.mp ht
  have below : t.1.1.val<base ∧ t.1.2.1.val<base ∧ t.1.2.2.val<base := by
    simpa [E107JointInsertion.unknown] using mem.2
  cases side:t.2
  · simp only [side,Bool.false_eq_true,if_false] at h
    have neg : (referenceTurn t.1.1 t.1.2.1 t.1.2.2 : ℝ)<0 := by exact_mod_cast h
    exact ((mul_pos_iff.mp (agree _ _ _ below.1 below.2.1 below.2.2 h.ne)).resolve_left
      (fun pos=>neg.not_gt pos.1)).2
  · simp only [side,if_true] at h
    have pos : (0:ℝ)<referenceTurn t.1.1 t.1.2.1 t.1.2.2 := by exact_mod_cast h
    exact (mul_pos_iff_of_pos_left pos).mp (agree _ _ _ below.1 below.2.1 below.2.2 h.ne')

theorem registered_joint (p : Label→ℝ²) (fixed : Matches (coordinates ∘ p))
    (off : RegularExtras (coordinates ∘ p))
    (one : orient (coordinates (p 0)) (coordinates (p 1)) (coordinates (p 29))<0)
    (two : orient (coordinates (p 0)) (coordinates (p 1)) (coordinates (p 30))<0) :
    ∃ H ⊆ univ.image p, H.card=7 ∧ ConvexIndep (H : Set ℝ²) ∧ (p 29∈H ∨ p 30∈H) := by
  obtain ⟨g,_,fresh,ind⟩ := joint_post fixed off one two
  obtain ⟨H,sub,seven,convex,i,li,hi⟩ := E107JointInsertion.registered_witness fresh ind
  refine ⟨H,sub,seven,convex,?_⟩
  by_cases last : i.val=30
  · exact Or.inr ((show i=(30:Label) from Fin.ext last) ▸ hi)
  · have hi29 : i=29 := Fin.ext (by change i.val=29;omega)
    exact Or.inl (hi29 ▸ hi)

#print axioms joint_post
#print axioms matches_of_fixed_order
#print axioms registered_joint
end E107JointWedgeCertificate
