import SeedGuardRepair
import WedgeCapArc

/-! # Three single-turn repairs on the anchor chord

The six vertices in each row are in positive cyclic order exactly when
the indicated guard flips, provided the signs outside the fourteen guards
agree with the reference. The first edge is the directed anchor chord.
-/
open private E107SeedRepair.product_of_fits from SeedGuardRepair
namespace E107ChordRepair
open Finset
open E107MutationSaturation (Point orient)
open E107SeedFamily (I)
open E107SeedRepair (SeedTriple Word Fits guard guards canonical reference product determinant changed AgreesOutside)
open E107OpposedTriples (Positive)

abbrev Gate := Fin 3
def trigger : Gate → Fin 14 := ![6,8,9]
def corners : Gate → Fin 6 → I := ![
  ![0,1,3,6,7,8], ![0,1,2,9,10,11], ![0,1,3,10,11,12]]
def four (g : Gate) (i : Fin 4) : I := corners g ⟨i.val+2,by omega⟩
def Active (w : Word) : Prop := w 6=true ∨ w 8=true ∨ w 9=true

theorem layout : ∀g : Gate, corners g 0=0 ∧ corners g 1=1 ∧
    (univ.image (corners g))=insert 1 (insert 0 (univ.image (four g))) ∧
    (univ.image (four g)).card=4 ∧ ∀i, four g i≠0 ∧ four g i≠1 := by decide +kernel

private def requested (g : Gate) (i j k : Fin 6) : SeedTriple := (corners g i,corners g j,corners g k)

/-- Of the twenty ordered turns in each hexagon, the trigger has
negative reference sign and every other turn is positive and unguarded. -/
private theorem signs : ∀g i j k, i<j → j<k →
    (requested g i j k=guard (trigger g) ∧ reference (requested g i j k)<0) ∨
    (canonical (requested g i j k)∉guards ∧ 0<reference (requested g i j k)) := by decide +kernel

private theorem guard_negative : ∀g : Gate, reference (guard (trigger g))<0 := by decide +kernel

theorem positive_of_flip {p : I → Point} (outside : AgreesOutside guards p) (g : Gate)
    (flipped : product p (guard (trigger g))<0) : Positive (p ∘ corners g) := by
  intro i j k ij jk
  let t := requested g i j k
  change 0<determinant p t
  rcases signs g i j k ij jk with ⟨eq,neg⟩|⟨free,pos⟩
  · have h : product p t<0 := by change product p (requested g i j k)<0; rwa [eq]
    have refNeg : (reference t : ℝ)<0 := by exact_mod_cast neg
    exact ((mul_neg_iff.mp h).resolve_left (fun z=>refNeg.not_gt z.1)).2
  · have refPos : (0:ℝ)<reference t := by exact_mod_cast pos
    exact (mul_pos_iff_of_pos_left refPos).mp (outside t free pos.ne')

theorem positive_iff_flip {p : I → Point} (outside : AgreesOutside guards p) (g : Gate) :
    Positive (p ∘ corners g) ↔ product p (guard (trigger g))<0 := by
  refine ⟨?_,positive_of_flip outside g⟩
  intro turns
  have h : 0<determinant p (requested g 3 4 5) := turns 3 4 5 (by decide) (by decide)
  rw [(by decide +kernel : ∀ t : Gate, requested t 3 4 5=guard (trigger t)) g] at h
  exact mul_neg_of_neg_of_pos (by exact_mod_cast guard_negative g) h

theorem positive_of_bit {p : I → Point} {w : Word} (fit : Fits p w) (g : Gate) (on : w (trigger g)=true) :
    Positive (p ∘ corners g) := by
  apply positive_of_flip (E107SeedRepair.outside_of_fits fit)
  have bit : changed w (guard (trigger g))=true := (E107SeedRepair.changed_guard w _).trans on
  simpa only [bit,if_true] using E107SeedRepair.product_of_fits fit _ (guard_negative g).ne

theorem select {w : Word} (on : Active w) : ∃ g : Gate, w (trigger g)=true := by
  rcases on with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- The four non-anchor vertices lie strictly to the left of the
directed first edge, which therefore supports this convex hexagon. -/
theorem anchored_hexagon {p : I → Point} {w : Word} (fit : Fits p w) (g : Gate) (on : w (trigger g)=true) :
    ConvexIndependent ℝ (p ∘ corners g) ∧ ∀i, 0<orient (p 0) (p 1) (p (four g i)) := by
  have turns := positive_of_bit fit g on
  refine ⟨E107WedgeCapArc.convex_positive (by decide) turns,?_⟩
  intro i
  have h := turns 0 1 ⟨i.val+2,by omega⟩ (by decide) (by change 1 < i.val+2; omega)
  simpa only [Function.comp_apply,(layout g).1,(layout g).2.1,four] using h

theorem anchored_hex_exists {p : I → Point} {w : Word} (fit : Fits p w)
    (on : w 6=true ∨ w 8=true ∨ w 9=true) :
    ∃ u : Fin 6 → I, u 0=0 ∧ u 1=1 ∧ ConvexIndependent ℝ (p ∘ u) := by
  obtain ⟨g,bit⟩ := select on
  exact ⟨corners g,(layout g).1,(layout g).2.1,(anchored_hexagon fit g bit).1⟩

#print axioms positive_of_flip
#print axioms positive_iff_flip
#print axioms positive_of_bit
#print axioms anchored_hexagon
#print axioms anchored_hex_exists
end E107ChordRepair
