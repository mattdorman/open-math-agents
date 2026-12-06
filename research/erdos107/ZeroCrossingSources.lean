import ZeroCrossingSourceRows
import ZeroCrossingRefutation

/-! # Geometric interpretation of the thirteen-point zero-crossing certificate -/
namespace E107ZeroCrossingSources
open E107JointInsertion (Rule demands turn SideOK)
open E107MutationSaturation (Point Signed orient)
open E107NormalizedInsertion (Audit)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem audit_of_refutation (pf : formula.proof Sat.Clause.nil) : Audit base coords rules changeSign :=
  E107NormalizedInsertion.of_refutation base coords rules E107ZeroCrossingSources.variables changeSign formula pf sources

/-- The numerical proof and geometric source reader use the identical DIMACS formula. -/
theorem audit : Audit base coords rules changeSign :=
  audit_of_refutation E107ZeroCrossingCertificate.certificate

/-- If every flank-to-old segment has the same angular sign at the two
anchors, the verified refutation supplies a heptagon through an old point. -/
theorem post_of_refutation (pf : formula.proof Sat.Clause.nil) (p : Label → Point)
    (given : ∀ r ∈ rules, ∀ l ∈ demands base r, Signed l.2 (turn p l.1))
    (ordinary : ∀ i j k : Label, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0)
    (below : ∀ z : Label, base ≤ z.val → orient (p 0) (p 1) (p z)<0)
    (ranked : ∀ i j : Label, base ≤ i.val → i<j → 0<orient (p 0) (p i) (p j))
    (agree : ∀ r z : Label, (2≤r.val ∧ r.val<19) → base ≤ z.val →
      (0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z))) :
    ∃ g : Fin 7 → Label, Function.Injective g ∧ (∃ j, base ≤ (g j).val) ∧ ConvexIndependent ℝ (p ∘ g) := by
  let audit := audit_of_refutation pf
  have signs : E107NormalizedInsertion.Compatible changeSign (E107NormalizedInsertion.actual p) :=
    E107ZeroAnchor.compatible p true (fun r z h₁ h₂ h₃ => agree r z ⟨h₁,by change r.val+1<20 at h₂; omega⟩ h₃)
      (fun _ => below) (fun _ => ranked)
  apply E107NormalizedInsertion.force audit p signs given (fun i j k h₁ h₂ h₃ _ => ordinary i j k h₁ h₂ h₃)
  · intro r h
    cases r with
    | radial o a b c d m => trivial
    | cyclic s => trivial
    | halfplane a b z =>
      rcases audit.ranked_halfplanes h with ⟨ha,hb,hz⟩|⟨ha,hz,zb⟩
      · have eq₀ : a=0 := Fin.ext ha
        have eq₁ : b=1 := Fin.ext hb
        simpa only [SideOK,eq₀,eq₁] using below z hz
      · have eq₀ : a=0 := Fin.ext ha
        subst a
        have opposite : orient (p 0) (p b) (p z) = -orient (p 0) (p z) (p b) := by unfold orient; ring
        exact opposite.trans_lt (neg_lt_zero.mpr (ranked z b hz zb))

theorem post (p : Label → Point)
    (given : ∀ r ∈ rules, ∀ l ∈ demands base r, Signed l.2 (turn p l.1))
    (ordinary : ∀ i j k : Label, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0)
    (below : ∀ z : Label, base ≤ z.val → orient (p 0) (p 1) (p z)<0)
    (ranked : ∀ i j : Label, base ≤ i.val → i<j → 0<orient (p 0) (p i) (p j))
    (agree : ∀ r z : Label, (2≤r.val ∧ r.val<19) → base ≤ z.val →
      (0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z))) :
    ∃ g : Fin 7 → Label, Function.Injective g ∧ (∃ j, base ≤ (g j).val) ∧ ConvexIndependent ℝ (p ∘ g) :=
  post_of_refutation E107ZeroCrossingCertificate.certificate p given ordinary below ranked agree

#print axioms audit
#print axioms post
#print axioms sources
#print axioms audit_of_refutation
#print axioms post_of_refutation
end E107ZeroCrossingSources
