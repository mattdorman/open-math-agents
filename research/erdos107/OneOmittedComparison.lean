import PointedAnchorSubstitution
import UnqueriedMixedTriple

/-! # One designated mixed comparison may be omitted

On the fixed zero-crossing seed, order the thirteen old rays from anchor 0.
The last ray and flank 16 need no anchor sign agreement. The other 220
comparisons suffice. The original refutation is reused without recomputing
its 75,270 deductions or its geometric source rows.
-/
namespace E107OneOmittedComparison
open E107ZeroCrossing (Label Wing Extra FixedRows Ordinary Below Ordered Witness)
open E107ZeroCrossingSources (coords rules formula changeSign)
open E107PointedAnchor (substitution exceptFlank)
open E107MutationSaturation (Point orient)

abbrev revised : E107NormalizedInsertion.Substitution 33 := substitution true (exceptFlank 16)

theorem sources : E107NormalizedInsertion.Inputs 20 coords E107ZeroCrossingSources.variables revised formula rules :=
  E107RuleSupport.change_substitution E107ZeroCrossingSources.sources
    (fun _ hr _ hl => E107PointedAnchor.omit_eq (E107UnqueriedMixedTriple.absent hr hl))

theorem audit : E107NormalizedInsertion.Audit 20 coords rules revised :=
  E107NormalizedInsertion.of_refutation 20 coords rules E107ZeroCrossingSources.variables revised formula
    E107ZeroCrossingCertificate.certificate sources

/-- The point on the last sorted ray may cross the chord at flank 16. -/
theorem ordered_post (p : Label → Point) (given : FixedRows rules p) (gp : Ordinary p)
    (lo : Below p) (order : Ordered p)
    (agreesElsewhere : ∀ r z : Label, Wing r → Extra z → (r≠16 ∨ z≠32) →
      (0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z))) : Witness p := by
  have units : E107PointedAnchor.Units true rules := by
    intro a b z hr
    rcases audit.ranked_halfplanes hr with ⟨eq₀,eq₁,old⟩|⟨eq₀,old,lt⟩
    · exact Or.inl ⟨Fin.ext eq₀,Fin.ext eq₁,old⟩
    · exact Or.inr ⟨Fin.ext eq₀,old,lt,Or.inl rfl⟩
  apply E107PointedAnchor.force (profile:=exceptFlank 16) audit units p given gp lo
    (fun i j ei ij _ => order i j ei ij) (fun r z w e notLast => agreesElsewhere r z w e (Or.inr notLast))
  · intro r w
    by_cases h : r=16
    · simp [exceptFlank,h,E107PointedAnchor.required]
    · simpa only [exceptFlank,if_neg h,E107PointedAnchor.required] using
        agreesElsewhere r 32 w (by decide) (Or.inl h)

#print axioms sources
#print axioms audit
#print axioms ordered_post
end E107OneOmittedComparison
