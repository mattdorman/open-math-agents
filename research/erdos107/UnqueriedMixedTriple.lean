import InsertionRuleSupport
import ZeroCrossingSources

/-! # A mixed triple omitted by the thirteen-point refutation

None of its retained rules contains all of anchor 1, flank 16 and old
label 32. Checking the labels alone certifies an omission in the original
geometric rules, before they were normalized for the SAT solver.
-/
namespace E107UnqueriedMixedTriple
open E107ZeroCrossingSources (rules)
open E107JointInsertion (Rule Literal)
open E107RuleSupport (labels)

private def excludes (r : Rule 33) :=
  let vertices := labels r
  !(vertices.contains 1 && vertices.contains 16 && vertices.contains 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
theorem excluded : rules.all excludes = true := by decide +kernel

theorem absent {r : Rule 33} (hr : r ∈ rules) {l : Literal 33}
    (hl : l ∈ E107JointInsertion.row 20 r) : l.1 ≠ (1,16,32) := by
  intro eq
  have present := E107RuleSupport.labels_of_row hl
  rw [eq] at present
  have h := List.all_eq_true.mp excluded _ hr
  have missing : (1 ∉ labels r ∨ 16 ∉ labels r) ∨ 32 ∉ labels r := by simpa [excludes] using h
  exact missing.elim (fun left => left.elim (· present.1) (· present.2.1)) (· present.2.2)

#print axioms excluded
#print axioms absent
end E107UnqueriedMixedTriple
