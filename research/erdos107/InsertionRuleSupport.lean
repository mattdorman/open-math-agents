import NormalizedInsertionCertificate

/-! # Signs omitted by a geometric certificate

Changing a substitution on a triple that appears in no source clause preserves
the checked correspondence between geometric rules and the SAT formula.
-/
namespace E107RuleSupport
open E107JointInsertion (Triple Literal Rule)
open E107NormalizedInsertion (Substitution Inputs)

variable {N : ℕ}

/-- The labels written on one geometric source. -/
def labels : Rule N → List (Fin N)
  | .halfplane a b z => [a,b,z]
  | .radial o a b c d _ => [o,a,b,c,d]
  | .cyclic s => (List.finRange 7).map (E107JointInsertion.vertex s)

private def Covered (xs : List (Fin N)) (t : Triple N) := t.1 ∈ xs ∧ t.2.1 ∈ xs ∧ t.2.2 ∈ xs

private theorem requested {r : Rule N} {l : Literal N} (h : l ∈ E107JointInsertion.requests r) :
    Covered (labels r) l.1 := by
  cases r with
  | halfplane a b z =>
    obtain rfl := List.mem_singleton.mp h
    simp [Covered,labels]
  | radial o a b c d mask =>
    change l ∈ [((o,a,b),mask.testBit 0),((o,c,d),mask.testBit 1),((o,a,c),mask.testBit 2),
      ((o,b,d),mask.testBit 3),((o,a,d),mask.testBit 4),((o,b,c),mask.testBit 5)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq|eq|eq|eq|eq|eq <;> subst l <;> simp [Covered,labels]
  | cyclic s =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    change t ∈ ((List.finRange 7).flatMap (fun i => (List.finRange 7).flatMap (fun j =>
      (List.finRange 7).flatMap (fun k => if i<j ∧ j<k then
        [(E107JointInsertion.vertex s i,E107JointInsertion.vertex s j,E107JointInsertion.vertex s k)] else [])))) at ht
    simp only [List.mem_flatMap] at ht
    obtain ⟨i,_,j,_,k,_,mem⟩ := ht
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,
        List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩,List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩⟩
    · cases mem

private def first (l : Literal N) : Literal N :=
  if l.1.2.1 < l.1.1 then ((l.1.2.1,l.1.1,l.1.2.2),!l.2) else l
private def last (l : Literal N) : Literal N :=
  if l.1.2.2 < l.1.2.1 then ((l.1.1,l.1.2.2,l.1.2.1),!l.2) else l

private theorem sorted {xs : List (Fin N)} {l : Literal N} (h : Covered xs l.1) :
    Covered xs (E107JointInsertion.normalize l).1 := by
  have f (x : Literal N) (hx : Covered xs x.1) : Covered xs (first x).1 := by
    unfold first
    split
    · exact ⟨hx.2.1,hx.1,hx.2.2⟩
    · exact hx
  have g (x : Literal N) (hx : Covered xs x.1) : Covered xs (last x).1 := by
    unfold last
    split
    · exact ⟨hx.1,hx.2.2,hx.2.1⟩
    · exact hx
  exact f _ (g _ (f _ h))

theorem labels_of_row {base : ℕ} {r : Rule N} {l : Literal N} (hl : l ∈ E107JointInsertion.row base r) :
    l.1.1 ∈ labels r ∧ l.1.2.1 ∈ labels r ∧ l.1.2.2 ∈ labels r := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
  exact sorted (l:=(q.1,!q.2)) (requested (l:=q) (List.mem_filter.mp hq).1)

/-- Only occurrences in a retained geometric clause can affect its normalization. -/
theorem change_substitution [NeZero N] {base : ℕ} {coords : Array (ℤ×ℤ)} {vars : E107ManyWedgeCertificate.Atoms N}
    {a b : Substitution N} {f : Sat.Fmla} {rs : List (Rule N)} (data : Inputs base coords vars a f rs)
    (agree : ∀ r ∈ rs, ∀ l ∈ E107JointInsertion.row base r, a l = b l) : Inputs base coords vars b f rs := by
  refine ⟨data.rows.trans (List.map_congr_left ?_),data.checked⟩
  intro r hr
  unfold E107NormalizedInsertion.reducedRow
  rw [List.map_congr_left (agree r hr)]

#print axioms labels_of_row
#print axioms change_substitution
end E107RuleSupport
