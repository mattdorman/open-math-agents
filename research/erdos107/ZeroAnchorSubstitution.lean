import NormalizedInsertionCertificate

/-! # Identifications from zero crossings at the two anchors -/
namespace E107ZeroAnchor
open E107NormalizedInsertion (Image Substitution Compatible Holds actual)
open E107MutationSaturation (Point orient)

/-- For a fixed flank and a free point, both anchors see the same
orientation. Optional constants use the chord side and the sorted
angular order of free points. -/
def substitution {N : ℕ} [NeZero N] (base : ℕ) (constants : Bool) : Substitution N
  | ((i,j,k),s) =>
    if i=1 ∧ 2≤j.val ∧ j.val + 1 < base ∧ base ≤ k.val then .literal ((0,j,k),s)
    else if constants=true ∧ i=0 ∧ j=1 ∧ base ≤ k.val then .known (!s)
    else if constants=true ∧ i=0 ∧ base ≤ j.val ∧ j<k then .known s
    else .literal ((i,j,k),s)

/-- Agreement of genuine angular signs certifies the substitution for
the actual Boolean assignment of the drawing. -/
theorem compatible {N base : ℕ} [NeZero N] (p : Fin N → Point) (constants : Bool)
    (agree : ∀ r z : Fin N, 2≤r.val → r.val + 1 < base → base ≤ z.val →
      (0 < orient (p 0) (p r) (p z) ↔ 0 < orient (p 1) (p r) (p z)))
    (below : constants=true → ∀ z : Fin N, base ≤ z.val → orient (p 0) (p 1) (p z)<0)
    (ordered : constants=true → ∀ i j : Fin N, base ≤ i.val → i<j → 0<orient (p 0) (p i) (p j)) :
    Compatible (substitution base constants) (actual p) := by
  rintro ⟨⟨i,j,k⟩,s⟩ seen
  dsimp only [substitution]
  split
  · rename_i h
    obtain ⟨rfl,j0,j1,z⟩ := h
    change actual p (0,j,k) = s
    have eq : actual p (0,j,k) = actual p (1,j,k) := by
      by_cases h : 0 < orient (p 0) (p j) (p k)
      · exact (decide_eq_true h).trans (decide_eq_true ((agree j k j0 j1 z).mp h)).symm
      · exact (decide_eq_false h).trans (decide_eq_false (fun y => h ((agree j k j0 j1 z).mpr y))).symm
    exact eq.trans seen
  split
  · rename_i h
    obtain ⟨active,rfl,rfl,z⟩ := h
    have neg : actual p (0,1,k) = false := decide_eq_false (below active k z).not_gt
    have bit : s=false := seen.symm.trans neg
    change (!s) = true
    rw [bit]
    rfl
  split
  · rename_i h
    obtain ⟨active,rfl,j0,jk⟩ := h
    have pos : actual p (0,j,k) = true := decide_eq_true (ordered active j k j0 jk)
    exact seen.symm.trans pos
  · exact seen

#print axioms compatible
end E107ZeroAnchor
