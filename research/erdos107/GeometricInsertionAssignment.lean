import JointInsertionRules

/-! # Refuting the signs of one real placement suffices

For each literal in an input row, a temporary half-plane rule pins its
sorted triple to the actual sign. The ordinary insertion theorem then
applies even when the refutation uses additional facts about this drawing.
-/
namespace E107NormalizedInsertion
open E107JointInsertion (Triple Literal Rule SideOK turn valid row demands unknown)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

variable {N : ℕ}

noncomputable def actual (p : Fin N → Point) (t : Triple N) : Bool := decide (0 < turn p t)

def Canonical (base : ℕ) (t : Triple N) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ base ≤ t.2.2.val

private def first (l : Literal N) : Literal N :=
  if l.1.2.1 < l.1.1 then ((l.1.2.1,l.1.1,l.1.2.2),!l.2) else l
private def last (l : Literal N) : Literal N :=
  if l.1.2.2 < l.1.2.1 then ((l.1.1,l.1.2.2,l.1.2.1),!l.2) else l
private theorem sort_eq (l : Literal N) :
    E107JointInsertion.normalize l = first (last (first l)) := rfl

/-- Every geometric input literal is already sorted. -/
theorem canonical_of_row {base : ℕ} {r : Rule N} (checked : valid base r = true)
    {l : Literal N} (hl : l ∈ row base r) : Canonical base l.1 := by
  obtain ⟨⟨⟨i,j,k⟩,b⟩,h,rfl⟩ := List.mem_map.mp hl
  obtain ⟨member,active⟩ := List.mem_filter.mp h
  have diff := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 _ member)
  change i≠j ∧ i≠k ∧ j≠k at diff
  have live := of_decide_eq_true active
  change base ≤ i.val ∨ base ≤ j.val ∨ base ≤ k.val at live
  rcases lt_or_gt_of_ne diff.1 with ij|ij <;> rcases lt_or_gt_of_ne diff.2.1 with ik|ik <;>
    rcases lt_or_gt_of_ne diff.2.2 with jk|jk <;>
    simp [sort_eq,first,last,Canonical,ij,ij.not_gt,ik,ik.not_gt,jk,jk.not_gt] <;> omega

private def pin (t : Triple N) (bit : Bool) : Rule N :=
  if bit then .halfplane t.2.1 t.1 t.2.2 else .halfplane t.1 t.2.1 t.2.2

private theorem pin_properties (base : ℕ) (t : Triple N) (b : Bool) (h : Canonical base t) :
    valid base (pin t b) = true ∧ demands base (pin t b) = [] ∧ row base (pin t b) = [(t,b)] := by
  rcases t with ⟨i,j,k⟩
  obtain ⟨ij,jk,live⟩ := h
  have ik := ij.trans jk
  have ordinary (a b : Fin N) (ab : a≠b) (ak : a≠k) (bk : b≠k) :
      valid base (.halfplane a b k) = true := by
    change (decide (a≠b ∧ a≠k ∧ b≠k) && true && unknown base (a,b,k)) = true
    simp [unknown, ab, ak, bk, live]
  cases b <;> constructor
  · exact ordinary i j ij.ne ik.ne jk.ne
  · simp [pin,demands,row,E107JointInsertion.requests,unknown,sort_eq,first,last,live,
      ij.not_gt,jk.not_gt]
  · exact ordinary j i ij.ne' jk.ne ik.ne
  · simp [pin,demands,row,E107JointInsertion.requests,unknown,sort_eq,first,last,live,
      ij,ij.not_gt,jk.not_gt]

private theorem pin_side (p : Fin N → Point) (t : Triple N) (nz : turn p t ≠ 0) :
    SideOK p (pin t (actual p t)) := by
  rcases t with ⟨i,j,k⟩
  by_cases pos : 0 < orient (p i) (p j) (p k)
  · have opposite : orient (p j) (p i) (p k) = -orient (p i) (p j) (p k) := by unfold orient; ring
    simpa [pin,actual,turn,pos,SideOK] using opposite.trans_lt (neg_lt_zero.mpr pos)
  · have neg : orient (p i) (p j) (p k)<0 := lt_of_le_of_ne (le_of_not_gt pos) nz
    simpa [pin,actual,turn,pos,SideOK] using neg

/-- Only the actual assignment of a real placement needs to be excluded. -/
theorem force_at_actual (base : ℕ) (rules : List (Rule N)) (p : Fin N → Point)
    (checked : ∀ r ∈ rules, valid base r = true)
    (denied : ¬∀ r ∈ rules, ∃ l ∈ row base r, actual p l.1 = l.2)
    (fixed : ∀ r ∈ rules, ∀ l ∈ demands base r, Signed l.2 (turn p l.1))
    (off : ∀ i j k, i≠j → i≠k → j≠k → (base ≤ i.val ∨ base ≤ j.val ∨ base ≤ k.val) →
      orient (p i) (p j) (p k) ≠ 0)
    (side : ∀ r ∈ rules, SideOK p r) :
    ∃ g : Fin 7 → Fin N, Function.Injective g ∧ (∃ j, base ≤ (g j).val) ∧
      ConvexIndependent ℝ (p ∘ g) := by
  classical
  let lits := rules.flatMap (row base)
  let extra := lits.map fun l => pin l.1 (actual p l.1)
  have shape {l : Literal N} (h : l ∈ lits) : Canonical base l.1 := by
    obtain ⟨r,hr,hl⟩ := List.mem_flatMap.mp h
    exact canonical_of_row (checked r hr) hl
  apply E107JointInsertion.insertions_force base (rules ++ extra) p _ _ _ off _
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact checked _ h
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      exact (pin_properties _ _ _ (shape hl)).1
  · intro d sat
    apply denied
    intro r hr
    obtain ⟨l,hl,value⟩ := sat r (List.mem_append_left _ hr)
    have mem : l ∈ lits := List.mem_flatMap.mpr ⟨r,hr,hl⟩
    obtain ⟨w,hw,bit⟩ := sat (pin l.1 (actual p l.1)) (List.mem_append_right _ (List.mem_map_of_mem mem))
    rw [(pin_properties _ _ _ (shape mem)).2.2] at hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨l,hl,bit.symm.trans value⟩
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact fixed _ h
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      simp [(pin_properties _ _ _ (shape hl)).2.1]
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact side _ h
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      obtain ⟨ij,jk,live⟩ := shape hl
      exact pin_side _ _ (off _ _ _ ij.ne (ij.trans jk).ne jk.ne (Or.inr (Or.inr live)))

#print axioms force_at_actual
end E107NormalizedInsertion
