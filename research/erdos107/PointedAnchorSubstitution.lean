import ZeroAnchorSubstitution
import ZeroCrossingGeometry

/-! # Sign substitutions with one marked old point

The twelve ordinary old labels 20 through 31 may be sorted around anchor 0.
The last old point has independent angular rank. For each flank, the two
signs at that point can stay independent, agree, be opposite, or take two
specified values. These alternatives are inputs to a concrete certificate.
-/
namespace E107PointedAnchor
open E107ZeroCrossing (Label Wing Extra Below)
open E107NormalizedInsertion (Image Substitution Compatible Holds actual)
open E107MutationSaturation (Point orient Signed)

inductive Relation where
  | independent | same | opposite | values (right left : Bool)
  deriving DecidableEq

def required (p : Label → Point) (r : Label) : Relation → Prop
  | .independent => True
  | .same => 0<orient (p 0) (p r) (p 32) ↔ 0<orient (p 1) (p r) (p 32)
  | .opposite => 0<orient (p 0) (p r) (p 32) ↔ ¬0<orient (p 1) (p r) (p 32)
  | .values c a => Signed c (orient (p 0) (p r) (p 32)) ∧ Signed a (orient (p 1) (p r) (p 32))

private def markedImage (m : Relation) (i j : Label) (s : Bool) : Image 33 :=
  match m with
  | .independent => .literal ((i,j,32),s)
  | .same => if i=1 then .literal ((0,j,32),s) else .literal ((i,j,32),s)
  | .opposite => if i=1 then .literal ((0,j,32),!s) else .literal ((i,j,32),s)
  | .values c a => .known (s == (if i=0 then c else a))

/-- `allRanked = false` reserves label 32 and keeps its rank free. -/
def substitution (allRanked : Bool) (profile : Label → Relation) : Substitution 33
  | ((i,j,k),s) =>
    if k=32 ∧ Wing j ∧ (i=0 ∨ i=1) then markedImage (profile j) i j s
    else if allRanked=false ∧ i=0 ∧ Extra j ∧ j<k ∧ k=32 then .literal ((i,j,k),s)
    else E107ZeroAnchor.substitution 20 true ((i,j,k),s)

private theorem actual_eq {p : Label → Point} {r z : Label}
    (h : 0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z)) :
    actual p (0,r,z) = actual p (1,r,z) := by
  by_cases h₀ : 0<orient (p 0) (p r) (p z)
  · exact (decide_eq_true h₀).trans (decide_eq_true (h.mp h₀)).symm
  · exact (decide_eq_false h₀).trans (decide_eq_false (fun x => h₀ (h.mpr x))).symm

private theorem signed_value {p : Label → Point} {i j k : Label} {s : Bool}
    (h : Signed s (orient (p i) (p j) (p k))) : actual p (i,j,k)=s := by
  cases s
  · exact decide_eq_false (show orient (p i) (p j) (p k)<0 from h).not_gt
  · exact decide_eq_true h

private theorem marked_ok {p : Label → Point} {i j : Label} {s : Bool} {m : Relation}
    (anchor : i=0 ∨ i=1) (hm : required p j m) (seen : actual p (i,j,32)=s) :
    Holds (actual p) (markedImage m i j s) := by
  cases m with
  | independent => exact seen
  | same =>
    rcases anchor with rfl|rfl
    · exact seen
    · exact (actual_eq hm).trans seen
  | opposite =>
    rcases anchor with rfl|rfl
    · exact seen
    · change actual p (0,j,32) = !s
      by_cases h : 0<orient (p 0) (p j) (p 32)
      · have bit : s=false := seen.symm.trans (decide_eq_false (hm.mp h))
        rw [bit]; exact decide_eq_true h
      · have pos : 0<orient (p 1) (p j) (p 32) := by_contra fun no => h (hm.mpr no)
        have bit : s=true := seen.symm.trans (decide_eq_true pos)
        rw [bit]; exact decide_eq_false h
  | values c a =>
    rcases anchor with rfl|rfl
    · have bit : s=c := seen.symm.trans (signed_value hm.1)
      simp [markedImage,Holds,bit]
    · have bit : s=a := seen.symm.trans (signed_value hm.2)
      simp [markedImage,Holds,bit]

/-- The marked point needs exactly the orientation facts specified at its flanks. -/
theorem compatible (allRanked : Bool) (profile : Label → Relation) (p : Label → Point)
    (below : Below p)
    (ordered : ∀ i j : Label, Extra i → i<j → (allRanked=true ∨ j≠32) → 0<orient (p 0) (p i) (p j))
    (ordinary : ∀ r z : Label, Wing r → Extra z → z≠32 →
      (0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z)))
    (marked : ∀ r : Label, Wing r → required p r (profile r)) :
    Compatible (substitution allRanked profile) (actual p) := by
  rintro ⟨⟨i,j,k⟩,s⟩ seen
  change actual p (i,j,k)=s at seen
  dsimp only [substitution]
  split
  · rename_i h
    obtain ⟨rfl,wing,anchor⟩ := h
    exact marked_ok anchor (marked j wing) seen
  · rename_i notMarked
    split
    · exact seen
    · rename_i notFree
      dsimp only [E107ZeroAnchor.substitution]
      split
      · rename_i h
        obtain ⟨rfl,start,stop,old⟩ := h
        have wing : Wing j := ⟨start,by omega⟩
        exact (actual_eq (ordinary j k wing old (fun eq => notMarked ⟨eq,wing,Or.inr rfl⟩))).trans seen
      split
      · rename_i h
        obtain ⟨_,rfl,rfl,old⟩ := h
        have bit : s=false := seen.symm.trans (decide_eq_false (below k old).not_gt)
        change (!s)=true
        rw [bit]; rfl
      split
      · rename_i h
        obtain ⟨_,rfl,old,jk⟩ := h
        apply seen.symm.trans (decide_eq_true (ordered j k old jk _))
        by_cases rank : allRanked=true
        · exact Or.inl rank
        · exact Or.inr fun eq => notFree ⟨Bool.eq_false_iff.mpr rank,rfl,old,jk,eq⟩
      · exact seen

/-- Leave the marked comparison at a specified flank unpaired. -/
def exceptFlank (flank r : Label) : Relation := if r=flank then .independent else .same

theorem omit_eq {flank : Label} {l : E107JointInsertion.Literal 33} (away : l.1≠(1,flank,32)) :
    E107ZeroAnchor.substitution 20 true l = substitution true (exceptFlank flank) l := by
  rcases l with ⟨⟨i,j,k⟩,s⟩
  by_cases h : k=32 ∧ Wing j ∧ (i=0 ∨ i=1)
  · rw [substitution,if_pos h]
    obtain ⟨hk,wing,anchor⟩ := h
    subst k
    have one : j≠1 := by rintro rfl; exact (by decide : ¬Wing 1) wing
    have low : ¬20≤j.val := by have := wing.2; omega
    have stop : j.val+1<20 := by have := wing.2; omega
    rcases anchor with rfl|rfl
    · by_cases eq : j=flank
      · subst flank
        simp [exceptFlank,markedImage,E107ZeroAnchor.substitution,one,low]
      · simp [exceptFlank,eq,markedImage,E107ZeroAnchor.substitution,one,low]
    · have ne : j≠flank := by rintro rfl; exact away rfl
      simp [exceptFlank,ne,markedImage,E107ZeroAnchor.substitution,wing.1,stop]
  · simp [substitution,h]

/-- Realise precisely the side and ray-order unit clauses that this profile assumes. -/
def Units (allRanked : Bool) (rules : List (E107JointInsertion.Rule 33)) : Prop :=
  ∀ {a b z}, E107JointInsertion.Rule.halfplane a b z ∈ rules →
    (a=0 ∧ b=1 ∧ Extra z) ∨ (a=0 ∧ Extra z ∧ z<b ∧ (allRanked=true ∨ b≠32))

theorem force {allRanked : Bool} {profile : Label → Relation} {coords : Array (ℤ×ℤ)}
    {rules : List (E107JointInsertion.Rule 33)}
    (audit : E107NormalizedInsertion.Audit 20 coords rules (substitution allRanked profile))
    (units : Units allRanked rules) (p : Label → Point) (given : E107ZeroCrossing.FixedRows rules p)
    (gp : E107ZeroCrossing.Ordinary p) (lo : Below p)
    (ranks : ∀ i j : Label, Extra i → i<j → (allRanked=true ∨ j≠32) → 0<orient (p 0) (p i) (p j))
    (ordinary : ∀ r z : Label, Wing r → Extra z → z≠32 →
      (0<orient (p 0) (p r) (p z) ↔ 0<orient (p 1) (p r) (p z)))
    (marked : ∀ r : Label, Wing r → required p r (profile r)) : E107ZeroCrossing.Witness p := by
  apply E107NormalizedInsertion.force audit p (compatible allRanked profile p lo ranks ordinary marked)
    given (fun i j k h₁ h₂ h₃ _ => gp i j k h₁ h₂ h₃)
  intro r hr
  cases r with
  | radial o a b c d m => trivial
  | cyclic s => trivial
  | halfplane a b z =>
    rcases units hr with ⟨rfl,rfl,hz⟩|⟨rfl,hz,zb,allowed⟩
    · exact lo z hz
    · have eq : orient (p 0) (p b) (p z) = -orient (p 0) (p z) (p b) := by unfold orient; ring
      exact eq.trans_lt (neg_lt_zero.mpr (ranks z b hz zb allowed))

#print axioms omit_eq
#print axioms force
#print axioms compatible
end E107PointedAnchor
