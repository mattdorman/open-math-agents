import SingleCrossingCounter
import NormalizedInsertionCertificate
import ZeroCrossingGeometry

/-! # Geometric interpretation of the global one-crossing formula

All thirteen old points retain their order at anchor 0. Both anchor
comparisons for each old/flank pair remain separate source literals.
The only orientation substitutions are the side and old-order constants.
The physical signs extend over the 1543 counter clauses whenever at most
one of the 221 flank-to-old open segments crosses the open anchor chord. -/

namespace E107SingleCrossingInsertion
open E107MutationSaturation (Point Signed orient)
open E107JointInsertion (Rule Triple row demands SideOK)
open E107ManyWedgeCertificate (Atoms atom decode)
open E107NormalizedInsertion (Substitution Compatible actual Holds Image Inputs decodedFormula reducedRow)
open E107ZeroCrossing (Label Wing Extra Ordinary Above Below Ordered FixedRows Witness)
open E107SingleCrossingCounter (PairIndex leftIndex rightIndex assumptions bounded)
open scoped Classical

def wing (i : PairIndex) : Label := ⟨i.val%17+2,by omega⟩
def old (i : PairIndex) : Label := ⟨i.val/17+20,by omega⟩

/-- Compare the formula input's actual orientation lookup table with the
counter's hard arithmetical indices. No ordering of the coordinates is assumed. -/
def Grid (vars : Atoms 33) : Prop := ∀ i : PairIndex,
  atom vars (leftIndex i.val) = (0,wing i,old i) ∧ atom vars (rightIndex i.val) = (1,wing i,old i)

def gridCheck (vars : Atoms 33) : Bool := (List.finRange 221).all fun i =>
  decide (atom vars (leftIndex i.val) = (0,wing i,old i) ∧ atom vars (rightIndex i.val) = (1,wing i,old i))

theorem grid_of_check {vars : Atoms 33} (checked : gridCheck vars=true) : Grid vars :=
  fun i => of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_finRange i))

def constants : Substitution 33
  | ((i,j,k),s) =>
    if i=0 ∧ j=1 ∧ 20 ≤ k.val then .known (!s)
    else if i=0 ∧ 20 ≤ j.val ∧ j<k then .known s
    else .literal ((i,j,k),s)

theorem compatible (p : Label → Point) (lo : Below p) (sorted : Ordered p) : Compatible constants (actual p) := by
  rintro ⟨⟨i,j,k⟩,s⟩ h
  dsimp only [constants]
  split
  · rename_i clause
    obtain ⟨rfl,rfl,ez⟩ := clause
    have neg : actual p (0,1,k)=false := decide_eq_false (lo k ez).not_gt
    change (!s)=true
    have bit : s=false := h.symm.trans neg
    rw [bit];rfl
  split
  · rename_i clause
    obtain ⟨rfl,ej,jk⟩ := clause
    have pos : actual p (0,j,k)=true := decide_eq_true (sorted j k ej jk)
    exact h.symm.trans pos
  · exact h

def values (vars : Atoms 33) (d : Triple 33 → Bool) : Sat.Valuation := fun k => d (atom vars k)=true

/-- Uniqueness phrased in actual open segments. This is also the
pointwise form of a cardinality-at-most-one statement about crossing pairs. -/
def UniqueCrossing (p : Label → Point) : Prop := ∀ r z s w : Label,
  Wing r → Extra z → ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z)) →
  Wing s → Extra w → ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p s) (p w)) →
  r=s ∧ z=w

private theorem wing_mem (i : PairIndex) : Wing (wing i) := by unfold Wing wing;dsimp;omega
private theorem old_mem (i : PairIndex) : Extra (old i) := by unfold Extra old;dsimp;omega

theorem physical_one {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (gp : Ordinary p) (hi : Above p) (lo : Below p) (one : UniqueCrossing p) :
    E107SingleCrossingCounter.AtMostOne (values vars (actual p)) := by
  have hit (i : PairIndex) (diff : E107SingleCrossingCounter.Different (values vars (actual p)) i.val) :
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p (wing i)) (p (old i))) := by
    intro disjoint
    have wingOK := wing_mem i
    have oldOK := old_mem i
    have common := (E107ZeroCrossing.zero_crossing_iff (hi _ wingOK) (lo _ oldOK) (gp 0 (wing i) (old i)
      (by intro h; rw [←h] at wingOK; exact (by decide : ¬Wing 0) wingOK)
      (by intro h; rw [←h] at oldOK; exact (by decide : ¬Extra 0) oldOK)
      (by intro h; have upper := wingOK.2; rw [h] at upper; unfold Extra at oldOK;omega))).mp disjoint
    apply diff
    change (actual p (atom vars (leftIndex i.val))=true ↔ actual p (atom vars (rightIndex i.val))=true)
    rw [(grid i).1,(grid i).2]
    exact ⟨fun h => decide_eq_true (common.mp (of_decide_eq_true h)),
      fun h => decide_eq_true (common.mpr (of_decide_eq_true h))⟩
  intro i j di dj
  obtain ⟨wr,wz⟩ := one _ _ _ _ (wing_mem i) (old_mem i) (hit i di) (wing_mem j) (old_mem j) (hit j dj)
  have rem := congrArg Fin.val wr
  have quot := congrArg Fin.val wz
  apply Fin.ext
  dsimp [wing] at rem;dsimp [old] at quot
  omega

/-- Any geometric clause family may serve as the prefix. Its source theorem
need only construct the ordinary orientation valuation under heptagon avoidance.
The counter's auxiliary variables are provided here independently. -/
theorem force_prefix {g : Sat.Fmla} {vars : Atoms 33} (grid : gridCheck vars=true)
    (bound : bounded g=true) (refutation : (g.and assumptions).proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p) (one : UniqueCrossing p)
    (prefix_sound : ¬Witness p → (values vars (actual p)).satisfies_fmla g) : Witness p := by
  by_contra absent
  exact E107SingleCrossingCounter.excludes bound refutation (values vars (actual p))
    (physical_one (grid_of_check grid) p gp hi lo one) (prefix_sound absent)

theorem sat_member (vars : Atoms 33) (d : Triple 33 → Bool) {c : List Sat.Literal} {lit : Sat.Literal}
    (mem : lit∈c) (ok : d (decode vars lit).1 = (decode vars lit).2) : (values vars d).satisfies c := by
  induction c with
  | nil => cases mem
  | cons a c ih =>
    intro no
    rcases List.mem_cons.mp mem with eq|rest
    · subst a
      cases lit with
      | pos k => exact (no ok).elim
      | neg k =>
        change d (atom vars k)=true at no
        change d (atom vars k)=false at ok
        simp [ok] at no
    · exact ih rest

theorem source_sat {g : Sat.Fmla} {vars : Atoms 33} {σ : Substitution 33}
    {coords : Array (ℤ×ℤ)} {rules : List (Rule 33)} (h : Inputs 20 coords vars σ g rules)
    (d : Triple 33 → Bool) (compat : Compatible σ d)
    (all : ∀ r∈rules, ∃ l ∈ row 20 r, d l.1=l.2) : (values vars d).satisfies_fmla g := by
  constructor
  intro c hc
  have belongs : (c : List Sat.Literal).map (fun x => Image.literal (decode vars x)) ∈ decodedFormula vars g :=
    List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [h.rows] at belongs
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp belongs
  obtain ⟨l,hl,yes⟩ := all r hr
  have sat := compat l yes
  have keep : σ l != .known false := by
    cases e : σ l with
    | literal t => simp
    | known b => cases b <;> simp_all [Holds]
  have mem : σ l ∈ reducedRow σ 20 r := List.mem_eraseDups.mpr
    (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,hl,rfl⟩,keep⟩)
  rw [eq] at mem
  obtain ⟨lit,inside,e⟩ := List.mem_map.mp mem
  rw [←e] at sat
  exact sat_member vars d inside sat

/-- Avoidance forces a true signed literal in each valid geometric row
at the actual orientation assignment. -/
theorem actual_rows {rules : List (Rule 33)} (p : Label → Point)
    (valid : ∀ r∈rules, E107JointInsertion.valid 20 r=true)
    (given : FixedRows rules p) (gp : Ordinary p) (side : ∀ r∈rules, SideOK p r)
    (absent : ¬Witness p) : ∀ r∈rules, ∃ l∈row 20 r, actual p l.1=l.2 := by
  by_contra h
  exact absent (E107NormalizedInsertion.force_at_actual 20 rules p valid h given
    (fun i j k ij ik jk _ => gp _ _ _ ij ik jk) side)

/-- Kernel-checked ordinary source rows are satisfied before the
one-crossing auxiliary block or any further affine rows are added. -/
theorem ordinary_prefix {g : Sat.Fmla} {vars : Atoms 33} {coords : Array (ℤ×ℤ)} {rules : List (Rule 33)}
    (inputs : Inputs 20 coords vars constants g rules) (p : Label → Point)
    (given : FixedRows rules p) (gp : Ordinary p) (lo : Below p)
    (sorted : Ordered p) (absent : ¬Witness p) : (values vars (actual p)).satisfies_fmla g := by
  have checked (r : Rule 33) (hr : r∈rules) := List.all_eq_true.mp inputs.checked r hr
  apply source_sat inputs (actual p) (compatible p lo sorted)
  apply actual_rows p (fun r hr => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked r hr)).1).1)
    given gp ?_ absent
  intro r hr
  cases r with
  | radial o a b c d m => trivial
  | cyclic s => trivial
  | halfplane a b z =>
    have shape : (a.val=0 ∧ b.val=1 ∧ 20 ≤ z.val) ∨ (a.val=0 ∧ 20 ≤ z.val ∧ z<b) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked _ hr)).1).2
    rcases shape with ⟨ha,hb,hz⟩|⟨ha,hz,zb⟩
    · have eqA : a=0 := Fin.ext ha
      have eqB : b=1 := Fin.ext hb
      simpa only [SideOK,eqA,eqB] using lo z hz
    · have eqA : a=0 := Fin.ext ha
      subst a
      have rev : orient (p 0) (p b) (p z) = -orient (p 0) (p z) (p b) := by unfold orient;ring
      exact rev.trans_lt (neg_lt_zero.mpr (sorted z b hz zb))
/-- The ordinary geometric sources alone may be used when their global
one-crossing formula already refutes. -/
theorem force {g : Sat.Fmla} {vars : Atoms 33} {coords : Array (ℤ×ℤ)} {rules : List (Rule 33)}
    (inputs : Inputs 20 coords vars constants g rules)
    (grid : gridCheck vars=true) (bound : bounded g=true)
    (refutation : (g.and assumptions).proof Sat.Clause.nil) (p : Label → Point)
    (given : FixedRows rules p) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (sorted : Ordered p) (one : UniqueCrossing p) : Witness p :=
  force_prefix grid bound refutation p gp hi lo one (ordinary_prefix inputs p given gp lo sorted)

#print axioms grid_of_check
#print axioms ordinary_prefix
#print axioms compatible
#print axioms physical_one
#print axioms force_prefix
#print axioms force
end E107SingleCrossingInsertion
