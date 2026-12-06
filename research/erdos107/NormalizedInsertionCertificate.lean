import GeometricInsertionAssignment
import ManyWedgeCertificate

/-! # Refutations with geometrically equivalent orientation signs

A substitution can identify two signed literals or replace a sign with a
known truth value. The kernel compares the supplied clauses with the
result of the substitution on each retained geometric rule. The resulting
refutation applies to every placement whose actual signs respect it.
-/
namespace E107NormalizedInsertion
open Lean Elab Command Meta
open E107JointInsertion (Triple Literal Rule)
open E107MutationSaturation (Point orient Signed)
open E107ManyWedgeCertificate (Atoms atom decode validInput)

inductive Image (N : ℕ) where
  | known (value : Bool)
  | literal (l : Literal N)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

abbrev Substitution (N : ℕ) := Literal N → Image N

def Holds {N : ℕ} (d : Triple N → Bool) : Image N → Prop
  | .known b => b = true
  | .literal l => d l.1=l.2

def Compatible {N : ℕ} (σ : Substitution N) (d : Triple N → Bool) : Prop :=
  ∀ l, d l.1 = l.2 → Holds d (σ l)

/-- A false constant drops from the clause. A true constant prevents the rule
from matching a retained DIMACS clause. Equal literals keep their first occurrence. -/
def reducedRow {N : ℕ} (σ : Substitution N) (base : ℕ) (r : Rule N) :=
  (((E107JointInsertion.row base r).map σ).filter fun a => a != .known false).eraseDups

def decodedFormula {N : ℕ} [NeZero N] (vars : Atoms N) (f : Sat.Fmla) :=
  f.map fun c => (c : List Sat.Literal).map fun x => Image.literal (decode vars x)

structure Audit {N : ℕ} (base : ℕ) (coords : Array (ℤ×ℤ)) (rules : List (Rule N))
    (σ : Substitution N) : Prop where
  checked : rules.all (validInput base coords) = true
  no_assignment : ∀ d : Triple N → Bool, Compatible σ d →
    ¬∀ r ∈ rules, ∃ l ∈ E107JointInsertion.row base r, d l.1=l.2

variable {N base : ℕ} {coords : Array (ℤ×ℤ)} {rules : List (Rule N)} {σ : Substitution N}

theorem Audit.sources_valid (audit : Audit base coords rules σ) {r : Rule N} (h : r ∈ rules) :
    E107JointInsertion.valid base r = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit.checked _ h)).1).1

theorem Audit.ranked_halfplanes (audit : Audit base coords rules σ) {a b z : Fin N}
    (hr : Rule.halfplane a b z ∈ rules) :
    (a.val=0 ∧ b.val=1 ∧ base ≤ z.val) ∨ (a.val=0 ∧ base ≤ z.val ∧ z<b) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit.checked _ hr)).1).2

theorem Audit.reference_checks (audit : Audit base coords rules σ) {r : Rule N} (hr : r ∈ rules)
    {t : Literal N} (ht : t∈E107JointInsertion.demands base r) :
    if t.2 then 0 < E107ManyWedgeCertificate.referenceTurn coords t.1.1 t.1.2.1 t.1.2.2
    else E107ManyWedgeCertificate.referenceTurn coords t.1.1 t.1.2.1 t.1.2.2 < 0 := by
  have cmp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit.checked _ hr)).2 t ht
  cases bit : t.2 <;> simpa only [E107ManyWedgeCertificate.correct,bit,Bool.false_eq_true,
    if_false,if_true,decide_eq_true_eq] using cmp

/-- A normalized refutation forces a genuine heptagon in every placement
that realizes its sign identifications and its original geometric premises. -/
theorem force (audit : Audit base coords rules σ) (p : Fin N → Point)
    (agreement : Compatible σ (actual p))
    (given : ∀ r ∈ rules, ∀ l ∈ E107JointInsertion.demands base r,
      Signed l.2 (E107JointInsertion.turn p l.1))
    (off : ∀ i j k, i≠j → i≠k → j≠k → (base ≤ i.val ∨ base ≤ j.val ∨ base ≤ k.val) →
      orient (p i) (p j) (p k) ≠ 0) (side : ∀ r ∈ rules, E107JointInsertion.SideOK p r) :
    ∃ g : Fin 7 → Fin N, Function.Injective g ∧ (∃ j, base ≤ (g j).val) ∧
      ConvexIndependent ℝ (p ∘ g) :=
  force_at_actual base rules p (fun _ hr => audit.sources_valid hr)
    (audit.no_assignment _ agreement) given off side

private theorem sat_of_member [NeZero N] (vars : Atoms N)
    (d : Triple N → Bool) {lit : Sat.Literal} {c : List Sat.Literal} (mem : lit ∈ c)
    (value : d (decode vars lit).1 = (decode vars lit).2) :
    Sat.Valuation.satisfies (fun i => d (atom vars i)=true) c := by
  induction c with
  | nil => cases mem
  | cons head tail ih =>
    intro neg
    rcases List.mem_cons.mp mem with eq|rest
    · subst head
      cases lit with
      | pos i => exact (neg value).elim
      | neg i =>
        change d (atom vars i)=true at neg
        change d (atom vars i)=false at value
        simp [value] at neg
    · exact ih rest

structure Inputs [NeZero N] (base : ℕ) (coords : Array (ℤ×ℤ)) (vars : Atoms N)
    (σ : Substitution N) (formula : Sat.Fmla) (rules : List (Rule N)) : Prop where
  rows : decodedFormula vars formula = rules.map (reducedRow σ base)
  checked : rules.all (validInput base coords) = true

theorem of_refutation [NeZero N] (base : ℕ) (coords : Array (ℤ×ℤ)) (rules : List (Rule N))
    (vars : Atoms N) (σ : Substitution N) (formula : Sat.Fmla)
    (certificate : formula.proof Sat.Clause.nil) (sources : Inputs base coords vars σ formula rules) :
    Audit base coords rules σ := by
  refine ⟨sources.checked,?_⟩
  intro d compatible all
  apply certificate (fun i => d (atom vars i)=true)
  constructor
  intro c hc
  have belongs : (c : List Sat.Literal).map (fun x => Image.literal (decode vars x)) ∈ decodedFormula vars formula :=
    List.mem_map.mpr ⟨c,hc,rfl⟩
  rw [sources.rows] at belongs
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp belongs
  obtain ⟨l,hl,value⟩ := all r hr
  have sat := compatible l value
  have keep : σ l != .known false := by
    cases e : σ l with
    | literal t => simp
    | known b => cases b <;> simp_all [Holds]
  have member : σ l ∈ reducedRow σ base r := by
    apply List.mem_eraseDups.mpr
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,hl,rfl⟩,keep⟩
  rw [eq] at member
  obtain ⟨lit,h,eq'⟩ := List.mem_map.mp member
  rw [←eq'] at sat
  exact sat_of_member vars d h sat

#print axioms of_refutation
#print axioms force
end E107NormalizedInsertion
