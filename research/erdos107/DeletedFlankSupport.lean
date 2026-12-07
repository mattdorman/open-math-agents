import SupportedConvexSeven
import AffineCircuitRealization
import OneCrossingSeedAudit

/-! # One seven-label witness disjoint from a set of unused labels

A failed radial rule is impossible. A failed cyclic rule exhibits its own
seven vertices, so they simultaneously avoid every label absent from that
rule. The affine circuit block has no effect on this choice of witnesses.
-/
open private E107RuleSupport.requested from InsertionRuleSupport
namespace E107DeletedSupport
open E107JointInsertion (Rule SideOK vertex)
open E107ZeroCrossing (Label Ordinary FixedRows Extra Below Ordered)
open E107NormalizedInsertion (Inputs actual Compatible Substitution decodedFormula)
open E107ManyWedgeCertificate (Atoms referenceTurn)
open E107MutationSaturation (Point Signed orient)
open E107SingleCrossingInsertion (values)
open Finset

def Outside (S : Finset Label) (r : Rule 33) : Bool :=
  (E107RuleSupport.labels r).all fun i => decide (i∉S)

def Witness (S : Finset Label) (p : Label → Point) : Prop :=
  ∃ g : Fin 7 → Label, (∀ i, g i∉S) ∧ (∃i, Extra (g i)) ∧ ConvexIndependent ℝ (p ∘ g)

theorem ordinary_prefix {g : Sat.Fmla} {vars : Atoms 33} {coords : Array (ℤ×ℤ)} {rules : List (Rule 33)}
    {σ : Substitution 33} (inputs : Inputs 20 coords vars σ g rules) {S : Finset Label}
    (safe : rules.all (Outside S)=true) (p : Label → Point) (given : FixedRows rules p)
    (gp : Ordinary p) (lo : Below p) (sorted : Ordered p) (compatible : Compatible σ (actual p))
    (absent : ¬Witness S p) : (values vars (actual p)).satisfies_fmla g := by
  apply E107SingleCrossingInsertion.source_sat inputs (actual p) compatible
  intro r hr
  by_contra denied
  have check := List.all_eq_true.mp inputs.checked r hr
  have valid := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp check).1)
  have side : SideOK p r := by
    cases r with
    | radial => trivial
    | cyclic => trivial
    | halfplane i j z =>
      have shape : (i.val=0 ∧ j.val=1 ∧ 20≤z.val) ∨ (i.val=0 ∧ 20≤z.val ∧ z<j) :=
        of_decide_eq_true valid.2
      rcases shape with ⟨ci,aj,ez⟩|⟨ci,ez,zj⟩
      · simpa only [SideOK,show i=0 from Fin.ext ci,show j=1 from Fin.ext aj] using lo z ez
      · have eq : i=0 := Fin.ext ci
        rw [eq]
        have rev : orient (p 0) (p j) (p z) = -orient (p 0) (p z) (p j) := by unfold orient; ring
        exact rev.trans_lt (neg_lt_zero.mpr (sorted z j ez zj))
  obtain ⟨s,rfl,old,poly⟩ := E107SupportedConvexSeven.violated p valid.1 (given r hr) gp side denied
  apply absent
  refine ⟨vertex s,?_,old,poly⟩
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp safe _ hr) _
    (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))

theorem physical_prefix {coords : Array (ℤ×ℤ)} {vars : Atoms 33} {σ : Substitution 33}
    {g f : Sat.Fmla} {rules pins : List (Rule 33)} {cuts : List (E107AffineCircuit.Cut 33)}
    (inputs : Inputs 20 coords vars σ g rules) {S : Finset Label} (safe : rules.all (Outside S)=true)
    (affine : decodedFormula vars f=cuts.map (E107AffineCircuit.reduced σ 20))
    (checks : cuts.all (E107AffineCircuit.check 20 coords)=true)
    (exactPins : cuts.flatMap (E107AffineCircuit.demandRules 20)=pins)
    (p : Label → Point) (given : FixedRows (rules ++ pins) p) (gp : Ordinary p)
    (lo : Below p) (sorted : Ordered p) (compatible : Compatible σ (actual p))
    (absent : ¬Witness S p) : (values vars (actual p)).satisfies_fmla (g.and f) := by
  obtain ⟨regular,extra⟩ := E107AffineCircuit.fixed_parts exactPins given
  exact E107AffineCircuit.prefix_of_blocks (ordinary_prefix inputs safe p regular gp lo sorted compatible absent)
    (E107AffineCircuit.block_satisfied_of_projection affine checks p extra gp compatible)

def omitted : Finset Label := {8,19}

/-- Only the two anchors and the sixteen retained flank labels supply
order-type comparisons. -/
def RetainedOrder (p : Label → Point) : Prop := ∀ i j k : Label,
  i.val<19 → j.val<19 → k.val<19 → i≠8 → j≠8 → k≠8 →
  referenceTurn E107ZeroCrossingSources.coords i j k≠0 →
  0<(referenceTurn E107ZeroCrossingSources.coords i j k : ℝ)*orient (p i) (p j) (p k)

theorem fixed_from_eighteen {rules : List (Rule 33)} (safe : rules.all (Outside omitted)=true)
    (truth : E107OneCrossingSeed.TrueRows rules) {p : Label → Point} (order : RetainedOrder p) :
    FixedRows rules p := by
  intro r hr d hd
  have used := E107RuleSupport.requested (List.mem_filter.mp hd).1
  have keep (i : Label) (mem : i ∈ E107RuleSupport.labels r) : i≠8 ∧ i≠19 := by
    have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp safe _ hr) i mem)
    simpa only [omitted,mem_insert,mem_singleton,not_or] using h
  have small : d.1.1.val<20 ∧ d.1.2.1.val<20 ∧ d.1.2.2.val<20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  have bound (i : Label) (h : i.val<20) (ne : i≠19) : i.val<19 := by
    have : i.val≠19 := fun eq=>ne (Fin.ext eq)
    omega
  have i := keep _ used.1
  have j := keep _ used.2.1
  have k := keep _ used.2.2
  have ofType := order _ _ _ (bound _ small.1 i.2) (bound _ small.2.1 j.2) (bound _ small.2.2 k.2) i.1 j.1 k.1
  have hz := truth _ hr _ hd
  cases bit : d.2
  · simp only [bit,Bool.false_eq_true,if_false] at hz
    have neg : (referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 : ℝ)<0 := by exact_mod_cast hz
    exact ((mul_pos_iff.mp (ofType hz.ne)).resolve_left (fun s=>neg.not_gt s.1)).2
  · simp only [bit,if_true] at hz
    have pos : (0:ℝ)<referenceTurn E107ZeroCrossingSources.coords d.1.1 d.1.2.1 d.1.2.2 := by exact_mod_cast hz
    exact (mul_pos_iff_of_pos_left pos).mp (ofType hz.ne')

#print axioms ordinary_prefix
#print axioms physical_prefix
#print axioms fixed_from_eighteen
end E107DeletedSupport
