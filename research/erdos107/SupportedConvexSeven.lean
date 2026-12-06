import SingleCrossingInsertion
import InsertionRuleSupport

/-! # A failed geometric row exhibits its own seven labels

The determinant identity rules out a radial failure. When a cyclic row
fails, its listed vertices, including an inserted vertex, form the polygon.
Thus a label absent from all source rules is absent from the witness.
-/
open private E107JointInsertion.recover E107JointInsertion.radial_impossible
  E107JointInsertion.cycleTriples from JointInsertionRules

namespace E107SupportedConvexSeven
open E107MutationSaturation (Point orient Signed convex_of_order)
open E107JointInsertion (Rule Seven vertex valid row demands SideOK turn requests)
open E107NormalizedInsertion (actual Inputs)
open E107ZeroCrossing (Label Ordinary FixedRows Below Ordered Extra)
open E107ManyWedgeCertificate (Atoms)
open E107SingleCrossingInsertion (constants values)
open E107RuleSupport (labels)
open scoped Classical

/-- A non-satisfied source must itself be the cyclic order of the seven witnesses. -/
theorem violated {N base : ℕ} {r : Rule N} (p : Fin N → Point)
    (check : valid base r = true)
    (given : ∀ l ∈ demands base r, Signed l.2 (turn p l.1))
    (ordinary : ∀ i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k) ≠ 0)
    (side : SideOK p r) (denied : ¬∃ l ∈ row base r, actual p l.1 = l.2) :
    ∃ s : Seven N, r = .cyclic s ∧ (∃ i, base ≤ (vertex s i).val) ∧
      ConvexIndependent ℝ (p ∘ vertex s) := by
  have data := E107JointInsertion.recover check given (fun i j k ij ik jk _ => ordinary i j k ij ik jk) denied
  have shape := (Bool.and_eq_true_iff.mp check).2
  cases r with
  | halfplane a b z => exact False.elim (side.not_gt (data ((a,b,z),true) (by simp [requests])))
  | radial o a b c d mask => exact False.elim (E107JointInsertion.radial_impossible shape data)
  | cyclic s =>
    obtain ⟨j,_,ins⟩ := List.any_eq_true.mp shape
    refine ⟨s,rfl,⟨j,of_decide_eq_true ins⟩,convex_of_order ?_⟩
    intro i j k ij jk
    apply data ((vertex s i,vertex s j,vertex s k),true)
    simp only [requests,List.mem_map,E107JointInsertion.cycleTriples,List.bind_eq_flatMap,List.mem_flatMap]
    exact ⟨_,⟨i,List.mem_finRange _,j,List.mem_finRange _,k,List.mem_finRange _,by simp [ij,jk]⟩,rfl⟩

def Avoids (unused : Label) (r : Rule 33) := (labels r).all (· != unused)

/-- A heptagon through an old point which omits the specified label. -/
def Witness (unused : Label) (p : Label → Point) : Prop :=
  ∃ g : Fin 7 → Label, (∀ i, g i ≠ unused) ∧ (∃ j, Extra (g j)) ∧ ConvexIndependent ℝ (p ∘ g)

theorem ordinary_prefix {g : Sat.Fmla} {vars : Atoms 33} {coords : Array (ℤ×ℤ)} {rules : List (Rule 33)}
    (inputs : Inputs 20 coords vars constants g rules) (unused : Label)
    (safe : rules.all (Avoids unused) = true) (p : Label → Point)
    (given : FixedRows rules p) (gp : Ordinary p) (lo : Below p) (sort : Ordered p)
    (absent : ¬Witness unused p) : (values vars (actual p)).satisfies_fmla g := by
  apply E107SingleCrossingInsertion.source_sat inputs (actual p) (E107SingleCrossingInsertion.compatible p lo sort)
  intro r hr
  by_contra denied
  have ck := List.all_eq_true.mp inputs.checked r hr
  have shape := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ck).1
  have side : SideOK p r := by
    cases r with
    | radial => trivial
    | cyclic => trivial
    | halfplane a b z =>
      have param : (a.val = 0 ∧ b.val = 1 ∧ 20 ≤ z.val) ∨ (a.val=0 ∧ 20 ≤ z.val ∧ z<b) :=
        of_decide_eq_true shape.2
      rcases param with ⟨ha,hb,hz⟩|⟨ha,hz,zb⟩
      · have eqA : a=0 := Fin.ext ha
        have eqB : b=1 := Fin.ext hb
        simpa only [SideOK,eqA,eqB] using lo z hz
      · have eqA : a=0 := Fin.ext ha
        subst a
        have rev : orient (p 0) (p b) (p z) = -orient (p 0) (p z) (p b) := by unfold orient;ring
        exact rev.trans_lt (neg_lt_zero.mpr (sort _ _ hz zb))
  obtain ⟨s,rfl,ins,ind⟩ := violated p shape.1 (given r hr) gp side denied
  refine absent ⟨vertex s,?_,ins,ind⟩
  intro i
  apply bne_iff_ne.mp
  exact List.all_eq_true.mp (List.all_eq_true.mp safe _ hr) _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

#print axioms violated
#print axioms ordinary_prefix
end E107SupportedConvexSeven
