import NineParityGadget
import OneCrossingPointed
import ZeroCrossingSurvival
import AffineCircuitRealization
import InsertionFormulaMatch

/-! # Interpreting a nine-point parity gadget on the stationary drawing

A finite check verifies each directed triple against its normalized DIMACS
atom or its fixed value. The ordinary atoms use the same nineteen seed
labels and thirteen sorted old points as the stationary heptagon search.
The spare moving position supplies no fixed sign. -/

open private E107JointInsertion.normalize_sign from JointInsertionRules

namespace E107NineParityPhysical
open E107NineParity
open E107JointInsertion (Triple Literal turn normalize)
open E107MutationSaturation (Point orient Signed)
open E107ZeroCrossing (Label Ordinary Below Ordered)
open E107ZeroCrossingSeed (MatchesSeed)
open E107ZeroCrossingSources (coords)
open E107ManyWedgeCertificate (Atoms atom referenceTurn)
open E107SingleCrossingCounter (physicalCount)
open E107SingleCrossingInsertion (values)
open E107NormalizedInsertion (actual)
open scoped Classical

structure Source where
  labels : Fin 9 → Label
  views : Grid

def localTriple (s : Source) (r : Fin 9) (j : Fin 4) : Triple 33 :=
  let t := factor r j
  (s.labels t.1,s.labels t.2.1,s.labels t.2.2)

def distinct (t : Triple 33) : Prop := t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2
private instance (t : Triple 33) : Decidable (distinct t) := by unfold distinct;infer_instance

private def unknownView (vars : Atoms 33) (n : Literal 33) : View → Bool
  | .constant _ => false
  | .atom k pol => decide (k<physicalCount ∧ atom vars k=n.1 ∧ pol=n.2)

noncomputable def projected (vars : Atoms 33) (t : Triple 33) (x : View) : Bool :=
  let n := normalize (t,true)
  let a := n.1.1
  let b := n.1.2.1
  let c := n.1.2.2
  decide (distinct t ∧ a<b ∧ b<c) &&
    if c.val<19 then
      let ref :=  referenceTurn coords a b c
      decide (ref≠0 ∧ x=View.constant (decide (0<ref)==n.2))
    else if c.val<20 then false
    else if a=0 ∧ b=1 then decide (x=View.constant (!n.2))
    else if a=0 ∧ 20 ≤ b.val then decide (x=View.constant n.2)
    else unknownView vars n x

noncomputable def checked (vars : Atoms 33) (s : Source) :=
  ((List.finRange 9).all fun i => s.labels i != 19) &&
  (List.finRange 9).all fun r => (List.finRange 4).all fun j => projected vars (localTriple s r j) (s.views r j)

private theorem actual_iff (p : Label → Point) (t : Triple 33) (b : Bool) (nz : turn p t≠0) :
    actual p t=b ↔ Signed b (turn p t) := by
  cases b
  · change decide (0<turn p t)=false ↔ turn p t<0
    rw [decide_eq_false_iff_not]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) nz,fun h => h.not_gt⟩
  · simp [actual,Signed]

private theorem checked_value (vars : Atoms 33) (t : Triple 33) (q : View) (check : projected vars t q=true)
    (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p) (ranked : Ordered p) :
    q.below physicalCount ∧ Signed (q.eval (values vars (actual p))) (turn p t) := by
  let n := normalize (t,true)
  let a := n.1.1
  let b := n.1.2.1
  let c := n.1.2.2
  obtain ⟨valid,how⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨dt,ab,bc⟩ : distinct t ∧ a<b ∧ b<c := of_decide_eq_true valid
  have nz := gp _ _ _ dt.1 dt.2.1 dt.2.2
  have nz' : turn p n.1≠0 := gp a b c ab.ne (ab.trans bc).ne bc.ne
  have raw_iff : actual p n.1=n.2 ↔ 0<turn p t :=
    (actual_iff p n.1 n.2 nz').trans (E107JointInsertion.normalize_sign p (t,true))
  suffices h : q.below physicalCount ∧ q.eval (values vars (actual p))=(actual p n.1==n.2) by
    refine ⟨h.1,?_⟩
    rw [h.2]
    by_cases good : actual p n.1=n.2
    · simpa only [good,beq_self_eq_true,Signed,if_true] using raw_iff.mp good
    · have neg : turn p t<0 := lt_of_le_of_ne (le_of_not_gt (fun pos => good (raw_iff.mpr pos))) nz
      simp [good,Signed,neg]
  change (if c.val<19 then
    decide (referenceTurn coords a b c≠0 ∧ q=View.constant (decide (0<referenceTurn coords a b c)==n.2))
    else if c.val<20 then false
    else if a=0 ∧ b=1 then decide (q=View.constant (!n.2))
    else if a=0 ∧ 20 ≤ b.val then decide (q=View.constant n.2)
    else unknownView vars n q)=true at how
  split at how
  · rename_i small
    obtain ⟨off,rfl⟩ := of_decide_eq_true how
    have hg := seed a b c (show a.val<19 from lt_trans (ab.trans bc) small) (lt_trans bc small) small off
    have expected : actual p n.1=decide (0<referenceTurn coords a b c) := by
      by_cases pos : 0<referenceTurn coords a b c
      · have realpos : 0<(referenceTurn coords a b c : ℝ) := by exact_mod_cast pos
        have h : 0<turn p n.1 := (mul_pos_iff_of_pos_left realpos).mp hg
        simp [actual,h,pos]
      · have negative : referenceTurn coords a b c<0 := lt_of_le_of_ne (le_of_not_gt pos) off
        have rn : (referenceTurn coords a b c:ℝ)<0 := by exact_mod_cast negative
        have h : turn p n.1<0 := ((mul_pos_iff.mp hg).resolve_left (fun both => both.1.not_gt rn)).2
        simp [actual,h.not_gt,pos]
    exact ⟨True.intro,(congrArg (fun x => x==n.2) expected).symm⟩
  · split at how
    · contradiction
    · rename_i extra
      split at how
      · rename_i anchor
        obtain rfl := of_decide_eq_true how
        have l : turn p n.1<0 := by
          change orient (p a) (p b) (p c) < 0
          rw [anchor.1,anchor.2]
          exact lo c (le_of_not_gt extra)
        have bit : actual p n.1=false := decide_eq_false l.not_gt
        exact ⟨True.intro,by simp [View.eval,bit]⟩
      · split at how
        · rename_i oldOrder
          obtain rfl := of_decide_eq_true how
          have h : 0<turn p n.1 := by
            change 0<orient (p a) (p b) (p c)
            rw [oldOrder.1]; exact ranked _ _ oldOrder.2 bc
          have bit : actual p n.1=true := decide_eq_true h
          exact ⟨True.intro,by simp [View.eval,bit]⟩
        · cases q with
          | constant _ => contradiction
          | atom i pol =>
            obtain ⟨lt,eq,rfl⟩ := of_decide_eq_true how
            exact ⟨lt,by simp [View.eval,values,eq]⟩

/-- All 36 projected signs agree with the real orientations, including fixed
signs at any of the nineteen stationary seed points. -/
theorem source_values {vars : Atoms 33} {s : Source} (proof : checked vars s=true)
    (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p) (ranked : Ordered p) :
    (∀r j, (s.views r j).below physicalCount) ∧
    (∀r j, Signed ((s.views r j).eval (values vars (actual p)))
      (E107NineBracketCut.area (p ∘ s.labels) (factor r j))) := by
  have single (r j) := checked_value vars (localTriple s r j) (s.views r j)
    (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp proof).2 r (List.mem_finRange r)) j (List.mem_finRange j))
    p seed gp lo ranked
  exact ⟨fun r j => (single r j).1, fun r j => (single r j).2⟩

private theorem agree_view {v u : Sat.Valuation} (agrees : ∀k<physicalCount, u k ↔ v k)
    (q : View) (low : q.below physicalCount) : q.eval u=q.eval v := by
  cases q with
  | constant x => rfl
  | atom i pol => simp only [View.eval,agrees i low]

/-- Attach an arbitrary sequence of audited nine-point cuts after an
existing physical valuation and any previously allocated counter atoms. -/
theorem real_blocks {vars : Atoms 33} (src : List Source) (valid : src.all (checked vars)=true)
    (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p) (ranked : Ordered p)
    (v : Sat.Valuation) (agrees : ∀k<physicalCount, v k ↔ values vars (actual p) k)
    (first : Nat) (fresh : physicalCount ≤ first) :
    (extendAll first v (src.map Source.views)).satisfies_fmla (blocks first (src.map Source.views)) := by
  apply extend_all_satisfies
  · rintro g inside r j
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
    have low := (source_values (List.all_eq_true.mp valid s hs) p seed gp lo ranked).1 r j
    cases h : s.views r j with
    | constant _ => trivial
    | atom i b => rw [h] at low; exact lt_of_lt_of_le low fresh
  · rintro g inside
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inside
    obtain ⟨small,truth⟩ := source_values (List.all_eq_true.mp valid s hs) p seed gp lo ranked
    apply real_disagreement (p ∘ s.labels)
    intro r j
    exact (agree_view agrees _ (small r j)).symm ▸ truth r j

/-- Every atom of the earlier formula lies before the first fresh marker. -/
def bounded (first : Nat) (f : Sat.Fmla) := f.all fun c =>
  (c : List Sat.Literal).all fun l => decide (E107SingleCrossingCounter.index l<first)

private theorem keep_prefix {first : Nat} {v u : Sat.Valuation} {f : Sat.Fmla}
    (small : bounded first f=true) (equal : ∀ i<first, u i ↔ v i) (sat : v.satisfies_fmla f) :
    u.satisfies_fmla f := by
  have copy (c : List Sat.Literal) (bound : ∀ l∈c,E107SingleCrossingCounter.index l<first) :
      v.satisfies c → u.satisfies c := by
    induction c with
    | nil => exact id
    | cons h rest ih =>
      intro yes no
      apply ih (fun l hl => bound l (.tail _ hl))
      apply yes
      have seen := bound h (.head _)
      cases h with
      | pos i => exact fun hv => no ((equal _ seen).mpr hv)
      | neg i => exact (equal _ seen).mp no
  exact ⟨fun c hc => copy c (fun l hl => of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp small c hc) l hl)) (sat.prop c hc)⟩

theorem force_with_blocks {conclusion : Prop} {vars : Atoms 33} {prior full : Sat.Fmla}
    (src : List Source) (valid : src.all (checked vars)=true) (first : Nat) (fresh : physicalCount ≤ first)
    (small : bounded first prior=true)
    (layout : E107InsertionFormulaMatch.sameRows full (prior.and (blocks first (src.map Source.views)))=true)
    (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p) (ranked : Ordered p)
    (earlier : ¬conclusion → ∃v : Sat.Valuation, v.satisfies_fmla prior ∧
      ∀k<physicalCount, v k ↔ values vars (actual p) k) : conclusion := by
  by_contra absent
  obtain ⟨v,before,agrees⟩ := earlier absent
  let u := extendAll first v (src.map Source.views)
  apply E107InsertionFormulaMatch.refutation_from_match layout refutation u
  constructor
  intro c hc
  rcases List.mem_append.mp hc with old|new
  · exact (keep_prefix small (fun i hi => E107NineParity.old_values first v (src.map Source.views) hi) before).prop c old
  · exact (real_blocks src valid p seed gp lo ranked v agrees first fresh).prop c new

/-- The projected ordinary-variable clause of an observed forbidden pattern
is valid for any real drawing satisfying the same checked input. -/
theorem ordinary_clause {vars : Atoms 33} {s : Source} (valid : checked vars s=true)
    (bits : Fin 9 → Fin 4 → Bool) (flagged : ∀r, parity (bits r)=forbiddenBit r)
    (p : Label → Point) (seed : MatchesSeed p) (gp : Ordinary p) (lo : Below p) (ranked : Ordered p) :
    (values vars (actual p)).satisfies_fmla (stopped s.views bits) := by
  apply stopped_satisfied s.views bits _ flagged
  exact real_disagreement (p ∘ s.labels) _ (source_values valid p seed gp lo ranked).2

#print axioms source_values
#print axioms real_blocks
#print axioms force_with_blocks
#print axioms ordinary_clause
end E107NineParityPhysical
