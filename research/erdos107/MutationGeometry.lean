import MutationCertificate

/-! # Saturation in every realization of a nonclassical 32-point order type

The finite input requires old orientations only on the triples used by its
geometric rules. Off the old secants, each radial rule follows from a
determinant identity. A failed cyclic rule gives six distinct old points
and the new point in ordinary real convex position.
-/
namespace E107MutationSaturation
open E107MutationCertificate

abbrev Point := ℝ × ℝ

def orient (a b c : Point) : ℝ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def Signed (positive : Bool) (v : ℝ) : Prop := if positive then 0<v else v<0

def orientAt (p : I→Point) (t : Triple) : ℝ := orient (p t.1) (p t.2.1) (p t.2.2)

def MatchesUsed (p : I→Point) : Prop :=
  ∀r∈rules,∀d∈demands r,Signed d.2 (orientAt p d.1)

def SameOrderType (p : I→Point) : Prop :=
  ∀t : Triple, integerOrient t≠0 → 0<(integerOrient t : ℝ)*orientAt p t

def OffSecants (p : I→Point) (x : Point) : Prop :=
  ∀i j : I, i≠j → orient (p i) (p j) x≠0

private theorem cycle (a b c : Point) : orient a b c=orient b c a := by unfold orient; ring

private theorem swap (a b c : Point) : orient b a c= -orient a b c := by unfold orient; ring

private theorem signed_mul {b c : Bool} {x y : ℝ} (hx : Signed b x) (hy : Signed c y) :
    Signed (b==c) (x*y) := by
  cases b <;> cases c <;> first | exact mul_pos hx hy | exact mul_neg_of_pos_of_neg hx hy |
    exact mul_neg_of_neg_of_pos hx hy | exact mul_pos_of_neg_of_neg hx hy

private theorem signed_neg {b : Bool} {x : ℝ} (hx : Signed b x) : Signed (!b) (-x) := by
  cases b
  · exact neg_pos.mpr hx
  · exact neg_lt_zero.mpr hx

theorem matches_of_order_type {p : I→Point} (agreement : SameOrderType p) : MatchesUsed p := by
  intro r hr d hd
  have valid := List.all_eq_true.mp valid_rows r hr
  have h := List.all_eq_true.mp valid d hd
  obtain ⟨t,b⟩ := d
  cases b
  · have neg : integerOrient t<0 := of_decide_eq_true h
    have pos := agreement t neg.ne
    exact ((mul_pos_iff.mp pos).resolve_left (fun z => (show (integerOrient t : ℝ)<0 by exact_mod_cast neg).not_gt z.1)).2
  · have pos : 0 < integerOrient t := of_decide_eq_true h
    exact (mul_pos_iff_of_pos_left (show 0<(integerOrient t : ℝ) by exact_mod_cast pos)).mp (agreement t pos.ne')

noncomputable def physical (p : I→Point) (x : Point) (l : Pair) : Bool :=
  decide (0<orient (p l.1) (p l.2) x)

private theorem directed_value {p : I→Point} {x : Point} {i j : I}
    (off : orient (p i) (p j) x≠0) (pos : Bool) :
    physical p x (directed i j pos).1 = (directed i j pos).2 ↔ Signed pos (orient (p i) (p j) x) := by
  rcases lt_or_gt_of_ne off with neg|plus <;>
    cases pos <;> by_cases ij : i<j <;>
    simp [directed,ij,physical,Signed,swap (p i) (p j)] <;> grind

private theorem missed {p : I→Point} {x : Point} {r : Rule}
    (avoid : ¬∃l∈row r, physical p x l.1=l.2)
    {i j : I} {b : Bool} (off : orient (p i) (p j) x≠0) (member : directed i j (!b)∈row r) :
    Signed b (orient (p i) (p j) x) := by
  have no := fun h => avoid ⟨_,member,(directed_value off (!b)).mpr h⟩
  rcases lt_or_gt_of_ne off with neg|pos <;> cases b <;>
    first | exact neg | exact pos | exact (no neg).elim | exact (no pos).elim

/-- Only the signs actually requested by a geometric rule. -/
def MatchesRule (p : I→Point) (r : Rule) : Prop :=
  ∀d∈demands r, Signed d.2 (orientAt p d.1)

/-- Admissible insertions need avoid only the secants mentioned in a rule. -/
def OffRule (p : I→Point) (x : Point) : Rule → Prop
  | .radial o a b c _ _ _ _ =>
    orient (p o) (p a) x ≠ 0 ∧ orient (p o) (p b) x ≠ 0 ∧ orient (p o) (p c) x ≠ 0
  | .cyclic s => ∀i j : Fin 6, i<j → orient (p (vert s i)) (p (vert s j)) x ≠ 0

private theorem radial_forced {p : I→Point} {x : Point} {o a b c : I} {da db dc t : Bool}
    (old : MatchesRule p (.radial o a b c da db dc t)) (off : OffRule p x (.radial o a b c da db dc t)) :
    ∃l∈row (.radial o a b c da db dc t), physical p x l.1=l.2 := by
  by_contra avoid
  have na := missed avoid (b:=da) off.1 (by simp [row])
  have nb := missed avoid (b:=db) off.2.1 (by simp [row])
  have nc := missed avoid (b:=dc) off.2.2 (by simp [row])
  have ab := old ((o,a,b),t==dc) (by simp [demands])
  have ac := old ((o,a,c),!(t==db)) (by simp [demands])
  have bc := old ((o,b,c),t==da) (by simp [demands])
  have q1 := signed_mul ab nc
  have q2 := signed_neg (signed_mul ac nb)
  have q3 := signed_mul bc na
  have one : Signed t (orient (p o) (p a) (p b)*orient (p o) (p c) x) := by
    cases t <;> cases dc <;> exact q1
  have two : Signed t (-(orient (p o) (p a) (p c)*orient (p o) (p b) x)) := by
    cases t <;> cases db <;> exact q2
  have three : Signed t (orient (p o) (p b) (p c)*orient (p o) (p a) x) := by
    cases t <;> cases da <;> exact q3
  have sum : orient (p o) (p a) (p b)*orient (p o) (p c) x -
      orient (p o) (p a) (p c)*orient (p o) (p b) x +
      orient (p o) (p b) (p c)*orient (p o) (p a) x = 0 := by unfold orient; ring
  cases t <;> simp only [Signed,Bool.false_eq_true,if_false,if_true] at one two three <;> linarith

private abbrev hept {p : I→Point} (s : Six) (x : Point) : Fin 7→Point :=
  Fin.snoc (fun i => p (vert s i)) x

private theorem cyclic_order {p : I→Point} {x : Point} {s : Six}
    (old : MatchesRule p (.cyclic s)) (off : OffRule p x (.cyclic s))
    (avoids : ¬∃l∈row (.cyclic s), physical p x l.1=l.2) :
    ∀i j k : Fin 7, i<j → j<k → 0<orient (hept (p:=p) s x i) (hept (p:=p) s x j) (hept (p:=p) s x k) := by
  have oldTurn (i j k : Fin 6) (ij : i<j) (jk : j<k) : 0<orient (p (vert s i)) (p (vert s j)) (p (vert s k)) := by
    apply old ((vert s i,vert s j,vert s k),true)
    apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    simp only [triples,List.bind_eq_flatMap,List.mem_flatMap]
    exact ⟨i,List.mem_finRange _,j,List.mem_finRange _,k,List.mem_finRange _,by simp [ij,jk]⟩
  have newTurn (i j : Fin 6) (ij : i<j) : 0<orient (p (vert s i)) (p (vert s j)) x := by
    have pm : (vert s i,vert s j)∈pairs s := by
      simp only [pairs,List.bind_eq_flatMap,List.mem_flatMap]
      exact ⟨i,List.mem_finRange _,j,List.mem_finRange _,by simp [ij]⟩
    apply missed (b:=true) avoids (off i j ij)
    exact List.mem_map.mpr ⟨_,pm,rfl⟩
  intro i j k ij jk
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> cases k using Fin.lastCases <;>
    simp only [hept,Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff] at * <;>
    first | exact ((Fin.le_last _).not_gt ij).elim | exact ((Fin.le_last _).not_gt jk).elim |
      exact False.elim (by omega) | exact newTurn _ _ ij | exact oldTurn _ _ _ ij jk

private def next (i : Fin 7) : Fin 7 := if h:i.val+1<7 then ⟨i.val+1,h⟩ else 0
private def prev (i : Fin 7) : Fin 7 := if h:0 < i.val then ⟨i.val-1,by omega⟩ else 6

private theorem edge_pos {v : Fin 7→Point} (turn : ∀i j k, i<j → j<k → 0<orient (v i) (v j) (v k))
    (i j : Fin 7) (ji : j≠i) (jn : j≠next i) : 0<orient (v i) (v (next i)) (v j) := by
  by_cases bound : i.val+1<7
  · have ins : i<next i := by change i.val < (next i).val; simp [next,bound]
    rcases lt_or_gt_of_ne ji with left|right
    · rw [←cycle (v j) (v i) (v (next i))]
      exact turn _ _ _ left ins
    · have nj : next i<j := by
        have ne : j.val≠(next i).val := fun e => jn (Fin.ext e)
        change (next i).val<j.val
        simp only [next,dif_pos bound] at *
        omega
      exact turn _ _ _ ins nj
  · have endi : i=6 := by omega
    subst i
    have hn : next 6=0 := rfl
    rw [hn] at jn ⊢
    rw [cycle]
    exact turn _ _ _ (by omega) (by omega)

theorem convex_of_order {v : Fin 7→Point} (turn : ∀i j k, i<j → j<k → 0<orient (v i) (v j) (v k)) :
    ConvexIndependent ℝ v := by
  intro S j member
  by_contra outside
  let L (z : Point) := orient (v (prev j)) (v j) z+orient (v j) (v (next j)) z
  have np : ∀k : Fin 7, next (prev k)=k := by decide +kernel
  have apart : ∀k : Fin 7, prev k≠next k := by decide +kernel
  have positive {i : Fin 7} (ij : i≠j) : 0<L (v i) := by
    have left : 0≤orient (v (prev j)) (v j) (v i) := by
      by_cases same : i=prev j
      · simp [same,orient]
      simpa only [np] using (edge_pos turn (prev j) i same (by rwa [np])).le
    have right : 0≤orient (v j) (v (next j)) (v i) := by
      by_cases same : i=next j
      · simp [same,orient,mul_comm]
      exact (edge_pos turn j i ij same).le
    by_cases first : i=prev j
    · exact add_pos_of_nonneg_of_pos left (edge_pos turn j i ij (by rw [first]; exact apart j))
    have strict : 0<orient (v (prev j)) (v j) (v i) := by
      simpa only [np] using edge_pos turn (prev j) i first (by rwa [np])
    exact add_pos_of_pos_of_nonneg strict right
  let H : Set Point := {z|0<L z}
  have convex : Convex ℝ H := by
    intro u hu w hw s t hs ht total
    change 0<L (s • u+t • w)
    have aff (a b : Point) : orient a b (s • u+t • w)=s*orient a b u+t*orient a b w := by
      change (b.1-a.1)*(s*u.2+t*w.2-a.2)-(b.2-a.2)*(s*u.1+t*w.1-a.1)=_
      unfold orient
      rw [show t=1-s by linarith]
      ring
    have affine : L (s • u+t • w)=s*L u+t*L w := by simp only [L,aff]; ring
    rw [affine]
    by_cases zero : s=0
    · have one : t=1 := by linarith
      simpa [zero,one] using (show 0<L w from hw)
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm zero)) hu) (mul_nonneg ht (show 0<L w from hw).le)
  have sub : v '' S ⊆ H := by
    rintro _ ⟨i,hi,rfl⟩
    exact positive (fun e => outside (e ▸ hi))
  have bad : 0<L (v j) := convexHull_min sub convex member
  simp [L,orient,mul_comm] at bad

/-- An unsatisfied radial clause is impossible. An unsatisfied cyclic clause
exhibits the inserted point and six of the original vertices in convex position. -/
theorem denied_rule {p : I→Point} {x : Point} {r : Rule}
    (old : MatchesRule p r) (off : OffRule p x r)
    (denied : ¬∃l∈row r, physical p x l.1=l.2) :
    ∃s : Six, r = .cyclic s ∧
      ConvexIndependent ℝ (Fin.snoc (fun i=>p (vert s i)) x : Fin 7→Point) := by
  cases r with
  | radial o a b c da db dc t => exact (denied (radial_forced old off)).elim
  | cyclic s => exact ⟨s,rfl,convex_of_order (cyclic_order old off denied)⟩

private theorem off_rule_of_distinct {p : I→Point} {x : Point} (off : OffSecants p x)
    (r : Rule) (distinct : distinctLabels r = true) : OffRule p x r := by
  cases r with
  | radial o a b c da db dc t =>
    have h : o≠a ∧ o≠b ∧ o≠c := of_decide_eq_true distinct
    exact ⟨off _ _ h.1, off _ _ h.2.1, off _ _ h.2.2⟩
  | cyclic s =>
    intro i j ij
    have pm : (vert s i,vert s j)∈pairs s := by
      simp only [pairs,List.bind_eq_flatMap,List.mem_flatMap]
      exact ⟨i,List.mem_finRange _,j,List.mem_finRange _,by simp [ij]⟩
    exact off _ _ (of_decide_eq_true (List.all_eq_true.mp
      (show (pairs s).all (fun q => decide (q.1≠q.2))=true from distinct) _ pm))

/-- Every realization agreeing on the source comparisons used by the
certificate admits no general-position insertion avoiding a heptagon.
The inserted point is the seventh member of the convex-independent family. -/
theorem every_insertion {p : I→Point} {x : Point} (old : MatchesUsed p) (off : OffSecants p x) :
    ∃v : Fin 6→I, Function.Injective v ∧ ConvexIndependent ℝ (Fin.snoc (fun i => p (v i)) x : Fin 7→Point) := by
  classical
  obtain ⟨r,hr,denied⟩ : ∃r∈rules, ¬∃l∈row r, physical p x l.1=l.2 := by
    simpa only [not_forall,exists_prop] using no_assignment (physical p x)
  have admissible := off_rule_of_distinct off r (List.all_eq_true.mp distinct_rows _ hr)
  obtain ⟨s,_,ind⟩ := denied_rule (old r hr) admissible denied
  refine ⟨vert s,?_,ind⟩
  intro i j eq
  apply Fin.castSucc_injective
  apply ind.injective
  simp [eq]

theorem every_realization_insertion {p : I→Point} {x : Point} (old : SameOrderType p) (off : OffSecants p x) :
    ∃v : Fin 6→I, Function.Injective v ∧ ConvexIndependent ℝ (Fin.snoc (fun i => p (v i)) x : Fin 7→Point) :=
  every_insertion (matches_of_order_type old) off

#print axioms convex_of_order
#print axioms denied_rule
#print axioms every_insertion
#print axioms every_realization_insertion
end E107MutationSaturation
