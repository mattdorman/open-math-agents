import NineBracketCut
import JointInsertionRules
import Mathlib.Tactic.Sat.FromLRAT

/-! # A nine-point determinant cut as a Boolean clause block

A marker can be true only when its row fails the product-sign equality.
The first clause requires at least one marker. Enumerating the eight forbidden
four-bit masks gives at most 72 guarded clauses, including projections with
fixed orientation signs. An arbitrary real general-position realization
provides compatible values for all nine new variables.
-/

namespace E107NineParity
open Finset
open E107NineBracketCut (rows value area)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

inductive View where
  | constant (b : Bool)
  | atom (i : Nat) (positive : Bool)
  deriving DecidableEq, Inhabited, Lean.ToExpr

abbrev Grid := Fin 9 → Fin 4 → View

def factor (r : Fin 9) (j : Fin 4) : E107NineBracketCut.Triple :=
  ![(rows r).small.x,(rows r).small.y,(rows r).other.x,(rows r).other.y] j

def parity (s : Fin 4 → Bool) : Bool := (s 0 != s 1) != (s 2 != s 3)
def forbiddenBit (r : Fin 9) : Bool := (rows r).small.negative != (rows r).other.negative

noncomputable def View.eval (v : Sat.Valuation) : View → Bool
  | .constant x => x
  | .atom i b => (decide (v i) == b)

def View.flip : View → View
  | .constant b => .constant (!b)
  | .atom i b => .atom i (!b)

def View.below (first : Nat) : View → Prop
  | .constant _ => True
  | .atom i _ => i < first

/-- The stored DIMACS atom is true at its positive polarity. -/
private def literal (p : Nat × Bool) : Sat.Literal := if p.2 then .pos p.1 else .neg p.1

private def terms (xs : List View) : List (Nat×Bool) :=
  (xs.filterMap (fun v => match v with | .constant _ => none | .atom i b => some (i,b))).eraseDups

/-- Drop false constants and repeated literals, and omit tautological rows. -/
def reduced (xs : List View) : Sat.Fmla :=
  let ts := terms xs
  if xs.contains (.constant true) || ts.any (fun q => ts.contains (q.1,!q.2)) then []
  else [ts.map literal]

def source (first : Nat) (g : Grid) (r : Fin 9) (m : Fin 16) : List View :=
  .atom (first+r.val) false ::
    (List.finRange 4).map fun j => if m.val.testBit j.val then (g r j).flip else g r j

def guards (first : Nat) (g : Grid) (r : Fin 9) : Sat.Fmla :=
  (List.finRange 16).flatMap fun m =>
    if parity (fun j => m.val.testBit j.val) == forbiddenBit r then reduced (source first g r m) else []

def markerRow (first : Nat) : Sat.Clause := (List.finRange 9).map fun r => .pos (first+r.val)
def block (first : Nat) (g : Grid) : Sat.Fmla := markerRow first :: (List.finRange 9).flatMap (guards first g)

private theorem sat_member {v : Sat.Valuation} {l : Sat.Literal} {c : Sat.Clause}
    (inside : List.Mem l c) (yes : ¬ v.neg l) : v.satisfies c := by
  induction c with
  | nil => cases inside
  | cons head tail ih =>
    intro no
    rcases List.mem_cons.mp inside with rfl|rest
    · exact (yes no).elim
    · exact ih rest

private theorem reduce_sat (v : Sat.Valuation) (xs : List View) (found : ∃ y∈xs, y.eval v=true) :
    v.satisfies_fmla (reduced xs) := by
  classical
  constructor
  intro c inside
  dsimp only [reduced] at inside
  split at inside
  · cases inside
  · rename_i reducedRow
    obtain rfl := List.mem_singleton.mp inside
    obtain ⟨y,hy,test⟩ := found
    cases y with
    | constant b =>
      have tr : b=true := test
      subst b
      exact (reducedRow (Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr hy)))).elim
    | atom i b =>
      have t : (i,b) ∈ terms xs := List.mem_eraseDups.mpr
        (List.mem_filterMap.mpr ⟨View.atom i b,hy,rfl⟩)
      apply sat_member (List.mem_map.mpr ⟨(i,b),t,rfl⟩)
      cases b <;> simp_all [View.eval,literal,Sat.Valuation.neg]

private theorem flip_value (v : Sat.Valuation) (x : View) : x.flip.eval v = !(x.eval v) := by
  cases x with
  | constant b => rfl
  | atom i b => cases b <;> by_cases h:v i <;> simp [View.eval,View.flip,h]

/-- Actual signs give a row whose four-factor parity differs from the forbidden one. -/
theorem real_disagreement (p : Fin 9 → Point) (bits : Fin 9 → Fin 4 → Bool)
    (geometry : ∀r j, Signed (bits r j) (area p (factor r j))) :
    ∃r, parity (bits r) ≠ forbiddenBit r := by
  by_contra! bad
  apply E107NineBracketCut.forbidden p
  intro r
  have signed_product {a b n : Bool} {x y : ℝ} (hx : Signed a x) (hy : Signed b y) :
      Signed ((a==b) != n) (if n then -(x*y) else x*y) := by
    cases a <;> cases b <;> cases n
    all_goals first | exact mul_pos hx hy | exact mul_neg_of_pos_of_neg hx hy | exact mul_neg_of_neg_of_pos hx hy |
      exact mul_pos_of_neg_of_neg hx hy | exact neg_pos.mpr (mul_neg_of_pos_of_neg hx hy) |
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hx hy) | exact neg_lt_zero.mpr (mul_pos hx hy) |
      exact neg_lt_zero.mpr (mul_pos_of_neg_of_neg hx hy)
  have eqv : ∀ a b c d s t : Bool, ((a != b) != (c != d)) = (s != t) →
      ((a==b)!=s)=((c==d)!=t) := by decide +kernel
  have x : Signed (((bits r 0)==(bits r 1)) != (rows r).small.negative) (value (area p) (rows r).small) :=
    signed_product (geometry r 0) (geometry r 1)
  have y : Signed (((bits r 2)==(bits r 3)) != (rows r).other.negative) (value (area p) (rows r).other) :=
    signed_product (geometry r 2) (geometry r 3)
  rw [←eqv _ _ _ _ _ _ (bad r)] at y
  cases h : (((bits r 0)==(bits r 1)) != (rows r).small.negative) <;> rw [h] at x y
  · exact mul_pos_of_neg_of_neg x y
  · exact mul_pos x y

/-- On the nine fresh variables choose precisely the satisfied geometric alternatives. -/
noncomputable def extend (first : Nat) (v : Sat.Valuation) (g : Grid) : Sat.Valuation := fun i =>
  if inside : first ≤ i ∧ i < first+9 then
    let r : Fin 9 := ⟨i-first,by omega⟩
    parity (fun j => (g r j).eval v) ≠ forbiddenBit r
  else v i

theorem before_extension (first : Nat) (v : Sat.Valuation) (g : Grid) {i : Nat}
    (old : i < first) : extend first v g i ↔ v i := by
  simp [extend,show ¬(first ≤ i ∧ i < first+9) from fun h => old.not_ge h.1]

private theorem marker_value (first : Nat) (v : Sat.Valuation) (g : Grid) (r : Fin 9) :
    extend first v g (first+r.val) ↔ parity (fun j => (g r j).eval v) ≠ forbiddenBit r := by
  simp [extend,show first+r.val < first+9 by omega]

private theorem retained (first : Nat) (v : Sat.Valuation) (g : Grid) (b : View) (old : b.below first) :
    b.eval (extend first v g)=b.eval v := by
  cases b with
  | constant t => rfl
  | atom i t => simp only [View.eval,before_extension first v g old]

private theorem with_markers (first : Nat) (v u : Sat.Valuation) (g : Grid)
    (sameBit : ∀r j, (g r j).eval u=(g r j).eval v)
    (mark : ∀ r : Fin 9, u (first+r.val) ↔ parity (fun j => (g r j).eval v) ≠ forbiddenBit r)
    (pass : ∃r, parity (fun j => (g r j).eval v) ≠ forbiddenBit r) :
    u.satisfies_fmla (block first g) := by
  classical
  constructor
  intro c mem
  rcases List.mem_cons.mp mem with rfl|guardRow
  · obtain ⟨r,h⟩ := pass
    apply sat_member (List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩)
    exact fun no => no ((mark r).mpr h)
  · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp guardRow
    obtain ⟨m,_,inRow⟩ := List.mem_flatMap.mp h
    split at inRow
    · rename_i parityMask
      apply (reduce_sat u (source first g r m) ?_).prop c inRow
      by_cases yes : u (first+r.val)
      · have fail := (mark r).mp yes
        obtain ⟨j,wrong⟩ : ∃ j : Fin 4, (g r j).eval v ≠ m.val.testBit j.val := by
          by_contra! all
          exact fail ((congrArg parity (funext all)).trans (beq_iff_eq.mp parityMask))
        let l := if m.val.testBit j.val then (g r j).flip else g r j
        refine ⟨l,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩),?_⟩
        have same := sameBit r j
        cases b : m.val.testBit j.val <;> simp_all [l,flip_value]
      · exact ⟨.atom (first+r.val) false,List.mem_cons.mpr (Or.inl rfl),by simp [View.eval,yes]⟩
    · cases inRow


theorem extension_satisfies (first : Nat) (v : Sat.Valuation) (g : Grid)
    (old : ∀r j, (g r j).below first)
    (pass : ∃r, parity (fun j => (g r j).eval v) ≠ forbiddenBit r) :
    (extend first v g).satisfies_fmla (block first g) :=
  with_markers first v _ g (fun r j => retained first v g _ (old r j)) (marker_value first v g) pass

def blocks (first : Nat) (gs : List Grid) : Sat.Fmla :=
  (List.finRange gs.length).flatMap fun i => block (first+9*i.val) (gs.get i)

noncomputable def extendAll (first : Nat) (v : Sat.Valuation) (gs : List Grid) : Sat.Valuation := fun k =>
  if k < first then v k else
    let d := k-first
    if h : d/9 < gs.length then
      let g := gs.get ⟨d/9,h⟩
      let r : Fin 9 := ⟨d%9,Nat.mod_lt _ (by decide)⟩
      parity (fun j => (g r j).eval v) ≠ forbiddenBit r
    else v k

theorem old_values (first : Nat) (v : Sat.Valuation) (gs : List Grid) {k : Nat} (h:k<first) :
    extendAll first v gs k ↔ v k := by simp only [extendAll,if_pos h]

private theorem all_marker (first : Nat) (v : Sat.Valuation) (gs : List Grid) (i : Fin gs.length) (r : Fin 9) :
    extendAll first v gs (first+9*i.val+r.val) ↔
      parity (fun j => (gs.get i r j).eval v) ≠ forbiddenBit r := by
  have small : ¬first+9*i.val+r.val<first := by omega
  have div : (first+9*i.val+r.val-first)/9=i.val := by omega
  have mod : (first+9*i.val+r.val-first)%9=r.val := by omega
  simp [extendAll,small,div,mod]

theorem extend_all_satisfies (first : Nat) (v : Sat.Valuation) (gs : List Grid)
    (old : ∀ g∈gs, ∀r j, (g r j).below first)
    (has : ∀ g∈gs, ∃r, parity (fun j => (g r j).eval v) ≠ forbiddenBit r) :
    (extendAll first v gs).satisfies_fmla (blocks first gs) := by
  constructor
  intro c hc
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp hc
  have h : gs.get i ∈ gs := List.get_mem ..
  apply (with_markers (first+9*i.val) v _ (gs.get i) ?_ (all_marker first v gs i) (has _ h)).prop c inside
  intro r j
  have bound := old _ h r j
  cases k : gs.get i r j with
  | constant x => rfl
  | atom idx pol =>
    rw [k] at bound
    simp only [View.eval,old_values first v gs bound]

/-- A single clause blocking just one observed assignment to the
thirty-six factor occurrences. The parity gadget blocks every assignment
that preserves the nine forbidden parities. -/
def stopped (g : Grid) (bits : Fin 9 → Fin 4 → Bool) : Sat.Fmla :=
  reduced ((List.finRange 9).flatMap fun r => (List.finRange 4).map fun j =>
    if bits r j then (g r j).flip else g r j)

theorem stopped_satisfied (g : Grid) (bits : Fin 9 → Fin 4 → Bool) (v : Sat.Valuation)
    (bad : ∀r, parity (bits r)=forbiddenBit r)
    (pass : ∃r, parity (fun j => (g r j).eval v) ≠ forbiddenBit r) :
    v.satisfies_fmla (stopped g bits) := by
  obtain ⟨r,wrong⟩ := pass
  obtain ⟨j,mismatch⟩ : ∃j, (g r j).eval v ≠ bits r j := by
    by_contra! eq
    exact wrong ((congrArg parity (funext eq)).trans (bad r))
  apply reduce_sat
  let l := if bits r j then (g r j).flip else g r j
  refine ⟨l,List.mem_flatMap.mpr ⟨r,List.mem_finRange r,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩,?_⟩
  cases b : bits r j <;> simp_all [l,flip_value]

#print axioms real_disagreement
#print axioms extension_satisfies
#print axioms extend_all_satisfies
#print axioms stopped_satisfied
end E107NineParity
