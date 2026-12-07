import ZeroCrossingSurvival

/-! # Mixed-turn constraints from the actual seed secants

In the given coordinate chart the old points have positive second coordinate.
Exactly 169 of the 171 seed secants meet this open half-plane. Their
intersections with every horizontal line are strictly ordered in the same
way. Two points separated by two such secants satisfy an additional turn
test at each seed vertex in a specified intercept-and-slope interval. -/

namespace E107SeedSecantWedges
open Lean Elab Term
open E107MutationSaturation (Point orient)
open E107ManyWedgeCertificate (coordinate)
open E107ZeroCrossingSources (coords)
abbrev I := Fin 19
abbrev S := Fin 169

private meta def readOrder : TermElabM (Array (ℤ×ℤ) × Array (Nat×Nat)) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok obj := Json.parse (←IO.FS.readFile (dir / "seed_secant_order.json")) | throwError "invalid secants"
  let .ok list := obj.getObjValAs? (Array Json) "lines" | throwError "expected secant array"
  let .ok pts := obj.getObjValAs? (Array (List Int)) "points" | throwError "missing seed array"
  unless pts.size=19 && pts.all (fun row => row.length=2) do throwError "bad seed coordinates"
  unless list.size=169 do throwError "incorrect secant count"
  let mut out := #[]
  for line in list do
    let .arr v := line | throwError "invalid endpoints"
    unless v.size=3 do throwError "invalid line record"
    let .ok i := v[0]!.getNat? | throwError "bad first endpoint"
    let .ok j := v[1]!.getNat? | throwError "bad second endpoint"
    unless i<j && j<19 do throwError "unordered endpoints"
    out := out.push (i,j)
  return (pts.map (fun v => (v[0]!,v[1]!)),out)

elab "seedSecantOrder%" : term => return toExpr (←readOrder)
private def inputData : Array (ℤ×ℤ) × Array (Nat×Nat) := seedSecantOrder%
private def pairs := inputData.2
def edge (s : S) : I×I := let p := pairs[s.val]!; (Fin.ofNat 19 p.1,Fin.ofNat 19 p.2)
private def coord (i : I) : ℤ×ℤ := inputData.1[i.val]!

theorem literal_seed : ∀i : I, coord i=coordinate coords i := by decide +kernel
def seed (i : I) : Point := ((coord i).1,(coord i).2)

private def formula (a b : ℤ×ℤ) : ℚ×ℚ :=
  let m := ((b.1-a.1:ℤ):ℚ) / ((b.2-a.2:ℤ):ℚ)
  ((a.1:ℚ)-m*(a.2:ℚ),m)
private def calculated (i : S) := formula (coord (edge i).1) (coord (edge i).2)
elab "seedLineCoefficients%" : term => return toExpr (Array.ofFn calculated)
private def table : Array (ℚ×ℚ) := seedLineCoefficients%
def line (i : S) : ℚ×ℚ := table[i.val]!

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem identity : ∀ i, line i=calculated i := by decide +kernel
private theorem regular : ∀ i, (coord (edge i).2).2 ≠ (coord (edge i).1).2 := by decide +kernel

/-- Every nonhorizontal seed secant occurs. The two horizontal pairs are
the anchors and labels 12 and 13. -/
theorem complete : ∀ a b : I, a<b →
    (a=0 ∧ b=1) ∨ (a=12 ∧ b=13) ∨ ∃i : S, edge i=(a,b) := by decide +kernel

private theorem adjacent : ∀i : Fin 168,
    (line i.castSucc).1 ≤ (line i.succ).1 ∧ (line i.castSucc).2 ≤ (line i.succ).2 ∧
    ((line i.castSucc).1 < (line i.succ).1 ∨ (line i.castSucc).2 < (line i.succ).2) := by decide +kernel

def boundary (i : S) (y : ℝ) : ℝ := ((line i).1:ℝ) + ((line i).2:ℝ)*y

theorem intercepts : Monotone (fun i => (line i).1) :=
  Fin.monotone_iff_le_succ.mpr (fun i => (adjacent i).1)

theorem slopes : Monotone (fun i => (line i).2) :=
  Fin.monotone_iff_le_succ.mpr (fun i => (adjacent i).2.1)

theorem ordered (y : ℝ) (positive : 0<y) : StrictMono (fun i => boundary i y) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  obtain ⟨c,m,h|h⟩ := adjacent i
  · exact add_lt_add_of_lt_of_le (by exact_mod_cast h) (mul_le_mul_of_nonneg_right (by exact_mod_cast m) positive.le)
  · exact add_lt_add_of_le_of_lt (by exact_mod_cast c) (mul_lt_mul_of_pos_right (by exact_mod_cast h) positive)

/-- The exact sign of the abscissa comparison for each of the 169
nonhorizontal secants is determined by one rank in 0 through 169. -/
theorem rank_of_point (z : Point) (old : 0<z.2) :
    ∃ n : Fin 170, ∀ i : S, boundary i z.2 < z.1 ↔ i.val<n.val := by
  classical
  let T := Finset.univ.filter (fun i : S => boundary i z.2 < z.1)
  let n : Fin 170 := ⟨T.card,by have h := Finset.card_le_univ T; simpa using Nat.lt_succ_of_le h⟩
  have mono := (ordered _ old).monotone
  refine ⟨n,?_⟩
  intro i
  constructor
  · intro less
    have incl : Finset.Iic i ⊆ T := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt (mono (Finset.mem_Iic.mp hj)) less⟩
    have size := Finset.card_le_card incl
    rw [Fin.card_Iic] at size
    exact size
  · intro q
    by_contra missing
    have incl : T ⊆ Finset.Iio i := by
      intro j member
      by_contra outside
      have ge : i≤j := le_of_not_gt (fun lt => outside (Finset.mem_Iio.mpr lt))
      exact missing (lt_of_le_of_lt (mono ge) (Finset.mem_filter.mp member).2)
    have size := Finset.card_le_card incl
    rw [Fin.card_Iio] at size
    exact (not_lt_of_ge size) q

/-- Each of the 170 ranks occurs off all secants at any specified old-side height. -/
theorem all_ranks (n : Fin 170) (y : ℝ) (old : 0<y) :
    ∃ x : ℝ, ∀ i : S, if i.val<n.val then boundary i y<x else x<boundary i y := by
  have mono := ordered y old
  by_cases first : n.val=0
  · refine ⟨boundary 0 y-1,?_⟩
    intro i
    rw [if_neg (show ¬i.val<n.val by omega)]
    linarith only [mono.monotone (Fin.zero_le i)]
  by_cases last : n.val=169
  · refine ⟨boundary (Fin.last 168) y+1,?_⟩
    intro i
    rw [if_pos (show i.val<n.val by have := i.isLt;omega)]
    linarith only [mono.monotone (Fin.le_last i)]
  let a : S := ⟨n.val-1,by have := n.isLt;omega⟩
  let b : S := ⟨n.val,by have := n.isLt;omega⟩
  have ab : a<b := by change n.val-1<n.val;omega
  have gap := mono ab
  refine ⟨(boundary a y+boundary b y)/2,?_⟩
  intro i
  split
  · rename_i before
    have side : i ≤ a := by change i.val ≤ n.val-1;omega
    linarith only [mono.monotone side,gap]
  · rename_i after
    have side : b ≤ i := le_of_not_gt after
    linarith only [mono.monotone side,gap]

theorem line_turn (i : S) (z : Point) :
    orient (seed (edge i).1) (seed (edge i).2) z =
      ((seed (edge i).2).2-(seed (edge i).1).2)*(boundary i z.2-z.1) := by
  have diff : (((coord (edge i).2).2:ℝ)-((coord (edge i).1).2:ℝ))≠0 := sub_ne_zero.mpr (by exact_mod_cast regular i)
  rw [boundary,identity]
  simp only [calculated,formula,seed,orient,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Int.cast_sub]
  field_simp [diff]
  ring

/-- At the horizontal seed pair the old side fixes the orientation outright. -/
theorem horizontal_turn (z : Point) (above : 0<z.2) : 0<orient (seed 12) (seed 13) z := by
  have exactData : (coord 12).2=(coord 13).2 ∧ (coord 12).2<0 ∧ (coord 12).1<(coord 13).1 := by decide +kernel
  have equal : (seed 13).2=(seed 12).2 := by dsimp only [seed];exact_mod_cast exactData.1.symm
  have x : (seed 12).1<(seed 13).1 := by dsimp only [seed];exact_mod_cast exactData.2.2
  have y : (seed 12).2<0 := by dsimp only [seed];exact_mod_cast exactData.2.1
  simp only [orient,equal,sub_self,zero_mul,sub_zero]
  exact mul_pos (sub_pos.mpr x) (sub_pos.mpr (y.trans above))

/-- Two separated strips put a seed observer to the right of the directed
old pair whenever its abscissa lies between the two mixed bounds shown. -/
theorem wedge_negative (h k : S) (hk : h≤k) (r z w : Point)
    (oldZ : 0<z.2) (oldW : 0<w.2) (seedRow : r.2≤0)
    (left : z.1<boundary h z.2) (right : boundary k w.2<w.1)
    (minX : ((line h).1:ℝ)+((line k).2:ℝ)*r.2 ≤ r.1)
    (maxX : r.1 ≤ ((line k).1:ℝ)+((line h).2:ℝ)*r.2) : orient r z w<0 := by
  let A : ℝ := (line h).1
  let B : ℝ := (line h).2
  let C : ℝ := (line k).1
  let D : ℝ := (line k).2
  have ca : A≤C := by dsimp [A,C];exact_mod_cast intercepts hk
  have db : B≤D := by dsimp [B,D];exact_mod_cast slopes hk
  have L : (z.1-r.1)*(w.2-r.2)<(A+B*z.2-r.1)*(w.2-r.2) :=
    mul_lt_mul_of_pos_right (sub_lt_sub_right left _) (sub_pos.mpr (lt_of_le_of_lt seedRow oldW))
  have R : (z.2-r.2)*(C+D*w.2-r.1)<(z.2-r.2)*(w.1-r.1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right right _) (sub_pos.mpr (lt_of_le_of_lt seedRow oldZ))
  have e : (A+B*z.2-r.1)*(w.2-r.2)-(z.2-r.2)*(C+D*w.2-r.1) =
      (B-D)*z.2*w.2+(A+D*r.2-r.1)*w.2+(r.1-(C+B*r.2))*z.2+(C-A)*r.2 := by ring
  have one := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr db) oldZ.le) oldW.le
  have two : (A+D*r.2-r.1)*w.2≤0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr minX) oldW.le
  have three : (r.1-(C+B*r.2))*z.2≤0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr maxX) oldZ.le
  have four := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ca) seedRow
  unfold orient
  linarith only [L,R,e,one,two,three,four]

/-- One three-sign exclusion violated by a stationary search table.
Two old positions satisfying these secant comparisons cannot give a
positive turn at seed vertex seven. -/
theorem sample_exclusion (z w : Point) (oldZ : 0<z.2) (oldW : 0<w.2)
    (left : orient (seed 1) (seed 2) z<0) (right : 0<orient (seed 4) (seed 5) w) :
    orient (seed 7) z w<0 := by
  have edges : edge 16=(1,2) ∧ edge 17=(4,5) := by decide +kernel
  have vals : (coord 2).2<(coord 1).2 ∧ (coord 5).2<(coord 4).2 ∧ (coord 7).2≤0 ∧
      (line 16).1+(line 17).2*((coord 7).2:ℚ) ≤ ((coord 7).1:ℚ) ∧
      ((coord 7).1:ℚ) ≤ (line 17).1+(line 16).2*((coord 7).2:ℚ) := by decide +kernel
  have h := line_turn 16 z
  have k := line_turn 17 w
  rw [edges.1] at h
  rw [edges.2] at k
  have negH : (seed 2).2-(seed 1).2<0 := sub_neg.mpr (by dsimp [seed];exact_mod_cast vals.1)
  have negK : (seed 5).2-(seed 4).2<0 := sub_neg.mpr (by dsimp [seed];exact_mod_cast vals.2.1)
  apply wedge_negative 16 17 (by decide) (seed 7) z w oldZ oldW
  · dsimp [seed]; exact_mod_cast vals.2.2.1
  · exact sub_pos.mp (((mul_neg_iff.mp (h ▸ left)).resolve_left (fun wrong => wrong.1.not_gt negH)).2)
  · exact sub_neg.mp (((mul_pos_iff.mp (k ▸ right)).resolve_left (fun wrong => wrong.1.not_gt negK)).2)
  · dsimp [seed]; exact_mod_cast vals.2.2.2.1
  · dsimp [seed]; exact_mod_cast vals.2.2.2.2

#print axioms literal_seed
#print axioms complete
#print axioms rank_of_point
#print axioms all_ranks
#print axioms ordered
#print axioms line_turn
#print axioms horizontal_turn
#print axioms wedge_negative
#print axioms sample_exclusion
end E107SeedSecantWedges
