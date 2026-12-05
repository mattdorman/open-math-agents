import WallSideInterpolation
import WedgeInsertionCertificate

/-! # Stationary comparisons in the wedge insertion certificate

Rotate a requested triple so that the moving label, if present, is last.
Replace every such demand by comparisons with both fixed anchors, omitting
a repeated vertex. On the anchor line itself the direction of the flip
supplies the sign. These operations leave only comparisons of stationary
vertices in the hypotheses on the drawing.
-/
namespace E107WedgeWallPattern
open Finset E107WallInterpolation E107RealWallEdge E107RationalWall
open E107WedgeInsertion (Label label rules intOrient Retained)
open E107MutationCertificate (Demand Rule demands)
open E107MutationSaturation (Point orient Signed)
open scoped Classical

abbrev Triple := Label × Label × Label
abbrev Requirement := Triple × Bool

private def decoded (d : Demand) : Triple := (label d.1.1,label d.1.2.1,label d.1.2.2)

private def rotate (t : Triple) : Triple :=
  if t.1=29 then (t.2.1,t.2.2,t.1) else if t.2.1=29 then (t.2.2,t.1,t.2.1) else t

private def value (p : Label→Point) (t : Triple) := orient (p t.1) (p t.2.1) (p t.2.2)

private theorem rotate_value (p : Label→Point) (t : Triple) : value p (rotate t)=value p t := by
  unfold rotate
  split
  · unfold value orient;dsimp;ring
  split
  · unfold value orient;dsimp;ring
  · rfl

private def anchorRow (i j k : Label) (s : Bool) : List Requirement :=
  if i=k ∨ j=k then [] else [((i,j,k),s)]

/-- Only the labels in these requirements constrain a stationary realization. -/
def stationaryRows (d : Demand) : List Requirement :=
  let t:=rotate (decoded d)
  if t.2.2=29 then anchorRow t.1 t.2.1 0 d.2 ++ anchorRow t.1 t.2.1 1 d.2 else [(t,d.2)]

def MatchesStationary (p : Label→Point) : Prop :=
  ∀ r, some r ∈ rules → ∀d∈demands r,∀e∈stationaryRows d, Signed e.2 (value p e.1)

private noncomputable def goodTurn (e : Requirement) : Bool :=
  let u:=intOrient e.1.1 e.1.2.1 e.1.2.2
  if e.2 then decide (0<u) else decide (u<0)

/-- Twenty-six stationary labels can occur in the orientation test. -/
def Fixed (i : Label) : Prop := i≠29 ∧ Retained i
private instance (i : Label) : Decidable (Fixed i) := by unfold Fixed;infer_instance

private noncomputable def goodRequirement (e : Requirement) : Bool :=
  decide (Fixed e.1.1 ∧ Fixed e.1.2.1 ∧ Fixed e.1.2.2) && goodTurn e

private def Header (t : Triple) (s : Bool) : Prop :=
  t.1≠t.2.1 ∧ t.1≠29 ∧ t.2.1≠29 ∧
  (t.2.2=29 → t.1=0 → t.2.1=1 → s=false) ∧ (t.2.2=29 → t.1=1 → t.2.1=0 → s=true)
private instance (t s) : Decidable (Header t s) := by unfold Header;infer_instance

private noncomputable def audited (d : Demand) : Bool :=
  decide (Header (rotate (decoded d)) d.2) && (stationaryRows d).all goodRequirement

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem all_audited : rules.all (fun
    | none => true
    | some r => (demands r).all audited) = true := by decide +kernel

private theorem audit (r : Rule) (hr : some r ∈ rules) (d : Demand) (hd : d∈demands r) :
    Header (rotate (decoded d)) d.2 ∧ ∀e∈stationaryRows d,goodRequirement e=true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_audited (some r) hr) d hd
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2⟩

/-- The integer data agree with the stationary requirements; none mention
the position of the moving vertex. -/
theorem stationary_checked (r : Rule) (hr : some r∈rules) (d : Demand) (hd : d∈demands r)
    (e : Requirement) (he : e∈stationaryRows d) :
    Fixed e.1.1 ∧ Fixed e.1.2.1 ∧ Fixed e.1.2.2 ∧
    (if e.2 then 0 < intOrient e.1.1 e.1.2.1 e.1.2.2 else intOrient e.1.1 e.1.2.1 e.1.2.2 < 0) := by
  obtain ⟨kept,correct⟩ := Bool.and_eq_true_iff.mp ((audit r hr d hd).2 e he)
  obtain ⟨i,j,k⟩ := of_decide_eq_true kept
  refine ⟨i,j,k,?_⟩
  cases bit : e.2 <;> simpa only [goodTurn,bit,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq] using correct

theorem matches_stationary_of_type (p : Label → Point)
    (agree : ∀ i j k, Fixed i → Fixed j → Fixed k → intOrient i j k ≠ 0 →
      0 < (intOrient i j k : ℝ)*orient (p i) (p j) (p k)) : MatchesStationary p := by
  intro r hr d hd e he
  obtain ⟨i,j,k,sg⟩:=stationary_checked r hr d hd e he
  cases side : e.2
  · simp only [side,Bool.false_eq_true,if_false] at sg
    have negative : (intOrient e.1.1 e.1.2.1 e.1.2.2 : ℝ)<0 := by exact_mod_cast sg
    exact ((mul_pos_iff.mp (agree _ _ _ i j k sg.ne)).resolve_left (fun h=>negative.not_gt h.1)).2
  · simp only [side,if_true] at sg
    have positive : (0:ℝ) < intOrient e.1.1 e.1.2.1 e.1.2.2 := by exact_mod_cast sg
    exact (mul_pos_iff_of_pos_left positive).mp (agree _ _ _ i j k sg.ne')

/-- The recorded integer drawing realizes the stationary requirements. -/
noncomputable def reference (i : Label) : Point :=
  ((E107WedgeInsertion.coords[i.val]!.1 : ℝ),(E107WedgeInsertion.coords[i.val]!.2 : ℝ))

theorem reference_agrees : MatchesStationary reference := by
  apply matches_stationary_of_type
  intro i j k _ _ _ nz
  have eq : orient (reference i) (reference j) (reference k) = (intOrient i j k : ℝ) := by
    simp only [orient,reference,intOrient,Int.cast_sub,Int.cast_mul]
  rw [eq]
  exact mul_self_pos.mpr (by exact_mod_cast nz)

/-- Stationary orientation data suffice to interpret every insertion rule
after any legal crossing on the anchor segment. -/
theorem after_signs {m} (f : Label ↪ Fin m) {x y : Fin m → ℝ} {v : ℝ}
    (order : StrictMono x) (left : f 1 < f 29) (right : f 29 < f 0) (rise : y (f 29)<v)
    (positive : 0 < turn (f 29) false (x,y,v) (f 1) (f 29) (f 0))
    (single : Single (f 29) (x,y,v) {f 1,f 29,f 0})
    (pattern : MatchesStationary (place x y ∘ f)) :
    ∀r, some r∈rules → ∀d∈demands r,
      Signed d.2 (orient (place x (height (f 29) true (x,y,v)) (f (label d.1.1)))
        (place x (height (f 29) true (x,y,v)) (f (label d.1.2.1)))
        (place x (height (f 29) true (x,y,v)) (f (label d.1.2.2)))) := by
  intro r hr d hd
  let pre := place x y ∘ f
  let q := place x (height (f 29) true (x,y,v)) ∘ f
  let t := rotate (decoded d)
  have header := (audit r hr d hd).1
  obtain ⟨ij,ib,jb,sg0,sg1⟩ : Header t d.2 := header
  have fixedAt (i : Label) (ib : i≠29) : q i=pre i := fixed x y v (f.injective.ne ib)
  change Signed d.2 (value q (decoded d))
  rw [←rotate_value]
  change Signed d.2 (value q t)
  by_cases moving : t.2.2=29
  · change Signed d.2 (orient (q t.1) (q t.2.1) (q t.2.2))
    rw [moving]
    change Signed d.2 (orient (place x (height (f 29) true (x,y,v)) (f t.1))
      (place x (height (f 29) true (x,y,v)) (f t.2.1)) (place x (height (f 29) true (x,y,v)) (f 29)))
    rw [←new_turn]
    have neg := post_negative left right positive single
    by_cases h0 : t.1=0 ∧ t.2.1=1
    · rw [h0.1,h0.2,sg0 moving h0.1 h0.2]
      change turn (f 29) true (x,y,v) (f 0) (f 1) (f 29)<0
      rw [show turn (f 29) true (x,y,v) (f 0) (f 1) (f 29)=turn (f 29) true (x,y,v) (f 1) (f 29) (f 0) by unfold turn;ring]
      exact neg
    by_cases h1 : t.1=1 ∧ t.2.1=0
    · rw [h1.1,h1.2,sg1 moving h1.1 h1.2]
      change 0<turn (f 29) true (x,y,v) (f 1) (f 0) (f 29)
      rw [show turn (f 29) true (x,y,v) (f 1) (f 0) (f 29)= -turn (f 29) true (x,y,v) (f 1) (f 29) (f 0) by unfold turn;ring]
      exact neg_pos.mpr neg
    have notAnchors : ¬(f t.1 = f 1 ∧ f t.2.1 = f 0 ∨ f t.1 = f 0 ∧ f t.2.1 = f 1) := by
      simpa only [EmbeddingLike.apply_eq_iff_eq,not_or] using And.intro h1 h0
    apply anchor_side order left right rise positive single (f.injective.ne ij) (f.injective.ne ib) (f.injective.ne jb) notAnchors
    · intro awayI awayJ
      have mi : (((t.1,t.2.1,1),d.2) : Requirement) ∈ stationaryRows d := by
        have hi : t.1≠1 := fun eq=>awayI (congrArg f eq)
        have hj : t.2.1≠1 := fun eq=>awayJ (congrArg f eq)
        change _∈(if t.2.2=29 then anchorRow t.1 t.2.1 0 d.2 ++ anchorRow t.1 t.2.1 1 d.2 else [(t,d.2)])
        simp [moving,anchorRow,hi,hj]
      simpa only [old_turn,value,Function.comp_apply] using pattern r hr d hd _ mi
    · intro awayI awayJ
      have mi : (((t.1,t.2.1,0),d.2) : Requirement) ∈ stationaryRows d := by
        have hi : t.1≠0 := fun eq=>awayI (congrArg f eq)
        have hj : t.2.1≠0 := fun eq=>awayJ (congrArg f eq)
        change _∈(if t.2.2=29 then anchorRow t.1 t.2.1 0 d.2 ++ anchorRow t.1 t.2.1 1 d.2 else [(t,d.2)])
        simp [moving,anchorRow,hi,hj]
      simpa only [old_turn,value,Function.comp_apply] using pattern r hr d hd _ mi
  · have mem : ((t,d.2) : Requirement)∈stationaryRows d := by
      change _∈(if t.2.2=29 then _ else [(t,d.2)])
      simp [moving]
    change Signed d.2 (orient (q t.1) (q t.2.1) (q t.2.2))
    rw [fixedAt _ ib,fixedAt _ jb,fixedAt _ moving]
    exact pattern _ hr _ hd _ mem

#print axioms stationary_checked
#print axioms matches_stationary_of_type
#print axioms reference_agrees
#print axioms after_signs
end E107WedgeWallPattern
