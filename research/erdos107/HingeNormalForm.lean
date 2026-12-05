import PositiveSinks
import BlockBoundary

/-! # A simultaneous cut condition on one extremal realization

A bend with a vertical hinge changes every crossing triple toward positive
orientation, preserving both one-sided order types. Maximizing positive
signs over all h-avoiding drawings at the fixed abscissae therefore enforces
the cut condition at every gap of one drawing. -/

namespace E107MonotoneLift
open Finset Filter
open scoped Classical
noncomputable section

def Across {n} (x : Fin n→ℝ) (c : ℝ) (q : Triple n) := x (lab q 0)<c ∧ c<x (lab q 2)
def completion {n} (x : Fin n→ℝ) (c : ℝ) (w : Word n) : Word n := fun q=>w q ∨ Across x c q
def hinge {n} (x : Fin n→ℝ) (c : ℝ) (i : Fin n) := max 0 (x i-c)

private theorem velocity_hinge {n} (x : Fin n→ℝ) (hx : StrictMono x) (c : ℝ) (q : Triple n) :
    (Across x c q → 0<det x (hinge x c) q) ∧ (¬Across x c q → det x (hinge x c) q=0) := by
  obtain ⟨a,b⟩:=ordered q
  have ab:=hx a
  have bc:=hx b
  have ac:=ab.trans bc
  let i:=lab q 0;let j:=lab q 1;let k:=lab q 2
  constructor
  · rintro ⟨left,right⟩
    have hi := sub_nonpos.mpr left.le
    have hk := sub_pos.mpr right
    by_cases side : c≤x j
    · have hj := sub_nonneg.mpr side
      change 0<(x j-x i)*(max 0 (x k-c)-max 0 (x i-c))-(max 0 (x j-c)-max 0 (x i-c))*(x k-x i)
      rw [max_eq_right hk.le,max_eq_left hi,max_eq_right hj]
      nlinarith only [mul_pos (sub_pos.mpr left) (sub_pos.mpr bc)]
    · have hj := sub_nonpos.mpr (not_le.mp side).le
      change 0<(x j-x i)*(max 0 (x k-c)-max 0 (x i-c))-(max 0 (x j-c)-max 0 (x i-c))*(x k-x i)
      rw [max_eq_right hk.le,max_eq_left hi,max_eq_left hj]
      simpa using mul_pos (sub_pos.mpr ab) hk
  · intro outside
    by_cases left : x i<c
    · have right : x k≤c := not_lt.mp (fun gt=>outside ⟨left,gt⟩)
      have hj : x j≤c := bc.le.trans right
      simp [det,hinge,show x (lab q 2)-c≤0 from sub_nonpos.mpr right,
        show x (lab q 1)-c≤0 from sub_nonpos.mpr hj,
        show x (lab q 0)-c≤0 from sub_nonpos.mpr left.le]
    · have lo : c≤x i := not_lt.mp left
      have hj : c≤x j := lo.trans ab.le
      have hk : c≤x k := lo.trans ac.le
      simp only [det,hinge,max_eq_right (show 0≤x (lab q 0)-c from sub_nonneg.mpr lo),
        max_eq_right (show 0≤x (lab q 1)-c from sub_nonneg.mpr hj),
        max_eq_right (show 0≤x (lab q 2)-c from sub_nonneg.mpr hk)]
      ring

/-- Complete any gap to all-positive mixed signs in a real drawing with the
same abscissae. Internal triple determinants on either side are unchanged. -/
theorem realize_completion {n} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q,det x y q≠0) (c : ℝ) :
    ∃ (t : ℝ) (v : Fin n→ℝ), 0<t ∧ v=(fun i=>y i+t*hinge x c i) ∧
      Realizes x v (completion x c (word x y)) ∧ ∀q, ¬Across x c q → det x v q=det x y q := by
  let v:=fun (t : ℝ) i=>y i+t*hinge x c i
  have affine (t : ℝ) (q : Triple n) : det x (v t) q=det x y q+t*det x (hinge x c) q := by
    unfold det v;ring
  have valid (q : Triple n) : ∀ᶠ t : ℝ in atTop, det x (v t) q≠0 ∧
      (0<det x (v t) q ↔ completion x c (word x y) q) := by
    obtain ⟨cross,flat⟩:=velocity_hinge x hx c q
    by_cases mixed:Across x c q
    · have pos:=cross mixed
      filter_upwards [eventually_gt_atTop (-det x y q/det x (hinge x c) q)] with t h
      have product := (div_lt_iff₀ pos).mp h
      have up : 0<det x (v t) q := by rw [affine];linarith
      exact ⟨up.ne',iff_of_true up (Or.inr mixed)⟩
    · exact Eventually.of_forall (fun t=>by
        simp only [affine,flat mixed,mul_zero,add_zero,completion,word,mixed,or_false,iff_self,and_true]
        exact gp q)
  obtain ⟨t,good,positive⟩:=((eventually_all.mpr valid).and (eventually_gt_atTop 0)).exists
  exact ⟨t,v t,positive,rfl,⟨fun q=>(good q).1,funext fun q=>propext (good q).2⟩,
    fun q no=>by rw [affine,(velocity_hinge x hx c q).2 no,mul_zero,add_zero]⟩

private theorem local_polygon {n} {w z : Word n} {U : Finset (Fin n)}
    (same : ∀q : Triple n, q.val⊆U → (w q↔z q)) (p : Polygon z U) : Polygon w U := by
  intro i im
  exact (p i im).imp (fun low q sub mid=>(same q sub).mpr (low q sub mid))
    (fun up q sub mid h=>up q sub mid ((same q sub).mp h))

/-- At a completed cut, each mixed polygon is a cup: a chord between its
leftmost and rightmost vertices lies above each interior vertex. -/
theorem mixed_is_cup {n} (x : Fin n→ℝ) (hx : StrictMono x) {c : ℝ} {w : Word n}
    (complete : ∀q, Across x c q→w q) (U : Finset (Fin n)) (poly : Polygon w U)
    {a b : Fin n} (am : a∈U) (bm : b∈U) (ap : x a<c) (bp : c<x b) : Cup w U := by
  let lo:=U.min' ⟨a,am⟩
  let hi:=U.max' ⟨b,bm⟩
  have left : x lo<c := (hx.monotone (min'_le _ _ am)).trans_lt ap
  have right : c<x hi := bp.trans_le (hx.monotone (le_max' _ _ bm))
  intro q sub
  have front : lo<lab q 1 := (min'_le _ _ (sub (label_mem q 0))).trans_lt (ordered q).1
  have back : lab q 1<hi := (ordered q).2.trans_le (le_max' _ _ (sub (label_mem q 2)))
  let t:=trip front back
  have internal : t.val⊆U := trip_in front back (min'_mem ..) (sub (label_mem q 1)) (max'_mem ..)
  obtain ⟨first,mid,last⟩:=trip_labels front back
  have sign := complete t ⟨first ▸ left,last ▸ right⟩
  exact ((poly _ (sub (label_mem q 1))).resolve_right (fun upper=>upper t internal mid sign)) q sub rfl

def CutCups {n} (x : Fin n→ℝ) (c : ℝ) (w : Word n) (h : ℕ) :=
  ∃ A B : Finset (Fin n), A.Nonempty ∧ B.Nonempty ∧ (∀i∈A,x i<c) ∧ (∀i∈B,c<x i) ∧
    Cup w A ∧ Cup w B ∧ A.card+B.card=h

def HasCup {n} (w : Word n) (k : ℕ) := ∃U : Finset (Fin n), U.card=k ∧ Cup w U

private theorem cup_parts {n h} {x : Fin n→ℝ} {w : Word n} {c : ℝ}
    (gap : ∀i,x i≠c) (U : Finset (Fin n)) (size : U.card=h)
    (combined : Cup (completion x c w) U) (split : ∃q : Triple n, q.val⊆U ∧ Across x c q) :
    CutCups x c w h := by
  obtain ⟨q,inside,l,r⟩ := split
  let A:=U.filter (fun i=>x i<c)
  let B:=U.filter (fun i=>¬x i<c)
  have low (i : Fin n) (m:i∈A) : x i<c := (mem_filter.mp m).2
  have high (i : Fin n) (m:i∈B) : c<x i := lt_of_le_of_ne (not_lt.mp (mem_filter.mp m).2) (gap i).symm
  refine ⟨A,B,⟨_,mem_filter.mpr ⟨inside (label_mem q 0),l⟩⟩,
    ⟨_,mem_filter.mpr ⟨inside (label_mem q 2),r.not_gt⟩⟩,low,high,?_,?_,
    (card_filter_add_card_filter_not (s:=U) _).trans size⟩
  · intro t sub
    exact (combined t (sub.trans (filter_subset _ _))).resolve_right
      (fun p=>p.2.not_gt (low _ (sub (label_mem t 2))))
  · intro t sub
    exact (combined t (sub.trans (filter_subset _ _))).resolve_right
      (fun p=>p.1.not_gt (high _ (sub (label_mem t 0))))

private theorem gained_cup {n h} {x : Fin n→ℝ} (hx : StrictMono x) {w : Word n} {c : ℝ}
    (old : ¬HasPolygon w h) (new : HasPolygon (completion x c w) h) :
    ∃U : Finset (Fin n), U.card=h ∧ Cup (completion x c w) U ∧
      ∃q : Triple n, q.val⊆U ∧ Across x c q := by
  obtain ⟨U,size,poly⟩:=new
  have split : ∃q : Triple n, q.val⊆U ∧ Across x c q := by
    by_contra missing
    exact old ⟨U,size,local_polygon (fun q sub=>by
      have no : ¬Across x c q := fun a=>missing ⟨q,sub,a⟩
      simp [completion,no]) poly⟩
  obtain ⟨q,inside,l,r⟩:=split
  exact ⟨U,size,mixed_is_cup x hx (w:=completion x c w) (fun _ yes=>Or.inr yes) U poly
    (inside (label_mem q 0)) (inside (label_mem q 2)) l r,q,inside,l,r⟩

/-- A forbidden polygon in the completed drawing supplies two original cups
on opposite sides of the gap, with total length exactly h. -/
theorem completion_gives_cups {n h} {x : Fin n→ℝ} (hx : StrictMono x) {w : Word n} {c : ℝ}
    (gap : ∀i,x i≠c) (old : ¬HasPolygon w h) (new : HasPolygon (completion x c w) h) :
    CutCups x c w h := by
  obtain ⟨U,size,cup,mixed⟩ := gained_cup hx old new
  exact cup_parts gap U size cup mixed

private theorem cup_shrink {n h k} {w : Word n} (le : k≤h) (old : HasCup w h) : HasCup w k := by
  obtain ⟨U,size,cup⟩ := old
  obtain ⟨T,sub,count⟩ := U.exists_subset_card_eq (size.symm ▸ le)
  exact ⟨T,count,fun q inc=>cup q (inc.trans sub)⟩

private theorem split_gained_cup {n k} {x : Fin n→ℝ} {w : Word n} {c : ℝ}
    (gap : ∀i,x i≠c) (old : ¬HasCup w k) (new : HasCup (completion x c w) k) :
    CutCups x c w k := by
  obtain ⟨U,size,cup⟩ := new
  apply cup_parts gap U size cup
  by_contra missing
  exact old ⟨U,size,fun q sub=>(cup q sub).resolve_right (fun a=>missing ⟨q,sub,a⟩)⟩

/-- If a cut completion destroys either mixed avoidance condition, the original
configuration supplies nonempty separated cups with exactly the shorter threshold. -/
theorem mixed_completion_gives_cups {n h k} {x : Fin n→ℝ} (hx : StrictMono x) {w : Word n} {c : ℝ}
    (gap : ∀i,x i≠c) (kh : k≤h) (old : ¬HasPolygon w h) (short : ¬HasCup w k)
    (fail : ¬(¬HasPolygon (completion x c w) h ∧ ¬HasCup (completion x c w) k)) : CutCups x c w k := by
  apply split_gained_cup gap short
  by_contra noCup
  apply fail ⟨?_,noCup⟩
  intro yes
  obtain ⟨U,size,cup,_⟩:=gained_cup hx old yes
  exact noCup (cup_shrink kh ⟨U,size,cup⟩)

/-- The same maximizing drawing works for all cuts, for any property of
order types. A nontrivial positive completion necessarily leaves the property. -/
theorem maximizing_completion {n} (x y : Fin n→ℝ) (hx : StrictMono x) (gp : ∀q,det x y q≠0)
    (P : Word n→Prop) (initial : P (word x y)) :
    ∃Y : Fin n→ℝ, (∀q,det x Y q≠0) ∧ P (word x Y) ∧
      ∀c : ℝ, (∀q, Across x c q → word x Y q) ∨ ¬P (completion x c (word x Y)) := by
  classical
  let feasible := fun m : ℕ=>∃Y : Fin n→ℝ, (∀q,det x Y q≠0) ∧ P (word x Y) ∧
    (negatives (word x Y)).card=m
  have someDrawing : ∃m,feasible m := ⟨_,y,gp,initial,rfl⟩
  obtain ⟨Y,regular,free,count⟩:=Nat.find_spec someDrawing
  refine ⟨Y,regular,free,?_⟩
  intro c
  by_cases complete:∀q,Across x c q → word x Y q
  · exact Or.inl complete
  right
  push Not at complete
  obtain ⟨s,across,bad⟩:=complete
  obtain ⟨t,Z,_,_,actual,_⟩:=realize_completion x Y hx regular c
  intro still
  have smaller : negatives (completion x c (word x Y)) ⊂ negatives (word x Y) := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro q mem
      have a : ¬completion x c (word x Y) q := (mem_filter.mp mem).2
      exact mem_filter.mpr ⟨mem_univ _,fun old=>a (Or.inl old)⟩
    · intro eq
      have prior : s∈negatives (word x Y) := mem_filter.mpr ⟨mem_univ _,bad⟩
      have now : s∈negatives (completion x c (word x Y)) := eq.symm ▸ prior
      exact (mem_filter.mp now).2 (Or.inr across)
  have min := Nat.find_min' someDrawing (show feasible (negatives (word x Z)).card from
    ⟨Z,actual.1,actual.2.symm ▸ still,rfl⟩)
  rw [actual.2,←count] at min
  exact (card_lt_card smaller).not_ge min

/-- In one h-avoiding realization with exactly the prescribed abscissae,
all gaps simultaneously are positive on every mixed triple or have two
separated original cups of total length h. -/
theorem simultaneous_cut_normal_form {n h} (x y : Fin n→ℝ) (hx : StrictMono x)
    (gp : ∀q,det x y q≠0) (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ Independent x y U) :
    ∃Y : Fin n→ℝ, (∀q,det x Y q≠0) ∧ ¬HasPolygon (word x Y) h ∧
      ∀c : ℝ, (∀i,x i≠c) → (∀q, Across x c q → word x Y q) ∨ CutCups x c (word x Y) h := by
  have start : ¬HasPolygon (word x y) h := fun ⟨U,sz,p⟩=>avoid ⟨U,sz,(polygon_iff x y hx gp U).mp p⟩
  obtain ⟨Y,r,free,all⟩:=maximizing_completion x y hx gp (fun w=>¬HasPolygon w h) start
  exact ⟨Y,r,free,fun c gap=>(all c).imp_right
    (fun fail=>completion_gives_cups hx gap free (Classical.not_not.mp fail))⟩

/-- Additional conditions preserved by adding positive signs can be retained.
In particular this covers an upper bound on cap length as well as the
normalized exclusion of an (h−1)-cup and a convex h-gon. -/
theorem mixed_cut_with_guard {n h k} (x y : Fin n→ℝ) (hx : StrictMono x)
    (gp : ∀q,det x y q≠0) (kh : k≤h)
    (guard : Word n→Prop) (upward : ∀ u v : Word n, (∀ q, u q → v q) → guard u → guard v)
    (initial : guard (word x y)) (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ Independent x y U)
    (short : ¬HasCup (word x y) k) :
    ∃Y : Fin n→ℝ, (∀q,det x Y q≠0) ∧ guard (word x Y) ∧ ¬HasPolygon (word x Y) h ∧
      ¬HasCup (word x Y) k ∧
      ∀c : ℝ, (∀i,x i≠c) → (∀q, Across x c q → word x Y q) ∨ CutCups x c (word x Y) k := by
  have old : ¬HasPolygon (word x y) h := fun ⟨U,sz,p⟩=>avoid ⟨U,sz,(polygon_iff x y hx gp U).mp p⟩
  let P := fun w=> guard w ∧ ¬HasPolygon w h ∧ ¬HasCup w k
  obtain ⟨Y,r,⟨keep,free,small⟩,all⟩:=maximizing_completion x y hx gp P ⟨initial,old,short⟩
  refine ⟨Y,r,keep,free,small,?_⟩
  intro c gap
  rcases all c with done|fails
  · exact Or.inl done
  right
  apply mixed_completion_gives_cups hx gap kh free small
  exact fun survives=>fails ⟨upward _ _ (fun _=>Or.inl) keep,survives⟩

/-- The normalized source has no convex h-gon and no (h−1)-cup. Here the cut
threshold is exactly h−1. One maximizing h-avoiding, (h−1)-cup-avoiding
drawing satisfies the alternatives at every gap. -/
theorem normalized_cut_normal_form {n h} (x y : Fin n→ℝ) (hx : StrictMono x)
    (gp : ∀q,det x y q≠0) (avoid : ¬∃U : Finset (Fin n), U.card=h ∧ Independent x y U)
    (short : ¬HasCup (word x y) (h-1)) :
    ∃Y : Fin n→ℝ, (∀q,det x Y q≠0) ∧ ¬HasPolygon (word x Y) h ∧ ¬HasCup (word x Y) (h-1) ∧
      ∀c : ℝ, (∀i,x i≠c) → (∀q, Across x c q → word x Y q) ∨ CutCups x c (word x Y) (h-1) := by
  obtain ⟨Y,r,_,noPoly,noCup,cuts⟩:=mixed_cut_with_guard x y hx gp (Nat.sub_le h 1)
    (fun _=>True) (fun _ _ _ _=>True.intro) True.intro avoid short
  exact ⟨Y,r,noPoly,noCup,cuts⟩

#print axioms realize_completion
#print axioms completion_gives_cups
#print axioms maximizing_completion
#print axioms simultaneous_cut_normal_form
#print axioms mixed_completion_gives_cups
#print axioms mixed_cut_with_guard
#print axioms normalized_cut_normal_form
end
end E107MonotoneLift
