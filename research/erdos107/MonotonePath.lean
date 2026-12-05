import MonotoneLift

/-! # Real single-point mutations along the monotone fixed-abscissa lift

Each abstract step here is a line segment moving just the middle point of its
one crossing triple. The steps from the starting order type are counted exactly. -/

namespace E107MonotoneLift
open Finset Filter
open scoped Topology
noncomputable section

abbrev Word (n : ℕ) := Triple n → Prop
def word {n} (x y : Fin n → ℝ) : Word n := fun s => 0 < det x y s
def spike {n} (j i : Fin n) : ℝ := if i=j then 1 else 0
def bump {n} (y : Fin n → ℝ) (j : Fin n) (e : ℝ) (i : Fin n) :=
  y i + e * spike j i

theorem det_bump {n} (x y : Fin n → ℝ) (j : Fin n) (e : ℝ) (s : Triple n) :
    det x (bump y j e) s = det x y s + e * det x (spike j) s := by
  unfold det bump
  ring

private theorem middle_coeff {n} (x : Fin n → ℝ) (s : Triple n) :
    det x (spike (lab s 1)) s = x (lab s 0) - x (lab s 2) := by
  obtain ⟨ij,jk⟩ := ordered s
  simp [det,spike,ij.ne,jk.ne']

/-- At the midpoint of this move, exactly the distinguished triple is collinear.
The middle label descends from height y_j+ε to y_j−ε. Every other triple keeps
its sign throughout the closed segment. -/
def WallMove {n} (x : Fin n → ℝ) (s : Triple n) (w z : Word n) : Prop :=
  ¬w s ∧ z s ∧ (∀q, q≠s → (w q ↔ z q)) ∧
  ∃ (y : Fin n → ℝ) (ε : ℝ), 0<ε ∧
    (∀e, det x (bump y (lab s 1) e) s = e * (x (lab s 0) - x (lab s 2))) ∧
    ∀e, |e|≤ε → ∀q, q≠s → det x (bump y (lab s 1) e) q ≠ 0 ∧
      (0 < det x (bump y (lab s 1) e) q ↔ w q)

def Step {n} (x : Fin n → ℝ) (w z : Word n) := ∃s, WallMove x s w z

/-- The determinant of any unchanged triple has one sign throughout a small
symmetric change of the selected ordinate. -/
private theorem stable_near {n} (x y : Fin n → ℝ) (s : Triple n)
    (nz : ∀q, q≠s → det x y q≠0) :
    ∃ ε : ℝ, 0<ε ∧ ∀e, |e|≤ε → ∀q, q≠s →
      0 < det x y q * det x (bump y (lab s 1) e) q := by
  classical
  have one (q : Triple n) : ∀ᶠ e : ℝ in 𝓝 0, q≠s →
      0 < det x y q * det x (bump y (lab s 1) e) q := by
    by_cases eq : q=s
    · exact Eventually.of_forall (fun _ ne => False.elim (ne eq))
    let a := det x y q
    let v := det x (spike (lab s 1)) q
    have ct : ContinuousAt (fun e : ℝ => a * (a + e*v)) 0 := by fun_prop
    have positive : 0 < a * (a + 0*v) := by
      simpa using mul_self_pos.mpr (nz q eq)
    filter_upwards [ct.eventually (lt_mem_nhds positive)] with e h
    intro _
    simpa only [det_bump] using h
  have allq := eventually_all.mpr one
  obtain ⟨δ,goodδ,ball⟩ := Metric.eventually_nhds_iff.mp allq
  refine ⟨δ/2,by linarith,?_⟩
  intro e he
  apply ball
  rw [Real.dist_eq,sub_zero]
  linarith

/-- Every wall of the simultaneous lift gives a genuine one-point move between
the strict and weak initial segments of the crossing-time order. -/
theorem realize_wall {n} (x y : Fin n → ℝ) (B : ℕ) (wall : Triple n → ℝ)
    (inj : Function.Injective wall) (pos : ∀s, 0<det x (powers (B:ℝ)) s)
    (factor : ∀s t, det x (lift y B t) s = det x (powers (B:ℝ)) s * (t-wall s))
    (s : Triple n) : WallMove x s (fun q => wall q < wall s) (fun q => wall q ≤ wall s) := by
  let Y := lift y B (wall s)
  have f (q : Triple n) : det x Y q = det x (powers (B:ℝ)) q * (wall s-wall q) := factor q _
  have nz (q : Triple n) (ne : q≠s) : det x Y q≠0 := by
    rw [f]
    exact mul_ne_zero (pos q).ne' (sub_ne_zero.mpr (fun eq => ne (inj eq.symm)))
  obtain ⟨ε,positive,stable⟩ := stable_near x Y s nz
  refine ⟨lt_irrefl _,le_rfl, fun q ne => ⟨le_of_lt, fun le =>
    lt_of_le_of_ne le (fun eq => ne (inj eq))⟩,Y,ε,positive,?_,?_⟩
  · intro e
    rw [det_bump,f,sub_self,mul_zero,zero_add,middle_coeff]
  · intro e bound q ne
    have same := stable e bound q ne
    have old : 0<det x Y q ↔ wall q<wall s := by
      rw [f,mul_pos_iff_of_pos_left (pos q),sub_pos]
    rcases mul_pos_iff.mp same with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨b.ne',iff_of_true b (old.mp a)⟩
    · exact ⟨b.ne,iff_of_false b.not_gt (fun lt => a.not_gt (old.mpr lt))⟩

/-- An exact-length sequence of steps. -/
inductive Steps {α : Type*} (R : α→α→Prop) (a : α) : ℕ → α → Prop
  | nil : Steps R a 0 a
  | snoc {k u v} (previous : Steps R a k u) (edge : R u v) : Steps R a (k+1) v

private theorem cross_all {I : Type*} [Fintype I] (f : I → ℝ)
    (inj : Function.Injective f) (nz : ∀i, f i≠0) (R : (I→Prop)→(I→Prop)→Prop)
    (cross : ∀s, 0<f s → R (fun q => f q < f s) (fun q => f q ≤ f s)) :
    Steps R (fun q => f q<0) ((univ : Finset I).filter (fun q => 0<f q)).card (fun _ => True) := by
  classical
  let state := fun (T : Finset I) (q : I) => f q<0 ∨ q∈T
  have induction_step (T : Finset I) : (∀q∈T, 0<f q) →
      (∀s∈T, ∀q, 0<f q → f q<f s → q∈T) →
      Steps R (fun q => f q<0) T.card (state T) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro positive initial
      by_cases occupied : T.Nonempty
      · obtain ⟨s,mem,hi⟩:=exists_max_image T f occupied
        have earlier :=  ih (T.erase s) (erase_ssubset mem)
          (fun q m => positive q (mem_erase.mp m).2) (by
            intro t ht q pos lt
            have tm := (mem_erase.mp ht).2
            exact mem_erase.mpr ⟨fun eq => (hi t tm).not_gt (eq ▸ lt), initial t tm q pos lt⟩)
        have before : state (T.erase s) = fun q => f q < f s := by
          funext q
          apply propext
          constructor
          · rintro (neg | inT)
            · exact neg.trans (positive s mem)
            · obtain ⟨ne,m⟩ := mem_erase.mp inT
              exact lt_of_le_of_ne (hi q m) (fun eq => ne (inj eq))
          · intro lt
            rcases lt_or_gt_of_ne (nz q) with neg|pos
            · exact Or.inl neg
            · exact Or.inr (mem_erase.mpr ⟨fun eq => lt.ne (congrArg f eq),initial s mem q pos lt⟩)
        have after : state T = fun q => f q ≤ f s := by
          funext q
          apply propext
          constructor
          · rintro (neg | m)
            · exact (neg.trans (positive s mem)).le
            · exact hi q m
          · intro le
            rcases lt_or_eq_of_le le with lower|equal
            · rcases lt_or_gt_of_ne (nz q) with neg|pos
              · exact Or.inl neg
              · exact Or.inr (initial s mem q pos lower)
            · exact Or.inr ((inj equal).symm ▸ mem)
        rw [before] at earlier
        rw [after,←Finset.card_erase_add_one mem]
        exact earlier.snoc (cross s (positive s mem))
      · have empty : T=∅ := not_nonempty_iff_eq_empty.mp occupied
        subst T
        simpa [state] using (Steps.nil (R:=R) (a:=fun q => f q<0))
  let T := (univ : Finset I).filter (fun q => 0<f q)
  have path := induction_step T (fun q m => (mem_filter.mp m).2)
    (fun _ _ _ pos _ => mem_filter.mpr ⟨mem_univ _,pos⟩)
  have last : state T=fun _ => True := by
    funext q
    apply propext
    exact iff_true_intro (by
      rcases lt_or_gt_of_ne (nz q) with neg|pos
      · exact Or.inl neg
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,pos⟩))
  rwa [last] at path

/-- Every realizable fixed-abscissa order type reaches the all-convex positive
order type. The path changes exactly the initially negative triples. -/
theorem monotone_path {n} (x y : Fin n → ℝ) (hx : StrictMono x) (general : ∀s,det x y s≠0) :
    Steps (Step x) (word x y) ((univ : Finset (Triple n)).filter (fun q => det x y q<0)).card
      (fun _ => True) := by
  classical
  obtain ⟨B,wall,finish,_,inj,_,_,nz,on,pos,factor,_⟩ := monotone_lift x y hx general
  have path := cross_all wall inj nz (Step x) (fun s _ => ⟨s,realize_wall x y B wall inj pos factor s⟩)
  have start : (fun q => wall q<0)=word x y := by
    funext q
    apply propext
    change wall q<0 ↔ 0<det x y q
    have diff := on q
    rcases lt_or_gt_of_ne (nz q) with neg|positive
    · exact iff_of_true neg (lt_of_le_of_ne (not_lt.mp (fun h => neg.not_gt (diff.mpr h))) (general q).symm)
    · exact iff_of_false positive.not_gt (diff.mp positive).not_gt
  rw [start] at path
  simpa only [on] using path

/-- If a sign predicate is absent at the start and holds at the finish, there
is a first edge acquiring it, reached through a prefix where it stays absent. -/
theorem first_gain {α : Type*} {R : α→α→Prop} {a b : α} {k : ℕ} (P : α→Prop)
    (path : Steps R a k b) (start : ¬P a) (finish : P b) :
    ∃ (l : ℕ) (u v : α), Steps (fun p q => R p q ∧ ¬P q) a l u ∧ ¬P u ∧ R u v ∧ P v := by
  classical
  let found := ∃ (l : ℕ) (u v : α), Steps (fun p q => R p q ∧ ¬P q) a l u ∧ ¬P u ∧ R u v ∧ P v
  have scan : found ∨ (Steps (fun p q => R p q ∧ ¬P q) a k b ∧ ¬P b) := by
    clear finish
    induction path with
    | nil => exact Or.inr ⟨.nil,start⟩
    | @snoc k u v prev edge ih =>
      rcases ih with hit|⟨clean,avoid⟩
      · exact Or.inl hit
      · by_cases new : P v
        · exact Or.inl ⟨k,u,v,clean,avoid,edge,new⟩
        · exact Or.inr ⟨clean.snoc ⟨edge,new⟩,new⟩
  exact scan.elim id (fun h => False.elim (h.2 finish))

#print axioms realize_wall
#print axioms monotone_path
#print axioms first_gain
end
end E107MonotoneLift
