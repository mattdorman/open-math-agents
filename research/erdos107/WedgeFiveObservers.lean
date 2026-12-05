import WedgeCapArc
import ThinObserverCut

/-! # Five observers, an exposed cap pentagon, and a flank

Exactly two visible edges leave a positive pentagon in a common angular
order from the observers. Its end chord must separate every observer
pair to avoid a seven. Four seed vertices in one observer view and two
in the reverse view force a seven with five observers. -/
namespace E107WedgeFive
open Finset
open E107MutationSaturation (Point orient)
open E107StationaryChains (Negative)
open E107OpposedTriples (Positive sees)
open E107WedgeCapArc
open scoped Classical
noncomputable section

private theorem cycle (a b c : Point) : orient a b c = orient b c a := by unfold orient;ring
private theorem reverse3 (a b c : Point) : orient c b a = -orient a b c := by unfold orient;ring

def joined {r s : ℕ} (p : Fin r→Point) (y : Fin s→Point) (i : Fin (r+s)) : Point :=
  Fin.addCases (m:=r) (n:=s) (motive:=fun _=>Point) p y i

/-- Concatenate two positive chains whose mixed triples have the same turn. -/
theorem joint_turns {r s} {p : Fin r→Point} {y : Fin s→Point}
    (left : Positive p) (right : Positive y) (rays : ∀k,sees (y k) p) (eyes : ∀i,sees (p i) y) :
    Positive (joined p y) := by
  intro i j k
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases
  all_goals simp only [joined,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left i j k => exact left _ _ _ ij jk
  case left.left.right i j k => exact (cycle (y k) (p i) (p j)).symm.trans_gt (rays _ _ _ ij)
  case left.right.right i j k => exact eyes _ _ _ (Nat.lt_of_add_lt_add_left (show r+j.val < r+k.val from jk))
  case right.right.right i j k =>
    exact right _ _ _ (Nat.lt_of_add_lt_add_left (show r+i.val<r+j.val from ij))
      (Nat.lt_of_add_lt_add_left (show r+j.val<r+k.val from jk))
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk;omega

private theorem member_eq {r s : ℕ} (p : Fin r→Point) (y : Fin s→Point) :
    (↑(univ.image p ∪ univ.image y) : Set Point) = Set.range (joined p y) := by
  ext z
  constructor
  · intro hz
    rcases mem_union.mp hz with hp|hy
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hp
      exact ⟨Fin.castAdd s i,by simp [joined]⟩
    · obtain ⟨j,_,rfl⟩:=mem_image.mp hy
      exact ⟨Fin.natAdd r j,by simp [joined]⟩
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases
    · simp [joined]
    · simp [joined]

def JointlyConvex {r s : ℕ} (p : Fin r→Point) (y : Fin s→Point) : Prop :=
  ConvexIndependent ℝ ((↑) : ↥(↑(univ.image p ∪ univ.image y) : Set Point)→Point)

theorem joint_convex {r s} {p : Fin r→Point} {y : Fin s→Point} (size : 3≤r+s)
    (left : Positive p) (right : Positive y) (rays : ∀k,sees (y k) p) (eyes : ∀i,sees (p i) y) :
    JointlyConvex p y := by
  unfold JointlyConvex
  rw [member_eq]
  exact (convex_positive size (joint_turns left right rays eyes)).range

private theorem between {n : ℕ} (p : Fin (n+1)→Point) {u v : Point} (seesU : sees u p)
    (first : 0<orient (p 0) u v) (last : 0<orient (p (Fin.last n)) u v)
    (i : Fin (n+1)) : 0<orient (p i) u v := by
  rcases (Fin.zero_le i).eq_or_lt with h|lo
  · simpa only [←h] using first
  rcases (Fin.le_last i).eq_or_lt with h|hi
  · simpa only [h] using last
  have id : orient u (p 0) (p (Fin.last n))*orient (p i) u v =
      orient u (p i) (p (Fin.last n))*orient (p 0) u v+orient u (p 0) (p i)*orient (p (Fin.last n)) u v := by unfold orient;ring
  exact (mul_pos_iff_of_pos_left (seesU _ _ (lo.trans hi))).mp
    (id.trans_gt (add_pos (mul_pos (seesU _ _ hi) first) (mul_pos (seesU _ _ lo) last)))

def ExactWedge (q : Fin 6→Point) (e : Fin 6) (z : Point) : Prop :=
  (0 < orient (q e) (q (e+1)) z) ∧ (0 < orient (q (e+1)) (q (e+2)) z) ∧
    (∀ t : Fin 6, 2≤t → orient (q (e+t)) (q (e+t+1)) z<0)

abbrev pentagon (q : Fin 6→Point) (e : Fin 6) : Fin 5→Point := q ∘ backIndex e 2

/-- After deleting the common vertex of two visible edges, the old
positions all see the same five-vertex cup. -/
theorem tangent_pentagon {q : Fin 6→Point} {a c z : Point} {e : Fin 6}
    (cap : Negative q) (old : orient a c z<0) (high : ∀i,0<orient a c (q i))
    (wedge : ExactWedge q e z) : Positive (pentagon q e) ∧ sees z (pentagon q e) :=
  far_turns cap old high e 2 (by decide) wedge.2.2

private theorem pair_chain (u v : Point) : Positive (![u,v] : Fin 2→Point) := by
  intro i j k ij jk;omega

private theorem pair_views (x u v : Point) (good : 0<orient x u v) : sees x (![u,v] : Fin 2→Point) := by
  intro i j ij
  fin_cases i <;> fin_cases j <;> first | exact good | (exfalso;revert ij;decide)

/-- Relative to the angular order at the first tangent, a second observer
joins the first and the reduced pentagon precisely when their order
persists at the other tangent. -/
theorem two_and_pentagon {q : Fin 6→Point} {e : Fin 6} {a c u v : Point}
    (cap : Negative q) (ou : orient a c u<0) (ov : orient a c v<0) (high : ∀i,0<orient a c (q i))
    (wu : ExactWedge q e u) (wv : ExactWedge q e v)
    (first : 0<orient (pentagon q e 0) u v) (regular : orient (pentagon q e 4) u v≠0) :
    JointlyConvex (pentagon q e) (![u,v] : Fin 2→Point) ↔ 0 < orient (pentagon q e 4) u v := by
  let p:=pentagon q e
  obtain ⟨cup,ur⟩:=tangent_pentagon cap ou high wu
  have vr:= (tangent_pentagon cap ov high wv).2
  constructor
  · intro ind
    let S:=univ.image p ∪ univ.image (![u,v] : Fin 2→Point)
    have um : u∈S := mem_union_right _ (mem_image_of_mem (![u,v] : Fin 2→Point) (mem_univ 0))
    have vm : v∈S := mem_union_right _ (mem_image_of_mem (![u,v] : Fin 2→Point) (mem_univ 1))
    have pm (i : Fin 5) : p i∈S := mem_union_left _ (mem_image_of_mem p (mem_univ i))
    have t:=E107QuartetNecessity.nonnegative ind (pm 0) (pm 4) um vm
    have pp (o : Point) (view : sees o p) : 0<orient (p 0) (p 4) o :=
      (cycle o (p 0) (p 4)).symm.trans_gt (view 0 4 (by decide))
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left (mul_pos (mul_pos (pp u ur) (pp v vr)) first)).mp t) regular.symm
  · intro pos
    apply joint_convex (by decide) cup (pair_chain u v)
    · intro i;fin_cases i <;> first | exact ur | exact vr
    · exact fun i => pair_views _ _ _ (between p ur first pos i)

/-- With four forward seed witnesses and two backward ones, any five
observers give a stationary seven. A positive triple gives four-plus-three.
If every triple is negative, all five join the two-vertex block. -/
theorem four_two {p : Fin 4→Point} {q : Fin 2→Point} {y : Fin 5→Point}
    (cup : Positive p) (viewP : ∀ i,sees (y i) p) (viewQ : ∀ i,sees (y i) q)
    (front : ∀ i,sees (p i) y) (back : ∀i,sees (q i) (y ∘ Fin.rev))
    (regular : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0) :
    (∃f : Fin 3 ↪o Fin 5, ConvexIndependent ℝ (joined p (y ∘ f))) ∨
      ConvexIndependent ℝ (joined q (y ∘ Fin.rev)) := by
  by_cases up : ∃ i j k : Fin 5, i<j ∧ j<k ∧ 0<orient (y i) (y j) (y k)
  · obtain ⟨i,j,k,ij,jk,pos⟩:=up
    let s : Fin 3→Fin 5 := ![i,j,k]
    have inc : StrictMono s := Fin.strictMono_iff_lt_succ.mpr (by intro t;fin_cases t <;> first | exact ij | exact jk)
    let f := OrderEmbedding.ofStrictMono s inc
    have tri : Positive (y ∘ f) := by
      intro b c d bc cd
      have b0:b=0 := by omega
      have c1:c=1 := by omega
      have d2:d=2 := by omega
      subst b;subst c;subst d;exact pos
    exact Or.inl ⟨f,convex_positive (by decide : 3≤4+3) (joint_turns cup tri
      (fun t => viewP (f t)) (fun t i j lt => front _ _ _ (inc lt)))⟩
  · have neg : Positive (y ∘ Fin.rev) := by
      intro i j k ij jk
      have a := Fin.rev_lt_rev.mpr jk
      have b := Fin.rev_lt_rev.mpr ij
      have low := lt_of_le_of_ne (le_of_not_gt (fun hi=>up ⟨_,_,_,a,b,hi⟩)) (regular _ _ _ a b)
      exact (reverse3 ..).trans_gt (neg_pos.mpr low)
    have pair : Positive q := by intro i j k ij jk;omega
    exact Or.inr (convex_positive (by decide : 3≤2+5) (joint_turns pair neg (fun t=>viewQ t.rev) back))

/-- All visible edges of each observer may lie in the same three-edge arc.
Four points of the far cap then see the observers in forward order as soon
as their extreme vertices do. The two opposite witnesses can be flanks. -/
theorem five_with_flank_pair {q : Fin 6→Point} {y : Fin 5→Point} {a c : Point} {e : Fin 6}
    (cap : Negative q) (old : ∀j, orient a c (y j)<0) (high : ∀i,0<orient a c (q i))
    (dark : ∀ j t, (3:Fin 6) ≤ t → orient (q (e+t)) (q (e+t+1)) (y j)<0)
    (b : Fin 2→Point) (br : ∀ j,sees (y j) b)
    (first : sees (q (backIndex e 3 0)) y) (last : sees (q (backIndex e 3 3)) y)
    (other : ∀i,sees (b i) (y ∘ Fin.rev))
    (regular : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0) :
    (∃f : Fin 3 ↪o Fin 5, ConvexIndependent ℝ (joined (q ∘ backIndex e 3) (y ∘ f))) ∨
      ConvexIndependent ℝ (joined b (y ∘ Fin.rev)) := by
  let w:=q ∘ backIndex e 3
  have p (j) := far_turns cap (old j) high e 3 (by decide) (dark j)
  have views (s : Fin 4) : sees (w s) y := fun i j ij =>
    between w (p i).2 (first _ _ ij) (last _ _ ij) s
  exact four_two (p 0).1 (fun j=>(p j).2) br views other regular

/-- In the exact two-edge wedge, keep four vertices of the reduced
pentagon and use its other end together with a single flank x. If two
observers already agree at both tangents they finish the pentagon.
Otherwise all five are available to the two-block argument. -/
theorem five_with_one_flank {q : Fin 6→Point} {y : Fin 5→Point} {a c x : Point} {e : Fin 6}
    (cap : Negative q) (old : ∀j, orient a c (y j)<0) (high : ∀i,0<orient a c (q i))
    (wedge : ∀ j, ExactWedge q e (y j))
    (pair : ∀ j, 0 < orient (y j) x (pentagon q e 0))
    (first : sees (pentagon q e 1) y) (last : sees (pentagon q e 4) y)
    (other : sees x (y ∘ Fin.rev))
    (atTip : ∀ i j, i<j → orient (pentagon q e 0) (y i) (y j)≠0)
    (regular : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0) :
    (∃i j : Fin 5, i < j ∧ JointlyConvex (pentagon q e) (![y i,y j] : Fin 2→Point)) ∨
    (∃f : Fin 3 ↪o Fin 5, ConvexIndependent ℝ (joined ((pentagon q e) ∘ Fin.succ) (y ∘ f))) ∨
      ConvexIndependent ℝ (joined (![x,pentagon q e 0] : Fin 2→Point) (y ∘ Fin.rev)) := by
  let p:=pentagon q e
  by_cases agree : ∃ i j : Fin 5, i<j ∧ 0 < orient (p 0) (y i) (y j)
  · obtain ⟨i,j,ij,atFirst⟩:=agree
    exact Or.inl ⟨i,j,ij,(two_and_pentagon cap (old i) (old j) high (wedge i) (wedge j)
      atFirst (last i j ij).ne').mpr (last i j ij)⟩
  right
  have reversed : sees (p 0) (y ∘ Fin.rev) := by
    intro i j ij
    have lt := Fin.rev_lt_rev.mpr ij
    have neg := lt_of_le_of_ne (le_of_not_gt (fun yes=>agree ⟨_,_,lt,yes⟩)) (atTip _ _ lt)
    have eq : orient (p 0) (y i.rev) (y j.rev) = -orient (p 0) (y j.rev) (y i.rev) := by unfold orient;ring
    exact eq.trans_gt (neg_pos.mpr neg)
  let w : Fin 4→Point := p ∘ Fin.succ
  have pos j := tangent_pentagon cap (old j) high (wedge j)
  have wr (j) : sees (y j) w := fun _ _ lt => (pos j).2 _ _ (Fin.succ_lt_succ_iff.mpr lt)
  have good : Positive w := fun _ _ _ ij jk =>
    (pos 0).1 _ _ _ (Fin.succ_lt_succ_iff.mpr ij) (Fin.succ_lt_succ_iff.mpr jk)
  have front (t : Fin 4) : sees (w t) y := fun i j ij =>
    between w (wr i) (first _ _ ij) (last _ _ ij) t
  apply four_two good wr (fun j=>pair_views _ _ _ (pair j)) front _ regular
  intro i;fin_cases i <;> first | exact other | exact reversed

#print axioms joint_turns
#print axioms tangent_pentagon
#print axioms two_and_pentagon
#print axioms four_two
#print axioms five_with_flank_pair
#print axioms five_with_one_flank
end
end E107WedgeFive
