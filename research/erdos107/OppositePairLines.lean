import SeventeenWallBridge
import SkewWallBlocks
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! # Secants of the thirteen opposite points

A four-cup viewed in the same angular order from seven observers makes a
mixed heptagon as soon as it sees a three-cup among them, provided their
order agrees at both ends of the four-cup. Otherwise the seven observers
are a cap. A positive bracket identity propagates agreement at the two
ends to every intermediate vertex.

Among thirteen observers it suffices that at least 71 of their 78 pair
lines leave the two end vertices on the same side. The alternative
criterion excludes a reversed triple of observers and allows more
separating lines. Both tests apply directly to a four-cup, or to any
seventeen points seen in a common order from all thirteen observers.
-/

namespace E107OppositePairLines

open Finset E107AdjacentHull E107EdgeChainChart E107SkewWallBlocks
open E107ChainForcing (Angular StrictCap)

abbrev Seven (M : Finset Point) := ∃ H ⊆ M, H.card = 7 ∧ E107AdjacentHull.Poly H

/-- Every ray between the end rays sees the same ordering of this observer pair. -/
theorem between_views {n : ℕ} {w : Fin (n+1) → Point} {u v : Point}
    (rays : Angular u w) (first : 0 < area (w 0) u v) (last : 0 < area (w (Fin.last n)) u v)
    (i : Fin (n+1)) : 0 < area (w i) u v := by
  rcases (Fin.zero_le i).eq_or_lt with eq | left
  · simpa only [← eq] using first
  rcases (Fin.le_last i).eq_or_lt with eq | right
  · simpa only [eq] using last
  have id : area u (w 0) (w (Fin.last n)) * area (w i) u v =
      area u (w i) (w (Fin.last n)) * area (w 0) u v +
      area u (w 0) (w i) * area (w (Fin.last n)) u v := by unfold area; ring
  exact (mul_pos_iff_of_pos_left (rays _ _ (left.trans right))).mp
    (id ▸ add_pos (mul_pos (rays _ _ right) first) (mul_pos (rays _ _ left) last))

private theorem no_overlap {n : ℕ} {p : Fin 4 → Point} {y : Fin n → Point}
    (rays : ∀ k, Angular (y k) p) : Disjoint (points p) (points y) := by
  apply disjoint_left.mpr
  intro z hz hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨k,_,eq⟩ := mem_image.mp hy
  by_cases h : i < 3
  · have pos := rays k i 3 h
    rw [eq] at pos
    simp [area] at pos
  · have lt : 0 < i := by omega
    have pos := rays k 0 i lt
    rw [eq] at pos
    simp [area,mul_comm] at pos

/-- Four stationary cup vertices and seven observers with a stable ray order.
The witness consists of all seven observers or the four vertices and three observers. -/
theorem four_and_seven {p : Fin 4 → Point} {y : Fin 7 → Point} (cup : Turns p)
    (rays : ∀ k, Angular (y k) p) (views : ∀ i, Angular (p i) y) :
    Seven (points p ∪ points y) := by
  by_cases up : ∃ i j k : Fin 7, i<j ∧ j<k ∧ 0 < area (y i) (y j) (y k)
  · obtain ⟨i,j,k,ij,jk,pos⟩ := up
    let sel : Fin 3 → Fin 7 := ![k,j,i]
    let z := y ∘ sel
    have anti : StrictAnti sel := by
      intro a b lt
      fin_cases a <;> fin_cases b <;> first | exact jk | exact ij | exact ij.trans jk | (exfalso; revert lt; decide)
    have cap : StrictCap z := by
      intro a b c ab bc
      have ha : a=0 := by omega
      have hb : b=1 := by omega
      have hc : c=2 := by omega
      subst a; subst b; subst c
      change area (y k) (y j) (y i)<0
      have eq : area (y k) (y j) (y i) = -area (y i) (y j) (y k) := by unfold area; ring
      exact eq ▸ neg_lt_zero.mpr pos
    have cross : ∀ i j k, i<j → area (z i) (z j) (p k)<0 := by
      intro a b c ab
      have good := views c _ _ (anti ab)
      have eq : area (z a) (z b) (p c) = -area (p c) (z b) (z a) := by unfold area; ring
      exact eq ▸ neg_lt_zero.mpr good
    have poly := cap_cup_union cap cup cross (fun a b c bc => rays (sel a) _ _ bc)
    have sub : points z ⊆ points y := subpoints y sel
    have dis := (no_overlap rays).symm.mono_left sub
    have inject := (E107ChainForcing.inj_of_angular (views 0)).comp anti.injective
    exact ⟨_,union_subset (sub.trans subset_union_right) subset_union_left,
      by rw [card_union_of_disjoint dis,points_card inject,E107ChainForcing.size_of_angular (rays 0)],poly⟩
  · let rev : Fin 7 → Point := y ∘ Fin.rev
    have back : Turns rev := by
      intro i j k ij jk
      have nonpos : area (y k.rev) (y j.rev) (y i.rev) ≤ 0 :=
        le_of_not_gt (fun h => up ⟨_,_,_,Fin.rev_lt_rev.mpr jk,Fin.rev_lt_rev.mpr ij,h⟩)
      change 0 ≤ area (y i.rev) (y j.rev) (y k.rev)
      have eq : area (y i.rev) (y j.rev) (y k.rev) = -area (y k.rev) (y j.rev) (y i.rev) := by unfold area; ring
      exact eq ▸ neg_nonneg.mpr nonpos
    have inj := (E107ChainForcing.inj_of_angular (views 0)).comp (Fin.revPerm (n:=7)).injective
    exact ⟨points rev,(subpoints y Fin.rev).trans subset_union_right,points_card inj,convex_of_turns rev back⟩

/-- The index order is the ray order at the first vertex. The relation records
whether an increasing pair keeps its order at the last vertex. -/
def agrees {n : ℕ} (R : Fin n → Fin n → Prop) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ R i j) ∨ (j < i ∧ R j i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by simp⟩

def StableSeven (R : Fin 13 → Fin 13 → Prop) :=
  ∃ e : Fin 7 ↪o Fin 13, ∀ i j, i<j → R (e i) (e j)

/-- Seventy-one agreeing pairs among thirteen suffice without any ordering
law on the relation. -/
theorem seven_of_density {R : Fin 13 → Fin 13 → Prop} [DecidableRel (agrees R).Adj]
    (count : 71 ≤ (agrees R).edgeFinset.card) : StableSeven R := by
  classical
  have large : ¬(agrees R).CliqueFree 7 := by
    intro small
    have bound := SimpleGraph.CliqueFree.card_edgeFinset_le (r:=6) small
    norm_num [Fintype.card_fin] at bound
    omega
  obtain ⟨S,cl⟩ := not_forall_not.mp large
  let e := S.orderEmbOfFin cl.card_eq
  refine ⟨e,fun i j ij => ?_⟩
  have edge := cl.isClique (S.orderEmbOfFin_mem cl.card_eq i) (S.orderEmbOfFin_mem cl.card_eq j)
    (e.strictMono ij).ne
  exact (edge.resolve_right (fun h => (e.strictMono ij).not_gt h.1)).2

/-- If the last view has no decreasing three-term subsequence, partition the
thirteen points into those with and without an earlier inversion. -/
theorem seven_of_no_reversed_three {R : Fin 13 → Fin 13 → Prop}
    (no : ∀ i j k, i<j → j<k → ¬R i j → R j k) : StableSeven R := by
  classical
  let T : Finset (Fin 13) := univ.filter fun j => ∃ i, i<j ∧ ¬R i j
  have yes (i j : Fin 13) (hi : i∈T) (ij : i<j) : R i j := by
    obtain ⟨a,ai,bad⟩ := (mem_filter.mp hi).2
    exact no _ _ _ ai ij bad
  have never (i j : Fin 13) (hj : j∈Tᶜ) (ij : i<j) : R i j := by
    by_contra wrong
    exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,i,ij,wrong⟩)
  by_cases enough : 7≤T.card
  · let e := T.orderEmbOfCardLe enough
    exact ⟨e,fun i j ij => yes _ _ (T.orderEmbOfCardLe_mem enough i) (e.strictMono ij)⟩
  · have large : 7≤Tᶜ.card := by rw [Finset.card_compl]; simp; omega
    let e := Tᶜ.orderEmbOfCardLe large
    exact ⟨e,fun i j ij => never _ _ (Tᶜ.orderEmbOfCardLe_mem large j) (e.strictMono ij)⟩

/-- The four-cup test uses only the angles from the first and last vertex. -/
theorem four_thirteen {p : Fin 4 → Point} {y : Fin 13 → Point} (cup : Turns p)
    (rays : ∀ k, Angular (y k) p) (first : Angular (p 0) y)
    (stable : StableSeven fun i j => 0 < area (p 3) (y i) (y j)) :
    Seven (points p ∪ points y) := by
  obtain ⟨e,good⟩ := stable
  have views (v : Fin 4) : Angular (p v) (y ∘ e) := fun i j ij =>
    between_views (rays (e i)) (first _ _ (e.strictMono ij)) (good i j ij) v
  obtain ⟨H,sub,size,poly⟩ := four_and_seven cup (fun i => rays (e i)) views
  exact ⟨H,sub.trans (union_subset_union (Subset.rfl) (subpoints y e)),size,poly⟩

/-- No condition is imposed on the internal turns of either group. The
seventeen points supply their own four-cup in the common angular order. -/
theorem seventeen_thirteen {p : Fin 17 → Point} {y : Fin 13 → Point}
    (gp : GP (points p)) (rays : ∀ k, Angular (y k) p) (first : Angular (p 0) y)
    (stable : StableSeven fun i j => 0 < area (p 16) (y i) (y j)) :
    Seven (points p ∪ points y) := by
  obtain ⟨e,good⟩ := stable
  rcases E107SeventeenWallBridge.angular_alternative (rays 0) gp with ⟨f,cup⟩ | ⟨f,poly⟩
  · have views (v : Fin 4) : Angular (p (f v)) (y ∘ e) := fun i j ij =>
      between_views (rays (e i)) (first _ _ (e.strictMono ij)) (good i j ij) (f v)
    obtain ⟨H,sub,size,poly⟩ := four_and_seven cup (fun i => fun j k jk => rays (e i) _ _ (f.strictMono jk)) views
    exact ⟨H,sub.trans (union_subset_union (subpoints p f) (subpoints y e)),size,poly⟩
  · exact ⟨_,(subpoints p f).trans subset_union_left,
      E107ChainForcing.size_of_angular (fun i j h => rays 0 _ _ (f.strictMono h)),poly⟩

#print axioms four_and_seven
#print axioms seven_of_density
#print axioms seven_of_no_reversed_three
#print axioms four_thirteen
#print axioms seventeen_thirteen
end E107OppositePairLines
