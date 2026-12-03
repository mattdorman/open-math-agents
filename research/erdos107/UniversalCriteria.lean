import FormalConjectures.ErdosProblems.«107»

/-! # Two ways to formulate the universal upper bound

At a fixed size, saturation quantifies over every avoiding old set and every
fresh insertion. A sufficient inductive approach is to find one smaller
avoiding subset of at least half the population. The floor and ceiling
requirements differ between the normalized tail and the original plane.
-/

namespace E107UniversalCriteria
open Finset EuclideanGeometry Erdos107
open scoped Classical

/-- Every generic insertion into any avoiding N-point set must make a polygon
through the new point. -/
def Saturates (n N : ℕ) : Prop :=
  ∀S : Finset ℝ², S.card=N → ¬HasConvexNGon n (S : Set ℝ²) →
    ∀x∉S, NonTrilinear (↑(insert x S) : Set ℝ²) →
      ∃H⊆insert x S,x∈H ∧ H.card=n ∧ ConvexIndep (H : Set ℝ²)

private theorem polygon_mono {n : ℕ} {A B : Finset ℝ²} (ab : A⊆B)
    (has : HasConvexNGon n (A : Set ℝ²)) : HasConvexNGon n (B : Set ℝ²) := by
  obtain ⟨H,sz,sub,conv⟩:=has
  exact ⟨H,sz,sub.trans (Finset.coe_subset.mpr ab),conv⟩

/-- This is an equivalence at each cardinality, using the registered real-plane
definition of the Erdős–Szekeres problem. -/
theorem saturation_iff {n N : ℕ} : Saturates n N ↔ N+1∈cardSet n := by
  classical
  constructor
  · intro saturate S size gp
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<S.card by omega)
    have restored : insert x (S.erase x)=S := insert_erase hx
    by_cases has : HasConvexNGon n (↑(S.erase x) : Set ℝ²)
    · exact polygon_mono (erase_subset _ _) has
    have small : (S.erase x).card=N := by rw [card_erase_of_mem hx,size];omega
    obtain ⟨H,sub,_,hc,poly⟩:=saturate (S.erase x) small has x (Finset.notMem_erase x S) (restored.symm ▸ gp)
    exact ⟨H,hc,Finset.coe_subset.mpr (restored ▸ sub),poly⟩
  · intro force S size avoid x fresh gp
    have count : (insert x S).card=N+1 := by rw [card_insert_of_notMem fresh,size]
    obtain ⟨H,hc,hs,poly⟩:=force _ count gp
    have sub := Finset.coe_subset.mp hs
    refine ⟨H,sub,?_,hc,poly⟩
    by_contra outside
    have old : H⊆S := by
      intro y hy
      exact (mem_insert.mp (sub hy)).resolve_left (fun e=>outside (e ▸ hy))
    exact avoid ⟨H,hc,Finset.coe_subset.mpr old,poly⟩

/-- With the classical lower bound supplied, saturation at every sharp
cardinality gives the exact numerical target. -/
theorem exact_of_saturation
    (lower : ∀n≥3,2^(n-2)+1≤f n) (saturated : ∀n≥3,Saturates n (2^(n-2))) :
    ∀n≥3,f n=2^(n-2)+1 := by
  intro n hn
  exact le_antisymm (Nat.sInf_le (saturation_iff.mp (saturated n hn))) (lower n hn)

/-- A one-child hypothesis in the original plane. On an odd population its
size bound is the ceiling of half the size. -/
def HalfChild (n : ℕ) : Prop :=
  ∀S : Finset ℝ², NonTrilinear (S : Set ℝ²) → ¬HasConvexNGon (n+1) (S : Set ℝ²) →
    ∃T⊆S,S.card≤2*T.card ∧ ¬HasConvexNGon n (T : Set ℝ²)

theorem doubling_step {n N : ℕ} (previous : N∈cardSet n) (child : HalfChild n) :
    2*(N-1)+1∈cardSet (n+1) := by
  intro S size gp
  by_contra avoid
  obtain ⟨T,ts,enough,blocked⟩:=child S gp avoid
  obtain ⟨U,ut,count⟩:=T.exists_subset_card_eq (show N≤T.card by omega)
  have general : NonTrilinear (U : Set ℝ²) :=
    Set.Triplewise.mono (Finset.coe_subset.mpr (ut.trans ts)) gp
  exact blocked (polygon_mono ut (previous U count general))

/-- In the one-root normalization, avoiding n points in convex position
and an (n-1)-cup is a hereditary predicate. This arithmetic argument applies
to any such family if one inherited child of floor-half size always exists. -/
theorem normalized_bound_from_one_child {α : Type*} (Avoid : ℕ→Finset α→Prop)
    (base : ∀S,Avoid 3 S → S.card<2)
    (child : ∀n≥3,∀S,Avoid (n+1) S → ∃T⊆S,S.card/2≤T.card ∧ Avoid n T) :
    ∀n≥3,∀S,Avoid n S → S.card<2^(n-2) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => simpa using base
  | succ k hk ih =>
    intro S hs
    obtain ⟨T,_,sz,small⟩:=child k hk S hs
    have limit:=ih T small
    rw [show k+1-2=(k-2)+1 by omega,pow_succ]
    omega

#print axioms saturation_iff
#print axioms exact_of_saturation
#print axioms doubling_step
#print axioms normalized_bound_from_one_child
end E107UniversalCriteria
