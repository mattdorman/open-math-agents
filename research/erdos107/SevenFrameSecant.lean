import FourEndpointViews
import FiveWedgeFlanks

/-! # A forced secant for seven observers of one four-point chain

Sort the observers at the first endpoint of the chain. If their pair
lines leave both endpoints on the same side, the endpoint orders agree.
Every intermediate vertex sees that order as well. A positive observer
triple joins the four vertices, and otherwise all seven observers form
a cap.
-/
namespace E107SevenFrameSecant
open Finset
open E107MutationSaturation (Point orient convex_of_order)
open E107OpposedTriples
open E107OldChainCriterion (HasSeven)
open scoped Classical

private theorem sort_observers {p q : Point} {n : ℕ} [NeZero n] (y : Fin n → Point)
    (side : ∀ i, 0 < orient p q (y i))
    (reg : ∀ i j, i≠j → orient p (y i) (y j)≠0) :
    ∃ e : Equiv.Perm (Fin n), sees p (y ∘ e) := by
  classical
  let level (i : Fin n) := orient p q (y i)
  let key (i : Fin n) := orient p (y 0) (y i) / level i
  have cmp (i j : Fin n) : key i < key j ↔ 0 < orient p (y i) (y j) := by
    have id : level i * orient p (y 0) (y j) - level j * orient p (y 0) (y i) =
        level 0 * orient p (y i) (y j) := by dsimp only [level]; unfold orient; ring
    change _/_ < _/_ ↔ _
    rw [div_lt_div_iff₀ (side i) (side j), ←mul_pos_iff_of_pos_left (side 0), ←id, sub_pos]
    dsimp only [level]
    ring_nf
  have injective : Function.Injective key := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne (reg i j ne) with neg|pos
    · have swap : orient p (y j) (y i) = -orient p (y i) (y j) := by unfold orient;ring
      exact ((cmp j i).mpr (swap.trans_gt (neg_pos.mpr neg))).ne eq.symm
    · exact ((cmp i j).mpr pos).ne eq
  let e := Tuple.sort key
  have strict : StrictMono (key ∘ e) :=
    (Tuple.monotone_sort key).strictMono_of_injective (injective.comp e.injective)
  exact ⟨e,fun i j ij => (cmp _ _).mp (strict ij)⟩

/-- For an ordered seven, matching the two endpoint views suffices. -/
theorem of_endpoint_views {S : Finset Point} (p : Fin 4 → Point) (y : Fin 7 → Point)
    (ps : ∀ i,p i∈S) (ys : ∀ i,y i∈S) (chain : Positive p)
    (rays : ∀ i,sees (y i) p) (first : sees (p 0) y) (last : sees (p 3) y)
    (reg : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k)≠0) : HasSeven S := by
  classical
  have eyes (i : Fin 4) : sees (p i) y := by
    fin_cases i
    · exact first
    · exact E107FourEndpointViews.interval_of_views p y rays (by decide : (0:Fin 4)<1)
        (by decide : (1:Fin 4)<3) first last
    · exact E107FourEndpointViews.interval_of_views p y rays (by decide : (0:Fin 4)<2)
        (by decide : (2:Fin 4)<3) first last
    · exact last
  by_cases up : ∃ i j k : Fin 7,i<j ∧ j<k ∧ 0<orient (y i) (y j) (y k)
  · obtain ⟨i,j,k,ij,jk,pos⟩ := up
    let f : Fin 3 → Fin 7 := ![i,j,k]
    have inc : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (by
      intro t;fin_cases t <;> first | exact ij | exact jk)
    have good : Positive (y ∘ f) := by
      intro a b c ab bc
      have h₁ : a=0 := by omega
      have h₂ : b=1 := by omega
      have h₃ : c=2 := by omega
      subst a;subst b;subst c;exact pos
    exact E107FiveWedgeFlanks.seven_from_chains (by decide) p (y ∘ f) ps (fun t=>ys _)
      chain good (fun t=>rays _) (fun t i j ht=>eyes t _ _ (inc ht))
  · let z : Fin 7 → Point := y ∘ Fin.rev
    have ind : ConvexIndependent ℝ z := by
      apply convex_of_order
      intro i j k ij jk
      have a := Fin.rev_lt_rev.mpr jk
      have b := Fin.rev_lt_rev.mpr ij
      have neg := lt_of_le_of_ne (le_of_not_gt (fun h => up ⟨_,_,_,a,b,h⟩)) (reg _ _ _ a b)
      have eq : orient (z i) (z j) (z k) = -orient (y k.rev) (y j.rev) (y i.rev) := by
        dsimp [z];unfold orient;ring
      exact eq.trans_gt (neg_pos.mpr neg)
    refine ⟨univ.image z,?_,?_,?_⟩
    · intro u hu;obtain ⟨i,_,rfl⟩:=mem_image.mp hu;exact ys _
    · rw [card_image_of_injective _ ind.injective];rfl
    · have eq : Set.range z = (univ.image z : Finset Point) := by simp
      exact eq ▸ ind.range

/-- Failure on any seven seeing the four-chain forces a line through two
of them to strictly separate its two endpoints. -/
theorem separating_pair {S : Finset Point} (p : Fin 4 → Point) (y : Fin 7 → Point)
    (ps : ∀ i,p i∈S) (ys : ∀ i,y i∈S) (chain : Positive p) (rays : ∀ i,sees (y i) p)
    (ends : ∀ i j, i≠j →
      orient (p 0) (y i) (y j)≠0 ∧ orient (p 3) (y i) (y j)≠0)
    (reg : ∀ i j k, i≠j → j≠k → i≠k → orient (y i) (y j) (y k)≠0)
    (empty : ¬HasSeven S) :
    ∃ i j, i≠j ∧ orient (p 0) (y i) (y j)*orient (p 3) (y i) (y j)<0 := by
  classical
  by_contra avoid
  have same (i j : Fin 7) (ne : i≠j) :
      0 < orient (p 0) (y i) (y j)*orient (p 3) (y i) (y j) :=
    lt_of_le_of_ne (le_of_not_gt (fun h=>avoid ⟨i,j,ne,h⟩))
      (mul_ne_zero (ends i j ne).1 (ends i j ne).2).symm
  have level (i : Fin 7) : 0 < orient (p 0) (p 1) (y i) := by
    have eq : orient (p 0) (p 1) (y i)=orient (y i) (p 0) (p 1) := by unfold orient;ring
    exact eq.trans_gt (rays i 0 1 (by decide))
  obtain ⟨e,first⟩ := sort_observers y level (fun i j ne=>(ends i j ne).1)
  have last : sees (p 3) (y ∘ e) := fun i j ij =>
    (mul_pos_iff_of_pos_left (first i j ij)).mp (same _ _ (e.injective.ne ij.ne))
  exact empty (of_endpoint_views p (y ∘ e) ps (fun i=>ys _) chain (fun i=>rays _) first last
    (fun i j k ij jk=>reg _ _ _ (e.injective.ne ij.ne) (e.injective.ne jk.ne) (e.injective.ne (ij.trans jk).ne)))

#print axioms of_endpoint_views
#print axioms separating_pair
end E107SevenFrameSecant
