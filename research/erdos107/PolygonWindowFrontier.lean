import PentagonRectangle
import Mathlib.Order.Preorder.Finite

/-! # Pareto reduction of two-point windows for anchored polygons

Each chain contributes its threshold pair (s(last), t(first)). Decreasing
the first threshold or increasing the second preserves every point in the
open rectangle. In a finite family, its distinct maximal pairs therefore
preserve every admissible pair of opposite points. There is at most one
maximal pair for each value of s(last), irrespective of the chain length.
-/
namespace E107PolygonWindow
open Finset
open E107MutationSaturation (Point)
open E107PentagonRectangle (s t InRect Increases)
open scoped Classical

/-- The product order compares rectangles by inclusion. -/
abbrev Threshold := ℝᵒᵈ × ℝ

def lower (q : Threshold) : ℝ := OrderDual.ofDual q.1
def upper (q : Threshold) : ℝ := q.2

noncomputable def threshold (first last : Point) : Threshold := (OrderDual.toDual (s last),t first)

def contains (q : Threshold) (p : Point) : Prop := lower q < s p ∧ t p < upper q

def holds (q : Threshold) (x y : Point) : Prop := contains q x ∧ contains q y ∧ Increases x y

theorem holds_threshold (first last x y : Point) : holds (threshold first last) x y ↔
    InRect first last x ∧ InRect first last y ∧ Increases x y := Iff.rfl

theorem le_iff (a b : Threshold) : a ≤ b ↔ lower b ≤ lower a ∧ upper a ≤ upper b := Iff.rfl

theorem contains_mono {a b : Threshold} (le : a≤b) {p : Point} (inside : contains a p) : contains b p :=
  ⟨((le_iff ..).mp le).1.trans_lt inside.1,inside.2.trans_le ((le_iff ..).mp le).2⟩

theorem holds_mono {a b : Threshold} (le : a≤b) {x y : Point} (h : holds a x y) : holds b x y :=
  ⟨contains_mono le h.1,contains_mono le h.2.1,h.2.2⟩

/-- Equal threshold pairs from different chains are identified in the finite image. -/
noncomputable def windows {κ : Type*} (family : Finset κ) (first last : κ → Point) : Finset Threshold :=
  family.image fun k => threshold (first k) (last k)

noncomputable def frontier (pairs : Finset Threshold) : Finset Threshold :=
  pairs.filter fun q => Maximal (· ∈ pairs) q

theorem dominated {pairs : Finset Threshold} {a : Threshold} (ha : a∈pairs) :
    ∃ b∈frontier pairs, a≤b := by
  obtain ⟨b,le,maximal⟩ := pairs.exists_le_maximal ha
  exact ⟨b,mem_filter.mpr ⟨maximal.1,maximal⟩,le⟩

/-- A tie at the last ray cannot give two distinct maximal rectangles. -/
theorem unique_at_last {pairs : Finset Threshold} {a b : Threshold}
    (ha : a∈frontier pairs) (hb : b∈frontier pairs) (same : lower a=lower b) : a=b := by
  obtain ⟨ma,amax⟩ := mem_filter.mp ha
  obtain ⟨mb,bmax⟩ := mem_filter.mp hb
  rcases le_total (upper a) (upper b) with ab|ba
  · have le : a≤b := (le_iff ..).mpr ⟨same.ge,ab⟩
    exact le_antisymm le (amax.2 mb le)
  · have le : b≤a := (le_iff ..).mpr ⟨same.le,ba⟩
    exact le_antisymm (bmax.2 ma le) le

theorem frontier_card (pairs : Finset Threshold) : (frontier pairs).card ≤ (pairs.image lower).card := by
  have one : Set.InjOn lower (frontier pairs) := fun _ ha _ hb eq => unique_at_last ha hb eq
  rw [←card_image_of_injOn one]
  exact card_le_card (image_subset_image (filter_subset ..))

/-- Tied last-flank thresholds count once even when their other endpoints differ. -/
theorem card_le_last_thresholds {κ : Type*} (family : Finset κ) (first last : κ→Point) :
    (frontier (windows family first last)).card ≤ (family.image fun k => s (last k)).card := by
  simpa [windows,image_image,Function.comp_def,lower,threshold] using frontier_card (windows family first last)

/-- If every last vertex comes from a finite set of flank labels, that set bounds the number of tests. -/
theorem card_le_flanks {κ ι : Type*} (family : Finset κ) (flanks : Finset ι) (point : ι→Point)
    (first : κ→Point) (last : κ→ι) (available : ∀ k∈family, last k∈flanks) :
    (frontier (windows family first (point ∘ last))).card ≤ flanks.card := by
  apply (card_le_last_thresholds family first (point ∘ last)).trans
  apply (card_le_card ?_).trans (card_image_le (s:=flanks) (f:=fun i => s (point i)))
  intro q hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  exact mem_image.mpr ⟨last k,available k hk,rfl⟩

theorem card_le_size {κ : Type*} {m : ℕ} (family : Finset κ) (point : Fin m → Point)
    (first : κ→Point) (last : κ→Fin m) : (frontier (windows family first (point ∘ last))).card ≤ m := by
  simpa using card_le_flanks family univ point first last (fun _ _ => mem_univ _)

theorem exists_frontier_iff (pairs : Finset Threshold) (test : Threshold → Prop)
    (larger : ∀ a b, a≤b → test a → test b) : (∃a∈pairs, test a) ↔ ∃a∈frontier pairs, test a := by
  constructor
  · rintro ⟨a,ha,pass⟩
    obtain ⟨b,hb,le⟩ := dominated ha
    exact ⟨b,hb,larger a b le pass⟩
  · rintro ⟨a,ha,pass⟩
    exact ⟨a,(mem_filter.mp ha).1,pass⟩

/-- Reduction for a fixed pair, preserving its strict order in both coordinates. -/
theorem fixed_pair_iff (pairs : Finset Threshold) (x y : Point) :
    (∃a∈pairs, holds a x y) ↔ ∃a∈frontier pairs, holds a x y :=
  exists_frontier_iff pairs (fun a => holds a x y) (fun _ _ le => holds_mono le)

/-- Existence of an increasing pair from an arbitrary set of opposite points is also preserved. -/
theorem old_pair_iff (pairs : Finset Threshold) (old : Set Point) :
    (∃a∈pairs, ∃x∈old, ∃y∈old, holds a x y) ↔
      ∃a∈frontier pairs, ∃x∈old, ∃y∈old, holds a x y := by
  apply exists_frontier_iff
  rintro a b le ⟨x,hx,y,hy,ok⟩
  exact ⟨x,hx,y,hy,holds_mono le ok⟩

/-- Any chain predicate equivalent to the normalized polygon window factors through the same finite frontier. -/
theorem family_iff {κ : Type*} (family : Finset κ) (first last : κ→Point) {x y : Point} (P : κ→Prop)
    (criterion : ∀ k∈family, P k ↔ InRect (first k) (last k) x ∧ InRect (first k) (last k) y ∧ Increases x y) :
    (∃ k∈family, P k) ↔ ∃ q∈frontier (windows family first last), holds q x y := by
  rw [←fixed_pair_iff]
  constructor
  · rintro ⟨k,hk,ok⟩
    exact ⟨threshold (first k) (last k),mem_image_of_mem _ hk,(criterion k hk).mp ok⟩
  · rintro ⟨q,hq,ok⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    exact ⟨k,hk,(criterion k hk).mpr ok⟩

/-- A passing maximal rectangle is represented by an actual passing chain of the original family. -/
theorem frontier_witness {κ : Type*} (family : Finset κ) (first last : κ→Point) {x y : Point} (P : κ→Prop)
    (criterion : ∀ k∈family, P k ↔ InRect (first k) (last k) x ∧ InRect (first k) (last k) y ∧ Increases x y)
    {q : Threshold} (maximal : q∈frontier (windows family first last)) (ok : holds q x y) :
    ∃ k∈family, threshold (first k) (last k)=q ∧ P k := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_filter.mp maximal).1
  exact ⟨k,hk,rfl,(criterion k hk).mpr ok⟩

#print axioms unique_at_last
#print axioms card_le_last_thresholds
#print axioms card_le_size
#print axioms fixed_pair_iff
#print axioms old_pair_iff
#print axioms family_iff
#print axioms frontier_witness
end E107PolygonWindow
