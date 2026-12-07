import OneCrossingProfiles
import ResidualPentagonChains

/-! # The two endpoint thresholds for the crossing flanks of one old point

Along the near angular order the negative turns form an initial segment.
The positive turns form a final segment in the far order. Their intersection
records exactly which old-to-flank segments cross the open anchor chord. -/

namespace E107CrossingWindowGeometry
open Finset
open E107MutationSaturation (Point orient)
open E107RealIntervalCoverage (Reaches)
open E107OneCrossing (earlier_negative later_positive)

/-- A downward-closed predicate on a finite linear order is cut off
exactly at the number of labels satisfying it. -/
private theorem initial {n : ℕ} (p : Fin n → Prop)
    (down : ∀ {i j}, i ≤ j → p j → p i) :
    ∃ k : Fin (n+1), ∀ i, p i ↔ i.val<k.val := by
  classical
  let s := univ.filter p
  have count : s.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ s
  refine ⟨⟨s.card,Nat.lt_succ_of_le count⟩,?_⟩
  intro i
  constructor
  · intro hi
    have all : Iic i ⊆ s := fun j hj => mem_filter.mpr ⟨mem_univ _,down (mem_Iic.mp hj) hi⟩
    have size := card_le_card all
    rw [Fin.card_Iic] at size
    exact size
  · intro inside
    by_contra absent
    have all : s ⊆ Iio i := by
      intro j member
      by_contra outside
      exact absent (down (le_of_not_gt (fun lt => outside (mem_Iio.mpr lt))) (mem_filter.mp member).2)
    have size := card_le_card all
    rw [Fin.card_Iio] at size
    exact (not_lt_of_ge size) inside

/-- The thresholds exist for any permutation of the endpoint orders.
Both tests in `Reaches` are strict. No general-position hypothesis is
needed for this interval statement. -/
theorem reaches_thresholds {n : ℕ} {a c z : Point} (p : Fin n → Point) (far : Equiv.Perm (Fin n))
    (up : ∀ i, 0<orient a c (p i)) (low : orient a c z<0)
    (nearOrder : ∀ i j, i<j → 0<orient a (p i) (p j))
    (farOrder : ∀ i j, far i<far j → 0<orient c (p i) (p j)) :
    ∃ l r : Fin (n+1), ∀ i, Reaches orient a c (p i) z ↔ i.val<r.val ∧ l.val ≤ (far i).val := by
  obtain ⟨r,near⟩ := initial (fun i => orient a (p i) z<0) (by
    intro i j le hit
    rcases le.eq_or_lt with rfl|lt
    · exact hit
    · exact earlier_negative (up j) (up i) low (nearOrder _ _ lt) hit)
  obtain ⟨l,first⟩ := initial (fun j => ¬0<orient c (p (far.symm j)) z) (by
    intro i j le blocked hit
    rcases le.eq_or_lt with rfl|lt
    · exact blocked hit
    · exact blocked (later_positive (up _) (up _) low (farOrder _ _ (by simpa using lt)) hit))
  refine ⟨l,r,?_⟩
  intro i
  have back := first (far i)
  simp only [Equiv.symm_apply_apply] at back
  have tail : 0<orient c (p i) z ↔ l.val ≤ (far i).val := by
    constructor
    · intro pos
      exact le_of_not_gt (fun before => (back.mpr before) pos)
    · intro cut
      exact Classical.byContradiction (fun no => (not_lt_of_ge cut) (back.mp no))
  exact and_congr (near i) tail

theorem segment_thresholds {n : ℕ} {a c z : Point} (p : Fin n → Point) (far : Equiv.Perm (Fin n))
    (up : ∀ i, 0<orient a c (p i)) (low : orient a c z<0)
    (nearOrder : ∀ i j, i<j → 0<orient a (p i) (p j))
    (farOrder : ∀ i j, far i<far j → 0<orient c (p i) (p j)) :
    ∃ l r : Fin (n+1), ∀ i,
      ¬Disjoint (openSegment ℝ a c) (openSegment ℝ (p i) z) ↔ i.val<r.val ∧ l.val ≤ (far i).val := by
  obtain ⟨l,r,cut⟩ := reaches_thresholds p far up low nearOrder farOrder
  exact ⟨l,r,fun i => (E107ZeroCrossing.segments_meet_iff (up i) low).trans (cut i)⟩

open E107RationalWall (turn)
open E107WallInterpolation (place old_turn)

/-- Real wall version of the mask test in the notation of the crossing budgets.
The anchor edge is directed from c to a, toward the replacement side. -/
theorem turn_thresholds {m n : ℕ} {a b c z : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (P : Fin n → Fin m) (far : Equiv.Perm (Fin n))
    (up : ∀ i, 0<turn b false (x,y,v) c a (P i)) (low : turn b false (x,y,v) c a z<0)
    (nearOrder : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (farOrder : ∀ i j, far i<far j → 0<turn b false (x,y,v) a (P i) (P j)) :
    ∃ l r : Fin (n+1), ∀ i, Reaches (turn b false (x,y,v)) c a (P i) z ↔
      i.val<r.val ∧ l.val ≤ (far i).val := by
  let p := place x y
  obtain ⟨l,r,cut⟩ := reaches_thresholds (p ∘ P) far
    (fun i => (old_turn b x y v c a (P i)) ▸ up i) ((old_turn b x y v c a z) ▸ low)
    (fun i j ij => (old_turn b x y v c (P i) (P j)) ▸ nearOrder i j ij)
    (fun i j ij => (old_turn b x y v a (P i) (P j)) ▸ farOrder i j ij)
  refine ⟨l,r,?_⟩
  intro i
  simpa only [Reaches,old_turn,p,Function.comp_apply] using cut i

open E107SeedFamily (I)
open E107SeedRepair (Fits Word)
open E107ResidualPentagons (above near_order far_order farRank)

/-- Flanks are zero-based inside the seventeen rays, and numbered 2 through 18 in the seed. -/
def label (i : Fin 17) : I := ⟨i.val+2,by omega⟩

def swapRank : Equiv.Perm (Fin 17) := Equiv.swap 2 3

/-- Adding the two anchor labels transports the adjacent swap on the flanks. -/
theorem rank_conversion : ∀ i j : Fin 17,
    swapRank i < swapRank j → farRank (label i) < farRank (label j) := by decide +kernel

/-- The fourteen-sign family supplies the exact two angular orders for
all old observers. This does not require the residual 48-profile test. -/
theorem fit_thresholds {p : I → Point} {s : Word} (fit : Fits p s) (z : Point)
    (old : orient (p 0) (p 1) z<0) :
    ∃ l r : Fin 18, ∀ i : Fin 17,
      ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p (label i)) z) ↔
      i.val<r.val ∧ l.val ≤ (swapRank i).val := by
  apply segment_thresholds (p ∘ label) swapRank (fun i => above fit _ (by dsimp [label];omega)) old
  · intro i j ij
    exact near_order fit _ _ (by dsimp [label];omega) (by dsimp [label];omega) (by change i.val+2 < j.val+2;omega)
  · intro i j ij
    exact far_order fit _ _ (by dsimp [label];omega) (by dsimp [label];omega) (rank_conversion i j ij)

#print axioms reaches_thresholds
#print axioms segment_thresholds
#print axioms turn_thresholds
#print axioms rank_conversion
#print axioms fit_thresholds
end E107CrossingWindowGeometry
