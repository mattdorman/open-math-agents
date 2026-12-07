import CrossingWindowGeometry
import WindowIncidenceBound

/-! # Window masks for the actual crossing incidence table

Membership is specified pointwise, so the same result applies to the
crossing predicate in a wall drawing and to ordinary open segments. -/

namespace E107CrossingWindowGeometry
open Finset
open E107WindowIncidence (window mem_window)
open E107MutationSaturation (Point orient)
open E107RationalWall (turn)
open E107RealIntervalCoverage (Reaches)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)

/-- Read a column of directed wall turns directly as one of the finite windows. -/
theorem turn_window {m : ℕ} {a b c z : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    (P : Fin 17 → Fin m) (M : Finset (Fin 17))
    (member : ∀ i, i∈M ↔ Reaches (turn b false (x,y,v)) c a (P i) z)
    (up : ∀ i, 0<turn b false (x,y,v) c a (P i)) (low : turn b false (x,y,v) c a z<0)
    (nearOrder : ∀ i j, i<j → 0<turn b false (x,y,v) c (P i) (P j))
    (farOrder : ∀ i j, swapRank i < swapRank j → 0<turn b false (x,y,v) a (P i) (P j)) :
    ∃ l r, M=window l r := by
  obtain ⟨l,r,cut⟩ := turn_thresholds P swapRank up low nearOrder farOrder
  exact ⟨l,r,by ext i;exact ((member i).trans (cut i)).trans mem_window.symm⟩

/-- All physical crossing columns of the fourteen-sign family lie in the
same enumerated class, including observers for which there are no hits. -/
theorem fit_window {p : I → Point} {s : Word} (fit : Fits p s) (z : Point)
    (old : orient (p 0) (p 1) z<0) (M : Finset (Fin 17))
    (member : ∀i, i∈M ↔ ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p (label i)) z)) :
    ∃ l r, M=window l r := by
  obtain ⟨l,r,cut⟩ := fit_thresholds fit z old
  exact ⟨l,r,by ext i;exact ((member i).trans (cut i)).trans mem_window.symm⟩

#print axioms turn_window
#print axioms fit_window
end E107CrossingWindowGeometry
