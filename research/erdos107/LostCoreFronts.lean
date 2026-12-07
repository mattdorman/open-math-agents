import LostCorePentagons
import PentagonCrossingWindows

/-! # Four pentagon windows viewed from an actual lost core

The four named pentagons have positive order throughout the fourteen-sign
family. In a wall losing its last heptagon the four opposite vertices of
each disappearing seven must have pairwise disjoint window memberships.
For thirteen opposite vertices, eleven in one window, twelve in two
windows, or all thirteen in three windows force a stationary mixed seven.
-/
namespace E107LostCoreFronts
open Finset E107RationalWall E107RealWallEdge E107RealWallGeometry
open E107WallInterpolation (place old_turn)
open E107MutationSaturation (Point orient)
open E107ResidualPentagons (front pentagon front_positive front_triple)
open E107ResidualRectangles (InWindow)
open E107OpposedTriples (Positive)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word)
open E107ArbitraryOldCoverage (oldSide)
open E107LostCorePentagons (core labels Stationary EndHits)
open scoped Classical

section Counting
variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- Old labels belonging to at least one of the selected windows. -/
noncomputable def coveredVertices (A : Finset α) (J : Finset κ) (windows : α → Finset κ) :=
  A.filter fun z => ∃j∈J, j∈windows z

/-- A family of unit-capacity windows on a core K covers at most one
member of K per selected window, in addition to the available outsiders. -/
theorem covered_bound (A K : Finset α) (ks : K⊆A) (J : Finset κ) (windows : α → Finset κ)
    (separate : ∀ u∈K, ∀ w∈K, u≠w → ∀ j∈J, j∈windows u → j∈windows w → False) :
    (coveredVertices A J windows).card ≤ A.card-K.card+J.card := by
  classical
  let occupants (j : κ) := K.filter fun z => j∈windows z
  have one j (hj : j∈J) : (occupants j).card≤1 := by
    by_contra! two
    obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp two
    exact separate u (mem_filter.mp hu).1 w (mem_filter.mp hw).1 uw j hj
      (mem_filter.mp hu).2 (mem_filter.mp hw).2
  have cover : coveredVertices A J windows ⊆ (A\K) ∪ J.biUnion occupants := by
    intro z hz
    obtain ⟨inA,j,jm,hit⟩ := mem_filter.mp hz
    by_cases inK : z∈K
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,jm,mem_filter.mpr ⟨inK,hit⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨inA,inK⟩)
  calc
    _ ≤ ((A\K) ∪ J.biUnion occupants).card := card_le_card cover
    _ ≤ (A\K).card+(J.biUnion occupants).card := card_union_le ..
    _ ≤ (A\K).card+∑ j∈J, (occupants j).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ A.card-K.card+J.card := by
      rw [card_sdiff_of_subset ks]
      exact Nat.add_le_add_left (by simpa using sum_le_sum (s:=J) one) _

end Counting

noncomputable section

/-- The four membership bits of an ambient vertex in the front pentagons. -/
def windowMask {m : ℕ} (f : I → Fin m) (x y : Fin m → ℝ) (z : Fin m) : Finset (Fin 4) :=
  univ.filter fun n => InWindow (place x y ∘ f) n (place x y z)

def sevenLabels {m : ℕ} (f : I → Fin m) (n : Fin 4) (u w : Fin m) : Finset (Fin m) :=
  labels (f 0) (f 1) (f (front n).1) (f (front n).2.1) (f (front n).2.2) u w

/-- Convert membership back to the original two crossing predicates that
count the endpoints of each window. -/
theorem mask_iff {m : ℕ} (f : I → Fin m) {b z : Fin m} {x y : Fin m → ℝ} {v : ℝ}
    {word : Word} (fit : Fits (place x y ∘ f) word)
    (across : turn b false (x,y,v) (f 0) (f 1) z<0) (k : Fin 4) :
    k∈windowMask f x y z ↔
      EndHits (turn b false (x,y,v)) (f 0) (f 1) (f (front k).1) (f (front k).2.2) z := by
  let p := place x y
  have low : orient (p (f 0)) (p (f 1)) (p z)<0 := (old_turn b x y v _ _ _).symm ▸ across
  have old : 0<orient (p (f 0)) (p z) (p (f 1)) := by
    rw [show orient (p (f 0)) (p z) (p (f 1))= -orient (p (f 0)) (p (f 1)) (p z) by unfold orient;ring]
    exact neg_pos.mpr low
  let t := front k
  have one : 0<orient (p (f 0)) (p (f 1)) (p (f t.1)) := front_positive fit k 0 1 2 (by decide) (by decide)
  have last : 0<orient (p (f 0)) (p (f 1)) (p (f t.2.2)) := front_positive fit k 0 1 4 (by decide) (by decide)
  simp only [windowMask,mem_filter,mem_univ,true_and]
  rw [E107PentagonCrossingWindows.front_window_iff fit old k]
  simp only [EndHits,E107RealIntervalCoverage.Reaches,old_turn]
  exact and_congr (E107ZeroCrossing.segments_meet_iff one low) (E107ZeroCrossing.segments_meet_iff last low)

section Move
variable {m : ℕ} {x y : Fin m → ℝ} {v : ℝ} {b : Fin m} {f : I ↪ Fin m} {sig : Word}
variable (order : StrictMono x) (ab : f 1 < b) (bc : b < f 0) (rise : y b < v)
    (positive : 0<turn b false (x,y,v) (f 1) b (f 0))
    (single : Single b (x,y,v) {f 1,b,f 0}) (fit : Fits (place x y ∘ f) sig) (off : ∀i,f i≠b)
    {S : Finset (Fin m)} (size : S.card=7) (poly : Polygon b (x,y,v) S)
    (lost : ¬Polygon b (x,height b true (x,y,v),v) S)

include order ab bc rise positive single fit off size poly lost

/-- Two members of the disappearing seven's old four in a common window
give a named stationary seven that shares exactly four labels with it. -/
theorem front_pair (k : Fin 4) {u w : Fin m} (hu : u∈core S (f 1) b (f 0))
    (hw : w∈core S (f 1) b (f 0)) (uw : u≠w)
    (um : k∈windowMask f x y u) (wm : k∈windowMask f x y w) :
    Stationary b x y (sevenLabels f k u w) ∧ sevenLabels f k u w ∩ S = {f 0,f 1,u,w} := by
  have data := E107LostCorePentagons.lost_core order ab bc rise positive single size poly lost
  have below z (hz : z∈core S (f 1) b (f 0)) := (mem_filter.mp (data.2.2.1 hz)).2
  exact E107LostCorePentagons.exact_core_pair order ab bc rise positive single size poly lost
    (front_positive fit k) ⟨off _,off _,off _⟩ hu hw uw
    ((mask_iff f fit (below u hu) k).mp um) ((mask_iff f fit (below w hw) k).mp wm)

/-- Consequently the four old labels of every lost seven have pairwise
disjoint masks if the drawing has no stationary heptagon. -/
theorem core_masks_disjoint
    (absent : ¬∃ H : Finset (Fin m), Stationary b x y H)
    {u w : Fin m} (hu : u∈core S (f 1) b (f 0)) (hw : w∈core S (f 1) b (f 0))
    (uw : u≠w) : Disjoint (windowMask f x y u) (windowMask f x y w) := by
  apply disjoint_left.mpr
  intro k um wm
  exact absent ⟨_,(front_pair order ab bc rise positive single fit off size poly lost k hu hw uw um wm).1⟩

/-- For any choice of k windows, covering more than 9+k of the thirteen
opposite vertices forces a stationary seven from the exact old core. -/
theorem old_cover_forces (J : Finset (Fin 4))
    (population : (oldSide (f 1) b (f 0) (turn b false (x,y,v))).card=13)
    (cover : 9+J.card < (coveredVertices (oldSide (f 1) b (f 0) (turn b false (x,y,v))) J (windowMask f x y)).card) :
    ∃ k ∈ J, ∃ u∈core S (f 1) b (f 0), ∃ w∈core S (f 1) b (f 0), u≠w ∧
      Stationary b x y (sevenLabels f k u w) ∧ sevenLabels f k u w ∩ S = {f 0,f 1,u,w} := by
  classical
  let K := core S (f 1) b (f 0)
  let A := oldSide (f 1) b (f 0) (turn b false (x,y,v))
  obtain ⟨_,four,lower,_,_⟩ := E107LostCorePentagons.lost_core order ab bc rise positive single size poly lost
  by_contra none
  have bound := covered_bound A K lower J (windowMask f x y) (by
    intro u hu w hw uw k km ku kw
    exact none ⟨k,km,u,hu,w,hw,uw,front_pair order ab bc rise positive single fit off
      size poly lost k hu hw uw ku kw⟩)
  rw [show A.card=13 from population,show K.card=4 from four] at bound
  exact (not_lt_of_ge bound) cover

#print axioms covered_bound
#print axioms mask_iff
#print axioms front_pair
#print axioms core_masks_disjoint
#print axioms old_cover_forces

end Move
end
end E107LostCoreFronts
