import MissedWallFlank
import FlankedWallChain
import CrossWallChains

/-! # The unexpected vertex on the old side of a reversed family

The first replacement interval contains all the others. If its point extends
the old hexagon we have a stationary heptagon immediately. Otherwise an old
vertex misses that interval and lies on one flank of the whole family. A
five-cup and a five-cap together suffice, whichever flank occurs.
-/

namespace E107NestedWallCompletion
open Finset SignType E107AdjacentHull E107EdgeChainChart
open E107ChainForcing (Angular StrictCap)

private theorem anchored_five {M : Finset Point} {u v : Point} {p : Fin 5 → Point}
    (um : u ∈ M) (vm : v ∈ M) (pm : ∀ i, p i ∈ M) (above : ∀ i, 0 < area u v (p i))
    (first : Angular u p) (last : Angular v p) (cup : Turns p) :
    ∃ H ⊆ M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  have ne : u≠v := by rintro rfl; have := above 0; simp [area] at this
  have sub : points p ⊆ M := by
    intro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact pm i
  exact ⟨_,insert_subset um (insert_subset vm sub),card_with_edge ne above first,
    (polygon_iff_turns above first last).mpr cup⟩

/-- This exclusion needs only the two indicated five-chains and the old
supported hexagon. It applies at any ambient size and in any realization. -/
theorem survivor_of_five_chains {m} {M U : Finset Point} {a c : Point} {p : Fin (m+1) → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a≠c) (um : U ⊆ M) (pm : ∀ i, p i ∈ M)
    (oldSize : U.card=4) (below : ∀ z ∈ U, area a c z < 0)
    (oldHex : E107AdjacentHull.Poly (insert a (insert c U)))
    (newSide : ∀ i, 0 < area a c (p i)) (forward : Angular a p)
    (back : ∀ i j, i<j → 0 < area c (p j) (p i))
    (up : ∃ f : Fin 5 ↪o Fin (m+1), Turns (p ∘ f))
    (down : ∃ f : Fin 5 ↪o Fin (m+1), StrictCap (p ∘ f)) :
    ∃ H ⊆ M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  by_cases all : ∀ z ∈ U, 0 ≤ four a c z (p 0)
  · have au : a ∉ U := by intro h; have := below _ h; simp [area] at this
    have cu : c ∉ U := by intro h; have := below _ h; simp [area,mul_comm] at this
    have wu : p 0 ∉ U := fun h => (newSide 0).not_gt (below _ h)
    have wa : p 0 ≠ a := by intro e; have := newSide 0; simp [e,area] at this
    have wc : p 0 ≠ c := by intro e; have := newSide 0; simp [e,area,mul_comm] at this
    have hex := E107AcrossEdge.extend_across_edge gp am cm (pm 0) um ac wa wc au cu wu oldHex
      (fun z hz => mul_neg_of_pos_of_neg (newSide 0) (below _ hz))
      (fun z hz => (quad_swap34 a c z (p 0)).symm ▸ all z hz)
    refine ⟨_,insert_subset (pm 0) (insert_subset am (insert_subset cm um)),?_,hex⟩
    rw [card_insert_of_notMem (by simp [wa,wc,wu]),card_insert_of_notMem (by simp [ac,au]),
      card_insert_of_notMem cu,oldSize]
  · push Not at all
    obtain ⟨z,hz,bad⟩ := all
    rcases E107MissedWallFlank.missed_outermost (newSide 0) newSide (below z hz) forward back bad with
      ⟨above,az,aa⟩ | ⟨above,cc,zz⟩
    · obtain ⟨f,cup⟩ := up
      exact anchored_five (um hz) am (fun i => pm (f i)) (fun i => above (f i))
        (fun i j h => az _ _ (f.strictMono h)) (fun i j h => aa _ _ (f.strictMono h)) cup
    · obtain ⟨f,cap⟩ := down
      let q := fun i : Fin 5 => p (f i.rev)
      have rev {i j : Fin 5} (h : i<j) : f j.rev < f i.rev := f.strictMono (Fin.rev_lt_rev.mpr h)
      apply anchored_five (p:=q) cm (um hz) (fun i => pm (f i.rev)) (fun i => above (f i.rev))
        (fun _ _ h => cc _ _ (rev h)) (fun _ _ h => zz _ _ (rev h))
      intro i j k ij jk
      have neg := cap k.rev j.rev i.rev (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
      change 0 ≤ area (q i) (q j) (q k)
      rw [show area (q i) (q j) (q k) = -area (q k) (q j) (q i) by unfold area; ring]
      exact (neg_pos.mpr neg).le

/-- The rational instance of Schroeder's Theorem 5.2 (2026 preprint).
The published finite checks use native evaluation. The external mixed bound
is an explicit argument of the following implication. -/
def Mixed26 : Prop := ∀ z : Fin 26 → Point, StrictMono (fun i => (z i).1) → GP (points z) →
  (∃ f : Fin 5 ↪o Fin 26, StrictCap (z ∘ f)) ∨
  (∃ f : Fin 6 ↪o Fin 26, Turns (z ∘ f)) ∨
    ∃ f : Fin 7 ↪o Fin 26, E107AdjacentHull.Poly (points (z ∘ f))

private theorem cap_or_stationary (bound : Mixed26) {M : Finset Point} {d e : Point} {p : Fin 26 → Point}
    (gp : GP M) (dm : d ∈ M) (pm : ∀ i, p i ∈ M) (height : ∀ i, 0 < area d e (p i)) (ang : Angular d p) :
    (∃ f : Fin 5 ↪o Fin 26, StrictCap (p ∘ f)) ∨ ∃ H ⊆ M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  let z := chart d e (p 0) ∘ p
  have inside : points p ⊆ M := by
    intro u hu; obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact pm i
  have general : GP (points p) := fun u hu v hv w hw => gp _ (inside hu) _ (inside hv) _ (inside hw)
  obtain ⟨order,regular⟩ := E107WallEdgeChart.chart_regular (height 0) height ang general
  have sign_eq (i j k) : sign (area (z i) (z j) (z k)) = sign (area (p i) (p j) (p k)) :=
    E107WallEdgeChart.chart_sign (height 0) (height i) (height j) (height k)
  have subset {k} (f : Fin k ↪o Fin 26) : points (p ∘ f) ⊆ M := (E107SkewWallBlocks.subpoints p f).trans inside
  rcases bound z order regular with ⟨f,cap⟩ | ⟨f,cup⟩ | ⟨f,seven⟩
  · exact Or.inl ⟨f,fun i j k ij jk => sign_eq_neg_one_iff.mp ((sign_eq (f i) (f j) (f k)).symm.trans
      (sign_neg (cap i j k ij jk)))⟩
  · have steps (i : Fin 4) : 0 ≤ E107ChainForcing.turn (p ∘ f) i := by
      let u := i.castSucc.castSucc
      let v := i.succ.castSucc
      let w := i.succ.succ
      have uv : u<v := show i.val < i.val+1 by omega
      have vw : v<w := show i.val+1 < i.val+1+1 by omega
      exact sign_nonneg_iff.mp ((sign_eq (f u) (f v) (f w)) ▸ sign_nonneg_iff.mpr (cup u v w uv vw))
    obtain ⟨size,poly⟩ := E107ChainForcing.rooted_cup (fun i j h => ang (f i) (f j) (f.strictMono h)) steps
    exact Or.inr ⟨_,insert_subset dm (subset f),size,poly⟩
  · exact Or.inr ⟨_,subset f,E107ChainForcing.size_of_angular (fun i j h => ang _ _ (f.strictMono h)),
      (E107WallEdgeChart.chart_polygon_iff (height 0) (fun i => height (f i))).mp seven⟩

/-- With a fully reversed 26-point side, the mixed 26-point theorem rules
out a critical completion. Apply it at each endpoint: either a stationary
heptagon is already present or the two needed five-chains both exist. -/
theorem twenty_six_of_mixed_bound (bound : Mixed26) {M U : Finset Point} {a c : Point} {p : Fin 26 → Point}
    (gp : GP M) (am : a ∈ M) (cm : c ∈ M) (ac : a≠c) (um : U ⊆ M) (pm : ∀ i, p i ∈ M)
    (oldSize : U.card=4) (below : ∀ z ∈ U, area a c z < 0)
    (oldHex : E107AdjacentHull.Poly (insert a (insert c U)))
    (height : ∀ i, 0 < area a c (p i)) (forward : Angular a p)
    (back : ∀ i j, i<j → 0 < area c (p j) (p i)) :
    ∃ H ⊆ M, H.card=7 ∧ E107AdjacentHull.Poly H := by
  rcases cap_or_stationary bound gp am pm height forward with down | survives
  · let q := fun i : Fin 26 => p i.rev
    let e : Point := (2*c.1-a.1,2*c.2-a.2)
    have hh (i : Fin 26) : 0 < area c e (q i) := by
      rw [show area c e (q i) = area a c (p i.rev) by unfold e q area; ring]
      exact height i.rev
    rcases cap_or_stationary bound gp cm (fun i => pm i.rev) hh
      (fun _ _ h => back _ _ (Fin.rev_lt_rev.mpr h)) with ⟨f,cap⟩ | survives
    · let g : Fin 5 ↪o Fin 26 := OrderEmbedding.ofStrictMono (fun i : Fin 5 => (f i.rev).rev)
        (fun _ _ h => Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr h)))
      apply survivor_of_five_chains gp am cm ac um pm oldSize below oldHex height forward back _ down
      refine ⟨g,?_⟩
      intro i j k ij jk
      have neg := cap k.rev j.rev i.rev (Fin.rev_lt_rev.mpr jk) (Fin.rev_lt_rev.mpr ij)
      change 0 ≤ area (q (f i.rev)) (q (f j.rev)) (q (f k.rev))
      rw [show area (q (f i.rev)) (q (f j.rev)) (q (f k.rev)) =
          -area (q (f k.rev)) (q (f j.rev)) (q (f i.rev)) by unfold area; ring]
      exact (neg_pos.mpr neg).le
    · exact survives
  · exact survives

#print axioms survivor_of_five_chains
#print axioms twenty_six_of_mixed_bound
end E107NestedWallCompletion
