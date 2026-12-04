import Mathlib

/-! # Simultaneous rational realization on both sides of a vertical wall

The two drawings share every abscissa and differ in just one ordinate.
Approximate the shared parameters once. Strict comparisons at both endpoints
hold throughout a common open neighborhood of those parameters.
-/

namespace E107RationalWall

open Filter Topology

abbrev Parameters (n : ℕ) (F : Type*) := (Fin n → F) × (Fin n → F) × F

/-- The last parameter is the new ordinate of b. -/
def height {n F} (b : Fin n) (moved : Bool) (p : Parameters n F) (i : Fin n) : F :=
  if moved = true ∧ i = b then p.2.2 else p.2.1 i

def turn {n F} [Ring F] (b : Fin n) (moved : Bool) (p : Parameters n F) (i j k : Fin n) : F :=
  (p.1 j - p.1 i) * (height b moved p k - height b moved p i) -
    (height b moved p j - height b moved p i) * (p.1 k - p.1 i)

private theorem continuous_turn {n} (b : Fin n) (moved : Bool) (i j k : Fin n) :
    Continuous (fun p : Parameters n ℝ => turn b moved p i j k) := by
  have ordinates (l : Fin n) : Continuous (fun p : Parameters n ℝ => height b moved p l) := by
    unfold height
    split <;> fun_prop
  unfold turn
  fun_prop (disch := assumption)

private def lift {n} (p : Parameters n ℚ) : Parameters n ℝ :=
  (fun i => (p.1 i : ℝ), fun i => (p.2.1 i : ℝ), (p.2.2 : ℝ))

private theorem cast_turn {n} (b : Fin n) (moved : Bool) (p : Parameters n ℚ) (i j k : Fin n) :
    turn b moved (lift p) i j k = ((turn b moved p i j k : ℚ) : ℝ) := by
  have level (l : Fin n) : height b moved (lift p) l = ((height b moved p l : ℚ) : ℝ) := by
    by_cases h : moved = true ∧ l = b <;> simp [height,h,lift]
  simp only [turn,level]
  simp [lift]

/-- Every pair of real general-position drawings of this form has a pair
of rational drawings with the same two orientation patterns. The two new
drawings still share all abscissae and every ordinate except the one at b.
The conclusion preserves every nonzero turn even for nongeneric inputs. -/
theorem rational_vertical_wall_near {n} (b : Fin n) (x y : Fin n → ℝ) (v : ℝ)
    (order : StrictMono x) (rise : y b < v) (U : Set (Parameters n ℝ)) (near : U ∈ 𝓝 (x,y,v)) :
    ∃ (X Y : Fin n → ℚ) (V : ℚ), ((fun i => (X i : ℝ)), (fun i => (Y i : ℝ)), (V : ℝ)) ∈ U ∧ StrictMono X ∧ Y b < V ∧
      ∀ moved i j k, turn b moved (x,y,v) i j k ≠ 0 →
        0 < turn b moved (x,y,v) i j k * ((turn b moved (X,Y,V) i j k : ℚ) : ℝ) := by
  let p : Parameters n ℝ := (x,y,v)
  have vec : DenseRange (fun X : Fin n → ℚ => fun i => (X i : ℝ)) :=
    DenseRange.piMap (fun _ : Fin n => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)))
  have dense : DenseRange (lift (n := n)) := vec.prodMap (vec.prodMap Rat.denseRange_cast)
  have sameOrder : ∀ᶠ q in 𝓝 p, ∀ i j : Fin n, i < j → q.1 i < q.1 j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i < j
    · have coord (s : Fin n) : Continuous (fun q : Parameters n ℝ => q.1 s) := by fun_prop
      exact ((coord i).continuousAt.eventually_lt (coord j).continuousAt (order h)).mono
        (fun _ hq _ => hq)
    · exact Eventually.of_forall (fun _ ij => (h ij).elim)
  have sameRise : ∀ᶠ q in 𝓝 p, q.2.1 b < q.2.2 :=
    (show Continuous (fun q : Parameters n ℝ => q.2.1 b) by fun_prop).continuousAt.eventually_lt
      (show Continuous (fun q : Parameters n ℝ => q.2.2) by fun_prop).continuousAt rise
  have signs : ∀ᶠ q in 𝓝 p, ∀ moved i j k, turn b moved p i j k ≠ 0 →
      0 < turn b moved p i j k * turn b moved q i j k := by
    apply eventually_all.mpr
    intro moved
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases h : turn b moved p i j k = 0
    · exact Eventually.of_forall (fun _ ne => (ne h).elim)
    · have positive := mul_self_pos.mpr h
      have event := continuousAt_const.eventually_lt
        (continuous_const.mul (continuous_turn b moved i j k)).continuousAt positive
      exact event.mono (fun _ hq _ => hq)
  obtain ⟨q, hU, hord, hgt, hsign⟩ := dense.mem_nhds ((show ∀ᶠ q in 𝓝 p, q ∈ U from near).and (sameOrder.and (sameRise.and signs)))
  refine ⟨q.1, q.2.1, q.2.2, hU, ?_, ?_, ?_⟩
  · intro i j hij
    exact Rat.cast_lt.mp (show (q.1 i : ℝ) < (q.1 j : ℝ) from hord i j hij)
  · exact Rat.cast_lt.mp (show (q.2.1 b : ℝ) < (q.2.2 : ℝ) from hgt)
  · intro moved i j k ne
    exact (cast_turn b moved q i j k) ▸ hsign moved i j k ne

/-- The two endpoints have a simultaneous rational realization. -/
theorem rational_vertical_wall {n} (b : Fin n) (x y : Fin n → ℝ) (v : ℝ)
    (order : StrictMono x) (rise : y b < v) :
    ∃ (X Y : Fin n → ℚ) (V : ℚ), StrictMono X ∧ Y b < V ∧
      ∀ moved i j k, turn b moved (x,y,v) i j k ≠ 0 →
        0 < turn b moved (x,y,v) i j k * ((turn b moved (X,Y,V) i j k : ℚ) : ℝ) := by
  obtain ⟨X,Y,V,_,mon,h,signs⟩ := rational_vertical_wall_near b x y v order rise Set.univ Filter.univ_mem
  exact ⟨X,Y,V,mon,h,signs⟩

#print axioms rational_vertical_wall_near
#print axioms rational_vertical_wall
end E107RationalWall
