import SixPointSplit
import MutationGeometry

/-! # A heptagon from three overlapping local decompositions

Take two replacement labels before the swapped pair and two after it.
Three four-vertex windows contain the swap. For each window the cut
certificate forces the turn left after deleting either swapped label.
These are exactly the three consecutive turns of the five remaining
vertices. The two endpoints and all five form a convex heptagon.
-/

namespace E107LocalSwapSurvivor
open E107SixPointSplit E107SignedSplit

private def atIndex (s : Fin 3) (i : Fin 4) : Fin 6 := ⟨s.val+i.val,by omega⟩
/-- Keep either swapped label, together with the four unchanged labels. -/
def kept (firstTwin : Bool) : Fin 5 → Fin 6 := ![0,1,if firstTwin then 2 else 3,4,5]
def swapped : Fin 6 → Fin 6 := ![0,1,3,2,4,5]

def window {F : Type*} (a c : F × F) (p : Fin 6 → F × F) (s : Fin 3) : Role → F × F :=
  ![a,c,p (atIndex s 0),p (atIndex s 1),p (atIndex s 2),p (atIndex s 3)]

private theorem window_ray {F : Type*} (a c : F × F) (p : Fin 6 → F × F) (s : Fin 3) (i : Fin 4) :
    window a c p s (ray i) = p (atIndex s i) := by fin_cases i <;> rfl

private theorem index_rules :
    (∀ s : Fin 3, StrictMono (atIndex s)) ∧ (∀ i : Fin 6, swapped (swapped i) = i) ∧
    (∀ s : Fin 3, StrictMono (fun i => swapped (atIndex s (exchange s.rev i)))) ∧
    (∀ b, StrictMono (kept b) ∧ StrictMono (swapped ∘ kept b)) := by decide +kernel

/-- A seven-vertex witness under three local cut hypotheses. The 24 other
stationary points of a 32-point configuration are not involved in the test. -/
theorem window_turns {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {a c : F × F} {p : Fin 6 → F × F} (split : ∀ s, Separated (window a c p s))
    (height : ∀ i, 0 < area a c (p i)) (first : ∀ i j, i<j → 0 < area a (p i) (p j))
    (second : ∀ i j, i<j → 0 < area c (p (swapped i)) (p (swapped j))) (firstTwin : Bool) :
    let y := p ∘ kept firstTwin
    (0 ≤ area (y 0) (y 1) (y 2)) ∧ (0 ≤ area (y 1) (y 2) (y 3)) ∧ 0 ≤ area (y 2) (y 3) (y 4) := by
  obtain ⟨mono,invol,other,_⟩ := index_rules
  have h (s : Fin 3) (i : Fin 4) : 0 < area (window a c p s 0) (window a c p s 1) (window a c p s (ray i)) := by
    rw [window_ray]; exact height _
  have f (s : Fin 3) (i j : Fin 4) (ij : i < j) :
      0 < area (window a c p s 0) (window a c p s (ray i)) (window a c p s (ray j)) := by
    rw [window_ray,window_ray]; exact first _ _ (mono s ij)
  have g (s : Fin 3) (i j : Fin 4) (ij : i < j) :
      0 < area (window a c p s 1) (window a c p s (ray (exchange s.rev i))) (window a c p s (ray (exchange s.rev j))) := by
    rw [window_ray,window_ray,show window a c p s 1 = c by rfl]
    simpa only [invol] using second _ _ (other s ij)
  cases firstTwin
  · have turn (s : Fin 3) := turn_after_deleting_outer (window a c p s) (split s) s.rev (h s) (f s) (g s)
    exact ⟨turn 0,turn 1,turn 2⟩
  · have turn (s : Fin 3) := turn_after_deleting_inner (window a c p s) (split s) s.rev (h s) (f s) (g s)
    exact ⟨turn 0,turn 1,turn 2⟩

private theorem fill {p : Fin 5 → ℝ × ℝ} {h : ℝ × ℝ}
    (angles : ∀ i j, i<j → 0 < area h (p i) (p j)) {i j k l : Fin 5}
    (ij : i<j) (jk : j<k) (kl : k<l) (one : 0 < area (p i) (p j) (p k))
    (two : 0 < area (p j) (p k) (p l)) :
    0 < area (p i) (p j) (p l) ∧ 0 < area (p i) (p k) (p l) := by
  have a : area h (p j) (p k) * area (p i) (p j) (p l) =
      area h (p j) (p l) * area (p i) (p j) (p k) + area h (p i) (p j) * area (p j) (p k) (p l) := by unfold area; ring
  have b : area h (p j) (p k) * area (p i) (p k) (p l) =
      area h (p k) (p l) * area (p i) (p j) (p k) + area h (p i) (p k) * area (p j) (p k) (p l) := by unfold area; ring
  exact ⟨(mul_pos_iff_of_pos_left (angles _ _ jk)).mp (a.trans_gt (add_pos
      (mul_pos (angles _ _ (jk.trans kl)) one) (mul_pos (angles _ _ ij) two))),
    (mul_pos_iff_of_pos_left (angles _ _ jk)).mp (b.trans_gt (add_pos
      (mul_pos (angles _ _ kl) one) (mul_pos (angles _ _ (ij.trans jk)) two)))⟩

private def LeftTurns {n} (p : Fin n → ℝ × ℝ) : Prop :=
  ∀ i j k, i<j → j<k → 0 < area (p i) (p j) (p k)

private theorem prepend {n} {p : Fin n → ℝ × ℝ} {h : ℝ × ℝ}
    (angles : ∀ i j, i<j → 0<area h (p i) (p j)) (inner : LeftTurns p) : LeftTurns (Fin.cons h p) := by
  intro i j k ij jk
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
    first | exact (Fin.not_lt_zero _ ij).elim | exact (Fin.not_lt_zero _ jk).elim |
      exact angles _ _ jk | exact inner _ _ _ ij jk

/-- The three local windows may have different cut trees and different
leaf orders. Deleting either swapped label from these eight points leaves
a genuine stationary heptagon. -/
theorem local_heptagon {a c : ℝ × ℝ} {p : Fin 6 → ℝ × ℝ}
    (split : ∀ s, Separated (window a c p s)) (height : ∀ i, 0 < area a c (p i))
    (first : ∀ i j, i<j → 0 < area a (p i) (p j))
    (second : ∀ i j, i<j → 0 < area c (p (swapped i)) (p (swapped j)))
    (regular : ∀ i j k, i<j → j<k → area (p i) (p j) (p k)≠0) :
    ∀ firstTwin : Bool, ConvexIndependent ℝ (Fin.cons a (Fin.cons c (p ∘ kept firstTwin))) := by
  intro firstTwin
  let y := p ∘ kept firstTwin
  obtain ⟨one,two,three⟩ := window_turns split height first second firstTwin
  obtain ⟨_,invol,_,ordered⟩ := index_rules
  obtain ⟨inc,other⟩ := ordered firstTwin
  have nz {i j k : Fin 5} (ij : i<j) (jk : j<k) : area (y i) (y j) (y k) ≠ 0 :=
    regular _ _ _ (inc ij) (inc jk)
  have p012 : 0 < area (y 0) (y 1) (y 2) := lt_of_le_of_ne one ((nz (by decide) (by decide))).symm
  have p123 : 0 < area (y 1) (y 2) (y 3) := lt_of_le_of_ne two ((nz (by decide) (by decide))).symm
  have p234 : 0 < area (y 2) (y 3) (y 4) := lt_of_le_of_ne three ((nz (by decide) (by decide))).symm
  have atA (i j) (h : i<j) : 0<area a (y i) (y j) := first _ _ (inc h)
  have atC (i j) (h : i<j) : 0<area c (y i) (y j) := by
    simpa only [Function.comp_apply,invol,y] using second _ _ (other h)
  have ab : (0:Fin 5)<1 := by decide
  have bc : (1:Fin 5)<2 := by decide
  have cd : (2:Fin 5)<3 := by decide
  have de : (3:Fin 5)<4 := by decide
  obtain ⟨p013,p023⟩ := fill atA ab bc cd p012 p123
  obtain ⟨p124,p134⟩ := fill atA bc cd de p123 p234
  obtain ⟨p014,p034⟩ := fill atA ab (bc.trans cd) de p013 p134
  have p024 := (fill atA (ab.trans bc) cd de p023 p234).1
  have turns : LeftTurns y := by
    intro i j k ij jk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | assumption | (exfalso; revert ij jk; decide)
  have extended := prepend atC turns
  let tail : Fin 6 → ℝ × ℝ := Fin.cons c y
  have rays (i j : Fin 6) (h : i<j) : 0 < area a (tail i) (tail j) := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [tail,Fin.cons_zero,Fin.cons_succ,Fin.succ_lt_succ_iff] at * <;>
      first | exact (Fin.not_lt_zero _ h).elim | exact height _ | exact atA _ _ h
  exact E107MutationSaturation.convex_of_order (prepend rays extended)

#print axioms window_turns
#print axioms local_heptagon
end E107LocalSwapSurvivor
