import WindowCriterion
import SkewWallBlocks
import MutationGeometry

/-! # A heptagon with precisely four selected opposite-side observers

Suppose two positive seed triples are seen in increasing order by all
seven observers. The first triple sees the observers in forward order,
and the second sees them in reverse order. Four observers on a cup join
the first triple. Four on a cap join the second in reverse. The exact
(4,4) cups-caps theorem supplies one of the two choices.
-/
namespace E107OpposedTriples
open E107MutationSaturation (Point orient convex_of_order)

def Positive {n : ℕ} (p : Fin n → Point) :=
  ∀ i j k, i < j → j < k → 0 < orient (p i) (p j) (p k)

def sees {m : ℕ} (p : Point) (s : Fin m → Point) :=
  ∀ i j, i < j → 0 < orient p (s i) (s j)

/-- The three seed vertices and four observers in their proposed convex order. -/
def joined (p : Fin 3 → Point) (y : Fin 4 → Point) (i : Fin 7) : Point :=
  Fin.addCases (m:=3) (n:=4) (motive:=fun _ => Point) p y i

/-- Positive within-group turns and both cross-group ray orders give a convex seven. -/
theorem joined_convex (p : Fin 3 → Point) (y : Fin 4 → Point) (seed : Positive p)
    (four : Positive y) (rays : ∀ k, sees (y k) p) (eyes : ∀ i, sees (p i) y) :
    ConvexIndependent ℝ (joined p y) := by
  apply convex_of_order
  intro i j k
  change ∀ (_ : i < j), j < k → _
  induction i using Fin.addCases (m:=3) (n:=4) <;>
    induction j using Fin.addCases (m:=3) (n:=4) <;> induction k using Fin.addCases (m:=3) (n:=4)
  all_goals simp only [joined,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left i j k => exact seed _ _ _ ij jk
  case left.left.right i j k =>
    rw [show orient (p i) (p j) (y k) = orient (y k) (p i) (p j) by unfold orient; ring]
    exact rays _ _ _ ij
  case left.right.right i j k =>
    apply eyes _ _ _
    change 3+j.val < 3+k.val at jk
    exact Nat.lt_of_add_lt_add_left jk
  case right.right.right i j k =>
    apply four _ _ _
    · change 3+i.val < 3+j.val at ij
      exact Nat.lt_of_add_lt_add_left ij
    · change 3+j.val < 3+k.val at jk
      exact Nat.lt_of_add_lt_add_left jk
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk; omega

/-- In angular order, two consecutive positive turns determine all four triples. -/
theorem sequence_four (z : Point) (s : Fin 4 → Point) (angular : sees z s)
    (first : 0 < orient (s 0) (s 1) (s 2)) (last : 0 < orient (s 1) (s 2) (s 3)) :
    Positive s := by
  obtain ⟨abd,acd⟩ := E107WindowCriterion.interpolate_four z (s 0) (s 1) (s 2) (s 3)
    (angular 1 2 (by decide)) (angular 1 3 (by decide)) (angular 0 1 (by decide))
    (angular 2 3 (by decide)) (angular 0 2 (by decide)) first last
  intro i j k ij jk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact first | exact last | exact abd | exact acd | (exfalso; revert ij jk; decide)

private theorem triple {p : Fin 3 → Point} (turn : 0 < orient (p 0) (p 1) (p 2)) : Positive p := by
  intro i j k ij jk
  have i0 : i=0 := by omega
  have j1 : j=1 := by omega
  have k2 : k=2 := by omega
  subst i; subst j; subst k; exact turn

/-- The four selected old vertices and the three given vertices of one
block are the actual seven vertices. -/
theorem three_with_four (p q : Fin 3 → Point) (y : Fin 7 → Point)
    (pt : 0 < orient (p 0) (p 1) (p 2)) (qt : 0 < orient (q 0) (q 1) (q 2))
    (pr : ∀ k, sees (y k) p) (qr : ∀ k, sees (y k) q)
    (front : ∀ i, sees (p i) y) (back : ∀ i, sees (q i) (y ∘ Fin.rev))
    (regular : ∀ i j k, i<j → j<k → orient (y i) (y j) (y k) ≠ 0) :
    ∃ f : Fin 4 ↪o Fin 7,
      ConvexIndependent ℝ (joined p (y ∘ f)) ∨
      ConvexIndependent ℝ (joined q ((y ∘ f) ∘ Fin.rev)) := by
  obtain ⟨f,same⟩ := E107SkewWallBlocks.same_shift (fun i j k => 0 < orient (y i) (y j) (y k))
  refine ⟨f,?_⟩
  let s := y ∘ f
  have pos (i : Fin 3) : sees (p i) s := fun _ _ lt => front i _ _ (f.strictMono lt)
  have neg (i : Fin 3) : sees (q i) (s ∘ Fin.rev) := by
    intro a b lt
    have reversed := f.strictMono (Fin.rev_lt_rev.mpr lt)
    have view := back i _ _ (Fin.rev_lt_rev.mpr reversed)
    simpa only [s,Function.comp_apply,Fin.rev_rev] using view
  by_cases first : 0 < orient (s 0) (s 1) (s 2)
  · exact Or.inl (joined_convex _ _ (triple pt)
      (sequence_four _ _ (pos 0) first (same.mp first)) (fun k => pr (f k)) pos)
  · have last := mt same.mpr first
    have a := lt_of_le_of_ne (le_of_not_gt first)
      (regular _ _ _ (f.strictMono (by decide : (0 : Fin 4)<1)) (f.strictMono (by decide : (1 : Fin 4)<2)))
    have b := lt_of_le_of_ne (le_of_not_gt last)
      (regular _ _ _ (f.strictMono (by decide : (1 : Fin 4)<2)) (f.strictMono (by decide : (2 : Fin 4)<3)))
    have swap (i j k : Fin 4) : orient (s k) (s j) (s i) = -orient (s i) (s j) (s k) := by unfold orient; ring
    have rst : 0 < orient (s 3) (s 2) (s 1) := (swap 1 2 3) ▸ neg_pos.mpr b
    have endt : 0 < orient (s 2) (s 1) (s 0) := (swap 0 1 2) ▸ neg_pos.mpr a
    exact Or.inr (joined_convex _ _ (triple qt) (sequence_four _ _ (neg 0) rst endt)
      (fun k => qr (f k.rev)) neg)

#print axioms joined_convex
#print axioms sequence_four
#print axioms three_with_four
end E107OpposedTriples
