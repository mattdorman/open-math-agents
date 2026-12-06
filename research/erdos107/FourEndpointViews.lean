import FiveObserverFrames

/-! # Four endpoint views for mixed chains

Two finite nonempty chains have common angular orders from all vertices
of the opposite chain exactly when both end vertices of each chain see
the other chain in order. Thus a seed cup can be tested against a
different old permutation at each candidate endpoint pair.
-/
namespace E107FourEndpointViews
open E107MutationSaturation (Point orient convex_of_order)
open E107OpposedTriples

private theorem cycle (p q r : Point) : orient p q r=orient r p q := by unfold orient;ring

/-- A directed secant through the angular observer has constant strict
side between two rays on which it has that side. -/
private theorem spreads {n} {eye v : Point} {s : Fin (n+1) → Point}
    (angles : sees eye s) (first : 0<orient eye v (s 0))
    (last : 0<orient eye v (s (Fin.last n))) (j : Fin (n+1)) :
    0<orient eye v (s j) := by
  rcases (Fin.zero_le j).eq_or_lt with e|a
  · simpa only [←e] using first
  rcases (Fin.le_last j).eq_or_lt with e|b
  · simpa only [e] using last
  have eq : orient eye (s 0) (s (Fin.last n))*orient eye v (s j)=
      orient eye (s j) (s (Fin.last n))*orient eye v (s 0)+
      orient eye (s 0) (s j)*orient eye v (s (Fin.last n)) := by unfold orient;ring
  exact (mul_pos_iff_of_pos_left (angles _ _ (a.trans b))).mp
    (eq.trans_gt (add_pos (mul_pos (angles _ _ b) first) (mul_pos (angles _ _ a) last)))

private theorem from_ends {n m} (s : Fin (n+1) → Point) (y : Fin (m+1) → Point)
    (firstY : sees (y 0) s) (lastY : sees (y (Fin.last m)) s)
    (firstS : sees (s 0) y) (lastS : sees (s (Fin.last n)) y) (i : Fin (n+1)) :
    sees (s i) y := by
  rcases (Fin.zero_le i).eq_or_lt with e|a
  · simpa only [←e] using firstS
  rcases (Fin.le_last i).eq_or_lt with e|b
  · simpa only [e] using lastS
  intro j k jk
  have before (t : Fin (m+1)) : 0<orient (y t) (s 0) (s i) := by
    rw [←cycle (s 0) (s i) (y t)]
    apply spreads firstS _ _ t
    · rw [cycle];exact firstY _ _ a
    · rw [cycle];exact lastY _ _ a
  have after (t : Fin (m+1)) : 0<orient (y t) (s i) (s (Fin.last n)) := by
    rw [cycle]
    let v := ((s (Fin.last n)).1 + (s (Fin.last n)).1 - (s i).1,
              (s (Fin.last n)).2 + (s (Fin.last n)).2 - (s i).2)
    have eq (r : Point) : orient (s (Fin.last n)) v r=orient (s (Fin.last n)) r (s i) := by
      dsimp [v,orient];ring
    rw [←eq]
    exact spreads lastS ((eq _).symm ▸ (cycle (y 0) (s i) (s (Fin.last n))) ▸ firstY _ _ b)
      ((eq _).symm ▸ (cycle (y (Fin.last m)) (s i) (s (Fin.last n))) ▸ lastY _ _ b) t
  have outer : 0 < orient (y j) (s 0) (s (Fin.last n)) := by
    rw [←cycle (s 0) (s (Fin.last n)) (y j)]
    exact spreads firstS ((cycle ..).symm ▸ firstY _ _ (a.trans b))
      ((cycle ..).symm ▸ lastY _ _ (a.trans b)) j
  have eq : orient (y j) (s 0) (s (Fin.last n))*orient (s i) (y j) (y k) =
      orient (y j) (s i) (s (Fin.last n))*orient (s 0) (y j) (y k) +
      orient (y j) (s 0) (s i)*orient (s (Fin.last n)) (y j) (y k) := by unfold orient;ring
  exact (mul_pos_iff_of_pos_left outer).mp (eq.trans_gt
    (add_pos (mul_pos (after j) (firstS j k jk)) (mul_pos (before j) (lastS j k jk))))

/-- In a common seed order, the seeds seeing any *particular*
ordering of a selected observer set form an interval. Each observer
subset and each ordering may have different endpoints. -/
theorem interval_of_views {n m} (s : Fin n → Point) (y : Fin m → Point)
    (rays : ∀ i,sees (y i) s) {i j k : Fin n} (ij : i<j) (jk : j<k)
    (left : sees (s i) y) (right : sees (s k) y) : sees (s j) y := by
  intro a b ab
  have id : orient (y a) (s i) (s k)*orient (s j) (y a) (y b) =
      orient (y a) (s j) (s k)*orient (s i) (y a) (y b) +
      orient (y a) (s i) (s j)*orient (s k) (y a) (y b) := by unfold orient;ring
  exact (mul_pos_iff_of_pos_left (rays a i k (ij.trans jk))).mp (id.trans_gt
    (add_pos (mul_pos (rays a j k jk) (left a b ab)) (mul_pos (rays a i j ij) (right a b ab))))

/-- The longest-chain computation needs only the last two vertices and
the next positive turn in a fixed angular order. -/
theorem cup_of_steps {n : ℕ} {s : Fin n → Point} {z : Point} (angular : sees z s)
    (steps : ∀i j k : Fin n, j.val=i.val+1 → k.val=j.val+1 → 0<orient (s i) (s j) (s k)) :
    Positive s := by
  have path : E107StationaryChains.Consecutive (E107StationaryChains.word s) true id :=
    fun i j k ij jk => decide_eq_true (steps i j k ij jk)
  have all := E107StationaryChains.all_turns (E107FiveObserverFrames.angular_packet angular)
    strictMono_id path
  exact fun i j k ij jk => of_decide_eq_true (all i j k ij jk)

/-- Neither group needs a common ray order on the vertices outside the
chosen two chains. Only the two ends of each selected chain need checking. -/
theorem four_views {n m} (s : Fin (n+1) → Point) (y : Fin (m+1) → Point) :
    ((∀ j, sees (y j) s) ∧ ∀ i, sees (s i) y) ↔
      sees (y 0) s ∧ sees (y (Fin.last m)) s ∧ sees (s 0) y ∧ sees (s (Fin.last n)) y := by
  constructor
  · rintro ⟨a,b⟩;exact ⟨a _,a _,b _,b _⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨from_ends y s c d a b,from_ends s y a b c d⟩

def join {n m} (s : Fin n → Point) (y : Fin m → Point) (i : Fin (n+m)) : Point :=
  Fin.addCases (m:=n) (n:=m) (motive:=fun _=>Point) s y i

private theorem join_positive {n m} (s : Fin n → Point) (y : Fin m → Point) (sp : Positive s)
    (yp : Positive y) (rays : ∀ j, sees (y j) s) (eyes : ∀ i, sees (s i) y) : Positive (join s y) := by
  intro i j k
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> induction k using Fin.addCases
  all_goals simp only [join,Fin.addCases_left,Fin.addCases_right]
  all_goals intro ij jk
  case left.left.left i j k => exact sp _ _ _ ij jk
  case left.left.right i j k => exact (cycle ..).trans_gt (rays k i j ij)
  case left.right.right i j k =>
    exact eyes _ _ _ (Nat.lt_of_add_lt_add_left (show n+j.val<n+k.val from jk))
  case right.right.right i j k =>
    exact yp _ _ _ (Nat.lt_of_add_lt_add_left (show n+i.val<n+j.val from ij))
      (Nat.lt_of_add_lt_add_left (show n+j.val<n+k.val from jk))
  all_goals simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at ij jk; omega

private theorem independent {k} {a : Fin k → Point} (size : k=7) (pos : Positive a) :
    ConvexIndependent ℝ a := by subst k;exact convex_of_order pos

/-- A seed cup and an old cup totaling seven form an actual convex
seven if the four extreme angular views fit. -/
theorem heptagon_from_ends {n m} {s : Fin (n+1) → Point} {y : Fin (m+1) → Point}
    (size : (n+1)+(m+1)=7) (p : Positive s) (q : Positive y) (a : sees (y 0) s)
    (b : sees (y (Fin.last m)) s) (c : sees (s 0) y) (d : sees (s (Fin.last n)) y) :
    ConvexIndependent ℝ (join s y) := by
  obtain ⟨one,two⟩ := (four_views s y).mpr ⟨a,b,c,d⟩
  exact independent size (join_positive s y p q one two)

#print axioms interval_of_views
#print axioms cup_of_steps
#print axioms four_views
#print axioms heptagon_from_ends
end E107FourEndpointViews
