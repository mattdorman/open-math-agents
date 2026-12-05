import WindowCriterion

/-! # All failed flank windows are a rectangle of negative central turns

The two endpoints see the rays in the same angular order except at
`u,v`. An earlier label is eligible if it finishes a left turn with an
earlier predecessor and `v`. A later label is eligible if it starts a
left turn with `v` and a later successor. For every eligible earlier and
later label, the turn through `u` must be negative precisely when every
choice of two flanking labels on each side fails a window.
-/
namespace E107FailedWindow
open E107SixPointSplit E107SignedSplit E107WindowCriterion E107LocalSwapSurvivor

abbrev Point := ℝ × ℝ

structure AngularOrders {n : ℕ} (a c : Point) (p : Fin n → Point) (u v : Fin n) : Prop where
  height : ∀ i, 0 < area a c (p i)
  first : ∀ i j, i < j → 0 < area a (p i) (p j)
  second : ∀ i j, i < j → (i ≠ u ∨ j ≠ v) → 0 < area c (p i) (p j)
  flip : 0 < area c (p v) (p u)
  regular : ∀ i j k, i < j → j < k → area (p i) (p j) (p k) ≠ 0

private def indices {n} (l k u v r t : Fin n) : Fin 6 → Fin n := ![l,k,u,v,r,t]

/-- The three tests on a particular four-flank choice. -/
def AllPass {n} (a c : Point) (p : Fin n → Point) (l k u v r t : Fin n) : Prop :=
  ∀ s : Fin 3, Separated (window a c (p ∘ indices l k u v r t) s)

private def index (s : Fin 3) (i : Fin 4) : Fin 6 := ⟨s.val+i.val,by omega⟩

private theorem at_ray (a c : Point) (p : Fin 6 → Point) (s : Fin 3) (i : Fin 4) :
    window a c p s (ray i) = p (index s i) := by fin_cases i <;> rfl

private theorem numeric :
    (∀ s : Fin 3, StrictMono (index s)) ∧
    (∀ i j : Fin 6, i < j → (swapped i < swapped j ∧ (swapped i ≠ 2 ∨ swapped j ≠ 3)) ∨
                                  (swapped i = 3 ∧ swapped j = 2)) ∧
    (∀ s : Fin 3, StrictMono (fun i => swapped (index s (exchange s.rev i)))) ∧
    (∀ i : Fin 6, swapped (swapped i) = i) := by decide +kernel

private theorem embedded {n} {l k u v r t : Fin n} (lk : l < k) (ku : k < u)
    (uv : u < v) (vr : v < r) (rt : r < t) : StrictMono (indices l k u v r t) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> first | exact lk | exact ku | exact uv | exact vr | exact rt

private theorem local_frame {a c : Point} {p : Fin 6 → Point}
    (height : ∀ i, 0 < area a c (p i))
    (first : ∀ i j, i < j → 0 < area a (p i) (p j))
    (second : ∀ i j, i < j → 0 < area c (p (swapped i)) (p (swapped j))) (s : Fin 3) :
    Frame (window a c p s) s.rev := by
  constructor
  · intro i; rw [at_ray]; exact height _
  · intro i j ij; rw [at_ray,at_ray]; exact first _ _ (numeric.1 s ij)
  · intro i j ij; rw [at_ray,at_ray,show window a c p s 1 = c by rfl]
    have order := numeric.2.2.1 s ij
    simpa only [numeric.2.2.2] using second _ _ order

/-- The test on the left uses the second swapped point, the central test
uses the first, and the test on the right again uses the second. -/
theorem all_pass_iff {n} {a c : Point} {p : Fin n → Point} {l k u v r t : Fin n}
    (orders : AngularOrders a c p u v) (lk : l < k) (ku : k < u)
    (uv : u < v) (vr : v < r) (rt : r < t) :
    AllPass a c p l k u v r t ↔
      0 < area (p l) (p k) (p v) ∧ 0 < area (p k) (p u) (p r) ∧ 0 < area (p v) (p r) (p t) := by
  let f := indices l k u v r t
  have inc : StrictMono f := embedded lk ku uv vr rt
  have snd (i j : Fin 6) (ij : i < j) : 0 < area c (p (f (swapped i))) (p (f (swapped j))) := by
    rcases numeric.2.1 i j ij with ⟨up,ne⟩ | ⟨up,down⟩
    · apply orders.second _ _ (inc up)
      rcases ne with left | right
      · exact Or.inl (inc.injective.ne left)
      · exact Or.inr (inc.injective.ne right)
    · rw [up,down]; exact orders.flip
  have frame (s : Fin 3) := local_frame (p:=p ∘ f) (fun i => orders.height _)
    (fun i j ij => orders.first _ _ (inc ij)) snd s
  have left := cut_iff (frame 0) (orders.regular _ _ _ lk (ku.trans uv))
  have mid := cut_iff (frame 1) (orders.regular _ _ _ ku (uv.trans vr))
  have right := cut_iff (frame 2) (orders.regular _ _ _ vr rt)
  constructor
  · intro pass
    exact ⟨left.mp (pass 0),mid.mp (pass 1),right.mp (pass 2)⟩
  · rintro ⟨one,two,three⟩ s
    fin_cases s <;> first | exact left.mpr one | exact mid.mpr two | exact right.mpr three

def LeftReady {n} (p : Fin n → Point) (u v k : Fin n) : Prop :=
  k < u ∧ ∃ l, l < k ∧ 0 < area (p l) (p k) (p v)

def RightReady {n} (p : Fin n → Point) (v r : Fin n) : Prop :=
  v < r ∧ ∃ t, r < t ∧ 0 < area (p v) (p r) (p t)

/-- This equivalence covers any size of prefix and suffix, including every
interior position of the swap on the seventeen-point side. -/
theorem failed_rectangle {n} {a c : Point} {p : Fin n → Point} {u v : Fin n}
    (orders : AngularOrders a c p u v) (uv : u < v) :
    (∀ l k r t, l < k → k < u → v < r → r < t → ¬AllPass a c p l k u v r t) ↔
    ∀ k r, LeftReady p u v k → RightReady p v r → area (p k) (p u) (p r) < 0 := by
  constructor
  · rintro failed k r ⟨ku,l,lk,left⟩ ⟨vr,t,rt,right⟩
    apply lt_of_le_of_ne _ (orders.regular _ _ _ ku (uv.trans vr))
    apply le_of_not_gt
    exact fun mid => failed l k r t lk ku vr rt ((all_pass_iff orders lk ku uv vr rt).mpr ⟨left,mid,right⟩)
  · rintro negative l k r t lk ku vr rt pass
    obtain ⟨left,mid,right⟩ := (all_pass_iff orders lk ku uv vr rt).mp pass
    exact (negative k r ⟨ku,l,lk,left⟩ ⟨vr,t,rt,right⟩).not_gt mid

#print axioms all_pass_iff
#print axioms failed_rectangle
end E107FailedWindow
