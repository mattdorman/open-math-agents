import MandatoryCapEdges
import OpposedTriples

/-! # A common three-point chain for thirteen free opposite observers

For twelve explicit one-swap seeds, the half-plane of the single visible
edge (15,16), across the anchor line, already forces the ray order (2,14,17).
The side of the swapped pair's line places anchor 1 before that triple or
anchor 0 after it. Both extended chains are positive. If no observer
completes the cap or flank hexagon, all thirteen see the triple and at
least seven see the same anchored four.
-/
namespace E107TwinObserverFrames
open Finset
open E107MutationSaturation (Point orient)
open E107MandatoryCapEdges (Source slot coordinate plane point line turn capCycle flankCycle Regular)
open E107FixedSwapGate (I Form ev unit evidence under ev_neg)
open E107OpposedTriples (Positive sees)

def core : Fin 3 → I := ![2,14,17]

def chain (b : Bool) : Fin 4 → I :=
  if b then ![1,2,14,17] else ![2,14,17,0]

def twinLow (s : Source) : I := Fin.ofNat 19 (slot s + 2)
def twinHigh (s : Source) : I := Fin.ofNat 19 (slot s + 3)

noncomputable def twist (s : Source) (z : Point) : ℝ :=
  orient (point s (twinLow s)) (point s (twinHigh s)) z

def Stationary (s : Source) (z : Point) : Prop :=
  ConvexIndependent ℝ (Fin.snoc (point s ∘ capCycle) z : Fin 7 → Point) ∨
  ConvexIndependent ℝ (Fin.snoc (point s ∘ flankCycle s) z : Fin 7 → Point)

private def basis (s : Source) (side : Option Bool) : Fin 4 → Form :=
  let p := coordinate s
  let twins := line p (twinLow s) (twinHigh s)
  ![(line p 0 1).neg, line p 15 16, match side with
    | none => unit | some true => twins | some false => twins.neg, unit]

private def sideCondition (side : Option Bool) (t : ℝ) : Prop :=
  match side with | none => True | some true => 0<t | some false => t<0

private theorem value (s : Source) (i j : I) (z : Point) :
    ev (line (coordinate s) i j) z = orient (point s i) (point s j) z := by
  unfold ev line point plane orient
  push_cast
  ring

private theorem basis_pos (s : Source) (z : Point) (side : Option Bool)
    (below : orient (point s 0) (point s 1) z < 0)
    (edge : 0 < orient (point s 15) (point s 16) z)
    (sign : sideCondition side (twist s z)) : ∀ i, 0 < ev (basis s side i) z := by
  have one : 0 < ev unit z := by simp [unit,ev]
  have lower : 0 < ev (line (coordinate s) 0 1).neg z := by
    rw [ev_neg,value]; exact neg_pos.mpr below
  have visible : 0 < ev (line (coordinate s) 15 16) z := by rwa [value]
  intro i
  fin_cases i
  · exact lower
  · exact visible
  · cases side with
    | none => exact one
    | some b =>
      cases b
      · change 0 < ev (line (coordinate s) (twinLow s) (twinHigh s)).neg z
        rw [ev_neg,value]; exact neg_pos.mpr sign
      · change 0 < ev (line (coordinate s) (twinLow s) (twinHigh s)) z
        rwa [value]
  · exact one

private theorem rays {n} (s : Source) (z : Point) (side : Option Bool) (c : Fin n → I)
    (good : ∀ i, 0 < ev (basis s side i) z)
    (cert : ∀ i j, i<j → evidence (basis s side) (line (coordinate s) (c i) (c j))) :
    sees z (point s ∘ c) := by
  intro i j ij
  have h := under good (cert i j ij)
  rw [value] at h
  change 0 < orient z (point s (c i)) (point s (c j))
  rw [show orient z (point s (c i)) (point s (c j)) =
    orient (point s (c i)) (point s (c j)) z by unfold orient; ring]
  exact h

/-- One visible edge forces the three common labels in increasing ray order,
including when the observer lies on the twin line. -/
theorem core_seen (s : Source) (z : Point)
    (below : orient (point s 0) (point s 1) z < 0)
    (edge : 0 < orient (point s 15) (point s 16) z) :
    sees z (point s ∘ core) := by
  have cert : ∀ s i j, i<j → evidence (basis s none) (line (coordinate s) (core i) (core j)) := by
    decide +kernel
  exact rays s z none core (basis_pos s z none below edge trivial) (cert s)

/-- The sign on the twin line chooses the anchor that extends the common triple. -/
theorem frame_seen (s : Source) (z : Point) (b : Bool)
    (below : orient (point s 0) (point s 1) z < 0)
    (edge : 0 < orient (point s 15) (point s 16) z)
    (side : if b then 0 < twist s z else twist s z < 0) :
    sees z (point s ∘ chain b) := by
  have cert : ∀ s b i j, i<j →
      evidence (basis s (some b)) (line (coordinate s) (chain b i) (chain b j)) := by
    decide +kernel
  have sign : sideCondition (some b) (twist s z) := by cases b <;> exact side
  exact rays s z (some b) (chain b) (basis_pos s z _ below edge sign) (cert s b)

theorem frame_positive (s : Source) (b : Bool) : Positive (point s ∘ chain b) := by
  have cert : ∀ s b i j k, i<j → j<k →
      0 < turn (coordinate s) (chain b i) (chain b j) (chain b k) := by decide +kernel
  intro i j k ij jk
  have equal (a b c : I) : orient (point s a) (point s b) (point s c) =
      (turn (coordinate s) a b c : ℝ) := by
    unfold point plane turn orient
    push_cast
    ring
  change 0 < orient (point s (chain b i)) (point s (chain b j)) (point s (chain b k))
  rw [equal]
  exact_mod_cast cert s b i j k ij jk

/-- The four-point chains use neither swapped point nor cap label 16 or 18. -/
theorem fixed_labels : ∀ s b i, chain b i ≠ twinLow s ∧ chain b i ≠ twinHigh s ∧
    chain b i ≠ 16 ∧ chain b i ≠ 18 := by decide +kernel

/-- The thirteen observers can be anywhere across the anchor line and in
any enumeration. A single observer gives a stationary heptagon, or every
observer sees the common triple and seven see the same anchored four. -/
theorem thirteen_with_side (s : Source) (y : Fin 13 → Point)
    (below : ∀ k, orient (point s 0) (point s 1) (y k) < 0)
    (regular : ∀ k, Regular (point s) (y k))
    (offTwin : ∀ k, twist s (y k) ≠ 0) :
    (∃ k, Stationary s (y k)) ∨
    (∀ k, sees (y k) (point s ∘ core)) ∧
      ∃ b : Bool, ∃ f : Fin 7 ↪o Fin 13,
        (∀ k, if b then 0 < twist s (y (f k)) else twist s (y (f k)) < 0) ∧
        ∀ k, sees (y (f k)) (point s ∘ chain b) := by
  classical
  by_cases finished : ∃ k, Stationary s (y k)
  · exact Or.inl finished
  have edge (k : Fin 13) : 0 < orient (point s 15) (point s 16) (y k) := by
    rcases E107MandatoryCapEdges.mandatory s (y k) (below k) (regular k) with cap | flank | visible
    · exact (finished ⟨k,Or.inl cap⟩).elim
    · exact (finished ⟨k,Or.inr flank⟩).elim
    · exact visible.1
  refine Or.inr ⟨fun k => core_seen s (y k) (below k) (edge k), ?_⟩
  let T : Finset (Fin 13) := univ.filter fun k => 0 < twist s (y k)
  by_cases enough : 7 ≤ T.card
  · let f := T.orderEmbOfCardLe enough
    have positive (k : Fin 7) : 0 < twist s (y (f k)) :=
      (mem_filter.mp (T.orderEmbOfCardLe_mem enough k)).2
    exact ⟨true, f, positive, fun k => frame_seen s _ true (below (f k)) (edge (f k)) (positive k)⟩
  · have large : 7 ≤ Tᶜ.card := by rw [card_compl]; simp; omega
    let f := Tᶜ.orderEmbOfCardLe large
    have negative (k : Fin 7) : twist s (y (f k)) < 0 := by
      have nonpos : ¬ 0 < twist s (y (f k)) := fun h =>
        (mem_compl.mp (Tᶜ.orderEmbOfCardLe_mem large k)) (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact lt_of_le_of_ne (le_of_not_gt nonpos) (offTwin (f k))
    exact ⟨false, f, negative, fun k => frame_seen s _ false (below (f k)) (edge (f k)) (negative k)⟩

theorem thirteen (s : Source) (y : Fin 13 → Point)
    (below : ∀ k, orient (point s 0) (point s 1) (y k) < 0)
    (regular : ∀ k, Regular (point s) (y k))
    (offTwin : ∀ k, twist s (y k) ≠ 0) :
    (∃ k, Stationary s (y k)) ∨
    (∀ k, sees (y k) (point s ∘ core)) ∧
      ∃ b : Bool, ∃ f : Fin 7 ↪o Fin 13, ∀ k, sees (y (f k)) (point s ∘ chain b) := by
  rcases thirteen_with_side s y below regular offTwin with hit | ⟨three,b,f,_,rays⟩
  · exact Or.inl hit
  · exact Or.inr ⟨three,b,f,rays⟩

#print axioms core_seen
#print axioms frame_seen
#print axioms frame_positive
#print axioms fixed_labels
#print axioms thirteen_with_side
#print axioms thirteen
end E107TwinObserverFrames
