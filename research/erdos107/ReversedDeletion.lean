import ReversedRealWall
import SkewWallObstructions

/-! # A reversed-side obstruction that cannot complete a critical wall

Every 26-label restriction of the thirty reversed points retains a five-cup
and a five-cap. A finite family of signed five-chains certifies this for all
four deletions at once. Only the signs on these rows are needed in a different
realization. The old hexagon then supplies a stationary heptagon.
-/

namespace E107ReversedDeletion
open Finset E107AdjacentHull E107SkewWallObstructions E107ReversedRealWall

abbrev Row := Fin 5 → Fin 30

def cups : List Row := [
  ![3,13,22,28,29], ![2,9,19,23,24], ![1,10,20,26,27], ![4,14,15,16,17], ![0,5,6,7,8]]

def caps : List Row := [
  ![16,17,19,21,27], ![21,22,23,24,29], ![15,17,18,22,28], ![25,26,27,28,29],
  ![18,19,20,24,25], ![15,16,20,23,26], ![15,17,20,21,25], ![16,17,18,23,26],
  ![15,16,19,22,27], ![18,19,20,21,28], ![15,17,19,24,26], ![16,17,20,24,29],
  ![15,16,18,24,25], ![21,22,23,24,28], ![18,19,20,23,27], ![16,17,19,22,25],
  ![15,17,20,23,29], ![15,16,18,21,29], ![16,17,20,22,28], ![15,17,19,21,27],
  ![15,16,20,21,25]]

private def misses (i : Fin 30) (r : Row) : Bool := (List.finRange 5).all (fun j => decide (r j ≠ i))

/-- If the first row is hit, branch on the entry lost from that row and
continue with the rows that miss it. -/
private def covers : ℕ → List Row → Bool
  | _, [] => false
  | 0, _::_ => true
  | k+1, r::rs => (List.finRange 5).all (fun j => covers k ((r::rs).filter (misses (r j))))

private theorem survives {rows : List Row} {k} (ok : covers k rows = true)
    (D : Finset (Fin 30)) (count : D.card ≤ k) : ∃ r ∈ rows, ∀ j, r j ∉ D := by
  induction k generalizing rows D with
  | zero =>
    have empty := card_eq_zero.mp (by omega : D.card=0)
    cases rows with
    | nil => simp [covers] at ok
    | cons r rs => exact ⟨r,by simp,by simp [empty]⟩
  | succ k ih =>
    cases rows with
    | nil => simp [covers] at ok
    | cons r rs =>
      by_cases safe : ∀ j, r j ∉ D
      · exact ⟨r,by simp,safe⟩
      push Not at safe
      obtain ⟨j,hit⟩ := safe
      have next := List.all_eq_true.mp ok j (by simp)
      have small : (D.erase (r j)).card ≤ k := by rw [card_erase_of_mem hit]; omega
      obtain ⟨s,member,avoid⟩ := ih next (D.erase (r j)) small
      obtain ⟨sm,skip⟩ := List.mem_filter.mp member
      refine ⟨s,sm,?_⟩
      intro i lost
      have ne : s i ≠ r j := of_decide_eq_true (List.all_eq_true.mp skip i (by simp))
      exact avoid i (mem_erase.mpr ⟨ne,lost⟩)

set_option maxRecDepth 30000

private theorem cup_cover : covers 4 cups = true := by decide +kernel
private theorem cap_cover : covers 4 caps = true := by decide +kernel
private def inOrder (r : Row) : Bool := (List.finRange 5).all fun i =>
  (List.finRange 5).all fun j => decide (i<j → r i<r j)

private theorem order_of_check {rows : List Row} (ok : rows.all inOrder=true) {r : Row} (hr : r∈rows) :
    StrictMono r := by
  intro i j h
  have a := List.all_eq_true.mp ok r hr
  have b := List.all_eq_true.mp a i (by simp)
  exact (of_decide_eq_true (List.all_eq_true.mp b j (by simp))) h

private def rowSign (positive : Bool) (r : Row) : Bool := (List.finRange 5).all fun i =>
  (List.finRange 5).all fun j => (List.finRange 5).all fun k => decide
    (i<j → j<k → let A := area (thirtyPoint (r i)) (thirtyPoint (r j)) (thirtyPoint (r k))
               if positive then 0<A else A<0)

private theorem sign_of_check {rows : List Row} {b : Bool} (ok : rows.all (rowSign b)=true)
    {r : Row} (hr : r∈rows) (i j k : Fin 5) (ij : i<j) (jk : j<k) :
    let A := area (thirtyPoint (r i)) (thirtyPoint (r j)) (thirtyPoint (r k))
    if b then 0<A else A<0 := by
  have h₀ := List.all_eq_true.mp ok r hr
  have h₁ := List.all_eq_true.mp h₀ i (by simp)
  have h₂ := List.all_eq_true.mp h₁ j (by simp)
  exact (of_decide_eq_true (List.all_eq_true.mp h₂ k (by simp))) ij jk

/-- The thirty-point integer drawing realizes the orientation signs used by the cover. -/
theorem sample_rows :
    (∀ r ∈ cups, ∀ i j k, i<j → j<k → 0 < area (thirtyPoint (r i)) (thirtyPoint (r j)) (thirtyPoint (r k))) ∧
    (∀ r ∈ caps, ∀ i j k, i<j → j<k → area (thirtyPoint (r i)) (thirtyPoint (r j)) (thirtyPoint (r k)) < 0) := by
  have positive : cups.all (rowSign true)=true := by decide +kernel
  have negative : caps.all (rowSign false)=true := by decide +kernel
  exact ⟨fun _ h => sign_of_check positive h,fun _ h => sign_of_check negative h⟩

private theorem retained_chain {rows : List Row} (ok : covers 4 rows = true)
    (inc : ∀ r ∈ rows, StrictMono r) (s : Fin 26 ↪o Fin 30) :
    ∃ (e : Fin 5 ↪o Fin 26), ∃ r ∈ rows, ∀ j, s (e j)=r j := by
  let surviving := univ.image s
  let D := (univ : Finset (Fin 30)) \ surviving
  have ds : D.card ≤ 4 := by
    simp [D,surviving,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ s.injective]
  obtain ⟨r,rr,avoid⟩ := survives ok D ds
  have preimage (i : Fin 5) : ∃ k, s k = r i := by
    have keep : r i ∈ surviving := by
      by_contra h
      exact avoid i (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    obtain ⟨j,_,eq⟩ := mem_image.mp keep
    exact ⟨j,eq⟩
  choose g hit using preimage
  have order : StrictMono g := fun i j ij => s.strictMono.lt_iff_lt.mp (by
    rw [hit i,hit j]; exact inc r rr ij)
  exact ⟨OrderEmbedding.ofStrictMono g order,r,rr,hit⟩

/-- This statement holds for every realization with the listed orientation
signs, and for all 27,405 ways of retaining 26 of the thirty labels. -/
theorem all_four_deletions {I : Type*} (D : I → I → I → ℝ) (P : Fin 30 → I)
    (up : ∀ r ∈ cups, ∀ i j k, i<j → j<k → 0 < D (P (r i)) (P (r j)) (P (r k)))
    (down : ∀ r ∈ caps, ∀ i j k, i<j → j<k → D (P (r i)) (P (r j)) (P (r k)) < 0)
    (s : Fin 26 ↪o Fin 30) : BothFive D (P ∘ s) := by
  have sc : cups.all inOrder=true := by decide +kernel
  have st : caps.all inOrder=true := by decide +kernel
  obtain ⟨f,r,hr,hf⟩ := retained_chain cup_cover (fun _ h => order_of_check sc h) s
  obtain ⟨g,t,ht,hg⟩ := retained_chain cap_cover (fun _ h => order_of_check st h) s
  constructor
  · exact ⟨f,fun i j k ij jk => by simpa only [Function.comp_apply,hf] using up r hr i j k ij jk⟩
  · exact ⟨g,fun i j k ij jk => by simpa only [Function.comp_apply,hg] using down t ht i j k ij jk⟩

/-- A realization of the retained labels need not extend to a realization
of the four discarded ones. Its own triple signs suffice. -/
theorem five_in_restriction {I : Type*} (D : I → I → I → ℝ) (P : Fin 26 → I)
    (s : Fin 26 ↪o Fin 30)
    (agree : ∀ i j k, i<j → j<k → SignType.sign (D (P i) (P j) (P k)) =
      SignType.sign (area (thirtyPoint (s i)) (thirtyPoint (s j)) (thirtyPoint (s k)))) : BothFive D P := by
  have sc : cups.all inOrder=true := by decide +kernel
  have st : caps.all inOrder=true := by decide +kernel
  obtain ⟨f,r,hr,hf⟩ := retained_chain cup_cover (fun _ h => order_of_check sc h) s
  obtain ⟨g,t,ht,hg⟩ := retained_chain cap_cover (fun _ h => order_of_check st h) s
  constructor
  · refine ⟨f,?_⟩
    intro i j k ij jk
    have eq := agree _ _ _ (f.strictMono ij) (f.strictMono jk)
    rw [hf,hf,hf] at eq
    exact sign_eq_one_iff.mp (eq.trans (sign_pos (sample_rows.1 r hr i j k ij jk)))
  · refine ⟨g,?_⟩
    intro i j k ij jk
    have eq := agree _ _ _ (g.strictMono ij) (g.strictMono jk)
    rw [hg,hg,hg] at eq
    exact sign_eq_neg_one_iff.mp (eq.trans (sign_neg (sample_rows.2 t ht i j k ij jk)))

open E107RationalWall E107RealWallEdge

/-- All 26-point restrictions of the signed example are excluded from a
critical real wall once its old hexagon and the reversed endpoint orders
are supplied. The stationary seven-set is convex on both sides of the move. -/
theorem real_survivor_in_every_restriction {n} {a b c : Fin n} {x y : Fin n → ℝ} {v : ℝ}
    (order : StrictMono x) (ab : a<b) (bc : b<c) (rise : y b<v)
    (positive : 0 < turn b false (x,y,v) a b c) (single : Single b (x,y,v) {a,b,c})
    (oldSeven : ∃ S : Finset (Fin n), S.card=7 ∧ ({a,b,c} : Finset (Fin n)) ⊆ S ∧ Polygon b (x,y,v) S)
    (P : Fin 26 → Fin n) (pb : ∀ i, P i ≠ b) (side : ∀ i, 0 < turn b false (x,y,v) c a (P i))
    (forward : ∀ i j, i<j → 0 < turn b false (x,y,v) c (P i) (P j))
    (back : ∀ i j, i<j → 0 < turn b false (x,y,v) a (P j) (P i))
    (s : Fin 26 ↪o Fin 30) (agree : ∀ i j k, i<j → j<k →
      SignType.sign (turn b false (x,y,v) (P i) (P j) (P k)) =
      SignType.sign (area (thirtyPoint (s i)) (thirtyPoint (s j)) (thirtyPoint (s k)))) :
    ∃ S : Finset (Fin n), b ∉ S ∧ S.card=7 ∧
      Polygon b (x,y,v) S ∧ Polygon b (x,height b true (x,y,v),v) S :=
  real_survivor order ab bc rise positive single oldSeven P pb side forward back
    (Or.inl (five_in_restriction _ P s agree))

#print axioms sample_rows
#print axioms all_four_deletions
#print axioms five_in_restriction
#print axioms real_survivor_in_every_restriction
end E107ReversedDeletion
