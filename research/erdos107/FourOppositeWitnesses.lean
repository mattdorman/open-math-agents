import ChordTwin
import FixedSwapRegistered

/-! # Four opposite-side witnesses for an interior angular split

In the 32-point integer control, the chord has sixteen aligned points on
one side and thirteen possible observers on the other. Interpose a twin
of an interior aligned point, with its secant crossing the chord.
Every four observers in the indicated order type force a stationary seven.
Only signs on the retained points are assumed. In particular nine more
opposite points can be placed arbitrarily in a 33-point drawing. -/

namespace E107FourOpposite
open Finset E107MutationCertificate E107MutationSaturation E107ChordTwin

/-- Labels of the possible opposite-side observers in the integer source. -/
def observer (i : Fin 13) : I := ⟨if i.val < 6 then i.val else i.val+3,by split <;> omega⟩
def group (i : Fin 13) : Fin 3 := if i.val < 6 then 0 else if i.val < 9 then 1 else 2

/-- The two anchors and the sixteen original replacement-side points. -/
def forward (i : I) : Prop := i = 6 ∨ i = 8 ∨ 16 ≤ i.val
def retained (f : Fin 4 ↪ Fin 13) (i : I) : Prop := forward i ∨ ∃j,observer (f j) = i

/-- Preserve the strict signs on retained labels, including both orientations. -/
def MatchesOn (use : I → Prop) (p : I → Point) : Prop :=
  ∀ i, use i → ∀ j, use j → ∀ k, use k →
    (0 < orient (p i) (p j) (p k) ↔ 0 < integerOrient (i,j,k)) ∧
    (orient (p i) (p j) (p k) < 0 ↔ integerOrient (i,j,k) < 0)

private def qTable : Fin 12 → I := ![27,28,29,30,16,17,18,19,20,21,22,23]
private def directions : Fin 12 → Fin 3 → Bool := ![![false,false,false],![false,false,false],![false,false,false],![true,true,true],![true,false,false],![true,false,false],![true,false,false],![true,true,true],![true,false,false],![true,false,false],![true,true,true],![true,false,false]]
private def tailTable : Fin 12 → Fin 3 → Fin 5 → Nat := ![
  ![![28,19,18,17,16],![28,19,18,17,16],![28,19,18,17,16]],
  ![![29,19,18,17,16],![29,19,18,17,16],![29,19,18,17,16]],
  ![![30,19,18,17,16],![30,19,18,17,16],![30,19,18,17,16]],
  ![![29,28,27,26,31],![29,28,27,26,31],![29,28,27,26,31]],
  ![![6,33,32,26,27],![17,20,33,32,8],![17,20,33,32,8]],
  ![![6,33,32,26,27],![18,20,33,32,8],![18,20,33,32,8]],
  ![![6,33,32,26,27],![19,20,33,32,8],![19,20,33,32,8]],
  ![![18,17,16,26,27],![18,17,16,26,27],![18,17,16,26,27]],
  ![![6,33,32,16,17],![21,23,33,32,8],![21,23,33,32,8]],
  ![![6,33,32,16,17],![22,23,33,32,8],![22,23,33,32,8]],
  ![![21,20,16,26,27],![21,20,16,26,27],![21,20,16,26,27]],
  ![![6,33,32,16,17],![24,25,33,32,8],![24,25,33,32,8]]]

/-- Positions 3 through 14, numbered from the first endpoint in its forward order. -/
def splitVertex (slot : Fin 12) : I := qTable slot

/-- Five other vertices of the exposed hexagon for a compatible pair. -/
def witness (slot : Fin 12) (i j : Fin 13) (m : Fin 5) : I :=
  let v := tailTable slot (group i) m
  if v = 32 then observer i else if v = 33 then observer j else Fin.ofNat 32 v

private def sectorTest {α} [Zero α] [LE α] [LT α] (s : Bool) (a c : α) : Prop :=
  if s then 0 ≤ a ∧ 0 ≤ c ∧ (0 < a ∨ 0 < c) else a ≤ 0 ∧ c ≤ 0 ∧ (a < 0 ∨ c < 0)

private noncomputable def checkedRow (k : Fin 12) (i j : Fin 13) : Prop :=
  let q := splitVertex k
  let t := witness k i j
  forward q ∧ 0 < integerOrient (q,8,6) ∧
  (∀ m, t m ≠ q ∧ (forward (t m) ∨ t m = observer i ∨ t m = observer j)) ∧
  (∀ m n, m < n → 0 < integerOrient (q,t m,t n)) ∧
  (∀ l m n : Fin 5, l < m → m < n → 0 < integerOrient (t l,t m,t n)) ∧
  (∀ m, sectorTest (directions k (group i)) (integerOrient (q,8,t m)) (integerOrient (q,6,t m)))

private noncomputable instance (k i j) : Decidable (checkedRow k i j) := by
  unfold checkedRow forward sectorTest
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rows : ∀ k i j, i < j → group i = group j → checkedRow k i j := by decide +kernel

private theorem matching_sector {s : Bool} {a c : ℝ} {u v : ℤ}
    (A : (0 < a ↔ 0 < u) ∧ (a < 0 ↔ u < 0)) (C : (0 < c ↔ 0 < v) ∧ (c < 0 ↔ v < 0))
    (src : sectorTest s u v) : sectorTest s a c := by
  cases s
  · obtain ⟨h,k,t⟩:=src
    exact ⟨le_of_not_gt (fun x=>h.not_gt (A.1.mp x)),le_of_not_gt (fun x=>k.not_gt (C.1.mp x)),
      t.imp A.2.mpr C.2.mpr⟩
  · obtain ⟨h,k,t⟩:=src
    exact ⟨le_of_not_gt (fun x=>h.not_gt (A.2.mp x)),le_of_not_gt (fun x=>k.not_gt (C.2.mp x)),
      t.imp A.1.mpr C.1.mpr⟩

private theorem repeat_group (f : Fin 4 ↪ Fin 13) :
    ∃ u v : Fin 4, f u < f v ∧ group (f u) = group (f v) := by
  obtain ⟨u,v,ne,e⟩:=Fintype.exists_ne_map_eq_of_card_lt (group ∘ f) (by decide)
  rcases lt_or_gt_of_ne (f.injective.ne ne) with lt|gt
  · exact ⟨u,v,lt,e⟩
  · exact ⟨v,u,gt,e.symm⟩

/-- For one selected pair only the two anchors, the doubled vertex and
the five vertices of its exposed hexagon have prescribed signs. -/
def frame (slot : Fin 12) (i j : Fin 13) (v : I) : Prop :=
  v = splitVertex slot ∨ v = 8 ∨ v = 6 ∨ ∃ m, witness slot i j m = v

/-- A single same-group pair can certify the seven. The order type on the
frame and ten positive signs from the twin suffice. All other points are free. -/
theorem matching_pair (slot : Fin 12) (i j : Fin 13) (lt : i < j) (same : group i = group j)
    (p : I → Point) (x : Point) (old : MatchesOn (frame slot i j) p)
    (copy : ∀ m n : Fin 5, m < n →
      0 < orient x (p (witness slot i j m)) (p (witness slot i j n)))
    (cross : orient (p (splitVertex slot)) x (p 8) * orient (p (splitVertex slot)) x (p 6) < 0) :
    let q := p (splitVertex slot)
    let v := p ∘ witness slot i j
    ConvexIndependent ℝ (Fin.cons q (Fin.cons x v)) ∨ ConvexIndependent ℝ (Fin.cons x (Fin.cons q v)) := by
  obtain ⟨_,positive,_,pairs,triples,cone⟩ := rows slot i j lt same
  let q := splitVertex slot
  let z := witness slot i j
  have qmem : frame slot i j q := Or.inl rfl
  have a8 : frame slot i j 8 := Or.inr (Or.inl rfl)
  have c6 : frame slot i j 6 := Or.inr (Or.inr (Or.inl rfl))
  have mem (m) : frame slot i j (z m) := Or.inr (Or.inr (Or.inr ⟨m,rfl⟩))
  have head (l m) (lm : l < m) : 0 < orient (p q) (p (z l)) (p (z m)) :=
    (old _ qmem _ (mem l) _ (mem m)).1.mpr (pairs l m lm)
  have tail : Turns (p ∘ z) := fun l m n lm mn =>
    (old _ (mem l) _ (mem m) _ (mem n)).1.mpr (triples l m n lm mn)
  have sec (m) := matching_sector (old _ qmem _ a8 _ (mem m)) (old _ qmem _ c6 _ (mem m)) (cone m)
  apply exposed_split tail head copy
  apply chord_exposes ((old _ qmem _ a8 _ c6).1.mpr positive) cross
  rcases h : directions slot (group i) with _|_
  · right; intro m
    change orient (p q) (p 8) (p (z m)) ≤ 0 ∧ orient (p q) (p 6) (p (z m)) ≤ 0 ∧ _
    simpa only [h,sectorTest,Bool.false_eq_true,if_false,Function.comp_apply] using sec m
  · left; intro m
    change InSector (p q) (p 8) (p 6) (p (z m))
    simpa only [h,sectorTest,if_true,InSector,Function.comp_apply] using sec m

/-- Any four of the thirteen source observers include a compatible pair.
The output uses the twins and five retained labels; it omits the moving point. -/
theorem four_opposite (slot : Fin 12) (f : Fin 4 ↪ Fin 13) (p : I → Point) (x : Point)
    (old : MatchesOn (retained f) p)
    (copy : ∀ i, retained f i → ∀ j, retained f j → i ≠ splitVertex slot → j ≠ splitVertex slot →
      0 < orient (p (splitVertex slot)) (p i) (p j) → 0 < orient x (p i) (p j))
    (cross : orient (p (splitVertex slot)) x (p 8) * orient (p (splitVertex slot)) x (p 6) < 0) :
    ∃ z : Fin 5 → I, (∀ k, retained f (z k)) ∧
       (ConvexIndependent ℝ (Fin.cons (p (splitVertex slot)) (Fin.cons x (p ∘ z))) ∨
        ConvexIndependent ℝ (Fin.cons x (Fin.cons (p (splitVertex slot)) (p ∘ z)))) := by
  obtain ⟨u,v,lt,same⟩ := repeat_group f
  obtain ⟨hq,_,kept,pairs,_,_⟩ := rows slot (f u) (f v) lt same
  let q := splitVertex slot
  let z := witness slot (f u) (f v)
  have qmem : retained f q := Or.inl hq
  have mem (i) : retained f (z i) := by
    rcases (kept i).2 with h|h|h
    · exact Or.inl h
    · exact Or.inr ⟨u,h.symm⟩
    · exact Or.inr ⟨v,h.symm⟩
  have sub (i) (hi : frame slot (f u) (f v) i) : retained f i := by
    rcases hi with rfl|rfl|rfl|⟨m,rfl⟩
    · exact qmem
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
    · exact mem m
  refine ⟨z,mem,matching_pair slot (f u) (f v) lt same p x
    (fun i hi j hj k hk => old _ (sub i hi) _ (sub j hj) _ (sub k hk)) ?_ cross⟩
  intro l m lm
  exact copy _ (mem l) _ (mem m) (kept l).1 (kept m).1
    ((old _ qmem _ (mem l) _ (mem m)).1.mpr (pairs l m lm))

open EuclideanGeometry E107RegisteredInsertion E107FixedSwapRegistered

private theorem register_seven {a b : Point} {t : Fin 5 → Point} {S : Finset ℝ²}
    (ha : coordinates.symm a ∈ S) (hb : coordinates.symm b ∈ S)
    (ht : ∀ j, coordinates.symm (t j) ∈ S)
    (ind : ConvexIndependent ℝ (Fin.cons a (Fin.cons b t))) : HasConvexNGon 7 (S : Set ℝ²) := by
  classical
  let v : Fin 7 → Point := Fin.cons a (Fin.cons b t)
  let H := univ.image v
  have inside (i : Fin 7) : coordinates.symm (v i) ∈ S := by
    cases i using Fin.cases with
    | zero => exact ha
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hb
      | succ i => exact ht i
  have size : H.card = 7 := by simp [H,card_image_of_injective _ (show Function.Injective v from ind.injective)]
  refine registered_output (S := S) (H := H) size ?_ ?_
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact inside i
  · have hr : Set.range v = (H : Set Point) := by simp [H]
    have result := (show ConvexIndependent ℝ v from ind).range
    rw [hr] at result
    exact result

/-- The four-observer obstruction gives the registered Euclidean conclusion
for every ambient set containing the retained stationary labels and their twin. -/
theorem registered_four (slot : Fin 12) (f : Fin 4 ↪ Fin 13) (p : I → Point) (x : Point)
    (old : MatchesOn (retained f) p)
    (copy : ∀ i, retained f i → ∀ j, retained f j → i ≠ splitVertex slot → j ≠ splitVertex slot →
      0 < orient (p (splitVertex slot)) (p i) (p j) → 0 < orient x (p i) (p j))
    (cross : orient (p (splitVertex slot)) x (p 8) * orient (p (splitVertex slot)) x (p 6) < 0)
    {S : Finset ℝ²} (inside : ∀ i,retained f i → coordinates.symm (p i) ∈ S)
    (twin : coordinates.symm x ∈ S) : HasConvexNGon 7 (S : Set ℝ²) := by
  have src (k : Fin 12) : forward (splitVertex k) :=
    (rows k (0 : Fin 13) 1 (by decide) (by decide)).1
  have head := inside _ (Or.inl (src slot))
  obtain ⟨z,mem,h|h⟩ := four_opposite slot f p x old copy cross
  · exact register_seven head twin (fun i => inside _ (mem i)) h
  · exact register_seven twin head (fun i => inside _ (mem i)) h

#print axioms matching_pair
#print axioms four_opposite
#print axioms registered_four
end E107FourOpposite
