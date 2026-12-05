import TwinSharpControl
import QuartetNecessity
import LocalSwapSurvivor

/-! # The registered geometric three-observer examples -/
namespace E107TwinSharpControl
open Finset EuclideanGeometry E107RegisteredInsertion
open E107MutationSaturation (Point orient)

noncomputable def realPoint (s : Fin 6) (i : J) : Point :=
  (((point s i).1 : ℝ), ((point s i).2 : ℝ))

noncomputable def euclideanPoint (s : Fin 6) (i : J) : ℝ² :=
  coordinates.symm (realPoint s i)

private theorem cast_turn (s : Fin 6) (i j k : J) :
    orient (realPoint s i) (realPoint s j) (realPoint s k) = (turn s i j k : ℝ) := by
  simp [realPoint,orient,turn,E107TwinSharpControl.det]

private theorem cast_four (s : Fin 6) (i j k l : J) :
    E107QuartetNecessity.four (realPoint s i) (realPoint s j) (realPoint s k) (realPoint s l) =
      (quartet s i j k l : ℝ) := by
  simp [quartet,E107QuartetNecessity.four,cast_turn]

private theorem passes_of_convex {s : Fin 6} {T : Finset J} {S : Set ℝ²}
    (inside : ∀ i∈T, euclideanPoint s i∈S) (ind : ConvexIndep S) : Passes s T := by
  let v : S → Point := fun t=>coordinates t.val
  have source : ConvexIndependent ℝ ((↑) : S → ℝ²) :=
    convexIndependent_set_iff_notMem_convexHull_sdiff.mpr ind
  have mapped : ConvexIndependent ℝ v := by
    intro U j h
    apply source U j
    have eq : v '' U = coordinates.toLinearMap '' (((↑) : S → ℝ²) '' U) := by
      rw [Set.image_image]; rfl
    rw [eq,←coordinates.toLinearMap.image_convexHull] at h
    obtain ⟨z,hz,eq⟩ := h
    exact coordinates.injective eq ▸ hz
  have member (i : J) (hi : i∈T) : realPoint s i∈Set.range v := by
    refine ⟨⟨euclideanPoint s i,inside i hi⟩,?_⟩
    exact coordinates.apply_symm_apply _
  intro i hi j hj k hk l hl _ _ _
  have h := E107QuartetNecessity.nonnegative mapped.range
    (member i hi) (member j hj) (member k hk) (member l hl)
  rw [cast_four] at h
  exact_mod_cast h

/-- Three observers and the obstructed nineteen-point seed can have no registered heptagon. -/
theorem three_may_fail (s : Fin 6) : ¬HasConvexNGon 7 ((univ.image (euclideanPoint s) : Finset ℝ²) : Set ℝ²) := by
  classical
  rintro ⟨K,seven,sub,ind⟩
  let t := univ.filter (fun i => euclideanPoint s i∈K)
  have eq : t.image (euclideanPoint s)=K := by
    ext z
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp (sub hz)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩)
  have enough : 7≤t.card := by rw [←seven,←eq]; exact card_image_le
  obtain ⟨U,ut,card⟩ := exists_subset_card_eq enough
  exact no_seven s card (passes_of_convex (S:=(K : Set ℝ²))
    (fun i hi => (mem_filter.mp (ut hi)).2) ind)

/-- The two anchors and any four of the seventeen forward vertices also fail convex independence. -/
theorem no_supported_geometric (s : Fin 6) {T : Finset J} (size : T.card=4)
    (forward : ∀ i∈T, 2 ≤ i.val ∧ i.val ≤ 18) :
    ¬ConvexIndep (((insert 0 (insert 1 T)).image (euclideanPoint s) : Finset ℝ²) : Set ℝ²) := by
  intro ind
  exact no_supported_six s size forward (passes_of_convex (fun i hi => mem_image_of_mem _ hi) ind)

/-- Forward angular order at endpoint 0, with the inserted copy immediately
before its original. Endpoint 1 sees this same list with the adjacent pair exchanged. -/
def swapSlot (s : Fin 6) : Fin 17 := ![6,7,8,10,11,13] s
def swapNext (s : Fin 6) : Fin 17 := ![7,8,9,11,12,14] s
def rayOrder (s : Fin 6) (i : Fin 17) : J :=
  if i < swapSlot s then ⟨i.val+2,by omega⟩ else if i=swapSlot s then 18 else ⟨i.val+1,by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem angular_source : ∀ s : Fin 6,
    (swapNext s).val=(swapSlot s).val+1 ∧
    (∀ i, 0 < turn s 0 1 (rayOrder s i)) ∧
    (∀ i j, i < j → 0 < turn s 0 (rayOrder s i) (rayOrder s j)) ∧
    (∀ i j, i < j → 0 < turn s 1 (rayOrder s (Equiv.swap (swapSlot s) (swapNext s) i))
      (rayOrder s (Equiv.swap (swapSlot s) (swapNext s) j))) ∧
    (∀ i j k : Fin 17, i < j → j < k → turn s (rayOrder s i) (rayOrder s j) (rayOrder s k) ≠ 0) := by
  decide +kernel

private theorem swap_commutes (f : Fin 6 → Fin 17) (mono : StrictMono f) (i : Fin 6) :
    f (E107LocalSwapSurvivor.swapped i) = Equiv.swap (f 2) (f 3) (f i) := by
  have eq : ∀ z : Fin 6, E107LocalSwapSurvivor.swapped z = Equiv.swap 2 3 z := by decide +kernel
  rw [eq]
  by_cases h : i=2
  · subst i; simp
  by_cases k : i=3
  · subst i; simp
  rw [Equiv.swap_apply_of_ne_of_ne h k,Equiv.swap_apply_of_ne_of_ne (mono.injective.ne h) (mono.injective.ne k)]

private theorem independent_impossible (s : Fin 6) (g : Fin 7 → J) :
    ¬ConvexIndependent ℝ (realPoint s ∘ g) := by
  classical
  intro ind
  let S := univ.image g
  have injective : Function.Injective g := fun _ _ eq => ind.injective (congrArg (realPoint s) eq)
  have card : S.card=7 := by simp [S,card_image_of_injective _ injective]
  apply no_seven s card
  have member (j : J) (hj : j∈S) : realPoint s j ∈ Set.range (realPoint s ∘ g) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact ⟨i,rfl⟩
  intro i hi j hj k hk l hl _ _ _
  have good := E107QuartetNecessity.nonnegative ind.range
    (member i hi) (member j hj) (member k hk) (member l hl)
  rw [cast_four] at good
  exact_mod_cast good

/-- Every choice of two flanks on either side of the swapped pair fails
at least one of the three local six-point decompositions. -/
theorem no_flank_choice (s : Fin 6) (f : Fin 6 → Fin 17) (mono : StrictMono f)
    (firstTwin : f 2=swapSlot s) (secondTwin : f 3=swapNext s) :
    ¬(∀ k, E107SixPointSplit.Separated (E107LocalSwapSurvivor.window
      (realPoint s 0) (realPoint s 1) (realPoint s ∘ rayOrder s ∘ f) k)) := by
  intro split
  let ray := rayOrder s ∘ f
  let pts := realPoint s ∘ ray
  obtain ⟨_,height,atA,atC,regular⟩:=angular_source s
  have lane (i) : 0 < E107SignedSplit.area (realPoint s 0) (realPoint s 1) (pts i) := by
    change 0 < orient (realPoint s 0) (realPoint s 1) (realPoint s (rayOrder s (f i)))
    rw [cast_turn]; exact_mod_cast height _
  have first (i j) (ij : i<j) : 0 < E107SignedSplit.area (realPoint s 0) (pts i) (pts j) := by
    change 0 < orient (realPoint s 0) (realPoint s (rayOrder s (f i))) (realPoint s (rayOrder s (f j)))
    rw [cast_turn]; exact_mod_cast atA _ _ (mono ij)
  have second (i j) (ij : i<j) : 0 < E107SignedSplit.area (realPoint s 1)
      (pts (E107LocalSwapSurvivor.swapped i)) (pts (E107LocalSwapSurvivor.swapped j)) := by
    change 0 < orient (realPoint s 1) (realPoint s (rayOrder s (f (E107LocalSwapSurvivor.swapped i))))
      (realPoint s (rayOrder s (f (E107LocalSwapSurvivor.swapped j))))
    rw [cast_turn,swap_commutes f mono i,swap_commutes f mono j,firstTwin,secondTwin]
    exact_mod_cast atC _ _ (mono ij)
  have nz (i j k : Fin 6) (ij : i<j) (jk : j<k) : E107SignedSplit.area (pts i) (pts j) (pts k) ≠ 0 := by
    change orient (realPoint s (rayOrder s (f i))) (realPoint s (rayOrder s (f j)))
      (realPoint s (rayOrder s (f k))) ≠ 0
    rw [cast_turn]; exact_mod_cast regular _ _ _ (mono ij) (mono jk)
  have independent := E107LocalSwapSurvivor.local_heptagon split lane first second nz true
  let g : Fin 7 → J := Fin.cons 0 (Fin.cons 1 (ray ∘ E107LocalSwapSurvivor.kept true))
  apply independent_impossible s g
  have eq : realPoint s ∘ g =
      Fin.cons (realPoint s 0) (Fin.cons (realPoint s 1) (pts ∘ E107LocalSwapSurvivor.kept true)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [eq]
  exact independent

#print axioms angular_source
#print axioms no_flank_choice

#print axioms three_may_fail
#print axioms no_supported_geometric
end E107TwinSharpControl
