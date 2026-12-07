import SeedMutationLocus

/-! # Sharp repairs of the fixed seed's signed split structure

Deleting one vertex works exactly for the first anchor or for either
member of the swapped pair. There is also an actual repair of the unique
eligible triple sign: move the first anchor to the midpoint of the chord.
All computations refer to the already published nineteen seed coordinates.
-/
open private E107SeedSplitMinor.same E107SeedSplitMinor.spine from SeedSplitMinor
namespace E107SeedSplitRepair
open Finset E107SignedSplit E107SeedSplitMinor E107SeedMutationLocus
open E107StationaryLabels (FixedLabel Matches)
open E107MutationSaturation (Point)
open scoped Classical

private def join (L R : Tree) := Tree.cut false true L R
private def firstLeaf := join Tree.leaf
private def groups (init : Tree) := join (join (join init (E107SeedSplitMinor.spine 2))
  (E107SeedSplitMinor.spine 3)) (E107SeedSplitMinor.spine 5)
private def dropTree (b : Fin 3) :=
  if b=0 then firstLeaf (groups (firstLeaf (firstLeaf (E107SeedSplitMinor.spine 1))))
  else firstLeaf (firstLeaf (groups (firstLeaf (E107SeedSplitMinor.spine 1))))
private def omission : Fin 3→I := ![0,4,5]
private def schedules : Fin 3→Array I :=
  ![#[1,2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18],
    #[0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18],
    #[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18]]
private def leafOf (order : Array I) (n : ℕ) : I := order[n]!
private def slot (order : Array I) (i : I) := order.toList.idxOf i
private noncomputable def reference : I→I→I→Bool := fun i j k=>decide (0 < ref i j k)
private def fits (T : Tree) (order : Array I) (w : I→I→I→Bool) :=
  T.Consistent (fun i j k=>w (leafOf order i) (leafOf order j) (leafOf order k)) 0
private noncomputable instance (T order w) : Decidable (fits T order w) := by unfold fits;infer_instance

private theorem realize {p : I→Point} {T : Tree} {order : Array I} {w : I→I→I→Bool} {S : Finset I}
    (fit : fits T order w) (injective : Function.Injective (slot order))
    (present : ∀i∈S,slot order i < T.size ∧ leafOf order (slot order i)=i)
    (angles : ∀ i j k,decide (0 < area (p i) (p j) (p k))=w i j k) : InSplit p S := by
  let y (i : ℕ) :=p (leafOf order i)
  let h : I ↪ ℕ := ⟨_,injective⟩
  have eq : turnColor y=(fun i j k=>w (leafOf order i) (leafOf order j) (leafOf order k)) := by
    funext i j k;exact angles _ _ _
  refine ⟨T,0,y,h,eq.symm ▸ fit,?_⟩
  intro i hi
  obtain ⟨inSpan,same⟩:=present _ hi
  exact ⟨mem_Ico.mpr ⟨Nat.zero_le _,by simpa [h] using inSpan⟩,congrArg p same⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem deletion_trees : ∀ b : Fin 3,
    fits (dropTree b) (schedules b) reference ∧ Function.Injective (slot (schedules b)) ∧
    (∀i∈(univ : Finset I).erase (omission b),slot (schedules b) i < (dropTree b).size ∧
      leafOf (schedules b) (slot (schedules b) i)=i) := by decide +kernel

private theorem erase_one {p : FixedLabel→Point} (given : Matches p) :
    ¬InSplit (place p) ((univ : Finset I).erase 1) := by
  rintro ⟨T,z,y,h,fit,inside⟩
  have checked : Function.Injective sevenLabels ∧ ∀i,sevenLabels i∈(univ : Finset I).erase 1 := by decide +kernel
  let f : Fin 7 ↪ ℕ := ⟨fun i=>h (sevenLabels i),h.injective.comp checked.1⟩
  apply seven_forbids p given fit f (fun i=>(inside _ (checked.2 i)).1)
  intro i j k
  change decide (0 < area (y (h (sevenLabels i))) (y (h (sevenLabels j))) (y (h (sevenLabels k)))) = _
  rw [(inside _ (checked.2 i)).2,(inside _ (checked.2 j)).2,(inside _ (checked.2 k)).2]

theorem one_deletion_iff {p : FixedLabel→Point} (given : Matches p) (i : I) :
    InSplit (place p) ((univ : Finset I).erase i) ↔ i=0 ∨ i=4 ∨ i=5 := by
  have good (b : Fin 3) : InSplit (place p) ((univ : Finset I).erase (omission b)) := by
    obtain ⟨fit,inj,rows⟩:=deletion_trees b
    exact realize fit inj rows (E107SeedSplitMinor.same given)
  constructor
  · intro fits'
    by_contra! out
    by_cases other : i=1
    · subst i;exact erase_one given fits'
    have includes : marked⊆(univ : Finset I).erase i := by
      intro j hj
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      rintro rfl
      simp [marked,out.1,out.2.1,out.2.2,other] at hj
    have bound:=marked_bound given includes fits'
    rw [card_erase_of_mem (mem_univ i)] at bound
    simp at bound
  · rintro (rfl|rfl|rfl)
    · exact good 0
    · exact good 1
    · exact good 2

private noncomputable def coordinates (i : I) := E107ZeroCrossingSources.coords[i.val]!
/-- Twice the coordinates of the repaired drawing. Only the first anchor
moves before the common scaling by two. -/
noncomputable def midpointModel (i : I) : ℤ×ℤ :=
  if i=0 then ((coordinates 0).1+(coordinates 1).1,(coordinates 0).2+(coordinates 1).2)
  else (2*(coordinates i).1,2*(coordinates i).2)
noncomputable def repaired (i : I) : Point := ((midpointModel i).1,(midpointModel i).2)
private noncomputable def repairedTurn (i j k : I) := area (midpointModel i) (midpointModel j) (midpointModel k)
private noncomputable def repairedWord (i j k : I) := decide (0 < repairedTurn i j k)
private def newOrder : Array I := #[0,1,2,3,5,4,6,7,8,9,10,11,12,13,14,15,16,17,18]
private def newTree := firstLeaf (dropTree 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem midpoint_data :
    (∀i j k,repairedWord i j k=(if ({i,j,k} : Finset I)=changed then !reference i j k else reference i j k)) ∧
    fits newTree newOrder repairedWord ∧ Function.Injective (slot newOrder) ∧
    (∀i : I,slot newOrder i < newTree.size ∧ leafOf newOrder (slot newOrder i)=i) := by decide +kernel

/-- The forced change of the triangle {0,4,5} is attainable in the
literal seed and yields a split presentation of all nineteen positions. -/
theorem midpoint_repair : InSplit repaired univ ∧
    ∀i j k,decide (0 < area (repaired i) (repaired j) (repaired k)) =
      (if ({i,j,k} : Finset I)=changed then !decide (0 < ref i j k) else decide (0 < ref i j k)) := by
  have eq (i j k : I) : area (repaired i) (repaired j) (repaired k) = (repairedTurn i j k : ℝ) := by
    simp [repaired,repairedTurn,area]
  have word (i j k : I) : decide (0 < area (repaired i) (repaired j) (repaired k)) = repairedWord i j k := by
    simp [eq,repairedWord]
  obtain ⟨same,tree,inj,rows⟩:=midpoint_data
  exact ⟨realize tree inj (fun i _=>rows i) word,fun i j k=>(word i j k).trans (same i j k)⟩

#print axioms one_deletion_iff
#print axioms midpoint_repair
end E107SeedSplitRepair
