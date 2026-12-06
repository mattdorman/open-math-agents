import WedgeFlankData

/-! # Sharp five-observer wedge forcing in the 33-point example

A checked quartet mask rules out every seed heptagon and every
four-vertex extension of the original anchor edge. The two-block theorem
then describes all restrictions of the thirteen observers, including a
four-observer restriction with no stationary seven.
-/
namespace E107WedgeFlankExample
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open E107WedgeChainCriterion E107WedgeFlankData E107FiniteQuartetExclusion
open E107OldChainCriterion (HasSeven)
open scoped Classical

private def masksOf (ps : Array ZPoint) : Array Nat := Id.run do
  let mut rows := #[]
  for i in [:19] do
    for j in [:19] do
      let mut row := 0
      if i<j then
        let a:=ps[i]!
        let b:=ps[j]!
        for k in [j+1:19] do
          let c:=ps[k]!
          let abc:=detZ a b c
          for l in [k+1:19] do
            let d:=ps[l]!
            if abc*detZ a b d*detZ a c d*detZ b c d<0 then
              row:=row ||| (1 <<< (19*k+l))
      rows:=rows.push row
  return rows

elab "asymmetricBad%" : term => do
  let (ps,order)←readDrawing
  return toExpr (masksOf (order.map (fun i=>ps[i]!)))

private def rows : Array Nat := asymmetricBad%
private def bad (i j k : Seed) : ℕ := rows[19*i.val+j.val]! >>> (19*k.val)
private def tri (i j k : Seed) := zturn (seedLabel i) (seedLabel j) (seedLabel k)
private def quartet (i j k l : Seed) := tri i j k*tri i j l*tri i k l*tri j k l

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem masks_valid : ∀i j : Seed,i<j → ∀k,j<k → ∀l,k<l →
    (bad i j k).testBit l.val=true → quartet i j k l<0 := by decide +kernel

private theorem valid (i j k l : Seed) (ij : i<j) (jk : j<k) (kl : k<l)
    (reject : (bad i j k).testBit l.val=true) :
    E107QuartetNecessity.four (seed i) (seed j) (seed k) (seed l)<0 := by
  have eq : E107QuartetNecessity.four (seed i) (seed j) (seed k) (seed l) = (quartet i j k l : ℝ) := by
    simp only [E107QuartetNecessity.four,seed,cast_turn,quartet,tri,Int.cast_mul]
  rw [eq]
  exact_mod_cast masks_valid _ _ ij _ jk _ kl reject

private def upper := (List.finRange 19).filter (fun i=>decide (2 ≤ i.val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem exhausted : search bad 7 [] (List.finRange 19)=false ∧ search bad 4 [0,1] upper=false := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem distinct_x : ∀ i j : Seed,(coordinate (seedLabel i)).1=(coordinate (seedLabel j)).1 → i=j := by decide +kernel

theorem seed_alone : ¬HasSeven (univ.image seed) := by
  have inj : Function.Injective seed := by
    intro i j same
    have eq := congrArg Prod.fst same
    change ((coordinate (seedLabel i)).1:ℝ)=((coordinate (seedLabel j)).1:ℝ) at eq
    exact distinct_x _ _ (by exact_mod_cast eq)
  exact no_seven inj valid exhausted.1

/-- No four of the seventeen form even a convex six with both anchors. -/
theorem no_supported_six (U : Finset Seed) (size : U.card=4) (head : ∀i∈U,2 ≤ i.val) :
    ¬ConvexIndependent ℝ ((↑):↥((insert (seed 0) (insert (seed 1) (U.image seed)) : Finset Point):Set Point)→Point) := by
  apply excludes valid [0,1] upper exhausted.2 U size
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp
  · intro i hi;exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi))
  · intro i hi;exact List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true (head i hi)⟩

theorem frame : FourTwo seed old 14 := ⟨ordered,front,back,left_four,right_pair,seed_regular,old_regular,
  seed_alone,no_six,left_short,right_short⟩

theorem all_subsets (A : Finset Old) : HasSeven (A.image old ∪ univ.image seed) ↔ HasThreeOrFive old A :=
  seven_iff_three_or_five frame A

/-- Every choice of five among the thirteen in the same cap wedge suffices. -/
theorem every_five (A : Finset Old) (enough : 5 ≤ A.card) : HasSeven (A.image old ∪ univ.image seed) :=
  (all_subsets A).mpr (chain_of_five enough old_regular)

def shortSet : Finset Old := {1,3,4,5}

private theorem short_size : shortSet.card=4 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem short_signs : ∀i∈shortSet,∀j∈shortSet,∀k∈shortSet,i<j → j<k →
    zturn (oldLabel i) (oldLabel j) (oldLabel k)<0 := by decide +kernel

/-- These four observers, all seventeen upper points and the two stationary
anchors contain no convex heptagon. -/
theorem four_can_fail : ¬HasSeven (shortSet.image old ∪ univ.image seed) := by
  intro yes
  rcases (all_subsets shortSet).mp yes with ⟨e,inside,pos⟩|⟨e,inside,_⟩
  · have a := e.strictMono (by decide : (0:Fin 3)<1)
    have b := e.strictMono (by decide : (1:Fin 3)<2)
    have oldSign := pos 0 1 2 (by decide) (by decide)
    change 0<orient (point _) (point _) (point _) at oldSign
    rw [cast_turn] at oldSign
    exact (short_signs _ (inside 0) _ (inside 1) _ (inside 2) a b).not_gt (by exact_mod_cast oldSign)
  · have sub : univ.image e ⊆ shortSet := by
      intro v hv;obtain ⟨i,_,rfl⟩ := mem_image.mp hv;exact inside i
    have bound := card_le_card sub
    rw [card_image_of_injective _ e.injective,short_size] at bound
    simp at bound

#print axioms seed_alone
#print axioms no_supported_six
#print axioms all_subsets
#print axioms every_five
#print axioms four_can_fail
end E107WedgeFlankExample
