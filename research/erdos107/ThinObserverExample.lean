import ThinObserverCut
import OpposedTriples

/-! # Nineteen stationary seed points requiring four observers

The integer coordinates and their common angular order come from the
explicit zero-crossing drawing. Two tables of longest positive chains
certify the whole-seed and suffix bounds. The prefix uses the whole table.
All determinant comparisons and rank transitions are checked in the kernel.
-/
namespace E107ThinObserverExample
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open E107ThinObserverCut
open scoped Classical

abbrev ZPoint := ℤ × ℤ
abbrev Seed := Fin 19
abbrev Old := Fin 13
abbrev Label := Fin 32

private def det (a b c : ZPoint) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

private meta def data : TermElabM (Array ZPoint × Array Nat) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok doc := Json.parse (←IO.FS.readFile (dir / "thin_observer_points.json")) | throwError "invalid drawing"
  let .ok ps := doc.getObjValAs? (Array (List Int)) "stationary" | throwError "missing coordinates"
  let .ok order := doc.getObjValAs? (Array Nat) "seed_order" | throwError "missing seed order"
  let .ok cut := doc.getObjValAs? Nat "cut" | throwError "missing cut"
  unless ps.size=32 && order.size=19 && cut=5 && ps.all (fun p=>p.length=2) && order.all (·<19) do
    throwError "unexpected drawing dimensions"
  return (ps.map fun p=>(p[0]!,p[1]!),order)

elab "thinCoordinates%" : term => return toExpr (←data)
private def sources : Array ZPoint × Array Nat := thinCoordinates%

def coordinate (i : Label) : ZPoint := sources.1[i.val]!
def seedLabel (i : Seed) : Label := ⟨sources.2[i.val]!%32,Nat.mod_lt _ (by decide)⟩
def oldLabel (i : Old) : Label := Fin.natAdd 19 i
def zturn (i j k : Label) : ℤ := det (coordinate i) (coordinate j) (coordinate k)
noncomputable def realPoint (i : Label) : Point := ((coordinate i).1,(coordinate i).2)
noncomputable def seed (i : Seed) : Point := realPoint (seedLabel i)
noncomputable def observer (i : Old) : Point := realPoint (oldLabel i)
noncomputable def observers : Finset Point := univ.image observer

private theorem lift_turn (i j k : Label) :
    orient (realPoint i) (realPoint j) (realPoint k) = (zturn i j k : ℝ) := by
  simp [orient,zturn,realPoint,det]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem seed_order : (∀ i j : Seed, seedLabel i=seedLabel j → i=j) ∧
    (∀k : Label,k.val < 19 ↔ ∃i,seedLabel i=k) ∧
    (∀ i j k : Seed, i < j → j < k → zturn (seedLabel i) (seedLabel j) (seedLabel k) ≠ 0) ∧
    (∀o : Old, ∀i j : Seed, i < j → 0 < zturn (oldLabel o) (seedLabel i) (seedLabel j)) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem section_turns : ∀a b : Old, a < b → ∀i : Seed,
    (i.val < 5 → 0 < zturn (oldLabel a) (oldLabel b) (seedLabel i)) ∧
    (5 ≤ i.val → zturn (oldLabel a) (oldLabel b) (seedLabel i) < 0) := by decide +kernel

theorem ordered : OrderedFrom observers seed := by
  intro z hz i j ij
  obtain ⟨l,_,rfl⟩:=mem_image.mp hz
  change 0 < orient (realPoint _) (realPoint _) (realPoint _)
  rw [lift_turn]
  exact_mod_cast seed_order.2.2.2 l i j ij

theorem regular : ∀i j k : Seed, i < j → j < k → orient (seed i) (seed j) (seed k) ≠ 0 := by
  intro i j k ij jk
  dsimp only [seed];rw [lift_turn]
  exact_mod_cast seed_order.2.2.1 i j k ij jk

theorem prefix_sign {a b : Old} (ab : a < b) (i : Seed) (left : i.val < 5) :
    0 < orient (observer a) (observer b) (seed i) := by
  dsimp only [observer,seed];rw [lift_turn]
  exact_mod_cast (section_turns a b ab i).1 left

theorem suffix_sign {a b : Old} (ab : a < b) (i : Seed) (right : 5 ≤ i.val) :
    orient (observer a) (observer b) (seed i) < 0 := by
  dsimp only [observer,seed];rw [lift_turn]
  exact_mod_cast (section_turns a b ab i).2 right

theorem separates : Separates observers seed 5 := by
  intro x hx y hy ne i j low high
  obtain ⟨a,_,rfl⟩:=mem_image.mp hx
  obtain ⟨b,_,rfl⟩:=mem_image.mp hy
  rcases lt_or_gt_of_ne (fun eq=>ne (congrArg observer eq)) with ab|ba
  · exact mul_neg_of_pos_of_neg (prefix_sign ab _ low) (suffix_sign ab _ high)
  · have eq (z : Point) : orient (observer a) (observer b) z= -orient (observer b) (observer a) z := by unfold orient;ring
    rw [eq,eq (seed j),neg_mul_neg]
    exact mul_neg_of_pos_of_neg (prefix_sign ba _ low) (suffix_sign ba _ high)

-- Three bits per ordered pair suffice for every stored length.
private def packRanks (ps : Array ZPoint) (start : Nat) : Nat := Id.run do
  let mut table := Array.replicate 361 0
  let mut code := 0
  for j in [start:19] do
    for i in [start:j] do
      let mut length := 2
      for h in [start:i] do
        if 0 < det ps[h]! ps[i]! ps[j]! then length:=max length (table[19*h+i]!+1)
      table:=table.set! (19*i+j) length
      code:=code ||| (length <<< (3*(19*i+j)))
  return code

elab "thinRanks%" : term => do
  let (ps,order) ← data
  let selected := order.map (fun i => ps[i]!)
  return toExpr (packRanks selected 0,packRanks selected 5)

private def ranks : Nat × Nat := thinRanks%
private def rank (suffix : Bool) (i j : Seed) : Nat :=
  ((if suffix then ranks.2 else ranks.1) >>> (3*(19*i.val+j.val)))%8

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem rank_check :
    (∀i j : Seed,i < j → 2 ≤ rank false i j ∧ rank false i j < 6 ∧
      (j.val < 5 → rank false i j < 4) ∧ (5 ≤ i.val → 2 ≤ rank true i j ∧ rank true i j < 4)) ∧
    (∀i j k : Seed,i < j → j < k → 0 < zturn (seedLabel i) (seedLabel j) (seedLabel k) →
      rank false i j < rank false j k ∧ (5 ≤ i.val → rank true i j < rank true j k)) := by decide +kernel

private theorem no_cup_of_rank {B : Finset Seed} {k : ℕ} (len : Seed→Seed→ℕ)
    (bounds : ∀i∈B,∀j∈B,i < j → 2 ≤ len i j ∧ len i j < k+2)
    (increase : ∀i∈B,∀j∈B,∀l∈B,i < j → j < l → 0 < orient (seed i) (seed j) (seed l) → len i j < len j l) :
    ¬HasCup seed B (k+2) := by
  rintro ⟨T,subset,size,cup⟩
  let f := T.orderEmbOfFin size
  have mem (i : Fin (k+2)) : f i ∈ T := T.orderEmbOfFin_mem size i
  have pair (i : Fin (k+1)) : 2 ≤ len (f i.castSucc) (f i.succ) ∧ len (f i.castSucc) (f i.succ) < k+2 := bounds _ (subset (mem i.castSucc)) _ (subset (mem i.succ))
    (f.strictMono (Fin.castSucc_lt_succ (i:=i)))
  let g (i : Fin (k+1)) : Fin k := ⟨len (f i.castSucc) (f i.succ)-2, by have := pair i;omega⟩
  have mono : StrictMono g := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    have first := f.strictMono (Fin.castSucc_lt_succ (i:=i.castSucc))
    have second := f.strictMono (Fin.castSucc_lt_succ (i:=i.succ))
    have turn:=cup _ (mem i.castSucc.castSucc) _ (mem i.castSucc.succ) _ (mem i.succ.succ) first second
    have gt:=increase _ (subset (mem _)) _ (subset (mem _)) _ (subset (mem _)) first second turn
    change len (f i.castSucc.castSucc) (f i.castSucc.succ)-2 < len (f i.succ.castSucc) (f i.succ.succ)-2
    have lo := (pair i.castSucc).1
    simp only [Fin.succ_castSucc] at *
    omega)
  have h:=Fintype.card_le_of_injective g mono.injective
  simp at h

private theorem better {i j k : Seed} (ij : i < j) (jk : j < k) (turn : 0 < orient (seed i) (seed j) (seed k)) :
    rank false i j < rank false j k ∧ (5 ≤ i.val → rank true i j < rank true j k) := by
  apply rank_check.2 i j k ij jk
  dsimp only [seed] at turn;rw [lift_turn] at turn
  exact_mod_cast turn

theorem no_six : ¬HasCup seed univ 6 :=
  no_cup_of_rank (k:=4) (rank false)
    (fun i _ j _ ij => ⟨(rank_check.1 i j ij).1,(rank_check.1 i j ij).2.1⟩)
    (fun _ _ _ _ _ _ ij jk h=>(better ij jk h).1)

theorem no_four_left : ¬HasCup seed (leftBlock 19 5) 4 :=
  no_cup_of_rank (k:=2) (rank false)
    (fun i _ j hj ij=>⟨(rank_check.1 i j ij).1,(rank_check.1 i j ij).2.2.1 ((mem_filter.mp hj).2)⟩)
    (fun _ _ _ _ _ _ ij jk h=>(better ij jk h).1)

theorem no_four_right : ¬HasCup seed (rightBlock 19 5) 4 :=
  no_cup_of_rank (k:=2) (rank true)
    (fun i hi j _ ij=>(rank_check.1 i j ij).2.2.2 ((mem_filter.mp hi).2))
    (fun _ hi _ _ _ _ ij jk h=>(better ij jk h).2 ((mem_filter.mp hi).2))

/-- Every stationary seven-set in convex position that uses an opposite-side
point in this drawing uses at least four of them. -/
theorem needs_four {H : Finset Point} (cover : H ⊆ observers ∪ univ.image seed)
    (seven : H.card=7) (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point))
    (old : (H ∩ observers).Nonempty) : 4 ≤ (H ∩ observers).card :=
  mixed_needs_four ordered separates regular ind cover seven old no_six no_four_left no_four_right

def leftLabels : Fin 3 → Seed := ![2,3,4]
def rightLabels : Fin 3 → Seed := ![5,6,7]

set_option maxHeartbeats 0 in
private theorem triple_data :
    StrictMono leftLabels ∧ StrictMono rightLabels ∧
    (∀i,(leftLabels i).val < 5) ∧ (∀i,5 ≤ (rightLabels i).val) ∧
    0 < zturn (seedLabel (leftLabels 0)) (seedLabel (leftLabels 1)) (seedLabel (leftLabels 2)) ∧
    0 < zturn (seedLabel (rightLabels 0)) (seedLabel (rightLabels 1)) (seedLabel (rightLabels 2)) ∧
    (∀i j k : Old,i < j → j < k → zturn (oldLabel i) (oldLabel j) (oldLabel k) ≠ 0) := by decide +kernel

/-- Every selection of seven of the thirteen opposite-side points supplies
four that join one of the two fixed triples into a convex heptagon. -/
theorem every_seven (e : Fin 7 ↪o Old) :
    ∃ f : Fin 4 ↪o Fin 7,
      ConvexIndependent ℝ (E107OpposedTriples.joined (seed ∘ leftLabels) ((observer ∘ e) ∘ f)) ∨
      ConvexIndependent ℝ (E107OpposedTriples.joined (seed ∘ rightLabels) (((observer ∘ e) ∘ f) ∘ Fin.rev)) := by
  obtain ⟨ml,mr,low,high,lq,rq,gp⟩:=triple_data
  apply E107OpposedTriples.three_with_four
  · dsimp only [Function.comp_apply,seed];rw [lift_turn];exact_mod_cast lq
  · dsimp only [Function.comp_apply,seed];rw [lift_turn];exact_mod_cast rq
  · intro k i j ij
    exact ordered _ (mem_image_of_mem observer (mem_univ (e k))) _ _ (ml ij)
  · intro k i j ij
    exact ordered _ (mem_image_of_mem observer (mem_univ (e k))) _ _ (mr ij)
  · intro k i j ij
    have eq : orient (seed (leftLabels k)) (observer (e i)) (observer (e j)) =
        orient (observer (e i)) (observer (e j)) (seed (leftLabels k)) := by unfold orient;ring
    exact eq.trans_gt (prefix_sign (e.strictMono ij) _ (low k))
  · intro k i j ij
    have eq : orient (seed (rightLabels k)) (observer (e i.rev)) (observer (e j.rev)) =
        -orient (observer (e j.rev)) (observer (e i.rev)) (seed (rightLabels k)) := by unfold orient;ring
    exact eq.trans_gt (neg_pos.mpr (suffix_sign (e.strictMono (Fin.rev_lt_rev.mpr ij)) _ (high k)))
  · intro i j k ij jk
    dsimp only [Function.comp_apply,observer];rw [lift_turn]
    exact_mod_cast gp _ _ _ (e.strictMono ij) (e.strictMono jk)

#print axioms ordered
#print axioms separates
#print axioms needs_four
#print axioms every_seven
end E107ThinObserverExample
