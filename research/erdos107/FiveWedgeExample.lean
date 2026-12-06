import FiveObserverFrames
import CommonSixObservers

/-! # Five selected observers in one wedge with two different cuts

The seed has an interior angular swap at position eight. The six-cap on
labels 13 through 18 is common to the two deletions. All thirteen old
points see the two wedge edges starting at 16 and 17. The three flank
views use two triples and one quadruple. Their signs, the wedge, and
every old selection are checked on the same integer drawing.
-/
namespace E107FiveWedgeExample
open Finset Lean Elab Term E107MutationSaturation E107OpposedTriples E107OldChainCriterion
open E107FiveObserverFrames
open scoped Classical

abbrev Label := Fin 32
abbrev Seed := Fin 19
abbrev Old := Fin 13
abbrev ZPoint := ℤ × ℤ

elab "fiveWedgeData%" : term => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok j := Json.parse (←IO.FS.readFile (dir / "five_wedge_frame_points.json")) | throwError "invalid drawing"
  let .ok points := j.getObjValAs? (Array (List Int)) "stationary" | throwError "missing points"
  unless points.size = 32 && points.all (fun p=>p.length=2) do throwError "unexpected drawing"
  return toExpr (points.map fun p=>(p[0]!,p[1]!))

private def coordinates : Array ZPoint := fiveWedgeData%
def coordinate (i : Label) := coordinates[i.val]!
def det (p q r : ZPoint) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def signAt (i j k : Label) := det (coordinate i) (coordinate j) (coordinate k)
noncomputable def point (i : Label) : Point := ((coordinate i).1,(coordinate i).2)
def oldLabel : Old → Label := Fin.natAdd 19
def capLabel (i : Fin 6) : Label := ⟨13+i.val,by omega⟩
def early : Fin 3 → Label := ![1,4,6]
def middle : Fin 4 → Label := ![7,5,9,11]
def late : Fin 3 → Label := ![15,13,18]
def middleRank : Old ↪ Old :=
  ⟨![8,9,10,11,12,3,4,5,6,7,0,1,2],by decide +kernel⟩
noncomputable def seed (i : Seed) := point (Fin.castLE (by decide) i)
noncomputable def old (i : Old) := point (oldLabel i)
noncomputable def cap (i : Fin 6) := point (capLabel i)

theorem lift (i j k : Label) : orient (point i) (point j) (point k) = (signAt i j k : ℝ) := by
  simp only [point,orient,signAt,det,Int.cast_sub,Int.cast_mul]

private def up (i j k : Label) := 0 < signAt i j k
private def upward {n} (s : Fin n → Label) := ∀i j k, i<j → j<k → up (s i) (s j) (s k)
private def watch {n} (eye : Label) (s : Fin n → Label) := ∀i j, i<j → up eye (s i) (s j)
private instance {n} (s : Fin n → Label) : Decidable (upward s) := by unfold upward up; infer_instance
private instance {n} (eye : Label) (s : Fin n → Label) : Decidable (watch eye s) := by unfold watch up; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem angles : upward early ∧ upward late ∧ upward middle ∧
    (∀ i : Old, watch (oldLabel i) early ∧ watch (oldLabel i) late ∧ watch (oldLabel i) middle) ∧
    (∀ k, watch (early k) oldLabel) ∧ (∀ k, watch (late k) (oldLabel ∘ Fin.rev)) ∧
    (∀s i j, middleRank i < middleRank j → 0 < signAt (middle s) (oldLabel i) (oldLabel j)) ∧
    (∀ i j k : Old, i<j → j<k → signAt (oldLabel i) (oldLabel j) (oldLabel k)≠0) := by decide +kernel

private theorem height {i j k} (h : up i j k) : 0 < orient (point i) (point j) (point k) := by
  rw [lift]; exact_mod_cast h
private theorem pos {n} {s : Fin n → Label} (h : upward s) : Positive (point ∘ s) :=
  fun _ _ _ ab bc => height (h _ _ _ ab bc)
private theorem rays {n} {s : Fin n → Label} {i} (h : watch i s) : sees (point i) (point ∘ s) :=
  fun _ _ ab => height (h _ _ ab)

set_option maxHeartbeats 0 in
private theorem sector : (∀i j k : Fin 6, i<j → j<k → signAt (capLabel i) (capLabel j) (capLabel k)<0) ∧
    (∀i, 0 < signAt 0 1 (capLabel i) ∧ signAt 0 1 (capLabel 5) ≤ signAt 0 1 (capLabel i)) ∧
    (∀i : Old, signAt 0 1 (oldLabel i)<0 ∧ 0 < signAt (capLabel 3) (capLabel 4) (oldLabel i) ∧
      0 < signAt (capLabel 4) (capLabel 5) (oldLabel i)) := by decide +kernel

theorem shared_wedge : E107StationaryChains.Negative cap ∧
    (∀ i, 0 < orient (point 0) (point 1) (cap i) ∧
      orient (point 0) (point 1) (cap 5) ≤ orient (point 0) (point 1) (cap i)) ∧
    ∀i, orient (point 0) (point 1) (old i)<0 ∧ E107CommonSixCap.InWedge cap 5 0 (old i) := by
  obtain ⟨ng,hi,wed⟩ := sector
  refine ⟨fun i j k ij jk=>?_,fun i=>?_,fun i=>?_⟩
  · dsimp only [cap];rw [lift];exact_mod_cast ng i j k ij jk
  · dsimp only [cap];rw [lift,lift];exact_mod_cast hi i
  · change orient (point 0) (point 1) (point (oldLabel i)) < 0 ∧
      0 < orient (cap 3) (cap 4) (point (oldLabel i)) ∧
      0 < orient (cap 4) (cap 5) (point (oldLabel i))
    dsimp only [cap];rw [lift,lift,lift]; exact_mod_cast wed i

/-- Every selected five in this literal heavy wedge force a stationary
convex heptagon with the two anchors and seventeen available side labels. -/
theorem every_five (e : Fin 5 ↪o Old) : HasSeven (univ.image seed ∪ univ.image (old ∘ e)) := by
  obtain ⟨p,q,w,o,pv,qv,mv,rg⟩ := angles
  have member (i : Label) (lt : i.val<19) : point i ∈ univ.image seed := by
    have eq : Fin.castLE (by decide : 19≤32) (⟨i.val,lt⟩ : Seed)=i := Fin.ext rfl
    exact mem_image.mpr ⟨⟨i.val,lt⟩,mem_univ _,congrArg point eq⟩
  have seed_indices : (∀i, (early i).val<19) ∧ (∀i,(late i).val<19) ∧ (∀i,(middle i).val<19) := by decide +kernel
  apply every_five_of_three_views (S:=univ.image seed ∪ univ.image (old ∘ e)) (point ∘ early) (point ∘ late) (point ∘ middle) old middleRank
    (pos p) (pos q) (pos w) (fun i=>rays (o i).1) (fun i=>rays (o i).2.1) (fun i=>rays (o i).2.2)
    (fun i=>rays (pv i)) (fun i=>rays (qv i)) (fun s i j lt=>height (mv s i j lt)) _ e
    (fun i=>mem_union_left _ (member _ (seed_indices.1 i)))
    (fun i=>mem_union_left _ (member _ (seed_indices.2.1 i)))
    (fun i=>mem_union_left _ (member _ (seed_indices.2.2 i)))
    (fun i=>mem_union_right _ (mem_image_of_mem (old ∘ e) (mem_univ i)))
  intro i j k ij jk
  dsimp only [old];rw [lift];exact_mod_cast rg i j k ij jk

#print axioms shared_wedge
#print axioms every_five
end E107FiveWedgeExample
