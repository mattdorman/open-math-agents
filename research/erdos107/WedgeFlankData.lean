import WedgeChainCriterion
import FiniteQuartetExclusion

/-! # Coordinates of the asymmetric common-wedge drawing

The two anchors and seventeen upper points have a common 14|5 ray
order from thirteen lower observers. All observers are in one exterior
wedge of a six-cap avoiding the angular inversion. The four positive
flank vertices are outside the cap and the swapped pair.
-/
namespace E107WedgeFlankData
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open E107OpposedTriples E107WedgeChainCriterion E107CommonSixCap E107ThinObserverCut
open scoped Classical
abbrev Label := Fin 32
abbrev Seed := Fin 19
abbrev Old := Fin 13
abbrev ZPoint := ℤ×ℤ

def detZ (a b c : ZPoint) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

meta def readDrawing : TermElabM (Array ZPoint × Array Nat) := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok doc := Json.parse (←IO.FS.readFile (dir / "wedge_asymmetric_points.json")) | throwError "invalid drawing"
  let .ok ps := doc.getObjValAs? (Array (List Int)) "stationary" | throwError "missing points"
  let .ok ranks := doc.getObjValAs? (Array Nat) "seed_order" | throwError "missing ray order"
  let .ok cut := doc.getObjValAs? Nat "cut" | throwError "missing ray cut"
  unless ps.size=32 && ps.all (fun p=>p.length=2) && ranks.size=19 && ranks.all (·<19) && cut=14 do
    throwError "unexpected dimensions"
  return (ps.map (fun p=>(p[0]!,p[1]!)),ranks)

elab "wedgeDrawing%" : term => return toExpr (←readDrawing)
private def data : Array ZPoint × Array Nat := wedgeDrawing%

def coordinate (i : Label) := data.1[i.val]!
def seedLabel (i : Seed) : Label := ⟨data.2[i.val]!%32, Nat.mod_lt _ (by decide)⟩
def oldLabel (i : Old) : Label := Fin.natAdd 19 i
def zturn (i j k : Label) := detZ (coordinate i) (coordinate j) (coordinate k)
noncomputable def point (i : Label) : Point := ((coordinate i).1,(coordinate i).2)
noncomputable def seed (i : Seed) := point (seedLabel i)
noncomputable def old (i : Old) := point (oldLabel i)
def capLabel (i : Fin 6) : Label := ⟨13+i.val,by omega⟩
noncomputable def cap (i : Fin 6) := point (capLabel i)

theorem cast_turn (a b c : Label) : orient (point a) (point b) (point c)=(zturn a b c:ℝ) := by
  change ((↑(coordinate b).1:ℝ)-(coordinate a).1)*((↑(coordinate c).2:ℝ)-(coordinate a).2)-
    ((↑(coordinate b).2:ℝ)-(coordinate a).2)*((↑(coordinate c).1:ℝ)-(coordinate a).1)=_
  simp only [zturn,detZ,Int.cast_sub,Int.cast_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem input_signs :
    (∀i j k : Label, i<j → j<k → zturn i j k≠0) ∧
    (∀o : Old,∀i j : Seed, i<j → 0<zturn (oldLabel o) (seedLabel i) (seedLabel j)) ∧
    (∀a b : Old,a<b → ∀i : Seed,
      (i.val < 14 → 0<zturn (seedLabel i) (oldLabel a) (oldLabel b)) ∧
      (14 ≤ i.val → 0<zturn (seedLabel i) (oldLabel b) (oldLabel a))) ∧
    (∀i j k : Seed,i<j → j<k → zturn (seedLabel i) (seedLabel j) (seedLabel k)≠0) := by decide +kernel

theorem ordered (j : Old) : sees (old j) seed := by
  intro a b ab
  change 0<orient (point _) (point _) (point _)
  rw [cast_turn];exact_mod_cast input_signs.2.1 _ _ _ ab

theorem front (i : Seed) (hi : i.val < 14) : sees (seed i) old := by
  intro a b ab
  change 0<orient (point _) (point _) (point _)
  rw [cast_turn];exact_mod_cast (input_signs.2.2.1 _ _ ab i).1 hi

theorem back (i : Seed) (hi : 14 ≤ i.val) : sees (seed i) (old ∘ Fin.rev) := by
  intro a b ab
  change 0<orient (point _) (point _) (point _)
  rw [cast_turn];exact_mod_cast (input_signs.2.2.1 _ _ (Fin.rev_lt_rev.mpr ab) i).2 hi

theorem seed_regular (i j k : Seed) (ij:i<j) (jk:j<k) : orient (seed i) (seed j) (seed k)≠0 := by
  unfold seed;rw [cast_turn];exact_mod_cast input_signs.2.2.2 _ _ _ ij jk

theorem old_regular (i j k : Old) (ij:i<j) (jk:j<k) : orient (old i) (old j) (old k)≠0 := by
  unfold old;rw [cast_turn]
  exact_mod_cast input_signs.1 _ _ _ (show oldLabel i<oldLabel j from Nat.add_lt_add_left ij 19)
    (show oldLabel j<oldLabel k from Nat.add_lt_add_left jk 19)

def flank : Fin 4→Seed := ![2,3,5,6]
def wedgePair : Fin 2→Seed := ![16,18]

set_option maxHeartbeats 0 in
private theorem frame_data : StrictMono flank ∧ StrictMono wedgePair ∧
    (∀i,(flank i).val<14) ∧ (∀i,14 ≤ (wedgePair i).val) ∧
    (∀i j k : Fin 4,i<j → j<k → 0<zturn (seedLabel (flank i)) (seedLabel (flank j)) (seedLabel (flank k))) := by
  decide +kernel

theorem left_four : ∃ e : Fin 4 ↪o Seed, (∀ i, (e i).val < 14) ∧ Positive (seed ∘ e) := by
  refine ⟨OrderEmbedding.ofStrictMono flank frame_data.1,frame_data.2.2.1,?_⟩
  intro i j k ij jk
  change 0<orient (point _) (point _) (point _)
  rw [cast_turn];exact_mod_cast frame_data.2.2.2.2 _ _ _ ij jk

theorem right_pair : ∃ e : Fin 2 ↪o Seed, ∀ i, 14 ≤ (e i).val :=
  ⟨OrderEmbedding.ofStrictMono wedgePair frame_data.2.1,frame_data.2.2.2.1⟩

set_option maxHeartbeats 0 in
private theorem wedge_data :
    (∀i j k : Fin 6,i<j → j<k → zturn (capLabel i) (capLabel j) (capLabel k)<0) ∧
    (∀i : Fin 6,0<zturn 0 1 (capLabel i)) ∧
    (∀i : Fin 6,zturn 0 1 (capLabel 5) ≤ zturn 0 1 (capLabel i)) ∧
    (∀i : Old,zturn 0 1 (oldLabel i)<0 ∧ 0<zturn (capLabel 3) (capLabel 4) (oldLabel i) ∧
      0<zturn (capLabel 4) (capLabel 5) (oldLabel i)) := by decide +kernel

/-- All thirteen points are below the original chord and occupy wedge zero
at the lowest vertex of this same six-cap. -/
theorem heavy_wedge : E107StationaryChains.Negative cap ∧
    (∀i,0<orient (point 0) (point 1) (cap i)) ∧
    (∀i,orient (point 0) (point 1) (cap 5) ≤ orient (point 0) (point 1) (cap i)) ∧
    ∀ i,orient (point 0) (point 1) (old i)<0 ∧ InWedge cap 5 0 (old i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k ij jk;unfold cap;rw [cast_turn];exact_mod_cast wedge_data.1 _ _ _ ij jk
  · intro i;unfold cap;rw [cast_turn];exact_mod_cast wedge_data.2.1 i
  · intro i;unfold cap;rw [cast_turn,cast_turn];exact_mod_cast wedge_data.2.2.1 i
  · intro i
    change orient (point _) (point _) (point _) < 0 ∧
      0 < orient (point (capLabel 3)) (point (capLabel 4)) (point (oldLabel i)) ∧
      0 < orient (point (capLabel 4)) (point (capLabel 5)) (point (oldLabel i))
    simp only [cast_turn]
    exact_mod_cast wedge_data.2.2.2 i

-- Longest positive chains ending on each pair in the full ray order.
private def rankTable (xs : Array ZPoint) : Nat := Id.run do
  let mut lengths := Array.replicate (19*19) 0
  let mut bits := 0
  for j in [:19] do
    for k in [j+1:19] do
      let mut best := 2
      for i in [:j] do
        if 0<detZ xs[i]! xs[j]! xs[k]! then best:=max best (lengths[19*i+j]!+1)
      lengths:=lengths.set! (19*j+k) best
      bits:=bits ||| (best <<< (3*(19*j+k)))
  return bits

elab "asymmetricRanks%" : term => do
  let (xs,ids)←readDrawing
  return toExpr (rankTable (ids.map fun i=>xs[i]!))

private def packedRanks : Nat := asymmetricRanks%
private def rank (i j : Seed) := (packedRanks >>> (3*(19*i.val+j.val)))%8

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem ranks :
    (∀i j : Seed,i<j → 2≤rank i j ∧ rank i j<6 ∧ (j.val<14 → rank i j<5)) ∧
    (∀i j k : Seed,i<j → j<k → 0<zturn (seedLabel i) (seedLabel j) (seedLabel k) → rank i j<rank j k) ∧
    (∀i j k : Seed,14 ≤ i.val → i<j → j<k → zturn (seedLabel i) (seedLabel j) (seedLabel k)<0) := by decide +kernel

private theorem growth (i j k : Seed) (ij : i<j) (jk : j<k) (pos : 0<orient (seed i) (seed j) (seed k)) :
    rank i j<rank j k := by
  apply ranks.2.1 _ _ _ ij jk
  unfold seed at pos;rw [cast_turn] at pos;exact_mod_cast pos

theorem no_six : ¬HasCup seed univ 6 := E107FiniteQuartetExclusion.no_cup_of_rank seed (k:=4) rank
  (fun _ _ _ _ ij=>⟨(ranks.1 _ _ ij).1,(ranks.1 _ _ ij).2.1⟩)
  (fun _ _ _ _ _ _ ij jk pos=>growth _ _ _ ij jk pos)

theorem left_short : ¬HasCup seed (leftBlock 19 14) 5 := E107FiniteQuartetExclusion.no_cup_of_rank seed (k:=3) rank
  (fun _ _ _ hj ij=>⟨(ranks.1 _ _ ij).1,(ranks.1 _ _ ij).2.2 (mem_filter.mp hj).2⟩)
  (fun _ _ _ _ _ _ ij jk pos=>growth _ _ _ ij jk pos)

theorem right_short : ¬HasCup seed (rightBlock 19 14) 3 := by
  rintro ⟨T,sub,size,positive⟩
  let e:=T.orderEmbOfFin size
  have mem i := T.orderEmbOfFin_mem size i
  have one := e.strictMono (by decide : (0:Fin 3)<1)
  have two := e.strictMono (by decide : (1:Fin 3)<2)
  have turn:=positive _ (mem 0) _ (mem 1) _ (mem 2) one two
  unfold seed at turn;rw [cast_turn] at turn
  have neg:=ranks.2.2 _ _ _ (mem_filter.mp (sub (mem 0))).2 one two
  exact neg.not_gt (by exact_mod_cast turn)

#print axioms heavy_wedge
#print axioms left_four
#print axioms no_six
#print axioms left_short
#print axioms right_short
end E107WedgeFlankData
