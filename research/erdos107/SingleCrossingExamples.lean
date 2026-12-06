import FiniteQuartetExclusion
import ZeroCrossingData
import ZeroCrossingTwins

/-! # All possible singleton crossings can avoid a convex seven

One fixed configuration of two anchors and seventeen flanks has the
stationary signature of the thirteen-observer wall. Sixteen alternative
positions of one opposite observer realize every feasible singleton
crossing, and each of the resulting twenty-point sets avoids seven.
-/
namespace E107SingleCrossingExamples
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open E107OldChainCriterion (HasSeven)
open E107FiniteQuartetExclusion (no_seven search)
open scoped Classical

abbrev Case := Fin 16
abbrev I := Fin 20
abbrev ZPoint := ℤ × ℤ

private meta def drawingData : TermElabM Json := do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok j := Json.parse (←IO.FS.readFile (dir / "single_crossing_examples.json"))
    | throwError "invalid point data"
  return j

private meta def pointsAt (key : String) (size : Nat) : TermElabM (Array ZPoint) := do
  let .ok ps := (←drawingData).getObjValAs? (Array (List Int)) key | throwError "missing points"
  unless ps.size=size && ps.all (fun p=>p.length=2) do throwError "incorrect point array"
  return ps.map fun p=>(p[0]!,p[1]!)

elab "oneCrossSeed%" : term => do return toExpr (←pointsAt "seed" 19)
elab "oneCrossOld%" : term => do return toExpr (←pointsAt "observers" 16)
elab "oneCrossArray%" k:str : term => do
  let .ok a := (←drawingData).getObjValAs? (Array (Array Nat)) k.getString | throwError "missing table"
  return toExpr a

private def rawSeed : Array ZPoint := oneCrossSeed%
private def rawOld : Array ZPoint := oneCrossOld%
private def orders : Array (Array Nat) := oneCrossArray% "orders"
private def lengths : Array (Array Nat) := oneCrossArray% "ranks"

private def seedZ (i : Fin 19) : ZPoint := rawSeed[i.val]!
private def oldZ (s : Case) : ZPoint := rawOld[s.val]!
private def atZ (s : Case) : I→ZPoint := Fin.snoc seedZ (oldZ s)
private def rankIndex (s : Case) (i : Fin 19) : Fin 19 := Fin.ofNat 19 ((orders[s.val]!)[i.val]!)
private def rank (s : Case) (i j : Fin 19) := ((lengths[s.val]!)[j.val]! >>> (3*i.val)) % 8

noncomputable def base (i : Fin 19) : Point := ((seedZ i).1,(seedZ i).2)
noncomputable def observer (s : Case) : Point := ((oldZ s).1,(oldZ s).2)
noncomputable def point (s : Case) (i : I) : Point := ((atZ s i).1,(atZ s i).2)

@[simp] private theorem at_seed (s : Case) (i : Fin 19) : point s i.castSucc=base i := by
  simp only [point,atZ,Fin.snoc_castSucc,base]

@[simp] private theorem at_observer (s : Case) : point s (Fin.last 19)=observer s := by
  simp only [point,atZ,Fin.snoc_last,observer]

def crossed (s : Case) : I := if s.val < 3 then Fin.ofNat 20 (2+s.val) else Fin.ofNat 20 (3+s.val)

private def det (a b c : ZPoint) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
private def turn (s : Case) (i j k : I) := det (atZ s i) (atZ s j) (atZ s k)
private def seedTurn (i j k : Fin 19) := det (seedZ i) (seedZ j) (seedZ k)
private def seedQuad (i j k l : Fin 19) :=
  seedTurn i j k*seedTurn i j l*seedTurn i k l*seedTurn j k l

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
          let abc:=det a b c
          for l in [k+1:19] do
            let d:=ps[l]!
            if abc*det a b d*det a c d*det b c d<0 then row:=row ||| (1 <<< (19*k+l))
      rows:=rows.push row
  return rows

elab "oneCrossSeedMasks%" : term => do return toExpr (masksOf (←pointsAt "seed" 19))
private def rows : Array Nat := oneCrossSeedMasks%
private def bad (i j k : Fin 19) := rows[19*i.val+j.val]! >>> (19*k.val)

set_option maxHeartbeats 0
set_option maxRecDepth 70000
set_option Elab.async false

private theorem marks : ∀ i j : Fin 19, i<j → ∀ k, j<k → ∀ l, k<l →
    (bad i j k).testBit l.val=true → seedQuad i j k l<0 := by decide +kernel

private theorem exhausted : search bad 7 [] (List.finRange 19) = false := by decide +kernel

private theorem seed_data :
    (∀ i j : Fin 19, seedZ i=seedZ j → i=j) ∧
    (∀ i j k : Fin 19, i≠j → i≠k → j≠k → seedTurn i j k≠0) ∧
    (∀ i j k : Fin 19, referenceTurn coords i j k≠0 → 0 < referenceTurn coords i j k * seedTurn i j k) := by
  decide +kernel

private theorem data (s : Case) :
    (∀ i j : Fin 19, i≠j → det (oldZ s) (seedZ i) (seedZ j)≠0) ∧
    (turn s 0 1 19<0 ∧ ∀ (i : I), 2 ≤ (i.val : Nat) → i.val < 19 → 0 < turn s 0 1 i ∧
      ((turn s 0 i 19<0 ∧ 0<turn s 1 i 19) ↔ i=crossed s)) ∧
    (∀ i j, rankIndex s i = rankIndex s j → i=j) ∧
    (∀ i : Fin 19, ∃ j : Fin 19, rankIndex s j=i) ∧
    (∀ i j, i<j → 0 < det (oldZ s) (seedZ (rankIndex s i)) (seedZ (rankIndex s j)) ∧
      2≤rank s i j ∧ rank s i j<6) ∧
    (∀ i j k, i<j → j<k → 0<seedTurn (rankIndex s i) (rankIndex s j) (rankIndex s k) →
      rank s i j < rank s j k) := by fin_cases s <;> decide +kernel

private theorem cast_turn (s : Case) (i j k : I) :
    orient (point s i) (point s j) (point s k) = (turn s i j k : ℝ) := by
  simp only [orient,point,turn,det,Int.cast_sub,Int.cast_mul]

private theorem cast_seed (i j k : Fin 19) :
    orient (base i) (base j) (base k)=(seedTurn i j k:ℝ) := by
  simp only [orient,base,seedTurn,det,Int.cast_sub,Int.cast_mul]

private theorem cast_old (s : Case) (i j : Fin 19) :
    orient (observer s) (base i) (base j)=(det (oldZ s) (seedZ i) (seedZ j):ℝ) := by
  simp only [orient,observer,base,det,Int.cast_sub,Int.cast_mul]

private theorem base_inj : Function.Injective base := by
  intro i j eq
  apply seed_data.1
  apply Prod.ext
  · have h:=congrArg Prod.fst eq
    change ((seedZ i).1:ℝ)=((seedZ j).1:ℝ) at h
    exact_mod_cast h
  · have h:=congrArg Prod.snd eq
    change ((seedZ i).2:ℝ)=((seedZ j).2:ℝ) at h
    exact_mod_cast h

private theorem seed_avoids : ¬HasSeven (univ.image base) := by
  apply no_seven base_inj (bad:=bad) _ exhausted
  intro i j k l ij jk kl mark
  have value : E107QuartetNecessity.four (base i) (base j) (base k) (base l) =
      (seedQuad i j k l:ℝ) := by simp only [E107QuartetNecessity.four,seedQuad,cast_seed,Int.cast_mul]
  rw [value]
  exact_mod_cast marks _ _ ij _ jk _ kl mark

private theorem ordinary_points (s : Case) (i j k : I) (a : i≠j) (b : i≠k) (c : j≠k) :
    orient (point s i) (point s j) (point s k)≠0 := by
  have distinct (u v : Fin 19) (ne : u≠v) : orient (observer s) (base u) (base v)≠0 := by
    rw [cast_old]; exact_mod_cast (data s).1 u v ne
  have front (u v w : Fin 19) (uv : u≠v) (uw : u≠w) (vw : v≠w) :
      orient (base u) (base v) (base w)≠0 := by
    rw [cast_seed]; exact_mod_cast seed_data.2.1 u v w uv uw vw
  have drop {x y : Fin 19} (diff : x.castSucc≠y.castSucc) : x≠y := fun eq=>diff (congrArg Fin.castSucc eq)
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (a rfl).elim
    | cast j =>
      cases k using Fin.lastCases with
      | last => exact (b rfl).elim
      | cast k => simpa only [at_observer,at_seed] using distinct j k (drop c)
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      cases k using Fin.lastCases with
      | last => exact (c rfl).elim
      | cast k =>
        simp only [at_seed,at_observer]
        rw [show orient (base i) (observer s) (base k) = -orient (observer s) (base i) (base k) by unfold orient; ring]
        exact neg_ne_zero.mpr (distinct _ _ (drop b))
    | cast j =>
      cases k using Fin.lastCases with
      | last =>
        simp only [at_seed,at_observer]
        rw [show orient (base i) (base j) (observer s) = orient (observer s) (base i) (base j) by unfold orient; ring]
        exact distinct _ _ (drop a)
      | cast k => simpa only [at_seed] using front i j k (drop a) (drop b) (drop c)

/-- In angular order around the observer, an independent six-set of flanks
and anchors would have to be a positive six-chain. The pair ranks bound
every such chain by five. -/
theorem avoids (s : Case) : ¬HasSeven (univ.image (point s)) := by
  classical
  obtain ⟨_,_,indexInj,indexOnto,orderRanks,steps⟩:=data s
  let q := base ∘ rankIndex s
  have perm : Function.Injective (rankIndex s) := fun _ _ h => indexInj _ _ h
  have inj : Function.Injective q := base_inj.comp perm
  have seen (i j : Fin 19) (ij : i<j) : 0<orient (observer s) (q i) (q j) := by
    dsimp [q]; rw [cast_old]; exact_mod_cast (orderRanks i j ij).1
  have bound : ¬E107ThinObserverCut.HasCup q univ 6 := by
    apply E107FiniteQuartetExclusion.no_cup_of_rank q (k:=4) (rank s)
    · intro i _ j _ ij; exact (orderRanks i j ij).2
    · intro i _ j _ k _ ij jk pos
      apply steps i j k ij jk
      dsimp [q] at pos
      rw [cast_seed] at pos
      exact_mod_cast pos
  rintro ⟨H,sub,size,ind⟩
  have keep {p : Point} (hp : p∈H) (notOld : p≠observer s) : p∈univ.image base := by
    obtain ⟨i,_,rfl⟩:=mem_image.mp (sub hp)
    cases i using Fin.lastCases with
    | last => exact (notOld (at_observer s)).elim
    | cast i => exact at_seed s i ▸ mem_image_of_mem base (mem_univ i)
  by_cases old : observer s ∈ H
  · let T := univ.filter fun i => q i∈H.erase (observer s)
    have eq : T.image q=H.erase (observer s) := by
      ext p
      constructor
      · rintro hp
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        have h:=mem_erase.mp hp
        obtain ⟨i,_,rfl⟩:=mem_image.mp (keep h.2 h.1)
        obtain ⟨j,hj⟩:=indexOnto i
        have val : q j=base i := congrArg base hj
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,val ▸ hp⟩,val⟩
    have num : T.card=6 := by rw [←card_image_of_injective T inj,eq,card_erase_of_mem old,size]
    apply bound
    refine ⟨T,subset_univ _,num,?_⟩
    intro i hi j hj k hk ij jk
    have mem {x} (h : x∈T) : q x∈H := (mem_erase.mp (mem_filter.mp h).2).2
    have sign := E107QuartetNecessity.nonnegative ind old (mem hi) (mem hj) (mem hk)
    have nonzero : orient (q i) (q j) (q k)≠0 := by
      dsimp [q];rw [cast_seed];exact_mod_cast seed_data.2.1 _ _ _ (perm.ne ij.ne)
        (perm.ne (ij.trans jk).ne) (perm.ne jk.ne)
    apply lt_of_le_of_ne _ nonzero.symm
    apply nonneg_of_mul_nonneg_right sign
    exact mul_pos (mul_pos (seen _ _ ij) (seen _ _ (ij.trans jk))) (seen _ _ jk)
  · exact seed_avoids ⟨H,fun _ hp => keep hp (fun eq => old (eq ▸ hp)),size,ind⟩

/-- All the stationary comparisons required by the zero-crossing signature;
the twentieth point, indexed 19, is now the unique opposite observer. -/
def Matches (p : I→Point) := ∀ i j k : Fin 19, referenceTurn coords i j k≠0 →
  0 < (referenceTurn coords i j k : ℝ) * orient (p i.castSucc) (p j.castSucc) (p k.castSucc)

def Ordinary (p : I→Point) := ∀ i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0

def UniqueCrossing (p : I→Point) (r : I) := orient (p 0) (p 1) (p 19)<0 ∧
  ∀ (i : I), 2 ≤ (i.val : Nat) → i.val < 19 → 0<orient (p 0) (p 1) (p i) ∧
    (¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p i) (p 19)) ↔ i=r)

theorem controls (s : Case) : Matches (point s) ∧ Ordinary (point s) ∧
    UniqueCrossing (point s) (crossed s) ∧ ¬HasSeven (univ.image (point s)) := by
  obtain ⟨_,⟨low,flanks⟩,_⟩:=data s
  have below : orient (point s 0) (point s 1) (point s 19)<0 := by
    rw [cast_turn]; exact_mod_cast low
  refine ⟨?_,?_,⟨below,?_⟩,avoids s⟩
  · intro i j k ne
    simp only [at_seed,cast_seed]
    exact_mod_cast seed_data.2.2 i j k ne
  · intro i j k a b c
    exact ordinary_points s i j k a b c
  · intro i lo hi
    obtain ⟨top,iffSign⟩ := flanks i lo hi
    have above : 0<orient (point s 0) (point s 1) (point s i) := by
      rw [cast_turn]; exact_mod_cast top
    refine ⟨above,(E107ZeroCrossing.segments_meet_iff above below).trans ?_⟩
    simp only [E107RealIntervalCoverage.Reaches,cast_turn,Int.cast_lt_zero,Int.cast_pos]
    exact iffSign

/-- Every flank except the second twin actually occurs as the unique
crossing, in a realization of the prescribed signature avoiding seven. -/
theorem shared_controls (r : I) (lo : 2≤r.val) (hi : r.val<19) (notSecond : r≠5) :
    ∃ p : I→Point, (∀ i : Fin 19, p i.castSucc = base i) ∧
      Matches p ∧ Ordinary p ∧ UniqueCrossing p r ∧ ¬HasSeven (univ.image p) := by
  have available : ∀ (i : I), 2 ≤ i.val → i.val < 19 → i≠5 → ∃ s : Case, crossed s=i := by decide +kernel
  obtain ⟨s,rfl⟩:=available r lo hi notSecond
  exact ⟨point s,at_seed s,controls s⟩

theorem all_except_second (r : I) (lo : 2≤r.val) (hi : r.val<19) (notSecond : r≠5) :
    ∃ p : I→Point, Matches p ∧ Ordinary p ∧ UniqueCrossing p r ∧ ¬HasSeven (univ.image p) := by
  obtain ⟨p,_,result⟩:=shared_controls r lo hi notSecond
  exact ⟨p,result⟩

/-- A crossing at the second swapped point necessarily also crosses the first. -/
theorem second_impossible {p : I→Point} (matching : Matches p) (only : UniqueCrossing p 5) : False := by
  obtain ⟨above4,cross4⟩ := only.2 4 (by decide) (by decide)
  obtain ⟨above5,cross5⟩ := only.2 5 (by decide) (by decide)
  have pos : 0 < referenceTurn coords (0 : Fin 19) 4 5 := by decide +kernel
  have neg : referenceTurn coords (1 : Fin 19) 4 5 < 0 := by decide +kernel
  have front : 0 < orient (p 0) (p 4) (p 5) :=
    (mul_pos_iff_of_pos_left (show (0:ℝ) < referenceTurn coords (0:Fin 19) 4 5 by exact_mod_cast pos)).mp
      (matching 0 4 5 pos.ne')
  have back : orient (p 1) (p 4) (p 5) < 0 :=
    neg_of_mul_pos_right (matching 1 4 5 neg.ne)
      (show (referenceTurn coords (1:Fin 19) 4 5 : ℝ) ≤ 0 by exact_mod_cast neg.le)
  have also := E107ZeroCrossing.inverted_crossings_nested above4 above5 only.1 front back (cross5.mpr rfl)
  exact (by decide : (4:I)≠5) (cross4.mp also)

/-- Exact classification for a single observer over all realizations of this
stationary order type, including avoidance of a convex seven. -/
theorem classification (r : I) (lo : 2≤r.val) (hi : r.val<19) :
    (∃ p : I→Point, Matches p ∧ Ordinary p ∧ UniqueCrossing p r ∧ ¬HasSeven (univ.image p)) ↔ r≠5 := by
  refine ⟨?_,all_except_second r lo hi⟩
  rintro ⟨p,matchSigns,_,only,_⟩ rfl
  exact second_impossible matchSigns only

/-- The first nineteen coordinates are shared by every control. -/
theorem fixed_base (s : Case) (i : Fin 19) : point s i.castSucc=base i := at_seed s i

#print axioms fixed_base
#print axioms avoids
#print axioms controls
#print axioms shared_controls
#print axioms all_except_second
#print axioms classification
end E107SingleCrossingExamples
