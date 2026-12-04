import OppositeWallEdge

/-! # Thirteen old points and the two obstructed cups can lose their last heptagon

The input consists of 30 integer points. A finite search checks heptagon
avoidance after the move. Its bit table merely skips candidate labels whose
addition would create a nonconvex four-set. The kernel checks each discarded
quadruple against the coordinates and verifies that the search exhausts its
candidates. -/

namespace E107ShortSwapObstruction
open Lean Elab Term
open Finset E107AdjacentHull E107MutationWall E107OppositeWallEdge

abbrev I := Fin 30
abbrev ZPoint := ℤ × ℤ

private def loadCoordinates : TermElabM (Array ZPoint) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok data := Json.parse (← IO.FS.readFile (dir / "short_swap_obstruction.json"))
    | throwError "invalid integer coordinate file"
  let .ok raw := data.getObjValAs? (Array (List Int)) "after_points"
    | throwError "missing integer coordinates"
  unless raw.size == 30 && raw.all (fun p => p.length == 2) do throwError "expected 30 points"
  return raw.map fun p => (p[0]!,p[1]!)

private def det (p q r : ZPoint) : ℤ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

elab "wallCoordinates%" : term => do return toExpr (← loadCoordinates)

private def branchMask (mid : Nat) (left right : Nat → Nat) (i : Nat) : Nat :=
  if i < mid then left i else right i
private def fixedMask (v : Nat) (_ : Nat) : Nat := v
private meta partial def maskTree (rows : Array Nat) (lo hi : Nat) : Expr :=
  if hi-lo ≤ 1 then mkApp (mkConst ``fixedMask) (toExpr rows[lo]!)
  else
    let mid := (lo+hi)/2
    mkApp3 (mkConst ``branchMask) (mkNatLit mid) (maskTree rows lo mid) (maskTree rows mid hi)

private def orientRows (p : Array ZPoint) : Array Nat := Id.run do
  let mut rows := #[]
  for j in [0:p.size] do
    for i in [0:j] do
      let mut bits := 0
      for k in [0:p.size] do
        if 0 < det p[i]! p[j]! p[k]! then bits := bits ||| (1 <<< k)
      rows := rows.push bits
  return rows

elab "wallOrientationMasks%" : term => do
  let rows := orientRows (← loadCoordinates)
  return maskTree rows 0 rows.size

elab "wallNegativeMasks%" : term => do
  let p ← loadCoordinates
  let dirs := orientRows p
  let row := fun i j : Nat => dirs[(j*(j-1))/2+i]!
  let mut rows := #[]
  for k in [0:p.size] do
    for j in [0:k] do
      for i in [0:j] do
        let base := row i j ^^^ row i k ^^^ row j k
        rows := rows.push (if (row i j).testBit k then (2^p.size-1) ^^^ base else base)
  return maskTree rows 0 rows.size

def coordinates : Array ZPoint := wallCoordinates%
set_option maxRecDepth 30000 in
private def maskAt : Nat → Nat := wallNegativeMasks%

def integerPoint (moved : Bool) (i : I) : ZPoint :=
  let p := coordinates[i.val]!
  if !moved && i=21 then (p.1,-3808) else p

def point (moved : Bool) (i : I) : Point :=
  let p := integerPoint moved i
  ((p.1 : ℚ),(p.2 : ℚ))

private def ar (moved : Bool) (i j k : I) : ℤ := det (integerPoint moved i) (integerPoint moved j) (integerPoint moved k)
private theorem area_eq (moved) (i j k : I) : area (point moved i) (point moved j) (point moved k) =
    (ar moved i j k : ℚ) := by simp [point,area,ar,det]

private def passes (i j k l : I) : Bool :=
  if i<j && j<k && k<l then
    let r := (k.val*(k.val-1)*(k.val-2))/6 + (j.val*(j.val-1))/2 + i.val
    !(maskAt r).testBit l.val
  else true

set_option maxRecDepth 30000 in
private def orientations : Nat → Nat := wallOrientationMasks%
private def signRow (i j : I) := orientations (j.val*(j.val-1)/2+i.val)
private def flag (i j k : I) : Bool := (signRow i j).testBit k.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem source_flags : ∀ i j k, i<j → j<k →
    flag i j k = decide (0<ar true i j k) ∧ ar true i j k ≠ 0 := by decide +kernel

private def rowIndex (i j k : I) := k.val*(k.val-1)*(k.val-2)/6 + j.val*(j.val-1)/2 + i.val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row_check : ∀ i j k : I, i<j → j<k →
    maskAt (rowIndex i j k) = (if flag i j k then (2^30-1) ^^^
      (signRow i j ^^^ signRow i k ^^^ signRow j k) else signRow i j ^^^ signRow i k ^^^ signRow j k) := by
  decide +kernel

private theorem four_flags (i j k l : I) (ij : i<j) (jk : j<k) (kl : k<l) :
    passes i j k l = !(flag i j k ^^ flag i j l ^^ flag i k l ^^ flag j k l) := by
  have result := congrArg (fun r : Nat => r.testBit l.val) (row_check i j k ij jk)
  simp only [passes,ij,jk,kl,decide_true,Bool.and_self,ite_true]
  change Bool.not ((maskAt (rowIndex i j k)).testBit l.val) = _
  rw [result]
  have full : (2^30-1 : Nat).testBit l.val = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true l.isLt
  cases flag i j k
  · change Bool.not ((signRow i j ^^^ signRow i k ^^^ signRow j k).testBit l.val) = _
    rw [Nat.testBit_xor,Nat.testBit_xor]
    change Bool.not (flag i j l ^^ flag i k l ^^ flag j k l) = _
    cases flag i j l <;> cases flag i k l <;> cases flag j k l <;> rfl
  · change Bool.not (((2^30-1 : Nat) ^^^ (signRow i j ^^^ signRow i k ^^^ signRow j k)).testBit l.val) = _
    rw [Nat.testBit_xor,full,Nat.testBit_xor,Nat.testBit_xor]
    change Bool.not (true ^^ (flag i j l ^^ flag i k l ^^ flag j k l)) = _
    cases flag i j l <;> cases flag i k l <;> cases flag j k l <;> rfl

private def sg (b : Bool) : SignType := if b then 1 else -1

private theorem odd_negative (w x y z : Bool) (h : (w ^^ x ^^ y ^^ z)=true) :
    sg w*sg x*sg y*sg z = -1 := by
  cases w <;> cases x <;> cases y <;> cases z <;> first | rfl | contradiction

private theorem table_sound (i j k l : I) (bad : passes i j k l=false) :
      ar true i j k * ar true i j l * ar true i k l * ar true j k l < 0 := by
  have order : i<j ∧ j<k ∧ k<l := by
    by_contra h
    have eq : (decide (i<j) && decide (j<k) && decide (k<l)) = false := by
      simpa [Bool.and_eq_true, and_assoc] using h
    simp [passes,eq] at bad
  obtain ⟨ij,jk,kl⟩ := order
  have get {a b c : I} (ab : a<b) (bc : b<c) : SignType.sign (ar true a b c) = sg (flag a b c) := by
    obtain ⟨eq,nz⟩ := source_flags a b c ab bc
    rw [eq]
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sg,sign_neg h,h.not_gt]
    · simp [sg,sign_pos h,h]
  rw [four_flags i j k l ij jk kl] at bad
  apply sign_eq_neg_one_iff.mp
  rw [sign_mul,sign_mul,sign_mul,get ij jk,get ij (jk.trans kl),get (ij.trans jk) kl,get jk kl]
  exact odd_negative _ _ _ _ (by simpa using bad)

private def blocked (earlier : List I) (u : I) : Nat :=
  (earlier.flatMap fun i => earlier.map fun j =>
    if i<j ∧ j<u then maskAt (rowIndex i j u) else 0).foldr (· ||| ·) 0

private theorem fold_safe (rows : List Nat) (k : Nat)
    (h : ∀ a∈rows, a.testBit k=false) : (rows.foldr (· ||| ·) 0).testBit k=false := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    have tail := ih (fun x hx => h x (.tail _ hx))
    simp [Nat.testBit_or,h a (.head _),tail]

private theorem block_safe (earlier : List I) {u v : I} (uv : u<v)
    (valid : ∀ i∈earlier, ∀ j∈earlier, passes i j u v=true) : (blocked earlier u).testBit v.val=false := by
  apply fold_safe
  intro entry hm
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  by_cases good : i<j ∧ j<u
  · rw [if_pos good]
    simpa [passes,rowIndex,good.1,good.2,uv] using valid i hi j hj
  · simp [good]

private def search : Nat → List I → List I → Bool
  | 0, _, _ => true
  | k+1, earlier, remaining => if k+1 ≤ remaining.length then remaining.any fun u =>
      let bad := blocked earlier u
      search k (u::earlier) (remaining.filter fun v => decide (u<v) && !bad.testBit v.val)
    else false

private theorem sound_search {S : Finset I}
    (valid : ∀ i∈S, ∀ j∈S, ∀ k∈S, ∀ l∈S, passes i j k l=true) :
    ∀ (rest : List I), rest.Pairwise (·<·) → (∀ x∈rest, x∈S) →
      ∀ (earlier available : List I), (∀ x∈earlier, x∈S) → (∀ x∈rest, x∈available) →
      search rest.length earlier available=true := by
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons u rest ih =>
    intro ordered member earlier available old rem
    have nd : (u::rest).Nodup := ordered.imp (fun h => ne_of_lt h)
    have enough := nd.length_le_of_subset (fun _ h => rem _ h)
    change rest.length+1 ≤ available.length at enough
    rw [List.length_cons,search,if_pos enough]
    apply List.any_eq_true.mpr
    refine ⟨u,rem _ (.head _),ih (List.pairwise_cons.mp ordered).2
      (fun x hx => member x (.tail _ hx)) (u::earlier) _ ?_ ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact member _ (.head _)
      · exact old x h
    · intro v hv
      apply List.mem_filter.mpr
      refine ⟨rem v (.tail _ hv),?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨(List.pairwise_cons.mp ordered).1 v hv,?_⟩
      simpa using (block_safe earlier ((List.pairwise_cons.mp ordered).1 v hv)
        (fun i hi j hj => valid i (old i hi) j (old j hj) u (member _ (.head _)) v (member _ (.tail _ hv))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem exhausted : search 7 [] (List.finRange 30) = false := by decide +kernel

set_option maxRecDepth 20000 in
private theorem distinct_points : ∀ b : Bool, ∀ i j : I, point b i = point b j → i=j := by
  decide +kernel

def placement (moved : Bool) : I ↪ Point := ⟨point moved,fun _ _ => distinct_points moved _ _⟩

/-- Every seven-subset after the move has a nonconvex quartet. -/
theorem empty_after {S : Finset I} (size : S.card=7) : ¬ConvexSet (placement true) S := by
  intro poly
  have valid : ∀ i∈S, ∀ j∈S, ∀ k∈S, ∀ l∈S, passes i j k l=true := by
    intro i hi j hj k hk l hl
    by_contra! fail
    have bad := table_sound i j k l (by simpa using fail)
    have good := poly _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj) _ (mem_map_of_mem _ hk) _ (mem_map_of_mem _ hl)
    change 0≤four (point true i) (point true j) (point true k) (point true l) at good
    simp only [four,area_eq] at good
    exact bad.not_ge (by exact_mod_cast good)
  let rest := S.sort (·≤·)
  have sorted : rest.Pairwise (·<·) := S.sortedLT_sort.pairwise
  have member (i : I) (hi : i∈rest) : i∈S := (mem_sort (·≤·)).1 hi
  have all := sound_search valid rest sorted member [] (List.finRange 30) (by simp) (by simp)
  have len : rest.length=7 := by simp [rest,size]
  rw [len,exhausted] at all
  contradiction

private def flipped : Finset I := {1,21,0}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem same_sign_except :
    ∀ i j k : I, i≠j → i≠k → j≠k →
    if ({i,j,k} : Finset I) = flipped then ar false i j k * ar true i j k < 0
    else 0 < ar false i j k * ar true i j k := by decide +kernel

theorem legal : VerticalFlip (placement false) (placement true) univ 1 21 0 := by
  have nz {i j k} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      ar false i j k * ar true i j k ≠ 0 := by
    have h := same_sign_except i j k ij ik jk
    split at h <;> first | exact h.ne | exact h.ne'
  have general (moved : Bool) : General (placement moved) univ := by
    intro s hs t ht w hw st sw tw
    obtain ⟨i,_,rfl⟩ := mem_map.mp hs
    obtain ⟨j,_,rfl⟩ := mem_map.mp ht
    obtain ⟨k,_,rfl⟩ := mem_map.mp hw
    have h := nz (fun e => st (congrArg _ e)) (fun e => sw (congrArg _ e)) (fun e => tw (congrArg _ e))
    change area (point moved i) (point moved j) (point moved k) ≠ 0
    rw [area_eq]; exact_mod_cast (by cases moved <;> first | exact (mul_ne_zero_iff.mp h).1 | exact (mul_ne_zero_iff.mp h).2 : ar moved i j k ≠ 0)
  refine ⟨general false,general true,?_,subset_univ _,by decide +kernel,by decide +kernel,rfl,?_,by decide +kernel⟩
  · intro i _ j _ k _ ij ik jk
    have h := same_sign_except i j k ij ik jk
    change (if ({i,j,k} : Finset I) = flipped then _ else _)
    split <;> rename_i eq
    · rw [if_pos eq] at h
      change area (point false i) (point false j) (point false k) * area (point true i) (point true j) (point true k) < 0
      simp only [area_eq]; exact_mod_cast h
    · rw [if_neg eq] at h
      change 0 < area (point false i) (point false j) (point false k) * area (point true i) (point true j) (point true k)
      simp only [area_eq]; exact_mod_cast h
  · intro i _ ne
    change point true i = point false i
    simp [point,integerPoint,ne]

/-- The old endpoint has a heptagon, and all its heptagons use all three
changing labels. The other endpoint avoids every heptagon. -/
private def oldSeven : Finset I := {0,1,8,9,10,15,21}
private instance (S : Finset Point) : Decidable (E107AdjacentHull.Poly S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, 0 ≤ four i j k l))
private theorem marked : oldSeven.card=7 ∧ E107AdjacentHull.Poly (oldSeven.map (placement false)) := by decide +kernel

theorem last_move :
    (∃ S : Finset I, S.card=7 ∧ ConvexSet (placement false) S) ∧
    (∀ S : Finset I, S.card=7 → ConvexSet (placement false) S → flipped ⊆ S) ∧
    (∀ S : Finset I, S.card=7 → ¬ConvexSet (placement true) S) := by
  refine ⟨⟨oldSeven,marked.1,marked.2⟩,?_,fun _ sz => empty_after sz⟩
  intro S size old
  by_contra no
  exact empty_after size ((convex_unchanged legal.single (subset_univ S) no).mp old)

def orderedSide : Fin 14 → I := ![26,27,22,3,23,4,28,25,29,24,2,5,6,7]
def otherOrder : Fin 14 → I := ![26,27,22,3,23,4,28,25,29,24,5,2,6,7]
def quartetL : Fin 4 → I := ![3,4,5,2]
def quartetR : Fin 4 → I := ![2,5,6,7]
def oldSix : Fin 6 → I := ![9,16,8,18,13,11]

set_option maxRecDepth 30000 in
theorem distinct_abscissae : ∀ i j : I, (point true i).1 = (point true j).1 → i=j := by decide +kernel

set_option maxRecDepth 30000 in
theorem side_populations :
    (univ.filter fun i : I => i≠21 ∧ 0<ar true 0 1 i) = univ.image orderedSide ∧
    ((univ : Finset (Fin 14)).image orderedSide).card=14 ∧
    (univ.filter fun i : I => i≠21 ∧ ar true 0 1 i<0).card=13 ∧
    (∀ i j, i<j → 0<ar true 0 (orderedSide i) (orderedSide j)) ∧
    (∀ i j, i<j → 0<ar true 1 (otherOrder i) (otherOrder j)) ∧
    (∀ i, otherOrder i = orderedSide (Equiv.swap (10 : Fin 14) 11 i)) := by decide +kernel

set_option maxRecDepth 30000 in
theorem opposing_cups_and_six_old :
    (∀ i j k : Fin 4, i<j → j<k → 0<ar true (quartetL i) (quartetL j) (quartetL k)) ∧
    (∀ i j k : Fin 4, i<j → j<k → 0<ar true (quartetR i) (quartetR j) (quartetR k)) ∧
    (∀ i, ar true 0 1 (oldSix i)<0) ∧
    (∀ i, ∀ j k : Fin 6, j<k → 0<ar true (oldSix i) ⟨j.val+2,by omega⟩ ⟨k.val+2,by omega⟩) ∧
    (∀ i j, i<j → 0<ar true 4 (oldSix i) (oldSix j) ∧ ar true 5 (oldSix i) (oldSix j)<0) := by decide +kernel

#print axioms empty_after
#print axioms legal
#print axioms last_move
#print axioms distinct_abscissae
#print axioms side_populations
#print axioms opposing_cups_and_six_old

end E107ShortSwapObstruction
