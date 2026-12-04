import SignedSplitCapacity

/-! # A six-point split test at an adjacent angular exchange

Take the two endpoints and four rays on the same side of their line.
One endpoint sees the rays in the order 0,1,2,3. At the other endpoint
one adjacent pair exchanges places. If these six points admit a recursive
homogeneous split, deletion of either member of that pair leaves a
nonnegative turn. Two levels of the cut tree suffice for this test.
-/
namespace E107SixPointSplit
open E107SignedSplit

abbrev Role := Fin 6

def ray (i : Fin 4) : Role := ⟨i.val+2,by omega⟩

def exchange (j : Fin 3) : Equiv.Perm (Fin 4) :=
  Equiv.swap j.castSucc j.succ

/-- Remaining indices, in order, after dropping the second swapped vertex. -/
def remaining (j : Fin 3) : Fin 3 → Fin 4 := ![![0,2,3],![0,1,3],![0,1,2]] j

/-- Remaining indices after dropping the first swapped vertex. -/
def remainingOuter (j : Fin 3) : Fin 3 → Fin 4 := ![![1,2,3],![0,2,3],![0,1,3]] j

private abbrev Frame := Bool × Fin 3

private def kept (j : Frame) : Fin 3 → Fin 4 :=
  if j.1 then remaining j.2 else remainingOuter j.2

private def names (e : Equiv.Perm Role) (i : ℕ) : Role := e ⟨i%6,Nat.mod_lt _ (by decide)⟩

/-- Assign the six roles to the leaves of a homogeneous cut tree in an
arbitrary order. Only the mixed triple signs are required. -/
def Separated {F : Type*} [CommRing F] [LinearOrder F] (q : Role → F×F) : Prop :=
  ∃ T : Tree, ∃ e : Equiv.Perm Role, T.size=6 ∧ T.Consistent (turnColor (q ∘ names e)) 0

private def Direct (j : Frame) (a b c : Role) : Prop :=
  (a=0 ∧ b=1 ∧ ∃ i, c=ray i) ∨
  (a=0 ∧ ∃ i k, i<k ∧ b=ray i ∧ c=ray k) ∨
  (a=1 ∧ ∃ i k, i<k ∧ b=ray (exchange j.2 i) ∧ c=ray (exchange j.2 k)) ∨
  (a=ray (kept j 1) ∧ b=ray (kept j 0) ∧ c=ray (kept j 2))

private instance (j a b c) : Decidable (Direct j a b c) := by unfold Direct; infer_instance

private def prescribed (j : Frame) (a b c : Role) : Bool :=
  decide (Direct j a b c ∨ Direct j b c a ∨ Direct j c a b)

private def mask (j : Frame) (a b : Role) : ℕ :=
  if j.1 then
    (![![![0,60,56,48,32,0], ![0,0,49,53,33,1], ![2,8,0,1,3,19], ![6,0,2,0,3,3], ![14,12,32,0,0,3], ![30,28,0,0,4,0]],
      ![![0,60,56,48,32,0], ![0,0,57,33,41,1], ![2,0,0,3,3,11], ![6,20,32,0,1,3], ![14,4,0,2,0,3], ![30,28,0,4,0,0]],
      ![![0,60,56,48,32,0], ![0,0,57,49,1,17], ![2,0,0,3,11,3], ![6,4,16,0,3,3], ![14,44,0,4,0,1], ![30,12,0,0,2,0]]] : Fin 3 → Role → Role → ℕ) j.2 a b
  else
    (![![![0,60,56,48,32,0], ![0,0,49,53,33,1], ![2,8,0,1,3,3], ![6,0,2,0,3,19], ![14,12,0,32,0,3], ![30,28,0,0,8,0]],
      ![![0,60,56,48,32,0], ![0,0,57,33,41,1], ![2,0,0,3,3,19], ![6,20,0,0,1,3], ![14,4,32,2,0,3], ![30,28,0,0,4,0]],
      ![![0,60,56,48,32,0], ![0,0,57,49,1,17], ![2,0,0,3,3,11], ![6,4,32,0,3,3], ![14,44,0,0,0,1], ![30,12,0,4,2,0]]] : Fin 3 → Role → Role → ℕ) j.2 a b

private def required (j : Frame) (a b c : Role) := (mask j a b).testBit c.val

private theorem raw_checked : ∀ j a b c, required j a b c = prescribed j a b c := by decide +kernel

/-- A pair in its list order, followed cyclically by an outside label,
has a fixed sign at a homogeneous cut. Check that no prescribed triple
has the contrary sign. -/
private def accepts (j : Frame) (b : Bool) (l r : List Role) : Bool :=
  decide (l.Pairwise fun x y => r.all (fun z => !(if b then required j y x z else required j x y z)) = true)

private def anySign (j : Frame) (l r : List Role) := accepts j false l r || accepts j true l r

private def viable (j : Frame) : ℕ → List Role → Bool
  | 0, _ => true
  | d+1, xs =>
    decide (xs.length ≤ 1) || (List.range xs.length).any fun i =>
      0 < i && (let l := xs.take i; let r := xs.drop i
                anySign j l r && anySign j r l && viable j d l && viable j d r)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
private theorem small_audit : ∀ j : Frame, (List.finRange 6).permutations'.all (fun xs => !(viable j 2 xs))=true := by
  decide +kernel

private theorem swap12 {F} [CommRing F] (u v w : F×F) : area v u w = -area u v w := by unfold area;ring
private theorem cycle {F} [CommRing F] (u v w : F×F) : area u v w=area v w u := by unfold area;ring

private theorem accepts_mixed {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {j : Frame} {tag : ℕ→Role} {q : Role→F×F} {l r : List ℕ} {b : Bool}
    (strict : l.Pairwise (·<·)) (yes : ∀ a b c, required j a b c=true → 0<area (q a) (q b) (q c))
    (mix : ∀ a∈l,∀ b'∈l,∀ c∈r, a<b' → decide (0<area (q (tag a)) (q (tag b')) (q (tag c)))=b) :
    accepts j b (l.map tag) (r.map tag)=true := by
  apply decide_eq_true
  rw [List.pairwise_map]
  apply strict.imp_of_mem
  intro a b' ha hb ab
  apply List.all_eq_true.mpr
  intro z hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  have sign := mix a ha b' hb c hc ab
  cases b
  · simp only [Bool.false_eq_true,if_false,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro pos
    exact of_decide_eq_false sign (yes _ _ _ pos)
  · simp only [if_true,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro pos
    have h := yes _ _ _ pos
    rw [swap12 (q (tag a)) (q (tag b')) (q (tag c))] at h
    exact (of_decide_eq_true sign).not_gt (neg_pos.mp h)

private theorem span_of_mem {start n i : ℕ} (h : i∈List.range' start n) :
    i∈Finset.Ico start (start+n) := by
  obtain ⟨k,hk,eq⟩ := List.mem_range'.mp h
  apply Finset.mem_Ico.mpr
  omega

private theorem viable_of_tree {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {q : Role→F×F} {j : Frame} (tag : ℕ→Role)
    (yes : ∀ a b c, required j a b c=true → 0<area (q a) (q b) (q c))
    (depth : ℕ) (T : Tree) (start : ℕ) (drawing : T.Consistent (turnColor (q ∘ tag)) start) :
    viable j depth ((List.range' start T.size).map tag)=true := by
  induction depth generalizing T start with
  | zero => rfl
  | succ depth ih =>
    cases T with
    | leaf => simp [viable,Tree.size]
    | cut s t L R =>
      obtain ⟨mixed,left,right⟩ := drawing
      let l := List.range' start L.size
      let r := List.range' (start+L.size) R.size
      have a : accepts j s (l.map tag) (r.map tag)=true :=
        accepts_mixed (List.pairwise_lt_range' (s:=start) (n:=L.size)) yes
          (fun x hx y hy z hz xy => mixed.1 x (span_of_mem hx) y (span_of_mem hy) z (span_of_mem hz) xy)
      have b : accepts j t (r.map tag) (l.map tag)=true :=
        accepts_mixed (List.pairwise_lt_range' (s:=start+L.size) (n:=R.size)) yes (by
          intro x hx y hy z hz xy
          have h := mixed.2 z (span_of_mem hz) x (span_of_mem hx) y (span_of_mem hy) xy
          simpa only [turnColor,Function.comp_apply,←cycle (q (tag z)) (q (tag x)) (q (tag y))] using h)
      have any {b : Bool} {u v : List Role} (h : accepts j b u v = true) : anySign j u v=true := by
        cases b <;> simp [anySign,h]
      have total : (List.range' start (Tree.cut s t L R).size).map tag = l.map tag ++ r.map tag := by
        rw [←List.map_append]; exact congrArg _ List.range'_append_1.symm
      rw [total]
      apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨(l.map tag).length,List.mem_range.mpr (by simp [l,r,R.size_pos]),?_⟩
      simp only [List.take_append_length,List.drop_append_length]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa [l] using L.size_pos),
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨any a,any b⟩,
        ih _ _ left⟩,ih _ _ right⟩⟩

private theorem frame_turn {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : Role → F×F) (split : Separated q) (j : Frame)
    (height : ∀ i, 0<area (q 0) (q 1) (q (ray i)))
    (first : ∀ i k, i<k → 0<area (q 0) (q (ray i)) (q (ray k)))
    (second : ∀ i k, i<k → 0<area (q 1) (q (ray (exchange j.2 i))) (q (ray (exchange j.2 k)))) :
    0 ≤ area (q (ray (kept j 0))) (q (ray (kept j 1))) (q (ray (kept j 2))) := by
  apply le_of_not_gt; intro negative
  have direct (a b c : Role) (h : Direct j a b c) : 0<area (q a) (q b) (q c) := by
    rcases h with ⟨rfl,rfl,i,rfl⟩ | ⟨rfl,i,k,ik,rfl,rfl⟩ | ⟨rfl,i,k,ik,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact height i
    · exact first i k ik
    · exact second i k ik
    · rw [swap12];exact neg_pos.mpr negative
  have yes (a b c : Role) (h : required j a b c=true) : 0<area (q a) (q b) (q c) := by
    rw [raw_checked] at h
    rcases of_decide_eq_true h with h|h|h
    · exact direct _ _ _ h
    · rw [cycle (q a) (q b) (q c)]; exact direct _ _ _ h
    · rw [←cycle (q c) (q a) (q b)]; exact direct _ _ _ h
  obtain ⟨T,e,size,consistent⟩ := split
  have possible := viable_of_tree (names e) yes 2 T 0 consistent
  rw [size] at possible
  have seq : (List.range' 0 6).map (names e) = (List.finRange 6).map e := by
    apply List.ext_getElem (by simp)
    intro i h _
    have ib : i<6 := by simpa using h
    simp [names,Nat.mod_eq_of_lt ib]
  rw [seq] at possible
  have impossible := List.all_eq_true.mp (small_audit j) _ (List.mem_permutations'.mpr e.map_finRange_perm)
  simp [possible] at impossible

theorem turn_after_deleting_inner {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : Role → F×F) (split : Separated q) (j : Fin 3)
    (height : ∀ i, 0<area (q 0) (q 1) (q (ray i)))
    (first : ∀ i k, i<k → 0<area (q 0) (q (ray i)) (q (ray k)))
    (second : ∀ i k, i<k → 0<area (q 1) (q (ray (exchange j i))) (q (ray (exchange j k)))) :
    0 ≤ area (q (ray (remaining j 0))) (q (ray (remaining j 1))) (q (ray (remaining j 2))) :=
  frame_turn q split (true,j) height first second

theorem turn_after_deleting_outer {F} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (q : Role → F×F) (split : Separated q) (j : Fin 3)
    (height : ∀ i, 0<area (q 0) (q 1) (q (ray i)))
    (first : ∀ i k, i<k → 0<area (q 0) (q (ray i)) (q (ray k)))
    (second : ∀ i k, i<k → 0<area (q 1) (q (ray (exchange j i))) (q (ray (exchange j k)))) :
    0 ≤ area (q (ray (remainingOuter j 0))) (q (ray (remainingOuter j 1))) (q (ray (remainingOuter j 2))) :=
  frame_turn q split (false,j) height first second

#print axioms turn_after_deleting_inner
#print axioms turn_after_deleting_outer
end E107SixPointSplit
