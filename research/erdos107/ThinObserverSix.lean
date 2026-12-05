import ThinObserverExample

/-! # Six of the opposite-side points can still fail

Restrict the stationary drawing to all nineteen seed vertices and old
indices 0, 2, 9, 10, 11, 12. A mask for each increasing triple records
its nonconvex quartet completions. Each mask bit used to reject a vertex
is checked against the integer determinant product. The finite search
extends a sorted prefix only by labels whose quartets remain admissible.
-/
namespace E107ThinObserverExample
open Finset Lean Elab Term
open E107MutationSaturation (Point orient)
open scoped Classical
abbrev Short := Fin 25

private def shortLabels : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,28,29,30,31]

def restrictedLabel (i : Short) : Label := ⟨shortLabels[i.val]!%32,Nat.mod_lt _ (by decide)⟩

noncomputable def restricted (i : Short) := realPoint (restrictedLabel i)
noncomputable def shortDrawing : Finset Point := univ.image restricted

private def tri (i j k : Short) := zturn (restrictedLabel i) (restrictedLabel j) (restrictedLabel k)
private def quartet (i j k l : Short) := tri i j k*tri i j l*tri i k l*tri j k l

private def layers (ps : Array ZPoint) : Array Nat := Id.run do
  let mut bundle := #[]
  for j in [:25] do
    let mut layer := 0
    for i in [:j] do
      let mut row := 0
      let a:=ps[i]!
      let b:=ps[j]!
      for k in [j+1:25] do
        let c:=ps[k]!
        if (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)>0 then row:=row ||| (1 <<< k)
      layer:=layer ||| (row <<< (25*i))
    bundle:=bundle.push layer
  return bundle

elab "thinSigns%" : term => do
  let dir := (System.FilePath.mk (←getFileName)).parent.getD "."
  let .ok doc := Json.parse (←IO.FS.readFile (dir / "thin_observer_points.json")) | throwError "invalid drawing"
  let .ok raw := doc.getObjValAs? (Array (List Int)) "stationary" | throwError "missing stationary points"
  let points := raw.map fun p => (p[0]!,p[1]!)
  return toExpr (layers (shortLabels.map fun i=>points[i]!))

private def packed : Array Nat := thinSigns%
private def flags (i j : Short) : Nat := (packed[j.val]! >>> (25*i.val)) % 2^25
private def bad (i j k : Short) :=
  let row:=flags i j ^^^ flags i k ^^^ flags j k
  if (flags i j).testBit k.val then (2^25-1) ^^^ row else row

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem flags_correct : ∀ i j : Short, i < j → ∀k, j < k →
    (flags i j).testBit k.val = decide (0 < tri i j k) ∧ tri i j k ≠ 0 := by decide +kernel

private theorem parity_iff {a b c d : ℤ} (A : a ≠ 0) (B : b ≠ 0) (C : c ≠ 0) (D : d ≠ 0) :
    ((decide (0<a) ^^ decide (0<b) ^^ decide (0<c) ^^ decide (0<d)) = false) ↔ 0 ≤ a*b*c*d := by
  have sg (v : ℤ) (nz : v ≠ 0) : SignType.sign v = if 0 < v then 1 else -1 := by
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sign_neg h,h.not_gt]
    · simp [sign_pos h,h]
  rw [←not_lt,←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ A,sg _ B,sg _ C,sg _ D]
  by_cases ha : 0<a <;> by_cases hb : 0<b <;> by_cases hc : 0<c <;> by_cases hd : 0<d <;>
    simp [ha,hb,hc,hd]


private theorem quartet_ok (i j k l : Short) (ij : i<j) (jk : j<k) (kl : k<l) :
    (bad i j k).testBit l.val=false ↔ 0 ≤ quartet i j k l := by
  have full : (2^25-1:Nat).testBit l.val=true := by
    rw [Nat.testBit_two_pow_sub_one];exact decide_eq_true l.isLt
  have eq : (bad i j k).testBit l.val = ((flags i j).testBit k.val ^^ (flags i j).testBit l.val ^^
      (flags i k).testBit l.val ^^ (flags j k).testBit l.val) := by
    cases one : (flags i j).testBit k.val <;> cases two : (flags i j).testBit l.val <;>
      cases three : (flags i k).testBit l.val <;> cases four : (flags j k).testBit l.val <;>
      simp only [bad,one,two,three,four,Nat.testBit_xor,full,Bool.false_eq_true,if_false,if_true] <;> rfl
  obtain ⟨one,A⟩:=flags_correct i j ij k jk
  obtain ⟨two,B⟩:=flags_correct i j ij l (jk.trans kl)
  obtain ⟨three,C⟩:=flags_correct i k (ij.trans jk) l kl
  obtain ⟨four,D⟩:=flags_correct j k jk l kl
  rw [eq,one,two,three,four]
  exact parity_iff A B C D

private def blocked (chosen : List Short) (u : Short) :=
  (chosen.flatMap fun i=>chosen.map fun j=>if i<j ∧ j<u then bad i j u else 0).foldr (· ||| ·) 0

private theorem masked {rows : List Nat} {n : Nat} (safe : ∀m∈rows,m.testBit n=false) :
    (rows.foldr (· ||| ·) 0).testBit n=false := by
  induction rows with
  | nil => simp
  | cons a rest ih => simp [Nat.testBit_or,safe a (.head _),ih (fun b h => safe b (.tail _ h))]

private def search : Nat → List Short → List Short → Bool
  | 0, _, _ => true
  | k+1, chosen, todo => if k+1 ≤ todo.length then todo.any fun a=>
      let excluded:=blocked chosen a
      search k (a::chosen) (todo.filter (fun b=>decide (a<b) && !excluded.testBit b.val))
    else false

private theorem possible {S : Finset Short}
    (ok : ∀ i∈S,∀ j∈S,∀ k∈S,∀ l∈S,i < j → j < k → k < l → 0≤quartet i j k l) :
    ∀ (rest : List Short),rest.Pairwise (·<·) → (∀a∈rest,a∈S) →
      ∀ chosen todo : List Short,(∀a∈chosen,a∈S) → (∀a∈rest,a∈todo) →
      search rest.length chosen todo=true := by
  intro rest
  induction rest with
  | nil => intros;rfl
  | cons a rest ih =>
    intro sorted belongs chosen todo chosenOK keep
    have nd : (a::rest).Nodup := sorted.imp (fun h=>ne_of_lt h)
    have enough : rest.length+1 ≤ todo.length := nd.length_le_of_subset (fun _ h=>keep _ h)
    rw [List.length_cons,search,if_pos enough]
    refine List.any_eq_true.mpr ⟨a,keep _ (.head _),ih (List.pairwise_cons.mp sorted).2
      (fun j hj=>belongs _ (.tail _ hj)) (a::chosen) _ ?_ ?_⟩
    · intro t ht
      exact (List.mem_cons.mp ht).elim (fun e=>e ▸ belongs _ (.head _)) (chosenOK t)
    · intro v hv
      have av := (List.pairwise_cons.mp sorted).1 _ hv
      refine List.mem_filter.mpr ⟨keep _ (.tail _ hv),?_⟩
      simp only [av,decide_true,Bool.true_and,Bool.not_eq_true']
      apply masked
      intro m hm
      obtain ⟨i,im,hm⟩:=List.mem_flatMap.mp hm
      obtain ⟨j,jm,rfl⟩:=List.mem_map.mp hm
      by_cases order : i<j ∧ j<a
      · rw [if_pos order]
        exact (quartet_ok i j a v order.1 order.2 av).mpr
          (ok _ (chosenOK _ im) _ (chosenOK _ jm) _ (belongs _ (.head _)) _ (belongs _ (.tail _ hv)) order.1 order.2 av)
      · simp [order]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem exhausted : search 7 [] (List.finRange 25)=false := by decide +kernel

private theorem no_seven_labels {S : Finset Short} (size : S.card=7) :
    ¬∀ i∈S,∀ j∈S,∀ k∈S,∀ l∈S,i < j → j < k → k < l → 0≤quartet i j k l := by
  intro ok
  let list:=S.sort (·≤·)
  have len : list.length=7 := by simp [list,size]
  have h := possible ok list S.sortedLT_sort.pairwise (fun x hx=>(mem_sort (·≤·)).mp hx)
    [] (List.finRange 25) (by simp) (fun x _=>List.mem_finRange _)
  rw [len,exhausted] at h
  contradiction

set_option maxHeartbeats 0 in
private theorem x_distinct : ∀i j : Short, (coordinate (restrictedLabel i)).1 =
    (coordinate (restrictedLabel j)).1 → i=j := by decide +kernel

private theorem restricted_injective : Function.Injective restricted := by
  intro i j eq
  apply x_distinct
  have one := congrArg Prod.fst eq
  change ((coordinate (restrictedLabel i)).1:ℝ) = ((coordinate (restrictedLabel j)).1:ℝ) at one
  exact_mod_cast one

theorem cast_turn (a b c : Label) :
    orient (realPoint a) (realPoint b) (realPoint c) = (zturn a b c : ℝ) := by
  let p:=coordinate a;let q:=coordinate b;let r:=coordinate c
  change ((q.1:ℝ)-p.1)*((r.2:ℝ)-p.2)-((q.2:ℝ)-p.2)*((r.1:ℝ)-p.1) =
    (((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1):ℤ):ℝ)
  simp only [Int.cast_sub,Int.cast_mul]

private theorem real_quartet (i j k l : Short) :
    E107QuartetNecessity.four (restricted i) (restricted j) (restricted k) (restricted l) =
      (quartet i j k l : ℝ) := by
  simp only [E107QuartetNecessity.four,restricted,quartet,tri,cast_turn,Int.cast_mul]

/-- This selected six from the old side, even with every seed and both
anchors present, leaves no stationary convex heptagon. -/
theorem six_can_fail {H : Finset Point} (sub : H ⊆ shortDrawing) (size : H.card=7) :
    ¬ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point) := by
  classical
  intro ind
  let S : Finset Short:=univ.filter fun i=>restricted i∈H
  have eq : S.image restricted=H := by
    ext q
    constructor
    · rintro h;obtain ⟨i,im,rfl⟩:=mem_image.mp h; exact (mem_filter.mp im).2
    · intro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp (sub h)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have count : S.card=7 := by rw [←card_image_of_injective S restricted_injective,eq,size]
  apply no_seven_labels count
  intro i hi j hj k hk l hl _ _ _
  have test:=E107QuartetNecessity.nonnegative ind (mem_filter.mp hi).2
    (mem_filter.mp hj).2 (mem_filter.mp hk).2 (mem_filter.mp hl).2
  rw [real_quartet] at test
  exact_mod_cast test

theorem contains_seed : univ.image seed ⊆ shortDrawing := by
  have covers : ∀ i : Seed,∃j : Short,restrictedLabel j=seedLabel i := by decide +kernel
  intro z hz
  obtain ⟨i,_,rfl⟩:=mem_image.mp hz
  obtain ⟨j,same⟩:=covers i
  exact mem_image.mpr ⟨j,mem_univ _,congrArg realPoint same⟩

/-- In particular, the four-observer lower bound applies to every convex
stationary seven-set; the entire seed is contained in the obstructed restriction. -/
theorem every_heptagon_needs_four {H : Finset Point} (cover : H ⊆ observers ∪ univ.image seed)
    (seven : H.card=7) (ind : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point)) :
    4 ≤ (H ∩ observers).card := by
  classical
  apply needs_four cover seven ind
  by_contra empty
  apply six_can_fail (H:=H) _ seven ind
  intro z hz
  rcases mem_union.mp (cover hz) with old|base
  · exact (empty ⟨z,mem_inter.mpr ⟨hz,old⟩⟩).elim
  · exact contains_seed base

theorem old_regular (i j k : Old) (ij : i<j) (jk : j<k) :
    orient (observer i) (observer j) (observer k) ≠ 0 := by
  have gp : ∀ i j k : Old, i<j → j<k → zturn (oldLabel i) (oldLabel j) (oldLabel k)≠0 := by decide +kernel
  dsimp only [observer];rw [cast_turn]
  exact_mod_cast gp i j k ij jk

#print axioms every_heptagon_needs_four
#print axioms six_can_fail
end E107ThinObserverExample
