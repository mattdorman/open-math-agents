import FourOppositeWitnesses

/-! # Six sharp three-observer controls

Retain anchors 8 and 6, sixteen forward points, a twin at index 18, and
observers 0, 9 and 12 from the saturation control. In each of the six
interior splits every seven-subset has a negative quartet. Every choice
of four forward labels together with the anchors also has one.
The positive sign masks used for pruning are checked against the actual
integer determinants before they enter the finite proof. -/

namespace E107TwinSharpControl
open Lean Elab Term Finset
open E107MutationCertificate (coords)

abbrev J := Fin 22
abbrev ZPoint := ℤ × ℤ

private def originals : Array Nat := #[8,6,31,26,27,28,29,30,16,17,18,19,20,21,22,23,24,25,0,0,9,12]
private def doubled : Array Nat := #[16,17,18,20,21,23]
private def controlPoint (input : Array ZPoint) (slot index : Nat) : ZPoint :=
  let a := input[8]!
  let c := input[6]!
  let q := input[doubled[slot]!]!
  let p := input[originals[index]!]!
  let scale : ℤ := 2^72
  if index=18 then (scale*q.1 + a.1+c.1-2*q.1,scale*q.2+a.2+c.2-2*q.2)
  else (scale*p.1,scale*p.2)

noncomputable def point (slot : Fin 6) (i : J) : ZPoint := controlPoint coords slot.val i.val

def det (a b c : ZPoint) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
noncomputable def turn (s : Fin 6) (i j k : J) : ℤ := det (point s i) (point s j) (point s k)
noncomputable def quartet (s : Fin 6) (i j k l : J) : ℤ :=
  turn s i j k * turn s i j l * turn s i k l * turn s j k l

private def table (input : Array ZPoint) : Array Nat := Id.run do
  let mut result := #[]
  for s in [0:6] do
    let p := controlPoint input s
    let mut layer := 0
    for j in [0:22] do
      for i in [0:j] do
        let mut mask := 0
        for k in [j+1:22] do
          if 0<det (p i) (p j) (p k) then mask := mask ||| (1 <<< k)
        layer := layer ||| (mask <<< (22*(j*(j-1)/2+i)))
    result := result.push layer
  return result

elab "oppositeTwinMasks%" : term => do
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let .ok data := Json.parse (← IO.FS.readFile (folder / "mutation_saturation.json"))
    | throwError "invalid coordinates"
  let .ok raw := data.getObjValAs? (Array (List Int)) "points" | throwError "missing points"
  unless raw.size=32 && raw.all (fun p => p.length==2) do throwError "expected 32 planar points"
  return toExpr (table (raw.map fun p => (p[0]!,p[1]!)))

private def masks : Array Nat := oppositeTwinMasks%
private def flags (s : Fin 6) (i j : J) : Nat := (masks[s.val]! >>> (22*(j.val*(j.val-1)/2+i.val))) % 2^22
private def badMask (s : Fin 6) (i j k : J) : Nat :=
  let bits := flags s i j ^^^ flags s i k ^^^ flags s j k
  if (flags s i j).testBit k.val then (2^22-1) ^^^ bits else bits

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem source_flags : ∀ s i j k, i < j → j < k →
    (flags s i j).testBit k.val = decide (0 < turn s i j k) ∧ turn s i j k ≠ 0 := by decide +kernel

theorem general (s : Fin 6) (i j k : J) (ij : i < j) (jk : j < k) : turn s i j k ≠ 0 :=
  (source_flags s i j k ij jk).2

private theorem parity_iff {a b c d : ℤ} (A : a ≠ 0) (B : b ≠ 0) (C : c ≠ 0) (D : d ≠ 0) :
    ((decide (0<a) ^^ decide (0<b) ^^ decide (0<c) ^^ decide (0<d)) = false) ↔ 0 ≤ a*b*c*d := by
  have sg (v : ℤ) (nz : v ≠ 0) : SignType.sign v = if 0 < v then 1 else -1 := by
    rcases lt_or_gt_of_ne nz with h|h
    · simp [sign_neg h,h.not_gt]
    · simp [sign_pos h,h]
  rw [←not_lt,←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg _ A,sg _ B,sg _ C,sg _ D]
  by_cases ha : 0<a <;> by_cases hb : 0<b <;> by_cases hc : 0<c <;> by_cases hd : 0<d <;>
    simp [ha,hb,hc,hd]

private theorem bad_quartet (s : Fin 6) (i j k l : J) (ij : i < j) (jk : j < k) (kl : k < l) :
    ((badMask s i j k).testBit l.val = false ↔ 0 ≤ quartet s i j k l) := by
  have full : (2^22-1 : Nat).testBit l.val = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true l.isLt
  have eq : (badMask s i j k).testBit l.val = ((flags s i j).testBit k.val ^^
      (flags s i j).testBit l.val ^^ (flags s i k).testBit l.val ^^ (flags s j k).testBit l.val) := by
    cases a : (flags s i j).testBit k.val <;> cases b : (flags s i j).testBit l.val <;>
      cases c : (flags s i k).testBit l.val <;> cases d : (flags s j k).testBit l.val <;>
      simp only [badMask,a,b,c,d,Nat.testBit_xor,full,Bool.false_eq_true,if_false,if_true] <;> rfl
  obtain ⟨a,A⟩ := source_flags s i j k ij jk
  obtain ⟨b,B⟩ := source_flags s i j l ij (jk.trans kl)
  obtain ⟨c,C⟩ := source_flags s i k l (ij.trans jk) kl
  obtain ⟨d,D⟩ := source_flags s j k l jk kl
  rw [eq,a,b,c,d,quartet]
  exact parity_iff A B C D

private def blocked (s : Fin 6) (earlier : List J) (u : J) : Nat :=
  (earlier.flatMap fun i => earlier.map fun j =>
    if i < j ∧ j < u then badMask s i j u else 0).foldr (· ||| ·) 0

private theorem fold_safe (rows : List Nat) (k : Nat)
    (h : ∀ a ∈ rows, a.testBit k=false) : (rows.foldr (· ||| ·) 0).testBit k=false := by
  induction rows with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or,h a (.head _),ih (fun x hx => h x (.tail _ hx))]

/-- The conventional four-point product test restricted to a set of labels. -/
def Passes (s : Fin 6) (S : Finset J) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, i < j → j < k → k < l → 0 ≤ quartet s i j k l

private theorem available {s : Fin 6} {S : Finset J} (valid : Passes s S)
    {earlier : List J} (inside : ∀ i∈earlier,i∈S) {u v : J}
    (hu : u ∈ S) (hv : v ∈ S) (uv : u < v) : (blocked s earlier u).testBit v.val=false := by
  apply fold_safe
  intro val hm
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  by_cases ordered : i < j ∧ j < u
  · rw [if_pos ordered]
    exact (bad_quartet s i j u v ordered.1 ordered.2 uv).mpr
      (valid i (inside i hi) j (inside j hj) u hu v hv ordered.1 ordered.2 uv)
  · simp [ordered]

private def search (s : Fin 6) : Nat → List J → List J → Bool
  | 0, _, _ => true
  | k+1, chosen, options => if k+1 ≤ options.length then options.any fun u =>
      let bad := blocked s chosen u
      search s k (u::chosen) (options.filter fun v => decide (u<v) && !bad.testBit v.val)
    else false

private theorem sound {s : Fin 6} {S : Finset J} (valid : Passes s S) :
    ∀ (todo : List J), todo.Pairwise (·<·) → (∀ i∈todo, i∈S) →
      ∀ (chosen options : List J), (∀ i∈chosen, i∈S) → (∀ i∈todo, i∈options) →
        search s todo.length chosen options=true := by
  intro todo
  induction todo with
  | nil => intros; rfl
  | cons u rest ih =>
    intro ordered inside chosen options history cover
    have nd : (u::rest).Nodup := ordered.imp (fun h => ne_of_lt h)
    have enough : rest.length+1 ≤ options.length := nd.length_le_of_subset (fun _ h => cover _ h)
    rw [List.length_cons,search,if_pos enough]
    apply List.any_eq_true.mpr
    refine ⟨u,cover _ (.head _),ih (List.pairwise_cons.mp ordered).2
      (fun i hi => inside _ (.tail _ hi)) (u::chosen) _ ?_ ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact inside _ (.head _)
      · exact history i h
    · intro v hv
      have uv := (List.pairwise_cons.mp ordered).1 v hv
      apply List.mem_filter.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
      exact ⟨cover v (.tail _ hv),uv,available valid history (inside _ (.head _)) (inside _ (.tail _ hv)) uv⟩

private def side : List J := (List.finRange 22).filter (fun i => 2 ≤ i.val && i.val ≤ 18)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem exhausted : ∀ s, search s 7 [] (List.finRange 22)=false ∧ search s 4 [0,1] side=false := by
  decide +kernel

theorem no_seven (s : Fin 6) {S : Finset J} (size : S.card=7) : ¬Passes s S := by
  intro poly
  let t := S.sort (·≤·)
  have inSet (i : J) (hi : i∈t) : i∈S := (mem_sort (·≤·)).mp hi
  have win := sound poly t S.sortedLT_sort.pairwise inSet [] (List.finRange 22) (by simp) (by simp)
  have len : t.length=7 := by simp [t,size]
  rw [len,(exhausted s).1] at win
  contradiction

theorem no_supported_six (s : Fin 6) {T : Finset J} (size : T.card=4)
    (forward : ∀ i∈T, 2 ≤ i.val ∧ i.val ≤ 18) : ¬Passes s (insert 0 (insert 1 T)) := by
  intro poly
  let t := T.sort (·≤·)
  have inSet (i : J) (hi : i∈t) : i∈T := (mem_sort (·≤·)).mp hi
  have win := sound poly t T.sortedLT_sort.pairwise (fun i hi => by simp [inSet i hi])
    [0,1] side (by simp_all) (by
      intro i hi
      obtain ⟨low,high⟩ := forward i (inSet i hi)
      simp [side,low,high])
  have len : t.length=4 := by simp [t,size]
  rw [len,(exhausted s).2] at win
  contradiction

#print axioms general
#print axioms no_seven
#print axioms no_supported_six
end E107TwinSharpControl
