import RaisedSwitchedIncidence

/-! Eight exceptional incidences per row and column, represented by at most five labels. -/

namespace FriedlandEightLabels

structure Design (H L : Type) where
  node : H → L
  roots : H → Finset L
  excluded : H → Finset H
  transpose : H → Finset H
  degree : ∀ j, (roots j).card ≤ 5
  columns : ∀ j, (excluded j).card = 8
  rows : ∀ i, (transpose i).card = 8
  classified : ∀ i j, node i ∈ roots j ↔ i ∈ excluded j
  incidence : ∀ i j, i ∈ excluded j ↔ j ∈ transpose i

private def join {H L H' L' : Type} (a : Design H L) (b : Design H' L') :
    Design (H ⊕ H') (L ⊕ L') where
  node := Sum.map a.node b.node
  roots := Sum.elim (fun j => (a.roots j).map Function.Embedding.inl)
    (fun j => (b.roots j).map Function.Embedding.inr)
  excluded := Sum.elim (fun j => (a.excluded j).map Function.Embedding.inl)
    (fun j => (b.excluded j).map Function.Embedding.inr)
  transpose := Sum.elim (fun i => (a.transpose i).map Function.Embedding.inl)
    (fun i => (b.transpose i).map Function.Embedding.inr)
  degree := by rintro (j|j) <;> simpa using (by first | exact a.degree j | exact b.degree j)
  columns := by rintro (j|j) <;> simpa using (by first | exact a.columns j | exact b.columns j)
  rows := by rintro (i|i) <;> simpa using (by first | exact a.rows i | exact b.rows i)
  classified := by
    rintro (i|i) (j|j) <;> simp [Finset.mem_map, a.classified, b.classified]
  incidence := by
    rintro (i|i) (j|j) <;> simp [Finset.mem_map, a.incidence, b.incidence]

private def group {q : ℕ} (t : Fin q) : Finset (Fin q × Fin 8) :=
  Finset.univ.map ⟨fun k => (t,k),fun _ _ h => congrArg Prod.snd h⟩

private theorem in_group {q : ℕ} (i : Fin q × Fin 8) (t : Fin q) : i ∈ group t ↔ i.1=t := by
  rcases i with ⟨s,k⟩
  change (s,k) ∈ Finset.univ.map _ ↔ s=t
  constructor
  · rintro mem
    obtain ⟨a,_,eq⟩ := Finset.mem_map.mp mem
    exact (congrArg Prod.fst eq).symm
  · rintro rfl
    exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩

private def regular (q : ℕ) : Design (Fin q × Fin 8) (Fin q) where
  node := Prod.fst
  roots := fun i => {i.1}
  excluded := fun i => group i.1
  transpose := fun i => group i.1
  degree := by simp
  columns := by simp [group]
  rows := by simp [group]
  classified := by simp [in_group]
  incidence := by simp [in_group,eq_comm]

/-- At the end of the array three singleton labels precede paired labels.
The first twelve columns use two singleton labels and three paired labels.
All remaining columns use four paired labels. -/
private def shortNode {n : ℕ} (i : Fin n) : Fin 24 :=
  ⟨(if i.val<3 then i.val else 3+(i.val-3)/2)%24,Nat.mod_lt _ (by decide)⟩

private def shortRoots {n : ℕ} (j : Fin n) : Finset (Fin 24) :=
  let p := (n-3)/2
  let count := if j.val<12 then 3 else 4
  let start := if j.val<12 then 3*j.val else 4*j.val-12
  Finset.univ.filter (fun t => (t.val<3 ∧ j.val<12 ∧ t.val≠j.val/4) ∨
    (3≤t.val ∧ t.val<3+p ∧ (t.val-3+p-start%p)%p<count))

private def shortColumn {n : ℕ} (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => shortNode i ∈ shortRoots j)
private def shortRow {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => shortNode i ∈ shortRoots j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem short_counts : ∀ t : Fin 4, ∀ i : Fin (17+2*t.val),
    (shortRoots i).card ≤ 5 ∧ (shortColumn i).card=8 ∧ (shortRow i).card=8 :=
  by decide +kernel

private def shortDesign (t : Fin 4) : Design (Fin (17+2*t.val)) (Fin 24) where
  node := shortNode
  roots := shortRoots
  excluded := shortColumn
  transpose := shortRow
  degree := fun j => (short_counts t j).1
  columns := fun j => (short_counts t j).2.1
  rows := fun i => (short_counts t i).2.2
  classified := by simp [shortColumn]
  incidence := by simp [shortColumn,shortRow]

def head (q : ℕ) (t : Fin 4) :
    Design ((Fin q × Fin 8) ⊕ Fin (17+2*t.val)) (Fin q ⊕ Fin 24) :=
  join (regular q) (shortDesign t)

end FriedlandEightLabels
