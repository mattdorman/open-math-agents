import Mathlib

/-! # Four opposite-vertex windows on the seventeen flanks

The natural angular order and the far angular order (which exchanges labels
4 and 5) give 153 different crossing windows. Four windows that share no
pentagon gate have total size at most 33 if no row is full, and at most 32
if at most three rows are hit three times. These finite bounds are sharp.
-/
namespace E107WindowIncidence
open Finset
abbrev Flank := Fin 17
abbrev Column := Fin 4
abbrev Gate := Fin 4

/-- The flank index is the stationary label minus two. -/
def otherRank (i : Flank) : ℕ := (Equiv.swap (2 : Flank) 3 i).val

def window (l r : Fin 18) : Finset Flank :=
  univ.filter fun i => i.val < r.val ∧ l.val ≤ otherRank i

@[simp] theorem mem_window {l r : Fin 18} {i : Flank} :
    i∈window l r ↔ i.val < r.val ∧ l.val ≤ otherRank i := by simp [window]

/-- The four endpoint pairs have stationary labels (2,4), (4,7), (8,10), (12,14). -/
def gate (g : Gate) : Flank × Flank := ![(0,2),(2,5),(6,8),(10,12)] g

def Covers (g : Gate) (S : Finset Flank) : Prop := (gate g).1∈S ∧ (gate g).2∈S
instance (g : Gate) (S : Finset Flank) : Decidable (Covers g S) := by unfold Covers;infer_instance

def row (M : Column → Finset Flank) (i : Flank) : Finset Column := univ.filter fun j => i∈M j

theorem sum_rows (M : Column → Finset Flank) : (∑ i, (row M i).card) = ∑ j, (M j).card := by
  simp only [row,Finset.card_filter]
  rw [sum_comm]
  simp

private abbrev Group := Fin 11
private abbrev Entry := ℕ × ℕ

-- A group is the exact set of gates a window covers.
private def pattern (g : Group) : ℕ := #[0,1,2,3,4,6,7,8,12,14,15][g.val]!
private def cap (g : Group) : ℕ := #[6,5,7,8,8,11,12,10,13,16,17][g.val]!

-- Precisely the windows within two of their group maximum (mask, size).
private def near (g : Group) : List Entry := #[
  [(30,4),(240,4),(1920,4),(3840,4),(3968,5),(30720,4),(61440,4),(63488,5),(122880,4),(126976,5),(129024,6)],
  [(7,3),(15,4),(31,5)],
  [(62,5),(124,5),(126,6),(244,5),(252,6),(254,7)],
  [(63,6),(127,7),(255,8)],
  [(1008,6),(2016,6),(2032,7),(4032,6),(4064,7),(4080,8)],
  [(1022,9),(2044,9),(2046,10),(4084,9),(4092,10),(4094,11)],
  [(1023,10),(2047,11),(4095,12)],
  [(32640,8),(65280,8),(65408,9),(130560,8),(130816,9),(130944,10)],
  [(32752,11),(65504,11),(65520,12),(131008,11),(131040,12),(131056,13)],
  [(32766,14),(65532,14),(65534,15),(131060,14),(131068,15),(131070,16)],
  [(32767,15),(65535,16),(131071,17)]
  ][g.val]!

private def decode (m : ℕ) : Finset Flank := univ.filter fun i => m.testBit i.val=true
private def Describes (g : Group) (s : Finset Flank) : Prop :=
  s.card ≤ cap g ∧
  (∀ e : Gate, (pattern g).testBit e.val=true ↔ Covers e s) ∧
  (cap g ≤ s.card+2 → ∃ a∈near g, s.card=a.2 ∧ s=decode a.1)
private instance (g s) : Decidable (Describes g s) := by unfold Describes;infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem window_class : ∀l r, ∃g, Describes g (window l r) := by decide +kernel

private def apart (a b : Group) : Prop := pattern a &&& pattern b=0
private instance (a b) : Decidable (apart a b) := by unfold apart;infer_instance
private def compatible (a b c d : Group) : Prop :=
  apart a b ∧ apart a c ∧ apart a d ∧ apart b c ∧ apart b d ∧ apart c d
private instance (a b c d) : Decidable (compatible a b c d) := by unfold compatible;infer_instance

private theorem separated : ∀a b, (∀e : Gate, (pattern a).testBit e.val=true →
    (pattern b).testBit e.val≠true) → apart a b := by decide +kernel

private theorem cap_bound : ∀a b c d, compatible a b c d → cap a+cap b+cap c+cap d≤35 := by
  decide +kernel

private def tally (a b c d : Entry) (i : Flank) : ℕ :=
  (if a.1.testBit i.val then 1 else 0)+(if b.1.testBit i.val then 1 else 0)+
  (if c.1.testBit i.val then 1 else 0)+(if d.1.testBit i.val then 1 else 0)

private def TerminalRows (a b c d : Entry) : Prop :=
  (∀i, 3≤tally a b c d i ↔ 11 ≤ i.val) ∧
  ∀i : Flank,12 ≤ i.val → a.1.testBit i.val=a.1.testBit 12 ∧ b.1.testBit i.val=b.1.testBit 12 ∧
    c.1.testBit i.val=c.1.testBit 12 ∧ d.1.testBit i.val=d.1.testBit 12
private instance (a b c d) : Decidable (TerminalRows a b c d) := by unfold TerminalRows;infer_instance

-- Only 38 unordered quadruples can reach 33. Test a prefix only if it
-- still reaches 33 when every remaining column takes its group's maximum.
private theorem high_cases : ∀ga gb gc gd, compatible ga gb gc gd →
    33≤cap ga+cap gb+cap gc+cap gd →
    ∀a∈near ga, 33≤a.2+cap gb+cap gc+cap gd →
    ∀b∈near gb, 33≤a.2+b.2+cap gc+cap gd →
    ∀c∈near gc, 33≤a.2+b.2+c.2+cap gd →
    ∀d∈near gd, 33≤a.2+b.2+c.2+d.2 →
      (∃i, 4≤tally a b c d i) ∨
      (a.2+b.2+c.2+d.2=33 ∧ TerminalRows a b c d) := by
  decide +kernel

/-- A 33-hit configuration without a full row has its three-hit rows exactly at
stationary labels 13 through 18. The final five meet the same three columns. -/
theorem large_total_tail (M : Column → Finset Flank) (windows : ∀j, ∃l r, M j=window l r)
    (gates : ∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k))
    (large : 33≤∑j, (M j).card) :
    (∃i, 4≤(row M i).card) ∨
      ((∑j, (M j).card)=33 ∧ (univ.filter fun i => 3≤(row M i).card)=(univ.filter fun i : Flank => 11 ≤ i.val) ∧
       ∀i : Flank,12 ≤ i.val → row M i=row M 12) := by
  have classified (j : Column) : ∃g, Describes g (M j) := by
    obtain ⟨l,r,h⟩:=windows j
    exact h ▸ window_class l r
  choose group spec using classified
  have distinct {j k : Column} (ne : j≠k) : apart (group j) (group k) :=
    separated _ _ fun e x y => gates e j k ne (((spec j).2.1 e).mp x) (((spec k).2.1 e).mp y)
  have compat : compatible (group 0) (group 1) (group 2) (group 3) :=
    ⟨distinct (by decide),distinct (by decide),distinct (by decide),
     distinct (by decide),distinct (by decide),distinct (by decide)⟩
  have upper := cap_bound _ _ _ _ compat
  have h0 := (spec 0).1
  have h1 := (spec 1).1
  have h2 := (spec 2).1
  have h3 := (spec 3).1
  rw [Fin.sum_univ_four] at large ⊢
  obtain ⟨a,ha,sa,da⟩ := (spec 0).2.2 (by omega)
  obtain ⟨b,hb,sb,db⟩ := (spec 1).2.2 (by omega)
  obtain ⟨c,hc,sc,dc⟩ := (spec 2).2.2 (by omega)
  obtain ⟨d,hd,sd,dd⟩ := (spec 3).2.2 (by omega)
  have count (i : Flank) : (row M i).card=tally a b c d i := by
    rw [row,Finset.card_filter,Fin.sum_univ_four,da,db,dc,dd]
    simp only [decode,mem_filter,mem_univ,true_and,tally,Nat.add_assoc]
  rcases high_cases _ _ _ _ compat (by omega) a ha (by omega) b hb (by omega)
    c hc (by omega) d hd (by omega) with full|⟨total,which,constant⟩
  · obtain ⟨i,hi⟩:=full
    exact Or.inl ⟨i,(count i).symm ▸ hi⟩
  · right
    refine ⟨by omega,?_,?_⟩
    · ext i
      simp only [mem_filter,mem_univ,true_and,count]
      exact which i
    · intro i hi
      obtain ⟨pa,pb,pc,pd⟩:=constant i hi
      have sameAt {S : Finset Flank} {mask : ℕ} (eq : S=decode mask)
          (bits : mask.testBit i.val=mask.testBit 12) : i∈S ↔ (12 : Flank)∈S := by
        simp only [eq,decode,mem_filter,mem_univ,true_and,bits,show (12 : Flank).val=12 from rfl]
      ext j
      simp only [row,mem_filter,mem_univ,true_and]
      fin_cases j
      · exact sameAt da pa
      · exact sameAt db pb
      · exact sameAt dc pc
      · exact sameAt dd pd

/-- The last five flanks all meet the old triple at stationary label 14. -/
theorem terminal_triple (M : Column → Finset Flank) (windows : ∀j, ∃l r, M j=window l r)
    (gates : ∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k))
    (noFull : ∀i, (row M i).card≤3) (large : 33≤∑j, (M j).card) :
    (row M 12).card=3 ∧ ∀i : Flank,12 ≤ i.val → row M i=row M 12 := by
  rcases large_total_tail M windows gates large with ⟨i,excess⟩|⟨_,which,constant⟩
  · have := noFull i;omega
  · have member : (12:Flank)∈univ.filter (fun i => 3≤(row M i).card) := by rw [which];decide
    exact ⟨Nat.le_antisymm (noFull 12) (mem_filter.mp member).2,constant⟩

/-- At least 33 hits force a full row or exactly 33 hits with six triple rows. -/
theorem large_total (M : Column → Finset Flank) (windows : ∀j, ∃l r, M j=window l r)
    (gates : ∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k))
    (large : 33≤∑j, (M j).card) :
    (∃i, 4≤(row M i).card) ∨
      ((∑j, (M j).card)=33 ∧ (univ.filter fun i => 3≤(row M i).card).card=6) := by
  rcases large_total_tail M windows gates large with full|⟨total,which,_⟩
  · exact Or.inl full
  · exact Or.inr ⟨total,by rw [which];decide +kernel⟩

theorem four_window_bound_33 (M : Column → Finset Flank) (windows : ∀j, ∃l r, M j=window l r)
    (gates : ∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k))
    (noFull : ∀i, (row M i).card≤3) : (∑j, (M j).card)≤33 := by
  by_contra! large
  rcases large_total M windows gates (by omega) with ⟨i,tooMany⟩|⟨eq,_⟩
  · have := noFull i;omega
  · omega

theorem four_window_bound (M : Column → Finset Flank) (windows : ∀j, ∃l r, M j=window l r)
    (gates : ∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k))
    (noFull : ∀i, (row M i).card≤3)
    (fewTriple : (univ.filter fun i => 3≤(row M i).card).card≤3) : (∑j, (M j).card)≤32 := by
  by_contra! large
  rcases large_total M windows gates (by omega) with ⟨i,tooMany⟩|⟨_,tooMany⟩
  · have := noFull i;omega
  · omega

/-- Both endpoints move monotonically in this attaining window model.
Exactly one flank is hit three times. -/
theorem sharp_32_ordered : ∃l r : Column → Fin 18, Monotone l ∧ Monotone r ∧
    let M := fun j => window (l j) (r j)
    (∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k)) ∧ (∀i, (row M i).card≤3) ∧
    (univ.filter fun i => 3≤(row M i).card).card=1 ∧ (∑j, (M j).card)=32 := by
  let l : Column → Fin 18 := ![0,1,7,11]
  let r : Column → Fin 18 := ![5,12,17,17]
  exact ⟨l,r,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- At the finite window level the stronger estimate is attained. -/
theorem sharp_32 : ∃M : Column → Finset Flank, (∀j, ∃l r, M j=window l r) ∧
    (∀g j k, j≠k → Covers g (M j) → ¬Covers g (M k)) ∧ (∀i, (row M i).card≤3) ∧
    (univ.filter fun i => 3≤(row M i).card).card≤3 ∧ (∑j, (M j).card)=32 := by
  obtain ⟨l,r,_,_,exclusive,short,one,total⟩:=sharp_32_ordered
  exact ⟨fun j => window (l j) (r j),fun j => ⟨l j,r j,rfl⟩,exclusive,short,one.le.trans (by decide),total⟩

#print axioms large_total
#print axioms terminal_triple
#print axioms four_window_bound
#print axioms sharp_32_ordered
#print axioms sharp_32
end E107WindowIncidence
