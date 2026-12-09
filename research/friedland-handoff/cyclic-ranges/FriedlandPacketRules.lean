import Friedland431Wrapped
import Batteries.Tactic.OpenPrivate

/-! # Reusable packet schedules for complex generic tensor rank

A full group of ordinary marks and a small number of shared marks can be
checked once and replicated. The tight schedule below needs at most two
packet shapes. The general budget uses complete packets, at most one
partial packet, and ordinary one-group packets. These are sufficient
geometric criteria: a proposed chart still has to pass its rank checks.
The last theorem applies the tight schedule to the actual b=431 certificate. -/

open Case431

/- A two-template schedule for tensor normal spaces with less than one mark of spare capacity. -/

namespace FriedlandTightPackets

/-- Each complete block has zero slack. The remainder block carries exactly the global slack. -/
theorem schedule (H D q r : ℕ) (height : 0 < H) (relations : 0 < q) (fit : q ≤ r)
    (budget : H * r ≤ q * D) (tight : q * D - H * r < H) :
    let m := D / H
    let s := D % H
    let g := H.gcd s
    let k := H / g
    let e := s / g
    let t := q / k
    let u := q % k
    let P := k * m + e
    let E := u * m + u * e / k
    0 < k ∧ e < k ∧ q = k * t + u ∧ u < k ∧ r - q * m = q * s / H ∧
      r = t * P + E ∧ r - q = t * (P - k) + (E - u) ∧
      H * P = k * D ∧ H * E ≤ u * D ∧ u * D - H * E = q * D - H * r := by
  intro m s g k e t u P E
  have gp : 0 < g := Nat.gcd_pos_of_pos_left s height
  have kp : 0 < k := Nat.div_gcd_pos_of_pos_left s height
  have hg : g * k = H := Nat.mul_div_cancel' (Nat.gcd_dvd_left H s)
  have sg : g * e = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right H s)
  have rem : s < H := Nat.mod_lt _ height
  have ek : e < k := Nat.lt_of_mul_lt_mul_left (show g * e < g * k by rw [sg, hg]; exact rem)
  have dimension : H * m + s = D := Nat.div_add_mod _ _
  have batches : k * t + u = q := Nat.div_add_mod _ _
  have tail : u < k := Nat.mod_lt _ kp
  have density : H ≤ D := by
    apply Nat.le_of_mul_le_mul_left (c := q) _ relations
    exact (Nat.mul_comm q H).le.trans ((Nat.mul_le_mul_left H fit).trans budget)
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le height).mpr (by simpa only [Nat.one_mul] using density)
  have atFloor : q * D / H = r := by
    apply Nat.div_eq_of_lt_le
    · simpa only [Nat.mul_comm r H] using budget
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm r H]
      omega
  have raw : r = q * m + q * s / H := calc
    r = q * D / H := atFloor.symm
    _ = (H * (q * m) + q * s) / H := by rw [← dimension]; congr 1; ring
    _ = _ := Nat.mul_add_div height _ _
  have ratio : q * s / H = q * e / k := calc
    _ = g * (q * e) / (g * k) := by rw [hg, ← sg]; congr 1; ring
    _ = _ := Nat.mul_div_mul_left _ _ gp
  have shared : q * e / k = t * e + u * e / k := calc
    _ = (k * (t * e) + u * e) / k := by rw [← batches]; congr 1; ring
    _ = _ := Nat.mul_add_div kp _ _
  have marks : r = t * P + E := calc
    _ = q * m + (t * e + u * e / k) := by rw [raw, ratio, shared]
    _ = _ := by rw [← batches]; dsimp only [P, E]; ring
  have fullRoom : k ≤ P := (Nat.le_mul_of_pos_right k mp).trans (Nat.le_add_right _ _)
  have lastRoom : u ≤ E := (Nat.le_mul_of_pos_right u mp).trans (Nat.le_add_right _ _)
  have columns : t * (P - k) + (E - u) + q = r := calc
    _ = t * ((P - k) + k) + ((E - u) + u) := by rw [← batches]; ring
    _ = _ := by rw [Nat.sub_add_cancel fullRoom, Nat.sub_add_cancel lastRoom, ← marks]
  have align : H * e = k * s := calc
    _ = k * (g * e) := by rw [← hg]; ring
    _ = _ := by rw [sg]
  have perfect : H * P = k * D := calc
    _ = k * (H * m) + H * e := by dsimp only [P]; ring
    _ = k * (H * m + s) := by rw [align]; ring
    _ = _ := by rw [dimension]
  have capacity : q * D = t * (H * P) + u * D := by rw [← batches, perfect]; ring
  have used : H * r = t * (H * P) + H * E := by rw [marks]; ring
  have sharedMarks : r - q * m = q * s / H := by rw [raw, Nat.add_sub_cancel_left]
  exact ⟨kp, ek, batches.symm, tail, sharedMarks, marks, by omega, perfect, by omega, by omega⟩

private theorem sum_one_more (t x y : ℕ) :
    (∑ i : Fin (t + 1), Fin.cases y (fun _ : Fin t => x) i) = t * x + y := by
  rw [Fin.sum_univ_succ]
  simp [Nat.add_comm]

private theorem assemble {a b c r t k u P E : ℕ} (positive : 0 < r)
    (cost : (a + b + c - 2) * (r - 1) < a * b * c)
    (marks : t * P + E = r) (widths : t * (P - k) + (E - u) = c) (empty : u = 0 → E = 0)
    (full : 0 < t → CriticalThreeNormals.Augmented ℂ a b r P (P - k))
    (last : 0 < u → CriticalThreeNormals.Augmented ℂ a b r E (E - u)) :
    Arxiv.«0805.3777».IsGenericRank [a, b, c] r := by
  by_cases noTail : u = 0
  · have emptyMarks := empty noTail
    have mass : t * P = r := by simpa only [emptyMarks, Nat.add_zero] using marks
    have sides : t * (P - k) = c := by simpa only [emptyMarks, Nat.zero_sub, Nat.add_zero] using widths
    apply CriticalOrbitVerifier.rank_of_packets (g := t) (fun _ => P - k) (fun _ => P) positive cost
    · simpa using mass.le
    · simpa using sides
    · exact fun i => full ((Nat.zero_le i.val).trans_lt i.isLt)
  · let mark (i : Fin (t + 1)) := Fin.cases (motive := fun _ => ℕ) E (fun _ : Fin t => P) i
    let width (i : Fin (t + 1)) := Fin.cases (motive := fun _ => ℕ) (E - u) (fun _ : Fin t => P - k) i
    apply CriticalOrbitVerifier.rank_of_packets width mark positive cost
    · exact (sum_one_more t P E).le.trans marks.le
    · exact (sum_one_more t (P - k) (E - u)).trans widths
    · intro i
      refine Fin.cases (motive := fun j => CriticalThreeNormals.Augmented ℂ a b r (mark j) (width j))
        ?_ (fun j => ?_) i
      · exact last (Nat.pos_of_ne_zero noTail)
      · exact full ((Nat.zero_le j.val).trans_lt j.isLt)

/-- Certified augmented packets may come from different charts. Only the shapes used by
the schedule require witnesses. -/
theorem rank_of_two_packets (a b c r H : ℕ) (height : 0 < H) (relations : 0 < r - c)
    (budget : H * r ≤ (r - c) * (a * b - r)) (tight : (r - c) * (a * b - r) - H * r < H)
    (cost : (a + b + c - 2) * (r - 1) < a * b * c) :
    let q := r - c
    let D := a * b - r
    let m := D / H
    let s := D % H
    let g := H.gcd s
    let k := H / g
    let e := s / g
    let t := q / k
    let u := q % k
    let P := k * m + e
    let E := u * m + u * e / k
    (0 < t → CriticalThreeNormals.Augmented ℂ a b r P (P - k)) →
    (0 < u → CriticalThreeNormals.Augmented ℂ a b r E (E - u)) →
    Arxiv.«0805.3777».IsGenericRank [a, b, c] r := by
  intro q D m s g k e t u P E full last
  obtain ⟨_, _, _, _, _, mass, widths, _, _, _⟩ :=
    schedule H D q r height relations (Nat.sub_le _ _) budget tight
  change r = t * P + E at mass
  change r - q = t * (P - k) + (E - u) at widths
  have rem : r - q = c := by dsimp only [q]; omega
  refine assemble (by omega) cost mass.symm (widths.symm.trans rem) ?_ full last
  intro zero
  change u * m + u * e / k = 0
  simp only [zero, Nat.zero_mul, Nat.zero_div, Nat.add_zero]

theorem rank_430_of_packets
    (full : CriticalThreeNormals.Augmented ℂ 10 430 3852 224 219)
    (last : CriticalThreeNormals.Augmented ℂ 10 430 3852 44 43) :
    Arxiv.«0805.3777».IsGenericRank [10, 430, 3766] 3852 :=
  rank_of_two_packets 10 430 3766 3852 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => full) (fun _ => last)

theorem rank_431_of_packets
    (full : CriticalThreeNormals.Augmented ℂ 10 431 3861 449 439)
    (last : CriticalThreeNormals.Augmented ℂ 10 431 3861 269 263) :
    Arxiv.«0805.3777».IsGenericRank [10, 431, 3775] 3861 :=
  rank_of_two_packets 10 431 3775 3861 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => full) (fun _ => last)

/-- The next width has zero shared remainder, hence one ordinary packet size suffices. -/
theorem rank_432_of_packet (full : CriticalThreeNormals.Augmented ℂ 10 432 3870 45 44) :
    Arxiv.«0805.3777».IsGenericRank [10, 432, 3784] 3870 :=
  rank_of_two_packets 10 432 3784 3870 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ => full) (fun impossible => False.elim (Nat.not_lt_zero _ impossible))

end FriedlandTightPackets

/- A greedy schedule of complete packets, one partial packet and ordinary groups. -/

namespace FriedlandLoosePackets

structure Packing where
  full : ℕ
  partialRows : ℕ
  partialShared : ℕ
  ordinary : ℕ
  deriving DecidableEq, Repr

/-- Each complete packet spends E shared marks on K relations. -/
def pack (q K E v : ℕ) : Packing :=
  let t := q / K
  let f := if E = 0 then 0 else min t (v / E)
  let x := v - f * E
  let w := if x = 0 then 0 else if f < t then K else q % K
  ⟨f, w, x, q - (f * K + w)⟩

theorem zero_shared (q K E : ℕ) : pack q K E 0 = ⟨0, 0, 0, q⟩ := by
  by_cases h : E = 0 <;> simp [pack, h]

/-- Complete packets go first. A partial packet uses either a whole group or the final remainder. -/
theorem allocation (q K E e v : ℕ) (kp : 0 < K) (smaller : e ≤ E)
    (empty : q % K = 0 → e = 0) (fit : v ≤ (q / K) * E + e) :
    let A := pack q K E v
    A.full ≤ q / K ∧ (0 < A.full → 0 < E) ∧
      A.full * K + A.partialRows + A.ordinary = q ∧ A.full * E + A.partialShared = v ∧
      (A.partialShared = 0 → A.partialRows = 0) ∧
      (0 < A.partialShared →
        (A.partialRows = K ∧ 0 < A.partialRows ∧ A.partialShared < E) ∨
        (A.partialRows = q % K ∧ 0 < A.partialRows ∧ A.partialShared ≤ e)) := by
  intro A
  let t := q / K
  let u := q % K
  let f := A.full
  let x := A.partialShared
  let w := A.partialRows
  have fdef : f = if E = 0 then 0 else min t (v / E) := rfl
  have xdef : x = v - f * E := rfl
  have wdef : w = if x = 0 then 0 else if f < t then K else u := rfl
  change v ≤ t * E + e at fit
  change u = 0 → e = 0 at empty
  have qr : t * K + u = q := Nat.div_add_mod' q K
  have fb : f ≤ t := by rw [fdef]; split <;> simp_all only [Nat.zero_le, Nat.min_le_left]
  have fp : 0 < f → 0 < E := by
    intro pos
    by_contra! nul
    rw [fdef, if_pos (show E = 0 by omega)] at pos
    omega
  have spent : f * E ≤ v := by
    by_cases nul : E = 0
    · rw [nul, Nat.mul_zero]; omega
    · rw [fdef, if_neg nul]
      exact (Nat.mul_le_mul_right E (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self v E)
  have eqv : f * E + x = v := by rw [xdef]; exact Nat.add_sub_of_le spent
  have none : x = 0 → w = 0 := by intro nul; rw [wdef, if_pos nul]
  have allowed : f * K + w ≤ q := by
    by_cases nul : x = 0
    · rw [none nul, Nat.add_zero]
      exact (Nat.mul_le_mul_right K fb).trans (by omega)
    by_cases beforeTail : f < t
    · rw [wdef, if_neg nul, if_pos beforeTail]
      have next := Nat.mul_le_mul_right K (show f + 1 ≤ t by omega)
      rw [Nat.add_mul, Nat.one_mul] at next
      omega
    · rw [wdef, if_neg nul, if_neg beforeTail, show f = t by omega, qr]
  have groups : f * K + w + A.ordinary = q :=
    Nat.add_sub_of_le allowed
  refine ⟨fb, fp, groups, eqv, none, ?_⟩
  intro pos
  change 0 < x at pos
  change (w = K ∧ 0 < w ∧ x < E) ∨ (w = u ∧ 0 < w ∧ x ≤ e)
  by_cases beforeTail : f < t
  · have price : 0 < E := by
      by_contra! nil
      have nul : E = 0 := by omega
      rw [nul, Nat.mul_zero, Nat.zero_add] at fit
      omega
    have used : f = v / E := by
      rw [fdef, if_neg price.ne'] at beforeTail ⊢
      omega
    have rows : w = K := by rw [wdef, if_neg pos.ne', if_pos beforeTail]
    refine Or.inl ⟨rows, by rwa [rows], ?_⟩
    have division := Nat.div_add_mod' v E
    have remainder := Nat.mod_lt v price
    rw [used] at eqv
    omega
  · have fixed : f = t := by omega
    have rows : w = u := by rw [wdef, if_neg pos.ne', if_neg beforeTail]
    have tail : x ≤ e := by rw [fixed] at eqv; omega
    exact Or.inr ⟨rows, by by_contra! zero; have := empty (by omega); omega, tail⟩

/-- Both point counts are integral, all the relations are used, and the partial packet meets
the normal-space capacity by itself. -/
theorem sizes (H s K q m v : ℕ) (height : 0 < H) (kp : 0 < K) (ordinary : 1 ≤ m)
    (fit : v ≤ (q / K) * (K * s / H) + (q % K) * s / H) :
    let E := K * s / H
    let A := pack q K E v
    let P := K * m + E
    let B := A.partialRows * m + A.partialShared
    A.full * P + B + A.ordinary * m = q * m + v ∧
      A.full * (P - K) + (B - A.partialRows) + A.ordinary * (m - 1) = q * m + v - q ∧
      H * A.partialShared ≤ A.partialRows * s ∧ (A.partialShared = 0 → A.partialRows = 0) ∧
      v ≤ q * s / H := by
  intro E A P B
  let u := q % K
  let e := u * s / H
  have ub : u < K := Nat.mod_lt q kp
  have smaller : e ≤ E := Nat.div_le_div_right (Nat.mul_le_mul_right s ub.le)
  have empty : u = 0 → e = 0 := by intro nul; simp [e, nul]
  obtain ⟨_, _, groups, shares, none, shape⟩ := allocation q K E e v kp smaller empty fit
  change A.full * K + A.partialRows + A.ordinary = q at groups
  change A.full * E + A.partialShared = v at shares
  have marks : A.full * P + B + A.ordinary * m = q * m + v := calc
    _ = (A.full * K + A.partialRows + A.ordinary) * m + (A.full * E + A.partialShared) := by
      dsimp only [P, B]; ring
    _ = _ := by rw [groups, shares]
  have pr : K ≤ P := (Nat.le_mul_of_pos_right K ordinary).trans (Nat.le_add_right _ _)
  have br : A.partialRows ≤ B :=
    (Nat.le_mul_of_pos_right A.partialRows ordinary).trans (Nat.le_add_right _ _)
  have width : A.full * (P - K) + (B - A.partialRows) + A.ordinary * (m - 1) + q = q * m + v := calc
    _ = A.full * ((P - K) + K) + ((B - A.partialRows) + A.partialRows) +
        A.ordinary * ((m - 1) + 1) := by rw [← groups]; ring
    _ = _ := by rw [Nat.sub_add_cancel pr, Nat.sub_add_cancel br, Nat.sub_add_cancel ordinary, marks]
  have fullCap : H * E ≤ K * s := (Nat.mul_comm H E).le.trans (Nat.div_mul_le_self _ _)
  have tailCap : H * e ≤ u * s := (Nat.mul_comm H e).le.trans (Nat.div_mul_le_self _ _)
  have global : H * v ≤ q * s := calc
    _ ≤ H * ((q / K) * E + e) := Nat.mul_le_mul_left H fit
    _ = (q / K) * (H * E) + H * e := by ring
    _ ≤ (q / K) * (K * s) + u * s := Nat.add_le_add (Nat.mul_le_mul_left _ fullCap) tailCap
    _ = ((q / K) * K + u) * s := by ring
    _ = _ := by rw [show (q / K) * K + u = q from Nat.div_add_mod' _ _]
  refine ⟨marks, by omega, ?_, none, (Nat.le_div_iff_mul_le height).mpr ((Nat.mul_comm v H).le.trans global)⟩
  by_cases null : A.partialShared = 0
  · rw [null, Nat.mul_zero]; exact Nat.zero_le _
  rcases shape (Nat.pos_of_ne_zero null) with ⟨rows, _, low⟩ | ⟨rows, _, low⟩
  · change A.partialRows = K at rows
    rw [rows]
    exact (Nat.mul_le_mul_left H low.le).trans fullCap
  · change A.partialRows = u at rows
    rw [rows]
    exact (Nat.mul_le_mul_left H low).trans tailCap

private theorem rank_of_family {I : Type} [Fintype I] {a b c r : ℕ} (mark width : I → ℕ)
    (positive : 0 < r) (cost : (a + b + c - 2) * (r - 1) < a * b * c)
    (marks : (∑ i, mark i) = r) (widths : (∑ i, width i) = c)
    (each : ∀ i, CriticalThreeNormals.Augmented ℂ a b r (mark i) (width i)) :
    Arxiv.«0805.3777».IsGenericRank [a, b, c] r := by
  classical
  let e := (Fintype.equivFin I).symm
  exact CriticalOrbitVerifier.rank_of_packets (fun i => width (e i)) (fun i => mark (e i)) positive cost
    ((e.sum_comp mark).le.trans marks.le) ((e.sum_comp width).trans widths) (fun i => each (e i))

private theorem empty_packet (a b r : ℕ) : CriticalThreeNormals.Augmented ℂ a b r 0 0 := by
  refine ⟨0, 0, 0, 0, 0, ?_⟩
  intro T
  exact ⟨0, 0, 0, 0, fun _ _ k => Fin.elim0 k⟩

/-- The actual augmented geometric inputs are one complete packet, one partial packet and one
ordinary packet. A witness is required only for each shape used at least once. -/
theorem rank_of_greedy (a b c r H K : ℕ) (height : 0 < H) (kp : 0 < K)
    (relations : 0 < r - c) (ordinary : H ≤ a * b - r)
    (base : (r - c) * ((a * b - r) / H) ≤ r) (cost : (a + b + c - 2) * (r - 1) < a * b * c) :
    let q := r - c
    let D := a * b - r
    let m := D / H
    let s := D % H
    let v := r - q * m
    let E := K * s / H
    let A := pack q K E v
    let P := K * m + E
    let B := A.partialRows * m + A.partialShared
    v ≤ (q / K) * E + (q % K) * s / H →
    (0 < A.full → CriticalThreeNormals.Augmented ℂ a b r P (P - K)) →
    (0 < A.partialShared → CriticalThreeNormals.Augmented ℂ a b r B (B - A.partialRows)) →
    (0 < A.ordinary → CriticalThreeNormals.Augmented ℂ a b r m (m - 1)) →
    Arxiv.«0805.3777».IsGenericRank [a, b, c] r := by
  intro q D m s v E A P B fit full last single
  have mp : 1 ≤ m := (Nat.le_div_iff_mul_le height).mpr (by simpa only [Nat.one_mul] using ordinary)
  obtain ⟨mass, third, _, none, _⟩ := sizes H s K q m v height kp mp fit
  change A.full * P + B + A.ordinary * m = q * m + v at mass
  change A.full * (P - K) + (B - A.partialRows) + A.ordinary * (m - 1) = q * m + v - q at third
  have total : q * m + v = r := Nat.add_sub_of_le base
  have leftover : r - q = c := by dsimp only [q]; omega
  rw [total] at mass third
  rw [leftover] at third
  have partialPacket : CriticalThreeNormals.Augmented ℂ a b r B (B - A.partialRows) := by
    by_cases used : 0 < A.partialShared
    · exact last used
    have zero : A.partialShared = 0 := by omega
    have rows : A.partialRows = 0 := none zero
    have size : B = 0 := by dsimp only [B]; rw [rows, zero, Nat.zero_mul, Nat.add_zero]
    simpa only [size, Nat.zero_sub] using empty_packet a b r
  let I := Fin A.full ⊕ (Unit ⊕ Fin A.ordinary)
  let mark : I → ℕ := Sum.elim (fun _ => P) (Sum.elim (fun _ => B) (fun _ => m))
  let width : I → ℕ := Sum.elim (fun _ => P - K) (Sum.elim (fun _ => B - A.partialRows) (fun _ => m - 1))
  apply rank_of_family mark width (by omega) cost
  · simpa [I, mark, Fintype.sum_sum_type, Nat.add_assoc] using mass
  · simpa [I, width, Fintype.sum_sum_type, Nat.add_assoc] using third
  · rintro (i | _ | i)
    · exact full ((Nat.zero_le i.val).trans_lt i.isLt)
    · exact partialPacket
    · exact single ((Nat.zero_le i.val).trans_lt i.isLt)

end FriedlandLoosePackets

/- The five additional two-fifths endpoints specialized to their used packet shapes. -/

namespace FriedlandLoosePackets.Examples

private abbrev Aug := CriticalThreeNormals.Augmented ℂ
open Arxiv.«0805.3777»

/-- Eighteen packets with four shared marks and five ordinary groups. -/
theorem at_464 (full : Aug 10 464 4157 219 214) (ordinary : Aug 10 464 4157 43 42) :
    IsGenericRank [10, 464, 4062] 4157 :=
  rank_of_greedy 10 464 4062 4157 11 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ => full)
    (fun h => False.elim (Nat.not_lt_zero _ h)) (fun _ => ordinary)

/-- Nineteen copies of one packet use all ninety-five relations. -/
theorem at_475 (full : Aug 10 475 4256 224 219) : IsGenericRank [10, 475, 4161] 4256 :=
  rank_of_greedy 10 475 4161 4256 11 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ => full)
    (fun h => False.elim (Nat.not_lt_zero _ h)) (fun h => False.elim (Nat.not_lt_zero _ h))

/-- Twenty three-shared packets, one two-shared packet and seven ordinary groups. -/
theorem at_507 (full : Aug 10 507 4542 203 198) (part : Aug 10 507 4542 202 197)
    (ordinary : Aug 10 507 4542 40 39) : IsGenericRank [10, 507, 4430] 4542 :=
  rank_of_greedy 10 507 4430 4542 13 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ => full) (fun _ => part) (fun _ => ordinary)

/-- The final two relations use one shared mark after twenty-two complete packets. -/
theorem at_510 (full : Aug 10 510 4569 204 199) (part : Aug 10 510 4569 81 79) :
    IsGenericRank [10, 510, 4457] 4569 :=
  rank_of_greedy 10 510 4457 4569 13 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ => full) (fun _ => part)
    (fun h => False.elim (Nat.not_lt_zero _ h))

/-- Fourteen copies of one eight-relation packet use all ninety-eight shared marks. -/
theorem at_511 (full : Aug 10 511 4578 327 319) : IsGenericRank [10, 511, 4466] 4578 :=
  rank_of_greedy 10 511 4466 4578 13 8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ => full)
    (fun h => False.elim (Nat.not_lt_zero _ h)) (fun h => False.elim (Nat.not_lt_zero _ h))

end FriedlandLoosePackets.Examples

namespace Case431.Friedland431

open B431Numbers
open private chartColors from Friedland431Wrapped
local instance : Fact (Nat.Prime 7723) := ⟨by norm_num⟩

theorem rank_by_repeated_packets : Arxiv.«0805.3777».IsGenericRank [10,431,3775] 3861 := by
  apply FriedlandTightPackets.rank_431_of_packets
  · exact B431Physical.chart.marked_light data packet10x9 chartColors (fun _ _ => rfl) (9 : ZMod 7723)
      primitive lookup basisLight ordinaryInjective packet10x9Good (by decide)
  · exact B431Physical.chart.marked_light data packet6x5 chartColors (fun _ _ => rfl) (9 : ZMod 7723)
      primitive lookup basisLight ordinaryInjective packet6x5Good (by decide)

end Case431.Friedland431

#print axioms FriedlandTightPackets.schedule
#print axioms FriedlandTightPackets.rank_of_two_packets
#print axioms FriedlandLoosePackets.rank_of_greedy
#print axioms Case431.Friedland431.rank_by_repeated_packets
