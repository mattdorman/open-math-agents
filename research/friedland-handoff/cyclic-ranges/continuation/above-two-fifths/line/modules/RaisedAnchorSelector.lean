import RaisedAnchorLift

/-! An explicit finite selector for positive-mass source anchors on the
first raised two-fifths ray. Each tested phase propagates by exact period
arithmetic. The six exceptions refer to this positive T-anchor construction. -/

namespace FriedlandAnchorTable

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third price)
open FriedlandRaised (predicted affine)
open FriedlandCompleteLine (closedRank)

abbrev Negative (s : ℕ) : Prop :=
  24*affine s+1720 < 25*(third s+1)

abbrev Hard (s : ℕ) : Prop :=
  s=25 ∨ s=26 ∨ s=27 ∨ s=50 ∨ s=98 ∨ s=99

abbrev Active (s : ℕ) : Prop := Negative s ∧ ¬Hard s

private structure Plan where
  threshold : ℕ
  period : ℕ
  sources : List Seed

private def plan : ℕ → Plan
  | 3 => ⟨8, 3, [(49,1), (97,1), (97,1)]⟩
  | 4 => ⟨12, 11, [(73,2), (97,3), (97,3), (97,3)]⟩
  | 6 => ⟨4, 3, [(27,2), (99,1)]⟩
  | 7 => ⟨6, 11, [(2,5), (98,2), (27,4)]⟩
  | 8 => ⟨4, 3, [(27,2), (101,1)]⟩
  | 9 => ⟨4, 3, [(52,2), (77,1)]⟩
  | 11 => ⟨4, 2, [(77,1), (54,1)]⟩
  | 12 => ⟨5, 3, [(77,2), (55,1)]⟩
  | 14 => ⟨4, 2, [(7,1), (7,1)]⟩
  | 17 => ⟨4, 2, [(102,1), (35,1)]⟩
  | 19 => ⟨5, 2, [(57,1), (82,1)]⟩
  | 22 => ⟨5, 5, [(102,2), (40,3)]⟩
  | 28 => ⟨5, 3, [(2,2), (26,1)]⟩
  | 29 => ⟨8, 2, [(2,1), (27,1)]⟩
  | 31 => ⟨4, 2, [(27,1), (4,1)]⟩
  | 32 => ⟨6, 3, [(2,1), (3,1), (27,1)]⟩
  | 33 => ⟨4, 2, [(2,1), (31,1)]⟩
  | 34 => ⟨3, 2, [(77,1), (77,1)]⟩
  | 36 => ⟨3, 2, [(77,1), (79,1)]⟩
  | 37 => ⟨4, 3, [(77,2), (80,1)]⟩
  | 39 => ⟨4, 2, [(7,1), (32,1)]⟩
  | 42 => ⟨4, 3, [(7,2), (35,1)]⟩
  | 47 => ⟨5, 5, [(102,2), (65,3)]⟩
  | 51 => ⟨10, 3, [(97,1), (97,1), (97,1)]⟩
  | 52 => ⟨53, 15, [(97,4), (97,4), (97,4), (1,3)]⟩
  | 53 => ⟨4, 3, [(2,2), (51,1)]⟩
  | 54 => ⟨6, 2, [(27,1), (27,1)]⟩
  | 56 => ⟨4, 2, [(4,1), (52,1)]⟩
  | 57 => ⟨6, 3, [(3,1), (27,1), (27,1)]⟩
  | 59 => ⟨3, 2, [(77,1), (102,1)]⟩
  | 61 => ⟨3, 2, [(77,1), (104,1)]⟩
  | 62 => ⟨3, 3, [(102,2), (80,1)]⟩
  | 64 => ⟨4, 2, [(32,1), (32,1)]⟩
  | 67 => ⟨4, 3, [(7,2), (60,1)]⟩
  | 72 => ⟨6, 2, [(77,1), (115,1)]⟩
  | 75 => ⟨5, 3, [(97,1), (97,1), (1,1)]⟩
  | 76 => ⟨5, 4, [(97,1), (97,1), (2,2)]⟩
  | 77 => ⟨10, 16, [(97,4), (97,3), (1,3), (2,6)]⟩
  | 78 => ⟨3, 3, [(2,2), (76,1)]⟩
  | 79 => ⟨4, 2, [(27,1), (52,1)]⟩
  | 81 => ⟨4, 2, [(52,1), (29,1)]⟩
  | 82 => ⟨5, 5, [(52,3), (30,2)]⟩
  | 84 => ⟨3, 2, [(102,1), (102,1)]⟩
  | 86 => ⟨4, 2, [(52,1), (34,1)]⟩
  | 87 => ⟨3, 3, [(102,2), (105,1)]⟩
  | 89 => ⟨4, 2, [(32,1), (57,1)]⟩
  | 92 => ⟨4, 3, [(7,2), (85,1)]⟩
  | 100 => ⟨3, 2, [(97,1), (3,1)]⟩
  | 101 => ⟨5, 3, [(97,1), (2,1), (2,1)]⟩
  | 102 => ⟨9, 7, [(2,3), (2,3), (98,1)]⟩
  | 103 => ⟨3, 3, [(27,2), (76,1)]⟩
  | 104 => ⟨4, 2, [(52,1), (52,1)]⟩
  | 106 => ⟨4, 2, [(52,1), (54,1)]⟩
  | 107 => ⟨4, 5, [(77,3), (30,2)]⟩
  | 109 => ⟨3, 2, [(102,1), (7,1)]⟩
  | 112 => ⟨3, 2, [(102,1), (10,1)]⟩
  | 114 => ⟨4, 2, [(57,1), (57,1)]⟩
  | 117 => ⟨4, 2, [(7,1), (110,1)]⟩
  | _ => ⟨0,1,[]⟩

private def distribute (P pool offset : ℕ) : List Seed → List Seed
  | [] => []
  | (s,d)::xs =>
    let part := pool*(offset+d)/P-pool*offset/P
    (120*part+s,d)::distribute P pool (offset+d) xs

private def phase (s e : ℕ) : List Seed :=
  let p := plan s
  let carry := ((p.sources.map Prod.fst).sum-s)/120
  distribute p.period (p.threshold+e-carry) 0 p.sources

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16000 in
private theorem bounds : ∀ s : Fin 120, Active s.val →
    0 < (plan s.val).period ∧ (plan s.val).period ≤ 16 ∧ (plan s.val).threshold ≤ 53 ∧
    (120*((plan s.val).threshold-1)+s.val ≤ 6292) := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
private theorem all_phases : ∀ s : Fin 120, ∀ e : Fin 16, Active s.val → e.val < (plan s.val).period →
    SeedOK (120*((plan s.val).threshold+e.val)+s.val) (plan s.val).period (phase s.val e.val) := by
  decide +kernel

/-- All 58 selected residues have a uniform, explicit cofinite start. -/
theorem cofinite (b : ℕ) (high : 6293 ≤ b) (active : Active (b%120)) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  let s := b%120
  let M := b/120
  let p := plan s
  have rem : s<120 := Nat.mod_lt _ (by decide)
  have base : 120*M+s=b := Nat.div_add_mod b 120
  obtain ⟨positive,per,_,prev⟩:=bounds ⟨s,rem⟩ active
  change 0<p.period at positive
  change p.period ≤ 16 at per
  change 120*(p.threshold-1)+s ≤ 6292 at prev
  have start : p.threshold ≤ M := by omega
  let e := (M-p.threshold)%p.period
  let t := (M-p.threshold)/p.period
  have es : e<p.period := Nat.mod_lt _ positive
  have reserve : p.period*t+e=M-p.threshold := Nat.div_add_mod (M-p.threshold) p.period
  have checked := all_phases ⟨s,rem⟩ ⟨e,lt_of_lt_of_le es per⟩ active es
  have result := of_seed (120*(p.threshold+e)+s) p.period t _ checked
  have eq : (120*(p.threshold+e)+s)+120*p.period*t=b := by rw [Nat.mul_assoc];omega
  rwa [eq] at result

/-- Number of negative-potential residues, selected residues, and explicit exceptions. -/
theorem census :
    ((List.range 120).filter (fun s=>decide (Negative s))).length=64 ∧
    ((List.range 120).filter (fun s=>decide (Active s))).length=58 ∧
    (List.range 120).filter (fun s=>decide (Negative s ∧ Hard s))=[25,26,27,50,98,99] := by
  decide +kernel

end FriedlandAnchorTable

#print axioms FriedlandAnchorTable.cofinite
#print axioms FriedlandAnchorTable.census
