import SecondAnchorLift

/-! Turning finite speed allocations into complete residue-class rank proofs. -/

namespace FriedlandSecondAnchors

open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)

structure Plan where
  threshold : ℕ
  period : ℕ
  sources : List Seed

def distribute (P pool offset : ℕ) : List Seed → List Seed
  | [] => []
  | (s,speed,layer)::xs =>
    let take:=pool*(offset+speed)/P-pool*offset/P
    (120*take+s,speed,layer)::distribute P pool (offset+speed) xs

def localSeed (p : Plan) (s e : ℕ) : List Seed :=
  let carry:=((p.sources.map Prod.fst).sum-s)/120
  distribute p.period (p.threshold+e-carry) 0 p.sources

abbrev GenuineOriginal (xs : List Seed) := xs.all (fun x=>decide (x.2.2=0))=true
abbrev FirstLayer := ∀ i : ℕ, 195 ≤ i → At1 i

/-- The finite table is checked at every phase of the speed allocation. When
all the entries come from the original line, no raised-line hypothesis is needed. -/
theorem of_plan (p : Plan) (b s : ℕ) (phase : b%120=s) (alive : 0<p.period)
    (large : p.threshold ≤ b/120)
    (cells : ∀ e : Fin p.period, SeedOK (120*(p.threshold+e.val)+s) p.period (localSeed p s e.val))
    (ranks : FirstLayer ∨ ∀ e : Fin p.period, GenuineOriginal (localSeed p s e.val)) :
    IsGenericRank [10,b,third b+2] (predicted b 2) := by
  let m:=b/120
  let e:=(m-p.threshold)%p.period
  let t:=(m-p.threshold)/p.period
  have es : e<p.period := Nat.mod_lt _ alive
  have equation:=Nat.div_add_mod (m-p.threshold) p.period
  change p.period*t+e=m-p.threshold at equation
  have back:=Nat.div_add_mod b 120
  change 120*m+b%120=b at back
  have start:=cells ⟨e,es⟩
  have ready:=of_seed (120*(p.threshold+e)+s) p.period t (localSeed p s e) start (by
    intro x member tag
    rcases ranks with all|original
    · have use:=of_decide_eq_true ((List.all_eq_true.mp start.2.2.2.2) x member)
      have xWidth:=use.1
      apply all _
      change 195 ≤ x.1+120*x.2.1*t
      omega
    · have none:=of_decide_eq_true ((List.all_eq_true.mp (original ⟨e,es⟩)) x member);omega)
  have reg : 120*(p.threshold+e)+s+120*p.period*t=b := by rw [Nat.mul_assoc];dsimp only [m] at *;omega
  rwa [reg] at ready

/-- Residues inaccessible even when all first-layer sources are supplied. -/
abbrev FinalGap (s : ℕ) : Prop := s=28 ∨ s=29

/-- Exceptions to the unconditional selector using the original line alone. -/
abbrev BasicGap (s : ℕ) : Prop := s=28 ∨ s=29 ∨ s=100 ∨ s=101 ∨ s=102

end FriedlandSecondAnchors

#print axioms FriedlandSecondAnchors.of_plan
