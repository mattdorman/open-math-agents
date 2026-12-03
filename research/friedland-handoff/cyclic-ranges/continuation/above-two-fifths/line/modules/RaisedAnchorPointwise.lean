import RaisedAnchorSelector
import Batteries.Tactic.OpenPrivate

/-! The individual start of each certified residue plan. -/

namespace FriedlandAnchorTable
open Arxiv.«0805.3777»
open FriedlandTwoFifths (third)
open FriedlandRaised (predicted)
open private Plan Plan.threshold Plan.period plan bounds all_phases phase from RaisedAnchorSelector

def ready (b : ℕ) : Prop := Plan.threshold (plan (b%120)) ≤ b/120

instance (b : ℕ) : Decidable (ready b) := inferInstanceAs (Decidable (Plan.threshold (plan (b%120)) ≤ b/120))

theorem rank_of_ready (b : ℕ) (_critical : 195 ≤ b) (active : Active (b%120)) (isReady : ready b) :
    IsGenericRank [10,b,third b+1] (predicted b 1) := by
  let s := b%120
  let M := b/120
  let p := plan s
  have rem : s<120 := Nat.mod_lt _ (by decide)
  have base : 120*M+s=b := Nat.div_add_mod b 120
  obtain ⟨positive,per,_,prev⟩:=bounds ⟨s,rem⟩ active
  change 0<(Plan.period p) at positive
  change (Plan.period p) ≤ 16 at per
  change 120*((Plan.threshold p)-1)+s ≤ 6292 at prev
  have start : (Plan.threshold p) ≤ M := isReady
  let e := (M-(Plan.threshold p))%(Plan.period p)
  let t := (M-(Plan.threshold p))/(Plan.period p)
  have es : e<(Plan.period p) := Nat.mod_lt _ positive
  have reserve : (Plan.period p)*t+e=M-(Plan.threshold p) := Nat.div_add_mod (M-(Plan.threshold p)) (Plan.period p)
  have checked := all_phases ⟨s,rem⟩ ⟨e,lt_of_lt_of_le es per⟩ active es
  have result := of_seed (120*((Plan.threshold p)+e)+s) (Plan.period p) t _ checked
  have eq : (120*((Plan.threshold p)+e)+s)+120*(Plan.period p)*t=b := by rw [Nat.mul_assoc];omega
  rwa [eq] at result

end FriedlandAnchorTable

#print axioms FriedlandAnchorTable.rank_of_ready
