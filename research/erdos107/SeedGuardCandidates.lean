import SeedFamilyMasks
import Mathlib.Data.List.GetD

/-! # Candidate signatures for fourteen mutable stationary triangles

An integer code uses its low fourteen bits in the fixed guard order.
Once the five heptagon-triggering flips are excluded, the two remaining
three-vertex paths each have five independent sets. The three isolated
vertices contribute a further eight choices.
-/
namespace E107SeedGuardCensus
open Finset

abbrev Code := ℕ

def encode (w : Fin 14 → Bool) : Code :=
  (BitVec.ofBoolListLE (List.ofFn w)).toNat

theorem encode_lt (w : Fin 14 → Bool) : encode w < 16384 := by
  change (BitVec.ofBoolListLE (List.ofFn w)).toNat < 2^14
  simpa only [List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

def decode (c : Code) (i : Fin 14) : Bool := c.testBit i.val

theorem decode_encode (w : Fin 14 → Bool) : decode (encode w)=w := by
  funext i
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val=w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

def codeEmbedding : (Fin 14 → Bool) ↪ Code := ⟨encode,fun a b h =>
  (decode_encode a).symm.trans ((congrArg decode h).trans (decode_encode b))⟩

def edges : List (Fin 14 × Fin 14) :=
  [(0,1),(1,2),(2,6),(3,9),(4,13),(8,9),(10,11),(11,12),(12,13)]

def independent (w : Fin 14 → Bool) := edges.all fun e => !(w e.1 && w e.2)

def triggerFree (w : Fin 14 → Bool) := [0,10,11,12,13].all fun i => !(w i)

/-- The three triangles already handled by the common eight-corner certificate have
guard indices 2, 5 and 7. -/
def inCube (w : Fin 14 → Bool) :=
  (List.finRange 14).all fun i => !(w i) || i==2 || i==5 || i==7

def graphCodes : Finset Code := (range 16384).filter fun c => independent (decode c)
def avoidingCodes : Finset Code := graphCodes.filter fun c => triggerFree (decode c)
def remainingCodes : Finset Code := avoidingCodes.filter fun c => !(inCube (decode c))

private def pathOK (a b c : Bool) := !(a && b) && !(b && c)

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem remaining_paths (w : Fin 14 → Bool) (free : triggerFree w=true) :
    independent w = (pathOK (w 1) (w 2) (w 6) && pathOK (w 3) (w 9) (w 8)) := by
  have off (i : Fin 14) (mem : i∈[0,10,11,12,13]) : w i=false := by
    have h:=List.all_eq_true.mp free i mem
    simpa only [Bool.not_eq_true'] using h
  simp [independent,edges,pathOK,off 0 (by decide),off 10 (by decide),off 11 (by decide),
    off 12 (by decide),off 13 (by decide),Bool.and_assoc,Bool.and_comm]

theorem graph_count : graphCodes.card=2080 := by decide +kernel
theorem avoiding_count : avoidingCodes.card=200 := by decide +kernel
theorem remaining_count : remainingCodes.card=192 := by decide +kernel

theorem card_bound {words : Finset (Fin 14 → Bool)} {codes : Finset Code}
    (hit : ∀ w∈words, encode w∈codes) : words.card ≤ codes.card := by
  rw [←card_map (s:=words) codeEmbedding]
  apply card_le_card
  intro c hc
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hc
  exact hit w hw

#print axioms decode_encode
#print axioms remaining_paths
#print axioms graph_count
#print axioms avoiding_count
#print axioms remaining_count
end E107SeedGuardCensus
