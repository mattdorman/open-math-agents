import GuardedChordBlockers

/-! # Exact realizations of the 48 no-hexagon profiles

Disabling the three chord bits in the 200 heptagon-free seed profiles
leaves just the incompatible pair 1--2. Its three states and the
sixteen settings of bits 3, 4, 5 and 7 produce 48 codes.
-/
namespace E107ChordCensus
open Finset
open E107MutationSaturation (Point)
open E107SeedFamily (I)
open E107SeedRepair (Fits Word OrdinarySeed)
open E107SeedGuardCensus (encode decode decode_encode avoidingCodes triggerFree independent)
open E107GuardedModels (Row plane code)
open E107OldChainCriterion (HasSeven)

def noHexCodes : Finset ℕ := avoidingCodes.filter fun n => quiet (decode n)
def supportCodes : Finset ℕ := avoidingCodes \ noHexCodes

theorem residual_edge (w : Word) (off : triggerFree w=true) (low : quiet w=true) :
    independent w = !(w 1 && w 2) := by
  have h := E107SeedGuardCensus.remaining_paths w off
  change independent w = ((!(w 1 && w 2) && !(w 2 && w 6)) && (!(w 3 && w 9) && !(w 9 && w 8))) at h
  have zero : w 6=false ∧ w 8=false ∧ w 9=false := by simpa [quiet,and_assoc] using low
  simpa only [zero.1,zero.2.1,zero.2.2,Bool.and_false,Bool.false_and,Bool.not_false,Bool.and_true] using h

set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem no_hex_count : noHexCodes.card=48 := by decide +kernel
theorem support_count : supportCodes.card=152 := by decide +kernel

theorem no_hex_of_quiet {p : I → Point} {w : Word} (fit : Fits p w)
    (avoid : ¬HasSeven (univ.image p)) (low : quiet w=true) : ¬AnchoredHex p := by
  have allowed := (E107GuardedModels.avoiding_iff fit).mp avoid
  have off := (mem_filter.mp allowed).2
  exact no_anchored_hex fit (by simpa only [decode_encode] using off) low

/-- Every one of the 48 signatures occurs in a general-position integer drawing
without either a heptagon or a convex six through the two anchors. -/
theorem realized_no_hex (n : ℕ) (member : n∈noHexCodes) :
    ∃ r : Row, code r=n ∧ OrdinarySeed (plane r) ∧ Fits (plane r) (decode n) ∧
      ¬HasSeven (univ.image (plane r)) ∧ ¬AnchoredHex (plane r) := by
  obtain ⟨allowed,low⟩ := mem_filter.mp member
  obtain ⟨r,hr,gp,fit,avoid⟩ := E107GuardedModels.realized_avoiders n allowed
  exact ⟨r,hr,gp,fit,avoid,no_hex_of_quiet fit avoid low⟩

#print axioms residual_edge
#print axioms no_hex_count
#print axioms support_count
#print axioms realized_no_hex
end E107ChordCensus
