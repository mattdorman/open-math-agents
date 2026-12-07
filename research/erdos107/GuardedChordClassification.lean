import GuardedChordCensus
import ChordRepairHexagons

/-! # Exactly 48 of the 200 seed signatures lack a supporting hexagon

The three explicit positive cycles and the common negative quartet
certificate characterize anchor-chord support in every real realization
of a heptagon-free signature.
-/
namespace E107ChordCensus
open Finset
open E107SeedFamily (I)
open E107MutationSaturation (Point)
open E107SeedRepair (Word Fits OrdinarySeed)
open E107SeedGuardCensus (avoidingCodes encode decode decode_encode)
open E107OldChainCriterion (HasSeven)
open E107GuardedModels (Row code plane)

/-- Among ordinary realizations without a seed heptagon, one of the three designated flips is necessary and sufficient. -/
theorem anchored_iff {p : I → Point} {w : Word} (fit : Fits p w) (avoid : ¬HasSeven (univ.image p)) :
    AnchoredHex p ↔ w 6=true ∨ w 8=true ∨ w 9=true := by
  refine ⟨fun hex => ?_,E107ChordRepair.anchored_hex_exists fit⟩
  by_contra none
  have low : quiet w=true := by
    have zero : w 6=false ∧ w 8=false ∧ w 9=false := by
      simpa only [not_or,Bool.not_eq_true] using none
    simp [quiet,zero]
  exact no_hex_of_quiet fit avoid low hex

/-- Joint absence is equivalent to membership in the 48-code set. -/
theorem both_absent_iff {p : I → Point} {w : Word} (fit : Fits p w) :
    (¬HasSeven (univ.image p) ∧ ¬AnchoredHex p) ↔ encode w∈noHexCodes := by
  constructor
  · rintro ⟨avoid,none⟩
    have absent := mt (anchored_iff fit avoid).mpr none
    have zero : w 6=false ∧ w 8=false ∧ w 9=false := by
      simpa only [not_or,Bool.not_eq_true] using absent
    apply mem_filter.mpr
    refine ⟨(E107GuardedModels.avoiding_iff fit).mp avoid,?_⟩
    simp [quiet,decode_encode,zero]
  · intro mem
    obtain ⟨allowed,low⟩:=mem_filter.mp mem
    have avoid := (E107GuardedModels.avoiding_iff fit).mpr allowed
    exact ⟨avoid,no_hex_of_quiet fit avoid (by simpa only [decode_encode] using low)⟩

theorem support_iff {p : I → Point} {w : Word} (fit : Fits p w) :
    (¬HasSeven (univ.image p) ∧ AnchoredHex p) ↔ encode w∈supportCodes := by
  classical
  rw [supportCodes,mem_sdiff,←E107GuardedModels.avoiding_iff fit,←both_absent_iff fit]
  tauto

/-- All 152 supported avoiding signatures have integer realizations, and every drawing
of each such signature contains an anchored hexagon. -/
theorem realized_support (n : ℕ) (member : n∈supportCodes) :
    ∃ r : Row, code r=n ∧ OrdinarySeed (plane r) ∧ Fits (plane r) (decode n) ∧
      ¬HasSeven (univ.image (plane r)) ∧ AnchoredHex (plane r) := by
  have allowed := (mem_sdiff.mp member).1
  obtain ⟨r,hr,gp,fit,avoid⟩ := E107GuardedModels.realized_avoiders n allowed
  have bound : n<16384 := mem_range.mp (mem_filter.mp (mem_filter.mp allowed).1).1
  have enc := E107SeedGuardCensus.encode_decode bound
  have listed : encode (decode n) ∈ supportCodes := by rw [enc];exact member
  exact ⟨r,hr,gp,fit,avoid,((support_iff fit).mpr listed).2⟩

#print axioms anchored_iff
#print axioms both_absent_iff
#print axioms support_iff
#print axioms realized_support
end E107ChordCensus
