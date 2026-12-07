import GuardedSeedCoordinates
import SeedGuardReduction
import FiniteQuartetExclusion

/-! # A common quartet exclusion and the exact realized 200-code family

If all five trigger bits are off, nine sorted triples may still change.
The reference contains 1,522 negative quartets free of these nine triples.
They block every seven-subset. This works in every real drawing that fits
the word. It is independent of the choice of a literal realization.
-/
open private E107SeedRepair.changed_iff from SeedGuardRepair
open private E107GuardedModels.origin_bits from GuardedSeedCoordinates
namespace E107GuardedModels
open Finset Lean Elab Term
open E107MutationSaturation (Point orient Signed)
open E107SeedFamily (I basePoints)
open E107SeedRepair (Word Fits guard changed canonical expected OrdinarySeed)
open E107SeedGuardCensus (encode decode triggerFree avoidingCodes)
open E107OldChainCriterion (HasSeven)

private def blockers : Array Nat × Array Nat := Id.run do
  let moving :=  (List.finRange 14).filterMap fun g=>
    if 1 ≤ g.val && g.val ≤ 9 then
      let (a,b,c):=guard g
      some (a.val,b.val,c.val)
    else none
  let mut hot:=Array.replicate (19*19) 0
  for (a,b,c) in moving do hot:=hot.set! (19*a+b) (hot[19*a+b]! ||| (1 <<< c))
  let mut layers:=#[]
  for k in [:19] do
    let mut packed:=0
    for j in [:k] do
      for i in [:j] do
        let mut bits:=0
        for l in [k+1:19] do
          let ts:=[(i,j,k),(i,j,l),(i,k,l),(j,k,l)]
          if ts.all (fun t=> !moving.contains t) && (ts.foldl (fun acc t=>
              acc * zdet basePoints[t.1]! basePoints[t.2.1]! basePoints[t.2.2]!) 1) < 0 then
            bits:=bits ||| (1 <<< l)
        packed:=packed ||| (bits <<< (19*(j*(j-1)/2+i)))
    layers:=layers.push packed
  return (hot,layers)

elab "guardedBlockers%" : term => return toExpr blockers
private def masks : Array Nat × Array Nat := guardedBlockers%
private def hot (a b c : I) := masks.1[19*a.val+b.val]!.testBit c.val
private def bad (i j k : I) := (masks.2[k.val]! >>> (19*(j.val*(j.val-1)/2+i.val))) % 2^19

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem canonical_sorted : ∀i j k : I,i < j → j < k → canonical (i,j,k)=(i,j,k) := by decide +kernel
private theorem fixed_guard : ∀g : Fin 14, let t:=guard g
    hot t.1 t.2.1 t.2.2=false → g∈([0,10,11,12,13]:List (Fin 14)) := by decide +kernel
private theorem source_bits : ∀i j : I,i < j → ∀k,j < k → ∀l,k < l → (bad i j k).testBit l.val=true →
    hot i j k=false ∧ hot i j l=false ∧ hot i k l=false ∧ hot j k l=false ∧
    (baseBit i j k ^^ baseBit i j l ^^ baseBit i k l ^^ baseBit j k l)=true := by decide +kernel
private theorem exhausted : E107FiniteQuartetExclusion.search bad 7 [] (List.finRange 19)=false := by decide +kernel

private theorem stable {p : I→Point} {w : Word} (fit : Fits p w) (off : triggerFree w=true)
    {i j k : I} (ij : i < j) (jk : j < k) (cold : hot i j k=false) :
    Signed (baseBit i j k) (orient (p i) (p j) (p k)) := by
  have no : changed w (i,j,k)=false := by
    apply Bool.eq_false_iff.mpr
    rintro yes
    obtain ⟨g,eq,on⟩:=E107SeedRepair.changed_iff _ _ |>.mp yes
    rw [canonical_sorted i j k ij jk] at eq
    have marked:=fixed_guard g (by rw [eq];exact cold)
    have gap:=List.all_eq_true.mp off g marked
    simp [on] at gap
  have good:=E107SeedRepair.signed_of_fits fit i j k ij.ne (ij.trans jk).ne jk.ne
  simpa only [expected,no,Bool.xor_false,←E107GuardedModels.origin_bits i j k ij jk] using good

private theorem odd {a b c d : Bool} {A B C D : ℝ} (bits : (a ^^ b ^^ c ^^ d)=true)
    (ha:Signed a A) (hb:Signed b B) (hc:Signed c C) (hd:Signed d D) : A*B*C*D < 0 := by
  have sg {bit : Bool} {v : ℝ} (sign : Signed bit v) : SignType.sign v = if bit then 1 else -1 := by
    cases bit
    · exact sign_neg sign
    · exact sign_pos sign
  rw [←sign_eq_neg_one_iff,sign_mul,sign_mul,sign_mul,sg ha,sg hb,sg hc,sg hd]
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

/-- The 1,522 fixed nonconvex quartets exclude all pure sevens as soon
as the five trigger flips are absent. The graph constraints do not enter. -/
theorem no_pure {p : I→Point} {w : Word} (fit : Fits p w) (off : triggerFree w=true) :
    ¬HasSeven (univ.image p) := by
  have chooseThird : ∀i j : I,i≠j → ∃k, i≠k ∧ j≠k := by decide +kernel
  have inj : Function.Injective p := by
    intro i j eq
    by_contra diff
    obtain ⟨k,ik,jk⟩:=chooseThird i j diff
    have nz:=general_of_fits fit i j k diff ik jk
    simp [eq,orient] at nz
  apply E107FiniteQuartetExclusion.no_seven inj _ exhausted
  intro i j k l ij jk kl hit
  obtain ⟨one,two,three,four,parity⟩:=source_bits i j ij k jk l kl hit
  exact odd parity (stable fit off ij jk one) (stable fit off ij (jk.trans kl) two)
    (stable fit off (ij.trans jk) kl three) (stable fit off jk kl four)

/-- For an ordinary real realization of a guarded word, its code lies in
the 200-element set exactly when the nineteen seed points avoid a heptagon. -/
theorem avoiding_iff {p : I→Point} {w : Word} (fit : Fits p w) :
    ¬HasSeven (univ.image p) ↔ encode w∈avoidingCodes := by
  constructor
  · intro avoid
    apply E107SeedGuardCensus.avoiding_member fit
    rintro ⟨g,ind⟩
    apply avoid
    let H:Finset Point:=univ.image (p ∘ g)
    have cover : H⊆univ.image p := by
      intro v hv;obtain ⟨i,_,rfl⟩:=mem_image.mp hv;exact mem_image_of_mem _ (mem_univ (g i))
    have card : H.card=7 := by simp [H,card_image_of_injective _ ind.injective]
    have eq : (H:Set Point) = Set.range (p ∘ g) := by simp [H,Function.comp_def]
    exact ⟨H,cover,card,eq.symm ▸ ind.range⟩
  · intro member
    have off:triggerFree (decode (encode w))=true := (mem_filter.mp member).2
    exact no_pure fit (E107SeedGuardCensus.decode_encode w ▸ off)

/-- A concrete, general-position integer realization exists for every
allowed code and has no seed-only convex heptagon. -/
theorem realized_avoiders (n : ℕ) (allowed : n∈avoidingCodes) :
    ∃ r : Row, code r=n ∧ OrdinarySeed (plane r) ∧ Fits (plane r) (decode n) ∧
      ¬HasSeven (univ.image (plane r)) := by
  obtain ⟨r,eq,gp,fit⟩:=real_examples n allowed
  exact ⟨r,eq,gp,fit,no_pure fit (mem_filter.mp allowed).2⟩

#print axioms no_pure
#print axioms avoiding_iff
#print axioms realized_avoiders
end E107GuardedModels
