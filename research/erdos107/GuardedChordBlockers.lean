import GuardedSeedAvoidance

/-! # Three additional negative quartets exclude every anchored hexagon

The common negative quartets for the five-trigger-free family leave
eighteen possible four-flank completions at the anchor chord. If bits
6, 8 and 9 are all off, three more negative quartets exclude them all.
-/
open private E107GuardedModels.bad E107GuardedModels.stable E107GuardedModels.source_bits
  E107GuardedModels.odd from GuardedSeedAvoidance

namespace E107ChordCensus
open Finset
open E107MutationSaturation (Point orient)
open E107SeedFamily (I)
open E107SeedRepair (Word Fits expected)
open E107SeedGuardCensus (triggerFree)
open E107QuartetNecessity (four)

def AnchoredHex (p : I → Point) : Prop :=
  ∃ u : Fin 6 → I, u 0=0 ∧ u 1=1 ∧ ConvexIndependent ℝ (p ∘ u)

def quiet (w : Word) := !(w 6 || w 8 || w 9)

private def addMask (i j k : I) : ℕ :=
  if i=0 ∧ j=6 ∧ k=7 then 1 <<< 8
  else if i=0 ∧ j=9 ∧ k=10 then 1 <<< 11
  else if i=0 ∧ j=10 ∧ k=11 then 1 <<< 12 else 0

private def mask (i j k : I) := E107GuardedModels.bad i j k ||| addMask i j k

private def triple : Fin 3 → I × I × I := ![(6,7,8),(9,10,11),(10,11,12)]

private def deactivate (w : Word) (i : Fin 14) := if i=6 ∨ i=8 ∨ i=9 then false else w i

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem extra_bits (w : Word) : ∀ n : Fin 3, let (a,b,c):=triple n
    (expected (deactivate w) 0 a b ^^ expected (deactivate w) 0 a c ^^ expected (deactivate w) 0 b c ^^
      expected (deactivate w) a b c)=true := by
  intro n;fin_cases n <;> rfl

private theorem is_extra : ∀i j k l : I, (addMask i j k).testBit l.val=true →
    i=0 ∧ ∃ n : Fin 3, triple n=(j,k,l) := by decide +kernel

private theorem stable_negative {p : I→Point} {w : Word} (fit : Fits p w) (off : triggerFree w=true)
    (low : quiet w=true) {i j k l : I} (ij : i<j) (jk : j<k) (kl : k<l) (hit : (mask i j k).testBit l.val=true) :
    four (p i) (p j) (p k) (p l)<0 := by
  rw [mask,Nat.testBit_or,Bool.or_eq_true_iff] at hit
  rcases hit with prior|new
  · obtain ⟨a,b,c,d,parity⟩ := E107GuardedModels.source_bits i j ij k jk l kl prior
    exact E107GuardedModels.odd parity (E107GuardedModels.stable fit off ij jk a)
      (E107GuardedModels.stable fit off ij (jk.trans kl) b)
      (E107GuardedModels.stable fit off (ij.trans jk) kl c) (E107GuardedModels.stable fit off jk kl d)
  · obtain ⟨rfl,n,eq⟩ := is_extra i j k l new
    have same : deactivate w = w := by
      have zero : w 6=false ∧ w 8=false ∧ w 9=false := by simpa [quiet,and_assoc] using low
      funext z
      unfold deactivate
      split
      · rename_i inc
        rcases inc with h|h|h <;> subst z <;> first | exact zero.1.symm | exact zero.2.1.symm | exact zero.2.2.symm
      · rfl
    have parity := extra_bits w n
    rw [eq,same] at parity
    exact E107GuardedModels.odd parity
      (E107SeedRepair.signed_of_fits fit 0 j k ij.ne (ij.trans jk).ne jk.ne)
      (E107SeedRepair.signed_of_fits fit 0 j l ij.ne ((ij.trans jk).trans kl).ne (jk.trans kl).ne)
      (E107SeedRepair.signed_of_fits fit 0 k l (ij.trans jk).ne ((ij.trans jk).trans kl).ne kl.ne)
      (E107SeedRepair.signed_of_fits fit j k l jk.ne (jk.trans kl).ne kl.ne)

private def flanks := (List.finRange 19).filter fun i => decide (2 ≤ i.val)
private theorem exhausted : E107FiniteQuartetExclusion.search mask 4 [0,1] flanks=false := by decide +kernel

/-- The two anchors and any four flanks fail convex independence under these eight sign restrictions. -/
theorem no_anchored_hex {p : I → Point} {w : Word} (fit : Fits p w)
    (off : triggerFree w=true) (low : quiet w=true) : ¬AnchoredHex p := by
  classical
  rintro ⟨u,h0,h1,ind⟩
  have uinj : Function.Injective u := fun i j eq => ind.injective (congrArg p eq)
  let tailIndex (i : Fin 4) : Fin 6 := ⟨i.val+2,by omega⟩
  have tinj : Function.Injective tailIndex := by
    intro i j eq; apply Fin.ext; have v:=congrArg Fin.val eq; dsimp [tailIndex] at v; omega
  let rest := univ.image (u ∘ tailIndex)
  let H := univ.image (p ∘ u)
  have atHex (a : Fin 6) : p (u a)∈H := mem_image_of_mem (p ∘ u) (mem_univ a)
  have inHull : ConvexIndependent ℝ ((↑) : ↥(H : Set Point) → Point) := by
    have e : (H : Set Point)=Set.range (p ∘ u) := by simp [H,Function.comp_def]
    rw [e];exact ind.range
  apply E107FiniteQuartetExclusion.excludes (fun _ _ _ _ ij jk kl hit => stable_negative fit off low ij jk kl hit)
    [0,1] flanks exhausted rest _ _ _ _ inHull
  · simp [rest,card_image_of_injective _ (uinj.comp tinj)]
  · intro a ha
    rcases (show a=0 ∨ a=1 by simpa using ha) with rfl|rfl
    · simpa [h0] using atHex 0
    · simpa [h1] using atHex 1
  · intro i hi
    obtain ⟨j,_,rfl⟩:=mem_image.mp hi
    exact atHex (tailIndex j)
  · intro i hi
    obtain ⟨j,_,rfl⟩:=mem_image.mp hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
    have aux : ∀ i : I, i≠0 → i≠1 → 2 ≤ i.val := by decide +kernel
    apply aux
    · intro e
      have eq := uinj (e.trans h0.symm)
      have v := congrArg Fin.val eq
      dsimp [tailIndex] at v;omega
    · intro e
      have eq := uinj (e.trans h1.symm)
      have v := congrArg Fin.val eq
      dsimp [tailIndex] at v;omega

#print axioms no_anchored_hex
end E107ChordCensus
