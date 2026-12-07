import SeedGuardFourteenTransfer

/-! # Lifting the sorted guarded-nine branch to 32 stationary points

The old ranks may be supplied in any order. After angular sorting, extend
the 32 stationary labels by the unused moving slot, apply the sorted
physical certificate, and remove that slot from its witness. -/
open private E107StationaryCrossingExceptions.lift_order E107StationaryCrossingExceptions.old_iff
  from StationaryCrossingExceptions
open private E107SeedFamily.reference_regular from SeedFamilyCube

namespace E107SeedGuardFourteen
open E107MutationSaturation (Point)
open E107ZeroCrossing (Label Ordinary Above Below Ordered)
open E107OneCrossing (crossings)
open E107UnqueriedCrossingPairs (exceptionPairs)
open E107SupportedConvexSeven (Witness)
open E107SeedFamily (I ref large small)
open E107SeedRepair (AgreesOutside canonical reference)
open E107StationaryLabels (FixedLabel General Opposite HasSeven full down)
open E107StationaryCrossingExceptions (RankedAllowanceAt)

/-- The hard branch after angular sorting and adjoining the unused slot 19. -/
def OrderedNineForces (budget : ℕ) : Prop := ∀q : Label → Point,
  AgreesOutside nine (q ∘ large) → Ordinary q → Above q → Below q → Ordered q →
  (crossings q \ exceptionPairs).card ≤ budget → Witness 19 q

private theorem anchors : ∀ i : I, (2 : ℕ) ≤ i.val →
    canonical (0,1,i)∉nine ∧ 0 < reference (0,1,i) := by decide +kernel

private theorem above_nine {q : Label → Point} (seed : AgreesOutside nine (q ∘ large)) : Above q := by
  intro r wing
  let i : I := ⟨r.val,wing.2⟩
  obtain ⟨outside,pos⟩ := anchors i wing.1
  have realPos : 0 < (reference (0,1,i):ℝ) := by exact_mod_cast pos
  exact (mul_pos_iff_of_pos_left realPos).mp (seed (0,1,i) outside pos.ne')

theorem nine_forces_of_ordered {budget : ℕ} (force : OrderedNineForces budget) : NineForces budget := by
  intro p agree gp lo few
  obtain ⟨π,fixes,ranked,count⟩ := few
  let s := p ∘ π
  have equalSeed : s ∘ small=p ∘ small := funext fun i=>congrArg p (fixes _ i.isLt)
  have general : General s := fun _ _ _ ij ik jk=>gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk)
  have low : Opposite s := by
    intro i hi
    simpa only [s,Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide)] using
      lo _ ((E107StationaryCrossingExceptions.old_iff fixes _).mpr hi)
  obtain ⟨q,ordinary,same⟩ := E107StationaryLabels.extend s general
  have equalLabels (i : I) : full (small i)=large i := by apply Fin.ext; simp [full,small,large,i.isLt]
  have equalPoints : q ∘ large=s ∘ small := funext fun i=>(congrArg q (equalLabels i)).symm.trans (same _)
  have seed : AgreesOutside nine (q ∘ large) := by rw [equalPoints,equalSeed]; exact agree
  obtain ⟨g,away,⟨j,old⟩,ind⟩ := force q seed ordinary (above_nine seed) (E107StationaryLabels.lift_below same low)
    (E107StationaryCrossingExceptions.lift_order same ranked)
    ((E107StationaryCrossingExceptions.outside_count_lift same).symm.trans_le count)
  have points : s ∘ (down ∘ g)=q ∘ g := funext fun i=>(E107StationaryLabels.on_stationary same _ (away i)).symm
  refine ⟨π ∘ down ∘ g,⟨j,(E107StationaryCrossingExceptions.old_iff fixes _).mpr
    (E107StationaryLabels.down_old _ old)⟩,?_⟩
  change ConvexIndependent ℝ (s ∘ (down ∘ g))
  rw [points]
  exact ind

/-- A sorted unguarded seed triple has its original Boolean orientation. -/
private theorem actual_reference {q : Label → Point} (seed : AgreesOutside nine (q ∘ large))
    (a b c : I) (ab : a<b) (bc : b<c) (notGuard : canonical (a,b,c)∉nine) :
    E107NormalizedInsertion.actual q (large a,large b,large c) = decide (0<ref a b c) := by
  have nz := E107SeedFamily.reference_regular a b c ab.ne (ab.trans bc).ne bc.ne
  have same := seed (a,b,c) notGuard nz
  change 0 < (ref a b c : ℝ) * E107MutationSaturation.orient (q (large a)) (q (large b)) (q (large c)) at same
  change decide (0 < E107MutationSaturation.orient (q (large a)) (q (large b)) (q (large c)))=_
  rcases mul_pos_iff.mp same with ⟨r,s⟩|⟨r,s⟩
  · have ri : 0 < ref a b c := by exact_mod_cast r
    rw [decide_eq_true s,decide_eq_true ri]
  · have ri : ref a b c < 0 := by exact_mod_cast r
    rw [decide_eq_false s.not_gt,decide_eq_false ri.not_gt]

/-- A finite comparison of two integer tables connects a projected CNF's
actual source to nine-sign agreement on the 19 stationary labels. -/
theorem agreement_from_projection {q : Label → Point} (seed : AgreesOutside nine (q ∘ large))
    (free referenceBit : E107JointInsertion.Triple 33 → Bool)
    (tables : ∀a b c : I, a<b → b<c → free (large a,large b,large c)=false →
      canonical (a,b,c)∉nine ∧ referenceBit (large a,large b,large c)=decide (0<ref a b c))
    (i j k : Label) (ij : i<j) (jk : j<k) (inSeed : k.val<19) (notFree : free (i,j,k)=false) :
    E107NormalizedInsertion.actual q (i,j,k)=referenceBit (i,j,k) := by
  let a : I := ⟨i.val,(show i.val < k.val from ij.trans jk).trans inSeed⟩
  let b : I := ⟨j.val,(show j.val < k.val from jk).trans inSeed⟩
  let c : I := ⟨k.val,inSeed⟩
  have aa : large a=i := Fin.ext rfl
  have bb : large b=j := Fin.ext rfl
  have cc : large c=k := Fin.ext rfl
  have notGuard : free (large a,large b,large c)=false := by simpa only [aa,bb,cc] using notFree
  obtain ⟨outside,refers⟩ := tables a b c ij jk notGuard
  simpa only [aa,bb,cc] using (actual_reference seed a b c ij jk outside).trans refers.symm

#print axioms agreement_from_projection
#print axioms nine_forces_of_ordered
end E107SeedGuardFourteen
