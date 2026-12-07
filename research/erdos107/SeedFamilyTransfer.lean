import SeedFamilyMasks
import StationaryAngularCount
import StationaryInsertionSource

/-! # Carrying a stationary SAT certificate across different seed order types

The transfer uses exactly the signs demanded by its geometric rows. Any
stationary seed agreeing away from the allowed triangles inherits the bound.
The opposite points may be relabeled by their angular order at anchor zero.
-/
open private E107RuleSupport.requested from InsertionRuleSupport
open private E107StationaryCrossingExceptions.lift_order E107StationaryCrossingExceptions.old_iff
  from StationaryCrossingExceptions

namespace E107SeedFamily
open Finset
open E107MutationSaturation (Point Signed orient)
open E107ZeroCrossing (Label FixedRows Ordinary Above Below Ordered Extra Wing)
open E107OneCrossing (crossings)
open E107SupportedConvexSeven (Avoids Witness)
open E107JointInsertion (Rule demands)
open E107ManyWedgeCertificate (referenceTurn)
open E107ZeroCrossingSources (coords)
open E107StationaryLabels (FixedLabel HasSeven Old General Opposite full down)
open E107StationaryCrossingExceptions (SortedOld RankedAllowanceAt)
open E107UnqueriedCrossingPairs (exceptionPairs)

abbrev I := Fin 19
def large (i : I) : Label := i.castLE (by decide)
def small (i : I) : FixedLabel := i.castLE (by decide)
noncomputable def ref (i j k : I) : ℤ := referenceTurn coords (large i) (large j) (large k)

/-- Only stationary triangles outside the finite list retain their reference signs. -/
def Agrees (s : I → Point) : Prop := ∀ i j k : I,
  omitted (large i,large j,large k)=false → ref i j k≠0 →
    0 < (ref i j k : ℝ) * orient (s i) (s j) (s k)

theorem fixed_rows {rules : List (Rule 33)} (truth : E107OneCrossingSeed.TrueRows rules)
    (safe : rules.all (Avoids 19)=true) (unused : ∀r∈rules, ∀l∈demands 20 r, omitted l.1=false)
    {q : Label → Point} (agrees : Agrees (q ∘ large)) : FixedRows rules q := by
  intro r hr d hd
  have used := E107RuleSupport.requested (List.mem_filter.mp hd).1
  have bound : d.1.1.val<20 ∧ d.1.2.1.val<20 ∧ d.1.2.2.val<20 := by
    simpa [E107JointInsertion.unknown] using (List.mem_filter.mp hd).2
  have small19 (i : Label) (belongs : i∈E107RuleSupport.labels r) (h : i.val<20) : i.val<19 := by
    have ne := bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp safe r hr) i belongs)
    have vne : i.val≠19 := fun e => ne (Fin.ext e)
    omega
  have actual := agrees ⟨_,small19 _ used.1 bound.1⟩ ⟨_,small19 _ used.2.1 bound.2.1⟩
    ⟨_,small19 _ used.2.2 bound.2.2⟩ (unused r hr d hd)
  have tr := truth r hr d hd
  cases bit : d.2
  · simp only [bit,Bool.false_eq_true,if_false] at tr
    have neg : (referenceTurn coords d.1.1 d.1.2.1 d.1.2.2 : ℝ)<0 := by exact_mod_cast tr
    exact ((mul_pos_iff.mp (actual tr.ne)).resolve_left (fun h => neg.not_gt h.1)).2
  · simp only [bit,if_true] at tr
    have pos : (0:ℝ)<referenceTurn coords d.1.1 d.1.2.1 d.1.2.2 := by exact_mod_cast tr
    exact (mul_pos_iff_of_pos_left pos).mp (actual tr.ne')

theorem above {q : Label → Point} (agree : Agrees (q ∘ large)) : Above q := by
  have reference : ∀ r : I, 2 ≤ r.val → 0<ref 0 1 r := by decide +kernel
  intro r flank
  let i : I := ⟨r.val,flank.2⟩
  have positive := reference i flank.1
  have pos : (0:ℝ)<ref 0 1 i := by exact_mod_cast positive
  exact (mul_pos_iff_of_pos_left pos).mp (agree 0 1 i (no_anchor_triangle _ _ _ (Or.inl (by decide))) positive.ne')

theorem sorted_transfer {budget : ℕ}
    (force : ∀ q : Label → Point, Agrees (q ∘ large) → Ordinary q → Above q → Below q → Ordered q →
      (crossings q \ exceptionPairs).card ≤ budget → Witness 19 q)
    (p : FixedLabel → Point) (agree : Agrees (p ∘ small)) (gp : General p) (lo : Opposite p)
    (ranked : SortedOld p)
    (few : (E107StationaryLabels.crossingPairs p \ E107StationaryCrossingExceptions.stationaryExceptions).card ≤ budget) :
    HasSeven p := by
  obtain ⟨q,reg,same⟩ := E107StationaryLabels.extend p gp
  have equal (i : I) : full (small i)=large i := by apply Fin.ext;simp [full,small,large,i.isLt]
  have actual : q ∘ large = p ∘ small := funext fun i => (congrArg q (equal i)).symm.trans (same _)
  have seed : Agrees (q ∘ large) := actual ▸ agree
  obtain ⟨g,away,⟨j,old⟩,ind⟩ := force q seed reg (above seed) (E107StationaryLabels.lift_below same lo)
    (E107StationaryCrossingExceptions.lift_order same ranked)
    ((E107StationaryCrossingExceptions.outside_count_lift same).symm.trans_le few)
  have points : p ∘ (down ∘ g)=q ∘ g := funext fun i => (E107StationaryLabels.on_stationary same _ (away i)).symm
  exact ⟨down ∘ g,⟨j,E107StationaryLabels.down_old _ old⟩,points ▸ ind⟩

theorem ranked_transfer {budget : ℕ}
    (force : ∀ p : FixedLabel → Point, Agrees (p ∘ small) → General p → Opposite p → SortedOld p →
      (E107StationaryLabels.crossingPairs p \ E107StationaryCrossingExceptions.stationaryExceptions).card ≤ budget → HasSeven p)
    (p : FixedLabel → Point) (agree : Agrees (p ∘ small)) (gp : General p) (lo : Opposite p)
    (few : RankedAllowanceAt budget p) : HasSeven p := by
  obtain ⟨π,fixes,ranked,count⟩ := few
  have station : (p ∘ π) ∘ small=p ∘ small := funext fun i => congrArg p (fixes _ i.isLt)
  have reg : General (p ∘ π) := fun _ _ _ ij ik jk => gp _ _ _ (π.injective.ne ij) (π.injective.ne ik) (π.injective.ne jk)
  have low : Opposite (p ∘ π) := by
    intro z hz
    simpa only [Function.comp_apply,fixes 0 (by decide),fixes 1 (by decide)] using
      lo _ ((E107StationaryCrossingExceptions.old_iff fixes _).mpr hz)
  obtain ⟨g,⟨j,hj⟩,ind⟩ := force _ (station ▸ agree) reg low ranked count
  exact ⟨π ∘ g,⟨j,(E107StationaryCrossingExceptions.old_iff fixes _).mpr hj⟩,ind⟩

#print axioms fixed_rows
#print axioms sorted_transfer
#print axioms ranked_transfer
end E107SeedFamily
