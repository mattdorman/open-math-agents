import GroupedObserverCounter

/-! # Geometric meaning of the bound on active observers

Project the checked bijection between mismatches and crossed segments
onto the observer label. Repeated crossings at the same observer now
contribute only one element to both finite sets. -/
namespace E107GroupedObserverInsertion
open Finset
open E107GroupedObserverCounter (Observer observerSlot active assumptions)
open E107SingleCrossingInsertion (Grid gridCheck values)
open E107OneCrossing (crossings)
open E107ZeroCrossing (Label Ordinary Above Below)
open E107TwoCrossingInsertion (RegularMixed segment)
open E107TwoCrossingCounter (mismatches)
open E107ManyWedgeCertificate (Atoms)
open E107MutationSaturation (Point)
open E107NormalizedInsertion (actual)
open E107InsertionFormulaMatch (sameRows)

def oldLabel : Observer ↪ Label where
  toFun z := ⟨z.val+20,by omega⟩
  inj' := fun _ _ eq => Fin.ext (by have h := congrArg Fin.val eq; dsimp at h; omega)

theorem endpoint_labels (v : Sat.Valuation) :
    (active v).map oldLabel = ((mismatches v).map segment).image Prod.snd := by
  ext z
  constructor
  · intro hz
    obtain ⟨o,ho,rfl⟩ := mem_map.mp hz
    obtain ⟨i,hit,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨segment i,mem_map.mpr ⟨i,hit,rfl⟩,rfl⟩
  · intro hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hit,rfl⟩ := mem_map.mp he
    exact mem_map.mpr ⟨observerSlot i,mem_image_of_mem _ hit,rfl⟩

/-- The marker slots correspond exactly to the distinct opposite-side
endpoints whose open segments intersect the anchor chord. -/
theorem physical_observers {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p) :
    (active (values vars (actual p))).map oldLabel = (crossings p).image Prod.snd := by
  rw [endpoint_labels,E107TwoCrossingInsertion.mismatch_segments grid p regular hi lo]

theorem active_count {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p) :
    (active (values vars (actual p))).card = ((crossings p).image Prod.snd).card := by
  simpa only [card_map] using congrArg Finset.card (physical_observers grid p regular hi lo)

theorem physical_extension {limit : ℕ} {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (regular : RegularMixed p) (hi : Above p) (lo : Below p)
    (few : ((crossings p).image Prod.snd).card ≤ limit) :
    (E107SingleObserverCounter.extend (values vars (actual p))).satisfies_fmla (assumptions limit) :=
  E107GroupedObserverCounter.extend_satisfies _ limit ((active_count grid p regular hi lo).trans_le few)

/-- A refutation of the exact concatenation of the geometric source
and the grouped-observer clauses forces its stated conclusion. -/
theorem force_any_checked {limit : ℕ} {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matched : sameRows full (geometry.and (assumptions limit))=true) (grid : gridCheck vars=true)
    (bound : E107SingleCrossingCounter.bounded geometry=true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (few : ((crossings p).image Prod.snd).card ≤ limit)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  let v := values vars (actual p)
  have regular : RegularMixed p := fun r z wr ez => gp 0 r z
    (by rintro rfl;exact (by decide : ¬E107ZeroCrossing.Wing 0) wr)
    (by rintro rfl;exact (by decide : ¬E107ZeroCrossing.Extra 0) ez)
    (by rintro rfl;have := wr.2;unfold E107ZeroCrossing.Extra at ez;omega)
  apply E107InsertionFormulaMatch.refutation_from_match matched refutation (E107SingleObserverCounter.extend v)
  constructor
  intro c hc
  rcases List.mem_append.mp hc with geom|counter
  · exact (E107SingleObserverCounter.preserve_bounded bound
      (fun k hk => (E107SingleObserverCounter.source_value v hk).symm) (source absent)).prop c geom
  · exact (physical_extension (E107SingleCrossingInsertion.grid_of_check grid) p regular hi lo few).prop c counter

#print axioms endpoint_labels
#print axioms physical_observers
#print axioms active_count
#print axioms physical_extension
#print axioms force_any_checked
end E107GroupedObserverInsertion
