import TwoCrossingCounter
import OneCrossingNormalization

/-! # Exact correspondence between physical crossings and the two-mismatch counter

The 221 indices enumerate all flank-to-observer pairs, in observer-major
order. In an ordinary drawing on opposite sides of the chord, the
orientation variables at an index differ exactly when its open segments
meet. Consequently the finite mismatch count equals the geometric count. -/
namespace E107TwoCrossingInsertion
open Finset E107TwoCrossingCounter
open E107SingleCrossingCounter (PairIndex Different leftIndex rightIndex bounded)
open E107SingleCrossingInsertion (wing old Grid gridCheck values)
open E107ManyWedgeCertificate (atom Atoms)
open E107NormalizedInsertion (actual)
open E107ZeroCrossing (Label Wing Extra Ordinary Above Below)
open E107OneCrossing (Crosses crossings)
open E107MutationSaturation (Point orient)
open E107InsertionFormulaMatch (sameRows)
open scoped Classical

/-- Each counter index identifies one physical segment by its two labels. -/
def segment : PairIndex ↪ Label × Label where
  toFun i := (wing i,old i)
  inj' := by
    intro i j eq
    obtain ⟨r,z⟩:=Prod.mk.inj eq
    have rem := congrArg Fin.val r
    have quot := congrArg Fin.val z
    dsimp [wing] at rem
    dsimp [old] at quot
    exact Fin.ext (by omega)

private theorem wing_mem (i : PairIndex) : Wing (wing i) := by unfold Wing wing; dsimp;omega
private theorem old_mem (i : PairIndex) : Extra (old i) := by unfold Extra old; dsimp;omega

private theorem index_of_pair {r z : Label} (within : Wing r) (extra : Extra z) :
    ∃ i : PairIndex, segment i=(r,z) := by
  obtain ⟨lo,hi⟩:=within
  change 20 ≤ z.val at extra
  let i : PairIndex := ⟨17*(z.val-20)+(r.val-2),by omega⟩
  refine ⟨i,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · change (17*(z.val-20)+(r.val-2))%17+2 = r.val
    omega
  · change (17*(z.val-20)+(r.val-2))/17+20 = z.val
    omega

/-- Only triples with anchor 0, one flank and one observer need to be
noncollinear for this exact mismatch test. -/
def RegularMixed (p : Label → Point) : Prop :=
  ∀ r z, Wing r → Extra z → orient (p 0) (p r) (p z)≠0

private theorem ordinary_mixed {p : Label → Point} (gp : Ordinary p) : RegularMixed p := by
  intro r z h e
  exact gp 0 r z (by rintro rfl; exact (by decide : ¬Wing 0) h)
    (by rintro rfl; exact (by decide : ¬Extra 0) e)
    (by rintro rfl; have := h.2;unfold Extra at e;omega)

theorem mismatch_iff {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (reg : RegularMixed p) (hi : Above p) (lo : Below p) (i : PairIndex) :
    Different (values vars (actual p)) i.val ↔ Crosses p (wing i) (old i) := by
  have a : values vars (actual p) (leftIndex i.val) ↔ 0 < orient (p 0) (p (wing i)) (p (old i)) := by
    change actual p (atom vars (leftIndex i.val))=true ↔ _
    rw [(grid i).1]
    exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩
  have b : values vars (actual p) (rightIndex i.val) ↔ 0 < orient (p 1) (p (wing i)) (p (old i)) := by
    change actual p (atom vars (rightIndex i.val))=true ↔ _
    rw [(grid i).2]
    exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩
  exact not_congr ((iff_congr a b).trans
    (E107ZeroCrossing.zero_crossing_iff (hi _ (wing_mem i)) (lo _ (old_mem i))
      (reg _ _ (wing_mem i) (old_mem i))).symm)

/-- The map covers the whole crossing set and neither repeats nor drops
any mismatch. This identity applies to every cardinality bound. -/
theorem mismatch_segments {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (reg : RegularMixed p) (hi : Above p) (lo : Below p) :
    (mismatches (values vars (actual p))).map segment = crossings p := by
  ext t
  constructor
  · intro h
    obtain ⟨i,hit,rfl⟩:=mem_map.mp h
    exact E107OneCrossing.mem_crossings.mpr ⟨wing_mem i,old_mem i,
      (mismatch_iff grid p reg hi lo i).mp (mem_filter.mp hit).2⟩
  · intro h
    rcases t with ⟨r,z⟩
    obtain ⟨wr,ez,hit⟩:=E107OneCrossing.mem_crossings.mp h
    obtain ⟨i,e⟩:=index_of_pair wr ez
    have lbl : (wing i,old i)=(r,z) := e
    have eq := Prod.mk.inj lbl
    rw [←eq.1,←eq.2] at hit
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mismatch_iff grid p reg hi lo i).mpr hit⟩,e⟩

theorem mismatch_count {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (reg : RegularMixed p) (hi : Above p) (lo : Below p) :
    (mismatches (values vars (actual p))).card=(crossings p).card := by
  simpa only [card_map] using congrArg Finset.card (mismatch_segments grid p reg hi lo)

theorem physical_extension {vars : Atoms 33} (grid : Grid vars) (p : Label → Point)
    (reg : RegularMixed p) (hi : Above p) (lo : Below p) (two : (crossings p).card ≤ 2) :
    (extend (values vars (actual p))).satisfies_fmla assumptions := by
  apply extend_satisfies
  exact (mismatch_count grid p reg hi lo).trans_le two

/-- A kernel-checked full refutation and an independently interpreted
geometric prefix give their desired conclusion for at most two physical
segment crossings. The prefix can use the sorted old labels. -/
theorem force_any_checked {conclusion : Prop} {full geometry : Sat.Fmla} {vars : Atoms 33}
    (matched : sameRows full (geometry.and assumptions)=true) (grid : gridCheck vars=true)
    (bound : bounded geometry=true) (refutation : full.proof Sat.Clause.nil)
    (p : Label → Point) (gp : Ordinary p) (hi : Above p) (lo : Below p)
    (two : (crossings p).card ≤ 2)
    (source : ¬conclusion → (values vars (actual p)).satisfies_fmla geometry) : conclusion := by
  by_contra absent
  exact excludes bound (E107InsertionFormulaMatch.refutation_from_match matched refutation)
    (values vars (actual p))
    ((mismatch_count (E107SingleCrossingInsertion.grid_of_check grid) p (ordinary_mixed gp) hi lo).trans_le two)
    (source absent)

#print axioms mismatch_iff
#print axioms mismatch_segments
#print axioms mismatch_count
#print axioms physical_extension
#print axioms force_any_checked
end E107TwoCrossingInsertion
