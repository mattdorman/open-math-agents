import DeletedFlankLabels
import UnqueriedCrossingPairs

/-! # Crossing counts on sixteen flanks and thirteen opposite points

All 208 incidence tests are performed on the actual 31 vertices. Their
images are exactly the crossing pairs of the auxiliary 33-label drawing.
The eleven exceptional rank pairs lift bijectively as well.
-/
namespace E107DeletedFlank
open Finset E107OneCrossing
open E107MutationSaturation (Point orient)
open E107ZeroCrossing (Label Above Below)
open scoped Classical

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

def pairs : Finset (I × I) := (univ.filter Flank) ×ˢ (univ.filter Old)
theorem pair_count : pairs.card=208 := by decide +kernel

def Cross (p : I → V) (r z : I) : Prop :=
  ¬Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p r) (p z))
noncomputable def crossingPairs (p : I → V) := pairs.filter fun t => Cross p t.1 t.2

theorem member {p : I → V} {r z : I} :
    (r,z)∈crossingPairs p ↔ Flank r ∧ Old z ∧ Cross p r z := by simp [crossingPairs,pairs,and_assoc]

def exceptions : Finset (I × I) :=
  {(10,18),(13,18),(15,18),(15,21),(14,25),(14,28),(12,29),(14,29),(15,29),(14,30),(15,30)}

def embedding : I ↪ Label := ⟨full,full_strict.injective⟩
def pairEmbedding : I × I ↪ Label × Label := embedding.prodMap embedding

theorem exception_lift : exceptions.map pairEmbedding=E107UnqueriedCrossingPairs.exceptionPairs ∧
    exceptions.card=11 := by decide +kernel

private theorem old_kept {z : Label} (old : E107ZeroCrossing.Extra z) : Kept z := by
  constructor <;> rintro rfl <;> exact (by decide : ¬E107ZeroCrossing.Extra _) old

private theorem observed {p : I → V} {q : Label → V} (same : ∀i, q (full i)=p i) (r z : I) :
    E107OneCrossing.Crosses q (full r) (full z) ↔ Cross p r z := by
  simp only [E107OneCrossing.Crosses,Cross,show q 0=p 0 from same 0,show q 1=p 1 from same 1,same]

theorem lift_crossings {p : I → Point} {q : Label → Point} (same : ∀i, q (full i)=p i)
    (high : Above q) (low : Below q) (clean : ∀z, E107ZeroCrossing.Extra z → 0<orient (q 0) (q 8) (q z)) :
    (crossingPairs p).map pairEmbedding=E107OneCrossing.crossings q := by
  classical
  ext ⟨r,z⟩
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hm,eq⟩ := mem_map.mp h
    change (full i,full j)=(r,z) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨fl,old,cross⟩ := member.mp hm
    exact E107OneCrossing.mem_crossings.mpr ⟨(full_flank i).mpr fl,(full_old j).mpr old,
      (observed same i j).mpr cross⟩
  · intro h
    obtain ⟨wr,ez,cross⟩ := E107OneCrossing.mem_crossings.mp h
    have nr : r≠8 := by
      rintro rfl
      exact ((E107ZeroCrossing.segments_meet_iff (high 8 wr) (low z ez)).mp cross).1.not_gt (clean z ez)
    have kr : Kept r := ⟨nr,fun e=>by subst r; exact (by decide : ¬E107ZeroCrossing.Wing 19) wr⟩
    have kz := old_kept ez
    refine mem_map.mpr ⟨(down r,down z),member.mpr ⟨down_flank r wr nr,down_old z ez,?_⟩,?_⟩
    · apply (observed same (down r) (down z)).mp
      simpa only [full_down _ kr,full_down _ kz] using cross
    · exact Prod.ext (full_down r kr) (full_down z kz)

theorem lift_charged {p : I → Point} {q : Label → Point} (same : ∀i, q (full i)=p i)
    (high : Above q) (low : Below q) (clean : ∀z, E107ZeroCrossing.Extra z → 0<orient (q 0) (q 8) (q z)) :
    ((E107OneCrossing.crossings q) \ E107UnqueriedCrossingPairs.exceptionPairs).card =
      (crossingPairs p \ exceptions).card := by
  rw [←lift_crossings same high low clean,←exception_lift.1,←Finset.map_sdiff,card_map]

def Fixes (π : Equiv.Perm I) : Prop := ∀i : I, i.val<18 → π i=i

theorem old_iff {π : Equiv.Perm I} (keeps : Fixes π) (i : I) : Old (π i) ↔ Old i := by
  by_cases h : i.val<18
  · rw [keeps i h]
  · refine ⟨fun _ => le_of_not_gt h,?_⟩
    intro old
    by_contra fail
    exact fail ((π.injective (keeps (π i) (lt_of_not_ge fail))).symm ▸ old)

def RankedAt (n : ℕ) (p : I → Point) : Prop :=
  ∃ π : Equiv.Perm I, Fixes π ∧ Sorted (p ∘ π) ∧ (crossingPairs (p ∘ π) \ exceptions).card≤n

/-- Every ordinary set of thirteen points across the chord admits the
angular numbering used by the exceptions. -/
theorem sort_old (p : I → Point) (gp : General p) (lo : Opposite p) :
    ∃ π : Equiv.Perm I, Fixes π ∧ Sorted (p ∘ π) := by
  let scale := -orient (p 0) (p 1) (p 18)
  let q (i : I) : Point := (-orient (p 0) (p 18) (p i),-orient (p 0) (p 1) (p i))
  have pos : 0<scale := neg_pos.mpr (lo 18 (by decide))
  have horizontal : (q 1).1<(q 0).1 := sub_pos.mp
    ((show (q 0).1-(q 1).1=scale by dsimp [q,scale,orient]; ring).trans_gt pos)
  have same (i j k) : orient (q i) (q j) (q k)=scale*orient (p i) (p j) (p k) := by dsimp [q,scale,orient]; ring
  obtain ⟨π,keeps,_,angle⟩ := E107ManyWedgeWall.sort_extras 18 (0:I) 1 q horizontal
    (fun i ei => (same ..).trans_lt (mul_neg_of_pos_of_neg pos (lo i ei))) (by
      intro i j ei ej ne
      rw [same]
      exact mul_ne_zero pos.ne' (gp 0 i j (by rintro rfl; exact (by decide : ¬Old 0) ei)
        (by rintro rfl; exact (by decide : ¬Old 0) ej) ne))
  refine ⟨π,keeps,?_⟩
  intro i j oi ij
  simp only [Function.comp_apply,keeps 0 (by decide)]
  exact (mul_pos_iff_of_pos_left pos).mp ((same ..) ▸ angle i j oi ij)

theorem reindex_count (p : I → V) (π : Equiv.Perm I) (keeps : Fixes π) :
    (crossingPairs (p ∘ π)).card=(crossingPairs p).card := by
  classical
  let e := ((Equiv.refl I).prodCongr π).toEmbedding
  have move (r z : I) (fl : Flank r) : Cross (p ∘ π) r z ↔ Cross p r (π z) := by
    simp only [Cross,Function.comp_apply,keeps 0 (by decide),keeps 1 (by decide),keeps r fl.2]
  have eq : (crossingPairs (p ∘ π)).map e=crossingPairs p := by
    ext ⟨r,z⟩
    constructor
    · intro h
      obtain ⟨⟨s,w⟩,mem,eq⟩ := mem_map.mp h
      change (s,π w)=(r,z) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨fl,old,hit⟩ := member.mp mem
      exact member.mpr ⟨fl,(old_iff keeps w).mpr old,(move s w fl).mp hit⟩
    · intro h
      obtain ⟨fl,old,hit⟩ := member.mp h
      refine mem_map.mpr ⟨(r,π.symm z),member.mpr ⟨fl,(old_iff keeps _).mp ?_,(move _ _ fl).mpr ?_⟩,?_⟩
      · simpa only [Equiv.apply_symm_apply] using old
      · simpa only [Equiv.apply_symm_apply] using hit
      · exact Prod.ext rfl (π.apply_symm_apply z)
  simpa only [card_map] using congrArg Finset.card eq

theorem ranked_of_total {n : ℕ} (p : I → Point) (gp : General p) (lo : Opposite p)
    (bound : (crossingPairs p).card≤n) : RankedAt n p := by
  obtain ⟨π,keeps,sorted⟩ := sort_old p gp lo
  refine ⟨π,keeps,sorted,(card_le_card sdiff_subset).trans ?_⟩
  rwa [reindex_count p π keeps]

#print axioms pair_count
#print axioms exception_lift
#print axioms lift_crossings
#print axioms lift_charged
#print axioms sort_old
#print axioms ranked_of_total
end E107DeletedFlank
