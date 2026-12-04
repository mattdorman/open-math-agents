import FixedSwapRegistered

/-! # A small set of seed orientations forces a stationary heptagon

The independent refutations take 31 and 33 prescribed turn signs,
respectively. The first list uses no triple through the second anchor.
The remaining conditions fix the normal projection order and put the
thirteen additional points in the opposite open half-plane.
-/
namespace E107SparseSwap
open Finset EuclideanGeometry E107StationaryChains E107FixedSwapStationary
open E107MutationSaturation E107RegisteredInsertion E107FixedSwapRegistered

structure Row where
  i : Fin 19
  j : Fin 19
  k : Fin 19
  positive : Bool
  deriving DecidableEq

def firstRows : List Row := [
  ⟨0,6,7,false⟩, ⟨0,10,11,false⟩, ⟨0,13,14,true⟩, ⟨0,13,15,false⟩,
  ⟨0,16,17,false⟩, ⟨2,3,4,true⟩, ⟨2,3,8,false⟩, ⟨2,3,9,false⟩,
  ⟨2,3,10,false⟩, ⟨2,3,11,false⟩, ⟨2,3,12,false⟩, ⟨2,3,14,false⟩,
  ⟨2,3,15,false⟩, ⟨2,3,16,false⟩, ⟨2,3,17,false⟩, ⟨2,3,18,false⟩,
  ⟨3,4,5,true⟩, ⟨4,5,6,true⟩, ⟨5,6,7,true⟩, ⟨8,9,10,true⟩,
  ⟨8,9,12,false⟩, ⟨8,9,14,false⟩, ⟨8,9,15,false⟩, ⟨8,9,16,false⟩,
  ⟨8,9,17,false⟩, ⟨8,9,18,false⟩, ⟨9,10,11,true⟩, ⟨12,13,18,false⟩,
  ⟨12,14,15,true⟩, ⟨12,17,18,true⟩, ⟨16,17,18,false⟩
]

def secondRows : List Row := [
  ⟨0,1,18,true⟩, ⟨0,6,7,false⟩, ⟨0,10,11,false⟩, ⟨0,12,13,true⟩,
  ⟨0,14,15,false⟩, ⟨0,16,17,false⟩, ⟨1,12,13,false⟩, ⟨2,3,4,true⟩,
  ⟨2,3,8,false⟩, ⟨2,3,9,false⟩, ⟨2,3,10,false⟩, ⟨2,3,11,false⟩,
  ⟨2,3,13,false⟩, ⟨2,3,14,false⟩, ⟨2,3,15,false⟩, ⟨2,3,16,false⟩,
  ⟨2,3,17,false⟩, ⟨2,3,18,false⟩, ⟨3,4,5,true⟩, ⟨4,5,6,true⟩,
  ⟨5,6,7,true⟩, ⟨8,9,10,true⟩, ⟨8,9,13,false⟩, ⟨8,9,14,false⟩,
  ⟨8,9,15,false⟩, ⟨8,9,16,false⟩, ⟨8,9,17,false⟩, ⟨8,9,18,false⟩,
  ⟨9,10,11,true⟩, ⟨12,14,15,true⟩, ⟨12,17,18,true⟩, ⟨13,14,18,false⟩,
  ⟨16,17,18,false⟩
]

def Matches (rows : List Row) (base : Word 19) : Prop :=
  ∀ r ∈ rows, base r.i r.j r.k = r.positive

/-- The only signed units besides the old-side comparisons are in rows. -/
def NoPartialModel (rows : List Row) : Prop := ∀ w : Word 32,
  (∀ r ∈ rows, w (Fin.natAdd 13 r.i) (Fin.natAdd 13 r.j) (Fin.natAdd 13 r.k) = r.positive) →
  (∀ i : Fin 13, w (i.castAdd 19) (Fin.natAdd 13 (0 : Fin 19)) (Fin.natAdd 13 (1 : Fin 19)) = false) →
  Packet w → ¬Nonempty (ChainModel w)

theorem seed_refutation (rows : List Row) (ordered : ∀ r ∈ rows, r.i < r.j ∧ r.j < r.k)
    (refutation : NoPartialModel rows) {base : Word 19} (matchRows : Matches rows base) : NoModel base := by
  intro w seed packet
  apply refutation w _ seed.2 packet
  intro r hr
  obtain ⟨ij,jk⟩ := ordered r hr
  exact (seed.1 _ _ _ ij jk).trans (matchRows r hr)

/-- These checks tie the two short lists to the original ordered integer seeds. -/
theorem verified_rows :
    firstRows.length=31 ∧ secondRows.length=33 ∧
    (∀ r ∈ firstRows, r.i<r.j ∧ r.j<r.k ∧ r.i≠1 ∧ r.j≠1 ∧ r.k≠1 ∧ reference r.i r.j r.k = r.positive) ∧
    (∀ r ∈ secondRows, r.i<r.j ∧ r.j<r.k ∧ secondReference r.i r.j r.k = r.positive) := by
  decide +kernel

/-- Any real realization of one of the short lists in separating-projection
order has a stationary heptagon with any thirteen opposite-side points. The
numerical premise is the independently replayed empty-clause proof. -/
theorem stationary_from_rows (slotFive : Bool)
    (refutation : NoPartialModel (if slotFive then secondRows else firstRows))
    (seed : Fin 19 → ℝ²) (O : Finset ℝ²) (size : O.card=13)
    (order : NormalOrder (coordinates ∘ seed))
    (signs : Matches (if slotFive then secondRows else firstRows) (word (coordinates ∘ seed)))
    (side : ∀ z ∈ O, orient (coordinates (seed 0)) (coordinates (seed 1)) (coordinates z)<0)
    (general : NonTrilinear ((O ∪ univ.image seed : Finset ℝ²) : Set ℝ²)) :
    HasConvexNGon 7 ((O ∪ univ.image seed : Finset ℝ²) : Set ℝ²) := by
  have increasing : ∀ r ∈ (if slotFive then secondRows else firstRows), r.i<r.j ∧ r.j<r.k := by
    cases slotFive
    · exact fun r hr => ⟨(verified_rows.2.2.1 r hr).1,(verified_rows.2.2.1 r hr).2.1⟩
    · exact fun r hr => ⟨(verified_rows.2.2.2 r hr).1,(verified_rows.2.2.2 r hr).2.1⟩
  exact registered_completion (seed_refutation _ increasing refutation signs) seed O size order
    (fun _ _ _ _ _ => rfl) side general

#print axioms verified_rows
#print axioms stationary_from_rows
end E107SparseSwap
