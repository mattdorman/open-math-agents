import SeedFamilyMixedExample
import FiniteQuartetExclusion

/-! # Every heptagon in the eight positive examples uses both sides

The negative quartets on the nineteen-point side are chosen without
using any of the three allowed triangle signs. They exclude a pure
heptagon throughout the entire stationary order-type family.
-/
open private E107SeedFamilyExample.D E107SeedFamilyExample.castD from SeedFamilyMixedExample

namespace E107SeedFamilyExample
open Finset
open E107SeedFamily (I Corner Agrees large ref omitted)
open E107MutationSaturation (Point orient)
open E107FiniteQuartetExclusion (Masks search no_seven)
open E107OldChainCriterion (HasSeven)
open E107QuartetNecessity (four)
open E107StationaryLabels (FixedLabel)

private def seedRows : Array Nat := #[
  0,0,524224,524224,32,524256,524224,524256,524224,524224,0,524224,524224,524224,524224,524224,0,524224,524224,524224,0,523776,
  523776,523776,523776,0,519680,519680,0,0,523776,523776,0,0,0,0,523776,523776,523776,523776,0,523776,523776,0,
  0,523776,523776,0,0,0,524032,524032,523776,524032,519936,524032,0,523776,523776,523776,523776,0,523776,523776,0,0,
  523776,523776,0,0,0,523776,523776,523776,523776,519680,523776,523776,523776,0,523776,523776,523776,0,0,516096,516096,516096,
  516096,0,516096,516096,0,0,516096,516096,0,0,0,516096,516096,0,0,0,0,516096,516096,0,0,0,
  0,0,253952,253952,0,0,0,0,0,0,0,516096,516096,516096,516096,0,516096,516096,0,0,516096,516096,
  0,0,0,516096,516096,0,0,0,0,516096,516096,0,0,0,0,0,516096,516096,0,0,0,0,
  0,0,522240,522240,522240,522240,522240,522240,522240,522240,260096,0,516096,516096,516096,516096,0,516096,516096,0,0,516096,
  516096,0,0,0,516096,516096,0,0,0,0,516096,516096,0,0,0,0,0,516096,516096,0,0,0,
  0,0,0,520192,520192,520192,520192,520192,520192,520192,520192,258048,520192,520192,520192,520192,520192,520192,520192,520192,520192,0,
  0,516096,516096,516096,516096,0,516096,516096,0,0,516096,516096,0,0,0,516096,516096,0,0,0,0,516096,
  516096,0,0,0,0,0,516096,516096,0,0,0,0,0,0,516096,516096,516096,516096,516096,516096,516096,516096,
  253952,516096,516096,516096,516096,516096,516096,516096,516096,516096,0,516096,516096,516096,516096,516096,516096,516096,516096,516096,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,491520,491520,491520,491520,491520,491520,491520,491520,491520,491520,491520,491520,491520,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,458752,
  458752,458752,458752,458752,458752,458752,458752,458752,458752,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,
  393216,393216,393216,393216,0,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,393216,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,
  262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,0,262144,262144,262144,262144,262144,262144,262144,
  262144,262144,262144,262144,262144,262144,0,0,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0]
private def oldRows : Array Nat := #[
  1016,7168,8176,8176,7168,7168,7168,7168,7168,0,7168,7168,7168,7168,7168,0,8064,8064,8064,8064,7168,7168,
  7168,7168,7168,0,7168,7168,7168,7168,7168,7168,7168,7168,8064,7168,7936,7936,7936,7936,0,3072,3072,3840,
  3840,3072,3072,3840,3840,0,7936,7936,7168,7168,3840,3840,7168,7168,7168,7168,7168,0,0,0,0,0,
  0,0,0,0,0,7680,7680,7680,7680,512,512,7168,7168,0,0,4096,4096,512,7168,7168,7168,7168,
  7168,0,0,0,0,0,0,0,0,0,0,7168,7168,7168,7168,0,0,7168,7168,0,0,4096,
  4096,0,7168,7168,7168,7168,7168,7168,0,7168,2048,2048,0,2048,0,0,2048,0,0,0,2048,0,
  0,0,0,2048,0,0,0,0,0,2048,0,0,0,4096,4096,0,2048,0,0,0,0,0,
  0,0,2048,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,4096,4096,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,4096,4096,4096,4096,4096,4096,4096,4096,4096,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def mask {n} (rows : Array Nat) (i j k : Fin n) : ℕ :=
  rows[i.val + j.val.choose 2 + k.val.choose 3]?.getD 0

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private noncomputable def Q (i j k l : I) := ref i j k * ref i j l * ref i k l * ref j k l

private theorem stable : ∀ i j k l : I, i<j → j<k → k<l → (mask seedRows i j k).testBit l.val=true →
    Q i j k l < 0 ∧ omitted (large i,large j,large k)=false ∧ omitted (large i,large j,large l)=false ∧
      omitted (large i,large k,large l)=false ∧ omitted (large j,large k,large l)=false := by decide +kernel

private theorem seed_blocked : search (mask seedRows) 7 [] (List.finRange 19)=false := by decide +kernel

theorem seed_no_seven (p : I → Point) (agrees : Agrees p) : ¬HasSeven (univ.image p) := by
  have sep : ∀ i j : I, i≠j → ∃ k, omitted (large i,large j,large k)=false ∧ ref i j k≠0 := by decide +kernel
  have inj : Function.Injective p := by
    intro i j eq
    by_contra diff
    obtain ⟨k,h,nz⟩ := sep i j diff
    have pos := agrees i j k h nz
    simp [eq,orient] at pos
  apply no_seven inj _ seed_blocked
  intro i j k l ij jk kl active
  obtain ⟨negative,c1,c2,c3,c4⟩:=stable i j k l ij jk kl active
  have nz := negative.ne
  unfold Q at nz
  have ⟨n123,n4⟩ := mul_ne_zero_iff.mp nz
  have ⟨n12,n3⟩ := mul_ne_zero_iff.mp n123
  have ⟨n1,n2⟩ := mul_ne_zero_iff.mp n12
  have pos := mul_pos (mul_pos (mul_pos (agrees _ _ _ c1 n1) (agrees _ _ _ c2 n2)) (agrees _ _ _ c3 n3)) (agrees _ _ _ c4 n4)
  have eq : (Q i j k l : ℝ)*four (p i) (p j) (p k) (p l) =
      (((ref i j k : ℝ)*orient (p i) (p j) (p k))*((ref i j l : ℝ)*orient (p i) (p j) (p l))*
        ((ref i k l : ℝ)*orient (p i) (p k) (p l)))*((ref j k l : ℝ)*orient (p j) (p k) (p l)) := by
    simp only [Q,four,Int.cast_mul];ring
  have neg : (Q i j k l : ℝ)<0 := by exact_mod_cast negative
  exact ((mul_pos_iff.mp (eq.trans_gt pos)).resolve_left (fun h => neg.not_gt h.1)).2

def oldIndex (i : Fin 13) : FixedLabel := ⟨19+i.val,by omega⟩

private def oldQ (s : Corner) (i j k l : Fin 13) : ℤ :=
  E107SeedFamilyExample.D s (oldIndex i) (oldIndex j) (oldIndex k) *
    E107SeedFamilyExample.D s (oldIndex i) (oldIndex j) (oldIndex l) *
      E107SeedFamilyExample.D s (oldIndex i) (oldIndex k) (oldIndex l) *
        E107SeedFamilyExample.D s (oldIndex j) (oldIndex k) (oldIndex l)

private theorem old_negative : ∀ s : Corner, ∀ i j k l : Fin 13, i<j → j<k → k<l →
    (mask oldRows i j k).testBit l.val=true → oldQ s i j k l<0 := by decide +kernel

private theorem old_blocked : search (mask oldRows) 7 [] (List.finRange 13)=false := by decide +kernel

theorem old_no_seven (s : Corner) : ¬HasSeven (univ.image (plane s ∘ oldIndex)) := by
  have sep : ∀i j : Fin 13, i≠j → oldIndex i≠oldIndex j ∧ oldIndex i≠0 ∧ oldIndex j≠0 := by decide +kernel
  have inj : Function.Injective (plane s ∘ oldIndex) := by
    intro i j eq
    by_contra ne
    obtain ⟨x,y,z⟩:=sep i j ne
    have nonzero := general s _ _ _ x y z
    change plane s (oldIndex i)=plane s (oldIndex j) at eq
    simp [eq,orient] at nonzero
  apply no_seven inj _ old_blocked
  intro i j k l ij jk kl active
  have eq : four ((plane s ∘ oldIndex) i) ((plane s ∘ oldIndex) j) ((plane s ∘ oldIndex) k) ((plane s ∘ oldIndex) l)
      = (oldQ s i j k l : ℝ) := by simp [four,oldQ,Function.comp_apply,E107SeedFamilyExample.castD]
  rw [eq]
  exact_mod_cast old_negative s i j k l ij jk kl active

#print axioms seed_no_seven
#print axioms old_no_seven
end E107SeedFamilyExample
