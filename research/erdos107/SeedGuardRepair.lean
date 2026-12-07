import SeedFamilyStationaryResult
import HeptagonFanCatalogue

/-! # Five single-turn repairs in a nineteen-point seed

Fourteen distinct stationary triple signs may be free. Five of them
individually yield an explicit convex heptagon after changing sign. If only
these five and the original three stationary exceptions may vary, every
ordinary 32-point configuration with the ranked three-crossing allowance
contains a convex heptagon.
-/
open private E107SeedFamily.reference_regular from SeedFamilyCube
open private E107JointInsertion.sortFirst E107JointInsertion.sortLast from JointInsertionRules

namespace E107SeedRepair
open E107MutationSaturation (Point Signed orient)
open E107SeedFamily (I ref small large omitted Agrees)
open E107JointInsertion (normalize Literal)
open E107HeptagonFan.Catalogue (BasisId)
open E107StationaryLabels (FixedLabel General Opposite)
open E107StationaryCrossingExceptions (RankedAllowanceAt)

abbrev SeedTriple := I × I × I
abbrev Word := Fin 14 → Bool
abbrev Repair := Fin 5

def guard : Fin 14 → SeedTriple := ![
  (2,3,5),(2,3,8),(2,7,8),(2,11,12),(2,17,18),(4,6,12),(6,7,8),
  (8,9,18),(9,10,11),(10,11,12),(13,14,15),(14,15,16),(15,16,17),(16,17,18)]

def trigger : Repair → Fin 14 := ![0,10,11,12,13]
def key (a : Repair) := guard (trigger a)

def cycle : Repair → Fin 7 → I := ![
  ![2,13,14,9,6,5,3], ![2,13,14,15,9,6,3], ![2,14,15,16,9,6,3],
  ![2,15,16,17,9,6,3], ![2,16,17,18,9,6,3]]

def support : Repair → BasisId := ![0,0,0,0,10]
def guards : Finset SeedTriple := Finset.univ.image guard
def eight : Finset SeedTriple := (Finset.univ.image key) ∪ {(2,7,8),(4,6,12),(8,9,18)}

def canonical (t : SeedTriple) := (normalize (t,true)).1
noncomputable def reference (t : SeedTriple) := ref t.1 t.2.1 t.2.2
def determinant (p : I → Point) (t : SeedTriple) := orient (p t.1) (p t.2.1) (p t.2.2)
noncomputable def product (p : I → Point) (t : SeedTriple) := (reference t : ℝ) * determinant p t

/-- Every ordered triple whose sorted label set lies outside the exceptions
has its reference sign. -/
def AgreesOutside (free : Finset SeedTriple) (p : I → Point) := ∀ t : SeedTriple,
  canonical t ∉ free → reference t ≠ 0 → 0 < product p t

def Flipped (p : I → Point) (a : Repair) := product p (key a) < 0

/-- The bits of a word indicate flips relative to the reference. -/
def changed (w : Word) (t : SeedTriple) : Bool :=
  (List.finRange 14).any fun i=>guard i == canonical t && w i

noncomputable def expected (w : Word) (i j k : I) : Bool :=
  (decide (0 < ref i j k)).xor (changed w (i,j,k))

/-- Exact ordered-triple semantics, including reversals and cyclic permutations. -/
def Fits (p : I → Point) (w : Word) : Prop := ∀i j k, ref i j k ≠ 0 →
  Signed (expected w i j k) (orient (p i) (p j) (p k))

theorem signed_of_fits {p : I → Point} {w : Word} (h : Fits p w) (i j k : I)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : Signed (expected w i j k) (orient (p i) (p j) (p k)) :=
  h i j k (E107SeedFamily.reference_regular i j k ij ik jk)

private theorem product_canonical (p : I → Point) (t : SeedTriple) : product p (canonical t)=product p t := by
  have first (a b c : I) : product p (b,a,c) = product p (a,b,c) := by
    simp only [product,reference,ref,E107ManyWedgeCertificate.referenceTurn,determinant,orient,Int.cast_sub,Int.cast_mul]
    ring
  have last (a b c : I) : product p (a,c,b) = product p (a,b,c) := by
    simp only [product,reference,ref,E107ManyWedgeCertificate.referenceTurn,determinant,orient,Int.cast_sub,Int.cast_mul]
    ring
  have sf (l : Literal 19) : product p (E107JointInsertion.sortFirst l).1=product p l.1 := by
    obtain ⟨⟨a,b,c⟩,s⟩ := l
    unfold E107JointInsertion.sortFirst
    split
    · exact first _ _ _
    · rfl
  have sl (l : Literal 19) : product p (E107JointInsertion.sortLast l).1=product p l.1 := by
    obtain ⟨⟨a,b,c⟩,s⟩ := l
    unfold E107JointInsertion.sortLast
    split
    · exact last _ _ _
    · rfl
  exact (sf _).trans ((sl _).trans (sf (t,true)))

private def requested (a : Repair) (t : E107HeptagonFan.Triple) : SeedTriple :=
  (cycle a t.1,cycle a t.2.1,cycle a t.2.2)

private theorem checked_support : ∀a : Repair, ∀t∈E107HeptagonFan.Catalogue.basis (support a),
    (canonical (requested a t)=key a ∧ reference (requested a t)<0) ∨
    (canonical (requested a t) ∉ guards ∧ 0<reference (requested a t)) := by decide +kernel

/-- Each of the five flips alone forces its stated ordered cycle. The thirteen
other free guard signs are unconstrained, as are the opposite-side points. -/
theorem pure_of_flip (p : I → Point) (outside : AgreesOutside guards p) (a : Repair)
    (flipped : Flipped p a) : ConvexIndependent ℝ (p ∘ cycle a) := by
  apply E107HeptagonFan.Catalogue.convex (support a)
  intro t member
  let u := requested a t
  change 0 < determinant p u
  rcases checked_support a t member with ⟨eq,neg⟩ | ⟨clear,pos⟩
  · have h : product p u < 0 := by rw [←product_canonical p u,show canonical u=key a from eq]; exact flipped
    have r : (reference u : ℝ) < 0 := by exact_mod_cast neg
    exact ((mul_neg_iff.mp h).resolve_left (fun z=>r.not_gt z.1)).2
  · have r : 0 < (reference u : ℝ) := by exact_mod_cast pos
    exact (mul_pos_iff_of_pos_left r).mp (outside u clear pos.ne')

private theorem changed_iff (w : Word) (t : SeedTriple) : changed w t=true ↔ ∃i, guard i=canonical t ∧ w i=true := by
  simp [changed]

private theorem guard_data :
    (∀i, canonical (guard i)=guard i) ∧ (∀i j, guard i=guard j → i=j) ∧
    (∀a, reference (key a) ≠ 0 ∧ (key a).1≠(key a).2.1 ∧
      (key a).1≠(key a).2.2 ∧ (key a).2.1≠(key a).2.2) := by decide +kernel

theorem changed_guard (w : Word) (i : Fin 14) : changed w (guard i)=w i := by
  apply Bool.eq_iff_iff.mpr
  rw [changed_iff,guard_data.1]
  exact ⟨fun ⟨j,e,h⟩=>guard_data.2.1 j i e ▸ h,fun h=>⟨i,rfl,h⟩⟩

private theorem product_of_fits {p : I → Point} {w : Word} (fit : Fits p w) (t : SeedTriple)
    (nz : reference t ≠ 0) :
    if changed w t then product p t < 0 else 0 < product p t := by
  obtain ⟨i,j,k⟩ := t
  have sign := fit i j k nz
  rcases lt_or_gt_of_ne (show ref i j k≠0 from nz) with r|r
  · have neg : (ref i j k:ℝ)<0 := by exact_mod_cast r
    cases bit : changed w (i,j,k) <;> simp only [expected,decide_eq_false r.not_gt,bit,Bool.xor_false,
      Bool.false_xor,Signed,Bool.false_eq_true,if_false,if_true] at sign ⊢
    · exact mul_pos_of_neg_of_neg neg sign
    · exact mul_neg_of_neg_of_pos neg sign
  · have pos : (0:ℝ)<ref i j k := by exact_mod_cast r
    cases bit : changed w (i,j,k) <;> simp only [expected,decide_eq_true r,bit,Bool.xor_false,
      Bool.true_xor,Bool.not_true,Signed,Bool.false_eq_true,if_false,if_true] at sign ⊢
    · exact mul_pos pos sign
    · exact mul_neg_of_pos_of_neg pos sign

theorem outside_of_fits {p : I → Point} {w : Word} (fit : Fits p w) : AgreesOutside guards p := by
  intro t outside nz
  have off : changed w t=false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i,hit,_⟩ := (changed_iff w t).mp bad
    exact outside (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hit⟩)
  simpa only [off,Bool.false_eq_true,if_false] using product_of_fits fit t nz

theorem trigger_convex {p : I → Point} {w : Word} (fit : Fits p w) (a : Repair)
    (flipped : w (trigger a)=true) : ConvexIndependent ℝ (p ∘ cycle a) := by
  apply pure_of_flip p (outside_of_fits fit) a
  have bit : changed w (key a)=true := (changed_guard w _).trans flipped
  simpa only [bit,if_true,Flipped] using product_of_fits fit _ (guard_data.2.2 a).1

theorem no_trigger {p : I → Point} {w : Word} (fit : Fits p w)
    (avoid : ¬∃g : Fin 7 → I, ConvexIndependent ℝ (p ∘ g)) :
    ∀a, w (trigger a)=false := fun a=>Bool.eq_false_iff.mpr (fun bit=>avoid ⟨_,trigger_convex fit a bit⟩)

private theorem routing : eight⊆guards ∧ ∀i j k : I, omitted (large i,large j,large k)=false →
    canonical (i,j,k)∈eight → ∃a, canonical (i,j,k)=key a := by decide +kernel

abbrev OrdinarySeed (p : I → Point) := ∀i j k, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0

theorem original_or_repair (s : I → Point) (free : AgreesOutside eight s) (gp : OrdinarySeed s) :
    (∃a, Flipped s a ∧ ConvexIndependent ℝ (s ∘ cycle a)) ∨ Agrees s := by
  by_cases changedKey : ∃a, Flipped s a
  · obtain ⟨a,ha⟩ := changedKey
    exact Or.inl ⟨a,ha,pure_of_flip s (fun t ht=>free t (fun h=>ht (routing.1 h))) a ha⟩
  · right
    intro i j k used nz
    change 0 < product s (i,j,k)
    by_cases inside : canonical (i,j,k) ∈ eight
    · obtain ⟨a,eq⟩ := routing.2 i j k used inside
      rw [←product_canonical s (i,j,k),eq]
      have regular := guard_data.2.2 a
      have realNz : (reference (key a):ℝ)≠0 := by exact_mod_cast regular.1
      have productNz : product s (key a) ≠ 0 := mul_ne_zero realNz
        (gp _ _ _ regular.2.1 regular.2.2.1 regular.2.2.2)
      exact lt_of_le_of_ne (le_of_not_gt (fun h=>changedKey ⟨a,h⟩)) productNz.symm
    · exact free (i,j,k) inside nz

/-- On 32 fixed labels, a trigger realizes its concrete pure seed heptagon.
Otherwise the previously certified stationary result supplies a heptagon
containing an opposite point. -/
theorem stationary_alternatives (p : FixedLabel → Point) (seed : AgreesOutside eight (p ∘ small))
    (gp : General p) (lo : Opposite p) (few : RankedAllowanceAt 3 p) :
    (∃a, Flipped (p ∘ small) a ∧ ConvexIndependent ℝ ((p ∘ small) ∘ cycle a)) ∨
    E107StationaryLabels.HasSeven p := by
  have inject : Function.Injective small := fun _ _ same=>Fin.ext (congrArg (fun t : FixedLabel=>t.val) same)
  rcases original_or_repair (p ∘ small) seed (fun i j k ij ik jk=>gp _ _ _ (inject.ne ij) (inject.ne ik) (inject.ne jk))
    with h|agrees
  · exact Or.inl h
  · exact Or.inr (E107SeedFamily.stationary_heptagon p agrees gp lo few)

theorem stationary_seven (p : FixedLabel → Point) (seed : AgreesOutside eight (p ∘ small))
    (gp : General p) (lo : Opposite p) (few : RankedAllowanceAt 3 p) :
    ∃g : Fin 7 → FixedLabel, ConvexIndependent ℝ (p ∘ g) := by
  rcases stationary_alternatives p seed gp lo few with ⟨a,_,ind⟩|⟨g,_,ind⟩
  · exact ⟨small ∘ cycle a,ind⟩
  · exact ⟨g,ind⟩

open Finset EuclideanGeometry
open E107RegisteredInsertion (coordinates)

theorem registered_seven (p : FixedLabel → ℝ²)
    (seed : AgreesOutside eight ((coordinates ∘ p) ∘ small)) (gp : General (coordinates ∘ p))
    (lo : Opposite (coordinates ∘ p)) (few : RankedAllowanceAt 3 (coordinates ∘ p)) :
    HasConvexNGon 7 (↑(univ.image p) : Set ℝ²) := by
  obtain ⟨g,ind⟩ := stationary_seven (coordinates ∘ p) seed gp lo few
  obtain ⟨H,sub,card,convex,_⟩ := E107JointInsertion.registered_witness (base:=0)
    (show ∃j, 0≤(g j).val from ⟨0,Nat.zero_le _⟩) ind
  exact ⟨H,card,Finset.coe_subset.mpr sub,convex⟩

#print axioms pure_of_flip
#print axioms signed_of_fits
#print axioms trigger_convex
#print axioms no_trigger
#print axioms original_or_repair
#print axioms stationary_alternatives
#print axioms stationary_seven
#print axioms registered_seven
end E107SeedRepair
