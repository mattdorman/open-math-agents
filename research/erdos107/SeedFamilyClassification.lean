import SeedFamilyCube

/-! # The nondegenerate stationary signature family has exactly eight order types

The signs of the three allowed triangles identify a unique integer corner.
Agreements elsewhere and alternation of determinants then identify the full
oriented order type, including for real realizations outside the parameter box.
-/
open private E107SeedFamily.reference_regular from SeedFamilyCube

namespace E107SeedFamily
open E107MutationSaturation (Point orient Signed)
open scoped Classical

noncomputable def bits (p : I → Point) : Corner :=
  (decide (0<orient (p 4) (p 6) (p 12)), !(decide (0<orient (p 2) (p 7) (p 8))), decide (0<orient (p 8) (p 9) (p 18)))

private def signedInt (b : Bool) (x : ℤ) : Prop := if b then 0<x else x<0
private instance (b : Bool) (x : ℤ) : Decidable (signedInt b x) := by unfold signedInt;infer_instance

private theorem bits_at_corner : ∀ s : Corner,
    signedInt s.1 (area (integerCorner s) 4 6 12) ∧
    signedInt (!s.2.1) (area (integerCorner s) 2 7 8) ∧
    signedInt s.2.2 (area (integerCorner s) 8 9 18) := by decide +kernel

private theorem cast_signed {b : Bool} {x : ℤ} (h : signedInt b x) : Signed b (x : ℝ) := by
  cases b <;> simp only [signedInt,Signed,Bool.false_eq_true,if_false,if_true] at h ⊢ <;> exact_mod_cast h

private theorem determined {b : Bool} {x y : ℝ} (h : Signed b x) (pos : 0<x*y) : decide (0<y)=b := by
  cases b
  · exact decide_eq_false (((mul_pos_iff.mp pos).resolve_left (fun z => (show x<0 from h).not_gt z.1)).2.not_gt)
  · exact decide_eq_true ((mul_pos_iff_of_pos_left (show 0<x from h)).mp pos)

theorem bits_of_realizes {s : Corner} {p : I → Point} (h : Realizes (integerCorner s) p) : bits p=s := by
  obtain ⟨a,b,c⟩ := bits_at_corner s
  have x:=determined (cast_signed a) (h 4 6 12 (corner_regular s _ _ _ (by decide) (by decide) (by decide)))
  have y:=determined (cast_signed b) (h 2 7 8 (corner_regular s _ _ _ (by decide) (by decide) (by decide)))
  have z:=determined (cast_signed c) (h 8 9 18 (corner_regular s _ _ _ (by decide) (by decide) (by decide)))
  exact Prod.ext x (Prod.ext (by simpa only [bits,Bool.not_not] using congrArg Bool.not y) z)

private theorem sign_align {x y : ℝ} (h : Signed (decide (0<y)) x) (nz : y≠0) : 0<x*y := by
  by_cases pos : 0<y
  · exact mul_pos (by simpa [pos,Signed] using h) pos
  · exact mul_pos_of_neg_of_neg (by simpa [pos,Signed] using h) (lt_of_le_of_ne (le_of_not_gt pos) nz)

private theorem common_sign {r x y : ℝ} (a : 0<r*x) (b : 0<r*y) : 0<x*y := by
  rcases mul_pos_iff.mp a with ⟨hr,hx⟩|⟨hr,hx⟩
  · exact mul_pos hx ((mul_pos_iff_of_pos_left hr).mp b)
  · exact mul_pos_of_neg_of_neg hx (((mul_pos_iff.mp b).resolve_left (fun h=>hr.not_gt h.1)).2)

private theorem sorted_suffices {p : I → Point} {z : IntegerSeed}
    (h : ∀i j k : I, i<j → j<k → 0<(area z i j k : ℝ)*orient (p i) (p j) (p k)) : Realizes z p := by
  let M (a b c : I) := (area z a b c : ℝ)*orient (p a) (p b) (p c)
  have cycle (a b c : I) : M a b c=M b c a := by dsimp [M,area,orient];push_cast;ring
  have flip (a b c : I) : M a b c=M a c b := by dsimp [M,area,orient];push_cast;ring
  intro i j k nonzero
  have a : i≠j := by rintro rfl;apply nonzero;unfold area;ring
  have b : j≠k := by rintro rfl;apply nonzero;unfold area;ring
  have c : i≠k := by rintro rfl;apply nonzero;unfold area;ring
  change 0<M i j k
  rcases lt_or_gt_of_ne a with ij|ji <;> rcases lt_or_gt_of_ne b with jk|kj <;> rcases lt_or_gt_of_ne c with ik|ki <;>
    first | exact h i j k (by omega) (by omega)
          | exact (flip i j k).trans_gt (h i k j (by omega) (by omega))
          | exact (cycle i j k).trans_gt (h j k i (by omega) (by omega))
          | exact ((cycle i j k).trans (flip j k i)).trans_gt (h j i k (by omega) (by omega))
          | exact ((cycle i j k).trans (cycle j k i)).trans_gt (h k i j (by omega) (by omega))
          | exact ((flip i j k).trans (cycle i k j)).trans_gt (h k j i (by omega) (by omega))

private theorem sorted_exceptions : ∀i j k : I, i<j → j<k → omitted (large i,large j,large k)=true →
    (i=4 ∧ j=6 ∧ k=12) ∨ (i=2 ∧ j=7 ∧ k=8) ∨ (i=8 ∧ j=9 ∧ k=18) := by decide +kernel

/-- Every ordinary real member realizes exactly one of the eight certified integer order types. -/
theorem unique_corner (p : I → Point) (agrees : Agrees p)
    (gp : ∀i j k : I, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0) :
    ∃! s : Corner, Realizes (integerCorner s) p := by
  refine ⟨bits p,?_,fun s h => (bits_of_realizes h).symm⟩
  apply sorted_suffices
  intro i j k ij jk
  by_cases free : omitted (large i,large j,large k)=true
  · obtain ⟨a,b,c⟩ := bits_at_corner (bits p)
    rcases sorted_exceptions i j k ij jk free with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact sign_align (cast_signed a) (gp _ _ _ ij.ne (ij.trans jk).ne jk.ne)
    · apply sign_align _ (gp _ _ _ ij.ne (ij.trans jk).ne jk.ne)
      simpa only [bits,Bool.not_not] using cast_signed b
    · exact sign_align (cast_signed c) (gp _ _ _ ij.ne (ij.trans jk).ne jk.ne)
  · have used := Bool.eq_false_iff.mpr free
    have nz:= E107SeedFamily.reference_regular i j k ij.ne (ij.trans jk).ne jk.ne
    have same : (0:ℝ)<(ref i j k : ℝ)*(area (integerCorner (bits p)) i j k : ℝ) := by
      exact_mod_cast corner_supported (bits p) i j k used nz
    exact common_sign same (agrees i j k used nz)

theorem family_iff_corner (p : I → Point)
    (gp : ∀i j k : I, i≠j → i≠k → j≠k → orient (p i) (p j) (p k)≠0) :
    Agrees p ↔ ∃! s : Corner, Realizes (integerCorner s) p := by
  refine ⟨fun h => unique_corner p h gp,?_⟩
  rintro ⟨s,h,_⟩
  exact agrees_of_realizes (corner_supported s) h

#print axioms family_iff_corner
#print axioms bits_of_realizes
#print axioms unique_corner
end E107SeedFamily
