import TwinSharpGeometry

/-! # The source realizes each certified four-observer split

This specializes the order-type theorem at explicit integer coordinates.
The scale and displacement agree with the corresponding three-observer
controls. The certificate tests every pair copied by the inserted twin. -/
namespace E107TwinSourceRealization
open Finset EuclideanGeometry E107RegisteredInsertion E107MutationCertificate
open E107MutationSaturation (Point orient)
open E107FourOpposite

abbrev ZPoint := ℤ × ℤ
private def det := E107TwinSharpControl.det

private noncomputable def source (i : I) : ZPoint := coords[i.val]!
noncomputable def scaled (i : I) : ZPoint := ((2^72 : ℤ)*(source i).1,(2^72 : ℤ)*(source i).2)
noncomputable def twin (slot : Fin 12) : ZPoint :=
  let q := splitVertex slot
  ((scaled q).1+(source 6).1+(source 8).1-2*(source q).1,
   (scaled q).2+(source 6).2+(source 8).2-2*(source q).2)
private def plane (z : ZPoint) : Point := ((z.1 : ℝ),(z.2 : ℝ))

noncomputable def drawing (slot : Fin 12) (f : Fin 4 ↪ Fin 13) : Finset ℝ² := by
  classical
  exact insert (coordinates.symm (plane (twin slot)))
    ((univ.filter (retained f)).image fun i=>coordinates.symm (plane (scaled i)))

private theorem cast_det (a b c : ZPoint) : orient (plane a) (plane b) (plane c) = (det a b c : ℝ) := by
  simp [plane,orient,det,E107TwinSharpControl.det]

private theorem scaled_det (i j k : I) :
    det (scaled i) (scaled j) (scaled k) = (2:ℤ)^144 * integerOrient (i,j,k) := by
  unfold det E107TwinSharpControl.det scaled integerOrient source
  ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem copy_audit : ∀ slot i j, i ≠ splitVertex slot → j ≠ splitVertex slot →
    0 < integerOrient (splitVertex slot,i,j) →
      0 < det (twin slot) (scaled i) (scaled j) := by decide +kernel

private theorem crossing : ∀ slot, det (scaled (splitVertex slot)) (twin slot) (scaled 8) *
    det (scaled (splitVertex slot)) (twin slot) (scaled 6)<0 := by decide +kernel

/-- At every one of the twelve integer splits, every quartet of the thirteen
opposite observers forces a registered heptagon in the resulting 23-point set. -/
theorem concrete_four (slot : Fin 12) (f : Fin 4 ↪ Fin 13) : HasConvexNGon 7 (drawing slot f : Set ℝ²) := by
  classical
  let p := plane ∘ scaled
  let x := plane (twin slot)
  have pos : 0 < (2:ℤ)^144 := by positivity
  have old : MatchesOn (retained f) p := by
    intro i _ j _ k _
    change (0 < orient (plane _) (plane _) (plane _) ↔ _) ∧ (orient (plane _) (plane _) (plane _) < 0 ↔ _)
    rw [cast_det,scaled_det]
    exact_mod_cast (And.intro (mul_pos_iff_of_pos_left pos) (by simp [mul_neg_iff]) :
      (0 < (2:ℤ)^144 * integerOrient (i,j,k) ↔ 0 < integerOrient (i,j,k)) ∧
      ((2:ℤ)^144 * integerOrient (i,j,k) < 0 ↔ integerOrient (i,j,k) < 0))
  apply registered_four slot f p x old
  · intro i hi j hj ni nj positive
    have h := copy_audit slot i j ni nj ((old _ (Or.inl (by
      change splitVertex slot=6 ∨ splitVertex slot=8 ∨ 16 ≤ (splitVertex slot).val
      have src : ∀ s : Fin 12, splitVertex s=6 ∨ splitVertex s=8 ∨ 16 ≤ (splitVertex s).val := by decide +kernel
      exact src slot)) _ hi _ hj).1.mp positive)
    change 0 < orient (plane _) (plane _) (plane _)
    rw [cast_det]; exact_mod_cast h
  · change orient (plane _) (plane _) (plane _) * orient (plane _) (plane _) (plane _) < 0
    rw [cast_det,cast_det]; exact_mod_cast crossing slot
  · intro i hi
    apply mem_insert_of_mem
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  · exact mem_insert_self _ _

/-- The six smaller controls use exactly the same coordinates for the
two anchors, sixteen forward labels, twin and three retained observers. -/
private def ordinary : Array Nat := #[8,6,31,26,27,28,29,30,16,17,18,19,20,21,22,23,24,25,0,0,9,12]
def hardSlot (s : Fin 6) : Fin 12 := ![4,5,6,8,9,11] s

set_option maxRecDepth 30000 in
theorem control_coordinates : ∀ s i, E107TwinSharpControl.point s i =
    if i.val=18 then twin (hardSlot s) else scaled (Fin.ofNat 32 ordinary[i.val]!) := by decide +kernel

/-- The natural roles are the split vertex, both anchors, two forward labels,
and the two opposite observers. -/
def sevenRoles (s : Fin 6) (i j : Fin 13) : Fin 7 → I :=
  let f : I := if group i=0 then ![26,26,26,16,16,16] s else ![17,18,19,21,22,24] s
  let g : I := if group i=0 then ![27,27,27,17,17,17] s else ![20,20,20,23,23,25] s
  ![splitVertex (hardSlot s),8,6,f,g,observer i,observer j]

private def reverseRoles : Fin 7 → Fin 7 := ![0,2,1,4,3,6,5]
private def refRole : Fin 7 → I := ![16,8,6,26,27,0,1]
private def placedRoles (s : Fin 6) (i j : Fin 13) : Fin 7 → I :=
  if group i=0 then sevenRoles s i j else sevenRoles s i j ∘ reverseRoles

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- All 144 hard-slot pair certificates have one seven-label order type up
to reversal of orientation, exchange of the anchors and reversal of each
of the two ordered pairs. These are the actual frames of the pair theorem. -/
theorem one_frame : ∀ s i j, i < j → group i=group j →
    (∀ v : I, ((∃ a, placedRoles s i j a=v) ↔ frame (hardSlot s) i j v)) ∧
    (∀ a b c : Fin 7, a < b → b < c →
       let f := placedRoles s i j
       let d := integerOrient (f a,f b,f c)
       ((if group i=0 then 0 < d else d < 0) ↔ 0 < integerOrient (refRole a,refRole b,refRole c))) := by
  unfold frame
  decide +kernel

#print axioms one_frame
#print axioms concrete_four
#print axioms control_coordinates
end E107TwinSourceRealization
