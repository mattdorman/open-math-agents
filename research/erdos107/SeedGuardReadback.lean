import SeedGuardRepair

/-! # Reading the fourteen guard bits from an ordinary real seed

The comparison with the integer reference determines a unique flip word for
every ordinary seed that agrees outside the fourteen guard triples. -/
open private E107SeedRepair.product_canonical E107SeedRepair.changed_iff
  E107SeedRepair.product_of_fits E107SeedRepair.guard_data from SeedGuardRepair

namespace E107SeedRepair
open E107SeedFamily (I ref)
open E107MutationSaturation (Point Signed orient)

noncomputable def readWord (p : I → Point) : Word := fun i=>decide (product p (guard i) < 0)

private theorem regular_guards : ∀i, reference (guard i) ≠ 0 ∧
    (guard i).1≠(guard i).2.1 ∧ (guard i).1≠(guard i).2.2 ∧ (guard i).2.1≠(guard i).2.2 := by
  decide +kernel

private theorem sign_of_product {r : ℤ} {v : ℝ} {b : Bool} (nz : r≠0)
    (h : if b then (r:ℝ)*v<0 else 0<(r:ℝ)*v) : Signed ((decide (0<r)).xor b) v := by
  rcases lt_or_gt_of_ne nz with hr|hr
  · have realNeg : (r:ℝ)<0 := by exact_mod_cast hr
    cases b
    · change 0<(r:ℝ)*v at h
      simpa only [decide_eq_false hr.not_gt,Bool.false_xor,Signed,Bool.false_eq_true,if_false] using
        ((mul_pos_iff.mp h).resolve_left (fun z=>realNeg.not_gt z.1)).2
    · change (r:ℝ)*v<0 at h
      simpa only [decide_eq_false hr.not_gt,Bool.false_xor,Signed,if_true] using
        ((mul_neg_iff.mp h).resolve_left (fun z=>realNeg.not_gt z.1)).2
  · have realPos : (0:ℝ)<r := by exact_mod_cast hr
    cases b
    · change 0<(r:ℝ)*v at h
      simpa only [decide_eq_true hr,Bool.xor_false,Signed,if_true] using (mul_pos_iff_of_pos_left realPos).mp h
    · change (r:ℝ)*v<0 at h
      simpa only [decide_eq_true hr,Bool.true_xor,Bool.not_true,Signed,Bool.false_eq_true,if_false] using
        ((mul_neg_iff.mp h).resolve_right (fun z=>realPos.not_gt z.1)).2

theorem fits_readWord (p : I → Point) (gp : OrdinarySeed p) (outside : AgreesOutside guards p) :
    Fits p (readWord p) := by
  intro i j k nz
  apply sign_of_product nz
  let t : SeedTriple := (i,j,k)
  change if changed (readWord p) t then product p t<0 else 0<product p t
  by_cases inside : canonical t ∈ guards
  · obtain ⟨a,_,eq⟩ := Finset.mem_image.mp inside
    have norm : canonical t=canonical (guard a) := eq.symm.trans (E107SeedRepair.guard_data.1 a).symm
    have bit : changed (readWord p) t=readWord p a := by
      have eq' : changed (readWord p) t=changed (readWord p) (guard a) := by
        simp only [changed,norm]
      exact eq'.trans (changed_guard _ _)
    rw [bit,←E107SeedRepair.product_canonical p t,←eq]
    by_cases neg : product p (guard a)<0
    · simpa only [readWord,decide_eq_true neg,if_true] using neg
    · have reg := regular_guards a
      have realNz : (reference (guard a):ℝ)≠0 := by exact_mod_cast reg.1
      have notZero : product p (guard a) ≠ 0 := mul_ne_zero realNz
        (gp _ _ _ reg.2.1 reg.2.2.1 reg.2.2.2)
      simpa only [readWord,decide_eq_false neg,Bool.false_eq_true,if_false] using
        lt_of_le_of_ne (le_of_not_gt neg) notZero.symm
  · have off : changed (readWord p) t=false := by
      apply Bool.eq_false_iff.mpr
      intro changed
      obtain ⟨a,eq,_⟩ := (E107SeedRepair.changed_iff _ t).mp changed
      exact inside (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,eq⟩)
    simpa only [off,Bool.false_eq_true,if_false] using outside t inside nz

theorem readWord_of_fits {p : I → Point} {w : Word} (fit : Fits p w) : readWord p=w := by
  funext i
  have h := E107SeedRepair.product_of_fits fit _ (regular_guards i).1
  rw [changed_guard] at h
  cases bit : w i
  · simp only [bit,Bool.false_eq_true,if_false] at h
    exact decide_eq_false (not_lt_of_ge h.le)
  · simp only [bit,if_true] at h
    exact decide_eq_true h

/-- The realized word exists and is unique. The converse does not assert
that arbitrary sign words can be realized. -/
theorem unique_guard_word (p : I → Point) (gp : OrdinarySeed p) :
    AgreesOutside guards p ↔ ∃!w, Fits p w := by
  refine ⟨fun h=>⟨readWord p,fits_readWord p gp h,fun w fit=>(readWord_of_fits fit).symm⟩,?_⟩
  rintro ⟨w,fit,_⟩
  exact outside_of_fits fit

#print axioms fits_readWord
#print axioms readWord_of_fits
#print axioms unique_guard_word
end E107SeedRepair
