import HullEndpointSignWitness
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A nine-point obstruction to the hull sign witness

The three-term determinant relations force nine inequalities between
products of positive brackets. Their logarithms cancel term for term.
The incidence pattern comes from the earlier nine-point bracket test
for the Erdős 107 transversal subproblem.
-/
namespace E107HullBracketObstruction
open E107HullEndpointSignWitness

def det (p : I → ℝ × ℝ) (i j k : I) :=
  ((p j).1-(p i).1)*((p k).2-(p i).2) - ((p j).2-(p i).2)*((p k).1-(p i).1)

private theorem log_product_lt {a b c d : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (less : a*b<c*d) : Real.log a + Real.log b < Real.log c + Real.log d := by
  rw [← Real.log_mul ha.ne' hb.ne',← Real.log_mul hc.ne' hd.ne']
  exact Real.log_lt_log (mul_pos ha hb) less

set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Nine selected labels already rule out arbitrary real planar coordinates
with the signs recorded in the finite hull-endpoint countermodel. -/
theorem no_realization (p : I → ℝ × ℝ)
    (matchSign : ∀ i j k, i < j → j < k → if color i j k then 0 < det p i j k else det p i j k < 0) :
    False := by
  let b0_7_16 := -det p 0 7 16
  have hb0_7_16 : 0 < b0_7_16 := by
    have sign := matchSign 0 7 16 (by decide) (by decide)
    have value : color 0 7 16 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b0_7_25 := det p 0 7 25
  have hb0_7_25 : 0 < b0_7_25 := by
    have sign := matchSign 0 7 25 (by decide) (by decide)
    have value : color 0 7 25 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b0_7_26 := -det p 0 7 26
  have hb0_7_26 : 0 < b0_7_26 := by
    have sign := matchSign 0 7 26 (by decide) (by decide)
    have value : color 0 7 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b0_10_25 := det p 0 10 25
  have hb0_10_25 : 0 < b0_10_25 := by
    have sign := matchSign 0 10 25 (by decide) (by decide)
    have value : color 0 10 25 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b0_10_26 := -det p 0 10 26
  have hb0_10_26 : 0 < b0_10_26 := by
    have sign := matchSign 0 10 26 (by decide) (by decide)
    have value : color 0 10 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b0_11_26 := -det p 0 11 26
  have hb0_11_26 : 0 < b0_11_26 := by
    have sign := matchSign 0 11 26 (by decide) (by decide)
    have value : color 0 11 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b0_12_26 := -det p 0 12 26
  have hb0_12_26 : 0 < b0_12_26 := by
    have sign := matchSign 0 12 26 (by decide) (by decide)
    have value : color 0 12 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b0_16_25 := det p 0 16 25
  have hb0_16_25 : 0 < b0_16_25 := by
    have sign := matchSign 0 16 25 (by decide) (by decide)
    have value : color 0 16 25 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b0_16_26 := -det p 0 16 26
  have hb0_16_26 : 0 < b0_16_26 := by
    have sign := matchSign 0 16 26 (by decide) (by decide)
    have value : color 0 16 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b0_25_26 := -det p 0 25 26
  have hb0_25_26 : 0 < b0_25_26 := by
    have sign := matchSign 0 25 26 (by decide) (by decide)
    have value : color 0 25 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_8_12 := det p 7 8 12
  have hb7_8_12 : 0 < b7_8_12 := by
    have sign := matchSign 7 8 12 (by decide) (by decide)
    have value : color 7 8 12 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b7_8_16 := -det p 7 8 16
  have hb7_8_16 : 0 < b7_8_16 := by
    have sign := matchSign 7 8 16 (by decide) (by decide)
    have value : color 7 8 16 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_8_25 := -det p 7 8 25
  have hb7_8_25 : 0 < b7_8_25 := by
    have sign := matchSign 7 8 25 (by decide) (by decide)
    have value : color 7 8 25 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_8_26 := -det p 7 8 26
  have hb7_8_26 : 0 < b7_8_26 := by
    have sign := matchSign 7 8 26 (by decide) (by decide)
    have value : color 7 8 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_10_11 := -det p 7 10 11
  have hb7_10_11 : 0 < b7_10_11 := by
    have sign := matchSign 7 10 11 (by decide) (by decide)
    have value : color 7 10 11 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_10_12 := det p 7 10 12
  have hb7_10_12 : 0 < b7_10_12 := by
    have sign := matchSign 7 10 12 (by decide) (by decide)
    have value : color 7 10 12 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b7_10_25 := -det p 7 10 25
  have hb7_10_25 : 0 < b7_10_25 := by
    have sign := matchSign 7 10 25 (by decide) (by decide)
    have value : color 7 10 25 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_11_12 := det p 7 11 12
  have hb7_11_12 : 0 < b7_11_12 := by
    have sign := matchSign 7 11 12 (by decide) (by decide)
    have value : color 7 11 12 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b7_11_25 := -det p 7 11 25
  have hb7_11_25 : 0 < b7_11_25 := by
    have sign := matchSign 7 11 25 (by decide) (by decide)
    have value : color 7 11 25 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_11_26 := -det p 7 11 26
  have hb7_11_26 : 0 < b7_11_26 := by
    have sign := matchSign 7 11 26 (by decide) (by decide)
    have value : color 7 11 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_12_25 := -det p 7 12 25
  have hb7_12_25 : 0 < b7_12_25 := by
    have sign := matchSign 7 12 25 (by decide) (by decide)
    have value : color 7 12 25 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_12_26 := -det p 7 12 26
  have hb7_12_26 : 0 < b7_12_26 := by
    have sign := matchSign 7 12 26 (by decide) (by decide)
    have value : color 7 12 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b7_16_25 := det p 7 16 25
  have hb7_16_25 : 0 < b7_16_25 := by
    have sign := matchSign 7 16 25 (by decide) (by decide)
    have value : color 7 16 25 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b7_25_26 := -det p 7 25 26
  have hb7_25_26 : 0 < b7_25_26 := by
    have sign := matchSign 7 25 26 (by decide) (by decide)
    have value : color 7 25 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b8_10_16 := -det p 8 10 16
  have hb8_10_16 : 0 < b8_10_16 := by
    have sign := matchSign 8 10 16 (by decide) (by decide)
    have value : color 8 10 16 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b8_16_25 := det p 8 16 25
  have hb8_16_25 : 0 < b8_16_25 := by
    have sign := matchSign 8 16 25 (by decide) (by decide)
    have value : color 8 16 25 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b8_16_26 := det p 8 16 26
  have hb8_16_26 : 0 < b8_16_26 := by
    have sign := matchSign 8 16 26 (by decide) (by decide)
    have value : color 8 16 26 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b8_25_26 := det p 8 25 26
  have hb8_25_26 : 0 < b8_25_26 := by
    have sign := matchSign 8 25 26 (by decide) (by decide)
    have value : color 8 25 26 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b10_11_12 := det p 10 11 12
  have hb10_11_12 : 0 < b10_11_12 := by
    have sign := matchSign 10 11 12 (by decide) (by decide)
    have value : color 10 11 12 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b10_11_26 := det p 10 11 26
  have hb10_11_26 : 0 < b10_11_26 := by
    have sign := matchSign 10 11 26 (by decide) (by decide)
    have value : color 10 11 26 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b10_16_25 := det p 10 16 25
  have hb10_16_25 : 0 < b10_16_25 := by
    have sign := matchSign 10 16 25 (by decide) (by decide)
    have value : color 10 16 25 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b10_16_26 := det p 10 16 26
  have hb10_16_26 : 0 < b10_16_26 := by
    have sign := matchSign 10 16 26 (by decide) (by decide)
    have value : color 10 16 26 = true := by decide +kernel
    rw [value] at sign
    exact sign
  let b11_12_26 := -det p 11 12 26
  have hb11_12_26 : 0 < b11_12_26 := by
    have sign := matchSign 11 12 26 (by decide) (by decide)
    have value : color 11 12 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b11_16_26 := -det p 11 16 26
  have hb11_16_26 : 0 < b11_16_26 := by
    have sign := matchSign 11 16 26 (by decide) (by decide)
    have value : color 11 16 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  let b16_25_26 := -det p 16 25 26
  have hb16_25_26 : 0 < b16_25_26 := by
    have sign := matchSign 16 25 26 (by decide) (by decide)
    have value : color 16 25 26 = false := by decide +kernel
    rw [value] at sign
    exact neg_pos.mpr sign
  have sum1 : b0_16_25*b0_7_26 = b0_16_26*b0_7_25 + b0_7_16*b0_25_26 := by
    dsimp only [b0_7_16,b0_7_25,b0_7_26,b0_16_25,b0_16_26,b0_25_26,det];ring
  have r1 := log_product_lt hb0_16_26 hb0_7_25 hb0_16_25 hb0_7_26
    (show b0_16_26*b0_7_25 < b0_16_25*b0_7_26 by rw [sum1];exact lt_add_of_pos_right _ (mul_pos hb0_7_16 hb0_25_26))
  have sum2 : b0_7_25*b10_16_25 = b0_16_25*b7_10_25 + b0_10_25*b7_16_25 := by
    dsimp only [b0_7_25,b0_10_25,b0_16_25,b7_10_25,b7_16_25,b10_16_25,det];ring
  have r2 := log_product_lt hb0_16_25 hb7_10_25 hb0_7_25 hb10_16_25
    (show b0_16_25*b7_10_25 < b0_7_25*b10_16_25 by rw [sum2];exact lt_add_of_pos_right _ (mul_pos hb0_10_25 hb7_16_25))
  have sum3 : b0_16_26*b10_11_26 = b0_11_26*b10_16_26 + b0_10_26*b11_16_26 := by
    dsimp only [b0_10_26,b0_11_26,b0_16_26,b10_11_26,b10_16_26,b11_16_26,det];ring
  have r3 := log_product_lt hb0_11_26 hb10_16_26 hb0_16_26 hb10_11_26
    (show b0_11_26*b10_16_26 < b0_16_26*b10_11_26 by rw [sum3];exact lt_add_of_pos_right _ (mul_pos hb0_10_26 hb11_16_26))
  have sum4 : b0_11_26*b7_12_26 = b0_7_26*b11_12_26 + b0_12_26*b7_11_26 := by
    dsimp only [b0_7_26,b0_11_26,b0_12_26,b7_11_26,b7_12_26,b11_12_26,det];ring
  have r4 := log_product_lt hb0_7_26 hb11_12_26 hb0_11_26 hb7_12_26
    (show b0_7_26*b11_12_26 < b0_11_26*b7_12_26 by rw [sum4];exact lt_add_of_pos_right _ (mul_pos hb0_12_26 hb7_11_26))
  have sum5 : b8_16_26*b7_8_25 = b8_16_25*b7_8_26 + b7_8_16*b8_25_26 := by
    dsimp only [b7_8_16,b7_8_25,b7_8_26,b8_16_25,b8_16_26,b8_25_26,det];ring
  have r5 := log_product_lt hb8_16_25 hb7_8_26 hb8_16_26 hb7_8_25
    (show b8_16_25*b7_8_26 < b8_16_26*b7_8_25 by rw [sum5];exact lt_add_of_pos_right _ (mul_pos hb7_8_16 hb8_25_26))
  have sum6 : b10_16_26*b8_16_25 = b8_16_26*b10_16_25 + b16_25_26*b8_10_16 := by
    dsimp only [b8_10_16,b8_16_25,b8_16_26,b10_16_25,b10_16_26,b16_25_26,det];ring
  have r6 := log_product_lt hb8_16_26 hb10_16_25 hb10_16_26 hb8_16_25
    (show b8_16_26*b10_16_25 < b10_16_26*b8_16_25 by rw [sum6];exact lt_add_of_pos_right _ (mul_pos hb16_25_26 hb8_10_16))
  have sum7 : b7_8_26*b7_12_25 = b7_12_26*b7_8_25 + b7_25_26*b7_8_12 := by
    dsimp only [b7_8_12,b7_8_25,b7_8_26,b7_12_25,b7_12_26,b7_25_26,det];ring
  have r7 := log_product_lt hb7_12_26 hb7_8_25 hb7_8_26 hb7_12_25
    (show b7_12_26*b7_8_25 < b7_8_26*b7_12_25 by rw [sum7];exact lt_add_of_pos_right _ (mul_pos hb7_25_26 hb7_8_12))
  have sum8 : b7_10_11*b11_12_26 = b7_11_12*b10_11_26 + b7_11_26*b10_11_12 := by
    dsimp only [b7_10_11,b7_11_12,b7_11_26,b10_11_12,b10_11_26,b11_12_26,det];ring
  have r8 := log_product_lt hb7_11_12 hb10_11_26 hb7_10_11 hb11_12_26
    (show b7_11_12*b10_11_26 < b7_10_11*b11_12_26 by rw [sum8];exact lt_add_of_pos_right _ (mul_pos hb7_11_26 hb10_11_12))
  have sum9 : b7_11_12*b7_10_25 = b7_12_25*b7_10_11 + b7_10_12*b7_11_25 := by
    dsimp only [b7_10_11,b7_10_12,b7_10_25,b7_11_12,b7_11_25,b7_12_25,det];ring
  have r9 := log_product_lt hb7_12_25 hb7_10_11 hb7_11_12 hb7_10_25
    (show b7_12_25*b7_10_11 < b7_11_12*b7_10_25 by rw [sum9];exact lt_add_of_pos_right _ (mul_pos hb7_10_12 hb7_11_25))
  linarith only [r1,r2,r3,r4,r5,r6,r7,r8,r9]

#print axioms no_realization
end E107HullBracketObstruction
