module

public import Erdos509Proof.EHighDiff

@[expose] public section


/-! Uniform estimates at large height. The extra scalar ODE for the
coefficient of x leaves a single square and an error proportional to
the square of the horizontal derivative of the level. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

variable {z : Point} {a : ℝ}

lemma q_decay {t : ℝ} (ht : 0 < t) : q t ≤ Real.exp (-t) :=
  Real.exp_le_exp.mpr (by linarith)

lemma rate_large {t : ℝ} (ht : 0 < t) : 1 ≤ rate t := by
  have hp := q_strict t
  rw [rate, le_div_iff₀ (by positivity)]
  linarith [(q_decay ht).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))]

lemma short_slope (ha : |a| ≤ 1) (hz : physical z) :
    |slope a z.2 * z.1| ≤ 2*Real.exp (-z.2) := by
  refine (slope_bound a hz).trans ?_
  have he := Real.exp_pos (-z.2)
  nlinarith only [he, mul_le_mul_of_nonneg_right ha he.le]

lemma kern_lower (ha : |a| ≤ 1) (hz : physical z) :
    1-2*Real.exp (-z.2) ≤ kernel a z := by
  rw [kern_affine]
  linarith only [(abs_le.mp (short_slope ha hz)).2,
    mul_nonneg (sq_nonneg a) (q_strict z.2).le]

lemma kern_upper (ha : |a| ≤ 1) (hz : physical z) :
    kernel a z ≤ 1+3*Real.exp (-z.2) := by
  have he : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [kern_affine]
  linarith only [(abs_le.mp (short_slope ha hz)).1,
    mul_le_mul_of_nonneg_right he (q_strict z.2).le,q_decay hz.1]

lemma kern_half (ha : |a| ≤ 1) (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4) :
    1/2 ≤ kernel a z := by linarith only [kern_lower ha hz,hd]

lemma kern_log (ha : |a| ≤ 1) (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4) :
    |Real.log (kernel a z)| ≤ 4*Real.exp (-z.2) := by
  have hk := kern_positive ha hz
  have hm := kern_half ha hz hd
  have he := Real.exp_pos (-z.2)
  apply abs_le.mpr
  constructor
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hk)
    rw [Real.log_inv] at hi
    have hh : (kernel a z)⁻¹ ≤ 1 + 4*Real.exp (-z.2) := by
      rw [inv_le_iff_one_le_mul₀ hk]
      linarith only [kern_lower ha hz,mul_le_mul_of_nonneg_left hm he.le]
    linarith only [hi,hh]
  · linarith only [Real.log_le_sub_one_of_pos hk, kern_upper ha hz, he]

/-- After subtracting the common drift, the error has the good sign except
for a term uniformly controlled by the product of the height decay and
the horizontal-derivative square. -/
lemma vert_error (ha : |a| ≤ 1) (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4) :
    vert2 a z / kernel a z - 2*rate z.2*Dy (neglog a) z ≤
      2*rate z.2*(4*Real.exp (-z.2)) := by
  have hc := rate_large hz.1
  have hp : 0 ≤ 2*rate z.2 := by linarith
  have hn : 4*(1-rate z.2)*a^2*q z.2 ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (q_strict _).le
  have he := Real.exp_pos (-z.2)
  have hh : slope a z.2 * z.1 ≤ 4*Real.exp (-z.2)*kernel a z := by
    linarith only [(abs_le.mp (short_slope ha hz)).2,
      mul_le_mul_of_nonneg_left (kern_half ha hz hd) he.le]
  rw [neglog_y (abs_le.mp ha) (mem_zone hz), mul_neg, sub_neg_eq_add, ← mul_div_assoc,
    ← add_div, div_le_iff₀ (kern_positive ha hz), vertical_cancel]
  linarith only [hn,mul_le_mul_of_nonneg_left hh hp]

/-- The horizontal and vertical derivatives here are those of one summand.
X and R will be the derivatives of the entire tilted mixture. -/
lemma tangent_point (ha : |a| ≤ 1) (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4)
    (X R : ℝ) :
    0 ≤ Dx (Dx (neglog a)) z * R^2 -
      Dy (Dx (neglog a)) z * (2*X*R) + Dy (Dy (neglog a)) z * X^2 -
      Dx (neglog a) z * (2*rate z.2*X*R) +
      Dy (neglog a) z * (2*rate z.2*X^2) +
      (2*rate z.2*(4*Real.exp (-z.2))) * X^2 := by
  have hw := mem_zone hz
  have ht : a ∈ segment := abs_le.mp ha
  rw [neglog_xx ht hw, ← neglog_x ht hw, neglog_xy ht hw, neglog_yy ht hw]
  linarith only [sq_nonneg (R * Dx (neglog a) z - X * Dy (neglog a) z),
    mul_le_mul_of_nonneg_right (vert_error ha hz hd) (sq_nonneg X)]

#print axioms kern_log
#print axioms tangent_point
end LocalComparison.Smooth.Ellipse
end
