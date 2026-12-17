module

public import Erdos509Proof.Obstacle
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section


/-!
The real-log kernel of R1 §2.3.  The vertical increase of each half-interval
primitive is bounded by πy/2 via the one-variable mean value theorem.
The horizontal diagonal only enters through a null set for Lebesgue measure.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

variable {a b r y d : ℝ}

lemma logAt_int (d a b : ℝ) : IntervalIntegrable (logAt d) volume a b := by
  by_cases hd : d = 0
  · subst d
    rw [show logAt 0 = Real.log from funext logAt_zero]
    exact intervalIntegral.intervalIntegrable_log'
  · have hc : Continuous (logAt d) := continuous_iff_continuousAt.mpr
      (fun x => (logAt_deriv hd x).continuousAt)
    exact hc.intervalIntegrable _ _

lemma logAt_le (hd : d ≠ 0) (y : ℝ) : Real.log d ≤ logAt y d := by
  rw [← logAt_zero d]
  unfold logAt
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
  exact div_le_div_of_nonneg_right (Real.log_le_log (sq_pos_of_ne_zero hd)
    (le_add_of_nonneg_left (sq_nonneg _))) (by norm_num)

lemma height_neg_left (r d : ℝ) : height (-r) d = -height r d := by
  rw [height_closed, height_closed]
  simp only [logPrimitive, logAt, neg_sq, neg_div, Real.arctan_neg]
  ring

lemma height_zero_right (r : ℝ) : height r 0 = r * Real.log r - r := by
  simp [height_closed, logPrimitive, logAt_zero]

lemma height_slope {r : ℝ≥0} (hr : r ≠ 0) (hy : 0 < y) :
    HasDerivAt (height r) (Real.pi / 2 - Real.arctan (y / (r:ℝ))) y := by
  have h := ((((hasDerivAt_id' y).div_const 2).sub (T_deriv hr y)).const_mul
    Real.pi).sub_const (r : ℝ)
  apply (h.congr_deriv (show Real.pi * (1 / 2 - A r y) =
      Real.pi / 2 - Real.arctan (y / (r:ℝ)) by
    unfold A
    field_simp [Real.pi_ne_zero])).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with t ht
  change height r t = Real.pi * (t / 2 - T r t) - (r:ℝ)
  have he := scaledLog_height hr t
  rw [scaledLog, abs_of_pos ht] at he
  linarith only [he]

lemma height_error_pos (hr : 0 < r) (hy : 0 < y) :
    0 ≤ height r y - height r 0 ∧ height r y - height r 0 ≤ Real.pi / 2 * y := by
  let s : ℝ≥0 := ⟨r, hr.le⟩
  have hs : s ≠ 0 := NNReal.coe_ne_zero.mp hr.ne'
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (height s)
    (fun z => Real.pi/2 - Real.arctan (z / (s:ℝ))) hy
    (height_continuous hs).continuousOn (fun z hz => height_slope hs hz.1)
  rw [sub_zero, eq_div_iff hy.ne'] at he
  change (Real.pi / 2 - Real.arctan (t / r)) * y = height r y - height r 0 at he
  rw [← he]
  exact ⟨mul_nonneg (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le) hy.le,
    mul_le_mul_of_nonneg_right (sub_le_self _ (Real.arctan_nonneg.mpr
      (div_pos ht.1 hr).le)) hy.le⟩

lemma height_error (r : ℝ) (hy : 0 ≤ y) :
    |height r y - height r 0| ≤ Real.pi / 2 * y := by
  rcases hy.eq_or_lt with he|hy
  · simp [← he]
  rcases lt_trichotomy r 0 with hr|he|hr
  · have hh := height_error_pos (neg_pos.mpr hr) hy
    rw [height_neg_left, height_neg_left, neg_sub_neg] at hh
    rw [abs_sub_comm, abs_of_nonneg hh.1]
    exact hh.2
  · subst r
    simp only [height, intervalIntegral.integral_same, sub_zero, abs_zero]
    positivity
  · have hh := height_error_pos hr hy
    rw [abs_of_nonneg hh.1]
    exact hh.2

/-- Horizontal integral at height y, over an oriented interval. -/
def intLog (a b y t : ℝ) := ∫ x in a..b, logAt y (x-t)

lemma intLog_eq (a b y t : ℝ) :
    intLog a b y t = height (b-t) y - height (a-t) y := by
  rw [intLog, intervalIntegral.integral_comp_sub_right]
  exact (intervalIntegral.integral_interval_sub_left
    (logAt_int y 0 (b-t)) (logAt_int y 0 (a-t))).symm

lemma intLog_zero (a b t : ℝ) : intLog a b 0 t = ∫ x in a..b, Real.log (x-t) := by
  simp only [intLog, logAt_zero]

lemma intLog_continuous (a b : ℝ) : Continuous (intLog a b 0) := by
  have hc : Continuous (fun r : ℝ => height r 0) := by
    simp_rw [height_zero_right]
    exact Real.continuous_mul_log.sub continuous_id
  simp_rw [show intLog a b 0 = fun t => height (b-t) 0 - height (a-t) 0 from
    funext (intLog_eq a b 0)]
  exact (hc.comp (continuous_const.sub continuous_id)).sub
    (hc.comp (continuous_const.sub continuous_id))

theorem intLog_error (hab : a ≤ b) (hy : 0 ≤ y) (t : ℝ) :
    0 ≤ intLog a b y t - intLog a b 0 t ∧
    intLog a b y t - intLog a b 0 t ≤ Real.pi * y := by
  constructor
  · unfold intLog
    rw [intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_right]
    refine sub_nonneg.mpr (intervalIntegral.integral_mono_ae (sub_le_sub hab (le_refl t))
      (logAt_int ..) (logAt_int ..) ?_)
    have h : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [h] with x hx
    exact (logAt_zero x).trans_le (logAt_le hx y)
  · rw [intLog_eq, intLog_eq]
    linarith only [(abs_le.mp (height_error (b-t) hy)).2, (abs_le.mp (height_error (a-t) hy)).1]

#print axioms intLog_error
#print axioms intLog_continuous
end
end CoveringObstacle.Exact
