module

public import Erdos509Proof.MixedAverage

@[expose] public section


/-!
Right averages suffice to recover the true logarithmic field at every point.
The lower estimate survives even when the averaging interval straddles the pole.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {d e h x t : ℝ}

def rightLog (x h t : ℝ) := intLog x (x+h) 0 t / h

lemma rightLog_continuous (x h : ℝ) : Continuous (rightLog x h) :=
  (intLog_continuous x (x+h)).div_const _

lemma rightLog_formula (x h t : ℝ) :
    rightLog x h t = (((x-t+h) * Real.log (x-t+h) - (x-t+h)) -
      ((x-t) * Real.log (x-t) - (x-t))) / h := by
  rw [rightLog, intLog_eq, height_zero_right, height_zero_right, sub_add_eq_add_sub]

lemma rightLog_diagonal (x : ℝ) (hh : 0 < h) : rightLog x h x = Real.log h - 1 := by
  rw [rightLog_formula, sub_self, zero_add]
  field_simp
  ring

lemma rightLog_lim (hne : x ≠ t) :
    Tendsto (fun h => rightLog x h t) (𝓝[>] 0) (𝓝 (Real.log (t-x))) := by
  have ha := (Real.hasDerivAt_mul_log (sub_ne_zero.mpr hne)).sub (hasDerivAt_id' (x-t))
  rw [add_sub_cancel_right] at ha
  have hd : Real.log (t-x) = Real.log (x-t) := by rw [← neg_sub, Real.log_neg_eq_log]
  rw [hd]
  simpa only [smul_eq_mul, Pi.sub_apply, ← div_eq_inv_mul, ← rightLog_formula] using
    ha.tendsto_slope_zero_right

lemma rightLog_upper (hh : 0 < h) (hu : h ≤ 1) (x t : ℝ) :
    rightLog x h t ≤ |x-t| + 1 := by
  have hb : x ≤ x+h := le_add_of_nonneg_right hh.le
  have hi : IntervalIntegrable (fun y => Real.log (y-t)) volume x (x+h) := by
    simpa only [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := x-t) (b := x+h-t)).comp_sub_right t
  have hk (y : ℝ) (hy : y ∈ Icc x (x+h)) : Real.log (y-t) ≤ |x-t| + 1 := by
    rw [← Real.log_abs]
    refine (Real.log_le_self (abs_nonneg _)).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith only [hy.1, neg_le_abs (x-t)]
    · linarith only [hy.2, hu, le_abs_self (x-t)]
  have he := intervalIntegral.integral_mono_on hb hi intervalIntegrable_const hk
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  rw [rightLog, intLog_zero, div_le_iff₀ hh]
  linarith only [he]

/-- For e>d the product stays bounded below even across the sign change. -/
lemma log_step (hd : d ≠ 0) (he : d < e) :
    d-e ≤ e * (Real.log e - Real.log d) := by
  rcases lt_trichotomy e 0 with hn|hz|hp
  · have hc : Real.log e ≤ Real.log d := by
      rw [← Real.log_abs e, ← Real.log_abs d, abs_of_neg hn, abs_of_neg (he.trans hn)]
      exact Real.log_le_log (neg_pos.mpr hn) (neg_le_neg he.le)
    exact (sub_nonpos.mpr he.le).trans (mul_nonneg_of_nonpos_of_nonpos hn.le
      (sub_nonpos.mpr hc))
  · simp only [hz, zero_mul]
    linarith
  · have hc := Real.log_le_sub_one_of_pos (div_pos (abs_pos.mpr hd) hp)
    rw [Real.log_div (abs_pos.mpr hd).ne' hp.ne', Real.log_abs] at hc
    have hn := mul_le_mul_of_nonneg_right hc hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hn
    rcases abs_cases d with ⟨heq, _⟩|⟨heq, _⟩
    · rw [heq] at hn
      linarith only [hn, he]
    · rw [heq] at hn
      linarith only [hn, hp]

lemma rightLog_lower (hh : 0 < h) (hne : x ≠ t) :
    Real.log (t-x) - 2 ≤ rightLog x h t := by
  have hstep := log_step (sub_ne_zero.mpr hne) (lt_add_of_pos_right (x-t) hh)
  have hd : Real.log (t-x) = Real.log (x-t) := by rw [← neg_sub, Real.log_neg_eq_log]
  rw [hd, rightLog_formula, le_div_iff₀ hh]
  linarith only [hstep]

#print axioms rightLog_lower
#print axioms rightLog_lim
end
end CoveringObstacle.Exact
