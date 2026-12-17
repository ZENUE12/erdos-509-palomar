module

public import Erdos509Proof.EHighBase

@[expose] public section


/-! Vertical derivatives and the cancellation of the first-order term of
the tangential Hessian of the level function. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

def rate (t : ℝ) := 2/(1+q t)

def vert (a : ℝ) (z : Point) := -2*a^2*q z.2 + rate z.2 * slope a z.2 * z.1

def vert2 (a : ℝ) (z : Point) :=
  4*a^2*q z.2 + (2*rate z.2 - 2*rate z.2^2) * slope a z.2 * z.1

lemma damp_q (t : ℝ) : HasDerivAt q (-2*q t) t := by
  simpa only [q, mul_one, mul_comm (Real.exp _)] using!
    ((hasDerivAt_id' t).const_mul (-2:ℝ)).exp

lemma damp_rate (t : ℝ) : HasDerivAt rate (2*rate t - rate t^2) t := by
  have hp := q_strict t
  have h := (hasDerivAt_const t (2:ℝ)).div ((damp_q t).const_add 1)
    (by change 1 + q t ≠ 0; positivity)
  convert h using 1
  · rfl
  change 2*rate t - rate t^2 = (0*(1+q t) - 2*(-2*q t))/(1+q t)^2
  unfold rate
  field_simp
  ring

lemma damp_slope (a t : ℝ) : HasDerivAt (slope a) (-rate t * slope a t) t := by
  have hp := q_strict t
  have h := ((damp_q t).const_mul (4*a)).div ((damp_q t).const_add 1)
    (by change 1 + q t ≠ 0; positivity)
  convert h using 1
  · rfl
  change -rate t * slope a t =
    (4*a*(-2*q t)*(1+q t) - 4*a*q t*(-2*q t))/(1+q t)^2
  unfold slope rate
  field_simp
  ring

lemma kern_y (a : ℝ) (z : Point) : HasDerivAt (fun t => kernel a (z.1,t)) (vert a z) z.2 := by
  simp_rw [kern_affine]
  convert (((damp_q z.2).const_mul (a^2)).const_add 1).sub
    ((damp_slope a z.2).mul_const z.1) using 1
  unfold vert
  ring

lemma kern_yy (a : ℝ) (z : Point) :
    HasDerivAt (fun t => vert a (z.1,t)) (vert2 a z) z.2 := by
  convert ((damp_q z.2).const_mul (-2*a^2)).add
    (((damp_rate z.2).mul (damp_slope a z.2)).mul_const z.1) using 1
  · rfl
  unfold vert2
  ring

variable {a : ℝ} {z : Point}

lemma neglog_y (ha : a ∈ segment) (hz : z ∈ zone) :
    Dy (neglog a) z = -(vert a z / kernel a z) :=
  (((kern_y a z).log (hz a ha).ne').neg).deriv

lemma neglog_xy (ha : a ∈ segment) (hz : z ∈ zone) :
    Dy (Dx (neglog a)) z =
      -rate z.2 * Dx (neglog a) z + Dx (neglog a) z * Dy (neglog a) z := by
  have e : Dx (neglog a) =ᶠ[𝓝 z] (fun w => slope a w.2 / kernel a w) :=
    (eventually_mem_set.mpr (open_zone.mem_nhds hz)).mono (fun _ hw => neglog_x ha hw)
  rw [Dy_congr e, neglog_x ha hz, neglog_y ha hz]
  have hk := hz a ha
  refine ((damp_slope a z.2).div (kern_y a z) hk.ne').deriv.trans ?_
  simp only [Prod.mk.eta]
  field_simp
  ring

lemma neglog_yy (ha : a ∈ segment) (hz : z ∈ zone) :
    Dy (Dy (neglog a)) z = (Dy (neglog a) z)^2 - vert2 a z / kernel a z := by
  have e : Dy (neglog a) =ᶠ[𝓝 z] (fun w => -(vert a w / kernel a w)) :=
    (eventually_mem_set.mpr (open_zone.mem_nhds hz)).mono (fun _ hw => neglog_y ha hw)
  rw [Dy_congr e, neglog_y ha hz]
  have hk := hz a ha
  refine (((kern_yy a z).div (kern_y a z) hk.ne').neg).deriv.trans ?_
  simp only [Prod.mk.eta]
  field_simp
  ring

lemma vertical_cancel (a : ℝ) (z : Point) :
    vert2 a z + 2*rate z.2 * vert a z =
    4 * (1-rate z.2) * a^2 * q z.2 + 2 * rate z.2 * (slope a z.2 * z.1) := by
  unfold vert2 vert
  ring

variable {m : ℝ} (σ : Measure ℝ) [IsFiniteMeasure σ] (hs : ∀ᵐ a ∂σ, |a| ≤ 1)
include hs

lemma level_y (hz : z ∈ zone) :
    Dy (level m σ) z = m + ∫ a, Dy (neglog a) z ∂σ := by
  rw [as_mix]
  refine (Dy_add ((lin_smooth m).differentiable (by simp) z)
    ((family_neglog.smooth open_zone isCompact_Icc measurable_id
      (supported hs) hz).differentiableAt (by simp))).trans ?_
  rw [family_neglog.Dy_mix open_zone isCompact_Icc measurable_id (supported hs) hz]
  have h : Dy (lin m) z = m := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' z.2).sub_const (Real.log 2)).const_mul m).deriv
  rw [h]
  rfl

lemma level_xy (hz : z ∈ zone) :
    Dy (Dx (level m σ)) z = ∫ a, Dy (Dx (neglog a)) z ∂σ :=
  have e : Dx (level m σ) =ᶠ[𝓝 z] (fun w => ∫ a, Dx (neglog a) w ∂σ) :=
    (eventually_mem_set.mpr (open_zone.mem_nhds hz)).mono (fun _ hw => level_x σ hs hw)
  (Dy_congr e).trans ((family_neglog.partial_x open_zone).Dy_mix open_zone
    isCompact_Icc measurable_id (supported hs) hz)

lemma level_yy (hz : z ∈ zone) :
    Dy (Dy (level m σ)) z = ∫ a, Dy (Dy (neglog a)) z ∂σ := by
  have e : Dy (level m σ) =ᶠ[𝓝 z] (fun w => m + ∫ a, Dy (neglog a) w ∂σ) :=
    (eventually_mem_set.mpr (open_zone.mem_nhds hz)).mono (fun _ hw => level_y σ hs hw)
  have g := family_neglog.partial_y open_zone
  refine (Dy_congr e).trans ((Dy_add (differentiableAt_const m)
    ((g.smooth open_zone isCompact_Icc measurable_id (supported hs) hz).differentiableAt
      (by simp))).trans ?_)
  rw [g.Dy_mix open_zone isCompact_Icc measurable_id (supported hs) hz]
  simp [Dy]

#print axioms neglog_yy
#print axioms level_yy
#print axioms level_xy
end LocalComparison.Smooth.Ellipse
end
