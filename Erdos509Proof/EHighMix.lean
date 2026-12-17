module

public import Erdos509Proof.EHighEstimate

@[expose] public section


/-! Integration of the curvature certificate. No division by an individual
horizontal derivative or by the exterior mass is needed. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

private lemma integrate_six (σ : Measure ℝ) [IsFiniteMeasure σ]
    {f g h p r : ℝ → ℝ} (hf : Integrable f σ) (hg : Integrable g σ)
    (hh : Integrable h σ) (hp : Integrable p σ) (hr : Integrable r σ)
    (F G H P R C : ℝ)
    (ha : ∀ᵐ a ∂σ, 0 ≤ f a*F - g a*G + h a*H - p a*P + r a*R + C) :
    0 ≤ (∫ a, f a ∂σ)*F - (∫ a, g a ∂σ)*G + (∫ a, h a ∂σ)*H -
        (∫ a, p a ∂σ)*P + (∫ a, r a ∂σ)*R + σ.real univ * C := by
  have h1 := (hf.mul_const F).sub' (hg.mul_const G)
  have h2 : Integrable (fun a => f a*F - g a*G + h a*H) σ := h1.add (hh.mul_const H)
  have h3 := h2.sub' (hp.mul_const P)
  have h4 : Integrable (fun a => f a*F - g a*G + h a*H - p a*P + r a*R) σ := h3.add (hr.mul_const R)
  have hi : 0 ≤ ∫ a, f a*F - g a*G + h a*H - p a*P + r a*R + C ∂σ :=
    integral_nonneg_of_ae ha
  rw [integral_add h4 (integrable_const _), integral_add h3 (hr.mul_const R),
    integral_sub h2 (hp.mul_const P), integral_add h1 (hh.mul_const H),
    integral_sub (hf.mul_const F) (hg.mul_const G)] at hi
  simpa only [integral_const, smul_eq_mul, integral_mul_const] using hi

variable {m ρ : ℝ} (σ : Measure ℝ) [IsFiniteMeasure σ] (hs : ∀ᵐ a ∂σ, |a| ≤ 1)
    {z : Point}
include hs

lemma tangent_mix (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4) (X R : ℝ) :
    0 ≤ Dx (Dx (level m σ)) z * R^2 -
      Dy (Dx (level m σ)) z * (2*X*R) + Dy (Dy (level m σ)) z * X^2 -
      Dx (level m σ) z * (2*rate z.2*X*R) +
      (Dy (level m σ) z - m) * (2*rate z.2*X^2) +
      σ.real univ * ((2*rate z.2*(4*Real.exp (-z.2))) * X^2) := by
  have hw := mem_zone hz
  have hx := family_neglog.partial_x open_zone
  have hy := family_neglog.partial_y open_zone
  have ht := supported hs
  rw [level_xx σ hs hw, level_xy σ hs hw, level_yy σ hs hw, level_x σ hs hw, level_y σ hs hw,
    add_sub_cancel_left]
  exact integrate_six σ
    ((hx.partial_x open_zone).integrable isCompact_Icc measurable_id ht hw)
    ((hx.partial_y open_zone).integrable isCompact_Icc measurable_id ht hw)
    ((hy.partial_y open_zone).integrable isCompact_Icc measurable_id ht hw)
    (hx.integrable isCompact_Icc measurable_id ht hw)
    (hy.integrable isCompact_Icc measurable_id ht hw)
    (R^2) (2*X*R) (X^2) (2*rate z.2*X*R) (2*rate z.2*X^2)
    ((2*rate z.2*(4*Real.exp (-z.2))) * X^2) (hs.mono (fun _ ha => tangent_point ha hz hd X R))

lemma tangent_nonneg (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4)
    (hc : 4*Real.exp (-z.2)*σ.real univ ≤ (1-ρ)*m) :
    0 ≤ tangential (level m σ) (ρ*m) z := by
  have hr := rate_large hz.1
  have ht := tangent_mix (m := m) σ hs hz hd (Dx (level m σ) z) (Dy (level m σ) z - ρ*m)
  have hp : 0 ≤ 2*rate z.2*(Dx (level m σ) z)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold tangential
  linarith only [ht, mul_le_mul_of_nonneg_left hc hp]

lemma level_error (hm : 0 < m) (hz : physical z) (hd : Real.exp (-z.2) ≤ 1/4)
    {ε : ℝ} (he : 4*Real.exp (-z.2)*σ.real univ ≤ ε*m) :
    |level m σ z / m + Real.log 2 - z.2| ≤ ε := by
  have hi : ‖∫ a, Real.log (kernel a z) ∂σ‖ ≤ 4*Real.exp (-z.2)*σ.real univ :=
    norm_integral_le_of_norm_le_const (hs.mono (fun a ha =>
      by simpa only [Real.norm_eq_abs] using kern_log ha hz hd))
  have ht : level m σ z / m + Real.log 2 - z.2 =
      -(∫ a, Real.log (kernel a z) ∂σ)/m := by
    unfold level
    field_simp
    ring
  rw [ht, abs_div, abs_neg, abs_of_pos hm, div_le_iff₀ hm]
  rw [Real.norm_eq_abs] at hi
  exact hi.trans he

#print axioms tangent_nonneg
#print axioms level_error
end LocalComparison.Smooth.Ellipse
end
