module

public import Erdos509Proof.Obstacle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


namespace CoveringObstacle.Exact.Arc

open Filter Topology Set MeasureTheory Real
open scoped Classical Function
noncomputable section

/-!
# Arcsine integration on a half-period

We use the unnormalised parameter measure on (0,π] and the map
θ ↦ m + r cos(2θ). The scaled parameter makes all periodic shifts below have
period π. The weighted log-sine calculation uses a primitive continuous at
both endpoints.
-/

abbrev angle : Measure ℝ := volume.restrict (Ioc (0:ℝ) π)

def wave (x : ℝ) : ℝ := cos (2*x)
def lsin (x : ℝ) : ℝ := log (sin x)

lemma wave_continuous : Continuous wave :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma wave_integrable : Integrable wave angle :=
  (wave_continuous.intervalIntegrable 0 π).1

lemma wave_periodic : Function.Periodic wave π := fun x =>
  (congrArg cos (mul_add 2 x π)).trans (cos_add_two_pi (2*x))

lemma lsin_periodic : Function.Periodic lsin π := fun x =>
  (congrArg log (sin_add_pi x)).trans (log_neg_eq_log (sin x))

lemma lsin_interval (a b : ℝ) : IntervalIntegrable lsin volume a b :=
  intervalIntegrable_log_sin

lemma lsin_shift_integrable (s : ℝ) : Integrable (fun x => lsin (x+s)) angle :=
  let hi := ((lsin_interval (0+s) (π+s)).comp_add_right s).1
  let h : Ioc (0+s-s) (π+s-s) = Ioc 0 π :=
    congrArg₂ Ioc (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
  show IntegrableOn (fun x => lsin (x+s)) (Ioc 0 π) volume from h ▸ hi

lemma angle_eq (f : ℝ → ℝ) : (∫ x, f x ∂angle) = ∫ x in 0..π, f x :=
  (intervalIntegral.integral_of_le pi_pos.le).symm

lemma angle_const (c : ℝ) : (∫ _ : ℝ, c ∂angle) = π * c :=
  (angle_eq _).trans ((intervalIntegral.integral_const c).trans
    (congrArg (· * c) (sub_zero π)))

lemma periodic_shift {f : ℝ → ℝ} (hf : Function.Periodic f π) (s : ℝ) :
    (∫ x, f (x+s) ∂angle) = ∫ x, f x ∂angle :=
  let eq₁ : (∫ x in 0+s..π+s, f x) = ∫ x in s..s+π, f x :=
    congrArg₂ (fun a b => ∫ x in a..b, f x) (zero_add s) (add_comm π s)
  let eq₂ : (∫ x in 0..0+π, f x) = ∫ x in 0..π, f x :=
    congrArg (fun b => ∫ x in 0..b, f x) (zero_add π)
  (angle_eq _).trans <| (intervalIntegral.integral_comp_add_right f s).trans <|
    eq₁.trans <| (hf.intervalIntegral_add_eq s 0).trans <| eq₂.trans (angle_eq _).symm

lemma lsin_shift_mean (s : ℝ) :
    (∫ x, lsin (x+s) ∂angle) = -log 2 * π :=
  (periodic_shift lsin_periodic s).trans ((angle_eq _).trans integral_log_sin_zero_pi)

lemma cos_sq_mean : (∫ x, cos x ^ 2 ∂angle) = π / 2 :=
  (angle_eq _).trans <| integral_cos_sq.trans <|
    show (cos π * sin π - cos 0 * sin 0 + π - 0) / 2 = π / 2 from by
      simp only [sin_pi, sin_zero, mul_zero, sub_zero, zero_add]

lemma wave_mean : (∫ x, wave x ∂angle) = 0 :=
  let hi : Integrable (fun x => cos x ^ 2) angle :=
    ((continuous_cos.pow 2).intervalIntegrable 0 π).1
  (integral_congr_ae (μ := angle) (Eventually.of_forall cos_two_mul)).trans <|
    (integral_sub (hi.const_mul 2) (integrable_const 1)).trans <|
      (congrArg₂ (· - ·)
        ((integral_const_mul _ _).trans (congrArg (2 * ·) cos_sq_mean)) (angle_const 1)).trans
          (show 2 * (π / 2) - π * 1 = 0 from by ring)

private def primitive (x : ℝ) := sin x * log (sin x) * cos x

private lemma primitive_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt primitive (wave x * lsin x + cos x ^ 2) x :=
  let h := (Real.hasDerivAt_mul_log (sin_pos_of_mem_Ioo hx).ne').comp x (hasDerivAt_sin x)
  (h.mul (hasDerivAt_cos x)).congr_deriv
    (show (log (sin x) + 1) * cos x * cos x + sin x * log (sin x) * -sin x =
        cos (2*x) * log (sin x) + cos x ^ 2 from by
      linear_combination -log (sin x) * (sin_sq_add_cos_sq x + cos_two_mul x))

lemma wave_lsin_mean : (∫ x, wave x * lsin x ∂angle) = -(π / 2) :=
  let hc : Continuous primitive :=
    (continuous_mul_log.comp continuous_sin).mul continuous_cos
  let hi := (lsin_interval 0 π).continuousOn_mul wave_continuous.continuousOn
  let hj := (continuous_cos.pow 2).intervalIntegrable (μ := volume) 0 π
  let he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hc.continuousOn
    (fun _ hx => primitive_deriv hx) (hi.add hj)
  let hz : primitive π - primitive 0 = 0 := by
    simp only [primitive, sin_pi, sin_zero, zero_mul, sub_zero]
  let h := (integral_add hi.1 hj.1).symm.trans ((angle_eq _).trans (he.trans hz))
  (eq_neg_of_add_eq_zero_left h).trans (congrArg Neg.neg cos_sq_mean)

lemma wave_lsin_shift (s : ℝ) :
    (∫ x, wave x * lsin (x+s) ∂angle) = ∫ x, wave (x-s) * lsin x ∂angle :=
  let f := fun x => wave (x-s) * lsin x
  let hf : Function.Periodic f π := fun x =>
    let hw : wave (x+π-s) = wave (x-s) :=
      (congrArg wave (add_sub_right_comm x π s)).trans (wave_periodic _)
    congrArg₂ (· * ·) hw (lsin_periodic x)
  let he (x : ℝ) : wave x * lsin (x+s) = f (x+s) :=
    congrArg (fun t => wave t * lsin (x+s)) (add_sub_cancel_right x s).symm
  (integral_congr_ae (Eventually.of_forall he)).trans (periodic_shift hf s)

lemma wave_pair (x s : ℝ) :
    wave (x-s) * lsin x + wave (x- -s) * lsin x = 2 * wave s * (wave x * lsin x) :=
  let h₁ : wave (x-s) = cos (2*x) * cos (2*s) + sin (2*x) * sin (2*s) :=
    (congrArg cos (mul_sub 2 x s)).trans (cos_sub _ _)
  let h₂ : wave (x- -s) = cos (2*x) * cos (2*s) - sin (2*x) * sin (2*s) :=
    (congrArg wave (sub_neg_eq_add _ _)).trans
      ((congrArg cos (mul_add 2 x s)).trans (cos_add _ _))
  (congrArg₂ (fun a b => a * lsin x + b * lsin x) h₁ h₂).trans
    (show _ = 2 * cos (2*s) * (cos (2*x) * lsin x) from by ring)

lemma wave_lsin_pair_mean (s : ℝ) :
    (∫ x, wave x * lsin (x+s) ∂angle) + (∫ x, wave x * lsin (x + -s) ∂angle) =
      -π * wave s :=
  let hi (s : ℝ) : Integrable (fun x => wave (x-s) * lsin x) angle :=
    ((lsin_interval 0 π).continuousOn_mul
      (wave_continuous.comp (continuous_id.sub continuous_const)).continuousOn).1
  (congrArg₂ (· + ·) (wave_lsin_shift s) (wave_lsin_shift (-s))).trans <|
    (integral_add (hi s) (hi (-s))).symm.trans <|
      (integral_congr_ae (Eventually.of_forall (fun x => wave_pair x s))).trans <|
        (integral_const_mul _ _).trans <|
          (congrArg (2 * wave s * ·) wave_lsin_mean).trans
            (show 2 * wave s * -(π / 2) = -π * wave s from by ring)

lemma wave_mul_integrable {f : ℝ → ℝ} (hi : Integrable f angle) :
    Integrable (fun x => wave x * f x) angle :=
  hi.mono (wave_continuous.aestronglyMeasurable.mul hi.1)
    (Eventually.of_forall fun _ =>
      (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
        ((Real.norm_eq_abs _).trans_le (abs_cos_le_one _))))

#print axioms wave_lsin_pair_mean

end
end CoveringObstacle.Exact.Arc
