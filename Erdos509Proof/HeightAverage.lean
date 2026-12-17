module

public import Erdos509Proof.Kernel

@[expose] public section


/-!
A uniform estimate for the integrated regularized potential. All exchanges
of the horizontal and vertical integrals are on genuine product measures.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
variable {a b r : ℝ}

lemma logAt_sub (t x y : ℝ) : logAt (t-x) y = logAt y (x-t) := by
  rw [logAt, logAt, add_comm, sub_sq_comm]

lemma logAt_quad (d y : ℝ) : logAt d y ≤ d^2 + y^2 := by
  have h := add_nonneg (sq_nonneg d) (sq_nonneg y)
  unfold logAt
  linarith only [Real.log_le_self h, h]

lemma logAt_strip (a b r t : ℝ) :
    Integrable (fun z : ℝ × ℝ => logAt (t-z.1) z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 r))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 r)
  have hi : Integrable (fun x : ℝ => (t-x)^2) μ :=
    ((continuous_const.sub continuous_id).pow 2).integrableOn_Ioc
  have hj : Integrable (fun y : ℝ => y^2) ν := (continuous_id.pow 2).integrableOn_Ioc
  have hk : Integrable Real.log ν := (intervalIntegral.intervalIntegrable_log' (a := 0)
    (b := r)).1
  have he : ∀ᵐ z ∂μ.prod ν, z.2 ∈ Ioc 0 r :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine ((hi.comp_fst ν).add ((hj.add hk.abs).comp_snd μ)).mono' ?_ ?_
  · exact ((((continuous_const.sub continuous_fst).pow 2).add
      (continuous_snd.pow 2)).measurable.log.div_const _).aestronglyMeasurable
  · filter_upwards [he] with z hz
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hl := logAt_le hz.1.ne' (t-z.1)
    have hu := logAt_quad (t-z.1) z.2
    rw [abs_le]
    constructor
    · linarith only [hl, neg_le_abs (Real.log z.2), sq_nonneg (t-z.1), sq_nonneg z.2]
    · linarith only [hu, abs_nonneg (Real.log z.2)]

lemma intHeight_swap (hab : a ≤ b) (hr : 0 ≤ r) (t : ℝ) :
    Integrable (fun y => intLog a b y t) (volume.restrict (Ioc 0 r)) ∧
    (∫ x in Ioc a b, height r (t-x)) = ∫ y in Ioc 0 r, intLog a b y t := by
  have hg (y : ℝ) : intLog a b y t = ∫ x in Ioc a b, logAt (t-x) y := by
    simp only [intLog, logAt_sub, intervalIntegral.integral_of_le hab]
  simp_rw [hg, height, intervalIntegral.integral_of_le hr]
  exact ⟨(logAt_strip a b r t).integral_prod_right,
    integral_integral_swap (f := fun x y => logAt (t-x) y) (logAt_strip a b r t)⟩

theorem intHeight_error (hab : a ≤ b) (hr : 0 ≤ r) (t : ℝ) :
    0 ≤ (∫ x in Ioc a b, height r (t-x)) - r * intLog a b 0 t ∧
    (∫ x in Ioc a b, height r (t-x)) - r * intLog a b 0 t ≤ Real.pi * r^2 / 2 := by
  obtain ⟨hi,he⟩ := intHeight_swap hab hr t
  have hk : r * intLog a b 0 t = ∫ _ in Ioc 0 r, intLog a b 0 t := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hr, smul_eq_mul, sub_zero]
  rw [he, hk, ← integral_sub hi (integrable_const _)]
  have hu : Real.pi * r^2 / 2 = ∫ y in Ioc 0 r, Real.pi * y := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hr, integral_id]
    ring
  rw [hu]
  have hp : IntegrableOn (fun y : ℝ => Real.pi * y) (Ioc 0 r) :=
    (continuous_const.mul continuous_id).integrableOn_Ioc
  constructor
  · exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ hy => (intLog_error hab hy.1.le t).1))
  · exact integral_mono_ae (hi.sub (integrable_const _)) hp ((ae_restrict_mem
      measurableSet_Ioc).mono (fun _ hy => (intLog_error hab hy.1.le t).2))

#print axioms intHeight_error
end
end CoveringObstacle.Exact
