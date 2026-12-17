module

public import Erdos509Proof.Comparison

@[expose] public section


/-!
R1 §3.1. Absolute integrability of the genuine logarithmic source kernels on
each vertical strip. We estimate the signed integral from below using the
proved symmetric truncation error and combine this with a uniform pointwise
upper bound. This also works for atomic vertical coordinates.
-/

open Filter Set MeasureTheory CenteredExclusion
open scoped Topology
noncomputable section

namespace LocalComparison
namespace Strip

variable {d w A R y : ℝ}

def ceiling (A R : ℝ) : ℝ := A^2 + (R + A)^2

lemma ceiling_nonneg (A R : ℝ) : 0 ≤ ceiling A R :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma square_bound (hd : |d| ≤ A) (hw : |w| ≤ A) (hy : y ∈ center 0 R) :
    d^2 + (y-w)^2 ≤ ceiling A R :=
  have hy' : |y| ≤ R := (congrArg abs (sub_zero y)).symm.trans_le (center_iff.mp hy)
  add_le_add (sq_le_sq.mpr (hd.trans (le_abs_self A))) (sq_le_sq.mpr
    ((abs_sub y w).trans ((add_le_add hy' hw).trans (le_abs_self _))))

lemma norm_bound (hne : d ≠ 0) (hd : |d| ≤ A) (hw : |w| ≤ A) (hy : y ∈ center 0 R) :
    ‖logKernel d w y‖ ≤ 2 * ceiling A R - logKernel d w y :=
  have hk := Real.log_le_sub_one_of_pos (kernel_positive_arg hne w y)
  show |Real.log (d^2 + (y-w)^2) / 2| ≤ 2 * ceiling A R - Real.log (d^2 + (y-w)^2) / 2 from
    abs_le.mpr (by constructor <;> linarith only [hk, square_bound hd hw hy, ceiling_nonneg A R])


def envelope (A R : ℝ) : ℝ :=
  volume.real (center 0 R) * (2 * ceiling A R) + 8 * (A^2/R) - reference R

lemma uniform_norm_integral (hne : d ≠ 0) (hd : |d| ≤ A) (hw : |w| ≤ A)
    (hR : 0 < R) (hAR : 2*A ≤ R) :
    ‖∫ y in center 0 R, ‖logKernel d w y‖‖ ≤ envelope A R :=
  have hk : IntegrableOn (logKernel d w) (center 0 R) :=
    (kernel_continuous hne w).integrableOn_Icc
  have hc : IntegrableOn (fun _ => 2 * ceiling A R) (center 0 R) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hm := integral_mono_ae hk.norm (hc.sub hk)
    ((ae_restrict_mem (show MeasurableSet (center 0 R) from measurableSet_Icc)).mono
      (fun _ hy => norm_bound hne hd hw hy))
  have he : (∫ y in center 0 R, ‖logKernel d w y‖) ≤
      volume.real (center 0 R) * (2 * ceiling A R) - ∫ y in center 0 R, logKernel d w y :=
    hm.trans_eq ((integral_sub hc hk).trans
      (congrArg (fun z => z - ∫ y in center 0 R, logKernel d w y) (setIntegral_const _)))
  have hs := (abs_le.mp (source_error hne hR hAR hd hw)).1
  have ht : 0 ≤ total d := mul_nonneg Real.pi_pos.le (abs_nonneg d)
  (abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))).trans_le
    (show (∫ y in center 0 R, ‖logKernel d w y‖) ≤
      volume.real (center 0 R) * (2 * ceiling A R) + 8 * (A^2/R) - reference R from
      by linarith only [he, hs, ht])


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

lemma strip_large {d w : α → ℝ}
    (hmd : Measurable d) (hmw : Measurable w)
    (hd : ∀ᵐ t ∂μ, d t ≠ 0)
    (hb : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A)
    (hR : 0 < R) (hAR : 2*A ≤ R) :
    stripOK μ d w (center 0 R) :=
  have hm : Measurable (fun z : α × ℝ => logKernel (d z.1) (w z.1) z.2) :=
    (((hmd.comp measurable_fst).pow_const 2).add
      ((measurable_snd.sub (hmw.comp measurable_fst)).pow_const 2)).log.div_const 2
  have h1 : ∀ᵐ t ∂μ, IntegrableOn (logKernel (d t) (w t)) (center 0 R) :=
    hd.mono (fun t h => (kernel_continuous h (w t)).integrableOn_Icc)
  have h2 : StronglyMeasurable (fun t => ∫ y in center 0 R, ‖logKernel (d t) (w t) y‖) :=
    hm.norm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (center 0 R))
  have h3 : Integrable (fun t => ∫ y in center 0 R, ‖logKernel (d t) (w t) y‖) μ :=
    Integrable.of_bound h2.aestronglyMeasurable (envelope A R)
      ((hd.and hb).mono (fun _ h => uniform_norm_integral h.1 h.2.1 h.2.2 hR hAR))
  (integrable_prod_iff (μ := μ) (ν := volume.restrict (center 0 R))
    hm.aestronglyMeasurable).mpr ⟨h1, h3⟩


/-- A bounded strip can have zero length or arbitrary sign of the radius. -/
theorem strip_all {d w : α → ℝ}
    (hmd : Measurable d) (hmw : Measurable w)
    (hd : ∀ᵐ t ∂μ, d t ≠ 0)
    (hb : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A) (R : ℝ) :
    stripOK μ d w (center 0 R) :=
  let L := max (max 1 (2*A)) R
  have hl : 0 < L :=
    zero_lt_one.trans_le ((le_max_left 1 (2*A)).trans (le_max_left _ _))
  have ha : 2*A ≤ L := (le_max_right 1 (2*A)).trans (le_max_left _ _)
  have hs : center 0 R ⊆ center 0 L :=
    fun _ hy => center_iff.mpr ((center_iff.mp hy).trans (le_max_right _ _))
  (strip_large hmd hmw hd hb hl ha).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_mono_set _ hs))

#print axioms strip_all

end Strip
end LocalComparison

end

