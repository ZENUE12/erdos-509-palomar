module

public import Erdos509Proof.ColConcave
public import Erdos509Proof.ColData

@[expose] public section


/-!
Comparison on exterior columns, and strict vertical monotonicity of the real potential.
-/

open Filter Set MeasureTheory CenteredExclusion
open scoped Topology
noncomputable section

namespace LocalComparison
namespace Kernel

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma strict_integral {f g : α → ℝ} (hm : 0 < μ.real univ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ t ∂μ, f t < g t) : (∫ t, f t ∂μ) < ∫ t, g t ∂μ :=
  have hi : Integrable (fun t => g t - f t) μ := hg.sub hf
  have ha : univ ≤ᵐ[μ] Function.support (fun t => g t - f t) :=
    h.mono (fun _ ht _ => (sub_pos.mpr ht).ne')
  have hs := (ENNReal.toReal_pos_iff.mp hm).1.trans_le (measure_mono_ae ha)
  have hn : 0 ≤ᵐ[μ] (fun t => g t - f t) := h.mono (fun _ ht => sub_nonneg.mpr ht.le)
  sub_pos.mp (((integral_pos_iff_support_of_nonneg_ae hn hi).mpr hs).trans_eq
    (integral_sub hg hf))

lemma axis (d : ℝ) : logKernel d 0 0 = Real.log d :=
  by simp only [logKernel, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, FarField.log_sq, mul_div_cancel_left₀]

lemma projected {d : ℝ} (hd : d ≠ 0) (w y : ℝ) : Real.log d ≤ logKernel d w y :=
  (axis d).symm.trans_le (div_le_div_of_nonneg_right
    (Real.log_le_log (kernel_positive_arg hd 0 0)
      (add_le_add_right (by simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sq_nonneg]) _)) zero_le_two)


lemma strict_height {d : ℝ} (hd : d ≠ 0) {y y' : ℝ} (hy : 0 ≤ y) (hy' : y < y') :
    logKernel d 0 y < logKernel d 0 y' :=
  have h1 : y^2 < (y')^2 := (sq_lt_sq₀ hy (hy.trans hy'.le)).mpr hy'
  have h2 : (y-0)^2 < (y'-0)^2 := by simpa only [sub_zero] using h1
  div_lt_div_of_pos_right
    (Real.log_lt_log (kernel_positive_arg hd 0 y) (add_lt_add_right h2 _)) zero_lt_two

lemma ceiling_bound {d w A : ℝ} (hd : d ≠ 0) (hD : |d| ≤ A) (hw : |w| ≤ A)
    (y : ℝ) : logKernel d w y ≤ Strip.ceiling A |y| :=
  have hy : y ∈ center 0 |y| := center_iff.mpr (congrArg abs (sub_zero y)).le
  have hb := (le_abs_self _).trans (Strip.norm_bound hd hD hw hy)
  by linarith only [hb]


variable [IsFiniteMeasure μ] {d w : α → ℝ} {A : ℝ}

theorem integrable_of_axis (hmd : Measurable d) (hmw : Measurable w)
    (hd : ∀ᵐ t ∂μ, d t ≠ 0)
    (hb : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A)
    (ha : Integrable (fun t => Real.log (d t)) μ) (y : ℝ) :
    Integrable (fun t => logKernel (d t) (w t) y) μ :=
  have hm : Measurable (fun t => logKernel (d t) (w t) y) :=
    ((hmd.pow_const 2).add ((measurable_const.sub hmw).pow_const 2)).log.div_const 2
  have hi := ha.abs.add (integrable_const (μ := μ) ‖Strip.ceiling A |y|‖)
  hi.mono' hm.aestronglyMeasurable ((hd.and hb).mono (fun t h =>
    (abs_le_max_abs_abs (projected h.1 (w t) y) (ceiling_bound h.1 h.2.1 h.2.2 y)).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))))

theorem integrable_log {δ : ℝ} (hδ : 0 < δ) (hmd : Measurable d)
    (hb : ∀ᵐ t ∂μ, δ ≤ |d t| ∧ |d t| ≤ A) :
    Integrable (fun t => Real.log (d t)) μ :=
  Integrable.of_bound hmd.log.aestronglyMeasurable (max |Real.log δ| |Real.log A|)
    (hb.mono (fun t h =>
      (congrArg abs (Real.log_abs (d t))).ge.trans
        (abs_le_max_abs_abs (Real.log_le_log hδ h.1)
          (Real.log_le_log (hδ.trans_le h.1) h.2))))

end Kernel


namespace Sources

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

theorem v_axis (x : ℝ) : p.v x 0 = ∫ t, Real.log (p.e x t) ∂ν :=
  integral_congr_ae (Eventually.of_forall (fun t => Kernel.axis (p.e x t)))

theorem ext_axis_integrable [IsFiniteMeasure μ] {x : ℝ} (hx : 1 < |x|) :
    Integrable (fun t => Real.log (p.d x t)) μ :=
  Kernel.integrable_log (A := p.A x) (sub_pos.mpr hx) (p.hmd x)
    ((p.bx.and (p.bd x)).mono (fun _ h => ⟨Exterior.offset_bound x h.1, h.2.1⟩))

/-- The exterior graph constraint on the planar potential, with no
regularity assumption on the real source beyond the original Sources. -/
theorem exterior_lower [IsFiniteMeasure μ] {x : ℝ} (hx : 1 < |x|) (y : ℝ) :
    p.v x 0 ≤ p.u x y :=
  have hi := p.ext_axis_integrable hx
  have hk := Kernel.integrable_of_axis (p.hmd x) p.mw (p.hd x) (p.bd x) hi y
  (p.v_axis x).trans_le ((p.projected_exterior hx).trans
    (integral_mono_ae hi hk ((p.hd x).mono (fun _ h => Kernel.projected h _ _))))

theorem e_bound (x : ℝ) :
    ∀ᵐ t ∂ν, |p.e x t| ≤ p.A x ∧ |(0:ℝ)| ≤ p.A x :=
  (p.be x).mono (fun _ h => ⟨h, abs_zero.trans_le (p.hA x)⟩)

variable [IsFiniteMeasure ν]

theorem v_integrable (h : p.Model) (x y : ℝ) :
    Integrable (fun t => logKernel (p.e x t) 0 y) ν :=
  Kernel.integrable_of_axis (p.hme x) measurable_const (p.he x) (p.e_bound x) (h.hT x) y

theorem v_strict (h : p.Model) (hm : 0 < μ.real univ) (x : ℝ) :
    StrictMonoOn (p.v x) (Ici 0) :=
  fun y hy t _ hyt => Kernel.strict_integral (hm.trans_eq p.mass)
    (p.v_integrable h x y) (p.v_integrable h x t)
    ((p.he x).mono (fun _ he => Kernel.strict_height he hy hyt))


theorem v_min (h : p.Model) (x y : ℝ) : p.v x 0 ≤ p.v x y :=
  (p.v_axis x).trans_le
    (integral_mono_ae (h.hT x) (p.v_integrable h x y)
      ((p.he x).mono (fun _ he => Kernel.projected he _ _)))

omit [IsFiniteMeasure ν] in
theorem v_abs (x y : ℝ) : p.v x |y| = p.v x y :=
  (abs_choice y).elim (fun h => congrArg (p.v x) h)
    (fun h => (congrArg (p.v x) h).trans (p.v_even x y))

theorem v_column_continuous (h : p.Model) (x : ℝ) : Continuous (p.v x) :=
  continuous_iff_continuousAt.mpr (fun y =>
    let R := |y|+1
    let b := fun t => |Real.log (p.e x t)| + |logKernel (p.e x t) 0 R|
    let K := fun s t => logKernel (p.e x t) 0 s
    have hi : Integrable b ν := (h.hT x).abs.add (p.v_integrable h x R).abs
    have hy : ∀ᶠ s in 𝓝 y, |s| < R :=
      continuousAt_id.abs.eventually_lt continuousAt_const (lt_add_one |y|)
    have hb : ∀ᶠ s in 𝓝 y, ∀ᵐ t ∂ν, ‖K s t‖ ≤ b t :=
      hy.mono (fun s hs => (p.he x).mono (fun t ht =>
        have hu : K s t ≤ K R t :=
          have hs' : (s-0)^2 ≤ (R-0)^2 := sq_le_sq.mpr
            ((congrArg abs (sub_zero s)).trans_le (hs.le.trans
              ((le_abs_self R).trans_eq (congrArg abs (sub_zero R)).symm)))
          div_le_div_of_nonneg_right (Real.log_le_log (kernel_positive_arg ht 0 s)
            (add_le_add_right hs' _)) zero_le_two
        (abs_le_max_abs_abs (Kernel.projected ht 0 s) hu).trans
          (max_le (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _)))))
    continuousAt_of_dominated (F := K)
      (Eventually.of_forall (fun s => (p.v_integrable h x s).1)) hb hi
      ((p.he x).mono (fun _ ht => (kernel_continuous ht 0).continuousAt)))


theorem v_level (h : p.Model) (hm : 0 < μ.real univ) {x s : ℝ} (hs : p.v x 0 ≤ s) :
    ∃! y : ℝ, 0 ≤ y ∧ p.v x y = s :=
  (p.bounded_sublevels_v hm x s).elim (fun R hR =>
    let Y := |R|+1
    have hp : 0 ≤ Y := add_nonneg (abs_nonneg _) zero_le_one
    have hY : s ≤ p.v x Y :=
      le_of_not_gt (fun hlt =>
        have hb := center_iff.mp (hR hlt)
        have hc : Y ≤ R := ((sub_zero Y).symm.trans_le (le_abs_self _)).trans hb
        (not_le_of_gt ((le_abs_self R).trans_lt (lt_add_one |R|))) hc)
    (intermediate_value_Icc hp (p.v_column_continuous h x).continuousOn
        (show s ∈ Icc (p.v x 0) (p.v x Y) from ⟨hs,hY⟩)).elim (fun y hy =>
      ⟨y, ⟨hy.1.1, hy.2⟩, fun _ ht =>
        (p.v_strict h hm x).injOn ht.1 hy.1.1 (ht.2.trans hy.2.symm)⟩))

#print axioms exterior_lower
#print axioms v_strict
#print axioms v_level

end Sources
end LocalComparison

end

