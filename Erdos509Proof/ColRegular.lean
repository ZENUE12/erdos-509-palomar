module

public import Erdos509Proof.ColFrame
public import Erdos509Proof.ColStrip
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-!
R1 §3.1 and the potential difference estimate of §6.1. These results use
the original potentials in Comparison. No regularity data is assumed.
-/

open Set MeasureTheory Filter CenteredExclusion
open scoped Topology
noncomputable section

namespace LocalComparison.Sources

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

/-- Common coordinate bound, independent of the column. -/
def radius : ℝ := 1 + p.bound

lemma radius_pos : 0 < p.radius := add_pos_of_pos_of_nonneg zero_lt_one p.nonneg

lemma xw_bound : ∀ᵐ t ∂μ, |p.X t| ≤ p.radius ∧ |p.W t| ≤ p.radius :=
  (p.bx.and p.bw).mono (fun _ h =>
    ⟨h.1.trans (le_add_of_nonneg_right p.nonneg), h.2.trans (le_add_of_nonneg_left zero_le_one)⟩)

lemma t_bound : ∀ᵐ t ∂ν, |p.T t| ≤ p.radius ∧ |(0 : ℝ)| ≤ p.radius :=
  p.bt.mono (fun _ h =>
    ⟨h.trans (le_add_of_nonneg_right p.nonneg), abs_zero.trans_le p.radius_pos.le⟩)

lemma horizontal_moment : (∫ t, p.X t ∂μ) = ∫ t, p.T t ∂ν :=
  by simpa only [d, e, zero_sub, integral_neg, neg_inj] using p.moment 0




theorem strip_u [IsFiniteMeasure μ] (x R : ℝ) : stripOK μ (p.d x) p.W (center 0 R) :=
  Strip.strip_all (p.hmd x) p.mw (p.hd x) (p.bd x) R

theorem strip_v [IsFiniteMeasure ν] (x R : ℝ) : stripOK ν (p.e x) (fun _ => 0) (center 0 R) :=
  Strip.strip_all (p.hme x) measurable_const (p.he x)
    ((p.be x).mono (fun _ h => ⟨h, abs_zero.trans_le (p.hA x)⟩)) R

theorem bounded_sublevels [IsFiniteMeasure μ] (hm : 0 < μ.real univ) (x a : ℝ) :
    ∃ R, {y | p.u x y < a} ⊆ center 0 R :=
  FarField.bounded_sublevels p.mx p.mw p.xw_bound hm x a

theorem bounded_sublevels_v [IsFiniteMeasure ν] (hm : 0 < μ.real univ) (x a : ℝ) :
    ∃ R, {y | p.v x y < a} ⊆ center 0 R :=
  FarField.bounded_sublevels p.mt measurable_const p.t_bound (hm.trans_eq p.mass) x a

theorem v_even (x y : ℝ) : p.v x (-y) = p.v x y :=
  by simp only [v, potential, logKernel, sub_zero, neg_sq]


variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Matched mass and complex first moment cancel the entire first-order term. -/
theorem potential_diff_bound (hw : (∫ t, p.W t ∂μ) = 0) {x y : ℝ}
    (hb : 8 * p.radius^2 ≤ x^2 + y^2) :
    |p.u x y - p.v x y| ≤ 8 * p.radius^2 * μ.real univ / (x^2+y^2) :=
  have hr := (mul_pos (show (0:ℝ) < 8 from by norm_num)
    (sq_pos_of_ne_zero p.radius_pos.ne')).trans_le hb
  have hu : |p.u x y - μ.real univ * (Real.log (x^2+y^2)/2) +
      (x*(∫ a, p.X a ∂μ)+y*0)/(x^2+y^2)| ≤
        2*((2*p.radius^2)/(x^2+y^2)) * μ.real univ :=
    hw ▸ FarField.potential_expansion p.mx p.mw p.xw_bound hr hb
  have hv : |p.v x y - μ.real univ * (Real.log (x^2+y^2)/2) +
      (x*(∫ a, p.X a ∂μ)+y*0)/(x^2+y^2)| ≤
        2*((2*p.radius^2)/(x^2+y^2)) * μ.real univ :=
    by simpa only [← p.mass, ← p.horizontal_moment, integral_zero] using!
      FarField.potential_expansion p.mt measurable_const p.t_bound hr hb
  have ha : 8 * p.radius^2 * μ.real univ / (x^2+y^2) =
      2 * (2*((2*p.radius^2)/(x^2+y^2)) * μ.real univ) := by ring
  abs_le.mpr (by constructor <;> linarith only [ha, (abs_le.mp hu).1, (abs_le.mp hu).2,
    (abs_le.mp hv).1, (abs_le.mp hv).2])


lemma inv_tail {x y C : ℝ} (hC : 0 ≤ C) (hy : 1 ≤ y^2) :
    C / (x^2+y^2) ≤ 2*C*(1+y^2)⁻¹ :=
  have h : (1+y^2)/2 ≤ x^2+y^2 := by linarith only [hy, sq_nonneg x]
  have hp := half_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y))
  (div_le_div_of_nonneg_left hC hp h).trans_eq (by rw [div_div_eq_mul_div, mul_comm C, div_eq_mul_inv])


theorem diff_integrable (hw : (∫ t, p.W t ∂μ) = 0) (x : ℝ) :
    Integrable (fun y => p.u x y - p.v x y) :=
  let C : ℝ := 8 * p.radius^2 * μ.real univ
  let R := max 1 (8 * p.radius^2)
  let S := center 0 R
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (show (0:ℝ) ≤ 8 from by norm_num) (sq_nonneg _)) measureReal_nonneg
  have hu : Measurable (p.u x) := measurable_potential (p.hmd x) p.mw
  have hv : Measurable (p.v x) := measurable_potential (p.hme x) measurable_const
  have hi : IntegrableOn (fun y => p.u x y - p.v x y) S :=
    (p.strip_u x R).integral_prod_right.sub (p.strip_v x R).integral_prod_right
  have hb : ∀ᵐ y ∂volume.restrict Sᶜ, ‖p.u x y - p.v x y‖ ≤ 2*C*(1+y^2)⁻¹ :=
    (ae_restrict_mem (show MeasurableSet Sᶜ from MeasurableSet.compl measurableSet_Icc)).mono
      (fun _ hy =>
        have h := FarField.outside_center x hy
        (p.potential_diff_bound hw h.2).trans (inv_tail hC h.1))
  have ht : IntegrableOn (fun y => p.u x y - p.v x y) Sᶜ :=
    (integrable_inv_one_add_sq.const_mul (2*C)).integrableOn.mono'
      (hu.sub hv).aestronglyMeasurable hb
  integrableOn_univ.mp ((hi.union ht).mono_set (union_compl_self S).symm.subset)


/-- The four analytic hypotheses of §3.1 hold for the original logarithmic
potentials of any normalized pair with positive mass and zero vertical moment. -/
theorem regular (hm : 0 < μ.real univ) (hw : (∫ t, p.W t ∂μ) = 0) :
    p.Regular :=
  ⟨p.strip_u, p.strip_v, p.diff_integrable hw, p.bounded_sublevels hm⟩

/-- The vertical hinge inequality, with all analytic assumptions discharged. -/
theorem vertical_comparison (hm : 0 < μ.real univ) (hw : (∫ t, p.W t ∂μ) = 0)
    (x a : ℝ) : (∫ y, max (p.u x y) a - max (p.v x y) a) ≤ 0 :=
  p.hinges (p.regular hm hw) x a

theorem zero_column_integral (hm : 0 < μ.real univ) (hw : (∫ t, p.W t ∂μ) = 0)
    {x : ℝ} (hx : 1 ≤ |x|) : (∫ y, p.u x y - p.v x y) = 0 :=
  p.exterior_integral (p.regular hm hw) hx

#print axioms potential_diff_bound
#print axioms regular
#print axioms vertical_comparison
#print axioms zero_column_integral

end LocalComparison.Sources

end

