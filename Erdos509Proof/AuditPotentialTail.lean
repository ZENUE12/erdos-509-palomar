module

public import Erdos509Proof.AuditSourceTail

@[expose] public section


/-! Uniform value and gradient estimates for both potentials on a common outer region. -/
namespace LocalComparison
open Set Filter MeasureTheory Smooth
open scoped ContDiff Topology
noncomputable section
namespace Smooth

structure RadialEstimate (w : Scalar) (m A : ℝ) (z : Point) : Prop where
  smooth : ContDiffAt ℝ ∞ w z
  value : |w z - m * Real.log (rad z)| ≤ m * (4*A / rad z)
  dx : |Dx w z - m * (z.1 / sqrad z)| ≤ m * (4*A / sqrad z)
  dy : |Dy w z - m * (z.2 / sqrad z)| ≤ m * (4*A / sqrad z)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem mean_abs_bound {f : α → ℝ} {c B : ℝ} (hi : Integrable f μ)
    (h : ∀ᵐ t ∂μ, |f t - c| ≤ B) :
    |(∫ t, f t ∂μ) - μ.real univ * c| ≤ μ.real univ * B :=
  let he : (∫ t, f t - c ∂μ) = (∫ t, f t ∂μ) - μ.real univ * c :=
    (integral_sub hi (integrable_const _)).trans <|
      congrArg ((∫ t, f t ∂μ) - ·) (integral_const _)
  let hb : ∀ᵐ t ∂μ, ‖f t - c‖ ≤ B := h
  (congrArg abs he.symm).trans_le <|
    (norm_integral_le_of_norm_le_const hb).trans_eq (mul_comm _ _)

theorem sourcePotential_estimate {X : α → Point} {A : ℝ} {z : Point}
    (hm : Measurable X) (hx : ∀ᵐ t ∂μ, X t ∈ box A) (hA : 0 < A) (hz : 4*A ≤ rad z) :
    RadialEstimate (sourcePotential μ X) (μ.real univ) A z :=
  let hk : IsCompact (box A) := isCompact_Icc.prod isCompact_Icc
  let ho := hk.isClosed.isOpen_compl
  let hf := family_source (disjoint_compl_left (a := box A))
  let hz' : z ∈ (box A)ᶜ := far_outside hA hz
  let hd (t : α) (ht : X t ∈ box A) := source_gradient_far hA hz ht
  let hv := mean_abs_bound (hf.integrable hk hm hx hz')
    (hx.mono (fun _ ht => source_value_far hA hz ht))
  let hdx := mean_abs_bound ((hf.partial_x ho).integrable hk hm hx hz')
    (hx.mono (fun t ht => (hd t ht).1))
  let hdy := mean_abs_bound ((hf.partial_y ho).integrable hk hm hx hz')
    (hx.mono (fun t ht => (hd t ht).2))
  ⟨source_smooth hk hm hx hz', hv,
    (congrArg (fun x => |x - μ.real univ * (z.1 / sqrad z)|)
      (hf.Dx_mix ho hk hm hx hz')).trans_le hdx,
    (congrArg (fun x => |x - μ.real univ * (z.2 / sqrad z)|)
      (hf.Dy_mix ho hk hm hx hz')).trans_le hdy⟩

/-- The same outer threshold for the affine chart and both primitive estimates. -/
def largeRadius (m A H : ℝ) : ℝ := max (4*A) (Real.exp (H/m+2))

theorem largeRadius_pos (m A H : ℝ) : 0 < largeRadius m A H :=
  (Real.exp_pos _).trans_le (le_max_right _ _)

variable {w : Scalar} {m A H : ℝ} {z : Point}

theorem RadialEstimate.bounds (e : RadialEstimate w m A z) (hm : 0 < m)
    (hz : largeRadius m A H ≤ rad z) :
    H < w z ∧ w z ≤ m*(1 + Real.log (rad z)) :=
  let hr : 0 < rad z := (largeRadius_pos _ _ _).trans_le hz
  let h₁ : 4*A / rad z ≤ 1 := (div_le_one hr).mpr ((le_max_left _ _).trans hz)
  let h₂ : m * (4*A / rad z) ≤ m :=
    (mul_le_mul_of_nonneg_left h₁ hm.le).trans_eq (mul_one _)
  let h₃ : H/m+2 ≤ Real.log (rad z) :=
    (Real.log_exp _).symm.trans_le <|
      Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hz)
  let h₄ := mul_le_mul_of_nonneg_left h₃ hm.le
  let h₅ := mul_div_cancel₀ H hm.ne'
  let hw := abs_le.mp (e.value.trans h₂)
  ⟨by linarith only [hw.1, h₄, h₅, hm], by linarith only [hw.2]⟩

#print axioms RadialEstimate.bounds
#print axioms sourcePotential_estimate
end Smooth

namespace Sources
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)
    {z : Point}

theorem radial_u [IsFiniteMeasure μ] (hz : 4*p.radius ≤ rad z) :
    RadialEstimate p.uPt (μ.real univ) p.radius z :=
  sourcePotential_estimate p.meas_XPoint
    (p.xw_bound.mono (fun _ h => box_coord_iff.mpr h)) p.radius_pos hz

theorem radial_v [IsFiniteMeasure ν] (hz : 4*p.radius ≤ rad z) :
    RadialEstimate p.vPt (μ.real univ) p.radius z :=
  let h := sourcePotential_estimate p.meas_TPoint
    (p.t_bound.mono (fun _ ht => box_coord_iff.mpr ht)) p.radius_pos hz
  p.mass.symm ▸ h

#print axioms radial_u
#print axioms radial_v
end Sources
end
end LocalComparison
