module

public import Erdos509Proof.ColScale

@[expose] public section


/-!
The first-order expansion and growth of compactly supported logarithmic potentials.
-/

open Filter Set MeasureTheory CenteredExclusion
open scoped Topology
noncomputable section

namespace LocalComparison
namespace FarField

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X W : α → ℝ} {x y A : ℝ}

lemma moment_proj_integrable (hx : Integrable X μ) (hw : Integrable W μ) (x y : ℝ) :
    Integrable (fun a => (x*X a+y*W a)/(x^2+y^2)) μ :=
  ((hx.const_mul x).add (hw.const_mul y)).div_const _

lemma moment_proj (hx : Integrable X μ) (hw : Integrable W μ) (x y : ℝ) :
    (∫ a, (x*X a+y*W a)/(x^2+y^2) ∂μ) =
      (x*(∫ a, X a ∂μ)+y*(∫ a, W a ∂μ))/(x^2+y^2) :=
  (integral_div _ _).trans (congrArg (fun z => z/(x^2+y^2))
    ((integral_add (hx.const_mul x) (hw.const_mul y)).trans
      (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))))


variable [IsFiniteMeasure μ]

theorem potential_expansion (hx : Measurable X) (hw : Measurable W)
    (hA : ∀ᵐ a ∂μ, |X a| ≤ A ∧ |W a| ≤ A)
    (hr : 0 < x^2+y^2) (hb : 8*A^2 ≤ x^2+y^2) :
    |potential μ (fun a => x-X a) W y - μ.real univ * (Real.log (x^2+y^2)/2) +
      (x*(∫ a, X a ∂μ)+y*(∫ a, W a ∂μ))/(x^2+y^2)| ≤
        2*((2*A^2)/(x^2+y^2)) * μ.real univ :=
  have ix : Integrable X μ :=
    Integrable.of_bound hx.aestronglyMeasurable A (hA.mono (fun _ h => h.1))
  have iw : Integrable W μ :=
    Integrable.of_bound hw.aestronglyMeasurable A (hA.mono (fun _ h => h.2))
  have ip := moment_proj_integrable ix iw x y
  have ik := kernel_integrable_far hx hw hA hr hb
  have ic : Integrable (fun _ => Real.log (x^2+y^2)/2) μ := integrable_const _
  have he : (∫ a, logKernel (x-X a) (W a) y - Real.log (x^2+y^2)/2 +
      (x*X a+y*W a)/(x^2+y^2) ∂μ) =
      potential μ (fun a => x-X a) W y - μ.real univ * (Real.log (x^2+y^2)/2) +
        (x*(∫ a, X a ∂μ)+y*(∫ a, W a ∂μ))/(x^2+y^2) :=
    (integral_add (ik.sub ic) ip).trans
      (congrArg₂ (· + ·) ((integral_sub ik ic).trans
        (congrArg (fun z => potential μ (fun a => x-X a) W y - z) (integral_const _)))
        (moment_proj ix iw x y))
  have hn : ∀ᵐ a ∂μ, ‖logKernel (x-X a) (W a) y - Real.log (x^2+y^2)/2 +
      (x*X a+y*W a)/(x^2+y^2)‖ ≤ 2*((2*A^2)/(x^2+y^2)) :=
    hA.mono (fun _ h => (kernel_expansion hr (half_radius hb h.1 h.2)).trans
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (coord_bound h.1 h.2) hr.le) zero_le_two))
  (congrArg norm he).ge.trans (norm_integral_le_of_norm_le_const hn)


theorem potential_growth (hx : Measurable X) (hw : Measurable W)
    (hA : ∀ᵐ a ∂μ, |X a| ≤ A ∧ |W a| ≤ A)
    (hr : 0 < x^2+y^2) (hb : 8*A^2 ≤ x^2+y^2) :
    |potential μ (fun a => x-X a) W y - μ.real univ * (Real.log (x^2+y^2)/2)| ≤
      μ.real univ :=
  have ik := kernel_integrable_far hx hw hA hr hb
  have ic : Integrable (fun _ => Real.log (x^2+y^2)/2) μ := integrable_const _
  have he : (∫ a, logKernel (x-X a) (W a) y - Real.log (x^2+y^2)/2 ∂μ) =
      potential μ (fun a => x-X a) W y - μ.real univ * (Real.log (x^2+y^2)/2) :=
    (integral_sub ik ic).trans
      (congrArg (fun z => potential μ (fun a => x-X a) W y - z) (integral_const _))
  have hn : ∀ᵐ a ∂μ, ‖logKernel (x-X a) (W a) y - Real.log (x^2+y^2)/2‖ ≤ 1 :=
    hA.mono (fun _ h => kernel_bound hr (half_radius hb h.1 h.2))
  (congrArg norm he).ge.trans ((norm_integral_le_of_norm_le_const hn).trans_eq (one_mul _))


theorem potential_large (hx : Measurable X) (hw : Measurable W)
    (hA : ∀ᵐ a ∂μ, |X a| ≤ A ∧ |W a| ≤ A)
    (hm : 0 < μ.real univ) (a : ℝ) :
    ∃ R : ℝ, ∀ x y : ℝ, R ≤ x^2+y^2 → a ≤ potential μ (fun t => x-X t) W y :=
  let b := 2 * (a / μ.real univ + 1)
  ⟨max (8*A^2) (Real.exp b), fun x y hy =>
    have hb : 8*A^2 ≤ x^2+y^2 := (le_max_left _ _).trans hy
    have he : Real.exp b ≤ x^2+y^2 := (le_max_right _ _).trans hy
    have hr := (Real.exp_pos b).trans_le he
    have hl : 2 * (a / μ.real univ + 1) ≤ Real.log (x^2+y^2) :=
      (Real.log_exp b).symm.trans_le (Real.log_le_log (Real.exp_pos b) he)
    have hmg := mul_le_mul_of_nonneg_left hl hm.le
    have hdiv := mul_div_cancel₀ a hm.ne'
    have hp := (abs_le.mp (potential_growth hx hw hA hr hb)).1
    by linarith only [hp, hmg, hdiv]⟩


lemma outside_center {L : ℝ} (x : ℝ) (h : y ∉ center 0 (max 1 L)) :
    1 ≤ y^2 ∧ L ≤ x^2+y^2 :=
  have hy : max 1 L ≤ |y| :=
    (le_of_not_ge (mt center_iff.mpr h)).trans_eq (congrArg abs (sub_zero y))
  have h1 := (le_max_left _ _).trans hy
  have hs : |y| ≤ y^2 := (le_self_pow₀ h1 (by decide : 2 ≠ 0)).trans_eq (sq_abs y)
  ⟨h1.trans hs, ((le_max_right _ _).trans (hy.trans hs)).trans
    (le_add_of_nonneg_left (sq_nonneg x))⟩

theorem bounded_sublevels (hx : Measurable X) (hw : Measurable W)
    (hA : ∀ᵐ a ∂μ, |X a| ≤ A ∧ |W a| ≤ A)
    (hm : 0 < μ.real univ) (x a : ℝ) :
    ∃ R, {y | potential μ (fun t => x-X t) W y < a} ⊆ center 0 R :=
  (potential_large hx hw hA hm a).elim (fun L hL =>
    ⟨max 1 L, fun y hy => by_contra
      (fun h => (not_lt_of_ge (hL x y (outside_center x h).2)) hy)⟩)

#print axioms potential_expansion
#print axioms bounded_sublevels

end FarField
end LocalComparison

end

