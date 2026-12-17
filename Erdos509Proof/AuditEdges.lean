module

public import Erdos509Proof.AuditFluxBound
import all Mathlib.Basic.Real.Basic

@[expose] public section


/-! Integrating the difference flux around squares gives a vanishing boundary limit. -/
namespace LocalComparison.Smooth
open MeasureTheory Set Filter Topology
noncomputable section

private theorem log_ratio_decreasing {R r : ℝ} (hR : 1 ≤ R) (hr : R ≤ r) :
    (1 + Real.log r) / r^2 ≤ (1 + Real.log R) / R^2 :=
  let hR' := zero_lt_one.trans_le hR
  let hr' := hR'.trans_le hr
  let h₁ := (Real.log_div hr'.ne' hR'.ne').symm.trans_le
    (Real.log_le_sub_one_of_pos (div_pos hr' hR'))
  let h₂ := mul_le_mul_of_nonneg_left hr (Real.log_nonneg hR)
  let h₃ : (1+Real.log r) / r ≤ (1+Real.log R) / R :=
    let h₄ : 1 + Real.log r - Real.log R ≤ r / R := by linarith only [h₁]
    let h₅ := (le_div_iff₀ hR').mp h₄
    (div_le_div_iff₀ hr' hR').mpr (by linarith only [h₂,h₅])
  let h₆ := div_le_div_of_nonneg_left
    (div_nonneg (add_nonneg zero_le_one (Real.log_nonneg hR)) hR'.le) hR' hr
  by simpa only [sq, div_mul_eq_div_div] using
    (div_le_div_of_nonneg_right h₃ hr'.le).trans h₆

private theorem two_edges_estimate {R C : ℝ} (hR : 0 < R) {f g : ℝ → ℝ}
    (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C) :
    |∫ x in Icc (-R) R, f x - g x| ≤ 4 * C * R :=
  let h : ∀ x ∈ Icc (-R) R, ‖f x - g x‖ ≤ C + C :=
    fun x _ => (abs_sub _ _).trans (add_le_add (hf x) (hg x))
  let hv : volume.real (Icc (-R) R) = 2*R :=
    Real.volume_real_Icc.trans <| (max_eq_left (sub_nonneg.mpr (neg_le_self hR.le))).trans
      (by ring)
  (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ := volume)) h).trans_eq <|
    (congrArg ((C+C)*·) hv).trans (by ring)

private theorem edges_ratio_limit (C : ℝ) :
    Tendsto (fun R : ℝ => 8*C*((1+Real.log R)/R)) atTop (𝓝 0) :=
  let h₁ : Tendsto (fun R : ℝ => 1/R) atTop (𝓝 0) :=
    by simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  let h₂ : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  by simpa only [add_div, add_zero, mul_zero] using (h₁.add h₂).const_mul (8*C)

theorem VanishingFlux.edges_limit {P Q : Scalar} (h : VanishingFlux P Q) :
    Tendsto (edges P Q) atTop (𝓝 0) :=
  let ⟨R₀, C, _, hc, he⟩ := h
  let bound (R : ℝ) (hR : max 1 R₀ ≤ R) :
      ‖edges P Q R‖ ≤ 8*C*((1+Real.log R)/R) :=
    let h₁ := (le_max_left _ _).trans hR
    let h₂ := (le_max_right _ _).trans hR
    let h₃ := zero_lt_one.trans_le h₁
    let D := C*((1+Real.log R)/R^2)
    let h' (z : Point) (hz : R ≤ rad z) : |P z| ≤ D ∧ |Q z| ≤ D :=
      let ht := he z (h₂.trans hz)
      let hl := (mul_div_assoc C (1+Real.log (rad z)) (rad z^2)).trans_le <|
        mul_le_mul_of_nonneg_left (log_ratio_decreasing h₁ hz) hc.le
      ⟨ht.1.trans hl, ht.2.trans hl⟩
    let hpx : ∀ y : ℝ, |P (R,y)| ≤ D :=
      fun y => (h' (R,y) ((le_abs_self R).trans (abs_x_le_rad _))).1
    let hnx : ∀ y : ℝ, |P (-R,y)| ≤ D :=
      fun y => (h' (-R,y) (((le_abs_self R).trans_eq (abs_neg R).symm).trans
        (abs_x_le_rad _))).1
    let hpy : ∀ x : ℝ, |Q (x,R)| ≤ D :=
      fun x => (h' (x,R) ((le_abs_self R).trans (abs_y_le_rad _))).2
    let hny : ∀ x : ℝ, |Q (x,-R)| ≤ D :=
      fun x => (h' (x,-R) (((le_abs_self R).trans_eq (abs_neg R).symm).trans
        (abs_y_le_rad _))).2
    let hx := two_edges_estimate h₃ hpx hnx
    let hy := two_edges_estimate h₃ hpy hny
    let hh : 4 * D * R = 4*C*((1+Real.log R)/R) :=
      let e : (1+Real.log R)/R^2 * R = (1+Real.log R)/R :=
        by rw [sq, div_mul_eq_div_div, div_mul_cancel₀ _ h₃.ne']
      (show 4*D*R = 4*C*((1+Real.log R)/R^2 * R) from by ring).trans
        (congrArg (4*C*·) e)
    (abs_add_le _ _).trans ((add_le_add (hx.trans_eq hh) (hy.trans_eq hh)).trans_eq (by ring))
  squeeze_zero_norm' ((eventually_ge_atTop (max 1 R₀)).mono bound) (edges_ratio_limit C)

#print axioms VanishingFlux.edges_limit
end
end LocalComparison.Smooth
