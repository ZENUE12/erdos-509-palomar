module

public import Erdos509Proof.PaperSource

@[expose] public section


/-! Joint continuity of the logarithmic interval primitive, including both singular axes. -/
namespace Erdos509
open Set Filter Topology CoveringObstacle.Exact

theorem height_error_abs (s d : ℝ) :
    |height s d - height s 0| ≤ Real.pi / 2 * |d| :=
  let e : height s |d| = height s d := (le_total 0 d).elim
    (fun h => congrArg (height s) (abs_of_nonneg h))
    (fun h => (congrArg (height s) (abs_of_nonpos h)).trans (height_neg_right s d))
  by simpa only [e] using height_error s (abs_nonneg d)

theorem continuousAt_height_zero {p : ℝ × ℝ} (hp : p.2 = 0) :
    ContinuousAt (fun q : ℝ × ℝ => height q.1 q.2) p :=
  let h₁ : Continuous (fun q : ℝ × ℝ => Real.pi / 2 * |q.2|) :=
    continuous_const.mul continuous_snd.abs
  let h₂ : Tendsto (fun q : ℝ × ℝ => Real.pi / 2 * |q.2|) (𝓝 p) (𝓝 0) :=
    by simpa only [hp, abs_zero, mul_zero] using (h₁.tendsto p)
  let h₃ : Tendsto (fun q : ℝ × ℝ => height q.1 q.2 - height q.1 0) (𝓝 p) (𝓝 0) :=
    squeeze_zero_norm (fun q => (Real.norm_eq_abs _).le.trans (height_error_abs _ _)) h₂
  let h₄ : Continuous (fun q : ℝ × ℝ => height q.1 0) :=
    ((Real.continuous_mul_log.sub continuous_id).comp continuous_fst).congr
      (fun q => (height_zero_right q.1).symm)
  by simpa only [ContinuousAt, hp, zero_add, sub_add_cancel] using h₃.add (h₄.tendsto p)

theorem continuousAt_height_away {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => height q.1 q.2) p :=
  let hf : ContinuousAt Prod.fst p := continuous_fst.continuousAt
  let hs : ContinuousAt Prod.snd p := continuous_snd.continuousAt
  let h₁ : ContinuousAt (fun q : ℝ × ℝ => logAt q.2 q.1) p :=
    (((hs.pow 2).add (hf.pow 2)).log
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg p.1)).ne').div_const 2
  let h₂ : ContinuousAt (fun q : ℝ × ℝ => logPrimitive q.2 q.1) p :=
    ((hf.mul h₁).sub hf).add (hs.mul (Real.continuous_arctan.continuousAt.comp (hf.div hs hp)))
  h₂.congr (Eventually.of_forall (fun _ => (height_closed ..).symm))

theorem continuous_height_pair : Continuous (fun q : ℝ × ℝ => height q.1 q.2) :=
  continuous_iff_continuousAt.mpr (fun p =>
    (eq_or_ne p.2 0).elim continuousAt_height_zero continuousAt_height_away)

theorem continuous_height_shift (c : ℝ) (z : ℂ) :
    Continuous (fun w : ℂ => height (c - w.re) (w.im - z.im)) :=
  let h : Continuous (fun w : ℂ => (c - w.re, w.im - z.im)) :=
    ((continuous_const (y := c)).sub Complex.continuous_re).prodMk
      (Complex.continuous_im.sub (continuous_const (y := z.im)))
  by simpa only [Function.comp_def] using continuous_height_pair.comp h

theorem continuous_intLog_line (a b : ℝ) (z : ℂ) :
    Continuous (fun w : ℂ => intLog a b (w.im - z.im) w.re) :=
  by simpa only [intLog_eq, Pi.sub_def] using (continuous_height_shift b z).sub (continuous_height_shift a z)

#print axioms continuous_height_pair
#print axioms continuous_intLog_line
end Erdos509
