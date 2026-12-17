module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-!
# Centered exclusion for logarithmic potentials

For a fixed real column x, write d for x minus a source's real coordinate
and w for its imaginary coordinate. Almost every d is nonzero for both
source measures in the analytic-region application. The functions u and
v are the two vertical potentials. In the second one all w vanish.

The first theorem vertical_hinge uses the total integral identity as an input.
Below, source_error and whole_difference prove this identity by symmetric
truncation. The final theorem comparison combines these results. It assumes
strip integrability of the source kernels, integrability of the signed
potential difference, bounded sublevel sets for u, and convex order of
the d-coordinates. These properties are supplied by the paper.
-/

namespace CenteredExclusion
open MeasureTheory Set
open scoped Classical
noncomputable section

def logKernel (d w y : ℝ) := Real.log (d ^ 2 + (y - w) ^ 2) / 2

def center (w Y : ℝ) := Icc (w - Y) (w + Y)

def total (d : ℝ) := Real.pi * |d|

/-- This differs from the paper's K_Y by a constant depending only on Y.
For Y positive the constant is 2Y - Y log(Y²). -/
def tail (Y d : ℝ) :=
  if Y = 0 then total d
  else 2 * d * Real.arctan (d / Y) - Y * Real.log (d ^ 2 + Y ^ 2) + 2 * Y

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def potential (μ : Measure α) (d w : α → ℝ) (y : ℝ) :=
  ∫ t, logKernel (d t) (w t) y ∂μ

abbrev stripOK (μ : Measure α) (d w : α → ℝ) (E : Set ℝ) :=
  Integrable (fun p : α × ℝ => logKernel (d p.1) (w p.1) p.2)
    (μ.prod (volume.restrict E))

/-- The excluded contribution after subtracting the threshold. -/
def cut (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ) := E.indicator (fun x => f x - a)

variable {E D : Set ℝ} {u v : ℝ → ℝ} {y a : ℝ}

lemma inside (hy : y ∈ E) : u y - cut E u a y = a :=
  (congrArg (fun t => u y - t) (indicator_of_mem hy (fun x => u x - a))).trans
    (sub_sub_cancel _ _)

lemma outside (hy : y ∉ E) : u y - cut E u a y = u y :=
  (congrArg (fun t => u y - t) (indicator_of_notMem hy (fun x => u x - a))).trans
    (sub_zero _)

lemma cut_eq (u : ℝ → ℝ) (a y : ℝ) :
    u y - cut {x | u x < a} u a y = max (u y) a :=
  if hy : u y < a then (inside (E := {x | u x < a}) hy).trans (max_eq_right hy.le).symm
  else (outside (E := {x | u x < a}) hy).trans (max_eq_left (le_of_not_gt hy)).symm

lemma cut_le (D : Set ℝ) (v : ℝ → ℝ) (a y : ℝ) :
    v y - cut D v a y ≤ max (v y) a :=
  if hy : y ∈ D then (inside hy).le.trans (le_max_right _ _)
  else (outside hy).le.trans (le_max_left _ _)

lemma cut_bound (u v : ℝ → ℝ) (D : Set ℝ) (a y : ℝ) :
    max (u y) a - max (v y) a ≤
      (u y - v y) - (cut {x | u x < a} u a y - cut D v a y) :=
  by linarith only [cut_eq u a y, cut_le D v a y]

lemma cut_int (hE : MeasurableSet E) (hfin : volume E ≠ ⊤)
    (hu : IntegrableOn u E) (a : ℝ) :
    Integrable (cut E u a) :=
  (hu.sub (integrableOn_const (C := a) hfin)).integrable_indicator hE

lemma cut_value (hE : MeasurableSet E) (hfin : volume E ≠ ⊤)
    (hu : IntegrableOn u E) (a : ℝ) :
    (∫ y, cut E u a y) = (∫ y in E, u y) - (volume E).toReal • a :=
  (integral_indicator (f := fun y => u y - a) hE).trans <|
    (integral_sub hu (integrableOn_const (C := a) hfin)).trans <|
      congrArg (fun t => (∫ y in E, u y) - t) (setIntegral_const a)

lemma cut_difference (hE : MeasurableSet E) (hD : MeasurableSet D)
    (hvol : volume E = volume D) (hfin : volume D ≠ ⊤)
    (hu : IntegrableOn u E) (hv : IntegrableOn v D) (a : ℝ) :
    (∫ y, cut E u a y - cut D v a y) = (∫ y in E, u y) - ∫ y in D, v y :=
  let hfinE : volume E ≠ ⊤ := hvol.symm ▸ hfin
  (integral_sub (cut_int hE hfinE hu a) (cut_int hD hfin hv a)).trans <|
    by rw [cut_value hE hfinE hu, cut_value hD hfin hv, hvol, sub_sub_sub_cancel_right]

variable {Y : ℝ}

lemma hinge_le (hmu : Measurable u) (hmv : Measurable v)
    (hvol : volume {y | u y < a} = volume (center 0 Y))
    (hu : IntegrableOn u {y | u y < a}) (hv : IntegrableOn v (center 0 Y))
    (hd : Integrable (fun y => u y - v y)) :
    (∫ y, max (u y) a - max (v y) a) ≤
      (∫ y, u y - v y) - ((∫ y in {z | u z < a}, u y) - ∫ y in center 0 Y, v y) :=
  let hE := measurableSet_lt hmu (measurable_const (a := a))
  let hD : MeasurableSet (center 0 Y) := measurableSet_Icc
  let hfin : volume (center 0 Y) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  let hfinE : volume {y | u y < a} ≠ ⊤ := hvol.symm ▸ hfin
  let hC := (cut_int hE hfinE hu a).sub (cut_int hD hfin hv a)
  let hH : Integrable (fun y => max (u y) a - max (v y) a) :=
    hd.mono ((hmu.max measurable_const).sub (hmv.max measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => abs_max_sub_max_le_abs (u y) (v y) a))
  (integral_mono hH (hd.sub hC) (cut_bound u v (center 0 Y) a)).trans <|
    ((integral_sub hd hC).trans (congrArg (fun t => (∫ y, u y - v y) - t)
      (cut_difference hE hD hvol hfin hu hv a))).le

/-- A sublevel set minimizes an integral among sets of the same measure. -/
lemma cut_min (E D : Set ℝ) (u : ℝ → ℝ) (a y : ℝ)
    (ht : y ∈ D → u y ≤ a) (hf : y ∉ D → a ≤ u y) :
    cut D u a y - cut E u a y ≤ 0 :=
  if hy : y ∈ D then
    if hyE : y ∈ E then
      sub_nonpos.mpr ((indicator_of_mem hy _).trans (indicator_of_mem hyE (fun x => u x - a)).symm).le
    else sub_nonpos.mpr ((indicator_of_mem hy _).le.trans
      ((sub_nonpos.mpr (ht hy)).trans (indicator_of_notMem hyE _).ge))
  else if hyE : y ∈ E then
    sub_nonpos.mpr ((indicator_of_notMem hy _).le.trans
      ((sub_nonneg.mpr (hf hy)).trans (indicator_of_mem hyE (fun x => u x - a)).ge))
  else sub_nonpos.mpr ((indicator_of_notMem hy _).trans (indicator_of_notMem hyE _).symm).le

lemma sublevel_min (hE : MeasurableSet E) (hD : MeasurableSet D)
    (hvol : volume E = volume D) (hfin : volume D ≠ ⊤)
    (hu : IntegrableOn u E) (hv : IntegrableOn u D) (a : ℝ)
    (ht : ∀ y ∈ D, u y ≤ a) (hf : ∀ y ∉ D, a ≤ u y) :
    (∫ y in D, u y) ≤ ∫ y in E, u y :=
  sub_nonpos.mp ((cut_difference hD hE hvol.symm (hvol.symm ▸ hfin) hv hu a).ge.trans
    (integral_nonpos (fun y => cut_min _ _ _ _ y (ht y) (hf y))))

variable {d w : ℝ}

lemma kernel_positive_arg (hd : d ≠ 0) (w y : ℝ) :
    0 < d ^ 2 + (y - w) ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg _)

lemma kernel_continuous (hd : d ≠ 0) (w : ℝ) : Continuous (logKernel d w) :=
  ((continuous_const.add ((continuous_id.sub continuous_const).pow 2)).log
    (fun y => (kernel_positive_arg hd w y).ne')).div_const _

lemma center_vol (w Y : ℝ) : volume (center 0 Y) = volume (center w Y) :=
  Real.volume_Icc.trans <|
    (congrArg ENNReal.ofReal (show 0 + Y - (0 - Y) = w + Y - (w - Y) from by ring)).trans
      Real.volume_Icc.symm

lemma center_iff : y ∈ center w Y ↔ |y - w| ≤ Y :=
  ⟨fun hy => abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hy.2, sub_le_comm.mp hy.1⟩,
   fun hy => ⟨sub_le_comm.mp (abs_sub_le_iff.mp hy).2,
     sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hy).1⟩⟩

theorem centered_min (hd : d ≠ 0) (hY : 0 ≤ Y) (hE : MeasurableSet E)
    (hvol : volume E = volume (center 0 Y))
    (hi : IntegrableOn (logKernel d w) E) :
    (∫ y in center w Y, logKernel d w y) ≤ ∫ y in E, logKernel d w y :=
  sublevel_min hE measurableSet_Icc (hvol.trans (center_vol w Y))
    isCompact_Icc.measure_lt_top.ne hi (kernel_continuous hd w).integrableOn_Icc
    (Real.log (d ^ 2 + Y ^ 2) / 2)
    (fun y hy => div_le_div_of_nonneg_right (Real.log_le_log (kernel_positive_arg hd w y)
      (add_le_add_right (sq_le_sq.mpr ((center_iff.mp hy).trans (le_abs_self _))) _))
      zero_le_two)
    (fun _ hy => div_le_div_of_nonneg_right (Real.log_le_log
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg Y))
      (add_le_add_right (sq_le_sq.mpr ((abs_of_nonneg hY).le.trans
        (le_of_not_ge (mt center_iff.mpr hy)))) _)) zero_le_two)

private def primitive (d w y : ℝ) :=
  (y - w) * logKernel d w y - (y - w) + d * Real.arctan ((y - w) / d)

private lemma kernel_deriv (hd : d ≠ 0) (w y : ℝ) :
    HasDerivAt (logKernel d w) ((y - w) / (d ^ 2 + (y - w) ^ 2)) y :=
  let h := (hasDerivAt_id' y).sub_const w
  (((((h.pow 2).const_add (d ^ 2)).log
      (kernel_positive_arg hd w y).ne').div_const 2)).congr_deriv (by
    simp only [Pi.pow_apply]
    ring)

private lemma atan_factor (hd : d ≠ 0) (t : ℝ) :
    1 / (1 + (t / d) ^ 2) * (1 / d) = d / (d ^ 2 + t ^ 2) := by
  field_simp

private lemma primitive_deriv (hd : d ≠ 0) (w y : ℝ) :
    HasDerivAt (primitive d w) (logKernel d w y) y :=
  let h := (hasDerivAt_id' y).sub_const w
  let ha := ((h.div_const d).arctan.congr_deriv (atan_factor hd _)).const_mul d
  ((((h.mul (kernel_deriv hd w y)).sub h).add ha)).congr_deriv (by
    field_simp
    ring)

private lemma tail_deriv (hY : 0 < Y) (d : ℝ) :
    HasDerivAt (tail Y) (2 * Real.arctan (d / Y)) d :=
  let h := hasDerivAt_id' d
  let ha := (h.div_const Y).arctan.congr_deriv (atan_factor hY.ne' d)
  let hl := ((h.pow 2).add_const (Y ^ 2)).log
    (add_pos_of_nonneg_of_pos (sq_nonneg d) (sq_pos_of_ne_zero hY.ne')).ne'
  let ht : tail Y = fun x =>
      2 * x * Real.arctan (x / Y) - Y * Real.log (x ^ 2 + Y ^ 2) + 2 * Y :=
    funext (fun _ => ite_eq_right hY.ne')
  ht.symm ▸ (((((h.const_mul 2).mul ha).sub (hl.const_mul Y)).add_const (2 * Y))).congr_deriv
    (by
      simp only [Pi.pow_apply, add_comm (Y ^ 2) (d ^ 2)]
      ring)

theorem tail_convex (hY : 0 ≤ Y) : ConvexOn ℝ univ (tail Y) :=
  if hz : Y = 0 then
    let hn : ConvexOn ℝ (univ : Set ℝ) (fun x => Real.pi • ‖x‖) :=
      (convexOn_norm convex_univ).smul Real.pi_pos.le
    hn.congr (fun _ _ => (ite_eq_left hz).symm)
  else
    let hp := lt_of_le_of_ne hY (Ne.symm hz)
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (f' := fun d => 2 * Real.arctan (d / Y))
      (f'' := fun d => 2 * (Y / (Y ^ 2 + d ^ 2)))
      (fun d _ => (tail_deriv hp d).continuousAt.continuousWithinAt)
      (fun d _ => (tail_deriv hp d).hasDerivWithinAt)
      (fun d _ => ((((hasDerivAt_id' d).div_const Y).arctan.congr_deriv
        (atan_factor hz d)).const_mul 2).hasDerivWithinAt)
      (fun d _ => mul_nonneg zero_le_two
        (div_nonneg hY (add_nonneg (sq_nonneg Y) (sq_nonneg d))))

private lemma atan_complement (hd : d ≠ 0) (hY : 0 < Y) :
    2 * d * Real.arctan (Y / d) = total d - 2 * d * Real.arctan (d / Y) :=
  let aux (s : ℝ) (hab : |d| = s * d)
      (hat : Real.arctan (Y / d) = s * (Real.pi / 2) - Real.arctan (d / Y)) :
      2 * d * Real.arctan (Y / d) = Real.pi * |d| - 2 * d * Real.arctan (d / Y) :=
    by linear_combination 2 * d * hat - Real.pi * hab
  let inv := congrArg Real.arctan (inv_div d Y).symm
  if hp : 0 < d then
    aux 1 ((abs_of_pos hp).trans (one_mul d).symm)
      (inv.trans ((Real.arctan_inv_of_pos (div_pos hp hY)).trans
        (congrArg (fun a => a - Real.arctan (d / Y)) (one_mul _).symm)))
  else
    let hn := lt_of_le_of_ne (le_of_not_gt hp) hd
    aux (-1) ((abs_of_neg hn).trans (neg_one_mul d).symm)
      (inv.trans ((Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hn hY)).trans
        (congrArg (fun a => a - Real.arctan (d / Y)) (neg_one_mul _).symm)))

private lemma primitive_gap (d w Y : ℝ) :
    primitive d w (w + Y) - primitive d w (w - Y) =
      Y * Real.log (d ^ 2 + Y ^ 2) - 2 * Y + 2 * d * Real.arctan (Y / d) := by
  simp only [primitive, logKernel, add_sub_cancel_left, sub_sub_cancel_left,
    neg_sq, neg_div, Real.arctan_neg]
  ring

/-- Exact finite-interval integral, including the zero-length case. -/
theorem centered_formula (hd : d ≠ 0) (hY : 0 ≤ Y) (w : ℝ) :
    (∫ y in center w Y, logKernel d w y) = total d - tail Y d :=
  if hz : Y = 0 then by simp [center, hz, tail]
  else
    let hab : w - Y ≤ w + Y :=
      (sub_le_self _ hY).trans (le_add_of_nonneg_right hY)
    let hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => primitive_deriv hd w y)
      ((kernel_continuous hd w).intervalIntegrable (w - Y) (w + Y))
    let htail : tail Y d =
        2 * d * Real.arctan (d / Y) - Y * Real.log (d ^ 2 + Y ^ 2) + 2 * Y :=
      ite_eq_right hz
    (integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm).trans <|
      hI.trans ((primitive_gap d w Y).trans
        (by linear_combination htail + atan_complement hd (lt_of_le_of_ne hY (Ne.symm hz))))

variable [SFinite μ]

/-- The lower bound for an arbitrarily shaped exclusion. -/
theorem strip_lower {d w : α → ℝ}
    (hd : ∀ᵐ t ∂μ, d t ≠ 0) (hY : 0 ≤ Y)
    (hE : MeasurableSet E) (hMeasure : volume E = volume (center 0 Y))
    (hu : stripOK μ d w E)
    (hT : Integrable (fun t => total (d t)) μ)
    (hTail : Integrable (fun t => tail Y (d t)) μ) :
    (∫ t, total (d t) ∂μ) - (∫ t, tail Y (d t) ∂μ) ≤ ∫ y in E, potential μ d w y :=
  let hs := integral_integral_swap (f := fun t => logKernel (d t) (w t)) hu
  let hComp : (fun t => total (d t) - tail Y (d t)) ≤ᵐ[μ]
      (fun t => ∫ y in E, logKernel (d t) (w t) y) :=
    (hd.and hu.prod_right_ae).mono (fun t ht =>
      (centered_formula ht.1 hY (w t)).ge.trans (centered_min ht.1 hY hE hMeasure ht.2))
  (integral_sub hT hTail).ge.trans <|
    (integral_mono_ae (hT.sub hTail) hu.integral_prod_left hComp).trans hs.le

/-- The exact value for the real-model exclusion. -/
theorem strip_formula {e : α → ℝ}
    (he : ∀ᵐ t ∂μ, e t ≠ 0) (hY : 0 ≤ Y)
    (hv : stripOK μ e (fun _ => 0) (center 0 Y))
    (hT : Integrable (fun t => total (e t)) μ)
    (hTail : Integrable (fun t => tail Y (e t)) μ) :
    (∫ y in center 0 Y, potential μ e (fun _ => 0) y) =
      (∫ t, total (e t) ∂μ) - ∫ t, tail Y (e t) ∂μ :=
  let hs := integral_integral_swap (f := fun t => logKernel (e t) 0) hv
  hs.symm.trans <| (integral_congr_ae
    (he.mono (fun _ ht => centered_formula ht hY 0))).trans (integral_sub hT hTail)
variable {β : Type*} [MeasurableSpace β] {ν : Measure β}
variable [SFinite ν]
/-- Section 3.1, the vertical hinge comparison at a fixed threshold a. -/
theorem vertical_hinge
    {d w : α → ℝ} {e : β → ℝ} {a Y : ℝ}
    (hd : ∀ᵐ t ∂μ, d t ≠ 0) (he : ∀ᵐ t ∂ν, e t ≠ 0)
    (convexOrder : ∀ k : ℝ → ℝ, ConvexOn ℝ univ k →
      (∫ t, k (d t) ∂μ) ≤ ∫ t, k (e t) ∂ν)
    (hY : 0 ≤ Y)
    (hMeasure : volume {y | potential μ d w y < a} = volume (center 0 Y))
    (hmu : Measurable (potential μ d w))
    (hmv : Measurable (potential ν e (fun _ => 0)))
    (hu : stripOK μ d w {y | potential μ d w y < a})
    (hv : stripOK ν e (fun _ => 0) (center 0 Y))
    (hT : Integrable (fun t => total (d t)) μ)
    (hT' : Integrable (fun t => total (e t)) ν)
    (hTail : Integrable (fun t => tail Y (d t)) μ)
    (hTail' : Integrable (fun t => tail Y (e t)) ν)
    (hDiff : Integrable (fun y => potential μ d w y - potential ν e (fun _ => 0) y))
    (hFull : (∫ y, potential μ d w y - potential ν e (fun _ => 0) y) =
      (∫ t, total (d t) ∂μ) - ∫ t, total (e t) ∂ν) :
    (∫ y, max (potential μ d w y) a - max (potential ν e (fun _ => 0) y) a) ≤ 0 :=
  let hLower := strip_lower hd hY (measurableSet_lt hmu measurable_const) hMeasure hu hT hTail
  let hExact := strip_formula he hY hv hT' hTail'
  let hConv := convexOrder (tail Y) (tail_convex hY)
  let hIntegral := hinge_le hmu hmv hMeasure hu.integral_prod_right hv.integral_prod_right hDiff
  hIntegral.trans (by linarith only [hFull, hLower, hExact, hConv])

#print axioms vertical_hinge
end
end CenteredExclusion

namespace CenteredExclusion
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {d w Y t R A : ℝ}

private lemma log_tangent (ht : 0 < t) (hR : 0 < R) :
    t * (Real.log t - Real.log R) - (t - R) ≤ (t - R) ^ 2 / R :=
  let hlog := (Real.log_div ht.ne' hR.ne').ge.trans (Real.log_le_sub_one_of_pos (div_pos ht hR))
  (sub_le_sub (mul_le_mul_of_nonneg_left hlog ht.le) le_rfl).trans
    (le_of_eq (by field_simp))

private lemma log_tangent_low (ht : 0 < t) (hR : 0 < R) :
    0 ≤ t * (Real.log t - Real.log R) - (t - R) :=
  let hlog := (Real.log_div hR.ne' ht.ne').ge.trans (Real.log_le_sub_one_of_pos (div_pos hR ht))
  let hmul := mul_le_mul_of_nonneg_left hlog ht.le
  by linarith only [hmul, mul_div_cancel₀ R ht.ne']

private lemma radial_log (d : ℝ) (ht : 0 < t) :
    0 ≤ t * (Real.log (d ^ 2 + t ^ 2) / 2 - Real.log t) ∧
      t * (Real.log (d ^ 2 + t ^ 2) / 2 - Real.log t) ≤ d ^ 2 / (2 * t) :=
  let ht2 := sq_pos_of_ne_zero ht.ne'
  let hdt := add_pos_of_nonneg_of_pos (sq_nonneg d) ht2
  let hbase := Real.log_le_log ht2 (le_add_of_nonneg_left (sq_nonneg d))
  let hex := (Real.log_div hdt.ne' ht2.ne').ge.trans
      (Real.log_le_sub_one_of_pos (div_pos hdt ht2))
  let hpow : Real.log (t ^ 2) = 2 * Real.log t :=
    (Real.log_pow _ _).trans (congrArg (fun n => n * Real.log t) (Nat.cast_ofNat (R := ℝ)))
  ⟨mul_nonneg ht.le (sub_nonneg.mpr ((le_div_iff₀ zero_lt_two).mpr
      ((mul_comm _ _).le.trans (hpow.ge.trans hbase)))),
    by
      field_simp at hex ⊢
      simpa only [hpow, add_sub_cancel_right] using hex⟩

private lemma atan_bound (d : ℝ) (ht : 0 < t) :
    |d * Real.arctan (d / t)| ≤ d ^ 2 / t :=
  (abs_mul ..).le.trans <|
    (mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs (abs_nonneg d)).trans <|
      le_of_eq (by rw [abs_div, abs_of_pos ht, ← mul_div_assoc, ← sq, sq_abs])

private def edge (d t : ℝ) :=
  t * (Real.log (d ^ 2 + t ^ 2) / 2) - t + d * Real.arctan (t / d)

private def line (R t : ℝ) := t * Real.log R - R

private lemma edge_error (hd : d ≠ 0) (hR : 0 < R) (ht : R / 2 ≤ t)
    (hdA : |d| ≤ A) (htA : |t - R| ≤ A) :
    |edge d t - line R t - total d / 2| ≤ 4 * (A ^ 2 / R) :=
  let htp := lt_of_lt_of_le (half_pos hR) ht
  let hd2 := sq_le_sq.mpr (hdA.trans (le_abs_self A))
  let ht2 := sq_le_sq.mpr (htA.trans (le_abs_self A))
  let hT := (log_tangent htp hR).trans (div_le_div_of_nonneg_right ht2 hR.le)
  let hT0 := log_tangent_low htp hR
  let hL := (radial_log d htp).2.trans
    ((div_le_div_of_nonneg_left (sq_nonneg d) hR ((div_le_iff₀' zero_lt_two).mp ht)).trans
      (div_le_div_of_nonneg_right hd2 hR.le))
  let hL0 := (radial_log d htp).1
  let hA := (atan_bound d htp).trans <|
    (div_le_div_of_nonneg_left (sq_nonneg d) (half_pos hR) ht).trans <|
      (div_le_div_of_nonneg_right hd2 (half_pos hR).le).trans <|
        (show A ^ 2 / (R / 2) = 2 * (A ^ 2 / R) from by ring).le
  let hA0 := abs_le.mp hA
  let ha := atan_complement hd htp
  show |t * (Real.log (d ^ 2 + t ^ 2) / 2) - t + d * Real.arctan (t / d) -
      (t * Real.log R - R) - total d / 2| ≤ 4 * (A ^ 2 / R) from
    abs_le.mpr ⟨by linarith only [hA0.2, ha, hL0, hT0, hT],
      by linarith only [hA0.1, ha, hL, hT]⟩

private lemma edge_odd (d t : ℝ) : edge d (-t) = -edge d t := by
  simp only [edge, neg_sq, neg_div, Real.arctan_neg]
  ring

private lemma symmetric_formula (hd : d ≠ 0) (hR : 0 < R) (w : ℝ) :
    (∫ y in center 0 R, logKernel d w y) = edge d (R - w) + edge d (R + w) :=
  let hab : 0 - R ≤ 0 + R :=
    (sub_le_self _ hR.le).trans (le_add_of_nonneg_right hR.le)
  let hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => primitive_deriv hd w y)
      ((kernel_continuous hd w).intervalIntegrable (0 - R) (0 + R))
  (integral_Icc_eq_integral_Ioc.trans (intervalIntegral.integral_of_le hab).symm).trans <|
    hI.trans (show edge d (0 + R - w) - edge d (0 - R - w) =
        edge d (R - w) + edge d (R + w) from
      by rw [zero_add, zero_sub, neg_sub_left, edge_odd, sub_neg_eq_add, add_comm w R])

def reference (R : ℝ) := 2 * R * Real.log R - 2 * R

private lemma edge_line (R w : ℝ) :
    line R (R - w) + line R (R + w) = reference R :=
  show (R - w) * Real.log R - R + ((R + w) * Real.log R - R) =
    2 * R * Real.log R - 2 * R from by ring

private lemma edge_bound_at (hd : d ≠ 0) (hR : 0 < R) (hAR : 2 * A ≤ R)
    (hdA : |d| ≤ A) (htA : |t - R| ≤ A) :
    |edge d t - line R t - total d / 2| ≤ 4 * (A ^ 2 / R) :=
  edge_error hd hR (by linarith only [(abs_le.mp htA).1, hAR]) hdA htA

/-- Uniform error for each shifted logarithmic source. -/
theorem source_error (hd : d ≠ 0) (hR : 0 < R) (hAR : 2 * A ≤ R)
    (hdA : |d| ≤ A) (hwA : |w| ≤ A) :
    |(∫ y in center 0 R, logKernel d w y) - reference R - total d| ≤ 8 * (A ^ 2 / R) :=
  let hm : |R - w - R| ≤ A :=
    ((congrArg abs (sub_sub_cancel_left R w)).trans (abs_neg _)).le.trans hwA
  let hp : |R + w - R| ≤ A :=
    (congrArg abs (add_sub_cancel_left R w)).le.trans hwA
  let h₁ := abs_le.mp (edge_bound_at hd hR hAR hdA hm)
  let h₂ := abs_le.mp (edge_bound_at hd hR hAR hdA hp)
  let hi := symmetric_formula hd hR w
  let hl := edge_line R w
  abs_le.mpr ⟨by linarith only [h₁.1, h₂.1, hi, hl], by linarith only [h₁.2, h₂.2, hi, hl]⟩

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {d w : α → ℝ}

/-- The mass times the common divergent term has been removed before
taking the limit. -/
def renormalized (μ : Measure α) (d w : α → ℝ) (R : ℝ) :=
  (∫ y in center 0 R, potential μ d w y) - μ.real univ • reference R

theorem mixture_bound
    (hR : 0 < R) (hAR : 2 * A ≤ R) (hd : ∀ᵐ t ∂μ, d t ≠ 0)
    (hB : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A)
    (hu : stripOK μ d w (center 0 R))
    (hT : Integrable (fun t => total (d t)) μ) :
    ‖renormalized μ d w R - (∫ t, total (d t) ∂μ)‖ ≤
      8 * (A ^ 2 / R) * μ.real univ :=
  let q := fun t => ∫ y in center 0 R, logKernel (d t) (w t) y
  let iq : Integrable q μ := hu.integral_prod_left
  let ic : Integrable (fun _ => reference R) μ := integrable_const _
  let hs : (∫ t, q t ∂μ) = ∫ y in center 0 R, potential μ d w y :=
    integral_integral_swap (f := fun t => logKernel (d t) (w t)) hu
  let hx : (∫ t, q t - reference R ∂μ) = renormalized μ d w R :=
    (integral_sub iq ic).trans (congrArg₂ (· - ·) hs (integral_const (reference R)))
  let hy : (∫ t, q t - reference R - total (d t) ∂μ) =
      renormalized μ d w R - (∫ t, total (d t) ∂μ) :=
    (integral_sub (iq.sub ic) hT).trans (congrArg (· - (∫ t, total (d t) ∂μ)) hx)
  let hb : ∀ᵐ t ∂μ, ‖q t - reference R - total (d t)‖ ≤ 8 * (A ^ 2 / R) :=
    (hd.and hB).mono (fun _ ht => source_error ht.1 hR hAR ht.2.1 ht.2.2)
  (congrArg norm hy).ge.trans (norm_integral_le_of_norm_le_const hb)

theorem mixture_limit
    (hd : ∀ᵐ t ∂μ, d t ≠ 0) (hB : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A)
    (hu : ∀ R, stripOK μ d w (center 0 R))
    (hT : Integrable (fun t => total (d t)) μ) :
    Tendsto (renormalized μ d w) atTop (𝓝 (∫ t, total (d t) ∂μ)) :=
  let hdiv : Tendsto (fun R : ℝ => A ^ 2 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  let hlim : Tendsto (fun R : ℝ => 8 * (A ^ 2 / R) * μ.real univ) atTop (𝓝 0) :=
    (show 8 * (0 : ℝ) * μ.real univ = 0 from by simp) ▸
      (hdiv.const_mul 8).mul_const (μ.real univ)
  let herr : ∀ᶠ R : ℝ in atTop, ‖renormalized μ d w R - (∫ t, total (d t) ∂μ)‖ ≤
      8 * (A ^ 2 / R) * μ.real univ :=
    ((eventually_gt_atTop 0).and (eventually_ge_atTop (2 * A))).mono
      (fun R h => mixture_bound h.1 h.2 hd hB (hu R) hT)
  tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' herr hlim)

end

private lemma whole_line {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun R : ℝ => ∫ y in center 0 R, f y) atTop (𝓝 (∫ y, f y)) :=
  let hmono : Monotone (center 0) :=
    fun _ _ hab _ hy => center_iff.mpr ((center_iff.mp hy).trans hab)
  let hall : (⋃ R, center 0 R) = univ :=
    eq_univ_of_forall (fun y => mem_iUnion.mpr ⟨|y - 0|, center_iff.mpr le_rfl⟩)
  let hlim := tendsto_setIntegral_of_monotone (s := center 0) (fun _ => measurableSet_Icc) hmono
    (hf.integrableOn (s := ⋃ R, center 0 R))
  by simpa only [hall, setIntegral_univ] using hlim

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Only the difference is assumed integrable on the whole column.
The equality of total masses cancels the divergent reference terms. -/
theorem whole_difference
    {d w : α → ℝ} {e z : β → ℝ}
    (hd : ∀ᵐ t ∂μ, d t ≠ 0) (he : ∀ᵐ t ∂ν, e t ≠ 0)
    (hB : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A)
    (hB' : ∀ᵐ t ∂ν, |e t| ≤ A ∧ |z t| ≤ A)
    (hmass : μ.real univ = ν.real univ)
    (hu : ∀ R, stripOK μ d w (center 0 R))
    (hv : ∀ R, stripOK ν e z (center 0 R))
    (hT : Integrable (fun t => total (d t)) μ)
    (hT' : Integrable (fun t => total (e t)) ν)
    (hDiff : Integrable (fun y => potential μ d w y - potential ν e z y)) :
    (∫ y, potential μ d w y - potential ν e z y) =
      (∫ t, total (d t) ∂μ) - ∫ t, total (e t) ∂ν :=
  let hlim := (mixture_limit hd hB hu hT).sub (mixture_limit he hB' hv hT')
  let hswap (R : ℝ) : renormalized μ d w R - renormalized ν e z R =
      ∫ y in center 0 R, potential μ d w y - potential ν e z y :=
    (show renormalized μ d w R - renormalized ν e z R =
        (∫ y in center 0 R, potential μ d w y) - ∫ y in center 0 R, potential ν e z y from
      by rw [renormalized, renormalized, hmass, sub_sub_sub_cancel_right]).trans <|
        (integral_sub (hu R).integral_prod_right (hv R).integral_prod_right).symm
  tendsto_nhds_unique (whole_line hDiff) (hlim.congr' (Eventually.of_forall hswap))

private lemma convex_integrable {d : α → ℝ} {k : ℝ → ℝ}
    (hmd : Measurable d) (hB : ∀ᵐ t ∂μ, |d t| ≤ A) (hk : ConvexOn ℝ univ k) :
    Integrable (fun t => k (d t)) μ :=
  let hc : Continuous k := continuousOn_univ.mp (hk.continuousOn isOpen_univ)
  (isCompact_Icc (a := -A) (b := A)).exists_bound_of_continuousOn hc.continuousOn |>.elim
    (fun C hC => Integrable.of_bound (hc.measurable.comp hmd).aestronglyMeasurable C
      (hB.mono (fun t ht => hC (d t) (abs_le.mp ht))))

lemma total_integrable {d : α → ℝ}
    (hmd : Measurable d) (hB : ∀ᵐ t ∂μ, |d t| ≤ A) :
    Integrable (fun t => total (d t)) μ :=
  convex_integrable hmd hB ((convexOn_norm convex_univ).smul Real.pi_pos.le)

lemma measurable_potential {d w : α → ℝ}
    (hmd : Measurable d) (hmw : Measurable w) : Measurable (potential μ d w) :=
  let hm : Measurable (fun z : α × ℝ => logKernel (d z.1) (w z.1) z.2) :=
    (((hmd.comp measurable_fst).pow_const 2).add
      ((measurable_snd.sub (hmw.comp measurable_fst)).pow_const 2)).log.div_const 2
  (hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

private lemma center_same_volume {E : Set ℝ} (hE : volume E ≠ ⊤) :
    volume E = volume (center 0 ((volume E).toReal / 2)) :=
  (ENNReal.ofReal_toReal hE).symm.trans <|
    (congrArg ENNReal.ofReal
      (show (volume E).toReal =
        0 + (volume E).toReal / 2 - (0 - (volume E).toReal / 2) from by ring)).trans
      Real.volume_Icc.symm

/-- The vertical comparison. The compact bounds apply separately to the two
finite measures, with horizontal coordinates d and e measured relative to
the fixed column and vertical displacement w for the first measure. -/
theorem comparison
    {d w : α → ℝ} {e : β → ℝ}
    (hmd : Measurable d) (hmw : Measurable w) (hme : Measurable e)
    (hd : ∀ᵐ t ∂μ, d t ≠ 0) (he : ∀ᵐ t ∂ν, e t ≠ 0)
    (hA : 0 ≤ A) (hB : ∀ᵐ t ∂μ, |d t| ≤ A ∧ |w t| ≤ A)
    (hB' : ∀ᵐ t ∂ν, |e t| ≤ A)
    (hmass : μ.real univ = ν.real univ)
    (convexOrder : ∀ k : ℝ → ℝ, ConvexOn ℝ univ k →
      (∫ t, k (d t) ∂μ) ≤ ∫ t, k (e t) ∂ν)
    (hu : ∀ R, stripOK μ d w (center 0 R))
    (hv : ∀ R, stripOK ν e (fun _ => 0) (center 0 R))
    (hDiff : Integrable (fun y => potential μ d w y - potential ν e (fun _ => 0) y))
    (hsub : ∀ a, ∃ R, {y | potential μ d w y < a} ⊆ center 0 R)
    (a : ℝ) :
    (∫ y, max (potential μ d w y) a - max (potential ν e (fun _ => 0) y) a) ≤ 0 :=
  let hB₁ := hB.mono (fun _ h => h.1)
  let hB₂ : ∀ᵐ t ∂ν, |e t| ≤ A ∧ |(0 : ℝ)| ≤ A :=
    hB'.mono (fun _ h => ⟨h, (abs_zero).le.trans hA⟩)
  let i₁ := total_integrable hmd hB₁
  let i₂ := total_integrable hme hB'
  let hFull := whole_difference hd he hB hB₂ hmass hu hv i₁ i₂ hDiff
  let E := {y | potential μ d w y < a}
  let Y := (volume E).toReal / 2
  let hY : 0 ≤ Y := div_nonneg ENNReal.toReal_nonneg zero_le_two
  (hsub a).elim (fun R hR =>
    let hfin : volume E ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hR) isCompact_Icc.measure_lt_top).ne
    let iE : stripOK μ d w E := (hu R).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono_set _ hR))
    vertical_hinge hd he convexOrder hY (center_same_volume hfin)
      (measurable_potential hmd hmw) (measurable_potential hme measurable_const)
      iE (hv Y) i₁ i₂ (convex_integrable hmd hB₁ (tail_convex hY))
      (convex_integrable hme hB' (tail_convex hY)) hDiff hFull)

#print axioms source_error
#print axioms whole_difference
#print axioms comparison
end
end CenteredExclusion

/-!
# A vertical convexity lemma for the Dirichlet comparison

Local calculation for the proposed proof of Erdős 509.
The data below are derivatives on a fixed vertical column in the (x,s) chart.
The existence and regularity of that chart, the obstacle problem, and the Green
boundary formulas are analytic inputs.
-/

namespace CoveringAction
open Set

noncomputable section

/-- Values along an active column. Here A = F_x, H = F_s, X = F_xx,
K = F_xs, Y = F_ss, T = F_xxs, q = Q_xx and b = B_x.
The last three hypotheses encode differentiated primitive equations and the
harmonicity of the two functions v and F(x,v(x,y)). The functions dx and dy
are the partial derivatives of v evaluated on the chart. -/
structure Column (lo : ℝ) where
  A : ℝ → ℝ
  H : ℝ → ℝ
  X : ℝ → ℝ
  K : ℝ → ℝ
  Y : ℝ → ℝ
  T : ℝ → ℝ
  q : ℝ → ℝ
  b : ℝ → ℝ
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  dA : ∀ s ∈ Ici lo, HasDerivAt A (K s) s
  dH : ∀ s ∈ Ici lo, HasDerivAt H (Y s) s
  dX : ∀ s ∈ Ici lo, HasDerivAt X (T s) s
  dq : ∀ s ∈ Ici lo, HasDerivAt q (2 * K s ^ 2 + 2 * H s * T s) s
  db : ∀ s ∈ Ici lo, HasDerivAt b (2 * X s * H s + 2 * A s * K s - q s) s
  trace : ∀ s ∈ Ici lo, X s + 2 * K s * dx s + Y s * (dx s ^ 2 + dy s ^ 2) = 0

namespace Column
variable {lo : ℝ} (c : Column lo)

def action (s : ℝ) : ℝ := c.A s * c.A s - c.b s
def slope (s : ℝ) : ℝ := -2 * (c.X s * c.H s) + c.q s
def curvature (s : ℝ) : ℝ :=
  2 * ((c.K s + c.dx s * c.Y s) ^ 2 + (c.dy s * c.Y s) ^ 2)

theorem slope_deriv (s : ℝ) (hs : s ∈ Ici lo) :
    HasDerivAt c.slope (c.curvature s) s :=
  ((((c.dX s hs).mul (c.dH s hs)).const_mul (-2)).add (c.dq s hs)).congr_deriv
    (show -2 * (c.T s * c.H s + c.X s * c.Y s) +
        (2 * c.K s ^ 2 + 2 * c.H s * c.T s) =
        2 * ((c.K s + c.dx s * c.Y s) ^ 2 + (c.dy s * c.Y s) ^ 2) from
      by linear_combination -2 * c.Y s * c.trace s hs)

theorem action_deriv (s : ℝ) (hs : s ∈ Ici lo) :
    HasDerivAt c.action (c.slope s) s :=
  (((c.dA s hs).mul (c.dA s hs)).sub (c.db s hs)).congr_deriv
    (show c.K s * c.A s + c.A s * c.K s -
        (2 * c.X s * c.H s + 2 * c.A s * c.K s - c.q s) =
        -2 * (c.X s * c.H s) + c.q s from by ring)

theorem curvature_nonneg (s : ℝ) : 0 ≤ c.curvature s :=
  mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem action_continuous : ContinuousOn c.action (Ici lo) :=
  fun s hs => (c.action_deriv s hs).continuousAt.continuousWithinAt

theorem convex_active : ConvexOn ℝ (Ici lo) c.action :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici lo) (f' := c.slope)
    (f'' := c.curvature) c.action_continuous
    (fun s hs => (c.action_deriv s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => (c.slope_deriv s (interior_subset hs)).hasDerivWithinAt)
    (fun s _ => c.curvature_nonneg s)

theorem slope_monotone : MonotoneOn c.slope (Ici lo) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici lo) (f' := c.curvature)
    (fun s hs => (c.slope_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (c.slope_deriv s (interior_subset hs)).hasDerivWithinAt)
    (fun s _ => c.curvature_nonneg s)

theorem action_monotone (start : 0 ≤ c.slope lo) : MonotoneOn c.action (Ici lo) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici lo) (f' := c.slope)
    c.action_continuous
    (fun s hs => (c.action_deriv s (interior_subset hs)).hasDerivWithinAt)
    (fun _ hs => start.trans
      (c.slope_monotone (le_refl lo) (interior_subset hs) (interior_subset hs)))

/-- Twice differentiating F(x,V(x)) and Q(x,V(x)) along the lower graph.
Here d = V' and e = V''. -/
theorem slope_at_graph (d e : ℝ)
    (fGraph : c.X lo + 2 * c.K lo * d + c.Y lo * d ^ 2 + c.H lo * e = 0)
    (qGraph : c.q lo + 4 * c.H lo * c.K lo * d +
      2 * c.H lo * c.Y lo * d ^ 2 + (c.H lo) ^ 2 * e = 0) :
    c.slope lo = (c.H lo) ^ 2 * e :=
  show -2 * (c.X lo * c.H lo) + c.q lo = (c.H lo) ^ 2 * e from
    by linear_combination qGraph - 2 * c.H lo * fGraph

theorem value_at_graph (d : ℝ)
    (fZero : c.A lo + c.H lo * d = 0)
    (bZero : c.b lo + (2 * c.A lo * c.H lo + c.H lo ^ 2 * d) * d = 0) :
    c.action lo = 0 :=
  show c.A lo * c.A lo - c.b lo = 0 from
    by linear_combination (c.A lo + c.H lo * d) * fZero - bZero

theorem image_clamp :
    (fun t : ℝ => max lo t) '' (univ : Set ℝ) = Ici lo :=
  Set.ext (fun t => Iff.intro
    (fun ⟨x, _, hx⟩ => hx ▸ le_max_left lo x)
    (fun ht => ⟨t, mem_univ t, max_eq_right ht⟩))

theorem convex_clamp (start : 0 ≤ c.slope lo) :
    ConvexOn ℝ univ (fun s => c.action (max lo s)) :=
  let cut := fun s : ℝ => max lo s
  let hcut : ConvexOn ℝ univ cut :=
    (convexOn_const lo (convex_univ (𝕜 := ℝ))).sup (convexOn_id convex_univ)
  let hrange : cut '' univ = Ici lo := image_clamp
  let haction : ConvexOn ℝ (cut '' univ) c.action := hrange.symm ▸ c.convex_active
  let hmono : MonotoneOn c.action (cut '' univ) := hrange.symm ▸ c.action_monotone start
  haction.comp hcut hmono

/-- Convexity after extending by zero. All derivatives at lo come from
the smoothly continued active branch, as in the analytic chart of the proof. -/
theorem convex_zero_extension (d e : ℝ) (he : 0 ≤ e)
    (fZero : c.A lo + c.H lo * d = 0)
    (bZero : c.b lo + (2 * c.A lo * c.H lo + c.H lo ^ 2 * d) * d = 0)
    (fGraph : c.X lo + 2 * c.K lo * d + c.Y lo * d ^ 2 + c.H lo * e = 0)
    (qGraph : c.q lo + 4 * c.H lo * c.K lo * d +
      2 * c.H lo * c.Y lo * d ^ 2 + (c.H lo) ^ 2 * e = 0) :
    ConvexOn ℝ univ (fun s => if s < lo then 0 else c.action s) :=
  let hs : 0 ≤ c.slope lo := (c.slope_at_graph d e fGraph qGraph).symm ▸
    mul_nonneg (sq_nonneg (c.H lo)) he
  (c.convex_clamp hs).congr (fun s _ => if h : s < lo then
    (congrArg c.action (max_eq_left h.le)).trans
      ((c.value_at_graph d fZero bZero).trans (ite_eq_left h).symm)
    else (congrArg c.action (max_eq_right (le_of_not_gt h))).trans (ite_eq_right h).symm)

end Column

/-- Pointwise energy decomposition. The input w is harmonic and has
gradient (wx, wy). Write A = F_x, H = F_s, qx = Q_x and bx = B_x.
Here Q_s = H² and B_s = 2 A H − Q_x are substituted before expansion. -/
theorem divergence_identity (A H qx bx wx wy : ℝ) :
    (A + H * wx) ^ 2 + (H * wy) ^ 2 =
      (qx + H ^ 2 * wx) * wx + (H ^ 2 * wy) * wy +
        (bx + (2 * A * H - qx) * wx) + (A ^ 2 - bx) := by
  ring

#print axioms Column.slope_deriv
#print axioms Column.action_deriv
#print axioms Column.convex_active
#print axioms Column.convex_zero_extension
#print axioms divergence_identity

end
end CoveringAction

/-!
# Integrating a vertical hinge comparison
The two original potentials need not be integrable. Only their difference is.
The finite measure below represents the variation of the derivative of the
convex function on the column. The final section constructs this measure from the
column derivatives. The hinge comparison is checked in the first part of this file.
-/

namespace CoveringAction
open MeasureTheory Set

noncomputable section

variable {μ : Measure ℝ} {u v : ℝ → ℝ}

/-- Use max (u y) a rather than its translate by -a, since the same constant
is subtracted in the second term. -/
def hingeDifference (u v : ℝ → ℝ) (y a : ℝ) := max (u y) a - max (v y) a

theorem hinge_integrable (hu : Measurable u) (hv : Measurable v)
    (hd : Integrable (fun y => u y - v y) μ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (hingeDifference u v)) (μ.prod ν) :=
  let h₁ : Measurable (fun z : ℝ × ℝ => max (u z.1) z.2) :=
    (hu.comp measurable_fst).max measurable_snd
  let h₂ : Measurable (fun z : ℝ × ℝ => max (v z.1) z.2) :=
    (hv.comp measurable_fst).max measurable_snd
  (hd.comp_fst ν).mono (h₁.sub h₂).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => show
      ‖max (u z.1) z.2 - max (v z.1) z.2‖ ≤ ‖u z.1 - v z.1‖ from
      by simpa only [Real.norm_eq_abs] using abs_max_sub_max_le_abs (u z.1) (v z.1) z.2))

variable [SFinite μ]

/-- Transfer a family of hinge comparisons to differences of values of a
function J. The optional linear term must have nonpositive integrated
contribution (in the application the coefficient or the integral is zero). -/
theorem integral_transfer (hu : Measurable u) (hv : Measurable v)
    (hd : Integrable (fun y => u y - v y) μ)
    (compare : ∀ a : ℝ, (∫ y, hingeDifference u v y a ∂μ) ≤ 0)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (L : ℝ)
    (affine : L * (∫ y, u y - v y ∂μ) ≤ 0) (J : ℝ → ℝ)
    (repr : ∀ y, J (u y) - J (v y) =
      L * (u y - v y) + ∫ a, hingeDifference u v y a ∂ν) :
    Integrable (fun y => J (u y) - J (v y)) μ ∧
      (∫ y, J (u y) - J (v y) ∂μ) ≤ 0 :=
  let hh := hinge_integrable hu hv hd ν
  let hL := hd.const_mul L
  let hJ : Integrable (fun y => ∫ a, hingeDifference u v y a ∂ν) μ :=
    hh.integral_prod_left
  let hswap := integral_integral_swap (f := hingeDifference u v) hh
  let h₁ : (∫ y, L * (u y - v y) ∂μ) ≤ 0 :=
    le_trans (le_of_eq (integral_const_mul L _)) affine
  let h₂ : (∫ y, ∫ a, hingeDifference u v y a ∂ν ∂μ) ≤ 0 :=
    le_trans (le_of_eq hswap) (integral_nonpos (fun a => compare a))
  ⟨(hL.add hJ).congr (Filter.Eventually.of_forall (fun y => (repr y).symm)),
    le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall repr)))
      (le_trans (le_of_eq (integral_add hL hJ)) (add_nonpos h₁ h₂))⟩

#print axioms hinge_integrable
#print axioms integral_transfer

end
end CoveringAction

/-!
# From the column equations and hinge inequalities to the energy integrand

The only estimate at infinity used below is an upper bound for the
active slope. The curvature measure is constructed here.
-/

namespace CoveringAction.Column
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {lo : ℝ} (c : Column lo)

theorem curvature_integrable (hb : BddAbove (c.slope '' Ici lo)) :
    IntegrableOn c.curvature (Ioi lo) :=
  let g := fun t : ℝ => c.slope (max lo t)
  let hm : Monotone g := fun s t hst =>
    c.slope_monotone (le_max_left lo s) (le_max_left lo t) (max_le_max_left lo hst)
  let hsub : range g ⊆ c.slope '' Ici lo := fun _ ⟨t, ht⟩ =>
    ⟨max lo t, le_max_left lo t, ht⟩
  let hlim := (tendsto_atTop_ciSup hm (hb.mono hsub)).congr'
    ((eventually_ge_atTop lo).mono (fun _ ht => congrArg c.slope (max_eq_right ht)))
  integrableOn_Ioi_deriv_of_nonneg' c.slope_deriv (fun t _ => c.curvature_nonneg t) hlim

def curvatureLaw : Measure ℝ :=
  (volume.restrict (Ioi lo)).withDensity (fun a => ENNReal.ofReal (c.curvature a))

theorem finite_law (hb : BddAbove (c.slope '' Ici lo)) : IsFiniteMeasure c.curvatureLaw :=
  isFiniteMeasure_withDensity_ofReal (c.curvature_integrable hb).2

/-- Integrate the derivative of J(a) + J'(a) (t - a) from lo to t. -/
def tangent (t a : ℝ) := c.action a + c.slope a * (t - a)

lemma tangent_deriv (t a : ℝ) (ha : lo ≤ a) :
    HasDerivAt (c.tangent t) (c.curvature a * (t - a)) a :=
  ((c.action_deriv a ha).add
    ((c.slope_deriv a ha).mul ((hasDerivAt_id' a).const_sub t))).congr_deriv
    (show c.slope a + (c.curvature a * (t - a) + c.slope a * -1) =
        c.curvature a * (t - a) from by ring)

lemma tangent_integral (hb : BddAbove (c.slope '' Ici lo)) {t : ℝ} (ht : lo ≤ t) :
    (∫ a in Ioc lo t, c.curvature a * (t - a)) =
      c.action t - (c.action lo + c.slope lo * (t - lo)) :=
  let hi : IntegrableOn c.curvature (Ioc lo t) :=
    (c.curvature_integrable hb).mono_set Ioc_subset_Ioi_self
  let ii : IntervalIntegrable c.curvature volume lo t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi
  let hc : IntegrableOn c.curvature (Icc lo t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp ii
  let hcont : Continuous (fun a : ℝ => t - a) := continuous_const.sub continuous_id
  let hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (hc.mul_continuousOn hcont.continuousOn isCompact_Icc)
  let hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := c.tangent t) (fun a ha => c.tangent_deriv t a
      (show a ∈ Icc lo t from (uIcc_of_le ht) ▸ ha).1) hi'
  (intervalIntegral.integral_of_le ht).symm.trans (hFTC.trans
    (congrArg (fun z => z - c.tangent t lo)
      (show c.tangent t t = c.action t from by simp only [tangent, sub_self, mul_zero, add_zero])))

def kernel (lo t a : ℝ) := max t a - max lo a

lemma kernel_density (t a : ℝ) (ha : lo < a) :
    (ENNReal.ofReal (c.curvature a)).toReal • kernel lo t a =
      (Iic t).indicator (fun r => c.curvature r * (t - r)) a :=
  let hprod : (ENNReal.ofReal (c.curvature a)).toReal • kernel lo t a =
      c.curvature a * (max t a - a) :=
    congrArg₂ (· * ·) (ENNReal.toReal_ofReal (c.curvature_nonneg a))
      (congrArg (fun z => max t a - z) (max_eq_right ha.le))
  if hat : a ≤ t then
    hprod.trans ((congrArg (fun z => c.curvature a * (z - a)) (max_eq_left hat)).trans
      (indicator_of_mem (show a ∈ Iic t from hat) (fun r => c.curvature r * (t - r))).symm)
  else
    hprod.trans ((show c.curvature a * (max t a - a) = 0 from
      by rw [max_eq_right (le_of_not_ge hat), sub_self, mul_zero]).trans
        (indicator_of_notMem (show a ∉ Iic t from hat) (fun r => c.curvature r * (t - r))).symm)

theorem representation (hb : BddAbove (c.slope '' Ici lo)) {t : ℝ} (ht : lo ≤ t) :
    (∫ a, kernel lo t a ∂c.curvatureLaw) =
      c.action t - (c.action lo + c.slope lo * (t - lo)) :=
  let hm := (c.curvature_integrable hb).1.aemeasurable.ennreal_ofReal
  let he := integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (kernel lo t)
  let hI : Ioi lo ∩ Iic t = Ioc lo t := Ioi_inter_Iic
  he.trans <| (setIntegral_congr_fun measurableSet_Ioi (fun a ha => c.kernel_density t a ha)).trans <|
    (setIntegral_indicator measurableSet_Iic).trans <|
      (congrArg (fun s => ∫ a in s, c.curvature a * (t-a)) hI).trans <|
        c.tangent_integral hb ht

lemma kernel_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (lo t : ℝ) :
    Integrable (kernel lo t) ν :=
  let h₁ : Continuous (kernel lo t) :=
    (continuous_const.max continuous_id).sub (continuous_const.max continuous_id)
  Integrable.of_bound h₁.aestronglyMeasurable |t-lo|
    (Eventually.of_forall (fun a => abs_max_sub_max_le_abs t lo a))

theorem difference (hb : BddAbove (c.slope '' Ici lo)) {t r : ℝ}
    (ht : lo ≤ t) (hr : lo ≤ r) :
    c.action t - c.action r = c.slope lo * (t-r) +
      ∫ a, max t a - max r a ∂c.curvatureLaw :=
  letI : IsFiniteMeasure c.curvatureLaw := c.finite_law hb
  let hk (a : ℝ) : max t a - max r a = kernel lo t a - kernel lo r a :=
    (sub_sub_sub_cancel_right (max t a) (max r a) (max lo a)).symm
  let hs := (integral_congr_ae (μ := c.curvatureLaw) (Eventually.of_forall hk)).trans
    ((integral_sub (kernel_integrable _ lo t) (kernel_integrable _ lo r)).trans
      (congrArg₂ (· - ·) (c.representation hb ht) (c.representation hb hr)))
  let h : c.action t - c.action r = c.slope lo * (t-r) +
      ((c.action t - (c.action lo + c.slope lo * (t-lo))) -
      (c.action r - (c.action lo + c.slope lo * (r-lo)))) := by ring
  h.trans (congrArg (fun z => c.slope lo * (t-r) + z) hs.symm)

variable {μ : Measure ℝ} [SFinite μ] {u v : ℝ → ℝ}

theorem transfer (hb : BddAbove (c.slope '' Ici lo)) (hu : Measurable u)
    (hv : Measurable v) (hd : Integrable (fun y => u y - v y) μ)
    (htu : ∀ y, lo ≤ u y) (htv : ∀ y, lo ≤ v y)
    (hcompare : ∀ a : ℝ, (∫ y, max (u y) a - max (v y) a ∂μ) ≤ 0)
    (haff : c.slope lo * (∫ y, u y - v y ∂μ) ≤ 0) :
    Integrable (fun y => c.action (u y) - c.action (v y)) μ ∧
      (∫ y, c.action (u y) - c.action (v y) ∂μ) ≤ 0 :=
  letI : IsFiniteMeasure c.curvatureLaw := c.finite_law hb
  integral_transfer hu hv hd hcompare c.curvatureLaw (c.slope lo) haff c.action
    (fun y => c.difference hb (htu y) (htv y))

/-- Use outside the slit. There the affine part cancels by integration. -/
theorem exterior (hb : BddAbove (c.slope '' Ici lo)) (hu : Measurable u)
    (hv : Measurable v) (hd : Integrable (fun y => u y - v y) μ)
    (htu : ∀ y, lo ≤ u y) (htv : ∀ y, lo ≤ v y)
    (hcompare : ∀ a : ℝ, (∫ y, max (u y) a - max (v y) a ∂μ) ≤ 0)
    (heq : (∫ y, u y - v y ∂μ) = 0) :
    Integrable (fun y => c.action (u y) - c.action (v y)) μ ∧
      (∫ y, c.action (u y) - c.action (v y) ∂μ) ≤ 0 :=
  c.transfer hb hu hv hd htu htv hcompare
    ((congrArg (fun z => c.slope lo * z) heq).trans (mul_zero _)).le

def extended (t : ℝ) := if t < lo then 0 else c.action t

lemma extended_eq (h : c.action lo = 0) (t : ℝ) :
    c.action (max t lo) = c.extended t :=
  if ht : t < lo then
    (congrArg c.action (max_eq_right ht.le)).trans (h.trans (ite_eq_left ht).symm)
  else (congrArg c.action (max_eq_left (le_of_not_gt ht))).trans (ite_eq_right ht).symm

/-- Use inside the slit. This includes the graph junction. -/
theorem interior (hb : BddAbove (c.slope '' Ici lo)) (hu : Measurable u)
    (hv : Measurable v) (hd : Integrable (fun y => u y - v y) μ)
    (hcompare : ∀ a : ℝ, (∫ y, max (u y) a - max (v y) a ∂μ) ≤ 0)
    (d e : ℝ) (he : 0 ≤ e)
    (fZero : c.A lo + c.H lo * d = 0)
    (bZero : c.b lo + (2 * c.A lo * c.H lo + c.H lo ^ 2 * d) * d = 0)
    (fGraph : c.X lo + 2 * c.K lo * d + c.Y lo * d ^ 2 + c.H lo * e = 0)
    (qGraph : c.q lo + 4 * c.H lo * c.K lo * d +
      2 * c.H lo * c.Y lo * d ^ 2 + (c.H lo) ^ 2 * e = 0) :
    Integrable (fun y => c.extended (u y) - c.extended (v y)) μ ∧
      (∫ y, c.extended (u y) - c.extended (v y) ∂μ) ≤ 0 :=
  let u' := fun y => max (u y) lo
  let v' := fun y => max (v y) lo
  let hu' : Measurable u' := hu.max measurable_const
  let hv' : Measurable v' := hv.max measurable_const
  let hd' : Integrable (fun y => u' y - v' y) μ :=
    hd.mono (hu'.sub hv').aestronglyMeasurable (Eventually.of_forall
      (fun y => abs_max_sub_max_le_abs (u y) (v y) lo))
  let hcomp' (a : ℝ) : (∫ y, max (u' y) a - max (v' y) a ∂μ) ≤ 0 :=
    (integral_congr_ae (μ := μ) (Eventually.of_forall (fun y =>
      congrArg₂ (· - ·) (max_assoc (u y) lo a) (max_assoc (v y) lo a)))).trans_le
        (hcompare (max lo a))
  let hs : 0 ≤ c.slope lo := (c.slope_at_graph d e fGraph qGraph).symm ▸
    mul_nonneg (sq_nonneg (c.H lo)) he
  let htr := c.transfer hb hu' hv' hd' (fun y => le_max_right (u y) lo)
    (fun y => le_max_right (v y) lo) hcomp' (mul_nonpos_of_nonneg_of_nonpos hs (hcompare lo))
  let hext := c.extended_eq (c.value_at_graph d fZero bZero)
  let hsame : (fun y => c.action (u' y) - c.action (v' y)) =
      (fun y => c.extended (u y) - c.extended (v y)) :=
    funext (fun y => congrArg₂ (· - ·) (hext (u y)) (hext (v y)))
  ⟨hsame ▸ htr.1, (congrArg (fun f => ∫ y, f y ∂μ) hsame).symm.trans_le htr.2⟩

#print axioms curvature_integrable
#print axioms representation
#print axioms exterior
#print axioms interior

end
end CoveringAction.Column

/-!
# From the two source measures to the local numerical bound

This section combines the preceding lemmas. The source measures are fixed
throughout, and x ranges over all vertical columns. Analytic hypotheses
in the paper are explicit below, including the existence of suitable column
data, integrability and the divergence and Green boundary identities.
There is no construction here of an equilibrium measure or a Green function.
-/

namespace LocalComparison

open Set MeasureTheory Filter CenteredExclusion CoveringAction
open scoped Topology
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}

/-- X and W are the planar coordinates, T the real coordinate.
Both laws have horizontal support in the normalized interval. -/
structure Sources (μ : Measure α) (ν : Measure β) where
  X : α → ℝ
  W : α → ℝ
  T : β → ℝ
  mx : Measurable X
  mw : Measurable W
  mt : Measurable T
  bound : ℝ
  nonneg : 0 ≤ bound
  bx : ∀ᵐ t ∂μ, |X t| ≤ 1
  bw : ∀ᵐ t ∂μ, |W t| ≤ bound
  bt : ∀ᵐ t ∂ν, |T t| ≤ 1
  ax : ∀ x : ℝ, ∀ᵐ t ∂μ, x ≠ X t
  at' : ∀ x : ℝ, ∀ᵐ t ∂ν, x ≠ T t
  mass : μ.real univ = ν.real univ
  order : ∀ k : ℝ → ℝ, ConvexOn ℝ univ k →
    (∫ t, k (X t) ∂μ) ≤ ∫ t, k (T t) ∂ν

namespace Sources

variable (p : Sources μ ν)

def d (x : ℝ) (t : α) : ℝ := x - p.X t
def e (x : ℝ) (t : β) : ℝ := x - p.T t
def u (x : ℝ) : ℝ → ℝ := potential μ (p.d x) p.W
def v (x : ℝ) : ℝ → ℝ := potential ν (p.e x) (fun _ => 0)
def A (x : ℝ) : ℝ := |x| + 1 + p.bound

lemma hA (x : ℝ) : 0 ≤ p.A x :=
  add_nonneg (add_nonneg (abs_nonneg _) zero_le_one) p.nonneg

lemma hmd (x : ℝ) : Measurable (p.d x) := measurable_const.sub p.mx
lemma hme (x : ℝ) : Measurable (p.e x) := measurable_const.sub p.mt

lemma hd (x : ℝ) : ∀ᵐ t ∂μ, p.d x t ≠ 0 :=
  (p.ax x).mono (fun _ h => sub_ne_zero.mpr h)
lemma he (x : ℝ) : ∀ᵐ t ∂ν, p.e x t ≠ 0 :=
  (p.at' x).mono (fun _ h => sub_ne_zero.mpr h)

lemma bd (x : ℝ) : ∀ᵐ t ∂μ, |p.d x t| ≤ p.A x ∧ |p.W t| ≤ p.A x :=
  (p.bx.and p.bw).mono (fun t h =>
    ⟨(abs_sub x (p.X t)).trans ((add_le_add_right h.1 |x|).trans
      (le_add_of_nonneg_right p.nonneg)),
      h.2.trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) zero_le_one))⟩)

lemma be (x : ℝ) : ∀ᵐ t ∂ν, |p.e x t| ≤ p.A x :=
  p.bt.mono (fun t h => (abs_sub x (p.T t)).trans
    ((add_le_add_right h |x|).trans (le_add_of_nonneg_right p.nonneg)))

lemma reflected_convex {k : ℝ → ℝ} (hk : ConvexOn ℝ univ k) (x : ℝ) :
    ConvexOn ℝ univ (fun t => k (x-t)) :=
  ⟨convex_univ, fun r _ s _ a b ha hb hab =>
    let hx : x - (a*r + b*s) = a * (x-r) + b * (x-s) :=
      by linear_combination -x * hab
    (congrArg k hx).trans_le (hk.2 (mem_univ (x-r)) (mem_univ (x-s)) ha hb hab)⟩

lemma offsets (x : ℝ) (k : ℝ → ℝ) (hk : ConvexOn ℝ univ k) :
    (∫ t, k (p.d x t) ∂μ) ≤ ∫ t, k (p.e x t) ∂ν :=
  p.order _ (reflected_convex hk x)

lemma moment (x : ℝ) :
    (∫ t, p.d x t ∂μ) = ∫ t, p.e x t ∂ν :=
  let h := p.offsets x (-id) (concaveOn_id convex_univ).neg
  let h' : -(∫ t, p.d x t ∂μ) ≤ -∫ t, p.e x t ∂ν :=
    (integral_neg (μ := μ) (p.d x)).symm.trans_le (h.trans_eq (integral_neg _))
  le_antisymm (p.offsets x id (convexOn_id convex_univ)) (neg_le_neg_iff.mp h')

lemma total_eq {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {Z : γ → ℝ} (hz : ∀ᵐ t ∂ρ, |Z t| ≤ 1)
    {x : ℝ} (hx : 1 ≤ |x|) :
    (∫ t, total (x - Z t) ∂ρ) =
      (if 0 ≤ x then Real.pi else -Real.pi) * ∫ t, x - Z t ∂ρ :=
  let he : ∀ᵐ t ∂ρ, total (x - Z t) =
      (if 0 ≤ x then Real.pi else -Real.pi) * (x - Z t) :=
    hz.mono (fun t h => if hp : 0 ≤ x then
      let ht : Z t ≤ x := (le_abs_self _).trans (h.trans (hx.trans_eq (abs_of_nonneg hp)))
      (congrArg (fun r => Real.pi * r) (abs_of_nonneg (sub_nonneg.mpr ht))).trans
        (congrArg (fun r => r * (x-Z t)) (ite_eq_left hp)).symm
    else
      let ht₁ : 1 ≤ -x := hx.trans_eq (abs_of_neg (lt_of_not_ge hp))
      let ht : x ≤ Z t :=
        ((neg_neg x).symm.trans_le (neg_le_neg (h.trans ht₁))).trans (neg_abs_le _)
      (congrArg (fun r => Real.pi * r) (abs_of_nonpos (sub_nonpos.mpr ht))).trans <|
        (mul_neg _ _).trans ((neg_mul _ _).symm.trans
          (congrArg (fun r => r * (x-Z t)) (ite_eq_right hp)).symm))
  (integral_congr_ae he).trans (integral_const_mul _ _)

/-- Remaining analytic conditions on the potentials in Section 3.1. -/
structure Regular : Prop where
  us : ∀ x R, stripOK μ (p.d x) p.W (center 0 R)
  vs : ∀ x R, stripOK ν (p.e x) (fun _ => 0) (center 0 R)
  diff : ∀ x, Integrable (fun y => p.u x y - p.v x y)
  sub : ∀ x a, ∃ R, {y | p.u x y < a} ⊆ center 0 R

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem hinges (h : p.Regular) (x a : ℝ) :
    (∫ y, max (p.u x y) a - max (p.v x y) a) ≤ 0 :=
  CenteredExclusion.comparison (p.hmd x) p.mw (p.hme x) (p.hd x) (p.he x)
    (p.hA x) (p.bd x) (p.be x) p.mass (p.offsets x) (h.us x) (h.vs x) (h.diff x) (h.sub x) a

theorem exterior_integral (h : p.Regular) {x : ℝ} (hx : 1 ≤ |x|) :
    (∫ y, p.u x y - p.v x y) = 0 :=
  let hfull := whole_difference (p.hd x) (p.he x) (p.bd x)
    ((p.be x).mono (fun _ h₁ => And.intro h₁ ((abs_zero).le.trans (p.hA x))))
    p.mass (h.us x) (h.vs x)
    (total_integrable (p.hmd x) ((p.bd x).mono (fun _ h₁ => h₁.1)))
    (total_integrable (p.hme x) (p.be x)) (h.diff x)
  let heq : (∫ t, total (p.d x t) ∂μ) = ∫ t, total (p.e x t) ∂ν :=
    (total_eq p.bx hx).trans ((congrArg
      (fun z => (if 0 ≤ x then Real.pi else -Real.pi) * z) (p.moment x)).trans
        (total_eq p.bt hx).symm)
  hfull.trans (sub_eq_zero.mpr heq)

#print axioms hinges
#print axioms exterior_integral

/-- The two graph identities and their differentiated forms, with e = V''. -/
def Graph {lo : ℝ} (c : Column lo) : Prop :=
  ∃ d e : ℝ, 0 ≤ e ∧
    c.A lo + c.H lo * d = 0 ∧
    c.b lo + (2 * c.A lo * c.H lo + c.H lo ^ 2 * d) * d = 0 ∧
    c.X lo + 2 * c.K lo * d + c.Y lo * d ^ 2 + c.H lo * e = 0 ∧
    c.q lo + 4 * c.H lo * c.K lo * d +
      2 * c.H lo * c.Y lo * d ^ 2 + c.H lo ^ 2 * e = 0

/-- Analytic input on one line. The two slit endpoints may be ignored.
The integrand is the difference of the terms left after the divergences. -/
def HasColumn (Φ : ℝ × ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ (lo : ℝ) (c : Column lo), BddAbove (c.slope '' Ici lo) ∧
    ((|x| < 1 ∧ Graph c ∧ ∀ y, Φ (x,y) = c.extended (p.u x y) - c.extended (p.v x y)) ∨
    (1 < |x| ∧ (∀ y, lo ≤ p.u x y) ∧ (∀ y, lo ≤ p.v x y) ∧
      ∀ y, Φ (x,y) = c.action (p.u x y) - c.action (p.v x y)))

theorem on_column (h : p.Regular) {Φ : ℝ × ℝ → ℝ} {x : ℝ} (hx : p.HasColumn Φ x) :
    (∫ y, Φ (x,y)) ≤ 0 :=
  let hu : Measurable (p.u x) := measurable_potential (p.hmd x) p.mw
  let hv : Measurable (p.v x) := measurable_potential (p.hme x) measurable_const
  let ⟨_, c, hb, branch⟩ := hx
  branch.elim
    (fun hin =>
      let ⟨d, e, he, fz, bz, fg, qg⟩ := hin.2.1
      (integral_congr_ae (Eventually.of_forall hin.2.2)).trans_le
        (c.interior hb hu hv (h.diff x) (p.hinges h x) d e he fz bz fg qg).2)
    (fun hout =>
      let ⟨hx', hlu, hlv, hφ⟩ := hout
      (integral_congr_ae (Eventually.of_forall hφ)).trans_le
        (c.exterior hb hu hv (h.diff x) hlu hlv (p.hinges h x)
          (p.exterior_integral h hx'.le)).2)

abbrev plane : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

theorem on_plane (h : p.Regular) {Φ : ℝ × ℝ → ℝ} (hi : Integrable Φ plane)
    (hc : ∀ᵐ x, p.HasColumn Φ x) : (∫ z, Φ z ∂plane) ≤ 0 :=
  (integral_prod Φ hi).trans_le (integral_nonpos_of_ae
    (hc.mono (fun _ hx => p.on_column h hx)))

#print axioms on_plane

end Sources

open Sources

/-- We use Euclidean disks and the product of two Lebesgue measures. -/
def disk (R : ℝ) : Set (ℝ × ℝ) := {z | Real.sqrt (z.1 ^ 2 + z.2 ^ 2) < R}

lemma disk_measurable (R : ℝ) : MeasurableSet (disk R) :=
  measurableSet_lt (Real.continuous_sqrt.comp
    ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable measurable_const

lemma disk_monotone : Monotone disk := fun _ _ hR _ hz => lt_of_lt_of_le hz hR

lemma disk_limit {Φ : ℝ × ℝ → ℝ} (hi : Integrable Φ plane) :
    Tendsto (fun R => ∫ z in disk R, Φ z ∂plane) atTop (𝓝 (∫ z, Φ z ∂plane)) :=
  let hall : (⋃ R : ℝ, disk R) = univ :=
    eq_univ_of_forall (fun z => mem_iUnion.mpr
      ⟨Real.sqrt (z.1 ^ 2 + z.2 ^ 2) + 1, lt_add_one (Real.sqrt (z.1 ^ 2 + z.2 ^ 2))⟩)
  let hlim := tendsto_setIntegral_of_monotone disk_measurable disk_monotone
    (hi.integrableOn (s := ⋃ R, disk R))
  by simpa only [hall, setIntegral_univ] using hlim

abbrev Field2 := ℝ × ℝ → ℝ × ℝ
def sqnorm (f : Field2) (z : ℝ × ℝ) := (f z).1 ^ 2 + (f z).2 ^ 2
def product (G f : Field2) (z : ℝ × ℝ) :=
  (G z).1 * ((f z).1 - (G z).1) + (G z).2 * ((f z).2 - (G z).2)
def energy (f : Field2) (R : ℝ) := ∫ z in disk R, sqnorm f z ∂plane
def mixed (G f : Field2) (R : ℝ) := ∫ z in disk R, product G f z ∂plane

lemma square_identity (G f : Field2) (z : ℝ × ℝ) :
    sqnorm f z - sqnorm G z - 2 * product G f z =
      ((f z).1 - (G z).1) ^ 2 + ((f z).2 - (G z).2) ^ 2 :=
  show ((f z).1 ^ 2 + (f z).2 ^ 2) - ((G z).1 ^ 2 + (G z).2 ^ 2) -
      2 * ((G z).1 * ((f z).1 - (G z).1) + (G z).2 * ((f z).2 - (G z).2)) =
      ((f z).1 - (G z).1) ^ 2 + ((f z).2 - (G z).2) ^ 2 from by ring

lemma energy_difference {f G : Field2} {R : ℝ}
    (hf : IntegrableOn (sqnorm f) (disk R) plane)
    (hG : IntegrableOn (sqnorm G) (disk R) plane)
    (hm : IntegrableOn (product G f) (disk R) plane) :
    0 ≤ energy f R - energy G R - 2 * mixed G f R :=
  let hs : 0 ≤ ∫ z in disk R, sqnorm f z - sqnorm G z - 2 * product G f z ∂plane :=
    integral_nonneg (fun z => (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq
      (square_identity G f z).symm)
  hs.trans_eq ((integral_sub (hf.sub hG) (hm.const_mul 2)).trans
    (congrArg₂ (· - ·) (integral_sub hf hG) (integral_const_mul 2 (product G f))))

/-- Analytic boundary data of Sections 6.2 and 6.3. The three fields
correspond to the gradients of the trial function, the Green function of the
interval, and the Green function of the planar group of capacity C. The
flux hypothesis states the integrated divergence calculation with vanishing
outer error. No comparison of the energies is assumed. -/
structure BoundaryData (C : ℝ) (f g G : Field2) (Φ : ℝ × ℝ → ℝ) : Prop where
  fInt : ∀ R, IntegrableOn (sqnorm f) (disk R) plane
  GInt : ∀ R, IntegrableOn (sqnorm G) (disk R) plane
  mixInt : ∀ R, IntegrableOn (product G f) (disk R) plane
  flux : Tendsto (fun R => energy f R - energy g R -
      ∫ z in disk R, Φ z ∂plane) atTop (𝓝 0)
  interval : Tendsto (fun R => energy g R - 2 * Real.pi * Real.log R) atTop
    (𝓝 (2 * Real.pi * Real.log 2))
  planar : Tendsto (fun R => energy G R - 2 * Real.pi * Real.log R) atTop
    (𝓝 (-(2 * Real.pi * Real.log C)))
  cross : Tendsto (mixed G f) atTop (𝓝 (2 * Real.pi * Real.log (2*C)))

lemma normalize (F g G m r i : ℝ) :
    (F - g - i + i + (g-r)) - (G-r) - 2*m = F - G - 2*m := by ring

variable {C : ℝ} {f g G : Field2} {Φ : ℝ × ℝ → ℝ}

theorem normalized_nonneg (h : BoundaryData C f g G Φ) (hi : Integrable Φ plane) :
    0 ≤ (0 + (∫ z, Φ z ∂plane) + 2 * Real.pi * Real.log 2) -
      (-(2 * Real.pi * Real.log C)) - 2 * (2 * Real.pi * Real.log (2*C)) :=
  let hlim := (((h.flux.add (disk_limit hi)).add h.interval).sub h.planar).sub (h.cross.const_mul 2)
  ge_of_tendsto hlim (Eventually.of_forall (fun R =>
    (energy_difference (h.fInt R) (h.GInt R) (h.mixInt R)).trans_eq
      (normalize (energy f R) (energy g R) (energy G R) (mixed G f R)
        (2 * Real.pi * Real.log R) (∫ z in disk R, Φ z ∂plane)).symm))

theorem log_bound (hC : 0 < C) (h : BoundaryData C f g G Φ) (hi : Integrable Φ plane) :
    2 * Real.pi * Real.log (2*C) ≤ ∫ z, Φ z ∂plane :=
  let hlog := Real.log_mul (show (2:ℝ) ≠ 0 from two_ne_zero) hC.ne'
  by linear_combination normalized_nonneg h hi - 2 * Real.pi * hlog

/-- Conditional local comparison. The capacity normalization, boundary
identities, integrability and realization by analytic column data are inputs
in the paper. There is no assumption of an energy inequality or of the
vertical hinge comparisons. -/
theorem bound [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : Sources μ ν) (hr : p.Regular)
    (hC : 0 < C) (h : BoundaryData C f g G Φ) (hi : Integrable Φ plane)
    (hc : ∀ᵐ x, p.HasColumn Φ x) : C ≤ 1 / 2 :=
  let hpi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let hn := (log_bound hC h hi).trans (p.on_plane hr hi hc)
  let hlog : Real.log (2*C) ≤ 0 := nonpos_of_mul_nonpos_right hn hpi
  let hc' := (Real.log_nonpos_iff (mul_nonneg zero_le_two hC.le)).mp hlog
  (le_div_iff₀ zero_lt_two).mpr ((mul_comm C 2).trans_le hc')

#print axioms energy_difference
#print axioms log_bound
#print axioms bound

end
end LocalComparison
