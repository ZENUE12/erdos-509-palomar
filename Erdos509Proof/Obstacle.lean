module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section


/-!
# Convexity from the Poisson obstacle equation

Checks existence under an upper barrier, comparison with lower barriers,
and the second-difference step of the interval construction. We use L = δ Λ_δ and scale the forcing by δ.
Mathlib's centered Cauchy density of scale δ is the Poisson kernel p_δ.
The final theorem exists_regularized recovers a probability from the
convex function by Stieltjes measure and verifies its moment, support,
hinge excess and averaged logarithmic potential. Uniform barrier estimates
and the limit as the scale tends to zero are treated in the manuscript.
-/

namespace CoveringObstacle

open Set MeasureTheory ProbabilityTheory
open scoped NNReal Classical
noncomputable section

def second (h : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ := w (x+h) + w (x-h) - 2 * w x

def L (δ : ℝ≥0) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  w x - ∫ t, cauchyPDFReal 0 δ t * w (x+t)

variable {δ : ℝ≥0} {w : ℝ → ℝ}

lemma kernel_continuous (hd : δ ≠ 0) : Continuous (cauchyPDFReal 0 δ) :=
  continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add
    continuous_const).inv₀ (fun t =>
      show (t - (0 : ℝ)) ^ 2 + (δ : ℝ) ^ 2 ≠ 0 from
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (NNReal.coe_ne_zero.mpr hd))).ne'))

lemma kernel_integrable (δ : ℝ≥0) (x : ℝ) (hc : Continuous w)
    (hs : HasCompactSupport w) :
    Integrable (fun t => cauchyPDFReal 0 δ t * w (x+t)) volume :=
  let hb := hs.exists_bound_of_continuous hc
  (integrable_cauchyPDFReal 0).mul_bdd
    (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hb.choose_spec (x+t)))

/-- The mean strictly exceeds any negative global minimum. -/
theorem strict_minimum (hd : δ ≠ 0) (hc : Continuous w) (hs : HasCompactSupport w)
    (x : ℝ) (hx : w x < 0) (hmin : ∀ t, w x ≤ w t) : L δ w x < 0 :=
  let k := cauchyPDFReal 0 δ
  let hbound := (show IsCompact (tsupport w) from hs).bddAbove
  let b := hbound.choose
  let hy := exists_gt b
  let y := hy.choose
  let hyz : w (x + (y - x)) = 0 :=
    (congrArg w (add_sub_cancel _ _)).trans
      (image_eq_zero_of_notMem_tsupport (fun h => hy.choose_spec.not_ge (hbound.choose_spec h)))
  let hgap : w x < w (x + (y - x)) := hx.trans_eq hyz.symm
  let h₁ := kernel_integrable δ x hc hs
  let h₂ := (integrable_cauchyPDFReal 0 (γ := δ)).mul_const (w x)
  let hcont := kernel_continuous hd
  let hpos : 0 < ∫ t, k t * w (x+t) - k t * w x :=
    integral_pos_of_integrable_nonneg_ne_zero (x := y - x)
      ((hcont.mul (hc.comp (continuous_const.add continuous_id))).sub (hcont.mul continuous_const))
      (h₁.sub h₂)
      (fun t => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hmin _) (cauchyPDF_pos 0 hd t).le))
      (sub_pos.mpr (mul_lt_mul_of_pos_left hgap (cauchyPDF_pos 0 hd _))).ne'
  let havg : (∫ t, k t * w x) = w x :=
    (integral_mul_const (w x) k).trans
      ((congrArg (fun z => z * w x) (integral_cauchyPDFReal_eq_one 0 hd)).trans (one_mul _))
  let hlt := sub_pos.mp (hpos.trans_eq (integral_sub h₁ h₂))
  sub_neg.mpr (havg.symm.trans_lt hlt)

theorem comparison (hd : δ ≠ 0) (hc : Continuous w) (hs : HasCompactSupport w)
    (hL : ∀ x, w x < 0 → 0 ≤ L δ w x) (a : ℝ) : 0 ≤ w a :=
  le_of_not_gt (fun ha =>
    let he := (show IsCompact (tsupport w) from hs).exists_isMinOn
      (show (tsupport w).Nonempty from ⟨a, subset_tsupport w ha.ne⟩) hc.continuousOn
    let x := he.choose
    let hx : w x < 0 := (he.choose_spec.2 (subset_tsupport w ha.ne)).trans_lt ha
    let hm : ∀ y, w x ≤ w y := fun y =>
      if h : y ∈ tsupport w then he.choose_spec.2 h
      else hx.le.trans_eq (image_eq_zero_of_notMem_tsupport h).symm
    (strict_minimum hd hc hs x hx hm).not_ge (hL x hx))

lemma cont_second (h : ℝ) (hc : Continuous w) : Continuous (second h w) :=
  ((hc.comp (continuous_id.add continuous_const)).add
    (hc.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hc)

lemma support_second (h : ℝ) (hs : HasCompactSupport w) :
    HasCompactSupport (second h w) :=
  ((hs.comp_homeomorph (Homeomorph.addRight h)).add
    (hs.comp_homeomorph (Homeomorph.subRight h))).sub
      (hs.mul_left (f := fun _ => (2 : ℝ)))

lemma second_integrand (δ : ℝ≥0) (w : ℝ → ℝ) (x h t : ℝ) :
    cauchyPDFReal 0 δ t * second h w (x+t) =
      (cauchyPDFReal 0 δ t * w (x+h+t) + cauchyPDFReal 0 δ t * w (x-h+t)) -
        2 * (cauchyPDFReal 0 δ t * w (x+t)) := by
  simp only [second, add_right_comm x t h, add_sub_right_comm x t h, mul_sub, mul_add,
    mul_left_comm (cauchyPDFReal 0 δ t) 2]

lemma L_second (δ : ℝ≥0) (hc : Continuous w) (hs : HasCompactSupport w)
    (x h : ℝ) : L δ (second h w) x = second h (L δ w) x :=
  let k := cauchyPDFReal 0 δ
  let r := fun (s t : ℝ) => k t * w (s+t)
  let hi := fun s => kernel_integrable δ s hc hs
  let hint : (∫ t, k t * second h w (x+t)) =
      ((∫ t, r (x+h) t) + ∫ t, r (x-h) t) - 2 * ∫ t, r x t :=
    calc
      _ = ∫ t, (r (x+h) t + r (x-h) t) - 2 * r x t :=
        integral_congr_ae (Filter.Eventually.of_forall (second_integrand δ w x h))
      _ = (∫ t, r (x+h) t + r (x-h) t) - ∫ t, 2 * r x t :=
        integral_sub ((hi (x+h)).add (hi (x-h))) ((hi x).const_mul 2)
      _ = _ := congrArg₂ (· - ·) (integral_add (hi (x+h)) (hi (x-h)))
        (integral_const_mul 2 (r x))
  calc
    _ = w (x+h) + w (x-h) - 2 * w x -
        (((∫ t, r (x+h) t) + ∫ t, r (x-h) t) - 2 * ∫ t, r x t) :=
      congrArg (fun a => second h w x - a) hint
    _ = (w (x+h) - ∫ t, r (x+h) t) + (w (x-h) - ∫ t, r (x-h) t) -
        2 * (w x - ∫ t, r x t) := by ring

lemma L_add {v : ℝ → ℝ} (δ : ℝ≥0)
    (hc : Continuous w) (hs : HasCompactSupport w) (hc' : Continuous v)
    (hs' : HasCompactSupport v) (x : ℝ) :
    L δ (w+v) x = L δ w x + L δ v x :=
  let p := cauchyPDFReal 0 δ
  let i : (∫ t, p t * (w (x+t) + v (x+t))) =
      (∫ t, p t * w (x+t)) + ∫ t, p t * v (x+t) :=
    (integral_congr_ae (Filter.Eventually.of_forall
      (fun t => mul_add (p t) (w (x+t)) (v (x+t))))).trans
        (integral_add (kernel_integrable δ x hc hs) (kernel_integrable δ x hc' hs'))
  calc
    _ = w x + v x - ((∫ t, p t * w (x+t)) + ∫ t, p t * v (x+t)) :=
      congrArg (fun a => w x + v x - a) i
    _ = (w x - ∫ t, p t * w (x+t)) + (v x - ∫ t, p t * v (x+t)) := by ring


lemma contact {D C : ℝ → ℝ} (hD : ∀ x, 0 ≤ D x)
    {x h : ℝ} (hc : 0 ≤ second h C x)
    (hneg : (second h C + second h D) x < 0) : 0 < D x := by
  linarith only [hc, show second h C x + (D (x+h) + D (x-h) - 2 * D x) < 0 from hneg,
    hD (x+h), hD (x-h)]

/-- C is the original integrated tail and D the regularized surplus.
The interface identity states L(Δ_h C) = -Δ_h force for all h. -/
structure Obstacle (δ : ℝ≥0) (C D force : ℝ → ℝ) : Prop where
  pos : δ ≠ 0
  contC : Continuous C
  contD : Continuous D
  compactD : HasCompactSupport D
  compactC : ∀ h, HasCompactSupport (second h C)
  midpointC : ∀ h x, 0 ≤ second h C x
  nonneg : ∀ x, 0 ≤ D x
  majorant : ∀ x, force x ≤ L δ D x
  active : ∀ x, 0 < D x → L δ D x = force x
  kernel : ∀ h x, L δ (second h C) x = -(second h force x)

variable {C D force : ℝ → ℝ}

theorem Obstacle.local_sign (a : Obstacle δ C D force) (h x : ℝ)
    (hneg : (second h C + second h D) x < 0) :
    0 ≤ L δ (second h C + second h D) x :=
  let hcontact := a.active x (contact a.nonneg (a.midpointC h x) hneg)
  calc
    0 ≤ -(second h force x) + second h (L δ D) x :=
      show 0 ≤ -(force (x+h) + force (x-h) - 2*force x) +
        (L δ D (x+h) + L δ D (x-h) - 2*L δ D x) from
        by linarith only [hcontact, a.majorant (x+h), a.majorant (x-h)]
    _ = L δ (second h C) x + L δ (second h D) x :=
      congrArg₂ (· + ·) (a.kernel h x).symm (L_second δ a.contD a.compactD x h).symm
    _ = L δ (second h C + second h D) x :=
      (L_add δ (cont_second h a.contC) (a.compactC h)
        (cont_second h a.contD) (support_second h a.compactD) x).symm

theorem Obstacle.midpoint (a : Obstacle δ C D force) (h x : ℝ) :
    0 ≤ second h (C + D) x :=
  calc
    0 ≤ (second h C + second h D) x :=
      comparison a.pos ((cont_second h a.contC).add (cont_second h a.contD))
        ((a.compactC h).add (support_second h a.compactD)) (a.local_sign h) x
    _ = second h (C + D) x :=
      show (C (x+h) + C (x-h) - 2*C x) + (D (x+h) + D (x-h) - 2*D x) =
        (C (x+h) + D (x+h)) + (C (x-h) + D (x-h)) - 2*(C x + D x) from by ring

/- A self-contained chord argument from continuous midpoint convexity. -/
def chord (x y t : ℝ) : ℝ := t * x + (1 - t) * y
def excess (w : ℝ → ℝ) (x y t : ℝ) := w (chord x y t) - chord (w x) (w y) t

lemma chord_add (x y t h : ℝ) :
    chord x y (t+h) = chord x y t + h*(x-y) :=
  show (t+h)*x + (1-(t+h))*y = t*x + (1-t)*y + h*(x-y) from by ring

lemma chord_sub (x y t h : ℝ) :
    chord x y (t-h) = chord x y t - h*(x-y) :=
  show (t-h)*x + (1-(t-h))*y = t*x + (1-t)*y - h*(x-y) from by ring

lemma excess_second (w : ℝ → ℝ) (x y t h : ℝ) :
    second h (excess w x y) t = second (h*(x-y)) w (chord x y t) := by
  simp only [second, excess, chord_add, chord_sub]
  ring

lemma excess_ends (w : ℝ → ℝ) (x y : ℝ) :
    excess w x y 0 = 0 ∧ excess w x y 1 = 0 := by
  simp [excess, chord]

lemma chord_continuous (x y : ℝ) : Continuous (chord x y) :=
  (continuous_id.mul continuous_const).add
    ((continuous_const.sub continuous_id).mul continuous_const)

lemma excess_continuous (hc : Continuous w) (x y : ℝ) : Continuous (excess w x y) :=
  (hc.comp (chord_continuous x y)).sub (chord_continuous (w x) (w y))

lemma unit_left (hm : ∀ h x, 0 ≤ second h w x)
    (hz : w 0 = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hmax : IsMaxOn w (Icc 0 1) t)
    (hleft : t + t ≤ 1) : w t ≤ 0 :=
  let h₁ : w (t+t) ≤ w t := hmax (show t+t ∈ Icc (0:ℝ) 1 from
    ⟨add_nonneg ht.1 ht.1, hleft⟩)
  let h₂ : w (t-t) = 0 := (congrArg w (sub_self t)).trans hz
  show w t ≤ 0 from by linarith only [h₁, h₂, show 0 ≤ w (t+t)+w (t-t)-2*w t from hm t t]

lemma unit_right (hm : ∀ h x, 0 ≤ second h w x)
    (ho : w 1 = 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hmax : IsMaxOn w (Icc 0 1) t)
    (hright : 1 ≤ t + t) : w t ≤ 0 :=
  let h₁ : w (t-(1-t)) ≤ w t := hmax (show t-(1-t) ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr (sub_le_iff_le_add.mpr hright),
      (sub_le_self t (sub_nonneg.mpr ht.2)).trans ht.2⟩)
  let h₂ : w (t+(1-t)) = 0 := (congrArg w (add_sub_cancel _ _)).trans ho
  let h₃ : 0 ≤ w (t+(1-t))+w (t-(1-t))-2*w t := hm (1-t) t
  show w t ≤ 0 from by linarith only [h₁, h₂, h₃]

lemma unit_max (hc : Continuous w) (hm : ∀ h x, 0 ≤ second h w x)
    (hz : w 0 = 0) (ho : w 1 = 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : w s ≤ 0 :=
  let he := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hc.continuousOn
  let t := he.choose
  let ht := he.choose_spec
  (ht.2 hs).trans ((le_total (t+t) 1).elim (unit_left hm hz ht.1 ht.2)
    (unit_right hm ho ht.1 ht.2))

theorem convex_of_second (hc : Continuous w) (hm : ∀ h x, 0 ≤ second h w x) :
    ConvexOn ℝ univ w :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab =>
    let e := excess_ends w x y
    let ht : a ∈ Icc (0:ℝ) 1 := ⟨ha, (le_add_of_nonneg_right hb).trans_eq hab⟩
    let he := unit_max (excess_continuous hc x y)
      (fun h t => (hm (h*(x-y)) (chord x y t)).trans_eq (excess_second w x y t h).symm)
      e.1 e.2 ht
    let h : 1-a = b := sub_eq_of_eq_add' hab.symm
    show w (a*x + b*y) ≤ a*w x + b*w y from
      h ▸ (show w (a*x + (1-a)*y) ≤ a*w x + (1-a)*w y from sub_nonpos.mp he)⟩

theorem Obstacle.convex (a : Obstacle δ C D force) : ConvexOn ℝ univ (C + D) :=
  convex_of_second (a.contC.add a.contD) a.midpoint

#print axioms strict_minimum
#print axioms comparison
#print axioms Obstacle.midpoint
#print axioms Obstacle.convex

end
end CoveringObstacle

/-!
# Solving the regularized obstacle equation between barriers

For any continuous forcing with a continuous, compactly supported upper
barrier we construct the solution from monotone iterates. The forcing
includes the factor δ. The barrier estimates and the logarithmic kernel
identity come from the analytic proof.
-/

namespace CoveringObstacle

open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Classical Topology
noncomputable section

variable {δ : ℝ≥0} {w v Φ F : ℝ → ℝ}

/-- Change variables in the average to keep the source fixed. -/
def average (δ : ℝ≥0) (w : ℝ → ℝ) (x : ℝ) :=
  ∫ t, cauchyPDFReal 0 δ (t-x) * w t

lemma L_average (δ : ℝ≥0) (w : ℝ → ℝ) (x : ℝ) : L δ w x = w x - average δ w x :=
  let k := cauchyPDFReal 0 δ
  let hi (t : ℝ) : k t * w (x+t) = k (x+t-x) * w (x+t) :=
    congrArg (fun r => k r * w (x+t)) (add_sub_cancel_left x t).symm
  congrArg (fun z => w x - z) ((integral_congr_ae (μ := volume)
    (Eventually.of_forall hi)).trans (integral_add_left_eq_self (fun t => k (t-x) * w t) x))

def peak (δ : ℝ≥0) : ℝ := Real.pi⁻¹ * (δ : ℝ) * ((δ : ℝ) ^ 2)⁻¹

lemma kernel_bound (hd : δ ≠ 0) (t : ℝ) : cauchyPDFReal 0 δ t ≤ peak δ :=
  mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_ne_zero (NNReal.coe_ne_zero.mpr hd))
    (le_add_of_nonneg_left (sq_nonneg (t - 0))))
      (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) δ.coe_nonneg)

lemma kernel_dom (hd : δ ≠ 0) (t a : ℝ) :
    ‖cauchyPDFReal 0 δ t * a‖ ≤ peak δ * |a| :=
  let he : ‖cauchyPDFReal 0 δ t * a‖ = cauchyPDFReal 0 δ t * |a| :=
    by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 hd t)]
  he.trans_le (mul_le_mul_of_nonneg_right (kernel_bound hd t) (abs_nonneg a))

lemma kernel_shifted (hd : δ ≠ 0) (hw : Integrable w) (x : ℝ) :
    Integrable (fun t => cauchyPDFReal 0 δ (t-x) * w t) :=
  let hc : Continuous (fun t : ℝ => cauchyPDFReal 0 δ (t-x)) :=
    (kernel_continuous hd).comp (continuous_id.sub continuous_const)
  (hw.abs.const_mul (peak δ)).mono' (hc.aestronglyMeasurable.mul hw.1)
    (Eventually.of_forall (fun t => kernel_dom hd (t-x) (w t)))

lemma average_continuous (hd : δ ≠ 0) (hw : Integrable w) : Continuous (average δ w) :=
  continuous_of_dominated (F := fun x t => cauchyPDFReal 0 δ (t-x) * w t)
    (fun x => (kernel_shifted hd hw x).1)
    (fun x => Eventually.of_forall (fun t => kernel_dom hd (t-x) (w t)))
    (hw.abs.const_mul (peak δ))
    (Eventually.of_forall (fun _ =>
      ((kernel_continuous hd).comp (continuous_const.sub continuous_id)).mul continuous_const))

lemma average_mono (hd : δ ≠ 0) (hw : Integrable w) (hv : Integrable v)
    (h : w ≤ v) : average δ w ≤ average δ v :=
  fun x => integral_mono (kernel_shifted hd hw x) (kernel_shifted hd hv x)
    (fun t => mul_le_mul_of_nonneg_left (h t) (cauchyPDF_pos 0 hd _).le)

def step (δ : ℝ≥0) (F w : ℝ → ℝ) (x : ℝ) := max 0 (average δ w x + F x)

lemma step_mono (hd : δ ≠ 0) (hw : Integrable w) (hv : Integrable v)
    (h : w ≤ v) (F : ℝ → ℝ) : step δ F w ≤ step δ F v :=
  fun x => max_le_max_left 0 (add_le_add_left (average_mono hd hw hv h x) (F x))

lemma step_continuous (hd : δ ≠ 0) (hw : Integrable w) (hf : Continuous F) :
    Continuous (step δ F w) :=
  continuous_const.max ((average_continuous hd hw).add hf)

structure Barrier (δ : ℝ≥0) (F Φ : ℝ → ℝ) : Prop where
  hd : δ ≠ 0
  hf : Continuous F
  cont : Continuous Φ
  compact : HasCompactSupport Φ
  pos : 0 ≤ Φ
  upper : ∀ x, F x ≤ L δ Φ x

structure Between (Φ w : ℝ → ℝ) : Prop where
  meas : Measurable w
  lower : 0 ≤ w
  upper : w ≤ Φ

def stages (δ : ℝ≥0) (F : ℝ → ℝ) : ℕ → (ℝ → ℝ)
  | 0 => 0
  | n+1 => step δ F (stages δ F n)

def solution (δ : ℝ≥0) (F : ℝ → ℝ) (x : ℝ) := ⨆ n, stages δ F n x

namespace Barrier
variable (b : Barrier δ F Φ)
include b

lemma integrable : Integrable Φ := b.cont.integrable_of_hasCompactSupport b.compact

lemma bound_integrable (h : Between Φ w) : Integrable w :=
  b.integrable.mono h.meas.aestronglyMeasurable
    (Eventually.of_forall (fun t => show |w t| ≤ |Φ t| from
      (abs_of_nonneg (h.lower t)).trans_le ((h.upper t).trans (le_abs_self (Φ t)))))

lemma step_bound : step δ F Φ ≤ Φ :=
  fun x => max_le (b.pos x) (add_comm (average δ Φ x) (F x) ▸
    (le_sub_iff_add_le.mp ((b.upper x).trans_eq (L_average δ Φ x))))

lemma preserve (h : Between Φ w) : Between Φ (step δ F w) :=
  let hi := b.bound_integrable h
  ⟨(step_continuous b.hd hi b.hf).measurable, fun _ => le_max_left _ _,
    (step_mono b.hd hi b.integrable h.upper F).trans b.step_bound⟩

lemma stage_bound (n : ℕ) : Between Φ (stages δ F n) :=
  Nat.rec (motive := fun i => Between Φ (stages δ F i))
    ⟨measurable_const, le_rfl, b.pos⟩ (fun _ h => b.preserve h) n

lemma stage_integrable (n : ℕ) : Integrable (stages δ F n) :=
  b.bound_integrable (b.stage_bound n)

lemma increasing : Monotone (stages δ F) :=
  monotone_nat_of_le_succ (fun n =>
    Nat.rec (motive := fun i => stages δ F i ≤ stages δ F (i+1))
      (b.stage_bound 1).lower
      (fun i h => step_mono b.hd (b.stage_integrable i) (b.stage_integrable (i+1)) h F) n)

lemma bounded (x : ℝ) : BddAbove (range (fun n => stages δ F n x)) :=
  ⟨Φ x, fun _ ⟨n, hn⟩ => hn ▸ (b.stage_bound n).upper x⟩

lemma convergence (x : ℝ) :
    Tendsto (fun n => stages δ F n x) atTop (𝓝 (solution δ F x)) :=
  tendsto_atTop_ciSup (fun _ _ h => b.increasing h x) (b.bounded x)

lemma solution_bound : Between Φ (solution δ F) :=
  ⟨Measurable.iSup (fun n => (b.stage_bound n).meas),
    fun x => (b.stage_bound 0).lower x |>.trans (le_ciSup (b.bounded x) 0),
    fun x => ciSup_le (fun n => (b.stage_bound n).upper x)⟩

lemma limit_average (x : ℝ) : Tendsto (fun n => average δ (stages δ F n) x)
    atTop (𝓝 (average δ (solution δ F) x)) :=
  let k := fun t => cauchyPDFReal 0 δ (t-x)
  let hdom (n : ℕ) (t : ℝ) :
      ‖k t * stages δ F n t‖ ≤ k t * Φ t :=
    let hk : 0 ≤ k t := (cauchyPDF_pos 0 b.hd _).le
    (show ‖k t * stages δ F n t‖ = k t * stages δ F n t from
      (Real.norm_eq_abs _).trans (abs_of_nonneg
        (mul_nonneg hk ((b.stage_bound n).lower t)))).trans_le
      (mul_le_mul_of_nonneg_left ((b.stage_bound n).upper t) hk)
  tendsto_integral_of_dominated_convergence
    (F := fun n t => k t * stages δ F n t) (f := fun t => k t * solution δ F t)
    (fun t => k t * Φ t)
    (fun n => (kernel_shifted b.hd (b.stage_integrable n) x).1)
    (kernel_shifted b.hd b.integrable x)
    (fun n => Eventually.of_forall (hdom n))
    (Eventually.of_forall (fun t => (b.convergence t).const_mul (k t)))

theorem fixed : solution δ F = step δ F (solution δ F) :=
  funext (fun x =>
    let hs : Tendsto (fun n => stages δ F (n+1) x) atTop
        (𝓝 (step δ F (solution δ F) x)) :=
      tendsto_const_nhds.max ((b.limit_average x).add tendsto_const_nhds)
    tendsto_nhds_unique ((b.convergence x).comp (tendsto_add_atTop_nat 1)) hs)

theorem solution_continuous : Continuous (solution δ F) :=
  (step_continuous b.hd (b.bound_integrable b.solution_bound) b.hf).congr
    (congrFun b.fixed.symm)

theorem solution_support : HasCompactSupport (solution δ F) :=
  b.compact.mono (fun x hx hz =>
    hx (le_antisymm ((b.solution_bound.upper x).trans_eq hz) (b.solution_bound.lower x)))

theorem solution_majorant (x : ℝ) : F x ≤ L δ (solution δ F) x :=
  let he : solution δ F x = max 0 (average δ (solution δ F) x + F x) := congrFun b.fixed x
  let hle := (le_max_right 0 (average δ (solution δ F) x + F x)).trans_eq he.symm
  (le_sub_iff_add_le.mpr ((add_comm (F x) (average δ (solution δ F) x)).trans_le hle)).trans_eq
    (L_average δ (solution δ F) x).symm

theorem solution_active (x : ℝ) (hx : 0 < solution δ F x) :
    L δ (solution δ F) x = F x :=
  let t := average δ (solution δ F) x + F x
  let he : solution δ F x = max 0 t := congrFun b.fixed x
  let ht : 0 ≤ t := le_of_not_gt (fun hn => hx.ne (he.trans (max_eq_left hn.le)).symm)
  (L_average δ (solution δ F) x).trans
    (sub_eq_iff_eq_add.mpr ((he.trans (max_eq_right ht)).trans (add_comm _ _)))

/-- The solution has the exact obstacle properties needed by the
second-difference argument. The last hypothesis is the identity for
the potential of the second difference of C. -/
theorem solves (C : ℝ → ℝ) (hc : Continuous C)
    (hs : ∀ h, HasCompactSupport (second h C)) (hm : ∀ h x, 0 ≤ second h C x)
    (hid : ∀ h x, L δ (second h C) x = -(second h F x)) :
    Obstacle δ C (solution δ F) F :=
  ⟨b.hd, hc, b.solution_continuous, b.solution_support, hs, hm,
    b.solution_bound.lower, b.solution_majorant, b.solution_active, hid⟩

theorem solved_convex (C : ℝ → ℝ) (hc : Continuous C)
    (hs : ∀ h, HasCompactSupport (second h C)) (hm : ∀ h x, 0 ≤ second h C x)
    (hid : ∀ h x, L δ (second h C) x = -(second h F x)) :
    ConvexOn ℝ univ (C + solution δ F) :=
  (b.solves C hc hs hm hid).convex

/-- Every lower barrier is dominated by the same solution. In particular
a barrier equal to η on the projected set gives the strict lower bound. -/
theorem lower (hw : Continuous w) (hs : HasCompactSupport w)
    (hsub : ∀ x, 0 < w x → L δ w x ≤ F x) : w ≤ solution δ F :=
  let hc := b.solution_continuous.sub hw
  let ht := b.solution_support.sub hs
  let hL (x : ℝ) (hx : (solution δ F - w) x < 0) :
      0 ≤ L δ (solution δ F - w) x :=
    let hp : 0 < w x := (b.solution_bound.lower x).trans_lt
      (sub_neg.mp (show solution δ F x - w x < 0 from hx))
    let ha : L δ (solution δ F - w) x + L δ w x = L δ (solution δ F) x :=
      (L_add δ hc ht hw hs x).symm.trans
        (congrArg (fun f => L δ f x) (sub_add_cancel _ _))
    nonneg_of_le_add_left ((hsub x hp).trans ((b.solution_majorant x).trans_eq ha.symm))
  fun x => sub_nonneg.mp (comparison b.hd hc ht hL x)

end Barrier

#print axioms Barrier.fixed
#print axioms Barrier.lower
#print axioms Barrier.solves
#print axioms Barrier.solved_convex

end
end CoveringObstacle

/-!
# Direct evaluation of the Poisson operator on a tent

Here A' = p_δ, T' = A and scaledLog(d) = |d|/2 - T(d).
Direct integration in height gives
  π scaledLog(d) = δ + ∫₀^δ log|d+iy| dy.
This part verifies the Poisson identity using the explicit kernel below.
The final section identifies that kernel with the height integral.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section
variable {δ : ℝ≥0}

def A (δ : ℝ≥0) (x : ℝ) := Real.pi⁻¹ * Real.arctan (x / (δ : ℝ))
def T (δ : ℝ≥0) (x : ℝ) :=
  x * A δ x - Real.pi⁻¹ * (δ : ℝ) * (Real.log (x^2 + (δ : ℝ)^2) / 2)
def scaledLog (δ : ℝ≥0) (x : ℝ) := |x| / 2 - T δ x
def tent (h x : ℝ) := max (|h| - |x|) 0

lemma atan_fraction {d : ℝ} (hd : d ≠ 0) (x : ℝ) :
    1 / (1 + (x/d)^2) * (1/d) = d / (d^2 + x^2) := by
  field_simp

lemma A_deriv (hd : δ ≠ 0) (x : ℝ) :
    HasDerivAt (A δ) (cauchyPDFReal 0 δ x) x :=
  let h := ((hasDerivAt_id' x).div_const (δ : ℝ)).arctan.congr_deriv
    (atan_fraction (NNReal.coe_ne_zero.mpr hd) x)
  (h.const_mul Real.pi⁻¹).congr_deriv (show
    Real.pi⁻¹ * ((δ:ℝ) / ((δ:ℝ)^2 + x^2)) = cauchyPDFReal 0 δ x from
      by rw [cauchyPDFReal_def, sub_zero, add_comm ((δ:ℝ)^2), div_eq_mul_inv, mul_assoc])

lemma T_deriv (hd : δ ≠ 0) (x : ℝ) : HasDerivAt (T δ) (A δ x) x :=
  let a := Real.pi⁻¹ * (δ:ℝ)
  let he : cauchyPDFReal 0 δ x = a * (x ^ 2 + (δ:ℝ) ^ 2)⁻¹ :=
    congrArg (fun z => a * (z ^ 2 + (δ:ℝ) ^ 2)⁻¹) (sub_zero x)
  let h := hasDerivAt_id' x
  let hpos := add_pos_of_nonneg_of_pos (sq_nonneg x)
    (sq_pos_of_ne_zero (NNReal.coe_ne_zero.mpr hd))
  let hlog := ((((h.pow 2).add_const ((δ:ℝ)^2)).log hpos.ne').div_const 2).const_mul a
  ((h.mul ((A_deriv hd x).congr_deriv he)).sub hlog).congr_deriv
    (show 1 * A δ x + x * (a * (x ^ 2 + (δ:ℝ)^2)⁻¹) -
      a * (2 * x ^ 1 * 1 / (x^2 + (δ:ℝ)^2) / 2) = A δ x from by ring)

/-- Integrate the product of the kernel with a linear function. -/
def primitive (δ : ℝ≥0) (b k x : ℝ) :=
  (b + k * x) * A δ x - k * T δ x

lemma primitive_deriv (hd : δ ≠ 0) (b k x : ℝ) :
    HasDerivAt (primitive δ b k) (cauchyPDFReal 0 δ x * (b + k * x)) x :=
  let h := (((hasDerivAt_id' x).const_mul k).const_add b).mul (A_deriv hd x)
  (h.sub ((T_deriv hd x).const_mul k)).congr_deriv
    (show k * 1 * A δ x + (b + k * x) * cauchyPDFReal 0 δ x - k * A δ x =
      cauchyPDFReal 0 δ x * (b + k * x) from by ring)

lemma tent_continuous (h : ℝ) : Continuous (tent h) :=
  (continuous_const.sub continuous_id.abs).max continuous_const

lemma linear_piece (hd : δ ≠ 0) (h d b k l r : ℝ)
    (hp : ∀ x ∈ uIcc l r, tent h (d-x) = b + k*x) :
    (∫ x in l..r, cauchyPDFReal 0 δ x * tent h (d-x)) =
      primitive δ b k r - primitive δ b k l :=
  let hf : Continuous (fun x => cauchyPDFReal 0 δ x * (b + k*x)) :=
    (kernel_continuous hd).mul (continuous_const.add (continuous_const.mul continuous_id))
  (intervalIntegral.integral_congr (fun x hx =>
    congrArg (fun a => cauchyPDFReal 0 δ x * a) (hp x hx))).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => primitive_deriv hd b k x) (hf.intervalIntegrable l r))

lemma left_piece (h d : ℝ) (hh : 0 ≤ h) (x : ℝ) (hx : x ∈ uIcc (d-h) d) :
    tent h (d-x) = h-d + 1*x :=
  let hy : x ∈ Icc (d-h) d := (uIcc_of_le (sub_le_self d hh)) ▸ hx
  let he : |h| - |d-x| = h - (d-x) :=
    congrArg₂ (· - ·) (abs_of_nonneg hh) (abs_of_nonneg (sub_nonneg.mpr hy.2))
  let hp : 0 ≤ |h| - |d-x| :=
    he.symm ▸ sub_nonneg.mpr (sub_le_comm.mp hy.1)
  (max_eq_left hp).trans (he.trans (show h - (d-x) = h-d + 1*x from by ring))

lemma right_piece (h d : ℝ) (hh : 0 ≤ h) (x : ℝ) (hx : x ∈ uIcc d (d+h)) :
    tent h (d-x) = h+d + (-1)*x :=
  let hy : x ∈ Icc d (d+h) := (uIcc_of_le (le_add_of_nonneg_right hh)) ▸ hx
  let he : |h| - |d-x| = h - (x-d) :=
    congrArg₂ (· - ·) (abs_of_nonneg hh) ((abs_sub_comm d x).trans
      (abs_of_nonneg (sub_nonneg.mpr hy.1)))
  let hp : 0 ≤ |h| - |d-x| :=
    he.symm ▸ sub_nonneg.mpr (sub_le_iff_le_add'.mpr hy.2)
  (max_eq_left hp).trans (he.trans (show h - (x-d) = h+d + (-1)*x from by ring))

lemma tent_off (h d : ℝ) (hh : 0 ≤ h) (x : ℝ) (hx : x ∉ Ioc (d-h) (d+h)) :
    tent h (d-x) = 0 :=
  let hle : h ≤ |d-x| :=
    if h₁ : d - h < x then
      let h₂ := lt_of_not_ge (fun h₂ : x ≤ d+h => hx ⟨h₁, h₂⟩)
      (le_sub_iff_add_le'.mpr h₂.le).trans ((le_abs_self (x-d)).trans_eq (abs_sub_comm x d))
    else
      (le_sub_comm.mp (le_of_not_gt h₁)).trans (le_abs_self (d-x))
  max_eq_right (sub_nonpos.mpr ((abs_of_nonneg hh).trans_le hle))


lemma assemble (δ : ℝ≥0) (d h : ℝ) :
    primitive δ (h-d) 1 d - primitive δ (h-d) 1 (d-h) +
    (primitive δ (h+d) (-1) (d+h) - primitive δ (h+d) (-1) d) = second h (T δ) d :=
  show ((h-d + 1*d)*A δ d - 1*T δ d - ((h-d + 1*(d-h))*A δ (d-h) - 1*T δ (d-h))) +
      ((h+d + (-1)*(d+h))*A δ (d+h) - (-1)*T δ (d+h) -
      ((h+d + (-1)*d)*A δ d - (-1)*T δ d)) =
    T δ (d+h) + T δ (d-h) - 2*T δ d from by ring

theorem average_tent_nonneg (hd : δ ≠ 0) (d h : ℝ) (hh : 0 ≤ h) :
    (∫ x, cauchyPDFReal 0 δ x * tent h (d-x)) = second h (T δ) d :=
  let f := fun x => cauchyPDFReal 0 δ x * tent h (d-x)
  let hc : Continuous f := (kernel_continuous hd).mul
    ((tent_continuous h).comp (continuous_const.sub continuous_id))
  let ho (x : ℝ) (hx : x ∉ Ioc (d-h) (d+h)) : f x = 0 :=
    (congrArg (fun a => cauchyPDFReal 0 δ x * a) (tent_off h d hh x hx)).trans (mul_zero _)
  let hl : d-h ≤ d+h := (sub_le_self d hh).trans (le_add_of_nonneg_right hh)
  let hj := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (d-h) d) (hc.intervalIntegrable d (d+h))
  let h₁ := linear_piece hd h d (h-d) 1 (d-h) d (left_piece h d hh)
  let h₂ := linear_piece hd h d (h+d) (-1) d (d+h) (right_piece h d hh)
  (setIntegral_eq_integral_of_forall_compl_eq_zero ho).symm.trans <|
    (intervalIntegral.integral_of_le hl).symm.trans <| hj.symm.trans <|
      (congrArg₂ (· + ·) h₁ h₂).trans (assemble δ d h)

lemma second_neg (h : ℝ) (w : ℝ → ℝ) (x : ℝ) : second (-h) w x = second h w x :=
  congrArg (fun y => y - 2 * w x) ((congrArg₂ (· + ·)
    (congrArg w (sub_eq_add_neg x h).symm)
    (congrArg w (sub_neg_eq_add x h))).trans (add_comm _ _))

theorem average_tent (hd : δ ≠ 0) (d h : ℝ) :
    (∫ x, cauchyPDFReal 0 δ x * tent h (d-x)) = second h (T δ) d :=
  if hp : 0 ≤ h then average_tent_nonneg hd d h hp
  else
    let he : tent (-h) = tent h := funext (fun x =>
      congrArg (fun a => max (a - |x|) 0) (abs_neg h))
    let hi := average_tent_nonneg hd d (-h) (neg_nonneg.mpr (le_of_not_ge hp))
    (congrArg (fun w : ℝ → ℝ => ∫ x, cauchyPDFReal 0 δ x * w (d-x)) he).symm.trans
      (hi.trans (second_neg h (T δ) d))

lemma tent_eq (h d : ℝ) :
    |d+h| / 2 + |d-h| / 2 - 2 * (|d| / 2) = tent h d := by
  grind [tent, abs_eq_max_neg]

theorem single_source (hd : δ ≠ 0) (d h : ℝ) :
    tent h d - (∫ x, cauchyPDFReal 0 δ x * tent h (d-x)) =
      second h (scaledLog δ) d :=
  let he : |d+h|/2 + |d-h|/2 - 2*(|d|/2) -
      (T δ (d+h) + T δ (d-h) - 2*T δ d) =
      (|d+h|/2 - T δ (d+h)) + (|d-h|/2 - T δ (d-h)) -
        2 * (|d|/2 - T δ d) := by ring
  (congrArg₂ (· - ·) (tent_eq h d).symm (average_tent hd d h)).trans he

def hinge (d : ℝ) := max d 0

lemma hinge_tent (h d : ℝ) :
    hinge (d+h) + hinge (d-h) - 2 * hinge d = tent h d := by
  grind [tent, hinge, abs_eq_max_neg]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma holding (h : ℝ) (d : ℝ) : |tent h d| ≤ |h| :=
  (abs_of_nonneg (show 0 ≤ tent h d from le_max_right _ _)).trans_le
    (max_le (sub_le_self _ (abs_nonneg _)) (abs_nonneg h))

lemma tent_fubini (hd : δ ≠ 0) (μ : Measure ℝ) [IsFiniteMeasure μ] (h x : ℝ) :
    Integrable (fun t => ∫ s, cauchyPDFReal 0 δ s * tent h (t - x - s)) μ ∧
    (∫ s, ∫ t, cauchyPDFReal 0 δ s * tent h (t - x - s) ∂μ) =
      ∫ t, (∫ s, cauchyPDFReal 0 δ s * tent h (t - x - s)) ∂μ :=
  let f := fun (s t : ℝ) => cauchyPDFReal 0 δ s * tent h (t-x-s)
  let g := Function.uncurry f
  let hc : Continuous g :=
    ((kernel_continuous hd).comp continuous_fst).mul
      ((tent_continuous h).comp ((continuous_snd.sub continuous_const).sub continuous_fst))
  let hi : Integrable g (volume.prod μ) :=
    ((integrable_cauchyPDFReal 0 (γ := δ)).comp_fst μ |>.mul_const |h|).mono'
      hc.aestronglyMeasurable (Eventually.of_forall (fun z =>
        (Real.norm_eq_abs (g z)).trans_le ((abs_mul (cauchyPDFReal 0 δ z.1)
          (tent h (z.2-x-z.1))).trans_le ((mul_le_mul_of_nonneg_left (holding h _)
            (abs_nonneg (cauchyPDFReal 0 δ z.1))).trans_eq
              (congrArg (fun a => a * |h|) (abs_of_pos (cauchyPDF_pos 0 hd z.1)))))))
  ⟨hi.integral_prod_right, integral_integral_swap (f := f) hi⟩

def mix (μ : Measure ℝ) (g : ℝ → ℝ) (x : ℝ) := ∫ t, g (t-x) ∂μ

def boundedSupport (μ : Measure ℝ) (M : ℝ) := ∀ᵐ t ∂μ, |t| ≤ M

variable {M : ℝ} {g : ℝ → ℝ}

lemma bounded_integral (hm : boundedSupport μ M) (hc : Continuous g) :
    Integrable g μ :=
  (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hc.continuousOn |>.elim
    (fun C hC => Integrable.of_bound hc.aestronglyMeasurable C
      (hm.mono (fun t ht => hC t (abs_le.mp ht))))

lemma mix_int (hm : boundedSupport μ M) (hc : Continuous g) (x : ℝ) :
    Integrable (fun t => g (t-x)) μ :=
  bounded_integral hm (hc.comp (continuous_id.sub continuous_const))

lemma mix_second (hm : boundedSupport μ M) (hc : Continuous g) (h x : ℝ) :
    second h (mix μ g) x = mix μ (second h g) x :=
  let hi := mix_int hm hc
  let he (t : ℝ) :
      g (t-(x+h)) + g (t-(x-h)) - 2*g (t-x) = second h g (t-x) :=
    congrArg (fun z => z - 2*g (t-x)) ((congrArg₂ (· + ·)
      (congrArg g (sub_add_eq_sub_sub t x h)) (congrArg g (sub_sub_eq_add_sub t x h))).trans
        ((congrArg (fun a => g (t-x-h) + g a) (add_sub_right_comm t h x)).trans (add_comm _ _)))
  let hh := (integral_sub ((hi (x+h)).add (hi (x-h))) ((hi x).const_mul 2)).trans
    (congrArg₂ (· - ·) (integral_add (hi (x+h)) (hi (x-h)))
      (integral_const_mul 2 (fun t => g (t-x))))
  hh.symm.trans (integral_congr_ae (Eventually.of_forall he))

lemma hinge_continuous : Continuous hinge := continuous_id.max continuous_const

lemma mix_hinge_tent (hm : boundedSupport μ M) (h : ℝ) :
    second h (mix μ hinge) = mix μ (tent h) :=
  let ht : second h hinge = tent h := funext (hinge_tent h)
  funext (fun x => (mix_second hm hinge_continuous h x).trans
    (congrArg (fun g => mix μ g x) ht))

lemma log_continuous (hd : δ ≠ 0) : Continuous (scaledLog δ) :=
  (continuous_id.abs.div_const 2).sub (continuous_iff_continuousAt.mpr
    (fun x => (T_deriv hd x).continuousAt))

theorem mix_formula (hd : δ ≠ 0) (hm : boundedSupport μ M) (h x : ℝ) :
    L δ (second h (mix μ hinge)) x = second h (mix μ (scaledLog δ)) x :=
  let a := cauchyPDFReal 0 δ
  let hs := tent_fubini hd μ h x
  let hmul (s : ℝ) :
      a s * mix μ (tent h) (x+s) = ∫ t, a s * tent h (t-x-s) ∂μ :=
    (integral_const_mul (μ := μ) (a s) (fun t => tent h (t-(x+s)))).symm.trans
      (integral_congr_ae (Eventually.of_forall (fun t =>
        congrArg (fun u => a s * tent h u) (sub_add_eq_sub_sub t x s))))
  let ih := (integral_congr_ae (μ := volume) (Eventually.of_forall hmul)).trans hs.2
  let ig := (integral_sub (mix_int hm (tent_continuous h) x) hs.1).symm
  calc
    _ = L δ (mix μ (tent h)) x :=
      congrArg (fun w => L δ w x) (mix_hinge_tent hm h)
    _ = mix μ (tent h) x - ∫ t, (∫ s, a s * tent h (t-x-s)) ∂μ :=
      congrArg (fun z => mix μ (tent h) x - z) ih
    _ = mix μ (second h (scaledLog δ)) x :=
      ig.trans (integral_congr_ae (Eventually.of_forall (fun t => single_source hd (t-x) h)))
    _ = _ := (mix_second hm (log_continuous hd) h x).symm

def force (δ : ℝ≥0) (μ : Measure ℝ) (k x : ℝ) := k - mix μ (scaledLog δ) x

theorem forced (hd : δ ≠ 0) (hm : boundedSupport μ M) (k h x : ℝ) :
    L δ (second h (mix μ hinge)) x = -(second h (force δ μ k) x) :=
  let g := mix μ (scaledLog δ)
  (mix_formula hd hm h x).trans <|
    show g (x+h) + g (x-h) - 2*g x =
      -((k-g (x+h)) + (k-g (x-h)) - 2*(k-g x)) from by ring

#print axioms single_source
#print axioms forced

open scoped Topology

lemma mix_continuous (hm : boundedSupport μ M) (hc : Continuous g) :
    Continuous (mix μ g) :=
  continuous_iff_continuousAt.mpr (fun x =>
    let r := M + (|x| + 1)
    let hb := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hc.continuousOn
    let hx : ∀ᶠ y in 𝓝 x, |y| < |x|+1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |x|))
    let hh : ∀ᶠ y in 𝓝 x, ∀ᵐ t ∂μ, ‖g (t-y)‖ ≤ hb.choose :=
      hx.mono (fun y hy => hm.mono (fun t ht => hb.choose_spec (t-y)
        (abs_le.mp ((abs_sub t y).trans (add_le_add ht hy.le)))))
    let hl (t : ℝ) : Continuous (fun y => g (t-y)) :=
      hc.comp (continuous_const.sub continuous_id)
    tendsto_integral_filter_of_norm_le_const (μ := μ)
      (F := fun y t => g (t-y)) (f := fun t => g (t-x))
      (Eventually.of_forall (fun y => (mix_int hm hc y).1))
      ⟨hb.choose, hh⟩ (Eventually.of_forall (fun t => (hl t).continuousAt)))

lemma mix_hinge_compact (hm : boundedSupport μ M) (h : ℝ) :
    HasCompactSupport (second h (mix μ hinge)) :=
  let r := |h| + M
  let ht : HasCompactSupport (mix μ (tent h)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r))
      (fun x hx => abs_le.mp (le_of_not_gt (fun hlarge =>
        let hd (t : ℝ) (hb : |t| ≤ M) : |h| < |t-x| :=
          let h₁ := (abs_sub (t-x) t).trans (add_le_add_right hb |t-x|)
          let h₂ : |x| ≤ |t-x| + M := by
            simpa only [sub_right_comm t x t, sub_self, zero_sub, abs_neg] using h₁
          lt_of_add_lt_add_right (hlarge.trans_le h₂)
        let ha : (fun t => tent h (t-x)) =ᵐ[μ] (fun _ => (0 : ℝ)) :=
          hm.mono (fun t hb => max_eq_right (sub_nonpos.mpr (hd t hb).le))
        hx ((integral_congr_ae ha).trans (integral_zero _ _)))))
  (mix_hinge_tent hm h).symm ▸ ht


lemma mix_hinge_second (hm : boundedSupport μ M) (h x : ℝ) :
    0 ≤ second h (mix μ hinge) x :=
  (show 0 ≤ mix μ (tent h) x from integral_nonneg
    (fun _ => le_max_right _ _)).trans_eq (congrFun (mix_hinge_tent hm h).symm x)

/-- Convexity for the actual integrated tail of a boundedly supported law
and explicit regularized forcing. The upper barrier is an analytic input. -/
theorem regularized_convex (hd : δ ≠ 0) (hm : boundedSupport μ M)
    (k : ℝ) (Φ : ℝ → ℝ) (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (hp : 0 ≤ Φ) (hu : ∀ x, force δ μ k x ≤ L δ Φ x) :
    ConvexOn ℝ univ (mix μ hinge + solution δ (force δ μ k)) :=
  let hf : Continuous (force δ μ k) :=
    continuous_const.sub (mix_continuous hm (log_continuous hd))
  let b : Barrier δ (force δ μ k) Φ := ⟨hd, hf, hc, hs, hp, hu⟩
  b.solved_convex (mix μ hinge) (mix_continuous hm hinge_continuous)
    (mix_hinge_compact hm) (mix_hinge_second hm) (forced hd hm k)

#print axioms regularized_convex

end
end CoveringObstacle.Exact

/-!
# Identification with the height average of the logarithmic kernel

The single value Real.log 0 = 0 in Lean does not affect any y integral.
The identity applies also when the two horizontal coordinates coincide.
-/

namespace CoveringObstacle.Exact
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section

def logAt (d y : ℝ) := Real.log (d^2+y^2) / 2

def height (r d : ℝ) := ∫ y in (0:ℝ)..r, logAt d y

def logPrimitive (d y : ℝ) := y * logAt d y - y + d * Real.arctan (y/d)

variable {d : ℝ}

lemma logAt_deriv (hd : d ≠ 0) (y : ℝ) :
    HasDerivAt (logAt d) (y / (d^2+y^2)) y :=
  let h := hasDerivAt_id' y
  let hp := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg y)
  ((((h.pow 2).const_add (d^2)).log hp.ne').div_const 2).congr_deriv
    (show (2*y^1*1)/(d^2+y^2)/2 = y/(d^2+y^2) from by ring)


lemma logPrimitive_deriv (hd : d ≠ 0) (y : ℝ) :
    HasDerivAt (logPrimitive d) (logAt d y) y :=
  let h := hasDerivAt_id' y
  let ha := ((h.div_const d).arctan.congr_deriv (atan_fraction hd _)).const_mul d
  ((((h.mul (logAt_deriv hd y)).sub h).add ha)).congr_deriv
    (show 1*logAt d y + y*(y/(d^2+y^2)) - 1 + d * (d/(d^2+y^2)) =
      logAt d y from by
        field_simp
        ring)

lemma height_nonzero (hd : d ≠ 0) (r : ℝ) :
    height r d = logPrimitive d r :=
  let hc : Continuous (logAt d) :=
    continuous_iff_continuousAt.mpr (fun y => (logAt_deriv hd y).continuousAt)
  let hz : logPrimitive d 0 = 0 := by
    simp only [logPrimitive, zero_mul, sub_zero, zero_div, Real.arctan_zero, mul_zero, add_zero]
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => logPrimitive_deriv hd y)
    (hc.intervalIntegrable 0 r)).trans ((congrArg (fun z => logPrimitive d r - z) hz).trans
      (sub_zero _))

lemma logAt_zero (y : ℝ) : logAt 0 y = Real.log y := by
  simp [logAt, Real.log_pow]


lemma height_closed (r d : ℝ) : height r d = logPrimitive d r :=
  if h : d = 0 then
    let hn : height r 0 = r * Real.log r - r :=
      (congrArg (fun f : ℝ → ℝ => ∫ s in (0:ℝ)..r, f s) (funext logAt_zero)).trans
        integral_log_from_zero
    let hp : logPrimitive 0 r = r * Real.log r - r := by
      simp only [logPrimitive, logAt_zero, zero_mul, add_zero]
    h.symm ▸ hn.trans hp.symm
  else height_nonzero h r

private lemma atan_complement_height {Y : ℝ} (hd : d ≠ 0) (hY : 0 < Y) :
    2 * d * Real.arctan (Y / d) = Real.pi * |d| - 2 * d * Real.arctan (d / Y) :=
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

lemma atan_height (r : ℝ) (hr : 0 < r) (d : ℝ) :
    2 * d * Real.arctan (r / d) = Real.pi * |d| - 2 * d * Real.arctan (d / r) :=
  if h : d = 0 then h.symm ▸ (show
    2 * (0:ℝ) * Real.arctan (r / 0) = Real.pi * |(0 : ℝ)| -
      2 * 0 * Real.arctan (0 / r) from by simp)
  else atan_complement_height h hr

variable {δ : ℝ≥0}

lemma T_normalize (δ : ℝ≥0) (d : ℝ) :
    Real.pi * T δ d = d * Real.arctan (d / (δ:ℝ)) - (δ:ℝ) * logAt d (δ:ℝ) := by
  simp only [T, A, logAt]

  field_simp

theorem scaledLog_height (hd : δ ≠ 0) (d : ℝ) :
    Real.pi * scaledLog δ d = (δ : ℝ) + height δ d :=
  let hδ : 0 < (δ:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hd)
  let h : height δ d = (δ:ℝ) * logAt d δ - δ + d * Real.arctan ((δ:ℝ)/d) :=
    height_closed δ d
  show Real.pi * (|d|/2 - T δ d) = (δ:ℝ) + height δ d from
    by linear_combination - (1/2) * atan_height δ hδ d - T_normalize δ d - h

#print axioms scaledLog_height

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}

lemma height_continuous (hd : δ ≠ 0) : Continuous (height δ) :=
  let hc : Continuous (fun d => Real.pi * scaledLog δ d - (δ:ℝ)) :=
    (continuous_const.mul (log_continuous hd)).sub continuous_const
  hc.congr (fun d => sub_eq_iff_eq_add.mpr ((scaledLog_height hd d).trans (add_comm _ _)))

lemma mixed_height (hd : δ ≠ 0) (hm : boundedSupport μ M) (x : ℝ) :
    Real.pi * mix μ (scaledLog δ) x = (δ:ℝ) + mix μ (height δ) x :=
  let hi : Integrable (fun _ : ℝ => (δ:ℝ)) μ := integrable_const _
  let hu : (∫ _ : ℝ, (δ:ℝ) ∂μ) = (δ:ℝ) :=
    (integral_const _).trans ((congrArg (fun r : ℝ => r • (δ:ℝ)) probReal_univ).trans (one_smul _ _))
  (integral_const_mul (μ := μ) Real.pi (fun t => scaledLog δ (t-x))).symm.trans <|
    (integral_congr_ae (Eventually.of_forall (fun t => scaledLog_height hd (t-x)))).trans <|
      (integral_add hi (mix_int hm (height_continuous hd) x)).trans
        (congrArg (fun r => r + mix μ (height δ) x) hu)

/-- b is the target logarithmic level log C. The inner integral is with
respect to vertical height and the outer one is against the original law. -/
def forcing (δ : ℝ≥0) (μ : Measure ℝ) (b x : ℝ) :=
  ((δ:ℝ) * b - mix μ (height δ) x) / Real.pi

lemma forcing_eq (hd : δ ≠ 0) (hm : boundedSupport μ M) (b : ℝ) :
    force δ μ ((δ:ℝ) * (1+b) / Real.pi) = forcing δ μ b :=
  funext (fun x =>
    let hp : Real.pi ≠ 0 := Real.pi_pos.ne'
    show (δ:ℝ) * (1+b) / Real.pi - mix μ (scaledLog δ) x =
        ((δ:ℝ) * b - mix μ (height δ) x) / Real.pi from by
      field_simp
      linear_combination -mixed_height hd hm x)


/-- Convexity for a probability and the vertically averaged log forcing
of the manuscript. No regularity of the original log potential is required
for this fixed-scale statement. -/
theorem height_convex (hd : δ ≠ 0) (hm : boundedSupport μ M)
    (b : ℝ) (Φ : ℝ → ℝ) (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (hp : 0 ≤ Φ) (hu : ∀ x, forcing δ μ b x ≤ L δ Φ x) :
    ConvexOn ℝ univ (mix μ hinge + solution δ (forcing δ μ b)) :=
  let hf := forcing_eq hd hm b
  let hfp (x : ℝ) : force δ μ ((δ:ℝ) * (1+b) / Real.pi) x ≤ L δ Φ x :=
    (congrFun hf x).trans_le (hu x)
  hf ▸ regularized_convex hd hm _ Φ hc hs hp hfp

#print axioms forcing_eq
#print axioms height_convex

end
end CoveringObstacle.Exact

/-!
# Recovering the height-averaged potential after the convexity step

For two probability laws with common mass and first moment, we can
compute the Poisson operator on the difference of their hinges by truncation.
The affine boundary terms cancel exactly. This gives the second application
of the potential identity in Section 2.2 without distributional derivatives.
-/

namespace CoveringObstacle.Exact
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section
variable {δ : ℝ≥0} {d R x : ℝ}

lemma truncated_integral (hd : δ ≠ 0) (hr : |d| ≤ R) :
    (∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * hinge (d-s)) =
      primitive δ d (-1) d - primitive δ d (-1) (-R) :=
  let hd₁ := (abs_le.mp hr).1
  let hd₂ := (abs_le.mp hr).2
  let eq (s : ℝ) (hs : s ∈ uIcc (-R) d) : hinge (d-s) = d + (-1)*s :=
    let hh : s ∈ Icc (-R) d := (uIcc_of_le hd₁) ▸ hs
    (max_eq_left (sub_nonneg.mpr hh.2)).trans
      ((sub_eq_add_neg d s).trans (congrArg (d + ·) (neg_one_mul s).symm))
  let hf : Continuous (fun s => cauchyPDFReal 0 δ s * (d + (-1)*s)) :=
    (kernel_continuous hd).mul (continuous_const.add (continuous_const.mul continuous_id))
  let he : (∫ s in (-R)..d, cauchyPDFReal 0 δ s * hinge (d-s)) =
      primitive δ d (-1) d - primitive δ d (-1) (-R) :=
    (intervalIntegral.integral_congr (fun s hs =>
      congrArg (fun a => cauchyPDFReal 0 δ s * a) (eq s hs))).trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => primitive_deriv hd d (-1) s) (hf.intervalIntegrable (-R) d))
  let hz : (∫ s in d..R, cauchyPDFReal 0 δ s * hinge (d-s)) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun s hs =>
      let hh : s ∈ Icc d R := (uIcc_of_le hd₂) ▸ hs
      (congrArg (fun a => cauchyPDFReal 0 δ s * a)
        (max_eq_right (sub_nonpos.mpr hh.1))).trans (mul_zero _))).trans
      intervalIntegral.integral_zero
  let hc := (kernel_continuous hd).mul (hinge_continuous.comp
    (show Continuous (fun s : ℝ => d-s) from continuous_const.sub continuous_id))
  (intervalIntegral.integral_of_le (hd₁.trans hd₂)).symm.trans <|
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) d)
      (hc.intervalIntegrable d R)).symm.trans <|
        (congrArg₂ (· + ·) he hz).trans (add_zero _)

lemma hinge_half (d : ℝ) : hinge d = |d| / 2 + d / 2 := by
  grind [hinge, abs_eq_max_neg]

def tailSlope (δ : ℝ≥0) (R : ℝ) := 1/2 + A δ (-R)
def tailConstant (δ : ℝ≥0) (R x : ℝ) :=
  R * A δ (-R) + T δ (-R) - x * tailSlope δ R

variable {μ σ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] {M : ℝ}

lemma truncated_fubini (hd : δ ≠ 0) (hm : boundedSupport μ M) (x R : ℝ) :
    Integrable (fun t => ∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * hinge (t-x-s)) μ ∧
    (∫ s in Ioc (-R) R, ∫ t, cauchyPDFReal 0 δ s * hinge (t-x-s) ∂μ) =
      ∫ t, (∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * hinge (t-x-s)) ∂μ :=
  let f := fun (s t : ℝ) => cauchyPDFReal 0 δ s * hinge (t-x-s)
  let g := Function.uncurry f
  let hc : Continuous g :=
    ((kernel_continuous hd).comp continuous_fst).mul
      (hinge_continuous.comp ((continuous_snd.sub continuous_const).sub continuous_fst))
  let ρ := (volume : Measure ℝ).restrict (Ioc (-R) R)
  let hb := (isCompact_Icc (a := -R) (b := R) |>.prod
    (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn hc.continuousOn
  let ha : ∀ᵐ z ∂ρ.prod μ, z.1 ∈ Ioc (-R) R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  let ht : ∀ᵐ z ∂ρ.prod μ, |z.2| ≤ M := Measure.quasiMeasurePreserving_snd.ae hm
  let hi : Integrable g (ρ.prod μ) := Integrable.of_bound hc.aestronglyMeasurable hb.choose
    ((ha.and ht).mono (fun z h => hb.choose_spec z ⟨Ioc_subset_Icc_self h.1,abs_le.mp h.2⟩))
  ⟨hi.integral_prod_right, integral_integral_swap (f := f) hi⟩

lemma truncated_source (hd : δ ≠ 0) {t : ℝ} (hr : |t-x| ≤ R) :
    hinge (t-x) - (∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * hinge (t-x-s)) =
      scaledLog δ (t-x) + (t * tailSlope δ R + tailConstant δ R x) :=
  (congrArg₂ (· - ·) (hinge_half (t-x)) (truncated_integral hd hr)).trans <|
    show |t-x|/2 + (t-x)/2 -
      (((t-x) + (-1)*(t-x))*A δ (t-x) - (-1)*T δ (t-x) -
        (((t-x) + (-1)*(-R))*A δ (-R) - (-1)*T δ (-R))) =
      |t-x|/2 - T δ (t-x) + (t*(1/2 + A δ (-R)) +
        (R * A δ (-R) + T δ (-R) - x * (1/2 + A δ (-R)))) from by ring

def truncated (δ : ℝ≥0) (R : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  w x - ∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * w (x+s)

lemma truncated_mixture (hd : δ ≠ 0) (hm : boundedSupport μ M) (hr : M+|x| ≤ R) :
    truncated δ R (mix μ hinge) x =
      mix μ (scaledLog δ) x + ((∫ t, t ∂μ) * tailSlope δ R + tailConstant δ R x) :=
  let hmul (s : ℝ) : cauchyPDFReal 0 δ s * mix μ hinge (x+s) =
      ∫ t, cauchyPDFReal 0 δ s * hinge (t-x-s) ∂μ :=
    (integral_const_mul (μ := μ) (cauchyPDFReal 0 δ s) (fun t => hinge (t-(x+s)))).symm.trans
      (integral_congr_ae (Eventually.of_forall (fun t =>
        congrArg (fun u => cauchyPDFReal 0 δ s * hinge u) (sub_add_eq_sub_sub t x s))))
  let hs := truncated_fubini hd hm x R
  let hi := (integral_congr_ae (μ := (volume : Measure ℝ).restrict (Ioc (-R) R))
    (Eventually.of_forall hmul)).trans hs.2
  let c := tailConstant δ R x
  let h1 : Integrable (fun t => t * tailSlope δ R) μ :=
    (bounded_integral hm continuous_id').mul_const _
  let h2 : Integrable (fun _ : ℝ => c) μ := integrable_const _
  let h3 : (∫ _ : ℝ, c ∂μ) = c :=
    (integral_const _).trans ((congrArg (fun r : ℝ => r • c) probReal_univ).trans (one_smul _ _))
  let h4 := (integral_add h1 h2).trans (congrArg₂ (· + ·)
    (integral_mul_const (μ := μ) (tailSlope δ R) (fun t => t)) h3)
  (congrArg (mix μ hinge x - ·) hi).trans <|
    (integral_sub (mix_int hm hinge_continuous x) hs.1).symm.trans <|
      (integral_congr_ae (hm.mono (fun t ht =>
        truncated_source hd ((abs_sub t x).trans ((add_le_add_left ht |x|).trans hr))))).trans <|
      (integral_add (mix_int hm (log_continuous hd) x) (h1.add h2)).trans
        (congrArg (mix μ (scaledLog δ) x + ·) h4)

lemma truncated_difference (hd : δ ≠ 0) (hm : boundedSupport μ M)
    (hs : boundedSupport σ M) (hr : M+|x| ≤ R)
    (he : (∫ t, t ∂σ) = ∫ t, t ∂μ) :
    truncated δ R (mix σ hinge - mix μ hinge) x =
      mix σ (scaledLog δ) x - mix μ (scaledLog δ) x :=
  let hint {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : boundedSupport ν M) :
      IntegrableOn (fun s => cauchyPDFReal 0 δ s * mix ν hinge (x+s)) (Ioc (-R) R) :=
    ((kernel_continuous hd).mul ((mix_continuous h hinge_continuous).comp
      (continuous_const.add continuous_id))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let hmain :
      (∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * (mix σ hinge - mix μ hinge) (x+s)) =
        (∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * mix σ hinge (x+s)) -
          ∫ s in Ioc (-R) R, cauchyPDFReal 0 δ s * mix μ hinge (x+s) :=
    (integral_congr_ae (Eventually.of_forall (fun s =>
      mul_sub (cauchyPDFReal 0 δ s) (mix σ hinge (x+s)) (mix μ hinge (x+s))))).trans
      (integral_sub (hint hs) (hint hm))
  let hdiff : truncated δ R (mix σ hinge - mix μ hinge) x =
      truncated δ R (mix σ hinge) x - truncated δ R (mix μ hinge) x :=
    (congrArg (mix σ hinge x - mix μ hinge x - ·) hmain).trans
      (sub_sub_sub_comm _ _ _ _)
  let e := (truncated_mixture hd hs hr).trans (congrArg (fun t =>
    mix σ (scaledLog δ) x + (t * tailSlope δ R + tailConstant δ R x)) he)
  hdiff.trans ((congrArg₂ (· - ·) e (truncated_mixture hd hm hr)).trans
    (add_sub_add_right_eq_sub _ _ _))

lemma compact_truncation (δ : ℝ≥0) {w : ℝ → ℝ} (h : HasCompactSupport w) (m x : ℝ) :
    ∃ R, m ≤ R ∧ L δ w x = truncated δ R w x :=
  let hb := (show IsCompact (tsupport w) from h).exists_bound_of_continuousOn
    (f := fun t => t) continuous_id'.continuousOn
  let R := max m (hb.choose + |x| + 1)
  let ho (s : ℝ) (hn : s ∉ Ioc (-R) R) : cauchyPDFReal 0 δ s * w (x+s) = 0 :=
    let hout : x+s ∉ tsupport w := fun ht =>
      let hh := (Real.norm_eq_abs (x+s)).symm.trans_le (hb.choose_spec _ ht)
      let hs : |s| ≤ hb.choose + |x| :=
        (congrArg abs (add_sub_cancel_left x s)).symm.trans_le
          ((abs_sub (x+s) x).trans (add_le_add_left hh _))
      let hsr : |s| < R := hs.trans_lt ((lt_add_one _).trans_le (le_max_right _ _))
      hn ⟨(abs_lt.mp hsr).1,(abs_lt.mp hsr).2.le⟩
    (congrArg (cauchyPDFReal 0 δ s * ·) (image_eq_zero_of_notMem_tsupport hout)).trans
      (mul_zero _)
  ⟨R,le_max_left _ _,congrArg (w x - ·) (setIntegral_eq_integral_of_forall_compl_eq_zero ho).symm⟩

lemma hinge_left (hm : boundedSupport μ M) (hx : x ≤ -M) :
    mix μ hinge x = (∫ t, t ∂μ) - x :=
  let hu : (∫ _ : ℝ, x ∂μ) = x :=
    (integral_const _).trans ((congrArg (fun r : ℝ => r • x) probReal_univ).trans (one_smul _ _))
  (integral_congr_ae (hm.mono (fun t ht =>
      show hinge (t-x) = t-x from max_eq_left (sub_nonneg.mpr (hx.trans (abs_le.mp ht).1))))).trans
    ((integral_sub (bounded_integral hm continuous_id') (integrable_const x)).trans
      (congrArg ((∫ t, t ∂μ) - ·) hu))

theorem recovered_moment (hm : boundedSupport μ M) (hs : boundedSupport σ M)
    (hc : HasCompactSupport (mix σ hinge - mix μ hinge)) :
    (∫ t, t ∂σ) = ∫ t, t ∂μ :=
  let hb := (show IsCompact (tsupport (mix σ hinge - mix μ hinge)) from hc).bddBelow
  let x := min (-M) (hb.choose - 1)
  let hx : x ≤ -M := min_le_left _ _
  let hn : x ∉ tsupport (mix σ hinge - mix μ hinge) :=
    fun h => ((min_le_right _ _).trans_lt (sub_lt_self hb.choose zero_lt_one)).not_ge
      (hb.choose_spec h)
  let he : mix σ hinge x = mix μ hinge x :=
    sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := mix σ hinge - mix μ hinge) (x := x) hn)
  sub_left_inj.mp ((hinge_left hs hx).symm.trans (he.trans (hinge_left hm hx)))

theorem recovered_potential (hd : δ ≠ 0) (hm : boundedSupport μ M)
    (hs : boundedSupport σ M) (hc : HasCompactSupport (mix σ hinge - mix μ hinge)) (x : ℝ) :
    Real.pi * L δ (mix σ hinge - mix μ hinge) x =
      mix σ (height δ) x - mix μ (height δ) x :=
  let he := recovered_moment hm hs hc
  let hr := compact_truncation δ hc (M+|x|) x
  let hl := hr.choose_spec.2.trans (truncated_difference hd hm hs hr.choose_spec.1 he)
  (congrArg (Real.pi * ·) hl).trans <|
    (mul_sub _ _ _).trans <|
      (congrArg₂ (· - ·) (mixed_height hd hs x) (mixed_height hd hm x)).trans
        (add_sub_add_left_eq_sub _ _ _)

#print axioms recovered_moment
#print axioms recovered_potential

/-- Averaged potential is above the target everywhere, with equality in
the positivity region. The hypothesis rep is the representation of the
convex solution by the hinge transform of a probability. -/
theorem averaged_contact (hd : δ ≠ 0) (hm : boundedSupport μ M)
    (hs : boundedSupport σ M) (b : ℝ) (Φ : ℝ → ℝ) (hc : Continuous Φ)
    (hk : HasCompactSupport Φ) (hp : 0 ≤ Φ) (hu : ∀ x, forcing δ μ b x ≤ L δ Φ x)
    (rep : mix μ hinge + solution δ (forcing δ μ b) = mix σ hinge) (x : ℝ) :
    (δ:ℝ) * b ≤ mix σ (height δ) x ∧
      (0 < solution δ (forcing δ μ b) x → mix σ (height δ) x = (δ:ℝ) * b) :=
  let hf : Continuous (forcing δ μ b) :=
    (continuous_const.sub (mix_continuous hm (height_continuous hd))).div_const _
  let B : Barrier δ (forcing δ μ b) Φ := ⟨hd,hf,hc,hk,hp,hu⟩
  let D := solution δ (forcing δ μ b)
  let hD : mix σ hinge - mix μ hinge = D :=
    (congrArg (· - mix μ hinge) rep.symm).trans (add_sub_cancel_left _ _)
  let ht := hD.symm ▸ B.solution_support
  let hL : Real.pi * L δ D x = mix σ (height δ) x - mix μ (height δ) x :=
    (congrArg (fun w => Real.pi * L δ w x) hD.symm).trans (recovered_potential hd hm hs ht x)
  let hmj := (div_le_iff₀ Real.pi_pos).mp
    (show ((δ:ℝ) * b - mix μ (height δ) x) / Real.pi ≤ L δ D x from B.solution_majorant x)
  let hle : (δ:ℝ) * b ≤ mix σ (height δ) x :=
    by linarith only [hmj, hL]
  let hact (hx : 0 < D x) : mix σ (height δ) x = (δ:ℝ) * b :=
    let he := (eq_div_iff Real.pi_pos.ne').mp
      (show L δ D x = ((δ:ℝ) * b - mix μ (height δ) x) / Real.pi from B.solution_active x hx)
    sub_left_inj.mp (hL.symm.trans ((mul_comm _ _).trans he))
  ⟨hle, hact⟩

#print axioms averaged_contact

end
end CoveringObstacle.Exact

/-!
# Representation of the convex function by a probability

The monotone right derivative determines a Stieltjes measure. Its right
limit is the same almost everywhere, so layer cake and the right-hand
fundamental theorem identify the hinge transform.
-/

namespace CoveringObstacle.Exact
open Set MeasureTheory Filter
open scoped NNReal Topology
noncomputable section

variable {σ : Measure ℝ} [IsProbabilityMeasure σ] {M x y : ℝ}

lemma hinge_layer (h : boundedSupport σ M) (x y : ℝ) (hm : M ≤ y) (hx : x ≤ y) :
    mix σ hinge x = ∫ t in x..y, σ.real (Ioi t) :=
  let f (s : ℝ) := σ.real (Ioi (x+s))
  let h1 := (mix_int h hinge_continuous x).integral_eq_integral_meas_lt
    (Eventually.of_forall (fun _ => le_max_right _ _))
  let h2 : (∫ s in Ioi (0:ℝ), σ.real {t | s < hinge (t-x)}) = ∫ s in Ioi 0, f s :=
    setIntegral_congr_fun measurableSet_Ioi (fun s hs =>
      let e : {t | s < hinge (t-x)} = Ioi (x+s) :=
        Set.ext (fun t => show s < max (t-x) 0 ↔ x+s < t from by grind)
      congrArg σ.real e)
  let ho (s : ℝ) (hn : s ∉ Iic (y-x)) : f s = 0 :=
    let hh : y < x+s := sub_lt_iff_lt_add'.mp (lt_of_not_ge hn)
    let hz : σ (Ioi (x+s)) = 0 := measure_mono_null
      (show Ioi (x+s) ⊆ {t | ¬ |t| ≤ M} from fun t ht =>
        (hm.trans_lt (hh.trans ht)).not_ge ∘ (le_abs_self t).trans)
      (ae_iff.mp h)
    (congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero
  let he := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := (volume : Measure ℝ).restrict (Ioi 0)) ho
  let he' : (∫ s in Ioi (0:ℝ), f s) = ∫ s in Ioc (0:ℝ) (y-x), f s :=
    he.symm.trans (congrArg (fun m : Measure ℝ => ∫ s, f s ∂m)
      ((Measure.restrict_restrict measurableSet_Iic).trans
        (congrArg (volume.restrict ·) (inter_comm _ _))))
  let hi := intervalIntegral.integral_comp_add_left (fun t => σ.real (Ioi t)) x
    (a := 0) (b := y-x)
  h1.trans <| h2.trans <| he'.trans <|
    (intervalIntegral.integral_of_le (sub_nonneg.mpr hx)).symm.trans <| hi.trans <|
      congrArg₂ (fun a b => ∫ t in a..b, σ.real (Ioi t)) (add_zero x) (add_sub_cancel x y)

def rightSlope (w : ℝ → ℝ) (t : ℝ) := derivWithin w (Ioi t) t

variable {w : ℝ → ℝ}

lemma rightSlope_mono (hw : ConvexOn ℝ univ w) : Monotone (rightSlope w) :=
  fun a b h => hw.monotoneOn_rightDeriv
    ((interior_univ (X := ℝ)).symm ▸ mem_univ a) ((interior_univ (X := ℝ)).symm ▸ mem_univ b) h

lemma slope_left {m : ℝ} (hl : ∀ t, t < -M → w t = m-t) (hx : x < -M) :
    rightSlope w x = -1 :=
  let hd : HasDerivAt w (-1) x :=
    ((hasDerivAt_id' x).const_sub m).congr_of_eventuallyEq ((gt_mem_nhds hx).mono hl)
  hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

lemma slope_right (hr : ∀ t, M < t → w t = 0) (hx : M < x) :
    rightSlope w x = 0 :=
  let hd : HasDerivAt w 0 x :=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ((lt_mem_nhds hx).mono hr)
  hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)

lemma tail_constant {g : ℝ → ℝ} (hg : Monotone g) {c : ℝ}
    (h : g =ᶠ[𝓝 x] fun _ => c) : hg.stieltjesFunction x = c :=
  let hc : ContinuousAt g x := continuousAt_const.congr h.symm
  (hg.continuousWithinAt_Ioi_iff_rightLim_eq.mp hc.continuousWithinAt).trans h.eq_of_nhds

lemma stieltjes_supported (G : StieltjesFunction ℝ)
    (h₁ : Tendsto G atBot (𝓝 (-1))) (h₂ : Tendsto G atTop (𝓝 0))
    (hl : G (-M) = -1) (hr : G M = 0) :
    IsProbabilityMeasure G.measure ∧ boundedSupport G.measure M :=
  let hval : ENNReal.ofReal ((0:ℝ) - -1) = 1 := by simp
  let hp : IsProbabilityMeasure G.measure := ⟨(G.measure_univ h₁ h₂).trans hval⟩
  let hl' : G.measure (Iic (-M)) = 0 := (G.measure_Iic h₁ _).trans
    ((congrArg ENNReal.ofReal ((congrArg (· - (-1:ℝ)) hl).trans (sub_self _))).trans
      ENNReal.ofReal_zero)
  let hr' : G.measure (Ioi M) = 0 := (G.measure_Ioi h₂ _).trans
    ((congrArg ENNReal.ofReal ((congrArg ((0:ℝ) - ·) hr).trans (sub_self _))).trans
      ENNReal.ofReal_zero)
  let ha : ∀ᵐ t ∂G.measure, t ∉ Iic (-M) := ae_iff.mpr (measure_mono_null
    (fun _ hh => not_not.mp hh) hl')
  let hb : ∀ᵐ t ∂G.measure, t ∉ Ioi M := ae_iff.mpr (measure_mono_null
    (fun _ hh => not_not.mp hh) hr')
  ⟨hp, (ha.and hb).mono (fun _ ht =>
    abs_le.mpr ⟨le_of_not_ge ht.1,le_of_not_gt ht.2⟩)⟩

lemma stieltjes_tail {g : ℝ → ℝ} (hg : Monotone g)
    (ht : Tendsto hg.stieltjesFunction atTop (𝓝 0)) :
    ∀ᵐ t : ℝ, hg.stieltjesFunction.measure.real (Ioi t) = -g t :=
  let ha : ∀ᵐ t : ℝ, ContinuousAt g t :=
    ae_iff.mpr (hg.countable_not_continuousAt.measure_zero volume)
  let G := hg.stieltjesFunction
  ha.mono (fun t h =>
    let he : G t = g t := hg.continuousWithinAt_Ioi_iff_rightLim_eq.mp h.continuousWithinAt
    (congrArg ENNReal.toReal (G.measure_Ioi ht t)).trans <|
      (ENNReal.toReal_ofReal (sub_nonneg.mpr (G.mono.ge_of_tendsto ht t))).trans
        ((zero_sub _).trans (congrArg Neg.neg he)))

theorem convex_representation (hw : ConvexOn ℝ univ w) (hc : Continuous w)
    (M m : ℝ) (hl : ∀ t, t < -M → w t = m-t) (hr : ∀ t, M < t → w t = 0) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ boundedSupport σ (M+1) ∧ w = mix σ hinge :=
  let g := rightSlope w
  let hg : Monotone g := rightSlope_mono hw
  let G := hg.stieltjesFunction
  let evalL (t : ℝ) (ht : t < -M) : G t = -1 :=
    tail_constant hg ((gt_mem_nhds ht).mono (fun _ hh => slope_left hl hh))
  let evalR (t : ℝ) (ht : M < t) : G t = 0 :=
    tail_constant hg ((lt_mem_nhds ht).mono (fun _ hh => slope_right hr hh))
  let left : Tendsto G atBot (𝓝 (-1)) := tendsto_const_nhds.congr'
    ((eventually_lt_atBot (-M)).mono (fun t ht => (evalL t ht).symm))
  let right : Tendsto G atTop (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop M).mono (fun t ht => (evalR t ht).symm))
  let sup := stieltjes_supported G left right
    (evalL (-(M+1)) (neg_lt_neg (lt_add_one M))) (evalR (M+1) (lt_add_one M))
  letI hp := sup.1
  let he (x : ℝ) : w x = mix G.measure hinge x :=
    let y := max (M+1) x
    let hy : M+1 ≤ y := le_max_left _ _
    let hj : x ≤ y := le_max_right _ _
    let hd (t : ℝ) : HasDerivWithinAt w (g t) (Ioi t) t :=
      hw.hasDerivWithinAt_rightDeriv_of_mem_interior
        ((interior_univ (X := ℝ)).symm ▸ mem_univ t)
    let hi : (∫ t in x..y, g t) = w y - w x :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right hc.continuousOn
        (fun t _ => hd t) hg.intervalIntegrable
    let hv : w y = 0 := hr y ((lt_add_one M).trans_le hy)
    let ha : (∫ t in x..y, G.measure.real (Ioi t)) = ∫ t in x..y, -g t :=
      intervalIntegral.integral_congr_ae ((stieltjes_tail hg right).mono (fun _ h _ => h))
    ((hinge_layer sup.2 x y hy hj).trans <| ha.trans <|
      intervalIntegral.integral_neg.trans <| (congrArg Neg.neg hi).trans <|
        (neg_sub _ _).trans ((congrArg (w x - ·) hv).trans (sub_zero _))).symm
  ⟨G.measure,hp,sup.2,funext he⟩

#print axioms hinge_layer
#print axioms convex_representation

lemma hinge_right {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : boundedSupport μ M)
    (hx : M ≤ x) : mix μ hinge x = 0 :=
  (integral_congr_ae (hm.mono (fun t ht => show hinge (t-x) = 0 from
      max_eq_right (sub_nonpos.mpr ((abs_le.mp ht).2.trans hx))))).trans (integral_zero _ _)

/-- Fixed scale conclusion of Sections 2.1 and 2.2. For any upper barrier
supported in the prescribed interval the new probability has a common
support bound independent of scale, the right moment and hinge excess,
and the exact height-averaged contact condition. -/
theorem exists_regularized {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ : ℝ≥0}
    (hd : δ ≠ 0) (hm : boundedSupport μ M) (b : ℝ) (Φ : ℝ → ℝ)
    (hc : Continuous Φ) (hk : HasCompactSupport Φ) (hp : 0 ≤ Φ)
    (hu : ∀ x, forcing δ μ b x ≤ L δ Φ x) (ho : ∀ x, M < |x| → Φ x = 0) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧ boundedSupport σ (M+1) ∧
      (∫ t, t ∂σ) = (∫ t, t ∂μ) ∧
      mix μ hinge + solution δ (forcing δ μ b) = mix σ hinge ∧
      (∀ x, 0 ≤ solution δ (forcing δ μ b) x) ∧
      ∀ x, (δ:ℝ) * b ≤ mix σ (height δ) x ∧
        (0 < solution δ (forcing δ μ b) x → mix σ (height δ) x = (δ:ℝ) * b) :=
  let hf : Continuous (forcing δ μ b) :=
    (continuous_const.sub (mix_continuous hm (height_continuous hd))).div_const _
  let B : Barrier δ (forcing δ μ b) Φ := ⟨hd,hf,hc,hk,hp,hu⟩
  let D := solution δ (forcing δ μ b)
  let hz (x : ℝ) (hx : M < |x|) : D x = 0 :=
    le_antisymm ((B.solution_bound.upper x).trans_eq (ho x hx)) (B.solution_bound.lower x)
  let cv := height_convex hd hm b Φ hc hk hp hu
  let ct : Continuous (mix μ hinge + D) :=
    (mix_continuous hm hinge_continuous).add B.solution_continuous
  let left (t : ℝ) (ht : t < -M) : (mix μ hinge + D) t = (∫ s, s ∂μ) - t :=
    let h : M < |t| := ((neg_neg M).symm.trans_lt (neg_lt_neg ht)).trans_le (neg_le_abs t)
    (congrArg₂ (· + ·) (hinge_left hm ht.le) (hz t h)).trans (add_zero _)
  let right (t : ℝ) (ht : M < t) : (mix μ hinge + D) t = 0 :=
    (congrArg₂ (· + ·) (hinge_right hm ht.le) (hz t (ht.trans_le (le_abs_self _)))).trans
      (add_zero _)
  let ⟨σ,hσ,hs,rep⟩ := convex_representation cv ct M (∫ t, t ∂μ) left right
  letI := hσ
  let hmb : boundedSupport μ (M+1) := hm.mono (fun _ h => h.trans (lt_add_one _).le)
  let hD : mix σ hinge - mix μ hinge = D :=
    (congrArg (· - mix μ hinge) rep.symm).trans (add_sub_cancel_left _ _)
  let ht := hD.symm ▸ B.solution_support
  ⟨σ,hσ,hs,recovered_moment hmb hs ht,rep,B.solution_bound.lower,
    averaged_contact hd hmb hs b Φ hc hk hp hu rep⟩

#print axioms exists_regularized

end
end CoveringObstacle.Exact
