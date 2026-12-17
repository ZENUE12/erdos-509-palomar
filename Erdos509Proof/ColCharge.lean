module

public import Erdos509Proof.ColLift

@[expose] public section


/-!
An exterior real source r lifts to a pole R with |R|>1 and r=(R+1/R)/2.
Its reciprocal a=1/R is the parameter in the ellipse contour formula.
-/

open Set Filter MeasureTheory CenteredExclusion
open scoped Topology ContDiff Classical
noncomputable section

namespace LocalComparison.Smooth.Joukowsky

def pole (r : ℝ) : ℝ :=
  if 0 ≤ r then r + Real.sqrt (r^2-1) else r - Real.sqrt (r^2-1)

def polePt (r : ℝ) : Point := (pole r,0)
def reciprocal (r : ℝ) := (pole r)⁻¹
def factor (a : ℝ) (w : Point) : ℝ := 1 - 2*a*w.1 + a^2*sqrad w

lemma pole_meas : Measurable pole :=
  have hs : Measurable (fun r : ℝ => Real.sqrt (r^2-1)) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_id.pow_const 2).sub measurable_const)
  Measurable.ite measurableSet_Ici (measurable_id.add hs) (measurable_id.sub hs)

lemma polePt_meas : Measurable polePt := pole_meas.prodMk measurable_const

lemma reciprocal_meas : Measurable reciprocal := pole_meas.inv

variable {r : ℝ}

lemma pole_abs (r : ℝ) : |pole r| = |r| + Real.sqrt (r^2-1) :=
  if h : 0 ≤ r then
    (congrArg abs (show pole r = r + Real.sqrt (r^2-1) from ite_eq_left h)).trans
      ((abs_of_nonneg (add_nonneg h (Real.sqrt_nonneg _))).trans
        (congrArg (· + Real.sqrt (r^2-1)) (abs_of_nonneg h).symm))
  else
    have hn := lt_of_not_ge h
    have he : pole r = r - Real.sqrt (r^2-1) := ite_eq_right h
    by rw [he, abs_of_neg (sub_neg.mpr (hn.trans_le (Real.sqrt_nonneg (r^2-1)))),
      abs_of_neg hn, neg_sub, sub_eq_add_neg, add_comm]


lemma pole_lower (r : ℝ) : |r| ≤ |pole r| :=
  (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans_eq (pole_abs r).symm

lemma pole_upper (r : ℝ) : |pole r| ≤ 2*|r| :=
  have h : Real.sqrt (r^2-1) ≤ |r| :=
    (Real.sqrt_le_sqrt (sub_le_self (r^2) zero_le_one)).trans_eq (Real.sqrt_sq_eq_abs _)
  (pole_abs r).trans_le ((add_le_add_right h _).trans_eq (two_mul _).symm)

lemma pole_ne (hr : 1 ≤ |r|) : pole r ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le (hr.trans (pole_lower r)))

lemma reciprocal_le (hr : 1 ≤ |r|) : |reciprocal r| ≤ 1 :=
  (abs_inv _).trans_le (inv_le_one_of_one_le₀ (hr.trans (pole_lower r)))

lemma pole_id (hr : 1 ≤ |r|) : (pole r)^2 - 2*r*pole r + 1 = 0 :=
  have hs := Real.sq_sqrt (sub_nonneg.mpr
    ((one_le_sq_iff₀ (abs_nonneg r)).mpr hr |>.trans_eq (sq_abs r)))
  if h : 0 ≤ r then
    have he : pole r = r + Real.sqrt (r^2-1) := ite_eq_left h
    he.symm ▸ (show (r + Real.sqrt (r^2-1))^2 - 2*r*(r + Real.sqrt (r^2-1)) + 1 = 0 from
      by linarith only [hs])
  else
    have he : pole r = r - Real.sqrt (r^2-1) := ite_eq_right h
    he.symm ▸ (show (r - Real.sqrt (r^2-1))^2 - 2*r*(r - Real.sqrt (r^2-1)) + 1 = 0 from
      by linarith only [hs])


variable {w : Point}

lemma pole_distance (hr : 1 ≤ |r|) (hw : w ∈ circle) :
    sqrad (w - polePt r) = 2*pole r * (r-w.1) :=
  have h : w.1^2+w.2^2 = 1 := hw
  show (w.1-pole r)^2+(w.2-0)^2 = 2*pole r*(r-w.1) from
    by linarith only [pole_id hr, h]

lemma pole_log (hr : 1 < |r|) (hw : w ∈ circle) :
    2 * source (polePt r) w = Real.log 2 + Real.log (pole r) + Real.log (w.1-r) :=
  have hne : r - w.1 ≠ 0 :=
    sub_ne_zero.mpr (fun he =>
      (not_le_of_gt hr) ((congrArg abs he).trans_le (closedUnit_bounds
        (z := w) (show sqrad w ≤ 1 from (show sqrad w = 1 from hw).le)).1))
  have ha := Real.log_mul (mul_ne_zero two_ne_zero (pole_ne hr.le)) hne
  have hb := Real.log_mul two_ne_zero (pole_ne hr.le)
  have hc : Real.log (r-w.1) = Real.log (w.1-r) :=
    (congrArg Real.log (neg_sub w.1 r).symm).trans (Real.log_neg_eq_log _)
  show 2 * (Real.log (sqrad (w-polePt r))/2) = _ from
    by rw [mul_div_cancel₀ _ two_ne_zero, pole_distance hr.le hw, ha, hb, hc]

lemma factor_ratio_aux {R : ℝ} (hR : R ≠ 0) (x y : ℝ) :
    1 - 2 * R⁻¹ * x + (R⁻¹)^2 * (x^2+y^2) =
      ((x-R)^2+(y-0)^2) / R^2 := by
  field_simp
  ring


lemma pole_zero (r : ℝ) : source (polePt r) 0 = Real.log (pole r) :=
  (Kernel.axis (0-pole r)).trans ((congrArg Real.log (zero_sub _)).trans
    (Real.log_neg_eq_log _))

lemma factor_log (hr : 1 < |r|) (hw : w ∈ closedUnit) :
    Real.log (factor (reciprocal r) w) =
      2 * source (polePt r) w - 2 * source (polePt r) 0 :=
  have hn : w ≠ polePt r :=
    fun he => (not_le_of_gt (hr.trans_le (pole_lower r)))
      (show |(polePt r).1| ≤ 1 from (closedUnit_bounds (he ▸ hw)).1)
  have h : factor (reciprocal r) w = sqrad (w - polePt r) / (pole r)^2 :=
    factor_ratio_aux (pole_ne hr.le) w.1 w.2
  have hd := (sqrad_pos (sub_ne_zero.mpr hn)).ne'
  have hq := (sq_pos_of_ne_zero (pole_ne hr.le)).ne'
  show Real.log (factor (reciprocal r) w) =
      2*(Real.log (sqrad (w-polePt r))/2) - 2*source (polePt r) 0 from
    by rw [h, Real.log_div hd hq, FarField.log_sq, pole_zero, mul_div_cancel₀ _ two_ne_zero]

def outer (ε B : ℝ) : Set Point :=
  {z | 1+ε ≤ |z.1|} ∩ (Icc (-2*B) (2*B) ×ˢ {0})

lemma outer_compact (ε B : ℝ) : IsCompact (outer ε B) :=
  (isCompact_Icc.prod isCompact_singleton).inter_left (isClosed_le continuous_const continuous_fst.abs)

variable {ε B : ℝ}

lemma pole_mem (hr : 1+ε ≤ |r| ∧ |r| ≤ B) : polePt r ∈ outer ε B :=
  have hh := abs_le.mp ((pole_upper r).trans (mul_le_mul_of_nonneg_left hr.2 zero_le_two))
  ⟨hr.1.trans (pole_lower r), ⟨(neg_mul 2 B).trans_le hh.1, hh.2⟩, rfl⟩

lemma unit_outside (hε : 0 < ε) (hw : w ∈ closedUnit) : w ∉ outer ε B :=
  fun hz => (not_le_of_gt (lt_add_of_pos_right 1 hε))
    (hz.1.trans (closedUnit_bounds hw).1)

#print axioms pole_log
#print axioms factor_log

end LocalComparison.Smooth.Joukowsky

end

