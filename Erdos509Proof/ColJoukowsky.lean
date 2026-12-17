module

public import Erdos509Proof.ColMaximum

@[expose] public section


/-!
The Joukowsky disk coordinates and the two boundary sources obtained
by lifting a real source in the slit.
-/

open Set Filter MeasureTheory CenteredExclusion
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Joukowsky

/-- The orientation places positive imaginary part inside the upper half-plane. -/
def J (w : Point) : Point :=
  ((1+sqrad w)*w.1/(2*sqrad w), (1-sqrad w)*w.2/(2*sqrad w))

def plus (t : ℝ) : Point := (t, Real.sqrt (1-t^2))
def minus (t : ℝ) : Point := (t, -Real.sqrt (1-t^2))

lemma plus_cont : Continuous plus :=
  continuous_id.prodMk (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))

lemma minus_cont : Continuous minus :=
  continuous_id.prodMk (Real.continuous_sqrt.comp (continuous_const.sub
    (continuous_id.pow 2))).neg

variable {w : Point} {t : ℝ}

lemma plus_mem (ht : |t| ≤ 1) : plus t ∈ circle :=
  (congrArg (t^2 + ·) (Real.sq_sqrt
    (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ht)))).trans
    (add_sub_cancel _ _)

lemma minus_mem (ht : |t| ≤ 1) : minus t ∈ circle :=
  (congrArg (t^2 + ·) (neg_sq (Real.sqrt (1-t^2)))).trans
    (show sqrad (plus t) = 1 from plus_mem ht)

lemma J_smooth (hw : w ≠ 0) : ContDiffAt ℝ ∞ J w :=
  have hd := (mul_pos zero_lt_two (sqrad_pos hw)).ne'
  have hf := smooth_sqrad.contDiffAt (x := w)
  (((contDiffAt_const.add hf).mul contDiffAt_fst).div
    (contDiffAt_const.mul hf) hd).prodMk
      (((contDiffAt_const.sub hf).mul contDiffAt_snd).div (contDiffAt_const.mul hf) hd)


lemma J_boundary (hw : w ∈ circle) : J w = (w.1,0) :=
  have he : sqrad w = 1 := hw
  by simp only [J, he, mul_one, sub_self, zero_mul, zero_div, one_add_one_eq_two,
    mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]

lemma plus_distance (ht : |t| ≤ 1) (w : Point) :
    sqrad (w - plus t) = 1 + sqrad w - 2*w.1*t - 2*w.2*Real.sqrt (1-t^2) :=
  have h2 := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ht))
  show (w.1-t)^2+(w.2-Real.sqrt (1-t^2))^2 =
      1 + (w.1^2+w.2^2) - 2*w.1*t - 2*w.2*Real.sqrt (1-t^2) from
    by linarith only [h2]


lemma minus_distance (ht : |t| ≤ 1) (w : Point) :
    sqrad (w - minus t) = 1 + sqrad w - 2*w.1*t + 2*w.2*Real.sqrt (1-t^2) :=
  have h2 := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ht))
  show (w.1-t)^2+(w.2- -Real.sqrt (1-t^2))^2 =
      1 + (w.1^2+w.2^2) - 2*w.1*t + 2*w.2*Real.sqrt (1-t^2) from
    by linarith only [h2]

lemma distance_product (ht : |t| ≤ 1) (w : Point) :
    sqrad (w - plus t) * sqrad (w - minus t) =
      (1+sqrad w-2*w.1*t)^2 - 4*w.2^2*(1-t^2) :=
  have h2 := Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ht))
  (congrArg₂ (· * ·) (plus_distance ht w) (minus_distance ht w)).trans
    (by linear_combination -4 * w.2^2 * h2)

lemma J_distance_aux {x y q : ℝ} (hq : 0 < q) (he : x^2+y^2 = q) (t : ℝ) :
    4*q * (((1+q)*x/(2*q)-t)^2 + ((1-q)*y/(2*q))^2) =
      (1+q-2*x*t)^2 - 4*y^2*(1-t^2) := by
  field_simp
  linear_combination 4 * ((1+q)^2-4*q*t^2) * he


lemma J_distance (hq : 0 < sqrad w) (ht : |t| ≤ 1) :
    4*sqrad w*sqrad (J w - (t,0)) = sqrad (w-plus t)*sqrad (w-minus t) :=
  have he : sqrad (J w - (t,0)) = ((J w).1-t)^2 + (J w).2^2 :=
    congrArg (fun y => ((J w).1-t)^2+y^2) (sub_zero _)
  (congrArg (4 * sqrad w * ·) he).trans
    ((J_distance_aux (x := w.1) (y := w.2) hq rfl t).trans (distance_product ht w).symm)

lemma separated (hw : w ∈ openUnit) {a : Point} (ha : a ∈ circle) : w ≠ a :=
  fun he => (ne_of_lt (show sqrad w < 1 from hw)) ((congrArg sqrad he).trans ha)

lemma log_four : Real.log 4 = 2 * Real.log 2 :=
  (congrArg Real.log (show (4:ℝ) = 2^2 from by norm_num)).trans (FarField.log_sq _)


lemma log_distance {q p n d : ℝ} (hq : 0 < q) (hp : 0 < p) (hn : 0 < n)
    (he : 4*q*d = p*n) :
    Real.log p/2 + Real.log n/2 = Real.log d/2 + (Real.log 2 + Real.log q/2) :=
  have hd : d ≠ 0 := right_ne_zero_of_mul (he.trans_ne (mul_pos hp hn).ne')
  have hL := (Real.log_mul hp.ne' hn.ne').symm.trans
    ((congrArg Real.log he.symm).trans
      (Real.log_mul (mul_pos zero_lt_four hq).ne' hd))
  have h4 := (Real.log_mul zero_lt_four.ne' hq.ne')
  by linarith only [hL, h4, log_four]

theorem source_pair (hw : w ∈ openUnit) (hw0 : w ≠ 0) (ht : |t| ≤ 1) :
    source (plus t) w + source (minus t) w =
      source (t,0) (J w) + (Real.log 2 + Real.log (sqrad w)/2) :=
  have hq := sqrad_pos hw0
  have hp := sqrad_pos (sub_ne_zero.mpr (separated hw (plus_mem ht)))
  have hn := sqrad_pos (sub_ne_zero.mpr (separated hw (minus_mem ht)))
  have he := J_distance hq ht
  log_distance hq hp hn he

lemma source_circle_zero {a : Point} (ha : a ∈ circle) : source a 0 = 0 :=
  have he : sqrad ((0 : Point)-a) = 1 :=
    (show sqrad ((0 : Point)-a) = sqrad a from by simp [sqrad]).trans ha
  show Real.log (sqrad ((0 : Point)-a))/2 = 0 from by rw [he, Real.log_one, zero_div]

#print axioms source_pair

end LocalComparison.Smooth.Joukowsky

end

