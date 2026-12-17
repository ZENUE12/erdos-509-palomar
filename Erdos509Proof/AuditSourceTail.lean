module

public import Erdos509Proof.AuditComposite

@[expose] public section


/-! A point-source logarithm with its two first partials far from a bounded box. -/
namespace LocalComparison.Smooth
open Set Filter MeasureTheory FarField
open scoped Topology ContDiff
noncomputable section

variable {z a : Point} {A : ℝ}

theorem box_coord_iff : a ∈ box A ↔ |a.1| ≤ A ∧ |a.2| ≤ A :=
  and_congr abs_le.symm abs_le.symm

theorem sqrad_pos_far (hA : 0 < A) (hz : 4*A ≤ rad z) : 0 < sqrad z :=
  (sq_pos_of_pos ((mul_pos zero_lt_four hA).trans_le hz)).trans_eq (rad_sq z)

theorem far_bound (hA : 0 < A) (hz : 4*A ≤ rad z) : 8*A^2 ≤ sqrad z :=
  let hs := pow_le_pow_left₀ (mul_pos zero_lt_four hA).le hz 2
  by linarith only [hs, rad_sq z, sq_nonneg A]

theorem far_outside (hA : 0 < A) (hz : 4*A ≤ rad z) : z ∉ box A :=
  fun h =>
    let h₁ : sqrad z ≤ 2*A^2 := coord_bound (box_coord_iff.mp h).1 (box_coord_iff.mp h).2
    by linarith only [h₁, far_bound hA hz, sq_pos_of_pos hA]

theorem far_sub_bound (hA : 0 < A) (hz : 4*A ≤ rad z) (ha : a ∈ box A) :
    sqrad z / 4 ≤ sqrad (z-a) :=
  dist_sq_lower (half_radius (far_bound hA hz) (box_coord_iff.mp ha).1 (box_coord_iff.mp ha).2)

theorem log_rad_eq (z : Point) : Real.log (rad z) = Real.log (sqrad z)/2 :=
  Real.log_sqrt (sqrad_nonneg z)

theorem source_value_far (hA : 0 < A) (hz : 4*A ≤ rad z) (ha : a ∈ box A) :
    |source a z - Real.log (rad z)| ≤ 4*A / rad z :=
  let ht := box_coord_iff.mp ha
  let hs := sqrad_pos_far hA hz
  let hr := (mul_pos zero_lt_four hA).trans_le hz
  let hk : |source a z - Real.log (sqrad z)/2 +
      (z.1*a.1 + z.2*a.2)/sqrad z| ≤ 2*(sqrad a / sqrad z) :=
    kernel_expansion hs (half_radius (far_bound hA hz) ht.1 ht.2)
  let hx := mul_le_mul (abs_x_le_rad z) ht.1 (abs_nonneg _) hr.le
  let hy := mul_le_mul (abs_y_le_rad z) ht.2 (abs_nonneg _) hr.le
  let hq : |z.1*a.1 + z.2*a.2| ≤ 2*(rad z*A) :=
    (abs_add_le _ _).trans ((add_le_add ((abs_mul ..).le.trans hx)
      ((abs_mul ..).le.trans hy)).trans_eq (two_mul _).symm)
  let hq' : |(z.1*a.1 + z.2*a.2) / sqrad z| ≤ 2*(rad z*A) / sqrad z :=
    (abs_div _ _).trans_le <| (congrArg (|z.1*a.1 + z.2*a.2| / ·) (abs_of_pos hs)).trans_le
      (div_le_div_of_nonneg_right hq hs.le)
  let hsq : sqrad a ≤ 2*A^2 := coord_bound ht.1 ht.2
  let hm : 2*(sqrad a / sqrad z) + 2*(rad z*A) / sqrad z ≤ 4*A / rad z :=
    let hu : 2*sqrad a + 2*(rad z*A) ≤ 4*A*rad z :=
      by linarith only [hsq, mul_le_mul_of_nonneg_right hz hA.le, sq_nonneg A]
    let hd := div_le_div_of_nonneg_right hu hs.le
    by simpa only [mul_div_assoc, add_div, ← rad_sq z, pow_two, mul_div_mul_right _ _ hr.ne']
      using hd
  let h := abs_le.mp hk
  let h' := abs_le.mp hq'
  abs_le.mpr ⟨by linarith only [h.1, h'.2, hm, log_rad_eq z],
    by linarith only [h.2, h'.1, hm, log_rad_eq z]⟩

private theorem inversion_identity (x y u v : ℝ) :
    ((x-u)*(x^2+y^2) - ((x-u)^2+(y-v)^2)*x)^2 +
    ((y-v)*(x^2+y^2) - ((x-u)^2+(y-v)^2)*y)^2 =
      (u^2+v^2)*(x^2+y^2)*((x-u)^2+(y-v)^2) := by ring

private theorem ratio_bound {u x D S A : ℝ} (hd : 0 < D) (hs : 0 < S)
    (hA : 0 < A) (h : (u*S-D*x)^2 ≤ (4*A*D)^2) :
    |u/D - x/S| ≤ 4*A / S :=
  let he := abs_le_of_sq_le_sq h (mul_pos (mul_pos zero_lt_four hA) hd).le
  let h' := div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr he) hs.le
  by simpa only [div_sub_div _ _ hd.ne' hs.ne', div_mul_eq_div_div, abs_div,
    abs_of_pos hd, abs_of_pos hs] using h'

theorem source_gradient_far (hA : 0 < A) (hz : 4*A ≤ rad z) (ha : a ∈ box A) :
    |Dx (source a) z - z.1 / sqrad z| ≤ 4*A / sqrad z ∧
    |Dy (source a) z - z.2 / sqrad z| ≤ 4*A / sqrad z :=
  let hx := box_coord_iff.mp ha
  let hs := sqrad_pos_far hA hz
  let hd : 0 < sqrad (z-a) := (div_pos hs zero_lt_four).trans_le (far_sub_bound hA hz ha)
  let hf : ((z.1-a.1)*sqrad z - sqrad (z-a)*z.1)^2 +
      ((z.2-a.2)*sqrad z - sqrad (z-a)*z.2)^2 ≤ (4*A*sqrad (z-a))^2 :=
    let h₁ : sqrad a ≤ 2*A^2 := coord_bound hx.1 hx.2
    let h₂ : sqrad z ≤ 4*sqrad (z-a) := by linarith only [far_sub_bound hA hz ha]
    let h₃ := mul_le_mul h₁ h₂ hs.le (show 0 ≤ 2*A^2 from by positivity)
    let h₄ := mul_le_mul_of_nonneg_right h₃ hd.le
    let h₅ : sqrad a*sqrad z*sqrad (z-a) ≤ (4*A*sqrad (z-a))^2 :=
      by linarith only [h₄, sq_nonneg (A*sqrad (z-a))]
    (inversion_identity z.1 z.2 a.1 a.2).trans_le h₅
  let hn : z ≠ a := fun e => far_outside hA hz (e.symm ▸ ha)
  ⟨(congrArg (fun d => |d - z.1 / sqrad z|) (Dx_source hn)).trans_le <|
      ratio_bound hd hs hA ((le_add_of_nonneg_right (sq_nonneg _)).trans hf),
   (congrArg (fun d => |d - z.2 / sqrad z|) (Dy_source hn)).trans_le <|
      ratio_bound hd hs hA ((le_add_of_nonneg_left (sq_nonneg _)).trans hf)⟩

#print axioms source_gradient_far
#print axioms source_value_far
end
end LocalComparison.Smooth
