module

public import Erdos509Proof.ColScalar

@[expose] public section


/-! Derivatives of the two focal distances, including unit gradient
and the Laplacian identity away from each focus. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

variable {a : ℝ} {z : Point}

lemma focal_sq_x (a : ℝ) :
    Dx (fun w => focal a w^2) = fun w => 2*(w.1-a) := by
  funext w
  simp only [Dx, focal_sq]
  exact (KernelLine.denom a _ _).deriv

lemma focal_sq_y (a : ℝ) :
    Dy (fun w => focal a w^2) = fun w => 2*w.2 := by
  funext w
  simp only [Dy, focal_sq]
  simp

lemma focal_sq_lap (a : ℝ) (z : Point) :
    lap (fun w => focal a w^2) z = 4 := by
  rw [lap, focal_sq_x, focal_sq_y]
  have hx : Dx (fun w => 2*(w.1-a)) z = 2 :=
    (((hasDerivAt_id' z.1).sub_const a).const_mul (2:ℝ)).deriv.trans (mul_one _)
  have hy : Dy (fun w => 2*w.2) z = 2 :=
    ((hasDerivAt_id' z.2).const_mul (2:ℝ)).deriv.trans (mul_one _)
  rw [hx,hy]
  norm_num

lemma focal_x (hz : z ≠ (a,0)) : Dx (focal a) z = (z.1-a) / focal a z := by
  have hd := diff_of_smooth (focal_smooth hz)
  have h := Dx_scalar (((hasDerivAt_id' (focal a z)).pow 2).differentiableAt) hd
  change Dx (fun w => focal a w^2) z = deriv (fun x : ℝ => x^2) (focal a z)*Dx (focal a) z at h
  rw [focal_sq_x, square_deriv] at h
  exact (eq_div_iff (focal_pos hz).ne').mpr (by linarith only [h])

lemma focal_y (hz : z ≠ (a,0)) : Dy (focal a) z = z.2 / focal a z := by
  have hd := diff_of_smooth (focal_smooth hz)
  have h := Dy_scalar (((hasDerivAt_id' (focal a z)).pow 2).differentiableAt) hd
  change Dy (fun w => focal a w^2) z = deriv (fun x : ℝ => x^2) (focal a z)*Dy (focal a) z at h
  rw [focal_sq_y, square_deriv] at h
  exact (eq_div_iff (focal_pos hz).ne').mpr (by linarith only [h])

lemma focal_density (hz : z ≠ (a,0)) : density (focal a) z = 1 := by
  rw [density, focal_x hz, focal_y hz, div_pow, div_pow, ← add_div, ← focal_sq]
  exact div_self (pow_ne_zero _ (focal_pos hz).ne')

lemma focal_lap (hz : z ≠ (a,0)) : lap (focal a) z = 1 / focal a z := by
  have h := lap_square (focal_smooth hz)
  rw [focal_sq_lap,focal_density hz] at h
  exact (eq_div_iff (focal_pos hz).ne').mpr (by linarith only [h])

#print axioms focal_density
#print axioms focal_lap
end LocalComparison.Smooth.Ellipse
end
