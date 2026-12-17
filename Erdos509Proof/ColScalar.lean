module

public import Erdos509Proof.ColFocus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section


/-!
First and second coordinate derivatives under scalar composition.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

variable {F : Scalar} {φ : ℝ → ℝ} {z : Point}

lemma scalar_derivative (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (deriv φ) :=
  (contDiff_infty_iff_deriv.mp h).2

lemma Dx_scalar (hφ : DifferentiableAt ℝ φ (F z)) (hF : DifferentiableAt ℝ F z) :
    Dx (fun w => φ (F w)) z = deriv φ (F z) * Dx F z :=
  (hφ.hasDerivAt.comp z.1 (hasDx hF)).deriv

lemma Dy_scalar (hφ : DifferentiableAt ℝ φ (F z)) (hF : DifferentiableAt ℝ F z) :
    Dy (fun w => φ (F w)) z = deriv φ (F z) * Dy F z :=
  (hφ.hasDerivAt.comp z.2 (hasDy hF)).deriv

lemma Dx_scalar_near (hφ : ContDiff ℝ ∞ φ) (hF : ContDiffAt ℝ ∞ F z) :
    Dx (fun w => φ (F w)) =ᶠ[𝓝 z] (fun w => deriv φ (F w) * Dx F w) :=
  (diff_near hF).mono (fun _ hw => Dx_scalar (hφ.differentiable (by simp) _) hw)

lemma Dy_scalar_near (hφ : ContDiff ℝ ∞ φ) (hF : ContDiffAt ℝ ∞ F z) :
    Dy (fun w => φ (F w)) =ᶠ[𝓝 z] (fun w => deriv φ (F w) * Dy F w) :=
  (diff_near hF).mono (fun _ hw => Dy_scalar (hφ.differentiable (by simp) _) hw)



lemma Dxx_scalar (hφ : ContDiff ℝ ∞ φ) (hF : ContDiffAt ℝ ∞ F z) :
    Dx (Dx (fun w => φ (F w))) z =
      deriv (deriv φ) (F z) * Dx F z * Dx F z + deriv φ (F z) * Dx (Dx F) z :=
  have hd := (scalar_derivative hφ).differentiable (by simp) (F z)
  have h1 : DifferentiableAt ℝ (fun w => deriv φ (F w)) z :=
    hd.comp z (diff_of_smooth hF)
  have h2 := diff_of_smooth (smoothAt_Dx hF)
  (Dx_congr (Dx_scalar_near hφ hF)).trans
    ((Dx_mul h1 h2).trans
      (congrArg (fun t => t * Dx F z + deriv φ (F z) * Dx (Dx F) z)
        (Dx_scalar hd (diff_of_smooth hF))))


lemma Dxy_scalar (hφ : ContDiff ℝ ∞ φ) (hF : ContDiffAt ℝ ∞ F z) :
    Dy (Dx (fun w => φ (F w))) z =
      deriv (deriv φ) (F z) * Dy F z * Dx F z + deriv φ (F z) * Dy (Dx F) z :=
  have hd := (scalar_derivative hφ).differentiable (by simp) (F z)
  have h1 : DifferentiableAt ℝ (fun w => deriv φ (F w)) z :=
    hd.comp z (diff_of_smooth hF)
  have h2 := diff_of_smooth (smoothAt_Dx hF)
  (Dy_congr (Dx_scalar_near hφ hF)).trans
    ((Dy_mul h1 h2).trans
      (congrArg (fun t => t * Dx F z + deriv φ (F z) * Dy (Dx F) z)
        (Dy_scalar hd (diff_of_smooth hF))))

lemma Dyy_scalar (hφ : ContDiff ℝ ∞ φ) (hF : ContDiffAt ℝ ∞ F z) :
    Dy (Dy (fun w => φ (F w))) z =
      deriv (deriv φ) (F z) * Dy F z * Dy F z + deriv φ (F z) * Dy (Dy F) z :=
  have hd := (scalar_derivative hφ).differentiable (by simp) (F z)
  have h1 : DifferentiableAt ℝ (fun w => deriv φ (F w)) z :=
    hd.comp z (diff_of_smooth hF)
  have h2 := diff_of_smooth (smoothAt_Dy hF)
  (Dy_congr (Dy_scalar_near hφ hF)).trans
    ((Dy_mul h1 h2).trans
      (congrArg (fun t => t * Dy F z + deriv φ (F z) * Dy (Dy F) z)
        (Dy_scalar hd (diff_of_smooth hF))))

theorem lap_scalar (hφ : ContDiff ℝ ∞ φ) (hF : ContDiffAt ℝ ∞ F z) :
    lap (fun w => φ (F w)) z =
      deriv (deriv φ) (F z) * density F z + deriv φ (F z) * lap F z :=
  have he (a b x y X Y : ℝ) :
      a*x*x+b*X + (a*y*y+b*Y) = a*(x^2+y^2)+b*(X+Y) := by ring
  (congrArg₂ (· + ·) (Dxx_scalar hφ hF) (Dyy_scalar hφ hF)).trans (he _ _ _ _ _ _)

lemma density_scalar (hφ : DifferentiableAt ℝ φ (F z)) (hF : DifferentiableAt ℝ F z) :
    density (fun w => φ (F w)) z = deriv φ (F z)^2 * density F z :=
  (congrArg₂ (fun x y => x^2+y^2) (Dx_scalar hφ hF) (Dy_scalar hφ hF)).trans
    (by rw [mul_pow, mul_pow, ← mul_add, density])


lemma square_deriv : deriv (fun x : ℝ => x^2) = fun x => 2*x :=
  funext (fun x => (((hasDerivAt_id' x).pow 2).congr_deriv (by simp)).deriv)

lemma square_deriv₂ : deriv (fun x : ℝ => 2*x) = fun _ => 2 :=
  funext (fun x => ((hasDerivAt_id' x).const_mul 2).deriv.trans (mul_one _))

lemma lap_square (hF : ContDiffAt ℝ ∞ F z) :
    lap (fun w => F w ^ 2) z = 2 * density F z + (2 * F z) * lap F z :=
  have hs : ContDiff ℝ ∞ (fun x : ℝ => x^2) := contDiff_id.pow 2
  (lap_scalar hs hF).trans (by rw [square_deriv, square_deriv₂])

lemma lap_cosh (hF : ContDiffAt ℝ ∞ F z) :
    lap (fun w => Real.cosh (F w)) z =
      Real.cosh (F z) * density F z + Real.sinh (F z) * lap F z :=
  (lap_scalar Real.contDiff_cosh hF).trans (by rw [Real.deriv_cosh, Real.deriv_sinh])

lemma density_cosh (hF : ContDiffAt ℝ ∞ F z) :
    density (fun w => Real.cosh (F w)) z =
      Real.sinh (F z)^2 * density F z :=
  (density_scalar (Real.hasDerivAt_cosh _).differentiableAt (diff_of_smooth hF)).trans
    (by rw [Real.deriv_cosh])

#print axioms lap_scalar
#print axioms lap_cosh
#print axioms Dxy_scalar

end LocalComparison.Smooth

end

