module

public import Erdos509Proof.ColPotential

@[expose] public section


/-!
Elementary rules for the two-dimensional Laplacian.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

variable {F G : Scalar} {z : Point}

lemma diff_of_smooth (h : ContDiffAt ℝ ∞ F z) : DifferentiableAt ℝ F z :=
  h.differentiableAt (by simp)

lemma diff_near (h : ContDiffAt ℝ ∞ F z) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F w :=
  eventually_differentiable h (by simp)

lemma Dx_const_mul (c : ℝ) (h : DifferentiableAt ℝ F z) :
    Dx (fun w => c * F w) z = c * Dx F z :=
  ((hasDx h).const_mul c).deriv

lemma Dy_const_mul (c : ℝ) (h : DifferentiableAt ℝ F z) :
    Dy (fun w => c * F w) z = c * Dy F z :=
  ((hasDy h).const_mul c).deriv

lemma lap_const_mul (c : ℝ) (h : ContDiffAt ℝ ∞ F z) :
    lap (fun w => c * F w) z = c * lap F z :=
  have hx : Dx (fun w => c * F w) =ᶠ[𝓝 z] (fun w => c * Dx F w) :=
    (diff_near h).mono (fun _ hw => Dx_const_mul c hw)
  have hy : Dy (fun w => c * F w) =ᶠ[𝓝 z] (fun w => c * Dy F w) :=
    (diff_near h).mono (fun _ hw => Dy_const_mul c hw)
  (congrArg₂ (· + ·)
    ((Dx_congr hx).trans (Dx_const_mul c (diff_of_smooth (smoothAt_Dx h))))
    ((Dy_congr hy).trans (Dy_const_mul c (diff_of_smooth (smoothAt_Dy h))))).trans
    (mul_add _ _ _).symm


lemma lap_add (hF : ContDiffAt ℝ ∞ F z) (hG : ContDiffAt ℝ ∞ G z) :
    lap (fun w => F w + G w) z = lap F z + lap G z :=
  have hn := (diff_near hF).and (diff_near hG)
  have hx : Dx (fun w => F w + G w) =ᶠ[𝓝 z] (fun w => Dx F w + Dx G w) :=
    hn.mono (fun _ hw => Dx_add hw.1 hw.2)
  have hy : Dy (fun w => F w + G w) =ᶠ[𝓝 z] (fun w => Dy F w + Dy G w) :=
    hn.mono (fun _ hw => Dy_add hw.1 hw.2)
  (congrArg₂ (· + ·)
    ((Dx_congr hx).trans (Dx_add (diff_of_smooth (smoothAt_Dx hF))
      (diff_of_smooth (smoothAt_Dx hG))))
    ((Dy_congr hy).trans (Dy_add (diff_of_smooth (smoothAt_Dy hF))
      (diff_of_smooth (smoothAt_Dy hG))))).trans
    (show Dx (Dx F) z + Dx (Dx G) z + (Dy (Dy F) z + Dy (Dy G) z) =
      (Dx (Dx F) z + Dy (Dy F) z) + (Dx (Dx G) z + Dy (Dy G) z) from by ring)


lemma lap_sub (hF : ContDiffAt ℝ ∞ F z) (hG : ContDiffAt ℝ ∞ G z) :
    lap (fun w => F w - G w) z = lap F z - lap G z :=
  have hn := (diff_near hF).and (diff_near hG)
  have hx : Dx (fun w => F w - G w) =ᶠ[𝓝 z] (fun w => Dx F w - Dx G w) :=
    hn.mono (fun _ hw => Dx_sub hw.1 hw.2)
  have hy : Dy (fun w => F w - G w) =ᶠ[𝓝 z] (fun w => Dy F w - Dy G w) :=
    hn.mono (fun _ hw => Dy_sub hw.1 hw.2)
  (congrArg₂ (· + ·)
    ((Dx_congr hx).trans (Dx_sub (diff_of_smooth (smoothAt_Dx hF))
      (diff_of_smooth (smoothAt_Dx hG))))
    ((Dy_congr hy).trans (Dy_sub (diff_of_smooth (smoothAt_Dy hF))
      (diff_of_smooth (smoothAt_Dy hG))))).trans
    (show Dx (Dx F) z - Dx (Dx G) z + (Dy (Dy F) z - Dy (Dy G) z) =
      (Dx (Dx F) z + Dy (Dy F) z) - (Dx (Dx G) z + Dy (Dy G) z) from by ring)

lemma lap_const (c : ℝ) (z : Point) : lap (fun _ => c) z = 0 :=
  by simp only [lap, Dx, Dy, deriv_const, add_zero]

lemma smooth_sqrad : ContDiff ℝ ∞ sqrad :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

lemma Dx_sqrad : Dx sqrad = fun z => 2*z.1 :=
  funext (fun z =>
    ((((hasDerivAt_id' z.1).pow 2).add_const (z.2^2)).congr_deriv (by simp)).deriv)

lemma Dy_sqrad : Dy sqrad = fun z => 2*z.2 :=
  funext (fun z =>
    ((((hasDerivAt_id' z.2).pow 2).const_add (z.1^2)).congr_deriv (by simp)).deriv)


lemma lap_sqrad (z : Point) : lap sqrad z = 4 :=
  have hxx : Dx (Dx sqrad) z = 2 :=
    (congrArg (fun f => Dx f z) Dx_sqrad).trans
      (((hasDerivAt_id' z.1).const_mul 2).deriv.trans (mul_one _))
  have hyy : Dy (Dy sqrad) z = 2 :=
    (congrArg (fun f => Dy f z) Dy_sqrad).trans
      (((hasDerivAt_id' z.2).const_mul 2).deriv.trans (mul_one _))
  (congrArg₂ (· + ·) hxx hyy).trans (by norm_num)

#print axioms lap_add
#print axioms lap_sqrad

end LocalComparison.Smooth

end

