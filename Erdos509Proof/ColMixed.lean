module

public import Erdos509Proof.ColDeriv

@[expose] public section


/-!
Mixed coordinate partials for the primitive and chart calculations.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

variable {F : Scalar} {z : Point}

lemma mixed_xy (hF : ContDiffAt ℝ ∞ F z) :
    Dx (Dy F) z = fderiv ℝ (fderiv ℝ F) z (1,0) (0,1) :=
  have h : Dy F =ᶠ[𝓝 z] (fun w => fderiv ℝ F w (0,1)) :=
    (eventually_differentiable hF (by simp)).mono (fun _ hw => Dy_eq hw)
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hx : HasDerivAt (fun x => fderiv ℝ F (x,z.2))
      (fderiv ℝ (fderiv ℝ F) z (1,0)) z.1 :=
    hd.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  (Dx_congr h).trans ((hx.clm_apply (hasDerivAt_const z.1 ((0,1) : Point))).deriv.trans
    (by simp))


lemma mixed_yx (hF : ContDiffAt ℝ ∞ F z) :
    Dy (Dx F) z = fderiv ℝ (fderiv ℝ F) z (0,1) (1,0) :=
  have h : Dx F =ᶠ[𝓝 z] (fun w => fderiv ℝ F w (1,0)) :=
    (eventually_differentiable hF (by simp)).mono (fun _ hw => Dx_eq hw)
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hy : HasDerivAt (fun y => fderiv ℝ F (z.1,y))
      (fderiv ℝ (fderiv ℝ F) z (0,1)) z.2 :=
    hd.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
  (Dy_congr h).trans ((hy.clm_apply (hasDerivAt_const z.2 ((1,0) : Point))).deriv.trans
    (by simp))

theorem mixed_comm (hF : ContDiffAt ℝ ∞ F z) : Dx (Dy F) z = Dy (Dx F) z :=
  have hs := hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  (mixed_xy hF).trans ((hs (1,0) (0,1)).trans (mixed_yx hF).symm)

theorem mixed_comm_global (hF : ContDiff ℝ ∞ F) : Dx (Dy F) = Dy (Dx F) :=
  funext (fun _ => mixed_comm hF.contDiffAt)

#print axioms mixed_comm
#print axioms mixed_comm_global

end LocalComparison.Smooth

end

