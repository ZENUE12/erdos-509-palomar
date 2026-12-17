module

public import Erdos509Proof.ColData
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section


/-!
Coordinate partials for the smooth trial and the pairing formulas.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

variable {F H : Scalar} {z : Point} {n m : ℕ∞ω}

lemma hasDx_of_diff (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun x => F (x,z.2)) (fderiv ℝ F z (1,0)) z.1 :=
  hF.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

lemma hasDy_of_diff (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun y => F (z.1,y)) (fderiv ℝ F z (0,1)) z.2 :=
  hF.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))

lemma Dx_eq (hF : DifferentiableAt ℝ F z) :
    Dx F z = fderiv ℝ F z (1,0) :=
  (hasDx_of_diff hF).deriv

lemma Dy_eq (hF : DifferentiableAt ℝ F z) :
    Dy F z = fderiv ℝ F z (0,1) :=
  (hasDy_of_diff hF).deriv

lemma hasDx (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun x => F (x,z.2)) (Dx F z) z.1 :=
  (hasDx_of_diff hF).differentiableAt.hasDerivAt

lemma hasDy (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun y => F (z.1,y)) (Dy F z) z.2 :=
  (hasDy_of_diff hF).differentiableAt.hasDerivAt


lemma nonzero_of_succ (hm : m+1 ≤ n) : n ≠ 0 :=
  (zero_lt_one.trans_le ((le_add_of_nonneg_left (show 0 ≤ m from bot_le)).trans hm)).ne'

lemma contDiff_Dx (hF : ContDiff ℝ n F) (hm : m+1 ≤ n) :
    ContDiff ℝ m (Dx F) :=
  have hd := hF.differentiable (nonzero_of_succ hm)
  have h : Dx F = fun z => fderiv ℝ F z (1,0) := funext (fun z => Dx_eq (hd z))
  h.symm ▸ (hF.fderiv_right hm).clm_apply contDiff_const

lemma contDiff_Dy (hF : ContDiff ℝ n F) (hm : m+1 ≤ n) :
    ContDiff ℝ m (Dy F) :=
  have hd := hF.differentiable (nonzero_of_succ hm)
  have h : Dy F = fun z => fderiv ℝ F z (0,1) := funext (fun z => Dy_eq (hd z))
  h.symm ▸ (hF.fderiv_right hm).clm_apply contDiff_const


lemma smooth_Dx (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (Dx F) :=
  contDiff_Dx hF (by simp)

lemma smooth_Dy (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (Dy F) :=
  contDiff_Dy hF (by simp)

lemma continuous_Dx (hF : ContDiff ℝ 1 F) : Continuous (Dx F) :=
  (contDiff_Dx (m := 0) hF (zero_add _).le).continuous

lemma continuous_Dy (hF : ContDiff ℝ 1 F) : Continuous (Dy F) :=
  (contDiff_Dy (m := 0) hF (zero_add _).le).continuous

lemma Dx_congr (h : F =ᶠ[𝓝 z] H) : Dx F z = Dx H z :=
  have hc : Continuous (fun x => (x,z.2)) := continuous_id.prodMk continuous_const
  Filter.EventuallyEq.deriv_eq (h.comp_tendsto (hc.tendsto z.1))

lemma Dy_congr (h : F =ᶠ[𝓝 z] H) : Dy F z = Dy H z :=
  have hc : Continuous (fun y => (z.1,y)) := continuous_const.prodMk continuous_id
  Filter.EventuallyEq.deriv_eq (h.comp_tendsto (hc.tendsto z.2))


lemma eventually_differentiable (hF : ContDiffAt ℝ n F z) (hn : 1 ≤ n) :
    ∀ᶠ a in 𝓝 z, DifferentiableAt ℝ F a :=
  ((hF.of_le hn).eventually (by simp)).mono
    (fun _ ha => ha.differentiableAt one_ne_zero)

lemma contDiffAt_Dx (hF : ContDiffAt ℝ n F z) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (Dx F) z :=
  have h1 := (le_add_of_nonneg_left (show 0 ≤ m from bot_le)).trans hm
  have hc : ContDiffAt ℝ m (fun a => fderiv ℝ F a (1,0)) z :=
    (hF.fderiv_right hm).clm_apply contDiffAt_const
  hc.congr_of_eventuallyEq ((eventually_differentiable hF h1).mono (fun _ ha => Dx_eq ha))

lemma contDiffAt_Dy (hF : ContDiffAt ℝ n F z) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (Dy F) z :=
  have h1 := (le_add_of_nonneg_left (show 0 ≤ m from bot_le)).trans hm
  have hc : ContDiffAt ℝ m (fun a => fderiv ℝ F a (0,1)) z :=
    (hF.fderiv_right hm).clm_apply contDiffAt_const
  hc.congr_of_eventuallyEq ((eventually_differentiable hF h1).mono (fun _ ha => Dy_eq ha))

lemma smoothAt_Dx (hF : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (Dx F) z :=
  contDiffAt_Dx hF (by simp)

lemma smoothAt_Dy (hF : ContDiffAt ℝ ∞ F z) : ContDiffAt ℝ ∞ (Dy F) z :=
  contDiffAt_Dy hF (by simp)


lemma Dx_mul (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    Dx (fun a => F a * H a) z = Dx F z * H z + F z * Dx H z :=
  ((hasDx hF).mul (hasDx hH)).deriv

lemma Dy_mul (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    Dy (fun a => F a * H a) z = Dy F z * H z + F z * Dy H z :=
  ((hasDy hF).mul (hasDy hH)).deriv

lemma Dx_add (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    Dx (fun a => F a + H a) z = Dx F z + Dx H z :=
  ((hasDx hF).add (hasDx hH)).deriv

lemma Dy_add (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    Dy (fun a => F a + H a) z = Dy F z + Dy H z :=
  ((hasDy hF).add (hasDy hH)).deriv

lemma Dx_sub (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    Dx (fun a => F a - H a) z = Dx F z - Dx H z :=
  ((hasDx hF).sub (hasDx hH)).deriv

lemma Dy_sub (hF : DifferentiableAt ℝ F z) (hH : DifferentiableAt ℝ H z) :
    Dy (fun a => F a - H a) z = Dy F z - Dy H z :=
  ((hasDy hF).sub (hasDy hH)).deriv

lemma lap_congr (h : F =ᶠ[𝓝 z] H) : lap F z = lap H z :=
  congrArg₂ (· + ·) (Dx_congr (h.eventuallyEq_nhds.mono (fun _ ha => Dx_congr ha)))
    (Dy_congr (h.eventuallyEq_nhds.mono (fun _ ha => Dy_congr ha)))


lemma density_continuous (hF : ContDiff ℝ 1 F) : Continuous (density F) :=
  ((continuous_Dx hF).pow 2).add ((continuous_Dy hF).pow 2)

lemma lap_continuous (hF : ContDiff ℝ 2 F) : Continuous (lap F) :=
  (continuous_Dx (contDiff_Dx hF (one_add_one_eq_two (R := ℕ∞ω)).le)).add
    (continuous_Dy (contDiff_Dy hF (one_add_one_eq_two (R := ℕ∞ω)).le))

#print axioms contDiffAt_Dx
#print axioms contDiffAt_Dy
#print axioms Dx_mul
#print axioms Dy_mul
#print axioms lap_continuous

end LocalComparison.Smooth

end

