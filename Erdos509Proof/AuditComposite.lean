module

public import Erdos509Proof.ColChart
public import Erdos509Proof.ColLap
public import Erdos509Proof.GreenBox
import all Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


/-! Partial derivatives of the chart composition. -/
namespace LocalComparison.Smooth
open Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
variable {F w : Scalar} {z : Point}

theorem Dx_composed (hF : DifferentiableAt ℝ F (z.1,w z)) (hw : DifferentiableAt ℝ w z) :
    Dx (composed F w) z = Dx F (z.1,w z) + Dy F (z.1,w z) * Dx w z :=
  let h : Dx (composed F w) z = fderiv ℝ F (z.1,w z) (1,Dx w z) :=
    (hF.hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDx hw))).deriv
  let he : ((1,Dx w z) : Point) = (1,0) + Dx w z • ((0,1) : Point) :=
    by simp
  h.trans <| by rw [he, map_add, map_smul, smul_eq_mul, Dx_eq hF, Dy_eq hF, mul_comm]

theorem Dy_composed (hF : DifferentiableAt ℝ F (z.1,w z)) (hw : DifferentiableAt ℝ w z) :
    Dy (composed F w) z = Dy F (z.1,w z) * Dy w z :=
  let h : Dy (composed F w) z = fderiv ℝ F (z.1,w z) (0,Dy w z) :=
    (hF.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDy hw))).deriv
  let he : ((0,Dy w z) : Point) = Dy w z • ((0,1) : Point) :=
    by simp
  h.trans <| by rw [he, map_smul, smul_eq_mul, Dy_eq hF, mul_comm]

theorem smoothAt_composed (hF : ContDiffAt ℝ ∞ F (z.1,w z)) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (composed F w) z :=
  hF.comp z (contDiffAt_fst.prodMk hw)

theorem zero_composed (hw : ContinuousAt w z)
    (hF : F =ᶠ[𝓝 (z.1,w z)] (fun _ => 0)) :
    composed F w =ᶠ[𝓝 z] (fun _ => 0) :=
  hF.comp_tendsto (continuousAt_fst.prodMk hw).tendsto

#print axioms Dx_composed
#print axioms Dy_composed
#print axioms smoothAt_composed
#print axioms zero_composed
end
end LocalComparison.Smooth
