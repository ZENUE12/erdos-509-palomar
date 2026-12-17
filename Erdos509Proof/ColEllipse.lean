module

public import Erdos509Proof.ColChart

@[expose] public section


/-!
The ellipse coordinates (x,t), where t is the interval Green function.
The transformed exterior measure on [-1,1] need not be a probability.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Ellipse

def q (t : ℝ) := Real.exp (-2*t)

def kernel (a : ℝ) (z : Point) : ℝ :=
  1 + a^2 * q z.2 - 4 * a * q z.2 * z.1 / (1 + q z.2)

def level (m : ℝ) (σ : Measure ℝ) : Scalar :=
  fun z => m * (z.2 - Real.log 2) - ∫ a, Real.log (kernel a z) ∂σ

def physical (z : Point) : Prop := 0 < z.2 ∧ |z.1| ≤ Real.cosh z.2

/-- The second derivative numerator for the inverse graph of r(x,t) at
fixed value. Here r(x,t)=s(x,t)-b t. -/
def tangential (s : Scalar) (b : ℝ) (z : Point) : ℝ :=
  Dx (Dx s) z * (Dy s z - b)^2 -
    2 * Dy (Dx s) z * Dx s z * (Dy s z - b) +
    Dy (Dy s) z * Dx s z ^ 2

/-- The two cutoffs agree with their respective unsmoothed branches near
the ends of the transition. The central inequality ensures that the
smoothing preserves the sign of the Hessian determinant. -/
structure High (m : ℝ) (σ : Measure ℝ) (η T ρ : ℝ) : Prop where
  big : 2 < T
  pos : 0 < ρ
  small : ρ < 1
  start : ∀ z : Point, physical z → T ≤ z.2 → z.2 ≤ T+1 →
    level m σ z / m + Real.log 2 - η - ρ*z.2 ≤ -η/2
  finish : ∃ M : ℝ, T+1 < M ∧ ∀ z : Point, physical z → M ≤ z.2 →
    η ≤ level m σ z / m + Real.log 2 - η - ρ*z.2
  tangent : ∀ z : Point, physical z → T ≤ z.2 →
    0 ≤ tangential (level m σ) (ρ*m) z

end LocalComparison.Smooth.Ellipse

end

