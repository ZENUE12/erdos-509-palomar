module

public import Erdos509Proof.ColPotential

@[expose] public section


/-!
A smooth cutoff chart and the derived primitive identities. The chart is
data to be constructed from the model. A primitive certificate is the
intermediate conclusion used in the rectangle flux argument.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

def composed (F w : Scalar) : Scalar := fun z => F (z.1, w z)

def negDet (F : Scalar) (z : Point) : ℝ :=
  Dy (Dx F) z ^ 2 - Dx (Dx F) z * Dy (Dy F) z

end LocalComparison.Smooth

namespace LocalComparison.Sources

open Smooth

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

/-- A chart affine near infinity and zero in a neighborhood of the slit subgraph. -/
structure Chart (c : ℝ) where
  F : Scalar
  smooth : ContDiff ℝ ∞ F
  zero : ∀ x s : ℝ, |x| ≤ 1 → s ≤ p.v x 0 → F =ᶠ[𝓝 (x,s)] (fun _ => 0)
  affine : ∃ H : ℝ, 0 < H ∧ ∀ x s : ℝ, H ≤ |x| ∨ H ≤ s →
    F (x,s) = s / μ.real univ + c
  curvature : ∀ x s : ℝ, |x| ≤ 1 ∨ p.v x 0 ≤ s → 0 ≤ negDet F (x,s)
  sign : ∀ z : Point, 0 ≤ composed F p.vPt z * lap (composed F p.vPt) z

variable {p : Sources μ ν} {c : ℝ}

/-- The analytic differential equations and upper bounds used at the outer
boundary. Only Q and B enter the boundary flux. -/
structure Primitives (a : p.Chart c) where
  Q : Scalar
  B : Scalar
  sQ : ContDiff ℝ ∞ Q
  sB : ContDiff ℝ ∞ B
  dQ : ∀ z : Point, Dy Q z = Dy a.F z ^ 2
  dB : ∀ z : Point, Dy B z = 2 * Dx a.F z * Dy a.F z - Dx Q z
  zero : ∀ x s : ℝ, |x| ≤ 1 → s ≤ p.v x 0 →
    Q =ᶠ[𝓝 (x,s)] (fun _ => 0) ∧ B =ᶠ[𝓝 (x,s)] (fun _ => 0)
  tail : ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ x s t : ℝ, H ≤ s → H ≤ t →
    |Q (x,s)| ≤ C * (1+s) ∧
    |Q (x,s) - Q (x,t)| ≤ C * |s-t| ∧
    |B (x,s) - B (x,t)| ≤ C * |s-t|

namespace Primitives

variable {a : p.Chart c} (b : Primitives a)

def J : Scalar := fun z => Dx a.F z ^ 2 - Dx b.B z

def Φ : Scalar := fun z => composed b.J p.uPt z - composed b.J p.vPt z

end Primitives
end LocalComparison.Sources

end

