module

public import Erdos509Proof.ColFocus
public import Erdos509Proof.ColInverse

@[expose] public section


/-!
The active branch F is smooth near the image of the physical open
complement of the slit. Its continuous selector R on the chart plane
also controls neighborhoods of the slit endpoints.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources

open Smooth Smooth.Ellipse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

structure Uncut where
  F : Scalar
  R : Scalar
  eval : ∀ z : Point, z ∉ slit → F (z.1,p.vPt z) = green z
  smooth : ∀ z : Point, z ∉ slit →
    ∀ᶠ w in 𝓝 (z.1,p.vPt z), ContDiffAt ℝ ∞ F w
  pos : ∀ z : Point, z ∉ slit → 0 < Dy F (z.1,p.vPt z)
  cont : Continuous R
  select : ∀ z : Point, R (z.1,p.vPt z) = green z
  zero : ∀ x s : ℝ, |x| ≤ 1 → s ≤ p.v x 0 → R (x,s) = 0

end LocalComparison.Sources

end

