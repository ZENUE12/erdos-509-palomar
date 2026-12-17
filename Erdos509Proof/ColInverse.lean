module

public import Erdos509Proof.ColPotential

@[expose] public section


/-!
Smooth squared-height coordinates for the actual real-source potential
away from the slit, including a neighborhood of the exterior real axes.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources

open Smooth

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

structure SquaredInverse where
  τ : Scalar
  U : Set Point
  op : IsOpen U
  member : ∀ z : Point, z ∉ slit → (z.1,p.vPt z) ∈ U
  identity : ∀ z : Point, z ∉ slit → τ (z.1,p.vPt z) = z.2^2
  smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ τ z
  pos : ∀ z ∈ U, 0 < Dy τ z

end LocalComparison.Sources

end

