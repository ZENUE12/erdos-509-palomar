module

public import Erdos509Proof.ColChart

@[expose] public section


/-!
Smooth convex scalar cutoffs and gluing on a closed physical region.
-/

open Set Filter
open scoped Topology ContDiff

namespace LocalComparison.Smooth

structure Cut (η : ℝ) where
  ψ : ℝ → ℝ
  d : ℝ
  d_nonneg : 0 ≤ d
  d_le : d ≤ η / 4
  smooth : ContDiff ℝ ∞ ψ
  low : ∀ t : ℝ, t ≤ η/8 → ψ t = 0
  high : ∀ t : ℝ, η/4 ≤ t → ψ t = t-d
  nonneg : ∀ t : ℝ, 0 ≤ ψ t
  slope : ∀ t : ℝ, 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1
  convex : ∀ t : ℝ, 0 ≤ deriv (deriv ψ) t

def HasGluing (E : Set Point) (F B : Scalar) (H : ℝ) : Prop :=
  ∃ G : Scalar, ContDiff ℝ ∞ G ∧
    (∀ z ∈ E, G =ᶠ[𝓝 z] F) ∧
    ∀ z : Point, H+1 ≤ |z.1| ∨ H+1 ≤ z.2 → G z = B z

end LocalComparison.Smooth

