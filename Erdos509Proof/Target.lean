module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section


/-! Independent statement freeze. No capacity or potential-theory primitives occur. -/
namespace Erdos509
open Polynomial

/-- The entire closed sublevel at the degree of the given polynomial. -/
def closedSublevel (p : Polynomial ℂ) (ε : ℝ) : Set ℂ :=
  {z | ‖p.eval z‖ ≤ ε ^ p.natDegree}

/-- One actual finite family, counted with its indices and with a strict radius budget. -/
def HasDiskCover (K : Set ℂ) (n : ℕ) (budget : ℝ) : Prop :=
  ∃ k : ℕ, k ≤ n ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
    (∀ i, 0 < r i) ∧ (∑ i, r i) < budget ∧
      ∀ z ∈ K, ∃ i : Fin k, z ∈ Metric.closedBall (c i) (r i)

/-- Exact polynomial covering problem. -/
def PolynomialCovering : Prop :=
  ∀ p : Polynomial ℂ, p.Monic → 1 ≤ p.natDegree →
    ∀ ε : ℝ, 0 < ε → HasDiskCover (closedSublevel p ε) p.natDegree (2 * ε)

end Erdos509
