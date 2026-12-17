module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Erdos509Proof.Closed509

public section

/-!
# Proved solution of Erdős Problem 509

`Erdos509.polynomial_covering` (module `Erdos509Proof.Closed509`) is the
verified theorem of the original development. This module restates the
Challenge declaration exactly and derives it from that theorem.
Comparator checks that the two statements are identical and that the
proof uses only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosProblem509

open Polynomial

theorem erdos_509 (f : ℂ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ),
      k ≤ f.natDegree ∧ (∀ i, 0 < r i) ∧ ∑ i, r i < 2 * ε ∧
        {z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} ⊆ ⋃ i, Metric.closedBall (c i) (r i) := by
  obtain ⟨k, hk, c, r, hr, hsum, hcov⟩ :=
    Erdos509.polynomial_covering f hf (Nat.succ_le_of_lt hdeg) ε hε
  exact ⟨k, c, r, hk, hr, hsum, fun z hz => Set.mem_iUnion.mpr (hcov z hz)⟩

end ErdosProblem509
