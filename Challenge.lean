module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Basic

public section

/-!
# Erdős Problem 509: covering polynomial sublevel sets by disks

Erdős asked (Problem 509 at erdosproblems.com): if `f ∈ ℂ[z]` is monic and
non-constant, can the set `{z ∈ ℂ : |f(z)| ≤ 1}` be covered by closed disks
whose radii sum to at most `2`?

The theorem below states a sharper, scale-free form of this. Let `f` be a
monic complex polynomial of degree `n ≥ 1` and let `ε > 0`. Then the entire
closed sublevel set `{z : |f(z)| ≤ εⁿ}` is covered by at most `n` closed
Euclidean disks with strictly positive radii whose sum is **strictly** less
than `2ε`.

Taking `ε = 1` gives Erdős's question with the strict bound `< 2` and at most
`deg f` disks. In particular, the Formal Conjectures statement
`Erdos509.erdos_509` (`BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι`) follows,
because a finite family has a summable radius sequence and its `tsum` is the
finite sum. That implication is proved in the development
(`Erdos509Proof/FormalConjecturesBridge.lean`); it is not checked by Comparator.

Only Mathlib notions occur:

* `Polynomial.Monic` and `Polynomial.natDegree` (the degree `n`);
* `‖·‖` on `ℂ`, which is the complex modulus;
* `Metric.closedBall c r = {z | dist z c ≤ r}`, the closed disk of radius `r`
  about `c` in `ℂ` with the Euclidean metric;
* the finite sum `∑ i : Fin k, r i`.

No hypothesis is hidden. The number of disks `k` may be smaller than `n`,
but every radius is strictly positive and the cover is of the whole closed
sublevel set.
-/

namespace ErdosProblem509

open Polynomial

/-- **Erdős Problem 509, scale-free strict form.** Let `f` be a monic complex
polynomial of degree `n = f.natDegree ≥ 1` and let `ε > 0`. Then there are
`k ≤ n` closed disks `closedBall (c i) (r i)`, all with `r i > 0`, whose radii
sum to strictly less than `2 * ε`, covering
`{z : ℂ | ‖f.eval z‖ ≤ ε ^ n}`. -/
theorem erdos_509 (f : ℂ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ),
      k ≤ f.natDegree ∧ (∀ i, 0 < r i) ∧ ∑ i, r i < 2 * ε ∧
        {z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} ⊆ ⋃ i, Metric.closedBall (c i) (r i) := by
  sorry

end ErdosProblem509
