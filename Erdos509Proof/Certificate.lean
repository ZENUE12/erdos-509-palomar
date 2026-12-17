module

public import Erdos509Proof.Target
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-!
A finite product certificate for one compact set. It carries its own list
of centers in the set. It is an intermediate hypothesis for the induction
and will be established directly for the original polynomial.
-/
namespace Erdos509
open Set
noncomputable section

def ProductBound (K : Set ℂ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ,
    (∀ i, z i ∈ K) ∧ ∀ w ∈ K, ∏ i, ‖w - z i‖ ≤ Real.exp ((n:ℝ) * (l + ε))

/-- Intermediate conclusion of the splitting step for a finite list of compact
connected sets. Overlap and repeated pieces are allowed. -/
def ProductSplit : Prop :=
  ∀ (k : ℕ) (K : Fin k → Set ℂ), 0 < k → (∀ i, IsCompact (K i)) →
    (∀ i, IsConnected (K i)) → ∀ l b : ℝ, ProductBound (⋃ i, K i) l →
    2 * Real.exp l < b →
    (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ z ∈ ⋃ i, K i, z ∈ Metric.closedBall c r) ∨
    ∃ n : ℕ, 1 < n ∧ ∃ (p : Fin k → Fin n) (d : Fin n → ℝ),
      Function.Surjective p ∧ (∑ j, 2 * Real.exp (d j)) < b ∧
      ∀ j, ProductBound (⋃ i : {i // p i = j}, K i.1) (d j)

end
end Erdos509
