module

public import Erdos509Proof.Certificate

@[expose] public section


namespace Erdos509
open Set
noncomputable section

/-- Centered and oriented version of the sole analytic splitting obligation.
The product has a uniform margin before horizontal averaging. -/
def NormalizedSplit : Prop :=
  ∀ (k : ℕ) (K : Fin k → Set ℂ), 0 < k → (∀ i, IsCompact (K i)) →
    (∀ i, IsConnected (K i)) → ∀ (l : ℝ) (n : ℕ) (z : Fin n → ℂ) (r : ℝ),
    0 < n → 0 < r → (∀ i, z i ∈ ⋃ i, K i) → (∑ i, (z i).re) = 0 →
    (∀ w ∈ ⋃ i, K i, ∏ i, (‖w - z i‖ + 2*r) < Real.exp ((n:ℝ) * l)) →
    (∃ w ∈ ⋃ i, K i, 2 * Real.exp l ≤ w.re) →
    ∃ N : ℕ, 1 < N ∧ ∃ (p : Fin k → Fin N) (d : Fin N → ℝ),
      Function.Surjective p ∧ (∑ j, 2 * Real.exp (d j)) ≤ 2 * Real.exp l ∧
      ∀ j, ProductBound (⋃ i : {i // p i = j}, K i.1) (d j)

end
end Erdos509
