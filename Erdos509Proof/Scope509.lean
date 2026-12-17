module

public import Erdos509Proof.Closed509
public import Erdos509Proof.AuditLiteral
public import Erdos509Proof.RootForm
public import Erdos509Proof.Sharp

@[expose] public section


/-! Scope checks against independent coordinate and root formulations.
The compact-set capacity theorem is a different assertion. -/
namespace Erdos509

/-- Separate degree, leading coefficient, Euclidean modulus and squared
coordinate distances. A positive disk count is included. -/
theorem polynomial_covering_literal : LiteralCovering :=
  polynomialCovering_literal_iff.mp erdos_509

/-- Repeated list entries are allowed. -/
theorem root_covering : RootCovering :=
  polynomialCovering_root_iff.mp erdos_509

/-- A formulation using only polynomial, real, complex and finite-index
primitives, with a nonempty family and explicit norm inequalities. -/
theorem polynomial_covering_norm :
    ∀ p : Polynomial ℂ, p.Monic → 1 ≤ p.natDegree → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.natDegree ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ ε ^ p.natDegree → ∃ i : Fin k, ‖z - c i‖ ≤ r i :=
  polynomialCovering_explicit_iff.mp erdos_509

#print closedSublevel
#print HasDiskCover
#print PolynomialCovering
#print LiteralCovering
#print RootCovering
#check @polynomial_covering_norm
#check @unit_scale_sharp
#print axioms erdos_509
#print axioms polynomial_covering_literal
#print axioms root_covering
#print axioms polynomial_covering_norm
#print axioms unit_scale_sharp
end Erdos509
