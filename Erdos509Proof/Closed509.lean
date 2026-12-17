module

public import Erdos509Proof.Assemble
public import Erdos509Proof.AuditSource
public import Erdos509Proof.ColTrial

@[expose] public section


/-!
R1, Theorem 1, polynomial assertion. The two analytic obligations of
the assembly are supplied by actual horizontal-segment measures and
the smooth chart construction for the normalized matched intervals.
-/
namespace Erdos509

theorem trialConstruction : TrialConstruction := by
  intro μ ν hμ hν p model S hp
  exact p.hasTrials model hp

theorem fiberSplit : FiberSplit :=
  split_from_sources paperSource_of_margin trialConstruction

/-- The independently frozen polynomial covering proposition. -/
theorem erdos_509 : PolynomialCovering :=
  polynomialCovering_of_fiberSplit fiberSplit

/-- The same theorem with all quantifiers and disk-cover definitions expanded. -/
theorem polynomial_covering (p : Polynomial ℂ) (hm : p.Monic) (hn : 1 ≤ p.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, k ≤ p.natDegree ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ ε ^ p.natDegree → ∃ i : Fin k, z ∈ Metric.closedBall (c i) (r i) :=
  erdos_509 p hm hn ε hε

#print axioms trialConstruction
#print axioms fiberSplit
#print axioms erdos_509
#print axioms polynomial_covering
#print erdos_509
#check @polynomial_covering
end Erdos509
