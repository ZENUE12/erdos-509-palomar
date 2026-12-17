module

public import Erdos509Proof.PlanarModel

@[expose] public section


/-!
Conditional assembly. The two inputs are kept visible and are to be
discharged by separate proofs, never by declarations of fact.
-/
namespace Erdos509
open Set MeasureTheory Filter Topology CoveringObstacle.Exact LocalComparison LocalComparison.Smooth
noncomputable section

/-- Trial construction specialized to the actual source domains. -/
def TrialConstruction : Prop :=
  ∀ {μ : Measure ℂ} {ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : Sources μ ν), p.Model → ∀ {S : Set Point}, p.Planar S → HasTrials S

theorem split_from_sources (hs : MarginSource) (ht : TrialConstruction) : FiberSplit := by
  intro K hK l n z r hn hr hz hzero hprod hfar
  obtain ⟨μ,hμ,hP⟩ := hs K hK l n z r hn hr hz hzero hprod
  obtain ⟨σ,N,a,b,hσ,A⟩ := align (isCompact_sweep hK r) hP
  obtain ⟨w,hw,hw'⟩ := hfar
  refine ⟨N,A.multiple ⟨w,subset_sweep K hr hw,hw'⟩,a,b,A.parts.nondeg,A.parts.disjoint,
    A.parts.inside,A.hit,A.total_length,?_⟩
  intro i
  obtain ⟨v,hv⟩ := A.planar i
  have t := ht (A.pair i v) (A.model i v) hv
  refine ⟨v, t.productBound hv.compact ((unswept_hit A hr i).image _) ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,⟨subset_sweep K hr hu.1,hu.2⟩,rfl⟩

theorem polynomial_from_sources (hs : MarginSource) (ht : TrialConstruction) :
    PolynomialCovering :=
  polynomialCovering_of_fiberSplit (split_from_sources hs ht)

#print axioms polynomial_from_sources
#check @polynomial_from_sources
end
end Erdos509
