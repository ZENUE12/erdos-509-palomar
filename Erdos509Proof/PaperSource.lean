module

public import Erdos509Proof.Fiber
public import Erdos509Proof.ExistReal

@[expose] public section


namespace Erdos509
open Set MeasureTheory CoveringObstacle.Exact
open scoped NNReal
noncomputable section

def shadow (μ : Measure ℂ) : Measure ℝ := μ.map Complex.re

def strip (a b : ℝ) : Set ℂ := Complex.re ⁻¹' Icc a b

def raw (μ : Measure ℂ) (w : ℂ) : ℝ := ∫ z, Real.log ‖w-z‖ ∂μ

structure PaperSource (K : Set ℂ) (l : ℝ) (μ : Measure ℂ) : Prop where
  supp : ∀ᵐ z ∂μ, z ∈ K
  diffuse : NullSingletonClass (shadow μ)
  center : (∫ x, x ∂shadow μ) = 0
  proj : ∃ δ : ℝ≥0, δ ≠ 0 ∧ ∀ w ∈ K, mix (shadow μ) (height δ) w.re < (δ:ℝ) * l
  finite : ∀ w : ℂ, Integrable (fun z => Real.log ‖w-z‖) μ
  cont : ∀ a b : ℝ, Continuous (raw (μ.restrict (strip a b)))
  upper : ∀ w ∈ K, raw μ w < l

def MarginSource : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ (l : ℝ) (n : ℕ) (z : Fin n → ℂ) (r : ℝ),
    0 < n → 0 < r → (∀ i, z i ∈ K) → (∑ i, (z i).re) = 0 →
    (∀ w ∈ K, ∏ i, (‖w - z i‖ + 2*r) < Real.exp ((n:ℝ) * l)) →
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ PaperSource (sweep K r) l μ

end
end Erdos509
