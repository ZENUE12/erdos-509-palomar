module

public import Erdos509Proof.PaperSource
public import Erdos509Proof.AuditFiberBasics

@[expose] public section


/-! Uniform finite mixtures of laws, with explicit formulas for restrictions and integrals. -/
namespace Erdos509
open Set MeasureTheory Filter
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}

noncomputable def uniformMixture (μ : Fin n → Measure α) : Measure α :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, μ i

theorem uniformMixture_apply (μ : Fin n → Measure α) (s : Set α) :
    uniformMixture μ s = (n : ℝ≥0∞)⁻¹ * ∑ i, μ i s :=
  (smul_apply _ _ _).trans (congrArg ((n : ℝ≥0∞)⁻¹ * ·)
    (sum_apply _ _ _))

theorem uniformMixture_prob {μ : Fin n → Measure α}
    (hn : 0 < n) (h : ∀ i, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (uniformMixture μ) :=
  let h₁ : (∑ i, μ i univ) = (n : ℝ≥0∞) := by simp [measure_univ]
  ⟨(uniformMixture_apply μ univ).trans <|
    (congrArg ((n : ℝ≥0∞)⁻¹ * ·) h₁).trans
      (ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
        (ENNReal.natCast_ne_top _))⟩

theorem uniformMixture_ae {μ : Fin n → Measure α} {p : α → Prop}
    (h : ∀ i, ∀ᵐ z ∂μ i, p z) : ∀ᵐ z ∂uniformMixture μ, p z :=
  Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr (fun i _ => h i)) _

theorem uniformMixture_integrable {μ : Fin n → Measure α} {f : α → ℝ}
    (hn : 0 < n) (h : ∀ i, Integrable f (μ i)) :
    Integrable f (uniformMixture μ) :=
  (integrable_finsetSum_measure.mpr (fun i _ => h i)).smul_measure
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)))

theorem uniformMixture_integral {μ : Fin n → Measure α} {f : α → ℝ}
    (h : ∀ i, Integrable f (μ i)) :
    (∫ x, f x ∂uniformMixture μ) = (n : ℝ)⁻¹ * ∑ i, ∫ x, f x ∂μ i :=
  (integral_smul_measure _ _).trans <| congrArg₂ (· * ·)
    ((ENNReal.toReal_inv _).trans (congrArg (·⁻¹) (ENNReal.toReal_natCast n)))
    (integral_finsetSum_measure (fun i _ => h i))

theorem uniformMixture_map (μ : Fin n → Measure α) {F : α → β} (hf : Measurable F) :
    (uniformMixture μ).map F = uniformMixture (fun i => (μ i).map F) :=
  Measure.ext <| fun _ hs =>
    (Measure.map_apply hf hs).trans <| (uniformMixture_apply _ _).trans <|
      (congrArg ((n : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl
        (fun _ _ => (Measure.map_apply hf hs).symm))).trans (uniformMixture_apply _ _).symm

theorem uniformMixture_restrict (μ : Fin n → Measure α) (s : Set α) :
    (uniformMixture μ).restrict s = uniformMixture (fun i => (μ i).restrict s) :=
  Measure.ext <| fun _ ht =>
    (Measure.restrict_apply ht).trans <| (uniformMixture_apply _ _).trans <|
      (congrArg ((n : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl
        (fun _ _ => (Measure.restrict_apply ht).symm))).trans (uniformMixture_apply _ _).symm

theorem uniformMixture_diffuse {μ : Fin n → Measure α}
    (h : ∀ i, NullSingletonClass (μ i)) : NullSingletonClass (uniformMixture μ) :=
  ⟨fun x => (uniformMixture_apply μ {x}).trans (by simp)⟩

#print axioms uniformMixture_diffuse
#print axioms uniformMixture_prob
#print axioms uniformMixture_ae
#print axioms uniformMixture_integrable
#print axioms uniformMixture_integral
#print axioms uniformMixture_map
#print axioms uniformMixture_restrict
end Erdos509
