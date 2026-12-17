module

public import Erdos509Proof.HeightAverage

@[expose] public section


/-! Weak passage of the interval integrals for regularized source measures. -/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
variable {a b M : ℝ} {δ : ℝ≥0} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def averaged (μ : Measure ℝ) (δ : ℝ≥0) (x : ℝ) : ℝ := mix μ (height δ) x / δ

/-- Always defined and finite on compactly supported probabilities even with atoms.
The identification with an integral of a genuine potential is proved separately. -/
def intervalPotential (μ : Measure ℝ) (a b : ℝ) := ∫ t, intLog a b 0 t ∂μ

lemma averaged_cont (hd : δ ≠ 0) (hm : boundedSupport μ M) :
    Continuous (averaged μ δ) :=
  (mix_continuous hm (height_continuous hd)).div_const _

lemma cont_mix_fubini (a b : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hm : boundedSupport μ M) :
    Integrable (fun t => ∫ x in Ioc a b, g (t-x)) μ ∧
    (∫ x in Ioc a b, mix μ g x) = ∫ t, (∫ x in Ioc a b, g (t-x)) ∂μ := by
  let ρ := (volume : Measure ℝ).restrict (Ioc a b)
  let f := fun (x t : ℝ) => g (t-x)
  have hc : Continuous (Function.uncurry f) := hg.comp (continuous_snd.sub continuous_fst)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn hc.continuousOn
  have ha : ∀ᵐ z ∂ρ.prod μ, z.1 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have ht : ∀ᵐ z ∂ρ.prod μ, |z.2| ≤ M := Measure.quasiMeasurePreserving_snd.ae hm
  have hi : Integrable (Function.uncurry f) (ρ.prod μ) :=
    Integrable.of_bound hc.aestronglyMeasurable C ((ha.and ht).mono
      (fun z h => hC z ⟨Ioc_subset_Icc_self h.1, abs_le.mp h.2⟩))
  exact ⟨hi.integral_prod_right, integral_integral_swap (f := f) hi⟩

theorem averaged_error (hab : a ≤ b) (hd : δ ≠ 0) (hm : boundedSupport μ M) :
    intervalPotential μ a b ≤ ∫ x in Ioc a b, averaged μ δ x ∧
    (∫ x in Ioc a b, averaged μ δ x) ≤ intervalPotential μ a b + Real.pi * (δ:ℝ) / 2 := by
  have hr := NNReal.coe_pos.mpr (pos_of_ne_zero hd)
  obtain ⟨hi,he⟩ := cont_mix_fubini a b (height_continuous hd) hm
  have hk := (bounded_integral hm (intLog_continuous a b)).const_mul (δ : ℝ)
  have hlo := integral_nonneg_of_ae (μ := μ)
    (f := fun t => (∫ x in Ioc a b, height δ (t-x)) - (δ:ℝ) * intLog a b 0 t)
    (Eventually.of_forall (fun t => (intHeight_error hab hr.le t).1))
  have hup := integral_mono (hi.sub hk) (integrable_const (Real.pi * (δ:ℝ)^2 / 2))
    (fun t => (intHeight_error hab hr.le t).2)
  simp only [Pi.sub_apply, integral_sub hi hk, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hlo hup
  unfold averaged intervalPotential
  rw [integral_div, he, le_div_iff₀ hr, div_le_iff₀ hr]
  constructor
  · linarith only [hlo]
  · linarith only [hup]

theorem averaged_interval_tendsto {σ : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (σ j)]
    {ρ : Measure ℝ} {r : ℕ → ℝ≥0} (hd : ∀ j, r j ≠ 0)
    (hz : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0))
    (hs : ∀ j, boundedSupport (σ j) M)
    (hw : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun j => ∫ t, g t ∂σ j) atTop (𝓝 (∫ t, g t ∂ρ))) (hab : a ≤ b) :
    Tendsto (fun j => ∫ x in Ioc a b, averaged (σ j) (r j) x)
      atTop (𝓝 (intervalPotential ρ a b)) := by
  have h0 : Tendsto (fun j => intervalPotential (σ j) a b) atTop
      (𝓝 (intervalPotential ρ a b)) := hw _ (intLog_continuous a b)
  have h1 := h0.add ((hz.const_mul Real.pi).div_const 2)
  rw [mul_zero, zero_div, add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h1
    (fun j => (averaged_error hab (hd j) (hs j)).1)
    (fun j => (averaged_error hab (hd j) (hs j)).2)

#print axioms averaged_error
#print axioms averaged_interval_tendsto
end
end CoveringObstacle.Exact
