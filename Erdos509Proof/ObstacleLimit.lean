module

public import Erdos509Proof.TruePotential
public import Erdos509Proof.MatchWeak

@[expose] public section


/-! From the actual regularized solutions to a limiting law. -/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

variable {μ ρ : Measure ℝ} {M l : ℝ} {σ : ℕ → Measure ℝ}

/-- The limiting conclusions, apart from strict positivity on the prescribed set. -/
structure RealObstacle (μ ρ : Measure ℝ) (l : ℝ) : Prop where
  moment : (∫ t, t ∂ρ) = ∫ t, t ∂μ
  order : ∀ x, mix μ hinge x ≤ mix ρ hinge x
  compact : HasCompactSupport (mix ρ hinge - mix μ hinge)
  cont : Continuous (mix ρ hinge - mix μ hinge)
  diffuse : NullSingletonClass ρ
  finite : ∀ x, Integrable (fun t => Real.log (t-x)) ρ
  lower : ∀ x, l ≤ mix ρ Real.log x
  contact : ∀ x, mix μ hinge x < mix ρ hinge x → mix ρ Real.log x = l

lemma supported_mono {N : ℝ} (hm : boundedSupport μ M) (hle : M ≤ N) : boundedSupport μ N :=
  hm.mono (fun _ ht => ht.trans hle)

lemma compact_excess [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (hm : boundedSupport μ M) (hr : boundedSupport ρ M)
    (he : (∫ t, t ∂ρ) = ∫ t, t ∂μ) :
    HasCompactSupport (mix ρ hinge - mix μ hinge) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
  intro x hx
  rw [Function.mem_support, Pi.sub_apply] at hx
  constructor
  · by_contra! hl
    exact hx (by rw [hinge_left hm hl.le, hinge_left hr hl.le, he, sub_self])
  · by_contra! hl
    exact hx (by rw [hinge_right hm hl.le, hinge_right hr hl.le, sub_self])

lemma eventually_positive {D : ℝ → ℝ} {D' : ℕ → ℝ → ℝ} {a b : ℝ}
    (hc : Continuous D) (hu : TendstoUniformly D' D atTop)
    (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 < D x) :
    ∀ᶠ j in atTop, ∀ x ∈ Icc a b, 0 < D' j x := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ (hp z hz)] with j hj x hx
  have hd := hj x
  rw [Real.dist_eq, abs_lt] at hd
  have hzx : D z ≤ D x := hmin hx
  linarith only [hd.2, hzx]

lemma regularized_contact_integral {r : ℕ → ℝ≥0} [∀ j, IsProbabilityMeasure (σ j)]
    (hd : ∀ j, r j ≠ 0) (hs : ∀ j, boundedSupport (σ j) M)
    (hlim : ∀ a b : ℝ, a ≤ b → Tendsto (fun j => ∫ x in Ioc a b, averaged (σ j) (r j) x)
      atTop (𝓝 (intervalPotential ρ a b)))
    {D : ℝ → ℝ} {D' : ℕ → ℝ → ℝ} (hc : Continuous D) (hu : TendstoUniformly D' D atTop)
    (ha : ∀ j x, l ≤ averaged (σ j) (r j) x ∧
      (0 < D' j x → averaged (σ j) (r j) x = l)) :
    IntervalLower ρ l ∧ IntervalContact ρ l D := by
  have hcst (a b : ℝ) (hab : a ≤ b) : (b-a)*l = ∫ _ in Ioc a b, l := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  constructor
  · intro a b hab
    rw [hcst a b hab]
    apply ge_of_tendsto' (hlim a b hab)
    intro j
    exact integral_mono (integrable_const _)
      (averaged_cont (hd j) (hs j)).integrableOn_Ioc (fun x => (ha j x).1)
  · intro a b hab hp
    apply tendsto_nhds_unique_of_eventuallyEq (hlim a b hab) tendsto_const_nhds
    filter_upwards [eventually_positive hc hu hab hp] with j hj
    rw [hcst a b hab]
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
      (fun x hx => (ha j x).2 (hj x (Ioc_subset_Icc_self hx))))

theorem obstacle_of_convergence [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    [∀ j, IsProbabilityMeasure (σ j)] {r : ℕ → ℝ≥0}
    (hm : boundedSupport μ M) (hr : boundedSupport ρ M)
    (hd : ∀ j, r j ≠ 0) (hz : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0))
    (hs : ∀ j, boundedSupport (σ j) M)
    (he : ∀ j, (∫ t, t ∂σ j) = ∫ t, t ∂μ)
    (hw : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun j => ∫ t, g t ∂σ j) atTop (𝓝 (∫ t, g t ∂ρ)))
    (hu : TendstoUniformly (fun j => mix (σ j) hinge) (mix ρ hinge) atTop)
    (ho : ∀ j x, mix μ hinge x ≤ mix (σ j) hinge x)
    (ha : ∀ j x, l ≤ averaged (σ j) (r j) x ∧
      (mix μ hinge x < mix (σ j) hinge x → averaged (σ j) (r j) x = l)) :
    RealObstacle μ ρ l := by
  have he' : (∫ t, t ∂ρ) = ∫ t, t ∂μ := tendsto_nhds_unique_of_eventuallyEq
    (hw _ continuous_id') tendsto_const_nhds (Eventually.of_forall he)
  have hc := (mix_continuous hr hinge_continuous).sub (mix_continuous hm hinge_continuous)
  have hu' : TendstoUniformly (fun j => mix (σ j) hinge - mix μ hinge)
      (mix ρ hinge - mix μ hinge) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with j hj x
    simpa only [Pi.sub_apply, dist_sub_right] using hj x
  have hI := regularized_contact_integral hd hs
    (fun _ _ h => averaged_interval_tendsto hd hz hs hw h)
    hc hu' (l := l) (fun j x => ⟨(ha j x).1, fun h => (ha j x).2 (sub_pos.mp h)⟩)
  exact ⟨he', fun x => ge_of_tendsto' (hu.tendsto_at x) (fun j => ho j x),
    compact_excess hm hr he', hc, log_diffuse hr hI.1,
    fun x => (rightLog_recovery hr hI.1 x).1, fun x => (rightLog_recovery hr hI.1 x).2.2,
    fun _ hx => log_contact hr hI.1 hc hI.2 (sub_pos.mpr hx)⟩

#print axioms obstacle_of_convergence
end
end CoveringObstacle.Exact
