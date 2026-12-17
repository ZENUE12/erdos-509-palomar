module

public import Erdos509Proof.Obstacle
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section


namespace CoveringObstacle.Exact

open Filter Topology Set MeasureTheory
open scoped NNReal Classical
noncomputable section

/-!
# Compactness and integrated hinges

A constant compact set and zero exceptional mass specialize Prokhorov's theorem.
Clipping the *test* function leaves its integral unchanged on that set. The tails
of integrated hinges need no common first moment because the left-tail errors
are precisely the first-moment errors, and the right-tail errors vanish.
-/

variable {M : ℝ}

lemma compact_probability_support (M : ℝ) :
    IsCompact {μ : ProbabilityMeasure ℝ | boundedSupport (μ : Measure ℝ) M} :=
  let K : Set ℝ := {t | |t| ≤ M}
  let hc : IsCompact K :=
    (show K = Icc (-M) M from Set.ext fun t => show |t| ≤ M ↔ -M ≤ t ∧ t ≤ M from abs_le).symm ▸ isCompact_Icc
  let hk := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => K) tendsto_const_nhds (fun _ => hc) (.inl inferInstance)
  let he : {μ : ProbabilityMeasure ℝ | ∀ _ : ℕ, μ Kᶜ ≤ 0} =
      {μ : ProbabilityMeasure ℝ | boundedSupport (μ : Measure ℝ) M} :=
    Set.ext fun μ =>
      ⟨fun h => ae_iff.mpr ((μ.null_iff_toMeasure_null Kᶜ).mp (nonpos_iff_eq_zero.mp (h 0))),
        fun h _ => ((μ.null_iff_toMeasure_null Kᶜ).mpr (ae_iff.mp h)).le⟩
  he ▸ hk

lemma tendsto_integral_of_common_bound {σ : ℕ → ProbabilityMeasure ℝ}
    {ρ : ProbabilityMeasure ℝ} (hs : ∀ j, boundedSupport (σ j : Measure ℝ) M)
    (hr : boundedSupport (ρ : Measure ℝ) M) (h : Tendsto σ atTop (𝓝 ρ))
    (g : ℝ → ℝ) (hc : Continuous g) :
    Tendsto (fun j => ∫ t, g t ∂(σ j : Measure ℝ)) atTop (𝓝 (∫ t, g t ∂(ρ : Measure ℝ))) :=
  let hb := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hc.continuousOn
  let B := |hb.choose|
  let clip := fun t => max (-B) (min B (g t))
  let hclip : Continuous clip := continuous_const.max (continuous_const.min hc)
  let hp : -B ≤ B := neg_le_self (abs_nonneg _)
  let f := BoundedContinuousFunction.ofNormedAddCommGroup clip hclip B
    (fun t => (Real.norm_eq_abs (clip t)).trans_le
      (abs_le.mpr ⟨le_max_left _ _, max_le hp (min_le_left _ _)⟩))
  let he {μ : Measure ℝ} (hm : boundedSupport μ M) : (∫ t, f t ∂μ) = ∫ t, g t ∂μ :=
    integral_congr_ae (hm.mono (fun t ht =>
      let hg : |g t| ≤ B :=
        (Real.norm_eq_abs _).symm.trans_le
          ((hb.choose_spec t (abs_le.mp ht)).trans (le_abs_self _))
      show max (-B) (min B (g t)) = g t from
        (congrArg (max (-B)) (min_eq_right (abs_le.mp hg).2)).trans
          (max_eq_right (abs_le.mp hg).1)))
  let ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  he hr ▸ ht.congr (fun j => he (hs j))

lemma mix_hinge_dist {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : boundedSupport μ M)
    (x y : ℝ) : dist (mix μ hinge x) (mix μ hinge y) ≤ dist x y :=
  let hdist (t : ℝ) : ‖hinge (t-x) - hinge (t-y)‖ ≤ dist x y :=
    (Real.norm_eq_abs _).trans_le <| (abs_max_sub_max_le_abs (t-x) (t-y) 0).trans_eq <|
      (congrArg abs (sub_sub_sub_cancel_left x y t)).trans <|
        (abs_sub_comm y x).trans (Real.dist_eq x y).symm
  let hi := (integral_sub (mix_int hm hinge_continuous x) (mix_int hm hinge_continuous y)).symm
  (dist_eq_norm _ _).trans_le <| (congrArg norm hi).trans_le <|
    (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hdist)).trans_eq
      ((congrArg (dist x y * ·) probReal_univ).trans (mul_one _))

lemma tendstoUniformly_mix_hinge {σ : ℕ → Measure ℝ} {ρ : Measure ℝ}
    [∀ j, IsProbabilityMeasure (σ j)] [IsProbabilityMeasure ρ]
    (hs : ∀ j, boundedSupport (σ j) M) (hr : boundedSupport ρ M)
    (hw : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun j => ∫ t, g t ∂σ j) atTop (𝓝 (∫ t, g t ∂ρ))) :
    TendstoUniformly (fun j => mix (σ j) hinge) (mix ρ hinge) atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε =>
    let hp : 0 < ε/3 := div_pos hε zero_lt_three
    let ht : ε/3 + ε/3 + ε/3 = ε := by ring
    let ⟨s,_,hf,hcov⟩ := (isCompact_Icc (a := -M) (b := M)).finite_cover_balls hp
    let hfin : ∀ᶠ j in atTop, ∀ y ∈ s, dist (mix (σ j) hinge y) (mix ρ hinge y) < ε/3 :=
      (eventually_all_finite hf).mpr fun y _ =>
        Metric.tendsto_nhds.mp (hw (fun t => hinge (t - y))
          (hinge_continuous.comp (continuous_id.sub continuous_const))) _ hp
    let hmoment := Metric.tendsto_nhds.mp (hw (fun t => t) continuous_id') ε hε
    (hfin.and hmoment).mono fun j hj x =>
      if h : x < -M then
        (congrArg₂ dist (hinge_left hr h.le) (hinge_left (hs j) h.le)).trans_lt
          ((dist_sub_right _ _ _).trans_lt ((dist_comm _ _).trans_lt hj.2))
      else if h' : M < x then
        (congrArg₂ dist (hinge_right hr h'.le) (hinge_right (hs j) h'.le)).trans_lt
          ((dist_self _).trans_lt hε)
      else
        let ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov ⟨le_of_not_gt h, le_of_not_gt h'⟩)
        let hd := Metric.mem_ball.mp hxy
        let d₁ := (mix_hinge_dist hr x y).trans_lt hd
        let d₂ := (dist_comm _ _).trans_lt (hj.1 y hy)
        let d₃ := (mix_hinge_dist (hs j) y x).trans_lt ((dist_comm _ _).trans_lt hd)
        (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add d₁ d₂) d₃).trans_eq ht)

/-- Weak extraction with all continuous tests and simultaneous uniform
convergence of the integrated hinges on the whole real line. -/
theorem compact_weak_hinge {M : ℝ} (σ : ℕ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (σ j)] (hs : ∀ j, boundedSupport (σ j) M) :
    ∃ (f : ℕ → ℕ) (ρ : Measure ℝ), StrictMono f ∧ IsProbabilityMeasure ρ ∧
      boundedSupport ρ M ∧
      (∀ g : ℝ → ℝ, Continuous g →
        Tendsto (fun j => ∫ t, g t ∂σ (f j)) atTop (𝓝 (∫ t, g t ∂ρ))) ∧
      TendstoUniformly (fun j => mix (σ (f j)) hinge) (mix ρ hinge) atTop :=
  let S : ℕ → ProbabilityMeasure ℝ := fun j => ⟨σ j, inferInstance⟩
  let ⟨ρ, hr, f, hf, ht⟩ := (compact_probability_support M).tendsto_subseq (x := S) hs
  let hw := tendsto_integral_of_common_bound (σ := S ∘ f) (ρ := ρ) (M := M) (fun j => hs (f j)) hr ht
  ⟨f, ρ, hf, inferInstance, hr, hw,
    tendstoUniformly_mix_hinge (σ := fun j => σ (f j)) (ρ := ρ) (fun j => hs (f j)) hr hw⟩

#print axioms compact_weak_hinge

end
end CoveringObstacle.Exact
