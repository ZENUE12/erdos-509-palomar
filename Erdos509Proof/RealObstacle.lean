module

public import Erdos509Proof.ObstacleLimit

@[expose] public section


/-!
Pass directly from the fixed-scale theorem to exact contact.  The only barrier
used here is an upper barrier independent of the scale.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
variable {μ ρ : Measure ℝ} [IsProbabilityMeasure μ] {l M : ℝ} {δ : ℝ≥0}

theorem exists_obstacle_of_upper (hm : boundedSupport μ M) (l : ℝ) (Φ : ℝ → ℝ)
    (hc : Continuous Φ) (hk : HasCompactSupport Φ) (hp : 0 ≤ Φ)
    (hu : ∀ δ : ℝ≥0, δ ≠ 0 → ∀ x, forcing δ μ l x ≤ L δ Φ x)
    (ho : ∀ x, M < |x| → Φ x = 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ boundedSupport ρ (M+1) ∧ RealObstacle μ ρ l := by
  let r (j : ℕ) : ℝ≥0 := ⟨stepSize j, (stepSize_pos j).le⟩
  have hd (j : ℕ) : r j ≠ 0 := NNReal.coe_ne_zero.mp (stepSize_pos j).ne'
  have hz : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp stepSize_lim).1
  choose σ hpr hs he hk' hn ha using (fun j =>
    exists_regularized (hd j) hm l Φ hc hk hp (hu (r j) (hd j)) ho)
  let : ∀ j, IsProbabilityMeasure (σ j) := hpr
  obtain ⟨f,ν,hf,hv,hb,hw,hg⟩ := compact_weak_hinge σ hs
  let := hv
  have hD (j : ℕ) (x : ℝ) :
      mix μ hinge x + solution (r j) (forcing (r j) μ l) x = mix (σ j) hinge x :=
    congrFun (hk' j) x
  have hO (j : ℕ) (x : ℝ) : mix μ hinge x ≤ mix (σ j) hinge x :=
    (le_add_of_nonneg_right (hn j x)).trans_eq (hD j x)
  have hA (j : ℕ) (x : ℝ) : l ≤ averaged (σ j) (r j) x ∧
      (mix μ hinge x < mix (σ j) hinge x → averaged (σ j) (r j) x = l) := by
    have hr := NNReal.coe_pos.mpr (pos_of_ne_zero (hd j))
    obtain ⟨h0,h1⟩ := ha j x
    rw [averaged, le_div_iff₀ hr, eq_comm (a := _ / _), eq_div_iff hr.ne']
    constructor
    · exact (mul_comm ..).trans_le h0
    · intro hx
      exact (mul_comm ..).trans (h1 (by linarith only [hx, hD j x])).symm
  exact ⟨ν, hv, hb, obstacle_of_convergence (σ := fun j => σ (f j)) (r := fun j => r (f j))
    (supported_mono hm (lt_add_one M).le) hb (fun j => hd _) (hz.comp hf.tendsto_atTop)
    (fun j => hs _) (fun j => he _) hw hg (fun j => hO _) (fun j => hA _)⟩

lemma logAt_base_lower {d : ℝ} (hd : d ≠ 0) (y : ℝ) : Real.log d ≤ logAt d y := by
  rw [logAt, add_comm]
  exact logAt_le hd y

lemma height_base_lower {d : ℝ} (hd : d ≠ 0) (r : ℝ≥0) : (r:ℝ) * Real.log d ≤ height r d := by
  have ht := intervalIntegral.integral_mono_on r.coe_nonneg intervalIntegrable_const
    (logAt_int d _ _) (fun y _ => logAt_base_lower hd y)
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ht

omit [IsProbabilityMeasure μ] in
lemma RealObstacle.height_lower [IsProbabilityMeasure ρ] (h : RealObstacle μ ρ l)
    (hs : boundedSupport ρ M) (hd : δ ≠ 0) (x : ℝ) :
    (δ:ℝ) * l ≤ mix ρ (height δ) x := by
  let := h.diffuse
  refine (mul_le_mul_of_nonneg_left (h.lower x) δ.coe_nonneg).trans ?_
  rw [mix, ← integral_const_mul]
  apply integral_mono_ae ((h.finite x).const_mul _) (mix_int hs (height_continuous hd) x)
  have hn : ∀ᵐ t ∂ρ, t ≠ x := ae_iff.mpr (by simp)
  exact hn.mono (fun t ht => height_base_lower (sub_ne_zero.mpr ht) δ)

/-- A zero of the hinge excess orders the height potentials at every scale. -/
theorem RealObstacle.strict_of_height [IsProbabilityMeasure ρ]
    (h : RealObstacle μ ρ l) (hm : boundedSupport μ M) (hs : boundedSupport ρ M)
    (hd : δ ≠ 0) {x : ℝ} (hx : mix μ (height δ) x < (δ:ℝ) * l) :
    mix μ hinge x < mix ρ hinge x := by
  by_contra! hn
  have hz : (mix ρ hinge - mix μ hinge) x = 0 := sub_eq_zero.mpr (hn.antisymm (h.order x))
  have hi : 0 ≤ ∫ t, ProbabilityTheory.cauchyPDFReal 0 δ t *
      (mix ρ hinge - mix μ hinge) (x+t) := by
    apply integral_nonneg
    intro t
    exact mul_nonneg (ProbabilityTheory.cauchyPDF_pos 0 hd t).le (sub_nonneg.mpr (h.order _))
  have hnon : L δ (mix ρ hinge - mix μ hinge) x ≤ 0 := sub_nonpos.mpr (hz.trans_le hi)
  have hp := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hnon
  rw [recovered_potential hd hm hs h.compact] at hp
  exact (hx.trans_le (h.height_lower hs hd x)).not_ge (sub_nonpos.mp hp)

#print axioms exists_obstacle_of_upper
#print axioms RealObstacle.strict_of_height
end
end CoveringObstacle.Exact
