module

public import Erdos509Proof.MeanLog

@[expose] public section


/-!
Finite averages with a common lower bound prevent divergence to -∞ at atoms.
Fatou first gives integrability and diffuseness. Dominated convergence then
recovers pointwise contact, including at points where the support is thin.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

def stepSize (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

lemma stepSize_pos (j : ℕ) : 0 < stepSize j := by unfold stepSize; positivity

lemma stepSize_le (j : ℕ) : stepSize j ≤ 1 := by
  rw [stepSize, div_le_iff₀ (by positivity : (0:ℝ) < j+1)]
  simp

lemma stepSize_lim : Tendsto stepSize atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall stepSize_pos⟩

lemma rightLog_pole (x : ℝ) :
    Tendsto (fun j => ‖rightLog x (stepSize j) x‖ₑ) atTop (𝓝 ⊤) := by
  have hm := tendsto_atBot_add_const_right atTop (-1:ℝ)
    (Real.tendsto_log_nhdsGT_zero.comp stepSize_lim)
  have hh := ENNReal.tendsto_ofReal_atTop.comp (tendsto_abs_atBot_atTop.comp hm)
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply, rightLog_diagonal x (stepSize_pos j), ← ofReal_norm,
    Real.norm_eq_abs, sub_eq_add_neg]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M l : ℝ}

/-- The integrated lower bound, with oriented endpoints ordered. -/
def IntervalLower (μ : Measure ℝ) (l : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → (b-a) * l ≤ intervalPotential μ a b

lemma right_integral (μ : Measure ℝ) (x h : ℝ) :
    (∫ t, rightLog x h t ∂μ) = intervalPotential μ x (x+h) / h :=
  integral_div _ _

omit [IsProbabilityMeasure μ] in
lemma right_integral_lower (hl : IntervalLower μ l) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    l ≤ ∫ t, rightLog x h t ∂μ := by
  rw [right_integral, le_div_iff₀ hh]
  have h' := hl x (x+h) (le_add_of_nonneg_right hh.le)
  rwa [add_sub_cancel_left, mul_comm h l] at h'

lemma rightLog_liminf_finite (hm : boundedSupport μ M) (hl : IntervalLower μ l) (x : ℝ) :
    liminf (fun j => ∫⁻ t, ‖rightLog x (stepSize j) t‖ₑ ∂μ) atTop ≠ ⊤ := by
  let B := fun t : ℝ => |x-t| + 1
  have hB : Integrable B μ := bounded_integral hm
    ((continuous_const.sub continuous_id).abs.add continuous_const)
  refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (2 * (∫ t, B t ∂μ) - l))
    (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall ?_)))
    ENNReal.ofReal_lt_top)
  intro j
  have hi := bounded_integral hm (rightLog_continuous x (stepSize j))
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
  apply ENNReal.ofReal_le_ofReal
  have ha : (∫ t, ‖rightLog x (stepSize j) t‖ ∂μ) ≤
      ∫ t, 2 * B t - rightLog x (stepSize j) t ∂μ := by
    apply integral_mono hi.norm ((hB.const_mul 2).sub hi)
    intro t
    have ht : rightLog x (stepSize j) t ≤ B t :=
      rightLog_upper (stepSize_pos j) (stepSize_le j) x t
    have hb : 0 ≤ B t := by unfold B; positivity
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [integral_sub (hB.const_mul 2) hi, integral_const_mul] at ha
  exact ha.trans (sub_le_sub_left (right_integral_lower hl x (stepSize_pos j)) _)

lemma rightLog_no_atom (hm : boundedSupport μ M) (hl : IntervalLower μ l) (x : ℝ) :
    ∀ᵐ t ∂μ, x ≠ t := by
  have meas (j : ℕ) : Measurable (fun t => ‖rightLog x (stepSize j) t‖ₑ) :=
    (rightLog_continuous _ _).measurable.eNorm
  have haf := ae_lt_top (μ := μ) (Measurable.liminf meas) (ne_of_lt
    (lt_of_le_of_lt (lintegral_liminf_le' (fun j => (meas j).aemeasurable))
      (rightLog_liminf_finite hm hl x).lt_top))
  filter_upwards [haf] with t ht
  rintro rfl
  exact (ne_of_lt ht) (rightLog_pole _).liminf_eq

theorem rightLog_recovery (hm : boundedSupport μ M) (hl : IntervalLower μ l) (x : ℝ) :
    Integrable (fun t => Real.log (t-x)) μ ∧
    Tendsto (fun j => ∫ t, rightLog x (stepSize j) t ∂μ) atTop (𝓝 (mix μ Real.log x)) ∧
    l ≤ mix μ Real.log x := by
  have hne := rightLog_no_atom hm hl x
  have hc (j : ℕ) : AEStronglyMeasurable (rightLog x (stepSize j)) μ :=
    (rightLog_continuous ..).aestronglyMeasurable
  have ht : ∀ᵐ t ∂μ, Tendsto (fun j => rightLog x (stepSize j) t)
      atTop (𝓝 (Real.log (t-x))) :=
    hne.mono (fun _ hn => (rightLog_lim hn).comp stepSize_lim)
  have hi := integrable_of_tendsto ht hc (rightLog_liminf_finite hm hl x)
  have hb : Integrable (fun t => |x-t| + 1 + (|Real.log (t-x)| + 2)) μ :=
    (bounded_integral hm ((continuous_const.sub continuous_id).abs.add
      continuous_const)).add (hi.abs.add (integrable_const _))
  have hh : Tendsto (fun j => ∫ t, rightLog x (stepSize j) t ∂μ)
      atTop (𝓝 (mix μ Real.log x)) := by
    refine tendsto_integral_of_dominated_convergence _ hc hb ?_ ht
    intro j
    filter_upwards [hne] with t hn
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [rightLog_lower (stepSize_pos j) hn, abs_nonneg (x-t),
        neg_le_abs (Real.log (t-x))]
    · linarith only [rightLog_upper (stepSize_pos j) (stepSize_le j) x t,
        abs_nonneg (Real.log (t-x))]
  exact ⟨hi, hh, ge_of_tendsto' hh (fun j => right_integral_lower hl x (stepSize_pos j))⟩

#print axioms rightLog_recovery
end
end CoveringObstacle.Exact
