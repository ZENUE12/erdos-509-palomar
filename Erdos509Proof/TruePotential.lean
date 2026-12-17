module

public import Erdos509Proof.RecoverLog

@[expose] public section


/-!
The integrated kernel is the integral of the actual logarithmic potential.
The Fubini argument itself also works with atoms. Under the lower inequality,
all pointwise integrals are meaningful and the potential is constant wherever
the interval upper inequality is active.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b M x l : ℝ}

lemma intLog_rev (hab : a ≤ b) (t : ℝ) :
    IntegrableOn (fun x : ℝ => Real.log (t-x)) (Ioc a b) ∧
    (∫ x in Ioc a b, Real.log (t-x)) = intLog a b 0 t := by
  have he (x : ℝ) : Real.log (t-x) = Real.log (x-t) := by rw [← neg_sub, Real.log_neg_eq_log]
  simp_rw [he, intLog_zero, intervalIntegral.integral_of_le hab]
  have hi : IntervalIntegrable (fun x => Real.log (x-t)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := a-t) (b := b-t)).comp_sub_right t
  exact ⟨hi.1, trivial⟩

lemma log_abs_bound (hab : a ≤ b) (t : ℝ) :
    ‖∫ x in Ioc a b, ‖Real.log (t-x)‖‖ ≤
      2 * (∫ x in Ioc a b, |t-x|) - intLog a b 0 t := by
  obtain ⟨hi,he⟩ := intLog_rev hab t
  have ha : Integrable (fun x => |t-x|) (volume.restrict (Ioc a b)) :=
    (continuous_const.sub continuous_id).abs.integrableOn_Ioc
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    ← he, ← integral_const_mul, ← integral_sub (ha.const_mul 2) hi]
  apply integral_mono hi.norm ((ha.const_mul 2).sub hi)
  intro x
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hl := Real.log_le_self (abs_nonneg (t-x))
  rw [Real.log_abs] at hl
  exact abs_le.mpr ⟨by linarith [abs_nonneg (t-x)], by linarith⟩

lemma log_prod_int (hm : boundedSupport μ M) (hab : a ≤ b) :
    Integrable (fun z : ℝ × ℝ => Real.log (z.1-z.2))
      (μ.prod (volume.restrict (Ioc a b))) := by
  have ha : Measurable (fun z : ℝ × ℝ => Real.log (z.1-z.2)) :=
    (measurable_fst.sub measurable_snd).log
  refine (integrable_prod_iff ha.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (fun t => (intLog_rev hab t).1), ?_⟩
  have hi := (cont_mix_fubini a b continuous_id.abs hm).1
  have hj := bounded_integral hm (intLog_continuous a b)
  apply ((hi.const_mul 2).sub hj).mono'
  · exact ha.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · exact Eventually.of_forall (log_abs_bound hab)

theorem intervalPotential_eq (hm : boundedSupport μ M) (hab : a ≤ b) :
    IntegrableOn (mix μ Real.log) (Ioc a b) ∧
    intervalPotential μ a b = ∫ x in Ioc a b, mix μ Real.log x := by
  have hi := log_prod_int hm hab
  refine ⟨hi.integral_prod_right, ?_⟩
  unfold intervalPotential mix
  rw [← integral_integral_swap (f := fun t x => Real.log (t-x)) hi]
  exact integral_congr_ae (Eventually.of_forall (fun t => (intLog_rev hab t).2.symm))

def IntervalContact (μ : Measure ℝ) (l : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → (∀ x ∈ Icc a b, 0 < D x) →
    intervalPotential μ a b = (b-a) * l

theorem log_contact (hm : boundedSupport μ M) (hl : IntervalLower μ l)
    {D : ℝ → ℝ} (hc : Continuous D) (he : IntervalContact μ l D) (hx : 0 < D x) :
    mix μ Real.log x = l := by
  have ht := (rightLog_recovery hm hl x).2.1
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) (D x) hx
  have hsmall : ∀ᶠ j in atTop, stepSize j < δ :=
    (tendsto_nhdsWithin_iff.mp stepSize_lim).1.eventually (gt_mem_nhds hδ)
  have hs : ∀ᶠ j in atTop, (∫ t, rightLog x (stepSize j) t ∂μ) = l := by
    filter_upwards [hsmall] with j hj
    have hp := stepSize_pos j
    rw [right_integral, he x (x+stepSize j) (le_add_of_nonneg_right hp.le),
      add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne']
    intro z hz
    have hdist : dist z x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
      linarith only [hz.2, hj]
    have hv := hd hdist
    rw [Real.dist_eq, abs_lt] at hv
    linarith only [hv.1]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hs.mono (fun _ hj => Eq.symm hj)))

theorem log_diffuse (hm : boundedSupport μ M) (hl : IntervalLower μ l) :
    NullSingletonClass μ := by
  constructor
  intro x
  have hg : ∀ᵐ t ∂μ, t ≠ x := (rightLog_no_atom hm hl x).mono (fun _ h => Ne.symm h)
  simpa using ae_iff.mp hg

#print axioms intervalPotential_eq
#print axioms log_contact
#print axioms log_diffuse
end
end CoveringObstacle.Exact
