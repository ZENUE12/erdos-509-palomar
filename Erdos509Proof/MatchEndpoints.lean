module

public import Erdos509Proof.ObstacleLimit
public import Erdos509Proof.MatchLength

@[expose] public section


namespace CoveringObstacle.Exact

open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Recovery of the real logarithmic potential at every component point

Right-hand averages recover the potential at any point with an interval
of contact immediately to its right, ignoring a finite exceptional set.
Reflection then recovers the right endpoints.
-/

variable {μ σ : Measure ℝ} {ℓ M a b x : ℝ} {E : Set ℝ}

lemma log_flip (x t : ℝ) : Real.log (t-x) = Real.log (x-t) :=
  (congrArg Real.log (neg_sub x t).symm).trans (Real.log_neg_eq_log _)

lemma mix_log_reverse (σ : Measure ℝ) (x : ℝ) :
    mix σ Real.log x = ∫ t, Real.log (x-t) ∂σ :=
  integral_congr_ae (Eventually.of_forall (log_flip x))

lemma RealObstacle.log_input (O : RealObstacle μ σ ℓ) (x : ℝ)
    (hx : 0 < (mix σ hinge - mix μ hinge) x) :
    Integrable (fun t => Real.log (x-t)) σ ∧ (∫ t, Real.log (x-t) ∂σ) = ℓ :=
  ⟨(O.finite x).congr (Eventually.of_forall (log_flip x)),
    (mix_log_reverse σ x).symm.trans (O.contact x (sub_pos.mp hx))⟩

lemma mix_log_reflect (σ : Measure ℝ) (x : ℝ) :
    mix (σ.map (fun t => -t)) Real.log x = mix σ Real.log (-x) :=
  let hm : Measurable (fun t : ℝ => -t) := measurable_id.neg
  let hg : Measurable (fun t : ℝ => Real.log (t-x)) := (measurable_id.sub measurable_const).log
  let he (t : ℝ) : Real.log (-t-x) = Real.log (t- -x) :=
    let h : -t-x = -(t- -x) := by ring
    (congrArg Real.log h).trans (Real.log_neg_eq_log _)
  (integral_map hm.aemeasurable hg.aestronglyMeasurable).trans
    (integral_congr_ae (Eventually.of_forall he))

lemma boundedSupport_reflect (hs : boundedSupport σ M) :
    boundedSupport (σ.map (fun t => -t)) M :=
  let hm : Measurable (fun t : ℝ => -t) := measurable_id.neg
  let hg : MeasurableSet {t : ℝ | |t| ≤ M} := measurableSet_le continuous_abs.measurable measurable_const
  (ae_map_iff hm.aemeasurable hg).mpr (hs.mono (fun t ht => (abs_neg t).trans_le ht))

variable [IsProbabilityMeasure σ]

lemma interval_lower_of_log_lower (hs : boundedSupport σ M)
    (hl : ∀ x, ℓ ≤ mix σ Real.log x) : IntervalLower σ ℓ :=
  fun a b hab =>
    let hi := intervalPotential_eq hs hab
    let hconst : (∫ _ in Ioc a b, ℓ) = (b-a) * ℓ :=
      (setIntegral_const ℓ).trans (congrArg (· * ℓ) (Real.volume_real_Ioc_of_le hab))
    hconst.symm.trans_le ((integral_mono (integrable_const ℓ) hi.1.integrable hl).trans_eq hi.2.symm)

lemma log_contact_Ico (hs : boundedSupport σ M) (hl : ∀ x, ℓ ≤ mix σ Real.log x)
    (he : E.Finite) (hc : ∀ x ∈ Icc a b, x ∉ E → mix σ Real.log x = ℓ)
    (hx : x ∈ Ico a b) : mix σ Real.log x = ℓ :=
  let ht := (rightLog_recovery hs (interval_lower_of_log_lower hs hl) x).2.1
  let hsmall : ∀ᶠ j in atTop, stepSize j < b-x :=
    (tendsto_nhdsWithin_iff.mp stepSize_lim).1.eventually
      (gt_mem_nhds (sub_pos.mpr hx.2))
  let hne : ∀ᵐ y : ℝ, y ∉ E :=
    ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) (he.measure_zero volume))
  let heq (j : ℕ) (hj : stepSize j < b-x) :
      (∫ t, rightLog x (stepSize j) t ∂σ) = ℓ :=
    let h := stepSize j
    let hpos := stepSize_pos j
    let h₁ : x ≤ x+h := le_add_of_nonneg_right hpos.le
    let h₂ : x+h ≤ b := (lt_sub_iff_add_lt'.mp hj).le
    let hv : (mix σ Real.log) =ᵐ[volume.restrict (Ioc x (x+h))] (fun _ => ℓ) :=
      ((ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae hne)).mono
        fun y hy => hc y ⟨hx.1.trans hy.1.1.le, hy.1.2.trans h₂⟩ hy.2
    let hw : intervalPotential σ x (x+h) = h * ℓ :=
      (intervalPotential_eq hs h₁).2.trans <| (integral_congr_ae hv).trans <|
        (setIntegral_const ℓ).trans <| congrArg (· * ℓ)
          ((Real.volume_real_Ioc_of_le h₁).trans (add_sub_cancel_left x h))
    (right_integral σ x h).trans ((congrArg (· / h) hw).trans (mul_div_cancel_left₀ _ hpos.ne'))
  tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (hsmall.mono heq)

lemma log_contact_Icc (hs : boundedSupport σ M) (hl : ∀ x, ℓ ≤ mix σ Real.log x)
    (he : E.Finite) (hc : ∀ x ∈ Icc a b, x ∉ E → mix σ Real.log x = ℓ)
    (hab : a < b) (hx : x ∈ Icc a b) : mix σ Real.log x = ℓ :=
  if h : x < b then log_contact_Ico hs hl he hc ⟨hx.1,h⟩
  else
    let ρ := σ.map (fun t => -t)
    let hm : Measurable (fun t : ℝ => -t) := measurable_id.neg
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
      inferInstance
    let hl' (y : ℝ) : ℓ ≤ mix ρ Real.log y :=
      (hl (-y)).trans_eq (mix_log_reflect σ y).symm
    let hc' (y : ℝ) (hy : y ∈ Icc (-b) (-a)) (hne : y ∉ (fun t => -t) '' E) :
        mix ρ Real.log y = ℓ :=
      let h₁ : -y ∈ Icc a b := ⟨le_neg.mpr hy.2,neg_le.mpr hy.1⟩
      (mix_log_reflect σ y).trans (hc (-y) h₁ (fun hi => hne ⟨-y,hi,neg_neg y⟩))
    let h₁ := log_contact_Ico (boundedSupport_reflect hs) hl'
      (he.image (fun t => -t)) hc'
      (show -x ∈ Ico (-b) (-a) from ⟨neg_le_neg hx.2,neg_lt_neg (hab.trans_le (le_of_not_gt h))⟩)
    (congrArg (mix σ Real.log) (neg_neg x)).symm.trans
      ((mix_log_reflect σ (-x)).symm.trans h₁)

theorem matched_log_eq {L : Set ℝ} {n : ℕ} {a b : Fin n → ℝ}
    (H : ComponentMatching μ σ L n a b) (O : RealObstacle μ σ ℓ)
    (hs : boundedSupport σ M) (i : Fin n) (x : ℝ) (hx : x ∈ Icc (a i) (b i)) :
    mix σ Real.log x = ℓ :=
  let h (y : ℝ) (hy : y ∈ Icc (a i) (b i))
      (ho : y ∉ (⋃ i, Icc (a i) (b i)) \ {t | 0 < (mix σ hinge - mix μ hinge) t}) :
      mix σ Real.log y = ℓ :=
    O.contact y (sub_pos.mp (by_contra fun hn => ho ⟨mem_iUnion.mpr ⟨i,hy⟩,hn⟩))
  log_contact_Icc hs O.lower H.exceptional h (H.nondeg i) hx

#print axioms RealObstacle.log_input
#print axioms matched_log_eq

end
end CoveringObstacle.Exact
