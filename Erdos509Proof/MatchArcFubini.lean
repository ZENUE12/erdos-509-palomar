module

public import Erdos509Proof.MatchArcKernel

@[expose] public section


namespace CoveringObstacle.Exact.Arc

open Filter Topology Set MeasureTheory Real
open scoped Classical Function
noncomputable section

/-!
# Arcsine tests against arbitrary probabilities

The signed kernel mean and its upper bound give a uniform absolute
integral, so Fubini applies before drawing any conclusion from the potential.
No assumptions about singularities of the test measure are needed.
-/

variable {m r t : ℝ} {T : ℝ → ℝ} {σ : Measure ℝ} [IsProbabilityMeasure σ]

lemma kernel_upper (hr : 0 < r) (ht : t ∈ Icc (m-r) (m+r)) {x : ℝ}
    (hne : point m r x ≠ t) : log (point m r x - t) ≤ |log (2*r)| :=
  let hx := point_mem m hr x
  let dist : |point m r x - t| ≤ 2*r :=
    let he : m+r - (m-r) = 2*r := by ring
    abs_le'.mpr ⟨(sub_le_sub hx.2 ht.1).trans_eq he,
      (neg_sub _ _).trans_le ((sub_le_sub ht.2 hx.1).trans_eq he)⟩
  ((log_abs _).symm.trans_le (log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne)) dist)).trans
    (le_abs_self _)

lemma kernel_norm_bound (hr : 0 < r) (ht : t ∈ Icc (m-r) (m+r)) :
    ‖∫ x, ‖log (point m r x - t)‖ ∂angle‖ ≤ π * (2*|log (2*r)|) - π * log (r/2) :=
  let f := fun x => log (point m r x - t)
  let A := |log (2*r)|
  let hi := kernel_integrable hr ht
  let h : ∀ᵐ x ∂angle, ‖f x‖ ≤ 2*A - f x :=
    (ae_point_ne m hr t).mono fun x hx =>
      let hu : f x ≤ A := kernel_upper hr ht hx
      let hl : 0 ≤ A := abs_nonneg _
      let hb : f x ≤ 2*A - f x :=
        le_sub_iff_add_le.mpr ((add_le_add hu hu).trans_eq (two_mul A).symm)
      (Real.norm_eq_abs _).trans_le (abs_le.mpr
        ⟨(neg_sub _ _).trans_le (sub_le_self _ (mul_nonneg zero_le_two hl)),hb⟩)
  let hm : 0 ≤ ∫ x, ‖f x‖ ∂angle := integral_nonneg (fun _ => norm_nonneg _)
  ((Real.norm_eq_abs _).trans (abs_of_nonneg hm)).trans_le <|
    (integral_mono_ae hi.norm ((integrable_const _).sub hi) h).trans_eq <|
      (integral_sub (integrable_const _) hi).trans
        (congrArg₂ (· - ·) (angle_const _) (kernel_mean hr ht))

private lemma product_of_bound {τ : Measure ℝ} [IsFiniteMeasure τ] {C : ℝ}
    (F : ℝ × ℝ → ℝ) (h : Measurable F)
    (hi : ∀ᵐ t ∂σ, Integrable (fun x => F (x,t)) τ)
    (hb : ∀ᵐ t ∂σ, ‖∫ x, ‖F (x,t)‖ ∂τ‖ ≤ C) : Integrable F (τ.prod σ) :=
  (integrable_prod_iff' (μ := τ) (ν := σ) h.aestronglyMeasurable).mpr
    ⟨hi, Integrable.of_bound
      (h.norm.stronglyMeasurable.integral_prod_left' (μ := τ)).aestronglyMeasurable C hb⟩

private lemma kernel_measurable (m r : ℝ) (hT : Measurable T) :
    Measurable (fun z : ℝ × ℝ => log (point m r z.1 - T z.2)) :=
  Measurable.log
    (Measurable.sub ((point_continuous m r).measurable.comp measurable_fst)
      (hT.comp measurable_snd))

omit [IsProbabilityMeasure σ] in
private lemma kernel_slices (hr : 0 < r) (ht : ∀ᵐ t ∂σ, T t ∈ Icc (m-r) (m+r)) :
    ∀ᵐ t ∂σ, Integrable (fun x => log (point m r x - T t)) angle :=
  ht.mono (fun t h' => kernel_integrable (m := m) (t := T t) hr h')

omit [IsProbabilityMeasure σ] in
private lemma kernel_bounds (hr : 0 < r) (ht : ∀ᵐ t ∂σ, T t ∈ Icc (m-r) (m+r)) :
    ∀ᵐ t ∂σ, ‖∫ x, ‖log (point m r x - T t)‖ ∂angle‖ ≤ π * (2*|log (2*r)|) - π * log (r/2) :=
  ht.mono (fun t h' => kernel_norm_bound (m := m) (t := T t) hr h')

lemma kernel_product (hr : 0 < r) (hT : Measurable T)
    (ht : ∀ᵐ t ∂σ, T t ∈ Icc (m-r) (m+r)) :
    Integrable (fun z : ℝ × ℝ => log (point m r z.1 - T z.2)) (angle.prod σ) :=
  product_of_bound (τ := angle) (σ := σ) (C := π * (2*|log (2*r)|) - π * log (r/2))
    (fun z => log (point m r z.1 - T z.2)) (kernel_measurable m r hT)
    (kernel_slices (T := T) hr ht) (kernel_bounds (T := T) hr ht)

lemma ae_point_ne_source (m : ℝ) (hr : 0 < r) (hT : Measurable T) :
    ∀ᵐ x ∂angle, ∀ᵐ t ∂σ, point m r x ≠ T t :=
  let h : MeasurableSet {z : ℝ × ℝ | point m r z.1 ≠ T z.2} :=
    (measurableSet_eq_fun ((point_continuous _ _).measurable.comp measurable_fst)
      (hT.comp measurable_snd)).compl
  (Measure.ae_ae_comm (p := fun x t => point m r x ≠ T t) h).mpr
    (Eventually.of_forall fun t => ae_point_ne m hr (T t))

theorem angular_average (hr : 0 < r) (hT : Measurable T)
    (ht : ∀ᵐ t ∂σ, T t ∈ Icc (m-r) (m+r)) :
    (∫ x, ∫ t, log (point m r x - T t) ∂σ ∂angle) = π * log (r/2) :=
  let hi := kernel_product hr hT ht
  let hu : (∫ _ : ℝ, π * log (r/2) ∂σ) = π * log (r/2) :=
    (integral_const _).trans ((congrArg (fun x : ℝ => x • (π * log (r/2)))
      probReal_univ).trans (one_smul _ _))
  (integral_integral_swap (f := fun x t => log (point m r x - T t)) hi).trans <|
    (integral_congr_ae (ht.mono fun _ h => kernel_mean hr h)).trans hu

lemma weighted_product (hr : 0 < r) (ht : ∀ᵐ t ∂σ, t ∈ Icc (m-r) (m+r)) :
    Integrable (fun z : ℝ × ℝ => wave z.1 * log (point m r z.1 - z.2)) (angle.prod σ) :=
  let hi := kernel_product (T := id) hr measurable_id ht
  let hw : Measurable (fun z : ℝ × ℝ => wave z.1) :=
    wave_continuous.measurable.comp measurable_fst
  hi.mono (hw.aestronglyMeasurable.mul hi.1)
    (Eventually.of_forall fun z =>
      (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
        ((Real.norm_eq_abs _).trans_le (abs_cos_le_one (2*z.1)))))

theorem weighted_angular_average (hr : 0 < r) (ht : ∀ᵐ t ∂σ, t ∈ Icc (m-r) (m+r)) :
    r * (∫ x, wave x * (∫ t, log (point m r x - t) ∂σ) ∂angle) =
      -π * ((∫ t, t ∂σ) - m) :=
  let f := fun x t => wave x * log (point m r x - t)
  let h (x : ℝ) :
      wave x * (∫ t, log (point m r x - t) ∂σ) = ∫ t, f x t ∂σ :=
    (integral_const_mul _ _).symm
  let hf := (integral_congr_ae (μ := angle) (Eventually.of_forall h)).trans
    (integral_integral_swap (f := f) (weighted_product hr ht))
  let hid : Integrable (fun t => t) σ :=
    let h' : Integrable (fun t => t) (σ.restrict (Icc (m-r) (m+r))) :=
      continuous_id'.continuousOn.integrableOn_Icc
    Measure.restrict_eq_self_of_ae_mem ht ▸ h'
  let hu : (∫ _ : ℝ, m ∂σ) = m :=
    (integral_const _).trans ((congrArg (fun x : ℝ => x • m) probReal_univ).trans (one_smul _ _))
  (congrArg (r * ·) hf).trans <|
    (integral_const_mul r _).symm.trans <|
      (integral_congr_ae (ht.mono fun _ h' => weighted_kernel_mean hr h')).trans <|
        (integral_const_mul _ _).trans <| congrArg (-π * ·)
          ((integral_sub hid (integrable_const m)).trans (congrArg ((∫ t, t ∂σ) - ·) hu))

#print axioms angular_average
#print axioms weighted_angular_average

lemma ae_point_avoids (m : ℝ) (hr : 0 < r) {E : Set ℝ} (he : E.Finite) :
    ∀ᵐ x ∂angle, point m r x ∉ E :=
  let h : ∀ᵐ x ∂angle, ∀ t ∈ E, point m r x ≠ t :=
    (eventually_all_finite he).mpr (fun t _ => ae_point_ne m hr t)
  h.mono fun _ h' hm => h' _ hm rfl

theorem constant_potential {ℓ : ℝ} {E : Set ℝ} (hr : 0 < r)
    (ht : ∀ᵐ t ∂σ, t ∈ Icc (m-r) (m+r)) (he : E.Finite)
    (hlog : ∀ x ∈ Icc (m-r) (m+r), x ∉ E → (∫ t, log (x - t) ∂σ) = ℓ) :
    log (r/2) = ℓ ∧ (∫ t, t ∂σ) = m :=
  let hu : (fun x => ∫ t, log (point m r x - t) ∂σ) =ᵐ[angle] (fun _ => ℓ) :=
    (ae_point_avoids m hr he).mono fun x hx => hlog _ (point_mem m hr x) hx
  let h₁ := (angular_average (T := id) hr measurable_id ht).symm.trans
    ((integral_congr_ae hu).trans (angle_const ℓ))
  let h₂ : (∫ x, wave x * (∫ t, log (point m r x - t) ∂σ) ∂angle) = 0 :=
    (integral_congr_ae (hu.mono (fun x hx => congrArg (wave x * ·) hx))).trans
      ((integral_mul_const _ _).trans ((congrArg (· * ℓ) wave_mean).trans (zero_mul _)))
  let h₃ := (weighted_angular_average hr ht).symm.trans
    ((congrArg (r * ·) h₂).trans (mul_zero _))
  ⟨mul_left_cancel₀ pi_pos.ne' h₁,
    sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (neg_ne_zero.mpr pi_pos.ne'))⟩

lemma log_contraction {x t : ℝ} (hT : ∀ x t, |T x - T t| ≤ |x-t|) (hne : T x ≠ T t) :
    log (T x - T t) ≤ log (x-t) :=
  (log_abs _).symm.trans_le ((log_le_log (abs_pos.mpr (sub_ne_zero.mpr hne)) (hT x t)).trans_eq
    (log_abs _))

/-- Lift each parameter value separately. No measurable lift as a function of
the angle is required, because Fubini is applied to the contracted kernel. -/
theorem contracted_potential {ℓ : ℝ} {E : Set ℝ} (hr : 0 < r)
    (hT : Measurable T) (hd : ∀ x t, |T x - T t| ≤ |x-t|)
    (ht : ∀ᵐ t ∂σ, T t ∈ Icc (m-r) (m+r)) (he : E.Finite)
    (hlift : ∀ y ∈ Icc (m-r) (m+r), y ∉ E →
      ∃ x, T x = y ∧ Integrable (fun t => log (x-t)) σ ∧ (∫ t, log (x-t) ∂σ) = ℓ) :
    log (r/2) ≤ ℓ :=
  let F := fun x => ∫ t, log (point m r x - T t) ∂σ
  let hi := kernel_product hr hT ht
  let ha := ae_point_avoids m hr he
  let hb := ae_point_ne_source (σ := σ) m hr hT
  let hbound : ∀ᵐ u ∂angle, F u ≤ ℓ :=
    ((ha.and hb).and hi.prod_right_ae).mono fun u hu =>
      let ⟨x,hx,hxi,hxl⟩ := hlift _ (point_mem m hr u) hu.1.1
      let hle : ∀ᵐ t ∂σ, log (point m r u - T t) ≤ log (x-t) :=
        hu.1.2.mono fun t h =>
          let hne : T x ≠ T t := hx.trans_ne h
          (congrArg (fun y => log (y - T t)) hx).symm.trans_le (log_contraction hd hne)
      (integral_mono_ae hu.2 hxi hle).trans_eq hxl
  let h := integral_mono_ae hi.integral_prod_left (integrable_const ℓ) hbound
  le_of_mul_le_mul_left ((angular_average hr hT ht).symm.trans_le
    (h.trans_eq (angle_const ℓ))) pi_pos

#print axioms constant_potential
#print axioms contracted_potential

end
end CoveringObstacle.Exact.Arc
