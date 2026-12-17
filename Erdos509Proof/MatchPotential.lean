module

public import Erdos509Proof.MatchEndpoints

@[expose] public section


namespace CoveringObstacle.Exact

open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Continuity of each restricted real potential

When the source and field lie on opposite sides of an interval boundary,
one of the two endpoint distances is no larger than their distance. The
integrable endpoint logarithms then give a common dominator. On the
interval subtract the complementary restriction from the known constant
potential. The two closed pieces agree at both endpoints.
-/

variable {μ σ : Measure ℝ} {ℓ M a b x t : ℝ} {S : Set ℝ}

private lemma endpoint_distance
    (h : (t ∈ Icc a b ∧ x ∉ Ioo a b) ∨ (t ∉ Icc a b ∧ x ∈ Icc a b)) :
    |t-a| ≤ |t-x| ∨ |t-b| ≤ |t-x| := by
  grind [abs_eq_max_neg]

private lemma endpoint_control (hta : t ≠ a) (htb : t ≠ b)
    (hd : |t-a| ≤ |t-x| ∨ |t-b| ≤ |t-x|) :
    t-x ≠ 0 ∧ -(|Real.log (t-a)| + |Real.log (t-b)|) ≤ Real.log (t-x) :=
  let G := |Real.log (t-a)| + |Real.log (t-b)|
  let est (z : ℝ) (hz : t ≠ z) (hu : |t-z| ≤ |t-x|) (hG : |Real.log (t-z)| ≤ G) :
      t-x ≠ 0 ∧ -G ≤ Real.log (t-x) :=
    let hp := abs_pos.mpr (sub_ne_zero.mpr hz)
    let hlog := (Real.log_abs _).symm.trans_le
      ((Real.log_le_log hp hu).trans_eq (Real.log_abs _))
    ⟨abs_pos.mp (hp.trans_le hu), (abs_le.mp hG).1.trans hlog⟩
  hd.elim (fun h => est a hta h (le_add_of_nonneg_right (abs_nonneg _)))
    (fun h => est b htb h (le_add_of_nonneg_left (abs_nonneg _)))

private lemma no_real_atom [NullSingletonClass σ] (z : ℝ) :
    ∀ᵐ t ∂σ, t ≠ z :=
  ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) (measure_singleton z))

private lemma local_log_bound {y : ℝ} (h : |x-y| ≤ 1)
    (hl : -(|Real.log (t-a)| + |Real.log (t-b)|) ≤ Real.log (t-y)) :
    ‖Real.log (t-y)‖ ≤ (|t-x| + 1) + (|Real.log (t-a)| + |Real.log (t-b)|) :=
  let hu : Real.log (t-y) ≤ |t-x| + 1 :=
    (Real.log_abs _).symm.trans_le ((Real.log_le_self (abs_nonneg _)).trans
      ((abs_sub_le t x y).trans (add_le_add_right h _)))
  let h₁ := add_nonneg (abs_nonneg (t-x)) zero_le_one
  let h₂ := add_nonneg (abs_nonneg (Real.log (t-a))) (abs_nonneg (Real.log (t-b)))
  (Real.norm_eq_abs _).trans_le (abs_le.mpr
    ⟨(neg_le_neg (le_add_of_nonneg_left h₁)).trans hl,hu.trans (le_add_of_nonneg_right h₂)⟩)

lemma continuousOn_mix_log_of_endpoints [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hs : boundedSupport σ M) (ha : Integrable (fun t => Real.log (t-a)) σ)
    (hb : Integrable (fun t => Real.log (t-b)) σ)
    (hd : ∀ᵐ t ∂σ, ∀ x ∈ S, |t-a| ≤ |t-x| ∨ |t-b| ≤ |t-x|) :
    ContinuousOn (mix σ Real.log) S :=
  fun x hx =>
    let B := fun t => (|t-x| + 1) + (|Real.log (t-a)| + |Real.log (t-b)|)
    let hi : Integrable B σ :=
      (bounded_integral hs ((continuous_id.sub continuous_const).abs.add continuous_const)).add
        (ha.abs.add hb.abs)
    let hGood := hd.and ((no_real_atom a).and (no_real_atom b))
    let hNear : ∀ᶠ y in 𝓝[S] x, y ∈ S ∧ |x-y| ≤ 1 :=
      (show ∀ᶠ y in 𝓝[S] x, y ∈ S from self_mem_nhdsWithin).and
        ((show ∀ᶠ y in 𝓝[S] x, y ∈ Metric.ball x 1 from
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one)).mono
            (fun y hy => (abs_sub_comm x y).trans_le
              ((Real.dist_eq _ _).symm.trans_le (Metric.mem_ball.mp hy).le)))
    let hBound : ∀ᶠ y in 𝓝[S] x, ∀ᵐ t ∂σ, ‖Real.log (t-y)‖ ≤ B t :=
      hNear.mono fun y hy => hGood.mono fun _ ht =>
        local_log_bound hy.2 (endpoint_control ht.2.1 ht.2.2 (ht.1 y hy.1)).2
    let hlim : ∀ᵐ t ∂σ, Tendsto (fun y => Real.log (t-y)) (𝓝[S] x)
        (𝓝 (Real.log (t-x))) :=
      hGood.mono fun t ht =>
        let hne := (endpoint_control ht.2.1 ht.2.2 (ht.1 x hx)).1
        let hc : Continuous (fun y => t-y) := continuous_const.sub continuous_id
        hc.continuousWithinAt.log hne
    tendsto_integral_filter_of_dominated_convergence
      (F := fun y t => Real.log (t-y)) (f := fun t => Real.log (t-x)) B
      (Eventually.of_forall fun _ => (measurable_id.sub measurable_const).log.aestronglyMeasurable)
      hBound hi hlim

/-- A compact, diffuse finite measure with integrable logarithms everywhere
and constant logarithmic potential on an interval has a continuous potential
after restriction to that interval. -/
theorem continuous_mix_log_restrict [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hs : boundedSupport σ M) (hi : ∀ x, Integrable (fun t => Real.log (t-x)) σ)
    (he : ∀ x ∈ Icc a b, mix σ Real.log x = ℓ) :
    Continuous (mix (σ.restrict (Icc a b)) Real.log) :=
  let I := Icc a b
  let hOut : ContinuousOn (mix (σ.restrict I) Real.log) (Ioo a b)ᶜ :=
    continuousOn_mix_log_of_endpoints (ae_restrict_of_ae hs) (hi a).restrict (hi b).restrict
      ((ae_restrict_mem measurableSet_Icc).mono fun _ ht _ hx =>
        endpoint_distance (.inl ⟨ht,hx⟩))
  let hOther : ContinuousOn (mix (σ.restrict Iᶜ) Real.log) I :=
    continuousOn_mix_log_of_endpoints (ae_restrict_of_ae hs) (hi a).restrict (hi b).restrict
      ((ae_restrict_mem measurableSet_Icc.compl).mono fun _ ht _ hx =>
        endpoint_distance (.inr ⟨ht,hx⟩))
  let hEq (x : ℝ) (hx : x ∈ I) :
      mix (σ.restrict I) Real.log x = ℓ - mix (σ.restrict Iᶜ) Real.log x :=
    eq_sub_of_add_eq ((integral_add_compl measurableSet_Icc (hi x)).trans (he x hx))
  let hIn : ContinuousOn (mix (σ.restrict I) Real.log) I :=
    (continuousOn_const.sub hOther).congr hEq
  let h := hIn.union_of_isClosed hOut isClosed_Icc isOpen_Ioo.isClosed_compl
  let hall : univ ⊆ I ∪ (Ioo a b)ᶜ :=
    fun z _ => (em (z ∈ Ioo a b)).imp_left (fun h => Ioo_subset_Icc_self h)
  continuousOn_univ.mp (h.mono hall)

variable {L : Set ℝ} {n : ℕ} {a b : Fin n → ℝ} [IsProbabilityMeasure σ]

theorem matched_mix_continuous (H : ComponentMatching μ σ L n a b)
    (O : RealObstacle μ σ ℓ) (hs : boundedSupport σ M) (i : Fin n) :
    Continuous (mix (σ.restrict (Icc (a i) (b i))) Real.log) :=
  letI := O.diffuse
  continuous_mix_log_restrict hs O.finite (matched_log_eq H O hs i)

theorem matched_restriction_continuous (H : ComponentMatching μ σ L n a b)
    (O : RealObstacle μ σ ℓ) (hs : boundedSupport σ M) (i : Fin n) :
    Continuous (fun x => ∫ t in Icc (a i) (b i), Real.log (x-t) ∂σ) :=
  (matched_mix_continuous H O hs i).congr (mix_log_reverse _)

#print axioms continuous_mix_log_restrict
#print axioms matched_restriction_continuous

end
end CoveringObstacle.Exact
