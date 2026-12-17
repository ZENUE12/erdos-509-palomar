module

public import Erdos509Proof.FlatBarrier

@[expose] public section


/-! Existence with no externally supplied barrier, for every compactly supported law. -/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m R M x : ℝ}

lemma moment_bound (hm : boundedSupport μ M) : |∫ t, t ∂μ| ≤ M := by
  have hg := integral_mono_ae (bounded_integral hm continuous_id'.abs) (integrable_const M) hm
  rw [integral_const, probReal_univ, one_smul] at hg
  exact abs_integral_le_integral_abs.trans hg

lemma hinge_support_upper (hm : boundedSupport μ M) (hx : -M ≤ x) :
    mix μ hinge x ≤ 2*M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (moment_bound hm)
  have ha : ∀ᵐ t ∂μ, hinge (t-x) ≤ 2*M := hm.mono fun t ht =>
    max_le (by linarith only [(abs_le.mp ht).2, hx]) (by positivity)
  have he := integral_mono_ae (mix_int hm hinge_continuous x) (integrable_const _) ha
  rwa [integral_const, probReal_univ, one_smul] at he

lemma hinge_above_mean (hm : boundedSupport μ M) (x : ℝ) :
    (∫ t, t ∂μ) - x ≤ mix μ hinge x := by
  have hi := bounded_integral hm continuous_id'
  have h := integral_mono (hi.sub (integrable_const x)) (mix_int hm hinge_continuous x)
    (fun t => le_max_left _ _)
  simpa only [Pi.sub_apply, integral_sub hi (integrable_const x), integral_const,
    probReal_univ, one_smul, mix] using h

lemma flat_order (hm : boundedSupport μ M) (he : m = ∫ t, t ∂μ)
    (hr : 0 < R) (hrm : 12*M ≤ R) (x : ℝ) :
    mix μ hinge x ≤ mix (flatLaw m R) hinge x := by
  have ht : |m| ≤ M := he.symm ▸ moment_bound hm
  let hprob := flat_prob m hr
  rcases le_total x (-M) with h|h
  · rw [hinge_left hm h, ← he]
    simpa only [flat_moment m hr] using hinge_above_mean (flat_support ht R) x
  rcases le_total M x with hx|hx
  · rw [hinge_right hm hx]
    exact integral_nonneg (fun _ => le_max_right _ _)
  exact (hinge_support_upper hm h).trans ((show 2*M ≤ (m-x)/2 + R/4 by
    linarith only [hrm, hx, (abs_le.mp ht).1]).trans (flat_hinge m x hr))

lemma flat_upper (hm : boundedSupport μ M) (he : m = ∫ t, t ∂μ)
    (hr : 0 < R) {l : ℝ} (hl : Real.exp (l+2) ≤ R)
    (δ : ℝ≥0) (hd : δ ≠ 0) (x : ℝ) :
    forcing δ μ l x ≤ L δ (mix (flatLaw m R) hinge - mix μ hinge) x := by
  have ht : |m| ≤ M := he.symm ▸ moment_bound hm
  let hprob := flat_prob m hr
  have hμ := supported_mono hm (le_add_of_nonneg_right hr.le)
  have hσ := flat_support ht R
  have hk := compact_excess hμ hσ ((flat_moment m hr).trans he)
  have hp := recovered_potential hd hμ hσ hk x
  have hg := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at hg
  rw [forcing, div_le_iff₀ Real.pi_pos]
  linarith only [hp, flat_height m x hr δ, mul_le_mul_of_nonneg_left hg δ.coe_nonneg]

/-- The support bound is explicit. No input upper barrier, regularity of the
source potential, or assumption that the source is diffuse is needed. -/
theorem exists_real_obstacle (hm : boundedSupport μ M) (l : ℝ) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      boundedSupport ρ (M + max (12*M) (Real.exp (l+2)) + 1) ∧ RealObstacle μ ρ l := by
  let R := max (12*M) (Real.exp (l+2))
  let m := ∫ t, t ∂μ
  have hR : 0 < R := (Real.exp_pos _).trans_le (le_max_right ..)
  have ht := moment_bound hm
  have hμ := supported_mono hm (le_add_of_nonneg_right hR.le)
  have hσ := flat_support ht R
  let hprob := flat_prob m hR
  refine exists_obstacle_of_upper hμ l (mix (flatLaw m R) hinge - mix μ hinge)
    ((mix_continuous hσ hinge_continuous).sub (mix_continuous hm hinge_continuous))
    (compact_excess hμ hσ (flat_moment m hR))
    (fun x => sub_nonneg.mpr (flat_order hm rfl hR (le_max_left ..) x))
    (flat_upper hm rfl hR (le_max_right ..)) ?_
  intro x hx
  rw [Pi.sub_apply]
  rcases lt_abs.mp hx with hx|hx
  · rw [hinge_right hσ hx.le, hinge_right hμ hx.le, sub_self]
  · have hleft : x ≤ -(M+R) := by linarith
    rw [hinge_left hσ hleft, hinge_left hμ hleft, flat_moment m hR]
    exact sub_self _

#print axioms exists_real_obstacle
end
end CoveringObstacle.Exact
