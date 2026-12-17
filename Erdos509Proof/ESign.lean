module

public import Erdos509Proof.ColProfiles

@[expose] public section


/-! The two cutoffs preserve the required sign of g Δg upon composition
with harmonic physical potentials. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Cut

variable {η m ρ : ℝ} (k : Cut η) {F w : Scalar} {z : Point}

private theorem convex_lap {u : Scalar} (hu : ContDiffAt ℝ ∞ u z)
    (hl : lap u z = 0) : 0 ≤ lap (fun a => k.ψ (u a)) z := by
  rw [lap_scalar k.smooth hu,hl,mul_zero,add_zero]
  exact mul_nonneg (k.convex _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem low_sign (hρ : 0 < ρ) (hF : ContDiffAt ℝ ∞ F (chartPt w z))
    (hw : ContDiffAt ℝ ∞ w z) (hg : lap (composed F w) z = 0) :
    0 ≤ composed (k.lowMap ρ F) w z * lap (composed (k.lowMap ρ F) w) z := by
  have hs := smoothAt_composed hF hw
  have h : ContDiffAt ℝ ∞ (fun v => k.ψ (composed F w v)) z := k.smooth.contDiffAt.comp z hs
  refine mul_nonneg (mul_nonneg hρ.le (k.nonneg _)) ?_
  change 0 ≤ lap (fun v => ρ*k.ψ (composed F w v)) z
  rw [lap_const_mul ρ h]
  exact mul_nonneg hρ.le (k.convex_lap hs hg)

private lemma affine_lap {c : ℝ} (hw : ContDiffAt ℝ ∞ w z) (hl : lap w z = 0) :
    lap (composed (affine m c) w) z = 0 := by
  have he : composed (affine m c) w = fun v => m⁻¹*w v + c := by
    funext v
    simp only [composed, affine, div_eq_mul_inv, mul_comm]
  rw [he,lap_add (contDiffAt_const.mul hw) contDiffAt_const, lap_const_mul _ hw,
    lap_const,hl,mul_zero,add_zero]

theorem high_sign (hρ : 0 < ρ) (hF : ContDiffAt ℝ ∞ F (chartPt w z))
    (hw : ContDiffAt ℝ ∞ w z) (hg : lap (composed F w) z = 0) (hl : lap w z = 0)
    (hd : k.d ≤ F (chartPt w z)) :
    0 ≤ composed (k.highMap m ρ F) w z * lap (composed (k.highMap m ρ F) w) z := by
  have hs := smoothAt_composed hF hw
  have hu : ContDiffAt ℝ ∞ (composed (k.ramp ρ F) w) z :=
    contDiffAt_const.mul (hs.sub contDiffAt_const)
  have hu' : lap (composed (k.ramp ρ F) w) z = 0 := by
    change lap (fun v => ρ*(composed F w v-k.d)) z = 0
    rw [lap_const_mul _ (hs.sub contDiffAt_const),
      lap_sub hs contDiffAt_const, lap_const,hg, sub_zero,mul_zero]
  have ha : ContDiffAt ℝ ∞ (composed (affine m (Real.log 2 - η)) w) z :=
    (hw.div_const m).add contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (composed (k.gap m ρ F) w) z := ha.sub hu
  have hv' : lap (composed (k.gap m ρ F) w) z = 0 :=
    (lap_sub ha hu).trans (by rw [affine_lap hw hl, hu',sub_zero])
  have hp : ContDiffAt ℝ ∞ (fun v => k.ψ (composed (k.gap m ρ F) w v)) z :=
    k.smooth.contDiffAt.comp z hv
  refine mul_nonneg (add_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hd)) (k.nonneg _)) ?_
  change 0 ≤ lap (fun v => composed (k.ramp ρ F) w v + k.ψ (composed (k.gap m ρ F) w v)) z
  rw [lap_add hu hp, hu', zero_add]
  exact k.convex_lap hv hv'

#print axioms low_sign
#print axioms high_sign
end LocalComparison.Smooth.Cut
end
