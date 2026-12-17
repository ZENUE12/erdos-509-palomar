module

public import Erdos509Proof.AuditMixture

@[expose] public section


/-! Uniform horizontal segments and their real projections. -/
namespace Erdos509
open Set Filter MeasureTheory CoveringObstacle.Exact
open scoped NNReal ENNReal
noncomputable section

variable {K : Set ℂ} {z : ℂ} {m R r : ℝ}

def lineAt (z : ℂ) (t : ℝ) : ℂ := ⟨t, z.im⟩

theorem lineAt_eq (z : ℂ) (t : ℝ) : lineAt z t = z + ((t-z.re : ℝ) : ℂ) :=
  Complex.ext (by simp [lineAt]) (by simp [lineAt])

theorem continuous_lineAt (z : ℂ) : Continuous (lineAt z) :=
  (continuous_const.add (Complex.continuous_ofReal.comp
    (continuous_id.sub continuous_const))).congr (fun t => (lineAt_eq z t).symm)

theorem norm_lineAt_sub (z : ℂ) (t : ℝ) : ‖lineAt z t - z‖ = |t - z.re| :=
  by rw [lineAt_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]

theorem flatLaw_diffuse (m R : ℝ) : NullSingletonClass (flatLaw m R) :=
  ⟨fun x => by simp [flatLaw]⟩

theorem flatLaw_ae_mem (m R : ℝ) : ∀ᵐ t ∂flatLaw m R, |t-m| ≤ R :=
  let h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (m-R) (m+R)), |t-m| ≤ R :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht =>
      abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
  Measure.ae_smul_measure h _

theorem flatLaw_integrable {f : ℝ → ℝ} (hr : 0 < R)
    (h : IntegrableOn f (Ioc (m-R) (m+R))) :
    Integrable f (flatLaw m R) :=
  Integrable.smul_measure h (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos two_pos hr)))

theorem flatLaw_integrable_of_continuous {f : ℝ → ℝ} (m : ℝ) (hr : 0 < R)
    (h : Continuous f) : Integrable f (flatLaw m R) :=
  flatLaw_integrable hr h.integrableOn_Ioc

def segmentLaw (z : ℂ) (R : ℝ) : Measure ℂ := (flatLaw z.re R).map (lineAt z)

theorem segmentLaw_prob (z : ℂ) (hr : 0 < R) : IsProbabilityMeasure (segmentLaw z R) :=
  ⟨(Measure.map_apply (continuous_lineAt z).measurable MeasurableSet.univ).trans
    (flat_prob z.re hr).measure_univ⟩

theorem shadow_segmentLaw (z : ℂ) (R : ℝ) :
    shadow (segmentLaw z R) = flatLaw z.re R :=
  (Measure.map_map Complex.measurable_re (continuous_lineAt z).measurable).trans
    Measure.map_id'

theorem segmentLaw_ae (hK : IsCompact K) (hz : z ∈ K) (h : R ≤ r) :
    ∀ᵐ w ∂segmentLaw z R, w ∈ sweep K r :=
  (ae_map_iff (continuous_lineAt z).measurable.aemeasurable
    (isCompact_sweep hK r).measurableSet).mpr <|
    (flatLaw_ae_mem z.re R).mono <| fun t ht =>
      ⟨z, hz, t-z.re, abs_le.mp (ht.trans h), lineAt_eq z t⟩

#print axioms segmentLaw_prob
#print axioms flatLaw_diffuse
#print axioms flatLaw_integrable
#print axioms shadow_segmentLaw
#print axioms segmentLaw_ae
end
end Erdos509
