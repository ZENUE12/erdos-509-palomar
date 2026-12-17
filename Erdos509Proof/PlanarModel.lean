module

public import Erdos509Proof.RealModel

@[expose] public section


/-! Actual potential of a centered group. The same real logarithmic shift
occurs for the planar and real integrals because their masses agree. -/
namespace Erdos509
open Set MeasureTheory Filter Topology CoveringObstacle.Exact LocalComparison CenteredExclusion
noncomputable section

lemma kernel_complex (p : Smooth.Point) (z : ℂ) :
    logKernel (p.1-z.re) z.im p.2 = Real.log ‖Smooth.asComplex p - z‖ := by
  rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
  simp only [logKernel, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Smooth.asComplex, sq]

lemma plane_change {a b : ℝ} (hab : a < b) (v : ℝ) (p : Smooth.Point)
    {z : ℂ} (hn : originalZ a b v p ≠ z) :
    logKernel (p.1 - normX a b z.re) (normZ a b v z).im p.2 =
      Real.log ‖originalZ a b v p - z‖ - Real.log ((b-a)/2) := by
  change logKernel (p.1 - (normZ a b v z).re) (normZ a b v z).im p.2 = _
  have h0 : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  rw [kernel_complex, ← norm_originalZ hab v p, norm_sub_normZ hab,
    ← div_eq_inv_mul, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)) h0.ne']

lemma coords_cont : Continuous Smooth.coords := Complex.equivRealProdCLM.continuous

def localSet (K : Set ℂ) (a b v : ℝ) : Set Smooth.Point :=
  (Smooth.coords ∘ normZ a b v) '' slab K a b

lemma compact_localSet {K : Set ℂ} (hK : IsCompact K) (a b v : ℝ) :
    IsCompact (localSet K a b v) :=
  (isCompact_slab hK a b).image (coords_cont.comp (continuous_normZ a b v))

variable {K : Set ℂ} {l : ℝ} {μ : Measure ℂ} {σ : Measure ℝ}
  {n : ℕ} {a b : Fin n → ℝ}

namespace Alignment
variable (A : Alignment K l μ σ a b)
include A

lemma plane_diffuse (w : ℂ) : ∀ᵐ z ∂μ, w ≠ z := by
  let := A.source.diffuse
  have h0 : ∀ᵐ t ∂shadow μ, t ≠ w.re := ae_iff.mpr (by simp)
  have h := ae_of_ae_map Complex.continuous_re.measurable.aemeasurable (μ := μ) h0
  exact h.mono (fun z hz he => hz (congrArg Complex.re he.symm))

variable [IsProbabilityMeasure μ]

lemma u_change (i : Fin n) (v : ℝ) (p : Smooth.Point) :
    (A.pair i v).u p.1 p.2 =
      raw (μ.restrict (strip (a i) (b i))) (originalZ (a i) (b i) v p) -
        σ.real (Icc (a i) (b i)) * Real.log ((b i - a i)/2) := by
  let w := originalZ (a i) (b i) v p
  have hd : ∀ᵐ z ∂μ.restrict (strip (a i) (b i)), w ≠ z :=
    ae_restrict_of_ae (A.plane_diffuse w)
  have he : (A.pair i v).u p.1 p.2 =
      ∫ z in strip (a i) (b i), Real.log ‖w-z‖ - Real.log ((b i - a i)/2) ∂μ :=
    integral_congr_ae (hd.mono (fun z hz => plane_change (A.parts.nondeg i) v p hz))
  have hm : μ.real (strip (a i) (b i)) = σ.real (Icc (a i) (b i)) :=
    congrArg ENNReal.toReal (A.mass_strip i)
  rw [he, integral_sub (A.source.finite w).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul, hm]
  rfl

lemma u_cont (i : Fin n) (v : ℝ) :
    Continuous (fun z : ℝ × ℝ => (A.pair i v).u z.1 z.2) := by
  simp_rw [A.u_change]
  exact ((A.source.cont ..).comp (originalZ_cont ..)).sub continuous_const

lemma vertical_center (i : Fin n) :
    ∃ v : ℝ, (∫ t, (A.pair i v).W t ∂μ.restrict (strip (a i) (b i))) = 0 := by
  let η := μ.restrict (strip (a i) (b i))
  let v := (∫ z, z.im ∂η) / η.real univ
  have hi : Integrable (fun z : ℂ => z.im) η := by
    obtain ⟨C,hC⟩ := A.compact.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
    exact Integrable.of_bound Complex.continuous_im.aestronglyMeasurable C
      ((ae_restrict_of_ae A.source.supp).mono hC)
  refine ⟨v, ?_⟩
  change (∫ z, (z.im-v) / ((b i-a i)/2) ∂η) = 0
  have he : η.real univ * v = ∫ z, z.im ∂η :=
    mul_div_cancel₀ _ (A.mass_pos_real i).ne'
  rw [integral_div, integral_sub hi (integrable_const _), integral_const, smul_eq_mul,
    he, sub_self, zero_div]

theorem planar [IsProbabilityMeasure σ] (i : Fin n) :
    ∃ v : ℝ, (A.pair i v).Planar (localSet K (a i) (b i) v) := by
  obtain ⟨v,hv⟩ := A.vertical_center i
  refine ⟨v, A.mass_pos_real i, hv, compact_localSet A.compact _ _ _, ?_, ?_, A.u_cont i v, ?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (normX_lt (A.parts.nondeg i)).mpr (A.interior i hw)
  · filter_upwards [ae_restrict_of_ae A.source.supp,
      ae_restrict_mem (strip_meas (a i) (b i))] with z hz hz'
    exact ⟨z,⟨hz,hz'⟩,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    simp only [Function.comp_apply]
    rw [A.u_change, A.v_change, original_normZ (A.parts.nondeg i)]
    change raw _ w - _ < (∫ t in Icc (a i) (b i),
      Real.log (originalX (a i) (b i) (normX (a i) (b i) w.re)-t) ∂σ) - _
    rw [original_normX (A.parts.nondeg i)]
    linarith only [A.gap i hw]

end Alignment
#print axioms Alignment.planar
end
end Erdos509
