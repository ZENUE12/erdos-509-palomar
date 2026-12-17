module

public import Erdos509Proof.ColDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-!
Jointly smooth kernels on an open plane region and a compact parameter set.
The sources need only be measurable maps into the compact parameter set.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {U : Set Point} {K : Set T} {f : T → Scalar} {z : Point} {t : T}

def Family (U : Set Point) (K : Set T) (f : T → Scalar) : Prop :=
  ContDiffOn ℝ ∞ (fun p : Point × T => f p.2 p.1) (U ×ˢ K)

namespace Family

lemma joint (h : Family U K f) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun z t => f t z)) (U ×ˢ K) := h

lemma slice (h : Family U K f) (ht : t ∈ K) :
    ContDiffOn ℝ ∞ (f t) U :=
  h.joint.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hz => ⟨hz,ht⟩)

lemma diff (h : Family U K f) (hu : IsOpen U) (hz : z ∈ U) (ht : t ∈ K) :
    DifferentiableAt ℝ (f t) z :=
  ((h.slice ht).contDiffAt (hu.mem_nhds hz)).differentiableAt (by simp)

lemma joint_derivative (h : Family U K f) (hu : IsOpen U) :
    ContDiffOn ℝ ∞ (fun q : Point × T => fderiv ℝ (f q.2) q.1) (U ×ˢ K) :=
  ContDiffOn.fderiv_left (f := fun z t => f t z) hu
    (h.joint.of_le (by simp))


lemma partial_x (h : Family U K f) (hu : IsOpen U) :
    Family U K (fun t => Dx (f t)) :=
  ((h.joint_derivative hu).clm_apply (contDiffOn_const (c := ((1,0) : Point)))).congr
    (fun _ hz => Dx_eq (h.diff hu hz.1 hz.2))

lemma partial_y (h : Family U K f) (hu : IsOpen U) :
    Family U K (fun t => Dy (f t)) :=
  ((h.joint_derivative hu).clm_apply (contDiffOn_const (c := ((0,1) : Point)))).congr
    (fun _ hz => Dy_eq (h.diff hu hz.1 hz.2))

variable [MeasurableSpace T] [OpensMeasurableSpace T]
    {ρ : Measure T}

lemma smooth_setIntegral (h : Family U K f) (hu : IsOpen U)
    (hk : IsCompact K) (hρ : ρ K ≠ ⊤) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (fun w => ∫ t in K, f t w ∂ρ) z :=
  (h.joint.parametric_integral (n := ⊤) hu hk (Subset.refl K) hρ).contDiffAt
    (hu.mem_nhds hz)

lemma deriv_setIntegral (h : Family U K f) (hu : IsOpen U)
    (hk : IsCompact K) (hρ : ρ K ≠ ⊤) (hz : z ∈ U) :
    HasFDerivAt (fun w => ∫ t in K, f t w ∂ρ)
      (∫ t in K, fderiv ℝ (f t) z ∂ρ) z :=
  hasFDerivAt_integral_of_contDiffOn (f := fun w t => f t w)
    (hu.mem_nhds hz) hk hρ (Subset.refl K) (h.joint.of_le (by simp))


lemma int_set (h : Family U K f) (hk : IsCompact K) (hρ : ρ K ≠ ⊤) (hz : z ∈ U) :
    IntegrableOn (fun t => f t z) K ρ :=
  (h.joint.continuousOn.uncurry_left z hz).integrableOn_of_subset_isCompact
    hk hk.measurableSet (Subset.refl K) hρ

lemma int_deriv_set (h : Family U K f) (hu : IsOpen U)
    (hk : IsCompact K) (hρ : ρ K ≠ ⊤) (hz : z ∈ U) :
    IntegrableOn (fun t => fderiv ℝ (f t) z) K ρ :=
  have hc : ContinuousOn (Function.uncurry (fun w t => fderiv ℝ (f t) w)) (U ×ˢ K) :=
    (h.joint_derivative hu).continuousOn
  (hc.uncurry_left z hz).integrableOn_of_subset_isCompact
    hk hk.measurableSet (Subset.refl K) hρ

lemma Dx_setIntegral (h : Family U K f) (hu : IsOpen U)
    (hk : IsCompact K) (hρ : ρ K ≠ ⊤) (hz : z ∈ U) :
    Dx (fun w => ∫ t in K, f t w ∂ρ) z = ∫ t in K, Dx (f t) z ∂ρ :=
  have hd := h.deriv_setIntegral hu hk hρ hz
  ((Dx_eq hd.differentiableAt).trans (congrArg (fun L : Point →L[ℝ] ℝ => L (1,0))
    hd.fderiv)).trans ((ContinuousLinearMap.integral_apply (h.int_deriv_set hu hk hρ hz) (1,0)).trans
      (setIntegral_congr_fun hk.measurableSet (fun _ ht => (Dx_eq (h.diff hu hz ht)).symm)))

lemma Dy_setIntegral (h : Family U K f) (hu : IsOpen U)
    (hk : IsCompact K) (hρ : ρ K ≠ ⊤) (hz : z ∈ U) :
    Dy (fun w => ∫ t in K, f t w ∂ρ) z = ∫ t in K, Dy (f t) z ∂ρ :=
  have hd := h.deriv_setIntegral hu hk hρ hz
  ((Dy_eq hd.differentiableAt).trans (congrArg (fun L : Point →L[ℝ] ℝ => L (0,1))
    hd.fderiv)).trans ((ContinuousLinearMap.integral_apply (h.int_deriv_set hu hk hρ hz) (0,1)).trans
      (setIntegral_congr_fun hk.measurableSet (fun _ ht => (Dy_eq (h.diff hu hz ht)).symm)))


variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {X : α → T}

lemma mapped_integrable (h : Family U K f) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    Integrable (fun t => f t z) (μ.map X) :=
  have ha : ∀ᵐ t ∂μ.map X, t ∈ K :=
    (ae_map_iff hm.aemeasurable hk.measurableSet).mpr hx
  have hr := Measure.restrict_eq_self_of_ae_mem ha
  hr ▸ h.int_set hk (measure_ne_top (μ.map X) K) hz

lemma mapped (h : Family U K f) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    (∫ t in K, f t z ∂μ.map X) = ∫ a, f (X a) z ∂μ :=
  have ha : ∀ᵐ t ∂μ.map X, t ∈ K :=
    (ae_map_iff hm.aemeasurable hk.measurableSet).mpr hx
  have hr := Measure.restrict_eq_self_of_ae_mem ha
  (congrArg (fun ρ => ∫ t, f t z ∂ρ) hr).trans
    (integral_map hm.aemeasurable (h.mapped_integrable hk hm hx hz).1)

lemma integrable (h : Family U K f) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    Integrable (fun a => f (X a) z) μ :=
  (h.mapped_integrable hk hm hx hz).comp_measurable hm

lemma mapped_near (h : Family U K f) (hu : IsOpen U) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    (fun w => ∫ a, f (X a) w ∂μ) =ᶠ[𝓝 z] (fun w => ∫ t in K, f t w ∂μ.map X) :=
  (eventually_mem_set.mpr (hu.mem_nhds hz)).mono (fun _ hw => (h.mapped hk hm hx hw).symm)

lemma smooth (h : Family U K f) (hu : IsOpen U) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (fun w => ∫ a, f (X a) w ∂μ) z :=
  (h.smooth_setIntegral hu hk (measure_ne_top (μ.map X) K) hz).congr_of_eventuallyEq
    (h.mapped_near hu hk hm hx hz)


lemma Dx_mix (h : Family U K f) (hu : IsOpen U) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    Dx (fun w => ∫ a, f (X a) w ∂μ) z = ∫ a, Dx (f (X a)) z ∂μ :=
  (Dx_congr (h.mapped_near hu hk hm hx hz)).trans
    ((h.Dx_setIntegral hu hk (measure_ne_top (μ.map X) K) hz).trans
      ((h.partial_x hu).mapped hk hm hx hz))

lemma Dy_mix (h : Family U K f) (hu : IsOpen U) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    Dy (fun w => ∫ a, f (X a) w ∂μ) z = ∫ a, Dy (f (X a)) z ∂μ :=
  (Dy_congr (h.mapped_near hu hk hm hx hz)).trans
    ((h.Dy_setIntegral hu hk (measure_ne_top (μ.map X) K) hz).trans
      ((h.partial_y hu).mapped hk hm hx hz))

theorem lap_mix (h : Family U K f) (hu : IsOpen U) (hk : IsCompact K)
    (hm : Measurable X) (hx : ∀ᵐ a ∂μ, X a ∈ K) (hz : z ∈ U) :
    lap (fun w => ∫ a, f (X a) w ∂μ) z = ∫ a, lap (f (X a)) z ∂μ :=
  have he := eventually_mem_set.mpr (hu.mem_nhds hz)
  have hX : Dx (fun w => ∫ a, f (X a) w ∂μ) =ᶠ[𝓝 z]
      (fun w => ∫ a, Dx (f (X a)) w ∂μ) :=
    he.mono (fun _ hw => h.Dx_mix hu hk hm hx hw)
  have hY : Dy (fun w => ∫ a, f (X a) w ∂μ) =ᶠ[𝓝 z]
      (fun w => ∫ a, Dy (f (X a)) w ∂μ) :=
    he.mono (fun _ hw => h.Dy_mix hu hk hm hx hw)
  have hx2 := (Dx_congr hX).trans ((h.partial_x hu).Dx_mix hu hk hm hx hz)
  have hy2 := (Dy_congr hY).trans ((h.partial_y hu).Dy_mix hu hk hm hx hz)
  (congrArg₂ (· + ·) hx2 hy2).trans (integral_add
    (((h.partial_x hu).partial_x hu).integrable hk hm hx hz)
    (((h.partial_y hu).partial_y hu).integrable hk hm hx hz)).symm

#print axioms smooth
#print axioms Dx_mix
#print axioms lap_mix

end Family
end LocalComparison.Smooth

end

