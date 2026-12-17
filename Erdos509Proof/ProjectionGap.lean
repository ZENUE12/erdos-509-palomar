module

public import Erdos509Proof.Alignment
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section


/-!
Subtracting the exterior contributions without comparing the covering costs
of separate components. Convex order acts on the negative logarithm only on
intervals away from the field point.
-/
namespace Erdos509
open Set MeasureTheory Filter Topology CoveringObstacle.Exact
noncomputable section

lemma strip_meas (a b : ℝ) : MeasurableSet (strip a b) :=
  measurableSet_Icc.preimage Complex.continuous_re.measurable

lemma log_away {a b x : ℝ} (hx : x ∉ Icc a b) :
    ContinuousOn (fun t => Real.log (x-t)) (Icc a b) ∧
      ConcaveOn ℝ (Icc a b) (fun t => Real.log (x-t)) := by
  have he : ∀ t ∈ Icc a b, x-t ≠ 0 :=
    fun _ ht => sub_ne_zero.mpr (fun h => hx (h.symm ▸ ht))
  refine ⟨(continuous_const.sub continuous_id').continuousOn.log he, ?_⟩
  have aux {s : Set ℝ} (h : ConcaveOn ℝ s Real.log) (ha : ∀ t ∈ Icc a b, x-t ∈ s) :
      ConcaveOn ℝ (Icc a b) (fun t => Real.log (x-t)) := by
    refine ⟨convex_Icc .., ?_⟩
    intro u hu v hv c d hc hd hcd
    have hf : x - (c • u + d • v) = c • (x-u) + d • (x-v) := by
      simp only [smul_eq_mul]
      linear_combination -x * hcd
    dsimp only
    rw [hf]
    exact h.2 (ha _ hu) (ha _ hv) hc hd hcd
  rcases not_and_or.mp (show ¬ (a ≤ x ∧ x ≤ b) from hx) with h|h
  · exact aux strictConcaveOn_log_Iio.concaveOn
      (fun t ht => sub_neg.mpr ((lt_of_not_ge h).trans_le ht.1))
  · exact aux strictConcaveOn_log_Ioi.concaveOn
      (fun t ht => sub_pos.mpr (ht.2.trans_lt (lt_of_not_ge h)))

lemma map_strip {μ : Measure ℂ} {a b : ℝ} {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ t in Icc a b, g t ∂shadow μ) = ∫ z in strip a b, g z.re ∂μ :=
  setIntegral_map measurableSet_Icc hg.aestronglyMeasurable
    Complex.continuous_re.measurable.aemeasurable

lemma shadow_log_le {μ : Measure ℂ} [IsFiniteMeasure μ] {a b : ℝ} {w : ℂ}
    (hw : w.re ∉ Icc a b) (hi : Integrable (fun z => Real.log ‖w-z‖) μ) :
    (∫ t in Icc a b, Real.log (w.re-t) ∂shadow μ) ≤ raw (μ.restrict (strip a b)) w := by
  have hmeas : Measurable (fun t : ℝ => Real.log (w.re-t)) :=
    (measurable_const.sub measurable_id).log
  have hst : ∀ᵐ z ∂μ.restrict (strip a b), z.re ∈ Icc a b := ae_restrict_mem (strip_meas a b)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (log_away hw).1
  have ht : Integrable (fun z => Real.log (w.re-z.re)) (μ.restrict (strip a b)) :=
    Integrable.of_bound (hmeas.comp Complex.continuous_re.measurable).aestronglyMeasurable
      C (hst.mono (fun z hz => hC _ hz))
  rw [map_strip hmeas]
  refine integral_mono_ae ht hi.integrableOn ?_
  filter_upwards [hst] with z hz
  have hn : w.re - z.re ≠ 0 := sub_ne_zero.mpr (fun h => hw (h.symm ▸ hz))
  rw [← Real.log_abs]
  exact Real.log_le_log (abs_pos.mpr hn) (Complex.abs_re_le_norm (w-z))

variable {μ : Measure ℂ} {σ : Measure ℝ} {K : Set ℂ} {l : ℝ}
  {n : ℕ} {a b : Fin n → ℝ}

namespace Alignment
variable (A : Alignment K l μ σ a b)
include A

lemma projected_log_le [IsProbabilityMeasure μ] (i : Fin n) {w : ℂ}
    (hw : w.re ∉ Icc (a i) (b i)) :
    (∫ t in Icc (a i) (b i), Real.log (w.re-t) ∂σ) ≤
      raw (μ.restrict (strip (a i) (b i))) w := by
  obtain ⟨hc,hk⟩ := log_away hw
  have h := (A.parts.matched i).convex _ hc.neg hk.neg
  simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at h
  exact h.trans (shadow_log_le hw (A.source.finite w))

lemma raw_sum (w : ℂ) :
    raw μ w = ∑ i, raw (μ.restrict (strip (a i) (b i))) w := by
  have hsup : ∀ᵐ z ∂μ, z ∈ ⋃ i, strip (a i) (b i) := by
    filter_upwards [A.source.supp] with z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.parts.inside ⟨z,hz,rfl⟩)
    exact mem_iUnion.mpr ⟨i,Ioo_subset_Icc_self hi⟩
  have hd : Pairwise (fun i j => Disjoint (strip (a i) (b i)) (strip (a j) (b j))) :=
    fun _ _ hij => Disjoint.preimage _ (A.parts.disjoint hij)
  have hs := integral_iUnion_fintype (fun i => strip_meas (a i) (b i)) hd
    (fun _ => (A.source.finite w).integrableOn)
  rw [Measure.restrict_eq_self_of_ae_mem hsup] at hs
  exact hs

lemma real_sum (x : ℝ) :
    (∫ t, Real.log (x-t) ∂σ) = ∑ i, ∫ t in Icc (a i) (b i), Real.log (x-t) ∂σ := by
  have hi : Integrable (fun t => Real.log (x-t)) σ :=
    (A.initial.finite x).congr (Eventually.of_forall (log_flip x))
  have hs := integral_iUnion_fintype (fun i => measurableSet_Icc (a := a i) (b := b i))
    A.parts.disjoint (fun _ => hi.integrableOn)
  rwa [Measure.restrict_eq_self_of_ae_mem A.parts.supported] at hs

theorem gap [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] (i : Fin n)
    {w : ℂ} (hw : w ∈ slab K (a i) (b i)) :
    raw (μ.restrict (strip (a i) (b i))) w <
      ∫ t in Icc (a i) (b i), Real.log (w.re-t) ∂σ := by
  by_contra! hge
  have hlo := A.source.upper w hw.1
  rw [A.raw_sum, ← A.log_real i w.re hw.2, A.real_sum] at hlo
  apply hlo.not_ge
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases h : i = j
  · exact h ▸ hge
  · exact A.projected_log_le j (fun hj => disjoint_left.mp (A.parts.disjoint h) hw.2 hj)
end Alignment

#print axioms Alignment.gap
end
end Erdos509
