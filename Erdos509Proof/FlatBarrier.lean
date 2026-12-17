module

public import Erdos509Proof.RealObstacle

@[expose] public section


/-!
A barrier built from a single uniform law. Its height potential is uniformly
high for a sufficiently long interval. Its mean agrees with the source and its
hinges dominate those of the source. No smooth cutoff estimates are needed.
-/
namespace CoveringObstacle.Exact
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {m R M x : ℝ}

def flatLaw (m R : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*R))⁻¹ • volume.restrict (Ioc (m-R) (m+R))

lemma flat_prob (m : ℝ) (hr : 0 < R) : IsProbabilityMeasure (flatLaw m R) := by
  constructor
  simp only [flatLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, show m+R-(m-R) = 2*R by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top

lemma flat_support (hm : |m| ≤ M) (R : ℝ) : boundedSupport (flatLaw m R) (M+R) := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (m-R) (m+R)), |t| ≤ M+R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_le.mpr ⟨by linarith only [ht.1, (abs_le.mp hm).1],
      by linarith only [ht.2, (abs_le.mp hm).2]⟩
  exact ae_iff.mpr (by rw [flatLaw, smul_apply, ae_iff.mp h, smul_zero])

lemma flat_integral (m : ℝ) (hr : 0 < R) (g : ℝ → ℝ) :
    (∫ t, g t ∂flatLaw m R) = (∫ t in Ioc (m-R) (m+R), g t) / (2*R) := by
  rw [flatLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (by positivity), smul_eq_mul, div_eq_inv_mul]

lemma flat_moment (m : ℝ) (hr : 0 < R) : (∫ t, t ∂flatLaw m R) = m := by
  rw [flat_integral m hr, ← intervalIntegral.integral_of_le (by linarith : m-R ≤ m+R),
    integral_id]
  field_simp
  ring

lemma intLog_from_left {a b t : ℝ} (hab : a < b) (hat : a ≠ t) :
    (b-a) * (Real.log (t-a) - 2) ≤ intLog a b 0 t := by
  have h := rightLog_lower (sub_pos.mpr hab) hat
  rw [rightLog, add_sub_cancel, le_div_iff₀ (sub_pos.mpr hab)] at h
  exact (mul_comm ..).trans_le h

lemma intLog_reflect (a b t : ℝ) : intLog (-b) (-a) 0 (-t) = intLog a b 0 t := by
  rw [intLog_eq, intLog_eq, show -a - -t = -(a-t) by ring,
    show -b - -t = -(b-t) by ring, height_neg_left, height_neg_left, neg_sub_neg]

lemma intLog_flat_lower (m t : ℝ) (hr : 0 < R) :
    2*R * (Real.log R - 2) ≤ intLog (m-R) (m+R) 0 t := by
  have aux (u v : ℝ) (hu : u ≤ v) : 2*R * (Real.log R - 2) ≤ intLog (u-R) (u+R) 0 v := by
    have hv : R ≤ v-(u-R) := by linarith
    have hk := intLog_from_left (by linarith : u-R < u+R) (by linarith : u-R ≠ v)
    rw [show u+R-(u-R) = 2*R by ring] at hk
    exact (mul_le_mul_of_nonneg_left (sub_le_sub (Real.log_le_log hr hv) le_rfl)
      (by positivity : (0:ℝ) ≤ 2*R)).trans hk
  rcases le_total m t with h|h
  · exact aux m t h
  · rw [← intLog_reflect, show -(m+R) = -m-R by ring, show -(m-R) = -m+R by ring]
    exact aux _ _ (neg_le_neg h)

lemma height_neg_right (r d : ℝ) : height r (-d) = height r d := by
  simp only [height, logAt, neg_sq]

lemma flat_height (m x : ℝ) (hr : 0 < R) (δ : ℝ≥0) :
    (δ : ℝ) * (Real.log R - 2) ≤ mix (flatLaw m R) (height δ) x := by
  have hh := (intHeight_error (by linarith : m-R ≤ m+R) δ.coe_nonneg x).1
  have he (t : ℝ) : height δ (t-x) = height δ (x-t) :=
    (congrArg (height δ) (neg_sub x t).symm).trans (height_neg_right ..)
  rw [mix, flat_integral m hr, le_div_iff₀ (by positivity : (0:ℝ) < 2*R)]
  simp_rw [he]
  linarith only [hh, mul_le_mul_of_nonneg_left (intLog_flat_lower m x hr) δ.coe_nonneg]

lemma flat_hinge (m x : ℝ) (hr : 0 < R) :
    (m-x)/2 + R/4 ≤ mix (flatLaw m R) hinge x := by
  have hc := hinge_continuous.comp (continuous_id'.sub (continuous_const (y := x)))
  have he : (∫ t in Ioc m (m+R), t-x) ≤ ∫ t in Ioc m (m+R), hinge (t-x) :=
    integral_mono (continuous_id'.sub continuous_const).integrableOn_Ioc
      hc.integrableOn_Ioc (fun _ => le_max_left _ _)
  have hh : (∫ t in Ioc m (m+R), hinge (t-x)) ≤
      ∫ t in Ioc (m-R) (m+R), hinge (t-x) :=
    integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc (sub_le_self m hr.le)
      le_rfl) le_rfl) (Eventually.of_forall (fun _ => le_max_right _ _)) hc.integrableOn_Ioc
  rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right hr.le),
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable ..)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul] at he
  rw [mix, flat_integral m hr, le_div_iff₀ (by positivity : (0:ℝ) < 2*R)]
  linarith only [he, hh]

#print axioms flat_hinge
#print axioms flat_height
end
end CoveringObstacle.Exact
