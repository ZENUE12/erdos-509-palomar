module

public import Erdos509Proof.AuditSegment

@[expose] public section


/-! Radius r/2 fits both the planar and the projected estimates inside the 2r margin.
The real diagonal is removed only after proving its measure is zero. -/
namespace Erdos509
open Set MeasureTheory Filter CoveringObstacle.Exact
open scoped NNReal ENNReal
noncomputable section

variable {r R D d : ℝ} {w x z : ℂ}

theorem flatLaw_ae_ne_mem (m R c : ℝ) :
    ∀ᵐ t ∂flatLaw m R, t ≠ c ∧ |t-m| ≤ R :=
  letI : NullSingletonClass (flatLaw m R) := flatLaw_diffuse m R
  let h : ∀ᵐ t ∂flatLaw m R, t ≠ c := by simp [ae_iff]
  h.and (flatLaw_ae_mem m R)

theorem lineAt_dist_add_half {t : ℝ}
    (hw : ‖w-x‖ ≤ r) (ht : |t-z.re| ≤ r/2) :
    ‖w - lineAt z t‖ + r/2 ≤ ‖x-z‖ + 2*r :=
  let h₁ : ‖w - lineAt z t‖ ≤ ‖w-x‖ + ‖x - lineAt z t‖ :=
    by simpa only [dist_eq_norm] using dist_triangle w x (lineAt z t)
  let h₂ : ‖x - lineAt z t‖ ≤ ‖x-z‖ + ‖z - lineAt z t‖ :=
    by simpa only [dist_eq_norm] using dist_triangle x z (lineAt z t)
  let h₃ : ‖z - lineAt z t‖ = |t-z.re| :=
    (norm_sub_rev _ _).trans (norm_lineAt_sub z t)
  by linarith only [h₁, h₂, h₃, hw, ht]

theorem logAt_le_of_abs_add_le {y : ℝ} (hd : d ≠ 0) (h : |d| + |y| ≤ D) :
    logAt d y ≤ Real.log D :=
  let u : ℂ := ⟨d,y⟩
  let he : Real.log ‖u‖ = logAt d y :=
    (congrArg Real.log (Complex.norm_def u)).trans <|
      (Real.log_sqrt (Complex.normSq_nonneg u)).trans <|
        congrArg (fun v => Real.log v / 2) <|
          (Complex.normSq_apply u).trans (show d*d + y*y = d^2+y^2 from by ring)
  he.symm.le.trans <| Real.log_le_log
    ((abs_pos.mpr hd).trans_le (Complex.abs_re_le_norm u))
    ((Complex.norm_le_abs_re_add_abs_im u).trans h)

theorem height_le_log_of_add_le (hd : d ≠ 0) (hr : 0 ≤ R) (h : |d| + R ≤ D) :
    height R d ≤ R * Real.log D :=
  let h₁ (y : ℝ) (hy : y ∈ Icc 0 R) : logAt d y ≤ Real.log D :=
    logAt_le_of_abs_add_le hd <|
      (add_le_add_right ((abs_of_nonneg hy.1).le.trans hy.2) _).trans h
  let h₂ := intervalIntegral.integral_mono_on hr (logAt_int d 0 R)
    intervalIntegrable_const h₁
  h₂.trans_eq <| by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem raw_segmentLaw_le (z : ℂ) (hr : 0 < r) (hw : ‖w-x‖ ≤ r) :
    raw (segmentLaw z (r/2)) w ≤ Real.log (‖x-z‖ + 2*r) :=
  letI : IsProbabilityMeasure (flatLaw z.re (r/2)) := flat_prob z.re (half_pos hr)
  let h₁ : Integrable (fun t => Real.log ‖w-lineAt z t‖) (flatLaw z.re (r/2)) :=
    (integrable_map_measure (measurable_log_norm_sub w).aestronglyMeasurable
      (continuous_lineAt z).measurable.aemeasurable).mp (segmentLaw_integrable z w (half_pos hr))
  let h₂ : ∀ᵐ t ∂flatLaw z.re (r/2), Real.log ‖w-lineAt z t‖ ≤ Real.log (‖x-z‖ + 2*r) :=
    (flatLaw_ae_ne_mem z.re (r/2) w.re).mono <| fun t h =>
      let hn : w ≠ lineAt z t := fun e => h.1 (congrArg Complex.re e.symm)
      Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
        ((le_add_of_nonneg_right (half_pos hr).le).trans (lineAt_dist_add_half hw h.2))
  (integral_map (continuous_lineAt z).measurable.aemeasurable
    (measurable_log_norm_sub w).aestronglyMeasurable).trans_le <|
      (integral_mono_ae h₁ (integrable_const _) h₂).trans_eq (by simp)

theorem height_shift_integrable (m c : ℝ) (hr : 0 < R) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    Integrable (fun t => height δ (t-c)) (flatLaw m R) :=
  flatLaw_integrable_of_continuous m hr <|
    (height_continuous hδ).comp' (continuous_id.sub continuous_const)

theorem mix_flatLaw_height_le (z : ℂ) (hr : 0 < r) (hw : ‖w-x‖ ≤ r) :
    mix (flatLaw z.re (r/2)) (height (r/2)) w.re ≤ r/2 * Real.log (‖x-z‖ + 2*r) :=
  letI : IsProbabilityMeasure (flatLaw z.re (r/2)) := flat_prob z.re (half_pos hr)
  let δ : ℝ≥0 := ⟨r/2, (half_pos hr).le⟩
  let hδ : δ ≠ 0 := NNReal.coe_ne_zero.mp (half_pos hr).ne'
  let h : ∀ᵐ t ∂flatLaw z.re (r/2), height (r/2) (t-w.re) ≤ r/2 * Real.log (‖x-z‖ + 2*r) :=
    (flatLaw_ae_ne_mem z.re (r/2) w.re).mono <| fun t ht =>
      let he : |t-w.re| ≤ ‖w - lineAt z t‖ :=
        (abs_sub_comm t w.re).le.trans (Complex.abs_re_le_norm (w - lineAt z t))
      height_le_log_of_add_le (sub_ne_zero.mpr ht.1) (half_pos hr).le
        ((add_le_add_left he _).trans (lineAt_dist_add_half hw ht.2))
  (integral_mono_ae (height_shift_integrable z.re w.re (half_pos hr) hδ)
    (integrable_const _) h).trans_eq (by simp)

#print axioms raw_segmentLaw_le
#print axioms mix_flatLaw_height_le
#print axioms lineAt_dist_add_half
#print axioms height_le_log_of_add_le
#print axioms flatLaw_ae_ne_mem
end
end Erdos509
