module

public import Erdos509Proof.AuditHeight
public import Erdos509Proof.AuditSegmentBasics

@[expose] public section


/-! Pointwise integrability and stripwise continuity, proved for every real pair of endpoints. -/
namespace Erdos509
open Set Filter MeasureTheory CoveringObstacle.Exact
open scoped NNReal ENNReal
noncomputable section

variable {R : ℝ}

theorem log_norm_lineAt (w z : ℂ) (t : ℝ) :
    Real.log ‖w - lineAt z t‖ = logAt (w.im-z.im) (t-w.re) :=
  let e : Complex.normSq (w - lineAt z t) = (w.im-z.im)^2 + (t-w.re)^2 :=
    (Complex.normSq_apply _).trans <|
      show (w.re-t)*(w.re-t) + (w.im-z.im)*(w.im-z.im) = _ from by ring
  (congrArg Real.log (Complex.norm_def _)).trans <|
    (Real.log_sqrt (Complex.normSq_nonneg (w - lineAt z t))).trans
      (congrArg (fun x => Real.log x / 2) e)

theorem measurable_log_norm_sub (w : ℂ) : Measurable (fun v => Real.log ‖w-v‖) :=
  (measurable_const.sub measurable_id).norm.log

theorem intervalIntegrable_logAt_shift (d c a b : ℝ) :
    IntervalIntegrable (fun t => logAt d (t-c)) volume a b :=
  by simpa only [sub_add_cancel] using (logAt_int d (a-c) (b-c)).comp_sub_right c

theorem segmentLaw_integrable (z w : ℂ) (hr : 0 < R) :
    Integrable (fun v => Real.log ‖w-v‖) (segmentLaw z R) :=
  let h : Integrable (fun t => logAt (w.im-z.im) (t-w.re)) (flatLaw z.re R) :=
    flatLaw_integrable hr (intervalIntegrable_logAt_shift _ _ _ _).1
  (integrable_map_measure (measurable_log_norm_sub w).aestronglyMeasurable
    (continuous_lineAt z).measurable.aemeasurable).mpr <|
      h.congr (Eventually.of_forall (fun t => (log_norm_lineAt w z t).symm))

theorem raw_map_lineAt (z w : ℂ) (μ : Measure ℝ) :
    raw (μ.map (lineAt z)) w = ∫ t, logAt (w.im-z.im) (t-w.re) ∂μ :=
  (integral_map (continuous_lineAt z).measurable.aemeasurable
    (measurable_log_norm_sub w).aestronglyMeasurable).trans
    (integral_congr_ae (Eventually.of_forall (log_norm_lineAt w z)))

theorem restrict_segmentLaw (z : ℂ) (R a b : ℝ) :
    (segmentLaw z R).restrict (strip a b) =
      ((flatLaw z.re R).restrict (Icc a b)).map (lineAt z) :=
  Measure.restrict_map (continuous_lineAt z).measurable
    (measurableSet_Icc.preimage Complex.measurable_re)

theorem restrict_flatLaw (m R a b : ℝ) :
    (flatLaw m R).restrict (Icc a b) =
      (ENNReal.ofReal (2*R))⁻¹ • volume.restrict (Ioc (max a (m-R)) (min b (m+R))) :=
  letI : NullSingletonClass (flatLaw m R) := flatLaw_diffuse m R
  let e : (flatLaw m R).restrict (Icc a b) = (flatLaw m R).restrict (Ioc a b) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  e.trans <| by rw [flatLaw, Measure.restrict_smul, Measure.restrict_restrict
    measurableSet_Ioc, Ioc_inter_Ioc]

theorem continuous_Ioc_log_segment (z : ℂ) (a b : ℝ) :
    Continuous (fun w : ℂ => ∫ t in Ioc a b, logAt (w.im-z.im) (t-w.re)) :=
  (le_total a b).elim
    (fun hab =>
      let he : (fun w : ℂ => intLog a b (w.im-z.im) w.re) =
          fun w : ℂ => ∫ t in Ioc a b, logAt (w.im-z.im) (t-w.re) :=
        funext (fun _ => intervalIntegral.integral_of_le hab)
      he ▸ continuous_intLog_line a b z)
    (fun hba => by simpa only [Ioc_eq_empty_of_le hba, setIntegral_empty] using
      (continuous_const (X := ℂ) (y := (0:ℝ))))

theorem raw_segmentLaw_restrict_eq (z : ℂ) (R a b : ℝ) (w : ℂ) :
    raw ((segmentLaw z R).restrict (strip a b)) w =
      ((ENNReal.ofReal (2*R))⁻¹).toReal *
      ∫ t in Ioc (max a (z.re-R)) (min b (z.re+R)), logAt (w.im-z.im) (t-w.re) :=
  by rw [restrict_segmentLaw, raw_map_lineAt, restrict_flatLaw, integral_smul_measure, smul_eq_mul]

theorem continuous_raw_segmentLaw_restrict (z : ℂ) (R a b : ℝ) :
    Continuous (raw ((segmentLaw z R).restrict (strip a b))) :=
  let h := continuous_Ioc_log_segment z (max a (z.re-R)) (min b (z.re+R))
  (continuous_const.mul h).congr (fun w => (raw_segmentLaw_restrict_eq z R a b w).symm)

#print axioms continuous_raw_segmentLaw_restrict
#print axioms segmentLaw_integrable
#print axioms raw_map_lineAt
#print axioms restrict_segmentLaw
#print axioms restrict_flatLaw
end
end Erdos509
