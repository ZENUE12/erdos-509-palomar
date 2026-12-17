module

public import Erdos509Proof.ColData

@[expose] public section


/-! The rectangular divergence identity in the real coordinates of the trial. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology
open scoped ContDiff
open Sources
noncomputable section

lemma on_box {F : Scalar} (hc : Continuous F) (R : ℝ) :
    IntegrableOn F (box R) plane :=
  hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

def edges (P Q : Scalar) (R : ℝ) : ℝ :=
  (∫ y in Icc (-R) R, P (R,y) - P (-R,y)) +
    ∫ x in Icc (-R) R, Q (x,R) - Q (x,-R)

theorem edges_divergence {P Q Px Qy : Scalar} (hp : Continuous Px) (hq : Continuous Qy)
    (hdp : ∀ x y, HasDerivAt (fun t => P (t,y)) (Px (x,y)) x)
    (hdq : ∀ x y, HasDerivAt (fun t => Q (x,t)) (Qy (x,y)) y)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in box R, Px z + Qy z ∂plane) = edges P Q R := by
  have hi := on_box hp R
  have hj := on_box hq R
  have hR' : -R ≤ R := neg_le_self hR
  have hpx (y : ℝ) : (∫ x in Icc (-R) R, Px (x,y)) = P (R,y) - P (-R,y) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR']
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdp x y)
      ((hp.comp (continuous_id'.prodMk continuous_const)).intervalIntegrable ..)
  have hqy (x : ℝ) : (∫ y in Icc (-R) R, Qy (x,y)) = Q (x,R) - Q (x,-R) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR']
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hdq x y)
      ((hq.comp (continuous_const.prodMk continuous_id')).intervalIntegrable ..)
  rw [integral_add hi hj]
  unfold IntegrableOn box plane at hi hj
  rw [← Measure.prod_restrict] at hi hj
  unfold box plane
  rw [← Measure.prod_restrict, integral_prod_symm _ hi, integral_prod _ hj]
  simp_rw [hpx, hqy, edges]

lemma box_partial_x {P : Scalar} (hP : Differentiable ℝ P) (x y : ℝ) :
    HasDerivAt (fun t => P (t,y)) (fderiv ℝ P (x,y) (1,0)) x :=
  (hP (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

lemma box_partial_y {Q : Scalar} (hQ : Differentiable ℝ Q) (x y : ℝ) :
    HasDerivAt (fun t => Q (x,t)) (fderiv ℝ Q (x,y) (0,1)) y :=
  (hQ (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

lemma box_dx {P : Scalar} (hP : Differentiable ℝ P) :
    Dx P = fun z => fderiv ℝ P z (1,0) :=
  funext fun z => (box_partial_x hP z.1 z.2).deriv

lemma box_dy {P : Scalar} (hP : Differentiable ℝ P) :
    Dy P = fun z => fderiv ℝ P z (0,1) :=
  funext fun z => (box_partial_y hP z.1 z.2).deriv

theorem box_divergence {P Q : Scalar} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in box R, Dx P z + Dy Q z ∂plane) =
    (∫ y in Icc (-R) R, P (R,y) - P (-R,y)) + ∫ x in Icc (-R) R, Q (x,R) - Q (x,-R) := by
  have hp := hP.differentiable one_ne_zero
  have hq := hQ.differentiable one_ne_zero
  rw [box_dx hp, box_dy hq]
  exact edges_divergence ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (box_partial_x hp) (box_partial_y hq) hR

#print axioms box_divergence
end
end LocalComparison.Smooth
