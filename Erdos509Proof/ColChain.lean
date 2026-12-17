module

public import Erdos509Proof.ColScalar
public import Erdos509Proof.ColMixed
public import Erdos509Proof.AuditComposite

@[expose] public section


/-!
Second derivatives of the active chart after inserting a scalar field.
The horizontal coordinate is left unchanged.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth

def chartPt (w : Scalar) (z : Point) : Point := (z.1,w z)

variable {F w : Scalar} {z : Point}

lemma chartPt_cont (hw : ContinuousAt w z) : ContinuousAt (chartPt w) z :=
  continuousAt_fst.prodMk hw

lemma Dx_composed_near (hF : ContDiffAt ℝ ∞ F (chartPt w z)) (hw : ContDiffAt ℝ ∞ w z) :
    Dx (composed F w) =ᶠ[𝓝 z] (fun a =>
      composed (Dx F) w a + composed (Dy F) w a * Dx w a) :=
  have ha := (chartPt_cont hw.continuousAt).tendsto.eventually (diff_near hF)
  (ha.and (diff_near hw)).mono (fun _ h => Dx_composed h.1 h.2)

lemma Dy_composed_near (hF : ContDiffAt ℝ ∞ F (chartPt w z)) (hw : ContDiffAt ℝ ∞ w z) :
    Dy (composed F w) =ᶠ[𝓝 z] (fun a => composed (Dy F) w a * Dy w a) :=
  have ha := (chartPt_cont hw.continuousAt).tendsto.eventually (diff_near hF)
  (ha.and (diff_near hw)).mono (fun _ h => Dy_composed h.1 h.2)


lemma Dxx_composed (hF : ContDiffAt ℝ ∞ F (chartPt w z)) (hw : ContDiffAt ℝ ∞ w z) :
    Dx (Dx (composed F w)) z =
      Dx (Dx F) (chartPt w z) + 2 * Dy (Dx F) (chartPt w z) * Dx w z +
      Dy (Dy F) (chartPt w z) * Dx w z ^ 2 + Dy F (chartPt w z) * Dx (Dx w) z :=
  have h1 := smoothAt_Dx hF
  have h2 := smoothAt_Dy hF
  have hx := diff_of_smooth (smoothAt_composed h1 hw)
  have hy := diff_of_smooth (smoothAt_composed h2 hw)
  have hwx := diff_of_smooth (smoothAt_Dx hw)
  have he := (Dx_congr (Dx_composed_near hF hw)).trans (Dx_add hx (hy.mul hwx))
  have h3 := Dx_composed (diff_of_smooth h1) (diff_of_smooth hw)
  have h4 := Dx_composed (diff_of_smooth h2) (diff_of_smooth hw)
  have hm := Dx_mul hy hwx
  he.trans (by rw [hm, h3, h4, chartPt, composed, mixed_comm (z := (z.1,w z)) hF]
               ring)


lemma Dxy_composed (hF : ContDiffAt ℝ ∞ F (chartPt w z)) (hw : ContDiffAt ℝ ∞ w z) :
    Dy (Dx (composed F w)) z =
      Dy (Dx F) (chartPt w z) * Dy w z +
      Dy (Dy F) (chartPt w z) * Dy w z * Dx w z + Dy F (chartPt w z) * Dy (Dx w) z :=
  have h1 := smoothAt_Dx hF
  have h2 := smoothAt_Dy hF
  have hx := diff_of_smooth (smoothAt_composed h1 hw)
  have hy := diff_of_smooth (smoothAt_composed h2 hw)
  have hwx := diff_of_smooth (smoothAt_Dx hw)
  have he := (Dy_congr (Dx_composed_near hF hw)).trans (Dy_add hx (hy.mul hwx))
  have h3 := Dy_composed (diff_of_smooth h1) (diff_of_smooth hw)
  have h4 := Dy_composed (diff_of_smooth h2) (diff_of_smooth hw)
  have hm := Dy_mul hy hwx
  he.trans (by rw [hm, h3, h4, chartPt, composed, add_assoc])

lemma Dyy_composed (hF : ContDiffAt ℝ ∞ F (chartPt w z)) (hw : ContDiffAt ℝ ∞ w z) :
    Dy (Dy (composed F w)) z =
      Dy (Dy F) (chartPt w z) * Dy w z ^ 2 + Dy F (chartPt w z) * Dy (Dy w) z :=
  have h2 := smoothAt_Dy hF
  have hy := diff_of_smooth (smoothAt_composed h2 hw)
  have hwy := diff_of_smooth (smoothAt_Dy hw)
  have he := (Dy_congr (Dy_composed_near hF hw)).trans (Dy_mul hy hwy)
  have h4 := Dy_composed (diff_of_smooth h2) (diff_of_smooth hw)
  he.trans (by rw [h4, chartPt, composed, mul_assoc, sq])


theorem lap_composed (hF : ContDiffAt ℝ ∞ F (chartPt w z)) (hw : ContDiffAt ℝ ∞ w z) :
    lap (composed F w) z =
      Dx (Dx F) (chartPt w z) + 2 * Dy (Dx F) (chartPt w z) * Dx w z +
      Dy (Dy F) (chartPt w z) * density w z + Dy F (chartPt w z) * lap w z :=
  have he (X K Y H u v a b : ℝ) :
      (X+2*K*u+Y*u^2+H*a) + (Y*v^2+H*b) = X+2*K*u+Y*(u^2+v^2)+H*(a+b) :=
    by ring
  (congrArg₂ (· + ·) (Dxx_composed hF hw) (Dyy_composed hF hw)).trans
    (he _ _ _ _ _ _ _ _)

lemma det_trace {X K Y a b : ℝ} (h : X + 2*K*a + Y*(a^2+b^2) = 0) :
    0 ≤ K^2-X*Y :=
  have he : (K+a*Y)^2 + (b*Y)^2 = K^2-X*Y := by linear_combination Y * h
  (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_eq he

theorem determinant_of_harmonic (hF : ContDiffAt ℝ ∞ F (chartPt w z))
    (hw : ContDiffAt ℝ ∞ w z) (hg : lap (composed F w) z = 0)
    (h : lap w z = 0) : 0 ≤ negDet F (chartPt w z) :=
  have ht := (lap_composed hF hw).symm.trans hg
  have hx : Dx (Dx F) (chartPt w z) + 2 * Dy (Dx F) (chartPt w z) * Dx w z +
      Dy (Dy F) (chartPt w z) * density w z = 0 :=
    by simpa only [h, mul_zero, add_zero] using ht
  det_trace (a := Dx w z) (b := Dy w z) hx

lemma det_congr {G : Scalar} (h : F =ᶠ[𝓝 z] G) : negDet F z = negDet G z :=
  have hx : Dx F =ᶠ[𝓝 z] Dx G := h.eventuallyEq_nhds.mono (fun _ ha => Dx_congr ha)
  have hy : Dy F =ᶠ[𝓝 z] Dy G := h.eventuallyEq_nhds.mono (fun _ ha => Dy_congr ha)
  congrArg₂ (· - ·) (congrArg (· ^ 2) (Dy_congr hx))
    (congrArg₂ (· * ·) (Dx_congr hx) (Dy_congr hy))

lemma det_constant (c : ℝ) (z : Point) : negDet (fun _ => c) z = 0 :=
  by simp [negDet, Dx, Dy]

#print axioms determinant_of_harmonic
#print axioms Dxx_composed
#print axioms Dxy_composed
#print axioms Dyy_composed

end LocalComparison.Smooth

end

