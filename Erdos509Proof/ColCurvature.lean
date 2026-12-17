module

public import Erdos509Proof.ColHessian

@[expose] public section


/-! Nonnegative signed Hessian determinant for both smooth cutoff profiles. -/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Cut

variable {η m ρ : ℝ} (k : Cut η) {F G : Scalar} {z : Point} {X K Y : ℝ}

lemma ramp_second (h : Second F z X K Y) (ρ : ℝ) :
    Second (k.ramp ρ F) z (ρ*X) (ρ*K) (ρ*Y) :=
  by simpa only [sub_zero] using! (h.sub (Second.constant k.d z)).mul ρ

lemma gap_second (h : Second F z X K Y) (m ρ : ℝ) :
    Second (k.gap m ρ F) z (-(ρ*X)) (-(ρ*K)) (-(ρ*Y)) :=
  by simpa only [zero_sub] using!
    (Second.affine m (Real.log 2 - η) z).sub (k.ramp_second h ρ)

lemma Dx_ramp (h : ContDiffAt ℝ ∞ F z) (ρ : ℝ) :
    Dx (k.ramp ρ F) z = ρ*Dx F z :=
  have h1 : DifferentiableAt ℝ (fun _ : Point => k.d) z := differentiableAt_const _
  have he := Dx_sub (diff_of_smooth h) h1
  (Dx_const_mul ρ ((diff_of_smooth h).sub h1)).trans
    (congrArg (ρ * ·) (he.trans (by simp [Dx])))

lemma Dy_ramp (h : ContDiffAt ℝ ∞ F z) (ρ : ℝ) :
    Dy (k.ramp ρ F) z = ρ*Dy F z :=
  have h1 : DifferentiableAt ℝ (fun _ : Point => k.d) z := differentiableAt_const _
  have he := Dy_sub (diff_of_smooth h) h1
  (Dy_const_mul ρ ((diff_of_smooth h).sub h1)).trans
    (congrArg (ρ * ·) (he.trans (by simp [Dy])))

lemma Dx_gap (h : ContDiffAt ℝ ∞ F z) (m ρ : ℝ) :
    Dx (k.gap m ρ F) z = -(ρ*Dx F z) :=
  have h1 := diff_of_smooth (Second.affine m (Real.log 2 - η) z).smooth
  have h2 := diff_of_smooth (k.ramp_second (Second.self h) ρ).smooth
  (Dx_sub h1 h2).trans (by rw [Second.Dx_affine, k.Dx_ramp h, zero_sub])

lemma Dy_gap (h : ContDiffAt ℝ ∞ F z) (m ρ : ℝ) :
    Dy (k.gap m ρ F) z = 1/m - ρ*Dy F z :=
  have h1 := diff_of_smooth (Second.affine m (Real.log 2 - η) z).smooth
  have h2 := diff_of_smooth (k.ramp_second (Second.self h) ρ).smooth
  (Dy_sub h1 h2).trans (by rw [Second.Dy_affine, k.Dy_ramp h])

lemma lowMap_smooth (ρ : ℝ) (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (k.lowMap ρ F) z :=
  (((Second.self h).scalar k.smooth).mul ρ).smooth

lemma highMap_smooth (m ρ : ℝ) (h : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (k.highMap m ρ F) z :=
  ((k.ramp_second (Second.self h) ρ).add
    ((k.gap_second (Second.self h) m ρ).scalar k.smooth)).smooth

theorem lowMap_curvature (ρ : ℝ) (h : InverseAt F G z) (hd : 0 ≤ negDet F z)
    (hc : 0 ≤ Dx (Dx G) (chartPt F z)) :
    0 ≤ negDet (k.lowMap ρ F) z :=
  have hs := Second.self h.smooth
  have he := ((hs.scalar k.smooth).mul ρ).det
  have hh := Second.low_rank_one (ρ:=ρ) (k.slope (F z)).1 (k.convex (F z))
    (hd.trans_eq hs.det) ((h.low_tangent hc).trans_eq (hs.tangent _ _))
  hh.trans_eq he.symm

theorem highMap_curvature (h : InverseAt F G z) (hd : 0 ≤ negDet F z)
    (hm : 0 < m) (hr : 0 < ρ)
    (ht : 0 ≤ Ellipse.tangential G (ρ*m) (chartPt F z)) :
    0 ≤ negDet (k.highMap m ρ F) z :=
  have hs := Second.self h.smooth
  have hg := k.gap_second hs m ρ
  have he := ((k.ramp_second hs ρ).add (hg.scalar k.smooth)).det
  have ht' : 0 ≤ tangentForm F z (Dx (k.gap m ρ F) z) (Dy (k.gap m ρ F) z) :=
    by rw [k.Dx_gap h.smooth, k.Dy_gap h.smooth]
       exact h.high_tangent hm ht
  have hh := Second.high_rank_one hr.le (k.slope (k.gap m ρ F z)).2 (k.convex (k.gap m ρ F z))
    (hd.trans_eq hs.det) (ht'.trans_eq (hs.tangent _ _))
  hh.trans_eq he.symm

#print axioms lowMap_curvature
#print axioms highMap_curvature

end LocalComparison.Smooth.Cut
end
