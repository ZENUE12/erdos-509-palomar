module

public import Erdos509Proof.AuditPotentialTail

@[expose] public section


/-! The exact affine branch of a chart transfers the normalized far-field bounds. -/
namespace LocalComparison
open Filter MeasureTheory Set Smooth
open scoped Topology ContDiff
noncomputable section

private theorem divided_bound {x m t B : ℝ} (hm : 0 < m) (h : |x-m*t| ≤ m*B) :
    |x/m-t| ≤ B :=
  let he : x/m-t = (x-m*t)/m :=
    by rw [sub_div, mul_div_cancel_left₀ _ hm.ne']
  let hu : |x-m*t|/m ≤ B := (div_le_iff₀' hm).mpr h
  by simpa only [he, abs_div, abs_of_pos hm] using hu

namespace Sources.Chart
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν} {c : ℝ}
    (a : p.Chart c)

theorem affine_tail (hm : 0 < μ.real univ) {w : Scalar}
    (h : ∀ z, 4*p.radius ≤ rad z → RadialEstimate w (μ.real univ) p.radius z) :
    TailValue (composed a.F w) c ∧ TailGradient (composed a.F w) :=
  let ⟨H, _, ha⟩ := a.affine
  let R := largeRadius (μ.real univ) p.radius H
  let hR : 0 < R := largeRadius_pos _ _ _
  let hC : 0 < 4*p.radius := mul_pos zero_lt_four p.radius_pos
  let he (z : Point) (hz : R ≤ rad z) := h z ((le_max_left _ _).trans hz)
  let he' (z : Point) (hz : R ≤ rad z) : H < w z := ((he z hz).bounds hm hz).1
  let eq (z : Point) (hz : R ≤ rad z) :
      composed a.F w =ᶠ[𝓝 z] (fun t => w t / μ.real univ + c) :=
    ((he z hz).smooth.continuousAt.tendsto.eventually_const_lt (he' z hz)).mono
      (fun t ht => ha t.1 (w t) (.inr ht.le))
  let hv (z : Point) (hz : R ≤ rad z) :
      |composed a.F w z - Real.log (rad z) - c| ≤ 4*p.radius / rad z :=
    let hv' : composed a.F w z - Real.log (rad z) - c = w z / μ.real univ - Real.log (rad z) :=
      ((congrArg (fun t => t - Real.log (rad z) - c) (eq z hz).eq_of_nhds).trans (by ring))
    (congrArg abs hv').trans_le (divided_bound hm (he z hz).value)
  let hg (z : Point) (hz : R ≤ rad z) :
      |Dx (composed a.F w) z - z.1 / rad z^2| ≤ 4*p.radius / rad z^2 ∧
      |Dy (composed a.F w) z - z.2 / rad z^2| ≤ 4*p.radius / rad z^2 :=
    let hd := diff_of_smooth (he z hz).smooth
    let hx : Dx (composed a.F w) z = Dx w z / μ.real univ :=
      (Dx_congr (eq z hz)).trans (((hasDx hd).div_const _).add_const _).deriv
    let hy : Dy (composed a.F w) z = Dy w z / μ.real univ :=
      (Dy_congr (eq z hz)).trans (((hasDy hd).div_const _).add_const _).deriv
    by simpa only [hx, hy, rad_sq] using
      And.intro (divided_bound hm (he z hz).dx) (divided_bound hm (he z hz).dy)
  ⟨⟨_, _, hC, hR, hv⟩, ⟨_, _, hC, hR, hg⟩⟩

#print axioms affine_tail
end Sources.Chart
end
end LocalComparison
