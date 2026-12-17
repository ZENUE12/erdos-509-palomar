module

public import Erdos509Proof.ColPatch
public import Erdos509Proof.AuditGlue
public import Erdos509Proof.EGreenTail
public import Erdos509Proof.ESign

@[expose] public section


/-! Positivity on the real model, curvature above each bottom level, and
the affine tail together permit gluing a smooth global chart. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources.Patch
open Smooth Smooth.Ellipse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν}
    {σ : Measure ℝ} {η T ρ : ℝ} (b : p.Patch σ η T ρ) {z : Point}

private lemma pull_sign {F G w : Scalar} (hw : ContinuousAt w z)
    (he : F =ᶠ[𝓝 (chartPt w z)] G)
    (hs : 0 ≤ composed G w z * lap (composed G w) z) :
    0 ≤ composed F w z * lap (composed F w) z :=
  have hc : composed F w =ᶠ[𝓝 z] composed G w :=
    he.comp_tendsto (chartPt_cont hw).tendsto
  hs.trans_eq (congrArg₂ (· * ·) hc.eq_of_nhds (lap_congr hc)).symm

variable [IsFiniteMeasure ν]

theorem sign (z : Point) (hz : z ∉ slit) :
    0 ≤ composed b.raw p.vPt z * lap (composed b.raw p.vPt) z :=
  have ha := b.a.smooth_chart hz
  have hw := p.v_smooth hz
  have hg := b.a.harmonic hz
  (lt_or_ge (b.a.F (chartPt p.vPt z)) (T+1/2)).elim
    (fun hl => pull_sign hw.continuousAt (b.low_map hz hl)
      (b.k.low_sign b.high.pos ha hw hg))
    (fun hl =>
      have hd : b.k.d ≤ b.a.F (chartPt p.vPt z) :=
        b.k.d_le.trans ((show η/4 ≤ T+1/2 from by linarith only [b.hη1, b.high.big]).trans hl)
      pull_sign hw.continuousAt (b.high_map hz hl)
        (b.k.high_sign b.high.pos ha hw hg (p.v_harmonic hz) hd))

theorem affine (h : p.Model) (hm : 0 < μ.real univ) :
    ∃ H : ℝ, ∀ w : Point, |w.1| ≤ 1 ∨ p.v w.1 0 ≤ w.2 → H ≤ |w.1| ∨ H ≤ w.2 →
      b.raw =ᶠ[𝓝 w] Cut.affine (μ.real univ) (Real.log 2 - η - b.k.d) :=
  b.high.finish.elim (fun M hM =>
    (p.green_tail h hm M).elim (fun H hH =>
      ⟨H, fun w he hb =>
        (hH.2 w.1 w.2 he hb).elim (fun z hz =>
          have hzw : chartPt p.vPt z = w := hz.2.1.symm
          hzw ▸ b.affine_map hM.1 hM.2 hz.1 hz.2.2)⟩))

variable [IsFiniteMeasure σ]

lemma curvature_chart (h : p.Model) (hm : 0 < μ.real univ)
    (hz : z ∉ slit) (hs : p.v z.1 0 < p.vPt z) :
    0 ≤ negDet b.raw (chartPt p.vPt z) :=
  have hi := b.a.inverse h hm b.hc hz hs
  have hd := b.a.det_nonneg hz
  have hg := b.a.physical_chart hz
  (lt_or_ge (b.a.F (chartPt p.vPt z)) (T+1/2)).elim
    (fun hl =>
      have hp := b.k.lowMap_curvature ρ hi hd (level_convex σ b.hc.support hg)
      hp.trans_eq (det_congr (b.low_map hz hl)).symm)
    (fun hl =>
      have ht : T ≤ b.a.F (chartPt p.vPt z) := (le_add_of_nonneg_right (by norm_num)).trans hl
      have hp := b.k.highMap_curvature hi hd hm b.high.pos (b.high.tangent _ hg ht)
      hp.trans_eq (det_congr (b.high_map hz hl)).symm)

theorem curvature (h : p.Model) (hm : 0 < μ.real univ) (x s : ℝ)
    (hs : p.v x 0 < s) : 0 ≤ negDet b.raw (x,s) :=
  (h.image (w:=(x,s)) hm hs.le (fun _ => hs)).elim (fun z hz =>
    have hv : p.v z.1 0 < p.vPt z :=
      (show p.v (chartPt p.vPt z).1 0 < (chartPt p.vPt z).2 from hz.2.symm ▸ hs)
    hz.2 ▸ b.curvature_chart h hm hz.1 hv)

include b in
theorem chart (h : p.Model) (hm : 0 < μ.real univ) :
    Nonempty (p.Chart (Real.log 2 - η - b.k.d)) :=
  (b.affine h hm).elim (fun _ ha =>
    glued_chart h (b.smooth h hm) ha b.zero (b.curvature h hm) b.sign)

#print axioms sign
#print axioms affine
#print axioms curvature
#print axioms chart

end LocalComparison.Sources.Patch
end
