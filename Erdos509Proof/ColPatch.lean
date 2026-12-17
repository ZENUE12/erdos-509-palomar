module

public import Erdos509Proof.ColActive
public import Erdos509Proof.AuditSplice

@[expose] public section


/-! The local chart. On the complement of the slit, its cutoff branches
agree on neighborhoods of the switch. On the slit the continuous selector
ensures a whole neighborhood where the chart vanishes. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources
open Smooth Smooth.Ellipse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}

structure Patch (p : Sources μ ν) (σ : Measure ℝ) (η T ρ : ℝ) where
  k : Cut η
  a : p.Uncut
  hc : p.Contours σ
  high : High (μ.real univ) σ η T ρ
  hη : 0 < η
  hη1 : η ≤ 1

namespace Patch
variable {p : Sources μ ν} {σ : Measure ℝ} {η T ρ : ℝ}
    (b : p.Patch σ η T ρ) {z w : Point}

def raw : Scalar := b.k.splice (μ.real univ) ρ T b.a.F b.a.R

lemma zero (x s : ℝ) (hx : |x| ≤ 1) (hs : s ≤ p.v x 0) :
    b.raw =ᶠ[𝓝 (x,s)] (fun _ => 0) :=
  b.k.splice_zero b.hη b.a.cont.continuousAt (b.a.zero x s hx hs)

lemma low_map (hz : z ∉ slit) (hl : b.a.F (chartPt p.vPt z) < T+1/2) :
    b.raw =ᶠ[𝓝 (chartPt p.vPt z)] b.k.lowMap ρ b.a.F :=
  b.k.splice_low b.hη b.hη1 b.high.big (b.a.smooth_chart hz).continuousAt
    b.a.cont.continuousAt (b.a.selected_chart hz) hl

lemma high_map (hz : z ∉ slit) (hl : T+1/2 ≤ b.a.F (chartPt p.vPt z)) :
    b.raw =ᶠ[𝓝 (chartPt p.vPt z)] b.k.highMap (μ.real univ) ρ b.a.F :=
  have ht : T ≤ b.a.F (chartPt p.vPt z) := (le_add_of_nonneg_right (by norm_num)).trans hl
  have hg (he : b.a.F (chartPt p.vPt z) ≤ T+1) :
      p.vPt z/(μ.real univ) + Real.log 2 - η - ρ*b.a.F (chartPt p.vPt z) ≤ -η/2 :=
    have heq := b.a.level_chart b.hc hz
    have hh := b.high.start _ (b.a.physical_chart hz) ht he
    (congrArg (fun s => s/(μ.real univ) + Real.log 2 - η - ρ*b.a.F (chartPt p.vPt z))
      heq.symm).trans_le hh
  b.k.splice_high b.hη b.hη1 b.high.big b.high.pos b.high.small
    (b.a.smooth_chart hz).continuousAt b.a.cont.continuousAt (b.a.selected_chart hz) hl hg

lemma affine_map {M : ℝ} (hM : T+1 < M)
    (hlarge : ∀ v : Point, physical v → M ≤ v.2 →
      η ≤ level (μ.real univ) σ v / (μ.real univ) + Real.log 2 - η - ρ*v.2)
    (hz : z ∉ slit) (hl : M ≤ green z) :
    b.raw =ᶠ[𝓝 (chartPt p.vPt z)] Cut.affine (μ.real univ) (Real.log 2 - η - b.k.d) :=
  have ht : M ≤ b.a.F (chartPt p.vPt z) := hl.trans_eq (b.a.eval z hz).symm
  have he : T+1/2 ≤ b.a.F (chartPt p.vPt z) :=
    (show T+1/2 ≤ T+1 from by linarith only).trans (hM.le.trans ht)
  have hh := hlarge _ (b.a.physical_chart hz) ht
  have hg : η ≤ p.vPt z / (μ.real univ) + Real.log 2 - η - ρ*b.a.F (chartPt p.vPt z) :=
    hh.trans_eq (congrArg (fun s => s / (μ.real univ) + Real.log 2 - η -
      ρ*b.a.F (chartPt p.vPt z)) (b.a.level_chart b.hc hz))
  (b.high_map hz he).trans
    (b.k.high_affine b.hη b.high.pos (b.a.smooth_chart hz).continuousAt hg)

private lemma smooth_congr {F G : Scalar} (he : F =ᶠ[𝓝 w] G)
    (hg : ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ G v) :
    ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ F v :=
  (he.eventuallyEq_nhds.and hg).mono (fun _ h => h.2.congr_of_eventuallyEq h.1)

lemma smooth_chart (hz : z ∉ slit) :
    ∀ᶠ w in 𝓝 (chartPt p.vPt z), ContDiffAt ℝ ∞ b.raw w :=
  (lt_or_ge (b.a.F (chartPt p.vPt z)) (T+1/2)).elim
    (fun hl => smooth_congr (b.low_map hz hl)
      ((b.a.smooth z hz).mono (fun _ hw => b.k.lowMap_smooth ρ hw)))
    (fun hl => smooth_congr (b.high_map hz hl)
      ((b.a.smooth z hz).mono (fun _ hw => b.k.highMap_smooth _ ρ hw)))

theorem smooth [IsFiniteMeasure ν] (h : p.Model) (hm : 0 < μ.real univ)
    (w : Point) (he : |w.1| ≤ 1 ∨ p.v w.1 0 ≤ w.2) :
    ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ b.raw v :=
  (h.cover hm he).elim
    (fun hx => smooth_congr (b.zero w.1 w.2 hx.1 hx.2)
      (Eventually.of_forall (fun _ => contDiffAt_const)))
    (fun hx => hx.elim (fun _ hz => hz.2 ▸ b.smooth_chart hz.1))

#print axioms smooth
#print axioms affine_map

end Patch
end LocalComparison.Sources
end
