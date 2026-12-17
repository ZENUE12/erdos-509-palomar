module

public import Erdos509Proof.ColHarmonic

@[expose] public section


/-!
Uncurried actual potentials, smoothness and harmonicity off the support,
and continuity at the slit.
-/

open Set Filter MeasureTheory CenteredExclusion
open scoped Topology ContDiff Classical
noncomputable section

namespace LocalComparison
namespace Smooth

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {X : α → Point} {K : Set Point} {z : Point}

def sourcePotential (μ : Measure α) (X : α → Point) : Scalar :=
  fun z => ∫ t, source (X t) z ∂μ

theorem source_smooth (hk : IsCompact K) (hm : Measurable X)
    (hx : ∀ᵐ t ∂μ, X t ∈ K) (hz : z ∉ K) :
    ContDiffAt ℝ ∞ (sourcePotential μ X) z :=
  (family_source (disjoint_compl_left (a := K))).smooth hk.isClosed.isOpen_compl
    hk hm hx hz

theorem source_harmonic (hk : IsCompact K) (hm : Measurable X)
    (hx : ∀ᵐ t ∂μ, X t ∈ K) (hz : z ∉ K) :
    lap (sourcePotential μ X) z = 0 :=
  ((family_source (disjoint_compl_left (a := K))).lap_mix hk.isClosed.isOpen_compl
    hk hm hx hz).trans ((integral_congr_ae (hx.mono
      (fun t ht => lap_source (z := z) (a := X t) (fun he => hz (he.symm ▸ ht))))).trans
        (integral_zero _ _))

def slit : Set Point := Icc (-1 : ℝ) 1 ×ˢ {0}

lemma slit_compact : IsCompact slit := isCompact_Icc.prod isCompact_singleton

lemma slit_iff : z ∈ slit ↔ |z.1| ≤ 1 ∧ z.2 = 0 :=
  and_congr_left' abs_le.symm

end Smooth


namespace Sources

open Smooth

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν) {S : Set Point} {z : Point}

def XPoint (t : α) : Point := (p.X t,p.W t)
def TPoint (t : β) : Point := (p.T t,0)
def uPt : Scalar := sourcePotential μ p.XPoint
def vPt : Scalar := sourcePotential ν p.TPoint

lemma uPt_eq (z : Point) : p.uPt z = p.u z.1 z.2 := rfl
lemma vPt_eq (z : Point) : p.vPt z = p.v z.1 z.2 := rfl

lemma meas_XPoint : Measurable p.XPoint := p.mx.prodMk p.mw
lemma meas_TPoint : Measurable p.TPoint := p.mt.prodMk measurable_const

lemma TPoint_supp : ∀ᵐ t ∂ν, p.TPoint t ∈ slit :=
  p.bt.mono (fun _ ht => slit_iff.mpr ⟨ht, rfl⟩)

theorem u_smooth [IsFiniteMeasure μ] (h : p.Planar S) (hz : z ∉ S) :
    ContDiffAt ℝ ∞ p.uPt z :=
  source_smooth h.compact p.meas_XPoint h.supp hz

theorem u_harmonic [IsFiniteMeasure μ] (h : p.Planar S) (hz : z ∉ S) :
    lap p.uPt z = 0 :=
  source_harmonic h.compact p.meas_XPoint h.supp hz

variable [IsFiniteMeasure ν]

theorem v_smooth (hz : z ∉ slit) : ContDiffAt ℝ ∞ p.vPt z :=
  source_smooth slit_compact p.meas_TPoint p.TPoint_supp hz

theorem v_harmonic (hz : z ∉ slit) : lap p.vPt z = 0 :=
  source_harmonic slit_compact p.meas_TPoint p.TPoint_supp hz


lemma v_row_cont (z : Point) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun w : Point => p.v w.1 r) z :=
  have hz : (z.1,r) ∉ slit := fun h => hr.ne' (slit_iff.mp h).2
  have hc : ContinuousAt (fun w : Point => (w.1,r)) z :=
    continuousAt_fst.prodMk continuousAt_const
  (p.v_smooth hz).continuousAt.comp (f := fun w : Point => (w.1,r)) hc

theorem v_continuous (h : p.Model) (hm : 0 < μ.real univ) :
    Continuous p.vPt :=
  continuous_iff_continuousAt.mpr (fun z =>
    if hz : z ∈ slit then
      have h0 := (slit_iff.mp hz).2
      have he : p.vPt z = p.v z.1 0 := (p.vPt_eq z).trans (congrArg (p.v z.1) h0)
      tendsto_order.mpr
        ⟨fun _ ha =>
          have hc : ContinuousAt (fun w : Point => p.v w.1 0) z :=
            h.cont.continuousAt.comp continuousAt_fst
          (hc.tendsto.eventually_const_lt (ha.trans_eq he)).mono
            (fun w hw => (hw.trans_le (p.v_min h w.1 w.2)).trans_eq (p.vPt_eq w).symm),
         fun _ hb =>
          have h1 := ((p.v_column_continuous h z.1).tendsto 0).eventually_lt_const
            (he.symm.trans_lt hb)
          ((frequently_gt_nhds 0).and_eventually h1).exists.elim (fun r hr =>
            have h2 : ContinuousAt (fun w : Point => p.v w.1 r) z :=
              p.v_row_cont z hr.1
            have h3 : ∀ᶠ w : Point in 𝓝 z, |w.2| < r :=
              continuousAt_snd.abs.tendsto.eventually_lt_const
                (((congrArg abs h0).trans abs_zero).trans_lt hr.1)
            (h3.and (h2.tendsto.eventually_lt_const hr.2)).mono
              (fun w hw => (p.vPt_eq w).trans_lt (((p.v_abs w.1 w.2).symm.trans_lt
                (p.v_strict h hm w.1 (abs_nonneg w.2) hr.1.le hw.1)).trans hw.2)))⟩
    else (p.v_smooth hz).continuousAt)


omit [IsFiniteMeasure ν] in
theorem gap_open (h : p.Model) (hP : p.Planar S) :
    ∃ U : Set Point, IsOpen U ∧ S ⊆ U ∧ ∀ z ∈ U, |z.1| < 1 ∧ p.uPt z < p.v z.1 0 :=
  ⟨{z | |z.1| < 1} ∩ {z | p.uPt z < p.v z.1 0},
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt (show Continuous p.uPt from hP.cont) (h.cont.comp continuous_fst)),
    fun z hz => ⟨hP.inside z hz, hP.gap z hz⟩, fun _ hz => hz⟩

#print axioms u_smooth
#print axioms v_smooth
#print axioms u_harmonic
#print axioms v_harmonic
#print axioms v_continuous
#print axioms gap_open

end Sources
end LocalComparison

end

