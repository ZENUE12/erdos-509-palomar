module

public import Erdos509Proof.ColCurvature
public import Erdos509Proof.ColOval
public import Erdos509Proof.EGreen

@[expose] public section


/-! Active inverse levels of the uncut Green chart. Upper estimates are
needed only on the open region above the bottom potential. Smoothness
and harmonicity also hold on the exterior real axis. -/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Sources

open Smooth Smooth.Ellipse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν}
    {σ : Measure ℝ} {z w : Point}

lemma Model.image [IsFiniteMeasure ν] (h : p.Model) (hm : 0 < μ.real univ)
    (hs : p.v w.1 0 ≤ w.2) (hx : |w.1| ≤ 1 → p.v w.1 0 < w.2) :
    ∃ z : Point, z ∉ slit ∧ chartPt p.vPt z = w :=
  (p.v_level h hm hs).exists.elim (fun y hy =>
    have hf : (w.1,y) ∉ slit := fun hz =>
      have ht : p.v w.1 0 = w.2 :=
        (congrArg (p.v w.1) (slit_iff.mp hz).2.symm).trans hy.2
      (hx (slit_iff.mp hz).1).ne ht
    ⟨(w.1,y), hf, Prod.ext rfl hy.2⟩)

lemma Model.cover [IsFiniteMeasure ν] (h : p.Model) (hm : 0 < μ.real univ)
    (he : |w.1| ≤ 1 ∨ p.v w.1 0 ≤ w.2) :
    (|w.1| ≤ 1 ∧ w.2 ≤ p.v w.1 0) ∨ ∃ z : Point, z ∉ slit ∧ chartPt p.vPt z = w :=
  (em (|w.1| ≤ 1)).elim
    (fun hx => (le_or_gt w.2 (p.v w.1 0)).elim
      (fun hs => .inl ⟨hx, hs⟩)
      (fun hs => .inr (h.image hm hs.le (fun _ => hs))))
    (fun hx => .inr (h.image hm (he.resolve_left hx) (fun hu => (hx hu).elim)))

namespace Uncut
variable (a : p.Uncut)

lemma smooth_chart (hz : z ∉ slit) : ContDiffAt ℝ ∞ a.F (chartPt p.vPt z) :=
  (a.smooth z hz).self_of_nhds

lemma selected_chart (hz : z ∉ slit) : a.R (chartPt p.vPt z) = a.F (chartPt p.vPt z) :=
  (a.select z).trans (a.eval z hz).symm

lemma physical_chart (hz : z ∉ slit) :
    physical (chartPt a.F (chartPt p.vPt z)) :=
  have he : chartPt a.F (chartPt p.vPt z) = (z.1,green z) := Prod.ext rfl (a.eval z hz)
  he.symm ▸ green_physical hz

lemma level_chart (hc : p.Contours σ) (hz : z ∉ slit) :
    level (μ.real univ) σ (chartPt a.F (chartPt p.vPt z)) = p.vPt z :=
  have he : chartPt a.F (chartPt p.vPt z) = (z.1,green z) := Prod.ext rfl (a.eval z hz)
  (congrArg (level (μ.real univ) σ) he).trans (hc.eval z hz).symm

lemma harmonic (hz : z ∉ slit) : lap (composed a.F p.vPt) z = 0 :=
  have he : composed a.F p.vPt =ᶠ[𝓝 z] green :=
    (slit_compact.isClosed.isOpen_compl.eventually_mem hz).mono (fun w hw => a.eval w hw)
  (lap_congr he).trans (green_harmonic hz)

lemma det_nonneg [IsFiniteMeasure ν] (hz : z ∉ slit) :
    0 ≤ negDet a.F (chartPt p.vPt z) :=
  determinant_of_harmonic (a.smooth_chart hz) (p.v_smooth hz)
    (a.harmonic hz) (p.v_harmonic hz)

lemma inverse [IsFiniteMeasure ν] [IsFiniteMeasure σ] (h : p.Model)
    (hm : 0 < μ.real univ) (hc : p.Contours σ) (hz : z ∉ slit)
    (hs : p.v z.1 0 < p.vPt z) :
    InverseAt a.F (level (μ.real univ) σ) (chartPt p.vPt z) :=
  have ho : IsOpen {w : Point | p.v w.1 0 < w.2} :=
    isOpen_lt (h.cont.comp continuous_fst) continuous_snd
  have he : ∀ᶠ w in 𝓝 (chartPt p.vPt z), p.v w.1 0 < w.2 :=
    ho.eventually_mem hs
  have hi (w : Point) (hw : p.v w.1 0 < w.2) :
      composed (level (μ.real univ) σ) a.F w = w.2 :=
    (h.image (w:=w) hm hw.le (fun _ => hw)).elim (fun _ hv =>
      hv.2 ▸ a.level_chart hc hv.1)
  ⟨a.smooth_chart hz, level_smooth σ hc.support (a.physical_chart hz),
    he.mono hi, a.pos z hz⟩

#print axioms harmonic
#print axioms det_nonneg
#print axioms inverse
end Uncut
end LocalComparison.Sources
end
