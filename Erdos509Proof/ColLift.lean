module

public import Erdos509Proof.ColJoukowsky

@[expose] public section


/-!
Pullback of the real potential by the Joukowsky map. The logarithmic
singularity at the disk center is canceled before taking harmonic data.
-/

open MeasureTheory Filter Set
open scoped Topology ContDiff Classical
noncomputable section

namespace LocalComparison.Sources
open Smooth Smooth.Joukowsky

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν) {w : Point}

def pull (w : Point) : ℝ :=
  if w = 0 then 0 else p.vPt (J w) + ν.real univ * (Real.log 2 + Real.log (sqrad w)/2)

def Tp : β → Point := plus ∘ p.T
def Tm : β → Point := minus ∘ p.T

lemma Tp_meas : Measurable p.Tp := plus_cont.measurable.comp p.mt
lemma Tm_meas : Measurable p.Tm := minus_cont.measurable.comp p.mt
lemma Tp_mem : ∀ᵐ t ∂ν, p.Tp t ∈ circle := p.bt.mono (fun _ h => plus_mem h)
lemma Tm_mem : ∀ᵐ t ∂ν, p.Tm t ∈ circle := p.bt.mono (fun _ h => minus_mem h)

lemma pull_zero : p.pull 0 = 0 := ite_eq_left rfl

lemma pull_away (hw : w ≠ 0) :
    p.pull w = p.vPt (J w) + ν.real univ * (Real.log 2 + Real.log (sqrad w)/2) :=
  ite_eq_right hw

lemma circle_nonzero (hw : w ∈ circle) : w ≠ 0 :=
  Ne.symm (separated origin_in_openUnit hw)

lemma pull_boundary (hw : w ∈ circle) :
    p.pull w = p.v w.1 0 + ν.real univ * Real.log 2 :=
  (p.pull_away (circle_nonzero hw)).trans
    (by rw [J_boundary hw, p.vPt_eq, show sqrad w = 1 from hw,
      Real.log_one, zero_div, add_zero])


variable [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
lemma lift_zero {X : β → Point} (hx : ∀ᵐ t ∂ν, X t ∈ circle) :
    sourcePotential ν X 0 = 0 :=
  (integral_congr_ae (hx.mono (fun t ht => source_circle_zero (a := X t) ht))).trans
    (integral_zero _ _)

lemma pull_pair (h : p.Model) (hw : w ∈ openUnit) :
    p.pull w = sourcePotential ν p.Tp w + sourcePotential ν p.Tm w :=
  if hw0 : w = 0 then
    hw0.symm ▸ (p.pull_zero.trans
      ((congrArg₂ (· + ·) (lift_zero p.Tp_mem) (lift_zero p.Tm_mem)).trans (zero_add _)).symm)
  else
    let d := Real.log 2 + Real.log (sqrad w)/2
    have hd : Disjoint openUnit circle := Set.disjoint_left.mpr
      (fun _ h₁ h₂ => separated h₁ h₂ rfl)
    have hp := (family_source hd).integrable circle_compact p.Tp_meas p.Tp_mem hw
    have hn := (family_source hd).integrable circle_compact p.Tm_meas p.Tm_mem hw
    have hv : Integrable (fun t => source (p.TPoint t) (J w)) ν :=
      p.v_integrable h (J w).1 (J w).2
    have hb : (∫ t, source (p.Tp t) w + source (p.Tm t) w ∂ν) =
        ∫ t, source (p.TPoint t) (J w) + d ∂ν :=
      integral_congr_ae (p.bt.mono (fun t ht => source_pair (t := p.T t) hw hw0 ht))
    have he : (∫ t, source (p.TPoint t) (J w) + d ∂ν) =
        p.vPt (J w) + ν.real univ * d :=
      (integral_add hv (integrable_const d)).trans
        (congrArg (p.vPt (J w) + ·) (integral_const d))
    (p.pull_away hw0).trans (he.symm.trans (hb.symm.trans (integral_add hp hn)))


omit [IsFiniteMeasure ν] in
lemma not_circle (hw : w ∈ openUnit) : w ∉ circle :=
  ne_of_lt (show sqrad w < 1 from hw)

lemma pull_near (h : p.Model) (hw : w ∈ openUnit) :
    p.pull =ᶠ[𝓝 w] (fun z => sourcePotential ν p.Tp z + sourcePotential ν p.Tm z) :=
  (eventually_mem_set.mpr (openUnit_open.mem_nhds hw)).mono (fun _ hz => p.pull_pair h hz)

theorem pull_smooth (h : p.Model) (hw : w ∈ openUnit) :
    ContDiffAt ℝ ∞ p.pull w :=
  have hp := source_smooth circle_compact p.Tp_meas p.Tp_mem (not_circle hw)
  have hn := source_smooth circle_compact p.Tm_meas p.Tm_mem (not_circle hw)
  (hp.add hn).congr_of_eventuallyEq (p.pull_near h hw)

theorem pull_harmonic (h : p.Model) (hw : w ∈ openUnit) :
    lap p.pull w = 0 :=
  have hp := source_smooth circle_compact p.Tp_meas p.Tp_mem (not_circle hw)
  have hn := source_smooth circle_compact p.Tm_meas p.Tm_mem (not_circle hw)
  have h₁ := source_harmonic circle_compact p.Tp_meas p.Tp_mem (not_circle hw)
  have h₂ := source_harmonic circle_compact p.Tm_meas p.Tm_mem (not_circle hw)
  (lap_congr (p.pull_near h hw)).trans ((lap_add hp hn).trans
    ((congrArg₂ (· + ·) h₁ h₂).trans (zero_add _)))

theorem pull_continuous (h : p.Model) (hm : 0 < μ.real univ) : Continuous p.pull :=
  continuous_iff_continuousAt.mpr (fun z =>
    if hz : z = 0 then hz.symm ▸ (p.pull_smooth h origin_in_openUnit).continuousAt
    else
      have hc : ContinuousAt (fun a => p.vPt (J a)) z :=
        (p.v_continuous h hm).continuousAt.comp (J_smooth hz).continuousAt
      have hq : ContinuousAt (fun a => Real.log (sqrad a)) z :=
        smooth_sqrad.continuous.continuousAt.log (sqrad_pos hz).ne'
      (hc.add (continuousAt_const.mul
        (continuousAt_const.add (hq.div_const 2)))).congr_of_eventuallyEq
          ((eventually_ne_nhds hz).mono (fun _ ha => p.pull_away ha)))

#print axioms pull_harmonic
#print axioms pull_continuous

end LocalComparison.Sources

end

