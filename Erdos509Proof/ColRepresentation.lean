module

public import Erdos509Proof.ColCharges

@[expose] public section


/-!
Recovering the real-source potential from its exterior charges on confocal
ellipses. The proof is by harmonic uniqueness on the closed unit disk.
-/

open Set Filter MeasureTheory CenteredExclusion
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources

open Smooth Smooth.Joukowsky

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)
    {γ : Measure ℝ} {ε B c : ℝ} {w : Point}

section

variable [IsFiniteMeasure γ]

lemma lifted_boundary (hγ : exterior γ ε B)
    (he : ∀ x ∈ Icc (-1 : ℝ) 1, p.v x 0 = c - ∫ r, Real.log (x-r) ∂γ)
    (hw : w ∈ circle) :
    p.pull w + profile γ w = c + ν.real univ * Real.log 2 +
      ∫ r, Real.log 2 + Real.log (pole r) ∂γ :=
  have hx := abs_le.mp ((closedUnit_bounds (z := w)
    (show sqrad w ≤ 1 from (show sqrad w = 1 from hw).le)).1)
  have h1 := (p.pull_boundary hw).trans
    (congrArg (· + ν.real univ * Real.log 2) (he _ hx))
  (congrArg₂ (· + ·) h1 (hγ.boundary hw)).trans (by ring)

variable [IsFiniteMeasure ν]

theorem lifted_identity (h : p.Model) (hm : 0 < μ.real univ)
    (hγ : exterior γ ε B)
    (he : ∀ x ∈ Icc (-1 : ℝ) 1, p.v x 0 = c - ∫ r, Real.log (x-r) ∂γ)
    (hw : w ∈ closedUnit) :
    p.pull w + profile γ w = profile γ 0 :=
  have hc : ContinuousOn (fun w => p.pull w + profile γ w) closedUnit :=
    (p.pull_continuous h hm).continuousOn.add
      (fun _ hz => (hγ.smooth hz).continuousAt.continuousWithinAt)
  have hs : ∀ z ∈ openUnit, ContDiffAt ℝ ∞ (fun w => p.pull w + profile γ w) z :=
    fun _ hz => (p.pull_smooth h hz).add (hγ.smooth (open_closed_unit hz))
  have hl : ∀ z ∈ openUnit, lap (fun w => p.pull w + profile γ w) z = 0 :=
    fun _ hz => (lap_add (p.pull_smooth h hz) (hγ.smooth (open_closed_unit hz))).trans
      ((congrArg₂ (· + ·) (p.pull_harmonic h hz) (hγ.harmonic (open_closed_unit hz))).trans
        (zero_add _))
  have hu := harmonic_unique hc hs hl (fun _ hz => p.lifted_boundary hγ he hz)
  (hu w hw).trans ((hu 0 (open_closed_unit origin_in_openUnit)).symm.trans
    ((congrArg (· + profile γ 0) p.pull_zero).trans (zero_add _)))

end


/-- The real source in disk coordinates, including the two boundary
directions. The exterior charge law is now supported on [-1,1]. -/
theorem disk_representation [IsFiniteMeasure ν] (h : p.Model) (hm : 0 < μ.real univ) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ a ∂σ, |a| ≤ 1) ∧
      ∀ w ∈ closedUnit, w ≠ 0 →
        p.vPt (J w) = -(μ.real univ * (Real.log 2 + Real.log (sqrad w)/2)) -
          ∫ a, Real.log (factor a w) ∂σ :=
  h.exterior.elim (fun γ h₁ =>
    haveI : IsFiniteMeasure γ := h₁.1
    let ⟨ε,B,c,hε,hb,he⟩ := h₁.2
    have hγ : exterior γ ε B := ⟨hε,hb⟩
    have hs : ∀ᵐ a ∂γ.map reciprocal, |a| ≤ 1 :=
      (ae_map_iff reciprocal_meas.aemeasurable
        (measurableSet_le continuous_id.abs.measurable measurable_const)).mpr
          (hγ.separated_ae.mono (fun _ hr => reciprocal_le hr.le))
    ⟨γ.map reciprocal, inferInstance, hs, fun w hw hw0 =>
      have hc : Continuous (fun a : ℝ => 1 - 2*a*w.1 + a^2*sqrad w) := by fun_prop
      have hf : Measurable (fun a => Real.log (factor a w)) := hc.measurable.log
      have hdiff : (∫ a, Real.log (factor a w) ∂γ.map reciprocal) = profile γ w - profile γ 0 :=
        (integral_map reciprocal_meas.aemeasurable hf.aestronglyMeasurable).trans
          (hγ.profile_diff hw)
      have hp : p.pull w = p.vPt (J w) +
          μ.real univ * (Real.log 2 + Real.log (sqrad w)/2) :=
        (p.pull_away hw0).trans (congrArg (fun m => p.vPt (J w) +
          m * (Real.log 2 + Real.log (sqrad w)/2)) p.mass.symm)
      have hx := p.lifted_identity h hm hγ he hw
      by linarith only [hp, hx, hdiff]⟩)

#print axioms disk_representation

end LocalComparison.Sources

end

