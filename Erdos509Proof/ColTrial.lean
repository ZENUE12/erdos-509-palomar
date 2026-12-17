module

public import Erdos509Proof.ColGlue
public import Erdos509Proof.MatchUncut
public import Erdos509Proof.EHigh
public import Erdos509Proof.MatchPrimitives
public import Erdos509Proof.AuditTrial

@[expose] public section


/-!
Smooth local trials from the real model and planar source hypotheses.
The Green chart has a lower flat cutoff and an upper cutoff to an exact
affine formula. The error in the logarithmic constant can be arbitrarily
small. The trial requires no smoothness of the given source boundary.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Sources
open Smooth Smooth.Ellipse

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}

theorem chart_exists [IsFiniteMeasure ν] (p : Sources μ ν)
    (model : p.Model) (hm : 0 < μ.real univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, Real.log 2 - ε ≤ c ∧ Nonempty (p.Chart c) :=
  let η := min (ε/2) 1
  have hη : 0 < η := lt_min (half_pos hε) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε/2 := min_le_left _ _
  (p.contours model hm).elim (fun σ ⟨hσ,hc⟩ =>
    letI := hσ
    (high_exists hm σ hc.support hη hη1).elim (fun T hT =>
      hT.elim (fun ρ hh =>
        (cut_exists hη).elim (fun k =>
          (p.uncut_exists model hm).elim (fun a =>
            let b : p.Patch σ η T ρ := ⟨k,a,hc,hh,hη,hη1⟩
            have he : Real.log 2 - ε ≤ Real.log 2 - η - k.d :=
              by linarith only [k.d_le, hηε, hε]
            ⟨_, he, b.chart model hm⟩)))))

theorem hasTrials [IsFiniteMeasure μ] [IsFiniteMeasure ν] (p : Sources μ ν)
    (model : p.Model) {S : Set Point} (hp : p.Planar S) : Smooth.HasTrials S :=
  fun _ hε =>
    (p.chart_exists model hp.hm hε).elim (fun c ⟨he,ha⟩ =>
      ⟨c, he, ha.elim (fun a =>
        (a.primitives model hp).elim (fun b ⟨hi,hφ⟩ =>
          a.trial_of_primitives model hp b hi hφ))⟩)

#print axioms chart_exists
#print axioms hasTrials

end LocalComparison.Sources
end
