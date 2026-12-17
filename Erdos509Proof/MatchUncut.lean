module

public import Erdos509Proof.MatchRaw

@[expose] public section


/-!
The true uncut Green chart has a smooth active branch and a continuous
selector, constructed independently. The smooth branch uses squared height,
which remains nonsingular along the two exterior real rays.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources
open Smooth Ellipse UncutMap

theorem uncut_exists {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
    (p : Sources μ ν) (model : p.Model) (hm : 0 < μ.real univ) : Nonempty p.Uncut :=
  (p.squared_inverse model hm).elim (fun u =>
    have hp := fun z (hz : z ∉ slit) =>
      physical_raw hz (u.identity z hz)
        ((u.op.eventually_mem (u.member z hz)).mono u.smooth)
        (u.pos _ (u.member z hz))
    (p.green_selector model hm).elim (fun R ⟨hc,he,h0⟩ =>
      ⟨⟨raw u.τ,R,fun z hz => (hp z hz).1, fun z hz => (hp z hz).2.1,
        fun z hz => (hp z hz).2.2,hc,he,h0⟩⟩))

#print axioms uncut_exists
end LocalComparison.Sources
end
