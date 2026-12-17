module

public import Erdos509Proof.AuditEdges

@[expose] public section


/-! Smooth trials from a cutoff chart and primitives with the column comparison. -/
namespace LocalComparison.Sources.Chart
open Set Filter MeasureTheory Smooth
open scoped Topology ContDiff
noncomputable section

theorem trial_of_primitives {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : Sources μ ν} {c : ℝ} {S : Set Point} (a : p.Chart c)
    (model : p.Model) (hp : p.Planar S) (b : Primitives a)
    (hi : Integrable b.Φ plane) (hφ : (∫ z, b.Φ z ∂plane) ≤ 0) :
    Nonempty (Smooth.Trial S c) :=
  let hu := b.flow_u hp
  let hv := b.flow_v model hp.hm
  let ⟨U, ho, hS, hz⟩ := p.gap_open model hp
  let hzero (z : Point) (h : z ∈ U) : composed a.F p.uPt z = 0 :=
    (a.zero z.1 (p.uPt z) (hz z h).1.le (hz z h).2.le).eq_of_nhds
  let he := (b.vanishingFlux hp).edges_limit
  let hf := a.affine_tail hp.hm (w := p.uPt) (fun _ h => p.radial_u h)
  let hg := a.affine_tail hp.hm (w := p.vPt) (fun _ h => p.radial_v h)
  ⟨{ f := composed a.F p.uPt
     g := composed a.F p.vPt
     f_smooth := hu.chart
     g_smooth := hv.chart
     flat := ⟨U, ho, hS, hzero⟩
     sign := a.sign
     f_value := hf.1
     g_value := hg.1
     g_grad := hg.2
     energy := ⟨_, hφ, b.energy_limit hu hv hi he⟩ }⟩

#check @trial_of_primitives
#print axioms trial_of_primitives
end
end LocalComparison.Sources.Chart
