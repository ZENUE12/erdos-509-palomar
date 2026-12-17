module

public import Erdos509Proof.MatchChart
public import Erdos509Proof.MatchPlane

@[expose] public section


/-!
The zero-normalized double vertical primitive of a smooth chart yields an
integrable vertical action difference with nonpositive full-plane integral.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources
open Smooth

theorem Chart.primitives {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : Sources μ ν} {c : ℝ} {S : Set Point}
    (a : p.Chart c) (model : p.Model) (hp : p.Planar S) :
    ∃ b : Primitives a, Integrable b.Φ plane ∧ (∫ z, b.Φ z ∂plane) ≤ 0 :=
  have hn : (Icc (-1:ℝ) 1).Nonempty := ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩
  (isCompact_Icc.exists_isMinOn hn model.cont.continuousOn).elim (fun t ⟨_,ht⟩ =>
    let L := p.v t 0
    have hL : ∀ x : ℝ, |x| ≤ 1 → L ≤ p.v x 0 := fun _ hx => ht (abs_le.mp hx)
    a.affine.elim (fun H ⟨hH, h⟩ =>
      have e : Action.Exterior a.F H (μ.real univ) c := h
      let b := a.build hL hH e
      have hi : Integrable b.Φ plane :=
        (e.J_slope L a.smooth hH).elim (fun _ ⟨hC,hs⟩ =>
          defect_integrable model hp (Action.sJ L a.smooth).continuous
            (fun x s hx => (e.horizontal L (z := (x,s)) hx).2.eq_of_nhds) hC hs)
      ⟨b,hi,(integral_prod b.Φ hi).trans_le (integral_nonpos (a.column model hp hL hH e))⟩))

#print axioms Chart.primitives

end LocalComparison.Sources
end
