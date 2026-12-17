module

public import Erdos509Proof.AuditDivergence

@[expose] public section


/-! The energy limit follows once the difference flux vanishes at infinity. -/
namespace LocalComparison
open Set Filter MeasureTheory Smooth Sources
open scoped Topology ContDiff
noncomputable section

theorem Smooth.box_integral_limit {F : Scalar} (hi : Integrable F plane) :
    Tendsto (fun R => ∫ z in box R, F z ∂plane) atTop (𝓝 (∫ z, F z ∂plane)) :=
  let he : (⋃ R, box R) = univ :=
    eq_univ_of_forall <| fun z => mem_iUnion.mpr
      ⟨max |z.1| |z.2|, abs_le.mp (le_max_left _ _), abs_le.mp (le_max_right _ _)⟩
  let hm : Monotone box := fun _ _ h =>
    Set.prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)
  let hl := tendsto_setIntegral_of_monotone
    (s := box) (fun _ => measurableSet_Icc.prod measurableSet_Icc) hm hi.integrableOn
  by simpa only [he, Measure.restrict_univ] using hl

namespace Sources.Primitives
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν}
    {c : ℝ} {a : p.Chart c} (b : Primitives a)

theorem energy_on_box (hu : b.FlowData p.uPt) (hv : b.FlowData p.vPt)
    (hi : Integrable b.Φ plane) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in box R, density (composed a.F p.uPt) z - density (composed a.F p.vPt) z ∂plane) =
      (∫ z in box R, b.Φ z ∂plane) + edges b.deltaX b.deltaY R :=
  let hx : ContDiff ℝ 1 b.deltaX := (b.deltaX_smooth hu hv).of_le (by simp)
  let hy : ContDiff ℝ 1 b.deltaY := (b.deltaY_smooth hu hv).of_le (by simp)
  let hd : IntegrableOn (fun z => Dx b.deltaX z + Dy b.deltaY z) (box R) plane :=
    on_box ((continuous_Dx hx).add (continuous_Dy hy)) R
  (integral_congr_ae (Eventually.of_forall (b.density_delta hu hv))).trans <|
    (integral_add hi.integrableOn hd).trans <|
      congrArg ((∫ z in box R, b.Φ z ∂plane) + ·) (box_divergence hx hy hR)

theorem energy_limit (hu : b.FlowData p.uPt) (hv : b.FlowData p.vPt)
    (hi : Integrable b.Φ plane) (he : Tendsto (edges b.deltaX b.deltaY) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ z in box R, density (composed a.F p.uPt) z -
      density (composed a.F p.vPt) z ∂plane) atTop (𝓝 (∫ z, b.Φ z ∂plane)) :=
  let ht := (box_integral_limit hi).add he
  let hl := ht.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun _ hR =>
    (b.energy_on_box hu hv hi hR).symm))
  by simpa only [add_zero] using hl

#print axioms energy_on_box
#print axioms energy_limit
end Sources.Primitives
end
end LocalComparison
