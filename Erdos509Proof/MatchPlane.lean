module

public import Erdos509Proof.MatchChart

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources
open Smooth

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν}
    {c L H : ℝ} {S : Set Point}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

open CenteredExclusion

/-- A continuous defect supported in a vertical strip is integrable if it
has a uniform inverse-square vertical tail. -/
lemma strip_integrable {G : Scalar} (hc : Continuous G)
    (hx : ∀ x y : ℝ, H < |x| → G (x,y) = 0)
    {M D : ℝ} (hy : ∀ x y : ℝ, y ∉ CenteredExclusion.center 0 (max 1 M) →
      |G (x,y)| ≤ D * (1+y^2)⁻¹) : Integrable G plane :=
  let X := Icc (-H) H
  let Y := CenteredExclusion.center 0 (max 1 M)
  let K := X ×ˢ Y
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn G K plane := hc.continuousOn.integrableOn_compact hk
  let d := X.indicator (fun _ => D)
  have hd : Integrable d volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_ne_top)
  have hb : ∀ᵐ z ∂plane.restrict Kᶜ, ‖G z‖ ≤ d z.1 * (1+z.2^2)⁻¹ :=
    (ae_restrict_mem hk.measurableSet.compl).mono (fun z hz =>
      if hx' : z.1 ∈ X then
        have hy' : z.2 ∉ Y := fun h => hz ⟨hx',h⟩
        (hy z.1 z.2 hy').trans_eq (congrArg (· * _) (indicator_of_mem hx' (fun _ => D)).symm)
      else
        have h0 := hx z.1 z.2 (lt_of_not_ge (fun h => hx' (abs_le.mp h)))
        show ‖G z‖ ≤ X.indicator (fun _ => D) z.1 * (1+z.2^2)⁻¹ from
          by simp only [show G z = 0 from h0, norm_zero, indicator_of_notMem hx', zero_mul, le_refl])
  have ht : IntegrableOn G Kᶜ plane :=
    (hd.mul_prod integrable_inv_one_add_sq).integrableOn.mono' hc.aestronglyMeasurable hb
  integrableOn_univ.mp ((hi.union ht).mono_set (union_compl_self K).symm.subset)


theorem defect_integrable (model : p.Model) (hp : p.Planar S) {G : Scalar}
    (hc : Continuous G) (hx : ∀ x s : ℝ, H < |x| → G (x,s) = 0)
    {T C : ℝ} (hC : 0 < C) (hs : Action.SlopeBound T C G) :
    Integrable (fun z => composed G p.uPt z - composed G p.vPt z) plane :=
  have hcu : Continuous p.uPt := hp.cont
  have hcv := p.v_continuous model hp.hm
  have hΦ : Continuous (fun z => composed G p.uPt z - composed G p.vPt z) :=
    (hc.comp (continuous_fst.prodMk hcu)).sub (hc.comp (continuous_fst.prodMk hcv))
  have h₀ : ∀ x y : ℝ, H < |x| →
      composed G p.uPt (x,y) - composed G p.vPt (x,y) = 0 :=
    fun x y h => sub_eq_zero.mpr ((hx x (p.u x y) h).trans (hx x (p.v x y) h).symm)
  let K : ℝ := 8 * p.radius^2 * μ.real univ
  have hk : 0 ≤ K := mul_nonneg
    (mul_nonneg (show (0 : ℝ) ≤ 8 from by norm_num) (sq_nonneg _)) hp.hm.le
  (FarField.potential_large p.mx p.mw p.xw_bound hp.hm T).elim (fun Ru hu =>
    (FarField.potential_large p.mt measurable_const p.t_bound (hp.hm.trans_eq p.mass) T).elim
      (fun Rv hv =>
        let M := max (max Ru Rv) (8 * p.radius^2)
        strip_integrable hΦ h₀ (M := M) (D := C*(2*K)) (fun x y hy =>
          have hout := FarField.outside_center x hy
          have hr := (le_max_left _ _).trans hout.2
          have hru : T ≤ p.u x y := hu x y ((le_max_left _ _).trans hr)
          have hrv : T ≤ p.v x y := hv x y ((le_max_right _ _).trans hr)
          have hbound := p.potential_diff_bound hp.hw ((le_max_right _ _).trans hout.2)
          have hdiff := hbound.trans (inv_tail hk hout.1)
          (hs x (p.u x y) (p.v x y) hru hrv).trans
            ((mul_le_mul_of_nonneg_left hdiff hC.le).trans_eq (mul_assoc _ _ _).symm))))

#print axioms strip_integrable
#print axioms defect_integrable

end LocalComparison.Sources
end
