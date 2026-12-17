module

public import Erdos509Proof.AuditSplice
public import Erdos509Proof.MatchCut

@[expose] public section


/-! Extension of a chart from the closed region of needed levels. -/
namespace LocalComparison
open Filter Set MeasureTheory Smooth
open scoped ContDiff Topology
noncomputable section

namespace Smooth

theorem continuous_negDet {F : Scalar} (h : ContDiff ℝ ∞ F) : Continuous (negDet F) :=
  ((smooth_Dy (smooth_Dx h)).continuous.pow 2).sub
    ((smooth_Dx (smooth_Dx h)).continuous.mul (smooth_Dy (smooth_Dy h)).continuous)

theorem negDet_at_lower_level {F : Scalar} (h : ContDiff ℝ ∞ F) {x t : ℝ}
    (hc : ∀ s, t < s → 0 ≤ negDet F (x,s)) : 0 ≤ negDet F (x,t) :=
  let h₁ : Continuous (fun s : ℝ => negDet F (x,s)) :=
    (continuous_negDet h).comp' (continuous_const.prodMk continuous_id')
  let h₂ : Tendsto (fun s : ℝ => negDet F (x,s)) (𝓝[>] t) (𝓝 (negDet F (x,t))) :=
    (h₁.tendsto t).mono_left nhdsWithin_le_nhds
  le_of_tendsto_of_tendsto tendsto_const_nhds h₂
    (eventually_mem_nhdsWithin.mono (fun s hs => hc s hs))

theorem smooth_affine_cut (m c : ℝ) : ContDiff ℝ ∞ (Cut.affine m c) :=
  (contDiff_snd.div_const _).add contDiff_const

#print axioms negDet_at_lower_level
#print axioms smooth_affine_cut
end Smooth

namespace Sources
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν} {F G : Scalar}

private theorem transfer_sign [IsFiniteMeasure ν] (model : p.Model)
    (h : ∀ x s, p.v x 0 ≤ s → G =ᶠ[𝓝 (x,s)] F)
    (h0 : ∀ x s, |x| ≤ 1 → s ≤ p.v x 0 → F =ᶠ[𝓝 (x,s)] (fun _ => 0))
    (hs : ∀ z ∉ slit, 0 ≤ composed F p.vPt z * lap (composed F p.vPt) z) :
    ∀ z, 0 ≤ composed G p.vPt z * lap (composed G p.vPt) z :=
  let he : composed G p.vPt = composed F p.vPt :=
    funext (fun z => (h z.1 (p.vPt z) (p.v_min model z.1 z.2)).eq_of_nhds)
  let hg (z : Point) : 0 ≤ composed F p.vPt z * lap (composed F p.vPt) z :=
    (em (z ∈ slit)).elim
      (fun hz =>
        let hv : p.vPt z ≤ p.v z.1 0 :=
          (p.vPt_eq z).le.trans_eq (congrArg (p.v z.1) (slit_iff.mp hz).2)
        let hf : composed F p.vPt z = 0 :=
          (h0 z.1 (p.vPt z) (slit_iff.mp hz).1 hv).eq_of_nhds
        by simp only [hf, zero_mul, le_refl])
      (hs z)
  he.symm ▸ hg

private theorem transfer_curvature (hg : ContDiff ℝ ∞ G)
    (h : ∀ x s, |x| ≤ 1 ∨ p.v x 0 ≤ s → G =ᶠ[𝓝 (x,s)] F)
    (h0 : ∀ x s, |x| ≤ 1 → s ≤ p.v x 0 → F =ᶠ[𝓝 (x,s)] (fun _ => 0))
    (hc : ∀ x s, p.v x 0 < s → 0 ≤ negDet F (x,s)) :
    ∀ x s, |x| ≤ 1 ∨ p.v x 0 ≤ s → 0 ≤ negDet G (x,s) :=
  let h₁ (x s) (hs : p.v x 0 < s) :=
    (hc x s hs).trans_eq (det_congr (h x s (.inr hs.le))).symm
  fun x s hd =>
    (lt_trichotomy s (p.v x 0)).elim
      (fun hs =>
        let hx := hd.resolve_right (not_le.mpr hs)
        let e := det_congr ((h x s hd).trans (h0 x s hx hs.le))
        (e.trans (det_constant _ _)).ge)
      (fun hs => hs.elim
        (fun e => e.symm ▸ negDet_at_lower_level hg (h₁ x))
        (h₁ x s))

theorem glued_chart [IsFiniteMeasure ν] {c H : ℝ} (model : p.Model)
    (hl : ∀ z : Point, |z.1| ≤ 1 ∨ p.v z.1 0 ≤ z.2 →
      ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ F w)
    (ha : ∀ z : Point, |z.1| ≤ 1 ∨ p.v z.1 0 ≤ z.2 → H ≤ |z.1| ∨ H ≤ z.2 →
      F =ᶠ[𝓝 z] Cut.affine (μ.real univ) c)
    (h0 : ∀ x s, |x| ≤ 1 → s ≤ p.v x 0 → F =ᶠ[𝓝 (x,s)] (fun _ => 0))
    (hc : ∀ x s, p.v x 0 < s → 0 ≤ negDet F (x,s))
    (hs : ∀ z ∉ slit, 0 ≤ composed F p.vPt z * lap (composed F p.vPt) z) :
    Nonempty (p.Chart c) :=
  let E := {z : Point | |z.1| ≤ 1 ∨ p.v z.1 0 ≤ z.2}
  let he : IsClosed E :=
    (isClosed_le continuous_fst.abs continuous_const).union
      (isClosed_le (model.cont.comp continuous_fst) continuous_snd)
  let ⟨G, hG, heq, hfar⟩ := smooth_glue he (smooth_affine_cut _ _) hl ha
  let h (x s : ℝ) (hz : |x| ≤ 1 ∨ p.v x 0 ≤ s) := heq (x,s) hz
  let hH : 0 < max 1 (H+1) := zero_lt_one.trans_le (le_max_left _ _)
  ⟨{ F := G
     smooth := hG
     zero := fun x s hx hv => (h x s (.inl hx)).trans (h0 x s hx hv)
     affine := ⟨_, hH, fun x s hd => hfar (x,s) <|
       hd.imp (fun hx => (le_max_right _ _).trans hx)
         (fun hy => (le_max_right _ _).trans hy)⟩
     curvature := transfer_curvature hG h h0 hc
     sign := transfer_sign model (fun x s hz => h x s (.inr hz)) h0 hs }⟩

#check @glued_chart
#print axioms glued_chart
end Sources
end
end LocalComparison
