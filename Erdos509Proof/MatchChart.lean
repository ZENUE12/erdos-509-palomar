module

public import Erdos509Proof.MatchVertical

@[expose] public section


open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Sources
open Smooth

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : Sources μ ν}
    {c L H : ℝ} {S : Set Point}

namespace Chart

def build (a : p.Chart c) (hL : ∀ x : ℝ, |x| ≤ 1 → L ≤ p.v x 0)
    (hH : 0 < H) (e : Action.Exterior a.F H (μ.real univ) c) : Primitives a where
  Q := Action.Q L a.F
  B := Action.B L a.F
  sQ := Action.sQ L a.smooth
  sB := Action.sB L a.smooth
  dQ := Action.dQ L a.smooth
  dB := Action.dB L a.smooth
  zero := fun x _ hx hs =>
    have hz := Action.zero (hL x hx) hs (fun t => a.zero x t hx)
    ⟨hz.1,hz.2.1⟩
  tail := (e.tail L a.smooth hH).elim (fun C hC =>
    ⟨H+1,C,hH.trans (lt_add_one H),hC⟩)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem column (a : p.Chart c) (model : p.Model) (hp : p.Planar S)
    (hL : ∀ x : ℝ, |x| ≤ 1 → L ≤ p.v x 0)
    (hH : 0 < H) (e : Action.Exterior a.F H (μ.real univ) c) (x : ℝ) :
    (∫ y, (a.build hL hH e).Φ (x,y)) ≤ 0 :=
  let F := Action.J L a.F
  let g := fun t => F (x,t)
  let d := fun t => Dy F (x,t)
  let κ := fun t => Dy (Dy F) (x,t)
  have hF : ContDiff ℝ ∞ F := Action.sJ L a.smooth
  have hg : ∀ t, HasDerivAt g (d t) t :=
    fun t => hasDy (diff_of_smooth hF.contDiffAt (z := (x,t)))
  have hd : ∀ t, HasDerivAt d (κ t) t :=
    fun t => hasDy (diff_of_smooth (smooth_Dy hF).contDiffAt (z := (x,t)))
  have hk : Differentiable ℝ κ := fun t =>
    (hasDy (diff_of_smooth (smooth_Dy (smooth_Dy hF)).contDiffAt (z := (x,t)))).differentiableAt
  have hc : ∀ t, p.v x 0 ≤ t → 0 ≤ κ t :=
    fun t ht => (mul_nonneg zero_le_two (a.curvature x t (.inr ht))).trans_eq
      (Action.dy_dy_J L a.smooth (x,t)).symm
  have ht : ∃ M, ∀ t, M ≤ t → d t = d M :=
    ⟨H+1,fun t ht => sub_eq_zero.mp ((sub_eq_Dy (smooth_Dy hF) (x := x)
      (fun y hy => (e.vertical L a.smooth (z := (x,y))
        ((lt_add_one H).trans_le hy)).2.2) ht le_rfl).trans (mul_zero _))⟩
  have hu : Measurable (p.u x) := (hp.cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hv : Measurable (p.v x) := (p.v_column_continuous model x).measurable
  have hi := p.diff_integrable hp.hw x
  have hcmp := p.vertical_comparison hp.hm hp.hw x
  show (∫ y, g (p.u x y) - g (p.v x y)) ≤ 0 from
    (le_or_gt |x| 1).elim
      (fun hx =>
        have hz : ∀ t, t ≤ p.v x 0 → F =ᶠ[𝓝 (x,t)] (fun _ => 0) :=
          fun _ ht => (Action.zero (hL x hx) ht (fun s => a.zero x s hx)).2.2
        Action.smooth_clamp hg hd hk hc ht hu hv hi hcmp
          (fun s hs => (hz s hs).eq_of_nhds) (Dy_zero (hz _ le_rfl)))
      (fun hx => Action.smooth_transfer hg hd hk hc ht hu hv hi
        (p.exterior_lower hx) (p.v_min model x) hcmp
        (by rw [p.zero_column_integral hp.hm hp.hw hx.le, mul_zero]))

#print axioms build
#print axioms column
end Chart
end LocalComparison.Sources
end
