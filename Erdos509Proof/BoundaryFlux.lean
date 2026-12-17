module

public import Erdos509Proof.RadialLog
public import Erdos509Proof.GreenPair
import all Mathlib.Basic.Real.Basic

@[expose] public section


/-! The flux of a vector field whose leading term is c times the radial log gradient. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section

def LeadX (P : Scalar) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ z : Point, A ≤ rad z →
    |P z - c * (z.1 / rad z ^ 2)| ≤ ε / rad z

def LeadY (Q : Scalar) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ z : Point, A ≤ rad z →
    |Q z - c * (z.2 / rad z ^ 2)| ≤ ε / rad z

def side (P : Scalar) (R : ℝ) := ∫ t in Icc (-R) R, P (R,t) - P (-R,t)
def baseSide (c R t : ℝ) := (2*c) * (R / (R^2+t^2))

variable {R c : ℝ} {P Q : Scalar}

lemma baseSide_cont (c : ℝ) (hR : 0 < R) : Continuous (baseSide c R) :=
  continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id'.pow 2))
    (fun t => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg t)).ne'))

lemma baseSide_integral (c : ℝ) (hR : 0 < R) :
    (∫ t in Icc (-R) R, baseSide c R t) = Real.pi * c := by
  have hd (t : ℝ) : HasDerivAt (fun s => 2*c * Real.arctan (s/R)) (baseSide c R t) t := by
    apply ((((hasDerivAt_id' t).div_const R).arctan).const_mul (2*c)).congr_deriv
    unfold baseSide
    field_simp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hR.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((baseSide_cont c hR).intervalIntegrable ..)]
  rw [neg_div, div_self hR.ne', Real.arctan_neg, Real.arctan_one]
  ring

lemma side_cont (hp : Continuous P) (R : ℝ) :
    Continuous (fun t => P (R,t) - P (-R,t)) :=
  (hp.comp (continuous_const.prodMk continuous_id')).sub
    (hp.comp (continuous_const.prodMk continuous_id'))

lemma LeadX.tendsto (h : LeadX P c) (hp : Continuous P) :
    Tendsto (side P) atTop (𝓝 (Real.pi * c)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨A,hA⟩ := h (ε/8) (by positivity)
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (0:ℝ)] with R hAR hR
  have herr (t : ℝ) : |P (R,t) - P (-R,t) - baseSide c R t| ≤ 2*(ε/8/R) := by
    have h0 : R ≤ rad (R,t) := (le_abs_self R).trans (rad_fst _)
    have h1 : R ≤ rad (-R,t) := by simpa [abs_of_pos hR] using rad_fst (-R,t)
    have ha := (hA (R,t) (hAR.trans h0)).trans
      (div_le_div_of_nonneg_left (by positivity) hR h0)
    have hb := (hA (-R,t) (hAR.trans h1)).trans
      (div_le_div_of_nonneg_left (by positivity) hR h1)
    simp only [softRad_sq, neg_sq, neg_div, mul_neg] at ha hb
    unfold baseSide
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  rw [Real.dist_eq, side, ← baseSide_integral c hR,
    ← integral_sub ((side_cont hp R).integrableOn_Icc) ((baseSide_cont c hR).integrableOn_Icc),
    ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
    (fun t _ => (Real.norm_eq_abs _).trans_le (herr t))) ?_
  rw [Real.volume_real_Icc_of_le (neg_le_self hR.le)]
  field_simp
  linarith

lemma LeadY.swap (h : LeadY Q c) : LeadX (fun z => Q z.swap) c := by
  intro ε he
  obtain ⟨A,hA⟩ := h ε he
  refine ⟨A,fun z hz => ?_⟩
  have hrad : rad z.swap = rad z := by simp [rad, add_comm]
  simpa only [hrad, Prod.snd_swap] using hA z.swap (hrad.symm ▸ hz)

theorem edges_tendsto (hx : LeadX P c) (hy : LeadY Q c) (hp : Continuous P) (hq : Continuous Q) :
    Tendsto (edges P Q) atTop (𝓝 (2 * Real.pi * c)) := by
  have ht := (hx.tendsto hp).add (hy.swap.tendsto (hq.comp continuous_swap))
  rw [show Real.pi*c+Real.pi*c = 2*Real.pi*c by ring] at ht
  exact ht

#print axioms edges_tendsto
end
end LocalComparison.Smooth
