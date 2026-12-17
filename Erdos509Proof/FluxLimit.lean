module

public import Erdos509Proof.BoundaryFlux

@[expose] public section


/-! Cancellation of the divergent common term in the flux of two logarithmic fields. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section

private def remBound (A B c t : ℝ) :=
  A/t + B * (Real.log t/t + |c|/t + (A/t)/t)

private lemma remBound_lim (A B c : ℝ) :
    Tendsto (remBound A B c) atTop (𝓝 0) := by
  have h (C : ℝ) : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlog : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht := (h A).add (((hlog.add (h |c|)).add ((h A).div_atTop tendsto_id)).const_mul B)
  unfold remBound
  simpa only [add_zero, mul_zero, id_eq] using ht

private lemma tail_estimate {F P x r A B c : ℝ}
    (hr : 1 ≤ r) (ha : 0 < A) (_hb : 0 < B)
    (hx : |x| ≤ r) (hf : |F-Real.log r-c| ≤ A/r) (hp : |P-x/r^2| ≤ B/r^2) :
    |F*P-(Real.log r+c)*(x/r^2)| ≤ remBound A B c r / r := by
  have hr0 := zero_lt_one.trans_le hr
  have hF : |F| ≤ Real.log r + |c| + A/r := by
    rw [abs_le] at hf ⊢
    constructor <;> linarith only [hf.1,hf.2,Real.log_nonneg hr, le_abs_self c,neg_le_abs c]
  rw [show F*P-(Real.log r+c)*(x/r^2) =
    (F-Real.log r-c)*(x/r^2)+F*(P-x/r^2) by ring]
  have hterm : |x/r^2| ≤ r/r^2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg r)]
    exact div_le_div_of_nonneg_right hx (sq_nonneg _)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hf hterm (abs_nonneg _) (by positivity))
    (mul_le_mul hF hp (abs_nonneg _) (abs_nonneg F |>.trans hF))).trans_eq ?_
  unfold remBound
  field_simp

def ComponentGrad (P X : Scalar) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : Point, R ≤ rad z →
    |P z - X z / rad z ^ 2| ≤ C / rad z ^ 2

variable {P Q F H U V X : Scalar} {c d : ℝ}

lemma TailGradient.left (h : TailGradient H) : ComponentGrad (Dx H) Prod.fst := by
  obtain ⟨C,R,hC,hR,h⟩ := h
  exact ⟨C,R,hC,hR,fun z hz => (h z hz).1⟩

lemma TailGradient.right (h : TailGradient H) : ComponentGrad (Dy H) Prod.snd := by
  obtain ⟨C,R,hC,hR,h⟩ := h
  exact ⟨C,R,hC,hR,fun z hz => (h z hz).2⟩

lemma ComponentGrad.lead (hp : ComponentGrad P X) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, ∀ z : Point, A ≤ rad z → |P z - 1 * (X z / rad z ^ 2)| ≤ ε / rad z := by
  obtain ⟨C,R,hC,hR,h⟩ := hp
  refine ⟨max R (C/ε),fun z hz => ?_⟩
  obtain ⟨hr,hd⟩ := max_le_iff.mp hz
  have ht := hR.trans_le hr
  rw [one_mul]
  refine (h z hr).trans ?_
  rw [div_le_iff₀ he] at hd
  field_simp
  exact hd

private lemma prod_lead (hx : ∀ z, |X z| ≤ rad z)
    (hf : TailValue F c) (hp : ComponentGrad P X) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, ∀ z : Point, A ≤ rad z →
      |F z * P z - (Real.log (rad z) + c) * (X z / rad z^2)| ≤ ε / rad z := by
  obtain ⟨A,R,hA,_,hF⟩ := hf
  obtain ⟨B,S,hB,_,hP⟩ := hp
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((remBound_lim A B c).eventually (gt_mem_nhds he))
  refine ⟨max (max R S) (max T 1),fun z hz => ?_⟩
  simp only [max_le_iff] at hz
  exact (tail_estimate hz.2.2 hA hB (hx z) (hF z hz.1.1) (hP z hz.1.2)).trans
    (div_le_div_of_nonneg_right (hT _ hz.2.1).le (rad_nonneg _))

lemma diff_lead (hx : ∀ z, |X z| ≤ rad z) (hf : TailValue F c)
    (hp : ComponentGrad P X) (hu : TailValue U d) (hq : ComponentGrad Q X)
    (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, ∀ z : Point, A ≤ rad z →
      |(F z * P z - U z * Q z) - (c-d)*(X z / rad z^2)| ≤ ε / rad z := by
  obtain ⟨R,hR⟩ := prod_lead hx hf hp (ε/2) (half_pos he)
  obtain ⟨S,hS⟩ := prod_lead hx hu hq (ε/2) (half_pos he)
  refine ⟨max R S,fun z hz => ?_⟩
  obtain ⟨hr,hs⟩ := max_le_iff.mp hz
  have ha := abs_le.mp (hR z hr)
  have hb := abs_le.mp (hS z hs)
  rw [show ε/2/rad z = ε/rad z/2 by ring] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

lemma edges_sub (hP : Continuous P) (hQ : Continuous Q)
    (hU : Continuous U) (hV : Continuous V) (R : ℝ) :
    edges (fun z => P z - U z) (fun z => Q z - V z) R = edges P Q R - edges U V R := by
  have key (A B : Scalar) (ha : Continuous A) (hb : Continuous B) :
      side (fun z => A z - B z) R = side A R - side B R := by
    unfold side
    rw [← integral_sub (side_cont ha R).integrableOn_Icc (side_cont hb R).integrableOn_Icc]
    exact integral_congr_ae (Eventually.of_forall (fun t => sub_sub_sub_comm ..))
  unfold edges
  rw [add_sub_add_comm]
  exact congrArg₂ (· + ·) (key P U hP hU) (key (Q ∘ Prod.swap) (V ∘ Prod.swap)
    (hQ.comp continuous_swap) (hV.comp continuous_swap))

theorem massFlux_limit (hh : ContDiff ℝ 1 H) (hH : TailGradient H) :
    Tendsto (massFlux H) atTop (𝓝 (2 * Real.pi)) := by
  change Tendsto (edges (Dx H) (Dy H)) atTop _
  simpa only [mul_one] using edges_tendsto (c := 1) hH.left.lead hH.right.lead
    (continuous_Dx hh) (continuous_Dy hh)

theorem flux_difference (hf : Continuous F) (hh : ContDiff ℝ 1 H)
    (hu : Continuous U) (hv : ContDiff ℝ 1 V) (hF : TailValue F c) (hH : TailGradient H)
    (hU : TailValue U d) (hV : TailGradient V) :
    Tendsto (fun R => flux F H R - flux U V R) atTop (𝓝 (2 * Real.pi * (c-d))) := by
  have hx : Continuous (fun z => F z * Dx H z) := hf.mul (continuous_Dx hh)
  have hy : Continuous (fun z => F z * Dy H z) := hf.mul (continuous_Dy hh)
  have kx : Continuous (fun z => U z * Dx V z) := hu.mul (continuous_Dx hv)
  have ky : Continuous (fun z => U z * Dy V z) := hu.mul (continuous_Dy hv)
  have h := edges_tendsto (c := c-d) (P := fun z => F z * Dx H z - U z * Dx V z)
    (Q := fun z => F z * Dy H z - U z * Dy V z)
    (diff_lead rad_fst hF hH.left hU hV.left) (diff_lead rad_snd hF hH.right hU hV.right)
    (hx.sub kx) (hy.sub ky)
  exact h.congr' (Eventually.of_forall (edges_sub hx hy kx ky))

#print axioms massFlux_limit
#print axioms flux_difference
end
end LocalComparison.Smooth
