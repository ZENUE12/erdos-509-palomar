module

public import Erdos509Proof.EHighMix

@[expose] public section


/-! A uniform choice of cutoff for a finite exterior law. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

private lemma choose_height (M : ℝ) {m η : ℝ} (hm : 0 < m) (hη : 0 < η) :
    ∃ T : ℝ, 2 < T ∧ Real.exp (-T) ≤ 1/4 ∧
      4*Real.exp (-T)*M ≤ η/(8*(T+1))*m := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun t : ℝ => t*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h3 : Tendsto (fun t : ℝ => 32*M*(t*Real.exp (-t) + Real.exp (-t)))
      atTop (𝓝 0) := by
    simpa using (h2.add h1).const_mul (32*M)
  obtain ⟨T,hT,hT1,hT2⟩ := ((eventually_gt_atTop (2:ℝ)).and
    ((h1.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).and
      (h3.eventually (gt_mem_nhds (mul_pos hη hm))))).exists
  refine ⟨T,hT,hT1.le,?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 8*(T+1))]
  linarith only [hT2]

theorem high_exists {m : ℝ} (hm : 0 < m) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hs : ∀ᵐ a ∂σ, |a| ≤ 1) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ T ρ : ℝ, High m σ η T ρ := by
  obtain ⟨T,hT,hd,hc⟩ := choose_height (σ.real univ) hm hη
  let d := η/(8*(T+1))
  have ht : 0 < 8*(T+1) := by linarith
  have hp : 0 < d := div_pos hη ht
  have hd1 : d < 1 := (div_lt_iff₀ ht).mpr (by linarith)
  have hd2 : d ≤ η/8 := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
  have he : d*(T+1) = η/8 := by
    have h0 : 0 < T+1 := by linarith
    unfold d
    field_simp
  have hb {t : ℝ} (h : T ≤ t) :
      Real.exp (-t) ≤ 1/4 ∧ 4*Real.exp (-t)*σ.real univ ≤ d*m := by
    have h' := Real.exp_le_exp.mpr (neg_le_neg h)
    exact ⟨h'.trans hd, (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4)) measureReal_nonneg).trans hc⟩
  have ha {z : Point} (hz : physical z) (h : T ≤ z.2) :=
    abs_le.mp (level_error σ hs hm hz (hb h).1 (hb h).2)
  refine ⟨T,1-d,hT,by linarith,by linarith,?_,?_,?_⟩
  · intro z hz h h'
    linarith only [(ha hz h).2, mul_le_mul_of_nonneg_left h' hp.le,he,hη,hd2]
  · obtain ⟨M,h1,h2⟩ := exists_gt (max (T+1) (3*η/d)) |>.imp
      (fun _ h => max_lt_iff.mp h)
    refine ⟨M,h1,?_⟩
    intro z hz h
    have h' := (div_lt_iff₀ hp).mp (h2.trans_le h)
    linarith only [(ha hz (by linarith)).1,h',hη,hd2]
  · intro z hz h
    refine tangent_nonneg σ hs hz (hb h).1 ?_
    rw [sub_sub_cancel]
    exact (hb h).2

#print axioms high_exists
#check @high_exists
end LocalComparison.Smooth.Ellipse
end
