module

public import Erdos509Proof.Target
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-! A separate sharpness check for the uniform constant at unit scale.
A monic iteration compresses a real segment of length arbitrarily near 4
into the unit disk. Every covering family projects to an interval cover. -/
namespace Erdos509
open Polynomial MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem interval_poly {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ 1 ≤ p.natDegree ∧
      ∀ x : ℝ, |x| ≤ 2*a → ∃ t : ℝ, p.eval (x:ℂ) = t ∧ |t| ≤ 2*a^(n+1) := by
  induction n with
  | zero =>
    refine ⟨X,monic_X,by simp,fun x hx => ⟨x,eval_X,?_⟩⟩
    simpa using hx
  | succ n ih =>
    obtain ⟨p,hp,hdeg,hx⟩ := ih
    have hp2 : 1 ≤ (p^2).natDegree := by rw [natDegree_pow]; omega
    have hd : 0 < (p^2).degree := natDegree_pos_iff_degree_pos.mp hp2
    refine ⟨p^2 - C ((2*a^(n+2):ℝ) : ℂ), (hp.pow 2).sub_of_left
      (degree_C_le.trans_lt hd), by rwa [natDegree_sub_C],?_⟩
    intro x h
    obtain ⟨t,ht,ht'⟩ := hx x h
    refine ⟨t^2-2*a^(n+2),?_,?_⟩
    · rw [eval_sub,eval_pow,eval_C,ht,Complex.ofReal_sub,Complex.ofReal_pow]
    have ht2 : t^2 ≤ 4*a^(n+2) := by
      calc
        t^2 = |t|^2 := (sq_abs _).symm
        _ ≤ (2*a^(n+1))^2 := pow_le_pow_left₀ (abs_nonneg _) ht' _
        _ = 4*a^((n+1)*2) := by rw [pow_mul]; ring
        _ ≤ 4*a^(n+2) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ha.le ha'.le (by omega)) (by norm_num)
    exact abs_le.mpr ⟨by linarith only [sq_nonneg t],by linarith only [ht2]⟩

private theorem long_segment {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ p : ℂ[X], p.Monic ∧ 1 ≤ p.natDegree ∧
      ∀ x : ℝ, |x| ≤ 2*a → (x:ℂ) ∈ closedSublevel p 1 := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  obtain ⟨p,hp,hdeg,h⟩ := interval_poly ha ha' n
  refine ⟨p,hp,hdeg,?_⟩
  intro x hx
  obtain ⟨t,ht,ht'⟩ := h x hx
  change ‖p.eval (x:ℂ)‖ ≤ (1:ℝ)^p.natDegree
  rw [one_pow,ht,Complex.norm_real,Real.norm_eq_abs]
  have hn' : a^(n+1) ≤ a^n := pow_le_pow_of_le_one ha.le ha'.le (by omega)
  linarith only [ht',hn,hn']

theorem segment_radius {a : ℝ} (ha : 0 < a) {k : ℕ} (c : Fin k → ℂ) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i)
    (h : ∀ x : ℝ, |x| ≤ 2*a → ∃ i, (x:ℂ) ∈ Metric.closedBall (c i) (r i)) :
    2*a ≤ ∑ i, r i := by
  let J := fun i => Icc ((c i).re-r i) ((c i).re+r i)
  have hc : IsCompact (⋃ i, J i) := isCompact_iUnion (fun _ => isCompact_Icc)
  have hs : Icc (-(2*a)) (2*a) ⊆ ⋃ i, J i := by
    intro x hx
    obtain ⟨i,hi⟩ := h x (abs_le.mpr hx)
    rw [Metric.mem_closedBall,dist_eq_norm] at hi
    have hs := (Complex.abs_re_le_norm ((x:ℂ)-c i)).trans hi
    rw [Complex.sub_re, Complex.ofReal_re] at hs
    obtain ⟨hl,hu⟩ := abs_le.mp hs
    exact mem_iUnion.mpr ⟨i,⟨by linarith,by linarith⟩⟩
  have hvol (i : Fin k) : volume.real (J i) = 2*r i := by
    unfold J
    rw [Real.volume_real_Icc_of_le (by linarith [hr i])]
    ring
  have hh := (measureReal_mono hs (hc.measure_ne_top (μ := volume))).trans
    (measureReal_iUnion_fintype_le J)
  rw [Real.volume_real_Icc_of_le (by linarith)] at hh
  simp_rw [hvol] at hh
  rw [← Finset.mul_sum] at hh
  linarith only [hh]

/-- No smaller uniform constant, even with arbitrary finite index count
and a non-strict budget. -/
theorem unit_scale_sharp (C : ℝ) (hc : C < 2) :
    ∃ p : ℂ[X], p.Monic ∧ 1 ≤ p.natDegree ∧
      ∀ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ), (∀ i, 0 < r i) →
        (∀ z ∈ closedSublevel p 1, ∃ i, z ∈ Metric.closedBall (c i) (r i)) →
          C < ∑ i, r i := by
  obtain ⟨a,hl,hu⟩ := exists_between (show max 0 (C/2) < 1 from
    max_lt zero_lt_one (by linarith))
  obtain ⟨ha,hc'⟩ := max_lt_iff.mp hl
  obtain ⟨p,hp,hn,hi⟩ := long_segment ha hu
  exact ⟨p,hp,hn,fun _ c r hr h => lt_of_lt_of_le (by linarith only [hc'])
    (segment_radius ha c r hr (fun x hx => h _ (hi x hx)))⟩

#print axioms unit_scale_sharp
end
end Erdos509
