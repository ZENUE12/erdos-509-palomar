module

public import Erdos509Proof.ChargeMean

@[expose] public section


/-! Every trial bounds the regularized interaction of every finite family
in its zero set, using one cutoff radius independent of the family. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : Set Point} {r c : ℝ}

def poles (r : ℝ) (p : Fin n → Point) (i : Fin n) := softLog r (p i)

lemma poles_charge (hr : 0 < r) (hn : 0 < n) (p : Fin n → Point) :
    Charge (batch (poles r p)) := by
  obtain ⟨A,hA⟩ := (finite_range (fun i => rad (p i))).bddAbove
  let M := max A 1
  have hm : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  have hp (i : Fin n) : rad (p i) ≤ M :=
    (hA (mem_range_self i)).trans (le_max_left ..)
  have hs (i : Fin n) : ContDiff ℝ 2 (poles r p i) := softLog_smooth hr (p i)
  refine ⟨batch_smooth hs, ?_, ?_, ?_, ?_⟩
  · refine ⟨2*M, 2*(M+r), by positivity, by positivity, fun z hz => ?_⟩
    rw [sub_zero]
    exact batch_estimate hn _ (fun i => (softLog_tail hr hm (hp i) hz).1)
  · refine ⟨2*M, 2*(M+r), by positivity, by positivity, fun z hz => ?_⟩
    rw [batch_x (fun i => diff_two_one (hs i)), batch_y (fun i => diff_two_one (hs i))]
    exact ⟨batch_estimate hn _ (fun i => (softLog_tail hr hm (hp i) hz).2.1),
      batch_estimate hn _ (fun i => (softLog_tail hr hm (hp i) hz).2.2)⟩
  · intro z
    rw [batch_lap hs]
    exact div_nonneg (Finset.sum_nonneg (fun i _ => softLog_lap_nonneg hr _ _)) (by positivity)
  · refine ⟨r+M, fun z hz => ?_⟩
    rw [batch_lap hs, Finset.sum_eq_zero, zero_div]
    intro i _
    exact (softLog_outside hr (p i) z (by
      linarith only [rad_sub_lower z (p i), hp i, hz])).2.2

def interaction (r : ℝ) (p : Fin n → Point) := ∑ i, ∑ j, softLog r (p j) (p i)

lemma poles_pairing (hr : 0 < r) (hn : 0 < n) (p : Fin n → Point) :
    interaction r p * (2 * Real.pi) / ((n:ℝ)^2) ≤
      pairing (batch (poles r p)) (batch (poles r p)) := by
  have h := poles_charge hr hn p
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [pairing_batch (F := poles r p) (fun i => softLog_charge hr (p i)) h.smooth.continuous,
    sq, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hn'.le
  rw [interaction, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_right_comm]
  exact h.mean_lower hr (p i)

lemma Trial.interaction_bound (T : Trial S c) (hs : IsCompact S) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, 0 < n → ∀ p : Fin n → Point, (∀ i, p i ∈ S) →
      interaction r p ≤ -c * (n:ℝ)^2 := by
  obtain ⟨U,ho,hu,hf⟩ := T.flat
  obtain ⟨r,hr,hb⟩ := hs.exists_thickening_subset_open ho hu
  refine ⟨r,hr,fun n hn p hp => ?_⟩
  have hflat (z : Point) : T.f z * lap (batch (poles r p)) z = 0 := by
    by_cases hz : z ∈ U
    · exact mul_eq_zero_of_left (hf z hz) _
    rw [batch_lap (F := poles r p) (fun i => softLog_smooth hr (p i)), Finset.sum_eq_zero,
      zero_div, mul_zero]
    intro i _
    apply (softLog_outside hr (p i) z _).2.2
    by_contra! hn
    exact hz (hb (Metric.mem_thickening_iff.mpr ⟨p i, hp i, (rad_dist _ _).trans_lt hn⟩))
  have hle := (poles_pairing hr hn p).trans (T.energy_upper (poles_charge hr hn p) hflat)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)] at hle
  apply le_of_mul_le_mul_right _ (mul_pos zero_lt_two Real.pi_pos)
  linarith only [hle]

#print axioms Trial.interaction_bound
end
end LocalComparison.Smooth
