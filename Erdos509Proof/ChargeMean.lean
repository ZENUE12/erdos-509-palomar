module

public import Erdos509Proof.GreenCharge

@[expose] public section


/-!
The charge of a regularized pole raises the average of every potential in the
class. Reciprocity reduces this mean inequality to ordering two cutoffs.
-/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section

variable {G H F : Scalar} {r : ℝ}

theorem Charge.mean_lower (h : Charge G) (hr : 0 < r) (p : Point) :
    G p * (2 * Real.pi) ≤ pairing G (softLog r p) := by
  have hR := softLog_charge hr p
  have hpi := mul_pos zero_lt_two Real.pi_pos
  by_contra! hbad
  obtain ⟨b,hb,hbp⟩ := exists_between ((div_lt_iff₀ hpi).mpr hbad)
  obtain ⟨d,hd,hopen⟩ := Metric.mem_nhds_iff.mp
    (h.smooth.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hbp))
  let s := min d (r/2)
  have hs : 0 < s := lt_min hd (half_pos hr)
  have hsr : 2*s ≤ r := by linarith only [show s ≤ r/2 from min_le_right ..]
  have hu := softLog_charge hs p
  have h1 : b * (2 * Real.pi) ≤ pairing G (softLog s p) := by
    rw [← hu.mass, ← integral_const_mul]
    apply integral_mono (hu.int.const_mul b) (hu.int_mul h.smooth.continuous)
    intro z
    change b * lap (softLog s p) z ≤ G z * lap (softLog s p) z
    rcases lt_or_ge (rad (z-p)) s with hz|hz
    · have ht : dist z p < d := (rad_dist p z).trans_lt (hz.trans_le (min_le_left ..))
      have hgz : b < G z := hopen (Metric.mem_ball.mpr ht)
      exact mul_le_mul_of_nonneg_right hgz.le (hu.sign z)
    · simp only [(softLog_outside hs _ _ hz).2.2, mul_zero, le_refl]
  have h2 : pairing G (softLog s p) ≤ pairing G (softLog r p) := by
    rw [h.reciprocal hu, h.reciprocal hR]
    exact integral_mono (h.int_mul hu.smooth.continuous) (h.int_mul hR.smooth.continuous)
      (fun z => mul_le_mul_of_nonneg_right (softLog_cmp hr hs hsr p z) (h.sign z))
  exact ((div_lt_iff₀ hpi).mp hb).not_ge (h1.trans h2)

variable {n : ℕ}
def batch (F : Fin n → Scalar) (z : Point) := (∑ i, F i z) / (n:ℝ)

lemma batch_smooth {F : Fin n → Scalar} (h : ∀ i, ContDiff ℝ 2 (F i)) :
    ContDiff ℝ 2 (batch F) := (ContDiff.sum (f := F) (fun i _ => h i)).div_const _

lemma batch_x {F : Fin n → Scalar} (h : ∀ i, ContDiff ℝ 1 (F i)) :
    Dx (batch F) = batch (fun i => Dx (F i)) := by
  funext z
  have hx (i : Fin n) : HasDerivAt (fun x => F i (x,z.2)) (Dx (F i) z) z.1 :=
    hasDx ((h i).differentiable one_ne_zero z)
  exact ((HasDerivAt.fun_sum (u := Finset.univ) (A := fun i x => F i (x,z.2))
    (A' := fun i => Dx (F i) z) (fun i _ => hx i)).div_const (n:ℝ)).deriv

lemma batch_y {F : Fin n → Scalar} (h : ∀ i, ContDiff ℝ 1 (F i)) :
    Dy (batch F) = batch (fun i => Dy (F i)) := by
  funext z
  have hx (i : Fin n) : HasDerivAt (fun y => F i (z.1,y)) (Dy (F i) z) z.2 :=
    hasDy ((h i).differentiable one_ne_zero z)
  exact ((HasDerivAt.fun_sum (u := Finset.univ) (A := fun i y => F i (z.1,y))
    (A' := fun i => Dy (F i) z) (fun i _ => hx i)).div_const (n:ℝ)).deriv

lemma batch_lap {F : Fin n → Scalar} (h : ∀ i, ContDiff ℝ 2 (F i)) (z : Point) :
    lap (batch F) z = (∑ i, lap (F i) z) / (n:ℝ) := by
  unfold lap
  have h1 := fun i => diff_two_one (h i)
  rw [batch_x h1, batch_y h1, batch_x (F := fun i => Dx (F i)) (fun i => diff_two_x (h i)),
    batch_y (F := fun i => Dy (F i)) (fun i => diff_two_y (h i))]
  simp only [batch, Finset.sum_add_distrib, add_div]

lemma batch_estimate (hn : 0 < n) (g : Fin n → ℝ) {b c : ℝ} (h : ∀ i, |g i - c| ≤ b) :
    |(∑ i, g i) / (n:ℝ) - c| ≤ b := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 := (Finset.abs_sum_le_sum_abs (fun i => g i - c) Finset.univ).trans
    (Finset.sum_le_card_nsmul _ _ b (fun i _ => h i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at h1
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm b]
  exact h1

lemma pairing_batch {F : Fin n → Scalar} (h : ∀ i, Charge (F i)) (hg : Continuous G) :
    pairing G (batch F) = (∑ i, pairing G (F i)) / (n:ℝ) := by
  unfold pairing
  simp_rw [batch_lap (fun i => (h i).smooth), ← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ (f := fun i z => G z * lap (F i) z)
    (fun i _ => (h i).int_mul hg)]

#print axioms Charge.mean_lower
#print axioms pairing_batch
end
end LocalComparison.Smooth
