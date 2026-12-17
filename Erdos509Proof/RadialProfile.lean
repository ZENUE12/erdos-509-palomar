module

public import Erdos509Proof.GreenBox
public import Erdos509Proof.ColDeriv

@[expose] public section


/-!
A twice continuously differentiable regularization of a planar log.
The argument s is a squared distance and a is a squared cutoff radius.
-/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

private lemma positive_pow_deriv (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^(n+1)) (((n:ℝ)+1) * (max x 0)^n) x := by
  rcases lt_trichotomy x 0 with h|he|h
  · rw [max_eq_right h.le, zero_pow hn.ne', mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [max_eq_right ht.le]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero, max_self, zero_pow hn.ne', mul_zero]
    have ht : Tendsto (fun t : ℝ => (max t 0)^n) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa only [max_self, zero_pow hn.ne'] using
        (((continuous_id'.max continuous_const).pow n).tendsto (0:ℝ)
          (f := fun t : ℝ => max t 0 ^ n)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hne : t ≠ 0 := ht'
    simp only [zero_add, zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul]
    rcases le_total t 0 with ht0|ht0
    · simp [max_eq_right ht0, zero_pow hn.ne']
    · rw [max_eq_left ht0, pow_succ', inv_mul_cancel_left₀ hne]
  · rw [max_eq_left h.le]
    have hd := (hasDerivAt_id' x).pow (n+1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp only [max_eq_left ht.le, Pi.pow_apply]

lemma pos_cube_smooth : ContDiff ℝ 2 (fun t : ℝ => (max t 0)^3) := by
  have he (n : ℕ) (hn : 0 < n) : deriv (fun t : ℝ => (max t 0)^(n+1)) =
      fun x : ℝ => ((n:ℝ)+1) * (max x 0)^n :=
    funext fun x => (positive_pow_deriv n hn x).deriv
  have h2 : ContDiff ℝ 1 (fun t : ℝ => (max t 0)^2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (positive_pow_deriv 1 (by decide) x).differentiableAt, ?_⟩
    rw [he 1 (by decide)]
    fun_prop
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x => (positive_pow_deriv 2 (by decide) x).differentiableAt,
      fun heq => False.elim (by simp at heq), ?_⟩
  rw [he 2 (by decide)]
  exact contDiff_const.mul h2

def radQ (a s : ℝ) : ℝ := s + (max (a-s) 0)^3 / (3*a^2)
def radQ1 (a s : ℝ) : ℝ := 1 - (max (a-s) 0)^2 / a^2
def radQ2 (a s : ℝ) : ℝ := 2 * max (a-s) 0 / a^2
def weightQ (a s : ℝ) : ℝ := radQ1 a s / radQ a s
def dweightQ (a s : ℝ) : ℝ := (radQ2 a s * radQ a s - radQ1 a s ^ 2) / radQ a s ^ 2

variable {a s : ℝ}

lemma radQ_smooth (a : ℝ) : ContDiff ℝ 2 (radQ a) :=
  contDiff_id.add ((pos_cube_smooth.comp (contDiff_const.sub contDiff_id)).div_const _)

lemma radQ_deriv (a s : ℝ) : HasDerivAt (radQ a) (radQ1 a s) s := by
  have h := hasDerivAt_id' s
  have hd := h.add (((positive_pow_deriv 2 (by decide) (a-s)).comp s
    (h.const_sub a)).div_const (3*a^2))
  apply hd.congr_deriv
  simp only [radQ1, Nat.cast_ofNat]
  ring

lemma radQ1_deriv (a s : ℝ) : HasDerivAt (radQ1 a) (radQ2 a s) s := by
  have h := (((positive_pow_deriv 1 (by decide) (a-s)).comp s
    ((hasDerivAt_id' s).const_sub a)).div_const (a^2)).const_sub 1
  apply h.congr_deriv
  simp only [radQ2, Nat.cast_one, pow_one]
  ring

lemma radQ_ge (a s : ℝ) : s ≤ radQ a s :=
  le_add_of_nonneg_right (div_nonneg (pow_nonneg (le_max_right ..) _) (by positivity))

lemma radQ_zero (ha : 0 < a) : radQ a 0 = a/3 := by
  rw [radQ, sub_zero, max_eq_left ha.le]
  field_simp
  ring

lemma radQ1_bounds (ha : 0 < a) (hs : 0 ≤ s) : 0 ≤ radQ1 a s ∧ radQ1 a s ≤ 1 := by
  have h : max (a-s) 0 ≤ a := max_le (sub_le_self _ hs) ha.le
  unfold radQ1
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (pow_le_pow_left₀
    (le_max_right ..) h _)), sub_le_self _ (by positivity)⟩

lemma radQ_mono (ha : 0 < a) : MonotoneOn (radQ a) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (radQ_smooth a).continuous.continuousOn
    (fun s _ => (radQ_deriv a s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [(radQ_deriv a s).deriv]
  exact (radQ1_bounds ha (interior_subset hs)).1

lemma radQ_pos (ha : 0 < a) (hs : 0 ≤ s) : 0 < radQ a s := by
  have h := radQ_mono ha (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show s ∈ Ici 0 from hs) hs
  rw [radQ_zero ha] at h
  exact lt_of_lt_of_le (by positivity) h

lemma weightQ_deriv (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (weightQ a) (dweightQ a s) s := by
  apply ((radQ1_deriv a s).div (radQ_deriv a s) (radQ_pos ha hs).ne').congr_deriv
  simp only [dweightQ, pow_two]

lemma weightQ_subharmonic (ha : 0 < a) (hs : 0 ≤ s) :
    0 ≤ weightQ a s + s * dweightQ a s := by
  have hp := radQ_pos ha hs
  obtain ⟨h0,h1⟩ := radQ1_bounds ha hs
  have h2 : 0 ≤ radQ2 a s := div_nonneg (mul_nonneg zero_le_two
    (le_max_right ..)) (sq_nonneg _)
  have h3 := (mul_le_of_le_one_right hs h1).trans (radQ_ge a s)
  have hk := mul_le_mul_of_nonneg_right h3 h0
  unfold weightQ dweightQ
  field_simp
  linarith only [hk, mul_nonneg hs (mul_nonneg h2 hp.le)]

#print axioms weightQ_subharmonic
#print axioms radQ_smooth
end
end LocalComparison.Smooth
