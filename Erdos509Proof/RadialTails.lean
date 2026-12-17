module

public import Erdos509Proof.FluxLimit

@[expose] public section


/-!
The radial estimates uniform over any bounded set of centers. The two partial
derivative errors are coordinates of a single difference of complex reciprocals.
-/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources
open scoped ContDiff
noncomputable section

def asComplex (z : Point) : ℂ := ⟨z.1,z.2⟩

lemma asComplex_cont : Continuous asComplex := Complex.equivRealProdCLM.symm.continuous

lemma asComplex_norm (z : Point) : ‖asComplex z‖ = rad z := by
  simp only [asComplex, Complex.norm_def, Complex.normSq_apply, rad, sq]

lemma asComplex_sub (z p : Point) : asComplex (z-p) = asComplex z - asComplex p := rfl

lemma rad_sub_reverse (z p : Point) : |rad (z-p) - rad z| ≤ rad p := by
  have h := abs_norm_sub_norm_le (asComplex (z-p)) (asComplex z)
  rwa [asComplex_norm, asComplex_norm, asComplex_sub, sub_right_comm, sub_self, zero_sub,
    norm_neg, asComplex_norm] at h

lemma rad_sub_lower (z p : Point) : rad z - rad p ≤ rad (z-p) := by
  linarith only [(abs_le.mp (rad_sub_reverse z p)).1]

variable {r M : ℝ} {p z : Point}

private lemma log_tail {u v : ℝ} (hm : 0 < M) (hu : 0 < u) (h : 2*M ≤ u)
    (hv : |v-u| ≤ M) : |Real.log v - Real.log u| ≤ 2*M/u := by
  obtain ⟨ha,hb⟩ := abs_le.mp hv
  have hv' : 0 < v := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv' hu)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hu hv')
  rw [Real.log_div hv'.ne' hu.ne'] at h1
  rw [Real.log_div hu.ne' hv'.ne'] at h2
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub]
    refine h2.trans ?_
    rw [div_sub_one hv'.ne', div_le_div_iff₀ hv' hu]
    nlinarith only [mul_le_mul_of_nonneg_right (show u-v ≤ M by linarith) hu.le,
      mul_le_mul_of_nonneg_left (show u ≤ 2*v by linarith) hm.le]
  · refine h1.trans ?_
    rw [div_sub_one hu.ne']
    exact div_le_div_of_nonneg_right (by linarith) hu.le

lemma softLog_tail (hr : 0 < r) (hm : 0 < M) (hp : rad p ≤ M)
    (hz : 2*(M+r) ≤ rad z) :
    |softLog r p z - Real.log (rad z)| ≤ 2*M / rad z ∧
    |Dx (softLog r p) z - z.1 / rad z^2| ≤ 2*M / rad z^2 ∧
    |Dy (softLog r p) z - z.2 / rad z^2| ≤ 2*M / rad z^2 := by
  have h0 : 0 < rad z := by linarith
  have hh : r ≤ rad (z-p) := by linarith only [rad_sub_lower z p, hz, hp, hm, hr]
  have h1 := hr.trans_le hh
  obtain ⟨hx,hy,_⟩ := softLog_outside hr p z hh
  refine ⟨?_,?_⟩
  · rw [softLog_out hr p z hh]
    exact log_tail hm h0 (by linarith) ((rad_sub_reverse z p).trans hp)
  have hn : ‖(asComplex (z-p))⁻¹ - (asComplex z)⁻¹‖ ≤ 2*M / rad z^2 := by
    have hz0 : asComplex z ≠ 0 := norm_pos_iff.mp ((asComplex_norm z).symm ▸ h0)
    have hz1 : asComplex (z-p) ≠ 0 := norm_pos_iff.mp ((asComplex_norm _).symm ▸ h1)
    rw [inv_sub_inv hz1 hz0, norm_div, norm_mul, asComplex_norm, asComplex_norm,
      asComplex_sub, sub_sub_cancel, asComplex_norm, div_le_div_iff₀
        (mul_pos h1 h0) (sq_pos_of_pos h0)]
    have hu : rad z ≤ 2 * rad (z-p) := by linarith only [rad_sub_lower z p,hp,hz,hr]
    have hk := mul_le_mul_of_nonneg_right (mul_le_mul hp hu h0.le hm.le) h0.le
    linarith only [hk]
  have ht := (Complex.abs_re_le_norm _).trans hn
  have ht' := (Complex.abs_im_le_norm _).trans hn
  simp only [Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im,
    Complex.normSq_eq_norm_sq, asComplex_norm, neg_div, neg_sub_neg] at ht ht'
  rw [hx,hy,sqDist_rad]
  exact ⟨ht, (abs_sub_comm ..).trans_le ht'⟩

lemma softLog_tailValue (hr : 0 < r) (p : Point) : TailValue (softLog r p) 0 := by
  have hm : 0 < rad p + 1 := add_pos_of_nonneg_of_pos (rad_nonneg p) zero_lt_one
  refine ⟨2*(rad p + 1), 2*(rad p+1+r), by positivity, by positivity, fun z hz => ?_⟩
  rw [sub_zero]
  exact (softLog_tail hr hm (lt_add_one _).le hz).1

lemma softLog_tailGradient (hr : 0 < r) (p : Point) : TailGradient (softLog r p) := by
  have hm : 0 < rad p + 1 := add_pos_of_nonneg_of_pos (rad_nonneg p) zero_lt_one
  exact ⟨2*(rad p + 1), 2*(rad p+1+r), by positivity, by positivity,
    fun z hz => (softLog_tail hr hm (lt_add_one _).le hz).2⟩

#print axioms softLog_tail
end
end LocalComparison.Smooth
