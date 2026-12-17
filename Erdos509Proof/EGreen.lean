module

public import Erdos509Proof.EGreenFoci

@[expose] public section


/-! Harmonicity of the slit Green function from its two foci. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace LocalComparison.Smooth.Ellipse

variable {z : Point}

private lemma avoid_foci (hz : z ∉ slit) : z ≠ (1,0) ∧ z ≠ (-1,0) :=
  ⟨fun he => hz (he.symm ▸ slit_pos_one), fun he => hz (he.symm ▸ slit_neg_one)⟩

private lemma major_avg :
    major = fun w => (1/2:ℝ) * (focal 1 w + focal (-1) w) := by
  funext w
  unfold major
  ring

lemma major_lap (hz : z ∉ slit) :
    lap major z = major z / (focal 1 z * focal (-1) z) := by
  obtain ⟨hp,hn⟩ := avoid_foci hz
  have hu := focal_smooth hp
  have hv := focal_smooth hn
  have h1 := focal_pos hp
  have h2 := focal_pos hn
  rw [major_avg, lap_const_mul _ (hu.add hv), lap_add hu hv, focal_lap hp, focal_lap hn]
  field_simp
  ring

private lemma major_dot (hz : z ∉ slit) :
    Dx (focal 1) z * Dx (focal (-1)) z + Dy (focal 1) z * Dy (focal (-1)) z =
      (z.1^2 + z.2^2 - 1) / (focal 1 z * focal (-1) z) := by
  obtain ⟨hp,hn⟩ := avoid_foci hz
  rw [focal_x hp, focal_x hn, focal_y hp, focal_y hn,
    div_mul_div_comm, div_mul_div_comm, ← add_div]
  ring

private lemma average_density {F G : Scalar} (hf : ContDiffAt ℝ ∞ F z)
    (hg : ContDiffAt ℝ ∞ G z) :
    density (fun w => (1/2:ℝ)*(F w + G w)) z =
    (density F z + density G z + 2*(Dx F z * Dx G z + Dy F z * Dy G z))/4 := by
  have hd := diff_of_smooth (hf.add hg)
  rw [density, Dx_const_mul _ hd, Dy_const_mul _ hd,
    Dx_add (diff_of_smooth hf) (diff_of_smooth hg),
    Dy_add (diff_of_smooth hf) (diff_of_smooth hg)]
  unfold density
  ring

lemma major_density (hz : z ∉ slit) :
    density major z = (major z^2-1) / (focal 1 z * focal (-1) z) := by
  obtain ⟨hp,hn⟩ := avoid_foci hz
  have h1 := focal_pos hp
  have h2 := focal_pos hn
  rw [major_avg, average_density (focal_smooth hp) (focal_smooth hn),
    focal_density hp, focal_density hn, major_dot hz]
  field_simp
  linarith only [focal_sq 1 z, focal_sq (-1) z]

private lemma major_eq_cosh : major = fun w => Real.cosh (green w) :=
  funext (fun w => (cosh_green w).symm)

lemma green_density (hz : z ∉ slit) :
    density green z = 1 / (focal 1 z * focal (-1) z) := by
  have hc := major_density hz
  rw [major_eq_cosh, density_cosh (green_smooth hz), ← Real.sinh_sq] at hc
  apply mul_left_cancel₀ (sq_pos_of_pos (Real.sinh_pos_iff.mpr (green_pos hz))).ne'
  rw [hc, mul_one_div]

theorem green_harmonic (hz : z ∉ slit) : lap green z = 0 := by
  have h := major_lap hz
  rw [major_eq_cosh, lap_cosh (green_smooth hz), green_density hz, mul_one_div] at h
  exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left
    (Real.sinh_pos_iff.mpr (green_pos hz)).ne'

#print axioms green_density
#print axioms green_harmonic
end LocalComparison.Smooth.Ellipse
end
