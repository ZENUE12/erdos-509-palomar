module

public import Erdos509Proof.RadialProfile
import all Mathlib.Basic.Real.Basic

@[expose] public section


/-! Radial derivatives and nonnegative compactly supported Laplacian. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section

def sqDist (p z : Point) := (z.1-p.1)^2 + (z.2-p.2)^2
def softLog (r : ℝ) (p : Point) (z : Point) := Real.log (radQ (r^2) (sqDist p z)) / 2

lemma sqDist_nonneg (p z : Point) : 0 ≤ sqDist p z := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma sqDist_rad (p z : Point) : sqDist p z = rad (z-p)^2 :=
  (Real.sq_sqrt (sqDist_nonneg p z)).symm

lemma sqDist_symm (p z : Point) : sqDist p z = sqDist z p := by
  rw [sqDist, sqDist, sub_sq_comm z.1, sub_sq_comm z.2]

lemma rad_nonneg (z : Point) : 0 ≤ rad z := Real.sqrt_nonneg _
lemma softRad_sq (z : Point) : rad z ^ 2 = z.1^2 + z.2^2 := Real.sq_sqrt (by positivity)

lemma rad_fst (z : Point) : |z.1| ≤ rad z := by
  nlinarith only [sq_abs z.1, softRad_sq z, sq_nonneg z.2, rad_nonneg z, abs_nonneg z.1]

lemma rad_snd (z : Point) : |z.2| ≤ rad z := by
  nlinarith only [sq_abs z.2, softRad_sq z, sq_nonneg z.1, rad_nonneg z, abs_nonneg z.2]

lemma rad_dist (p z : Point) : dist z p ≤ rad (z-p) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (rad_fst _) (rad_snd _)

variable {r : ℝ}

lemma softLog_smooth (hr : 0 < r) (p : Point) : ContDiff ℝ 2 (softLog r p) := by
  have h : ContDiff ℝ 2 (sqDist p) := by unfold sqDist; fun_prop
  exact (((radQ_smooth (r^2)).comp h).log
    (fun z => (radQ_pos (sq_pos_of_pos hr) (sqDist_nonneg p z)).ne')).div_const 2

lemma softLog_symm (r : ℝ) (p z : Point) : softLog r p z = softLog r z p := by
  rw [softLog, softLog, sqDist_symm]

lemma softLog_le_outer (hr : 0 < r) (p z : Point) (h : rad (z-p) ≤ r) :
    softLog r p z ≤ Real.log r := by
  have he : sqDist p z ≤ r^2 := by rw [sqDist_rad]; gcongr; exact rad_nonneg _
  have hc := radQ_mono (sq_pos_of_pos hr) (mem_Ici.mpr (sqDist_nonneg p z))
    (mem_Ici.mpr (sq_nonneg r)) he
  have hq : radQ (r^2) (r^2) = r^2 := by simp [radQ]
  rw [hq] at hc
  have hl := Real.log_le_log (radQ_pos (sq_pos_of_pos hr) (sqDist_nonneg p z)) hc
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  unfold softLog
  linarith only [hl]

lemma softLog_ge_diag (hr : 0 < r) (p z : Point) :
    Real.log (r^2/3)/2 ≤ softLog r p z := by
  have hc := radQ_mono (sq_pos_of_pos hr) (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (sqDist_nonneg p z)) (sqDist_nonneg p z)
  rw [radQ_zero (sq_pos_of_pos hr)] at hc
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hc) zero_le_two

lemma softLog_diag (hr : 0 < r) (p : Point) : softLog r p p = Real.log (r^2/3)/2 := by
  simp [softLog, sqDist, radQ_zero (sq_pos_of_pos hr)]

lemma softLog_ge_log (r : ℝ) (p z : Point) (h : 0 < rad (z-p)) :
    Real.log (rad (z-p)) ≤ softLog r p z := by
  have hh : 0 < sqDist p z := by rw [sqDist_rad]; exact sq_pos_of_pos h
  change Real.log (Real.sqrt (sqDist p z)) ≤ Real.log (radQ (r^2) (sqDist p z)) / 2
  rw [Real.log_sqrt hh.le]
  exact div_le_div_of_nonneg_right (Real.log_le_log hh (radQ_ge ..)) zero_le_two

lemma radQ_out {s : ℝ} (h : r^2 ≤ s) :
    radQ (r^2) s = s ∧ radQ1 (r^2) s = 1 ∧ radQ2 (r^2) s = 0 := by
  simp [radQ, radQ1, radQ2, max_eq_right (sub_nonpos.mpr h)]

lemma softLog_out (hr : 0 < r) (p z : Point) (h : r ≤ rad (z-p)) :
    softLog r p z = Real.log (rad (z-p)) := by
  rw [softLog, sqDist_rad, (radQ_out (pow_le_pow_left₀ hr.le h 2)).1, Real.log_pow]
  norm_num

lemma softLog_cmp (hr : 0 < r) {s : ℝ} (hs : 0 < s) (hle : 2*s ≤ r) (p z : Point) :
    softLog s p z ≤ softLog r p z := by
  rcases le_total s (rad (z-p)) with h|h
  · rw [softLog_out hs p z h]
    exact softLog_ge_log _ _ _ (hs.trans_le h)
  · refine (softLog_le_outer hs p z h).trans (le_trans ?_ (softLog_ge_diag hr p z))
    have ht := Real.log_le_log (sq_pos_of_pos hs) (show s^2 ≤ r^2/3 from by
      nlinarith [sq_nonneg (r-2*s), mul_le_mul_of_nonneg_right hle hs.le])
    rw [Real.log_pow, Nat.cast_ofNat] at ht
    linarith

private lemma sq_x (p : Point) (x y : ℝ) :
    HasDerivAt (fun t => sqDist p (t,y)) (2*(x-p.1)) x := by
  apply ((((hasDerivAt_id' x).sub_const p.1).pow 2).add_const ((y-p.2)^2)).congr_deriv
  ring

private lemma sq_y (p : Point) (x y : ℝ) :
    HasDerivAt (fun t => sqDist p (x,t)) (2*(y-p.2)) y := by
  apply ((((hasDerivAt_id' y).sub_const p.2).pow 2).const_add ((x-p.1)^2)).congr_deriv
  ring

private lemma log_chain {f : ℝ → ℝ} {x d : ℝ} (hr : 0 < r)
    (hf : HasDerivAt f (2*d) x) (hs : 0 ≤ f x) :
    HasDerivAt (fun t => Real.log (radQ (r^2) (f t))/2)
      (d * weightQ (r^2) (f x)) x := by
  have h := ((radQ_deriv (r^2) (f x)).comp x hf).log
    (radQ_pos (sq_pos_of_pos hr) hs).ne'
  apply (h.div_const 2).congr_deriv
  simp only [weightQ, Function.comp_apply]
  ring

private lemma weight_chain {f : ℝ → ℝ} {x b : ℝ} (hr : 0 < r)
    (hf : HasDerivAt f (2*(x-b)) x) (hs : 0 ≤ f x) :
    HasDerivAt (fun t => (t-b) * weightQ (r^2) (f t))
      (weightQ (r^2) (f x) + 2 * (x-b)^2 * dweightQ (r^2) (f x)) x := by
  have h := (weightQ_deriv (sq_pos_of_pos hr) hs).comp x hf
  apply (((hasDerivAt_id' x).sub_const b).mul h).congr_deriv
  simp only [Function.comp_apply]
  ring

lemma softLog_dx (hr : 0 < r) (p z : Point) :
    Dx (softLog r p) z = (z.1-p.1) * weightQ (r^2) (sqDist p z) :=
  (log_chain hr (sq_x p z.1 z.2) (sqDist_nonneg p z)).deriv

lemma softLog_dy (hr : 0 < r) (p z : Point) :
    Dy (softLog r p) z = (z.2-p.2) * weightQ (r^2) (sqDist p z) :=
  (log_chain hr (sq_y p z.1 z.2) (sqDist_nonneg p z)).deriv

lemma softLog_lap (hr : 0 < r) (p z : Point) :
    lap (softLog r p) z =
      2 * (weightQ (r^2) (sqDist p z) + sqDist p z * dweightQ (r^2) (sqDist p z)) := by
  have hx : Dx (Dx (softLog r p)) z =
      weightQ (r^2) (sqDist p z) + 2*(z.1-p.1)^2*dweightQ (r^2) (sqDist p z) := by
    rw [show Dx (softLog r p) = fun a => (a.1-p.1)*weightQ (r^2) (sqDist p a)
      from funext (softLog_dx hr p)]
    exact (weight_chain hr (sq_x p z.1 z.2) (sqDist_nonneg p z)).deriv
  have hy : Dy (Dy (softLog r p)) z =
      weightQ (r^2) (sqDist p z) + 2*(z.2-p.2)^2*dweightQ (r^2) (sqDist p z) := by
    rw [show Dy (softLog r p) = fun a => (a.2-p.2)*weightQ (r^2) (sqDist p a)
      from funext (softLog_dy hr p)]
    exact (weight_chain hr (sq_y p z.1 z.2) (sqDist_nonneg p z)).deriv
  rw [lap, hx, hy]
  generalize (weightQ (r^2) (sqDist p z)) = u
  generalize (dweightQ (r^2) (sqDist p z)) = v
  rw [sqDist]
  ring

lemma softLog_lap_nonneg (hr : 0 < r) (p z : Point) : 0 ≤ lap (softLog r p) z := by
  rw [softLog_lap hr]
  exact mul_nonneg zero_le_two (weightQ_subharmonic (sq_pos_of_pos hr) (sqDist_nonneg p z))

lemma softLog_outside (hr : 0 < r) (p z : Point) (hh : r ≤ rad (z-p)) :
    Dx (softLog r p) z = (z.1-p.1) / sqDist p z ∧
    Dy (softLog r p) z = (z.2-p.2) / sqDist p z ∧ lap (softLog r p) z = 0 := by
  have h : r^2 ≤ sqDist p z := by rw [sqDist_rad]; exact pow_le_pow_left₀ hr.le hh _
  have hp := (sq_pos_of_pos hr).trans_le h
  obtain ⟨ha,hb,hc⟩ := radQ_out h
  rw [softLog_dx hr, softLog_dy hr, softLog_lap hr]
  simp only [weightQ, dweightQ, ha, hb, hc]
  constructor
  · ring
  constructor
  · ring
  · field_simp
    ring

#print axioms softLog_outside
#print axioms softLog_lap_nonneg
#print axioms softLog_smooth
end
end LocalComparison.Smooth
