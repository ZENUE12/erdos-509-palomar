module

public import Erdos509Proof.ColEllipse
public import Erdos509Proof.ColLap
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


/-!
The slit Green coordinate is the inverse hyperbolic cosine of the
semimajor axis of the ellipse with foci at ±1.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Ellipse

def focal (a : ℝ) : Scalar := fun z => rad (z - (a,0))
def major : Scalar := fun z => (focal 1 z + focal (-1) z) / 2
def green : Scalar := fun z => Real.arcosh (major z)

variable {a : ℝ} {z : Point}

lemma focal_sq (a : ℝ) (z : Point) : focal a z ^ 2 = (z.1-a)^2 + z.2^2 :=
  (rad_sq (z - (a,0))).trans (congrArg (fun y => (z.1-a)^2 + y^2) (sub_zero _))

lemma focal_nonneg (a : ℝ) (z : Point) : 0 ≤ focal a z := Real.sqrt_nonneg _

lemma focal_pos (hz : z ≠ (a,0)) : 0 < focal a z :=
  rad_pos (sub_ne_zero.mpr hz)

lemma focal_continuous (a : ℝ) : Continuous (focal a) :=
  Real.continuous_sqrt.comp
    (smooth_sqrad.continuous.comp (continuous_id.sub continuous_const))

lemma focal_smooth (hz : z ≠ (a,0)) : ContDiffAt ℝ ∞ (focal a) z :=
  (smooth_sqrad.contDiffAt.comp (f := fun w : Point => w - (a,0)) z
    (contDiffAt_id.sub contDiffAt_const)).sqrt (sqrad_pos (sub_ne_zero.mpr hz)).ne'

lemma focal_lower (a : ℝ) (z : Point) : |z.1-a| ≤ focal a z :=
  abs_x_le_rad (z-(a,0))

lemma focal_strict (a : ℝ) (hy : z.2 ≠ 0) : |z.1-a| < focal a z :=
  (sq_lt_sq.mp ((lt_add_of_pos_right ((z.1-a)^2) (sq_pos_of_ne_zero hy)).trans_eq
    (focal_sq a z).symm)).trans_eq (abs_of_nonneg (focal_nonneg _ _))

lemma major_continuous : Continuous major :=
  ((focal_continuous _).add (focal_continuous _)).div_const _


lemma major_ge (z : Point) : 1 ≤ major z :=
  have hp := abs_le.mp (focal_lower 1 z)
  have hn := abs_le.mp (focal_lower (-1) z)
  show 1 ≤ (focal 1 z + focal (-1) z)/2 from by linarith only [hp.1, hn.2]

lemma major_ge_abs (z : Point) : |z.1| ≤ major z :=
  have hp := abs_le.mp (focal_lower 1 z)
  have hn := abs_le.mp (focal_lower (-1) z)
  show |z.1| ≤ (focal 1 z + focal (-1) z)/2 from
    abs_le.mpr (by constructor <;> linarith only [hp.1,hp.2,hn.1,hn.2])

lemma major_strict (hz : z ∉ slit) : 1 < major z :=
  if hy : z.2 = 0 then
    have hx : 1 < |z.1| := lt_of_not_ge (fun hx => hz (slit_iff.mpr ⟨hx,hy⟩))
    hx.trans_le (major_ge_abs z)
  else
    have hp := abs_lt.mp (focal_strict 1 hy)
    have hn := abs_le.mp (focal_lower (-1) z)
    show 1 < (focal 1 z + focal (-1) z)/2 from by linarith only [hp.1, hn.2]

lemma slit_pos_one : ((1,0) : Point) ∈ slit :=
  slit_iff.mpr ⟨abs_one.le, rfl⟩

lemma slit_neg_one : ((-1,0) : Point) ∈ slit :=
  slit_iff.mpr ⟨(abs_neg (1:ℝ)).trans_le abs_one.le, rfl⟩

lemma major_smooth (hz : z ∉ slit) : ContDiffAt ℝ ∞ major z :=
  have hp : z ≠ (1,0) := fun he => hz (he.symm ▸ slit_pos_one)
  have hn : z ≠ (-1,0) := fun he => hz (he.symm ▸ slit_neg_one)
  ((focal_smooth hp).add (focal_smooth hn)).div_const _


lemma focal_axis (a x : ℝ) : focal a (x,0) = |x-a| :=
  by simp [focal, rad, Real.sqrt_sq_eq_abs]

lemma major_slit (hz : z ∈ slit) : major z = 1 :=
  have hx := abs_le.mp (slit_iff.mp hz).1
  have h0 := (slit_iff.mp hz).2
  have he : z = (z.1,0) := Prod.ext rfl h0
  (congrArg major he).trans (show (focal 1 (z.1,0) + focal (-1) (z.1,0))/2 = 1 from
    by rw [focal_axis, focal_axis, abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonneg (sub_nonneg.mpr hx.1)]
       ring)

lemma green_nonneg (z : Point) : 0 ≤ green z :=
  Real.arcosh_nonneg (major_ge z)

lemma green_pos (hz : z ∉ slit) : 0 < green z :=
  Real.arcosh_pos (major_strict hz)

lemma green_slit (hz : z ∈ slit) : green z = 0 :=
  (congrArg Real.arcosh (major_slit hz)).trans Real.arcosh_zero

lemma cosh_green (z : Point) : Real.cosh (green z) = major z :=
  Real.cosh_arcosh (major_ge z)

lemma green_smooth (hz : z ∉ slit) : ContDiffAt ℝ ∞ green z :=
  (Real.contDiffAt_arcosh (major_strict hz)).comp z (major_smooth hz)

lemma green_continuous : Continuous green :=
  Real.continuousOn_arcosh.comp_continuous major_continuous (fun z => major_ge z)

lemma green_physical (hz : z ∉ slit) : physical (z.1,green z) :=
  ⟨green_pos hz, (major_ge_abs z).trans_eq (cosh_green z).symm⟩


lemma green_abs (x y : ℝ) : green (x,|y|) = green (x,y) :=
  have hf (a : ℝ) : focal a (x,|y|) = focal a (x,y) :=
    by simp [focal, rad]
  congrArg Real.arcosh (congrArg (fun N : ℝ => N/2)
    (congrArg₂ (· + ·) (hf 1) (hf (-1))))

lemma focal_sum (z : Point) : focal 1 z + focal (-1) z = 2 * major z :=
  (mul_div_cancel₀ _ two_ne_zero).symm

lemma focal_diff (z : Point) :
    (focal (-1) z - focal 1 z) * major z = 2 * z.1 :=
  show (focal (-1) z - focal 1 z) * ((focal 1 z + focal (-1) z)/2) = 2*z.1 from
    by linarith only [focal_sq 1 z, focal_sq (-1) z]


lemma major_pos (z : Point) : 0 < major z := zero_lt_one.trans_le (major_ge z)

lemma focal_pair (z : Point) :
    focal 1 z = major z - z.1 / major z ∧ focal (-1) z = major z + z.1 / major z :=
  have h : (focal (-1) z - focal 1 z)/2 = z.1 / major z :=
    (eq_div_iff (major_pos z).ne').mpr (by linarith only [focal_diff z])
  by constructor <;> linarith only [focal_sum z, h]


lemma major_radius (z : Point) :
    major z ^ 2 + (z.1 / major z)^2 = z.1^2 + z.2^2 + 1 :=
  have hp := (congrArg (· ^ 2) (focal_pair z).1).symm.trans (focal_sq 1 z)
  have hn := (congrArg (· ^ 2) (focal_pair z).2).symm.trans (focal_sq (-1) z)
  by linarith only [hp, hn]

lemma height (z : Point) :
    z.2^2 = (Real.sinh (green z))^2 * (1 - (z.1/Real.cosh (green z))^2) :=
  have hu : major z * (z.1 / major z) = z.1 := mul_div_cancel₀ _ (major_pos z).ne'
  have hs : Real.sinh (green z)^2 = major z^2 - 1 :=
    (Real.sinh_sq _).trans (congrArg (fun r => r^2-1) (cosh_green z))
  have he : z.2^2 = (major z^2-1) * (1 - (z.1/major z)^2) :=
    by linarith only [major_radius z, congrArg (· ^ 2) hu]
  he.trans (congrArg₂ (fun r u => r * (1-(z.1/u)^2)) hs.symm (cosh_green z).symm)

#print axioms green_continuous
#print axioms green_smooth
#print axioms height

end LocalComparison.Smooth.Ellipse

end

