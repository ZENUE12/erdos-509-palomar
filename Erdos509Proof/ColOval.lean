module

public import Erdos509Proof.ColFocus
public import Erdos509Proof.ColRepresentation
public import Erdos509Proof.EHighBase

@[expose] public section


/-!
From disk coordinates to the smooth level relation on the actual plane.
-/

open Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace LocalComparison.Smooth.Ellipse

open Joukowsky

namespace DiskParam

def point (z : Point) : Point :=
  (Real.exp (-green z) * (z.1 / Real.cosh (green z)),
   Real.exp (-green z) * (z.2 / Real.sinh (green z)))

variable {z : Point}

lemma normalized (hz : z ∉ slit) :
    (z.1 / Real.cosh (green z))^2 + (z.2 / Real.sinh (green z))^2 = 1 :=
  have hp := (Real.sinh_pos_iff.mpr (green_pos hz)).ne'
  by rw [div_pow z.2, height z, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp),
    add_sub_cancel]

lemma sqrad_point (hz : z ∉ slit) : sqrad (point z) = q (green z) :=
  have h := normalized hz
  by rw [sqrad, point, q_square, mul_pow, mul_pow, ← mul_add, h, mul_one]

lemma point_mem (hz : z ∉ slit) : point z ∈ closedUnit :=
  (sqrad_point hz).trans_le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) (green_nonneg z)))

lemma point_ne (hz : z ∉ slit) : point z ≠ 0 :=
  fun he =>
    have h : sqrad (point z) = 0 := (congrArg sqrad he).trans (by simp [sqrad])
    (q_strict (green z)).ne' ((sqrad_point hz).symm.trans h)


lemma exp_inv (t : ℝ) : Real.exp (-t) * Real.exp t = 1 :=
  by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma cosh_factor (t : ℝ) : 1 + q t = 2 * Real.exp (-t) * Real.cosh t :=
  (congrArg (1 + ·) (q_square t)).trans
    (by linear_combination -exp_inv t - 2 * Real.exp (-t) * Real.cosh_eq t)


lemma sinh_factor (t : ℝ) : 1 - q t = 2 * Real.exp (-t) * Real.sinh t :=
  (congrArg (1 - ·) (q_square t)).trans
    (by linear_combination -exp_inv t - 2 * Real.exp (-t) * Real.sinh_eq t)

lemma cancel {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (x : ℝ) :
    2*d*c*(d*(x/c))/(2*d^2) = x :=
  by field_simp

lemma J_point (hz : z ∉ slit) : J (point z) = z :=
  have hd := Real.exp_pos (-green z)
  have hx : (J (point z)).1 = z.1 :=
    (show (1+sqrad (point z))*(point z).1/(2*sqrad (point z)) =
        (2*Real.exp (-green z)*Real.cosh (green z)) * (point z).1 /
          (2*Real.exp (-green z)^2) from
      by rw [sqrad_point hz, cosh_factor, q_square]).trans
        (cancel hd (Real.cosh_pos _) _)
  have hy : (J (point z)).2 = z.2 :=
    (show (1-sqrad (point z))*(point z).2/(2*sqrad (point z)) =
        (2*Real.exp (-green z)*Real.sinh (green z)) * (point z).2 /
          (2*Real.exp (-green z)^2) from
      by rw [sqrad_point hz, sinh_factor, q_square]).trans
        (cancel hd (Real.sinh_pos_iff.mpr (green_pos hz)) _)
  Prod.ext hx hy


lemma scaled_x (a t x : ℝ) :
    4*a*q t*x/(1+q t) = 2*a*(Real.exp (-t)*(x/Real.cosh t)) :=
  have he := Real.exp_pos (-t)
  have hc := Real.cosh_pos t
  by rw [cosh_factor, q_square]
     field_simp
     ring

lemma factor_point (hz : z ∉ slit) (a : ℝ) :
    factor a (point z) = kernel a (z.1,green z) :=
  show 1 - 2*a*(Real.exp (-green z)*(z.1/Real.cosh (green z))) + a^2*sqrad (point z) =
    1 + a^2*q (green z) - 4*a*q (green z)*z.1/(1+q (green z)) from
    by rw [sqrad_point hz, scaled_x, sub_add_eq_add_sub]


lemma leading (m : ℝ) (hz : z ∉ slit) :
    -(m * (Real.log 2 + Real.log (sqrad (point z))/2)) = m * (green z - Real.log 2) :=
  have hlog := (congrArg Real.log (sqrad_point hz)).trans (Real.log_exp (-2*green z))
  by linear_combination -m/2 * hlog

end DiskParam
end LocalComparison.Smooth.Ellipse

namespace LocalComparison.Sources

open Smooth Smooth.Ellipse Smooth.Ellipse.DiskParam Smooth.Joukowsky

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

structure Contours (σ : Measure ℝ) : Prop where
  support : ∀ᵐ a ∂σ, |a| ≤ 1
  eval : ∀ z : Point, z ∉ slit → p.vPt z = level (μ.real univ) σ (z.1, green z)

theorem contours [IsFiniteMeasure ν] (h : p.Model) (hm : 0 < μ.real univ) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ p.Contours σ :=
  (p.disk_representation h hm).elim (fun σ hσ =>
    ⟨σ, hσ.1, hσ.2.1, fun z hz =>
      have hi : (∫ a, Real.log (factor a (point z)) ∂σ) =
          ∫ a, Real.log (kernel a (z.1,green z)) ∂σ :=
        integral_congr_ae (Eventually.of_forall (fun a =>
          congrArg Real.log (factor_point hz a)))
      (congrArg p.vPt (J_point hz).symm).trans
        ((hσ.2.2 _ (point_mem hz) (point_ne hz)).trans
          (congrArg₂ (· - ·) (leading _ hz) hi))⟩)

#print axioms contours

end LocalComparison.Sources

end

