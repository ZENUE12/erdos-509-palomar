module

public import Erdos509Proof.Comparison

@[expose] public section


/-!
A quantitative expansion for the logarithmic kernel in arbitrary planar directions.
All estimates are real and include explicit radii and constants.
-/

open Filter Set MeasureTheory CenteredExclusion
open scoped Topology
noncomputable section

namespace LocalComparison

namespace FarField

variable {u v : ℝ}

/-- Lower tangent estimate for a shifted factor. -/
lemma log_shift_low (hu : u ≤ 1 / 2) : -2 * u ^ 2 ≤ Real.log (1-u) + u :=
  have hp : 0 < 1-u := sub_pos.mpr (hu.trans_lt one_half_lt_one)
  have hlog := (Real.log_inv (1-u)).ge.trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hp))
  have haux : (1-u)⁻¹ = 1 + u + u^2/(1-u) := by field_simp; ring
  have hb := div_le_div_of_nonneg_left (sq_nonneg u) (half_pos zero_lt_one)
    (show 1 / 2 ≤ 1-u from by linarith only [hu])
  by linarith only [hlog, haux, hb]


lemma sq_one_sub_le (h : u^2 ≤ v) : (1-u)^2 ≤ 1 - 2*u + v :=
  by linarith only [h]


lemma log_sq (x : ℝ) : Real.log (x^2) = 2 * Real.log x :=
  (Real.log_pow _ _).trans (congrArg (fun n => n * Real.log x) (Nat.cast_ofNat (R := ℝ)))

lemma scaled_bound (hu : u ≤ 1 / 2) (h : u^2 ≤ v) :
    |Real.log (1-2*u+v)/2 + u| ≤ 2*v :=
  have hp : 0 < 1-u := sub_pos.mpr (hu.trans_lt one_half_lt_one)
  have hsq := sq_pos_of_ne_zero hp.ne'
  have hlo := (log_sq (1-u)).ge.trans (Real.log_le_log hsq (sq_one_sub_le h))
  have hhi := Real.log_le_sub_one_of_pos (hsq.trans_le (sq_one_sub_le h))
  abs_le.mpr (by constructor <;> linarith only [log_shift_low hu, h, hlo, hhi, sq_nonneg u])


variable {x y t w : ℝ}

lemma projection_sq (hr : 0 < x^2 + y^2) (t w : ℝ) :
    ((x*t+y*w) / (x^2+y^2))^2 ≤ (t^2+w^2)/(x^2+y^2) :=
  have h : (x*t+y*w)^2 ≤ (t^2+w^2)*(x^2+y^2) :=
    by linarith only [sq_nonneg (x*w-y*t)]
  (div_pow (x*t+y*w) (x^2+y^2) 2).trans_le
    ((div_le_iff₀ (sq_pos_of_ne_zero hr.ne')).mpr
      (h.trans_eq (by field_simp)))


lemma projection_le (hr : 0 < x^2+y^2) (hb : 4*(t^2+w^2) ≤ x^2+y^2) :
    |(x*t+y*w)/(x^2+y^2)| ≤ 1 / 2 :=
  have hv : (t^2+w^2)/(x^2+y^2) ≤ (1/2)^2 :=
    (div_le_iff₀ hr).mpr (by linarith only [hb])
  (sq_le_sq.mp ((projection_sq hr t w).trans hv)).trans_eq
    (abs_of_nonneg (half_pos zero_lt_one).le)


lemma ratio_identity (hr : 0 < x^2+y^2) (t w : ℝ) :
    ((x-t)^2+(y-w)^2)/(x^2+y^2) =
      1-2*((x*t+y*w)/(x^2+y^2))+(t^2+w^2)/(x^2+y^2) := by
  field_simp
  ring


lemma dist_sq_lower (hb : 4*(t^2+w^2) ≤ x^2+y^2) :
    (x^2+y^2)/4 ≤ (x-t)^2+(y-w)^2 :=
  by linarith only [hb, sq_nonneg (x-2*t), sq_nonneg (y-2*w)]

lemma dist_sq_pos (hr : 0 < x^2+y^2) (hb : 4*(t^2+w^2) ≤ x^2+y^2) :
    0 < (x-t)^2+(y-w)^2 :=
  (div_pos hr (zero_lt_four (α := ℝ))).trans_le (dist_sq_lower hb)


/-- R1 §6.1. A source inside half the field point's distance admits a
first-order expansion, with error at most twice the squared relative distance. -/
theorem kernel_expansion (hr : 0 < x^2+y^2) (hb : 4*(t^2+w^2) ≤ x^2+y^2) :
    |logKernel (x-t) w y - Real.log (x^2+y^2)/2 + (x*t+y*w)/(x^2+y^2)| ≤
      2*((t^2+w^2)/(x^2+y^2)) :=
  have hu := (le_abs_self _).trans (projection_le hr hb)
  have hlog := (Real.log_div (dist_sq_pos hr hb).ne' hr.ne').symm.trans
    (congrArg Real.log (ratio_identity hr t w))
  (congrArg (fun z => |z + (x*t+y*w)/(x^2+y^2)|)
    (((sub_div _ _ (2 : ℝ)).symm).trans
      (congrArg (fun z => z/2) hlog))).trans_le (scaled_bound hu (projection_sq hr t w))


variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X W : α → ℝ} {A : ℝ}

lemma measurable_kernel (hx : Measurable X) (hw : Measurable W) (x y : ℝ) :
    Measurable (fun a => logKernel (x-X a) (W a) y) :=
  (((measurable_const.sub hx).pow_const 2).add
    ((measurable_const.sub hw).pow_const 2)).log.div_const 2

lemma coord_bound (ht : |t| ≤ A) (hw : |w| ≤ A) :
    t^2+w^2 ≤ 2*A^2 :=
  (add_le_add (sq_le_sq.mpr (ht.trans (le_abs_self _)))
    (sq_le_sq.mpr (hw.trans (le_abs_self _)))).trans_eq (two_mul _).symm

lemma half_radius (hb : 8*A^2 ≤ x^2+y^2) (ht : |t| ≤ A) (hw : |w| ≤ A) :
    4*(t^2+w^2) ≤ x^2+y^2 :=
  by linarith only [hb, coord_bound ht hw]


lemma kernel_bound (hr : 0 < x^2+y^2) (hb : 4*(t^2+w^2) ≤ x^2+y^2) :
    |logKernel (x-t) w y - Real.log (x^2+y^2)/2| ≤ 1 :=
  have hu := abs_le.mp (projection_le hr hb)
  have h := abs_le.mp (kernel_expansion hr hb)
  have hv : (t^2+w^2)/(x^2+y^2) ≤ 1/4 := (div_le_iff₀ hr).mpr (by linarith only [hb])
  abs_le.mpr (by constructor <;> linarith only [hu.1, hu.2, h.1, h.2, hv])


variable [IsFiniteMeasure μ]

theorem kernel_integrable_far (hx : Measurable X) (hw : Measurable W)
    (hA : ∀ᵐ a ∂μ, |X a| ≤ A ∧ |W a| ≤ A)
    (hr : 0 < x^2+y^2) (hb : 8*A^2 ≤ x^2+y^2) :
    Integrable (fun a => logKernel (x-X a) (W a) y) μ :=
  Integrable.of_bound (measurable_kernel hx hw x y).aestronglyMeasurable
    (1 + |Real.log (x^2+y^2)/2|) (hA.mono (fun _ h =>
      (norm_le_norm_sub_add _ (Real.log (x^2+y^2)/2)).trans
        (add_le_add_left (kernel_bound hr (half_radius hb h.1 h.2)) _)))

#print axioms kernel_expansion
#print axioms kernel_integrable_far

end FarField
end LocalComparison

end

