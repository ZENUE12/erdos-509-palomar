module

public import Erdos509Proof.ColRegular

@[expose] public section


/-!
Global concave extensions of the logarithm on a ray. The convex-order input
is stated on all of ℝ, while the logarithm is only concave on each side.
-/

open Set MeasureTheory Filter CenteredExclusion
noncomputable section

namespace LocalComparison

namespace Exterior

def upperLine (r x : ℝ) := Real.log r + (x-r) * r⁻¹

def extension (δ x : ℝ) := upperLine (max δ x) x

variable {δ x r : ℝ}

lemma line_dominates (hr : 0 < r) (hx : 0 < x) :
    Real.log x ≤ upperLine r x :=
  have h := (Real.log_div hx.ne' hr.ne').ge.trans (Real.log_le_sub_one_of_pos (div_pos hx hr))
  have he : (x-r)*r⁻¹ = x/r - 1 :=
    by rw [← div_eq_mul_inv, sub_div, div_self hr.ne']
  sub_le_iff_le_add'.mp (h.trans_eq he.symm)


lemma extension_eq (h : δ ≤ x) : extension δ x = Real.log x :=
  by simp only [extension, upperLine, max_eq_right h, sub_self, zero_mul, add_zero]

lemma extension_dominated (hδ : 0 < δ) (hr : δ ≤ r) (x : ℝ) :
    extension δ x ≤ upperLine r x :=
  if h : δ ≤ x then (extension_eq h).trans_le (line_dominates (hδ.trans_le hr) (hδ.trans_le h))
  else
    have h' : x ≤ δ := le_of_not_ge h
    have h1 : Real.log δ ≤ Real.log r + (δ-r)*r⁻¹ := line_dominates (hδ.trans_le hr) hδ
    have h2 := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hδ hr) (sub_nonpos.mpr h')
    have h3 : (x-δ)*δ⁻¹ ≤ (x-δ)*r⁻¹ := by simpa only [one_div] using h2
    (congrArg (fun q => upperLine q x) (max_eq_left h')).trans_le
      ((add_le_add h1 h3).trans_eq
        (show Real.log r + (δ-r)*r⁻¹ + (x-δ)*r⁻¹ = Real.log r + (x-r)*r⁻¹ from by ring))


lemma extension_concave (hδ : 0 < δ) (s : ℝ) :
    ConcaveOn ℝ univ (fun u => extension δ (s*u)) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab =>
    let r := max δ (s*(a*u+b*v))
    have hr : δ ≤ r := le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_left (extension_dominated hδ hr (s*u)) ha
    have h2 := mul_le_mul_of_nonneg_left (extension_dominated hδ hr (s*v)) hb
    (add_le_add h1 h2).trans_eq
      (show a*(Real.log r + (s*u-r)*r⁻¹) + b*(Real.log r + (s*v-r)*r⁻¹) =
        Real.log r + (s*(a*u+b*v)-r)*r⁻¹ from
        by linear_combination (Real.log r - r * r⁻¹) * hab)⟩

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sign_abs {t : ℝ} (hx : 1 ≤ |x|) (ht : |t| ≤ 1) :
    sign x * (x-t) = |x-t| :=
  if hp : 0 ≤ x then
    have h : t ≤ x := (le_abs_self t).trans (ht.trans (hx.trans_eq (abs_of_nonneg hp)))
    (congrArg (fun s => s*(x-t)) (ite_eq_left hp)).trans
      ((one_mul _).trans (abs_of_nonneg (sub_nonneg.mpr h)).symm)
  else
    have h : x ≤ t := ((neg_neg x).symm.trans_le (neg_le_neg
      (ht.trans (hx.trans_eq (abs_of_neg (lt_of_not_ge hp)))))).trans
      (neg_abs_le t)
    (congrArg (fun s => s*(x-t)) (ite_eq_right hp)).trans
      ((neg_one_mul _).trans (abs_of_nonpos (sub_nonpos.mpr h)).symm)


lemma offset_bound {t : ℝ} (x : ℝ) (ht : |t| ≤ 1) : |x| - 1 ≤ |x-t| :=
  sub_le_iff_le_add.mpr ((norm_le_norm_sub_add x t).trans (add_le_add_right ht _))

lemma extension_log {t : ℝ} (hx : 1 ≤ |x|) (ht : |t| ≤ 1) :
    extension (|x|-1) (sign x * (x-t)) = Real.log (x-t) :=
  (congrArg (extension (|x|-1)) (sign_abs hx ht)).trans
    ((extension_eq (offset_bound x ht)).trans (Real.log_abs _))

end Exterior

namespace Sources

open Exterior

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (p : Sources μ ν)

/-- Exterior comparison after projection onto the real axis. -/
theorem projected_exterior {x : ℝ} (hx : 1 < |x|) :
    (∫ t, Real.log (p.e x t) ∂ν) ≤ ∫ t, Real.log (p.d x t) ∂μ :=
  let k := fun t => extension (|x|-1) (sign x * t)
  have h : ConcaveOn ℝ univ k := extension_concave (sub_pos.mpr hx) _
  have hd : (∫ t, -k (p.d x t) ∂μ) = -∫ t, Real.log (p.d x t) ∂μ :=
    (integral_neg (fun t => k (p.d x t))).trans
      (congrArg Neg.neg (integral_congr_ae (p.bx.mono (fun _ ht => extension_log hx.le ht))))
  have he : (∫ t, -k (p.e x t) ∂ν) = -∫ t, Real.log (p.e x t) ∂ν :=
    (integral_neg (fun t => k (p.e x t))).trans
      (congrArg Neg.neg (integral_congr_ae (p.bt.mono (fun _ ht => extension_log hx.le ht))))
  neg_le_neg_iff.mp (hd.ge.trans ((p.offsets x (-k) h.neg).trans_eq he))

#print axioms projected_exterior

end Sources
end LocalComparison

end

