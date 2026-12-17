module

public import Erdos509Proof.MatchArcBasic

@[expose] public section


namespace CoveringObstacle.Exact.Arc

open Filter Topology Set MeasureTheory Real
open scoped Classical Function
noncomputable section

/-!
# Integral identities for a single logarithmic source

The parameter θ has measure dθ on (0,π]. Each real target has countably
many preimages under the arcsine map, so none of the formulas rely on any
choice of a singular logarithmic value.
-/

def point (m r x : ℝ) := m + r * wave x

variable {m r t : ℝ}

lemma point_continuous (m r : ℝ) : Continuous (point m r) :=
  continuous_const.add (continuous_const.mul wave_continuous)

lemma point_mem (m : ℝ) (hr : 0 < r) (x : ℝ) : point m r x ∈ Icc (m-r) (m+r) :=
  let h : |r * wave x| ≤ r :=
    (abs_mul _ _).trans_le <| (mul_le_of_le_one_right (abs_nonneg _)
      (abs_cos_le_one (2*x))).trans_eq (abs_of_pos hr)
  ⟨(sub_eq_add_neg m r).trans_le (add_le_add_right (abs_le.mp h).1 m),
    add_le_add_right (abs_le.mp h).2 m⟩

lemma point_surj (hr : 0 < r) (ht : t ∈ Icc (m-r) (m+r)) : ∃ s, point m r s = t :=
  let h₁ : -1 ≤ (t-m)/r :=
    (le_div_iff₀ hr).mpr ((neg_one_mul _).trans_le
      (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le ((sub_eq_add_neg _ _).symm.trans_le ht.1))))
  let h₂ : (t-m)/r ≤ 1 :=
    (div_le_iff₀ hr).mpr ((sub_le_iff_le_add'.mpr ht.2).trans_eq (one_mul _).symm)
  let s := arccos ((t-m)/r) / 2
  let h : wave s = (t-m)/r :=
    (congrArg cos (mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0))).trans (cos_arccos h₁ h₂)
  ⟨s,(congrArg (m + ·) ((congrArg (r * ·) h).trans
    (mul_div_cancel₀ _ hr.ne'))).trans (add_sub_cancel _ _)⟩

lemma ae_point_ne (m : ℝ) (hr : 0 < r) (t : ℝ) : ∀ᵐ x ∂angle, point m r x ≠ t :=
  if h : ∃ s, point m r s = t then
    let ⟨s,hs⟩ := h
    let A := fun k : ℤ => (2 * (k:ℝ) * π + 2*s)/2
    let B := fun k : ℤ => (2 * (k:ℝ) * π - 2*s)/2
    let hc := (countable_range A).union (countable_range B)
    let hsub : {x | ¬ point m r x ≠ t} ⊆ range A ∪ range B :=
      fun x hx =>
        let he : point m r s = point m r x := hs.trans (not_not.mp hx).symm
        let hw : cos (2*s) = cos (2*x) := mul_left_cancel₀ hr.ne' (add_left_cancel he)
        let ⟨k,hk⟩ := cos_eq_cos_iff.mp hw
        hk.elim
          (fun h => Or.inl ⟨k,(div_eq_iff (two_ne_zero : (2:ℝ) ≠ 0)).mpr
            (h.symm.trans (mul_comm _ _))⟩)
          (fun h => Or.inr ⟨k,(div_eq_iff (two_ne_zero : (2:ℝ) ≠ 0)).mpr
            (h.symm.trans (mul_comm _ _))⟩)
    ae_iff.mpr ((hc.mono hsub).measure_zero angle)
  else Eventually.of_forall fun x h' => h ⟨x,h'⟩

lemma point_sub (m r x s : ℝ) :
    point m r x - point m r s = r * (-2 * sin (x+s) * sin (x + -s)) :=
  let h₁ : (2*x + 2*s)/2 = x+s :=
    (congrArg (· / 2) (mul_add 2 x s).symm).trans (mul_div_cancel_left₀ _ two_ne_zero)
  let h₂ : (2*x - 2*s)/2 = x + -s :=
    (congrArg (· / 2) (mul_sub 2 x s).symm).trans
      ((mul_div_cancel_left₀ _ two_ne_zero).trans (sub_eq_add_neg _ _))
  let h : wave x - wave s = -2 * sin (x+s) * sin (x + -s) :=
    (cos_sub_cos _ _).trans (congrArg₂ (fun y z => -2 * sin y * sin z) h₁ h₂)
  (add_sub_add_left_eq_sub _ _ _).trans
    ((mul_sub r (wave x) (wave s)).symm.trans (congrArg (r * ·) h))

lemma kernel_split (m : ℝ) (hr : 0 < r) (s : ℝ) :
    (fun x => log (point m r x - point m r s)) =ᵐ[angle]
      (fun x => (log r + log 2) + (lsin (x+s) + lsin (x + -s))) :=
  (ae_point_ne m hr (point m r s)).mono fun x hx =>
    let hn : r * (-2 * sin (x+s) * sin (x + -s)) ≠ 0 :=
      (point_sub m r x s).symm.trans_ne (sub_ne_zero.mpr hx)
    let hu := (mul_ne_zero_iff.mp hn).2
    let hv := mul_ne_zero_iff.mp hu
    let hw := mul_ne_zero_iff.mp hv.1
    (congrArg log (point_sub m r x s)).trans <| (log_mul hr.ne' hu).trans <|
      (congrArg (log r + ·) ((log_mul hv.1 hv.2).trans
        (congrArg (· + lsin (x + -s)) ((log_mul hw.1 hw.2).trans
          (congrArg (· + lsin (x+s)) (log_neg_eq_log 2)))))).trans
      (show log r + (log 2 + lsin (x+s) + lsin (x + -s)) =
          log r + log 2 + (lsin (x+s) + lsin (x + -s)) from by ring)

lemma kernel_integrable (hr : 0 < r) (ht : t ∈ Icc (m-r) (m+r)) :
    Integrable (fun x => log (point m r x - t)) angle :=
  let ⟨s,he⟩ := point_surj hr ht
  let hi := (integrable_const (μ := angle) (log r + log 2)).add
    ((lsin_shift_integrable s).add (lsin_shift_integrable (-s)))
  he ▸ hi.congr (kernel_split m hr s).symm

lemma kernel_mean (hr : 0 < r) (ht : t ∈ Icc (m-r) (m+r)) :
    (∫ x, log (point m r x - t) ∂angle) = π * log (r/2) :=
  let ⟨s,he⟩ := point_surj hr ht
  let hi := lsin_shift_integrable s
  let hj := lsin_shift_integrable (-s)
  let h : π * (log r + log 2) + (-log 2 * π + -log 2 * π) = π * (log r - log 2) := by ring
  he ▸ (integral_congr_ae (kernel_split m hr s)).trans <|
    (integral_add (integrable_const _) (hi.add hj)).trans <|
      (congrArg₂ (· + ·) (angle_const _) ((integral_add hi hj).trans
        (congrArg₂ (· + ·) (lsin_shift_mean s) (lsin_shift_mean (-s))))).trans <|
          h.trans (congrArg (π * ·) (log_div hr.ne' two_ne_zero).symm)

lemma weighted_point_mean (m : ℝ) (hr : 0 < r) (s : ℝ) :
    (∫ x, wave x * log (point m r x - point m r s) ∂angle) = -π * wave s :=
  let A := log r + log 2
  let hsplit : (fun x => wave x * log (point m r x - point m r s)) =ᵐ[angle]
      (fun x => wave x * A + (wave x * lsin (x+s) + wave x * lsin (x + -s))) :=
    (kernel_split m hr s).mono fun x hx =>
      (congrArg (wave x * ·) hx).trans ((mul_add _ _ _).trans
        (congrArg (wave x * A + ·) (mul_add _ _ _)))
  let h₀ : (∫ x, wave x * A ∂angle) = 0 :=
    (integral_mul_const _ _).trans ((congrArg (· * A) wave_mean).trans (zero_mul _))
  let hi := wave_mul_integrable (lsin_shift_integrable s)
  let hj := wave_mul_integrable (lsin_shift_integrable (-s))
  (integral_congr_ae hsplit).trans <|
    (integral_add (wave_integrable.mul_const A) (hi.add hj)).trans <|
      (congrArg₂ (· + ·) h₀ ((integral_add hi hj).trans (wave_lsin_pair_mean s))).trans
        (zero_add _)

lemma weighted_kernel_mean (hr : 0 < r) (ht : t ∈ Icc (m-r) (m+r)) :
    r * (∫ x, wave x * log (point m r x - t) ∂angle) = -π * (t-m) :=
  let ⟨s,he⟩ := point_surj hr ht
  let h : r * (-π * wave s) = -π * (m + r * wave s - m) := by ring
  he ▸ (congrArg (r * ·) (weighted_point_mean m hr s)).trans h

#print axioms kernel_mean
#print axioms weighted_kernel_mean

end
end CoveringObstacle.Exact.Arc
