module

public import Erdos509Proof.AuditStatement

@[expose] public section


/-! Positive similarities preserve the frozen degree, budget, and closed sublevel. -/
namespace Erdos509
open Polynomial
noncomputable def unitPolynomial (p : ℂ[X]) (ε : ℝ) : ℂ[X] :=
  C (((ε : ℂ) ^ p.natDegree)⁻¹) * p.comp (C (ε : ℂ) * X)

variable {ε : ℝ}

@[simp] theorem natDegree_unitPolynomial (p : ℂ[X]) (hε : 0 < ε) :
    (unitPolynomial p ε).natDegree = p.natDegree :=
  let hn := Complex.ofReal_ne_zero.mpr hε.ne'
  by rw [unitPolynomial, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hn)),
    natDegree_comp, natDegree_C_mul_X _ hn, mul_one]


theorem monic_unitPolynomial {p : ℂ[X]} (hp : p.Monic) (hε : 0 < ε) :
    (unitPolynomial p ε).Monic :=
  let hn := Complex.ofReal_ne_zero.mpr hε.ne'
  let hq : (C (ε : ℂ) * X).natDegree ≠ 0 := (natDegree_C_mul_X _ hn).trans_ne one_ne_zero
  by rw [Monic, unitPolynomial, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp hq,
    leadingCoeff_C_mul_X, hp.leadingCoeff, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hn)]

theorem norm_eval_unitPolynomial (p : ℂ[X]) (hε : 0 < ε) (z : ℂ) :
    ‖(unitPolynomial p ε).eval (z / (ε : ℂ))‖ = ‖p.eval z‖ / ε ^ p.natDegree :=
  let hn := Complex.ofReal_ne_zero.mpr hε.ne'
  by rw [unitPolynomial, eval_C_mul, eval_comp, eval_C_mul, eval_X, mul_div_cancel₀ z hn,
    norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
    div_eq_mul_inv, mul_comm]

theorem div_mem_unitPolynomial {p : ℂ[X]} {z : ℂ} (hε : 0 < ε)
    (hz : z ∈ closedSublevel p ε) :
    z / (ε : ℂ) ∈ closedSublevel (unitPolynomial p ε) 1 :=
  show ‖(unitPolynomial p ε).eval (z / (ε : ℂ))‖ ≤ (1 : ℝ) ^ _ from
    (norm_eval_unitPolynomial p hε z).trans_le
      (((div_le_one (pow_pos hε _)).mpr hz).trans_eq (one_pow _).symm)

theorem HasDiskCover.of_div {K J : Set ℂ} {n : ℕ} {b : ℝ}
    (h : HasDiskCover J n b) (hε : 0 < ε) (hK : ∀ z ∈ K, z / (ε : ℂ) ∈ J) :
    HasDiskCover K n (b * ε) :=
  let hn := Complex.ofReal_ne_zero.mpr hε.ne'
  let ⟨k, hk, c, r, hr, hs, hc⟩ := h
  let hsum := (Finset.sum_mul Finset.univ r ε).symm.trans_lt
    (mul_lt_mul_of_pos_right hs hε)
  let he (z w : ℂ) : dist (z / (ε : ℂ)) w * ε = dist z (w * ε) :=
    let heq : (z / (ε : ℂ) - w) * ε = z - w * ε :=
      (sub_mul _ _ _).trans (congrArg (· - w * (ε : ℂ)) (div_mul_cancel₀ z hn))
    let ha := (Complex.norm_real ε).trans ((Real.norm_eq_abs _).trans (abs_of_pos hε))
    (congrArg₂ (· * ·) (dist_eq_norm _ _) ha.symm).trans <|
      (norm_mul _ _).symm.trans ((congrArg norm heq).trans (dist_eq_norm _ _).symm)
  ⟨k, hk, fun i => c i * ε, fun i => r i * ε, fun i => mul_pos (hr i) hε, hsum,
   fun z hz =>
    let ⟨i, hi⟩ := hc _ (hK z hz)
    ⟨i, Metric.mem_closedBall.mpr ((he z (c i)).symm.trans_le
      (mul_le_mul_of_nonneg_right (Metric.mem_closedBall.mp hi) hε.le))⟩⟩

/-- The full quantifiers are equivalent to the unit-scale problem. -/
theorem polynomialCovering_iff_unit :
    PolynomialCovering ↔ ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree →
      HasDiskCover (closedSublevel p 1) p.natDegree 2 :=
  ⟨fun h p hm hp => mul_one (2 : ℝ) ▸ h p hm hp 1 zero_lt_one,
   fun h p hm hp ε hε =>
    let hd := natDegree_unitPolynomial p hε
    let hc := h (unitPolynomial p ε) (monic_unitPolynomial hm hε) (hp.trans_eq hd.symm)
    let hj : HasDiskCover (closedSublevel (unitPolynomial p ε) 1) p.natDegree 2 :=
      hd ▸ hc
    hj.of_div hε (fun _ hz => div_mem_unitPolynomial hε hz)⟩

#print axioms natDegree_unitPolynomial
#print axioms monic_unitPolynomial
#print axioms norm_eval_unitPolynomial
#print axioms div_mem_unitPolynomial
#print axioms HasDiskCover.of_div
#print axioms polynomialCovering_iff_unit
end Erdos509
