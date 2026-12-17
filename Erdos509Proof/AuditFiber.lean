module

public import Erdos509Proof.AuditSweep

@[expose] public section


/-! Transfer the normalized group certificates and sum their budgets. -/
namespace Erdos509
open Set

theorem norm_sub_normZ {a b : ℝ} (hab : a < b) (v : ℝ) (z w : ℂ) :
    ‖normZ a b v z - normZ a b v w‖ = ((b-a)/2)⁻¹ * ‖z - w‖ :=
  let h : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  by rw [normZ_eq_div, normZ_eq_div, ← sub_div, sub_sub_sub_cancel_right,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_eq_mul_inv, mul_comm]

theorem ProductBound.of_normZ {K : Set ℂ} {a b v d : ℝ} (hab : a < b)
    (h : ProductBound (normZ a b v '' K) d) :
    ProductBound K (d - Real.log (((b-a)/2)⁻¹)) :=
  h.of_image_similarity (inv_pos.mpr (half_pos (sub_pos.mpr hab))) (norm_sub_normZ hab v)

#print axioms norm_sub_normZ
#print axioms ProductBound.of_normZ

theorem normalized_budget {a b : ℝ} (hab : a < b) :
    2 * Real.exp (-Real.log 2 - Real.log (((b-a)/2)⁻¹)) = (b-a)/2 :=
  let h : 0 < (b-a)/2 := half_pos (sub_pos.mpr hab)
  by rw [Real.exp_sub, Real.exp_neg, Real.exp_log zero_lt_two, Real.exp_log (inv_pos.mpr h),
    div_eq_mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

#print axioms normalized_budget

theorem normalizedSplit_of_fiberSplit (h : FiberSplit) : NormalizedSplit :=
  fun _ K _ hc hn l n z r hn' hr hz hsum hprod hw =>
    let X := ⋃ i, K i
    let ⟨N, hN, a, b, hab, hd, hcov, hmeet, hlen, hgroups⟩ :=
      h X (isCompact_iUnion hc) l n z r hn' hr hz hsum hprod hw
    let ⟨p, hs, hslab, _⟩ := assign_swept_intervals hn hr hd hcov hmeet
    let d (j : Fin N) := -Real.log 2 - Real.log (((b j - a j)/2)⁻¹)
    let hmul : 4 * Real.exp l = 2 * (2 * Real.exp l) := by ring
    let hcost : (∑ j, 2 * Real.exp (d j)) ≤ 2 * Real.exp l :=
      (Finset.sum_congr rfl (fun j _ => normalized_budget (hab j))).trans_le <|
        (Finset.sum_div _ _ _).symm.trans_le
          ((div_le_iff₀' zero_lt_two).mpr (hlen.trans_eq hmul))
    let hchild (j : Fin N) : ProductBound (⋃ i : {i // p i = j}, K i.val) (d j) :=
      let ⟨_, hcert⟩ := hgroups j
      (congrArg (fun Y => ProductBound Y (d j)) (hslab j)).mpr
        (ProductBound.of_normZ (hab j) hcert)
    ⟨N, hN, p, d, hs, hcost, hchild⟩

theorem polynomialCovering_of_fiberSplit (h : FiberSplit) : PolynomialCovering :=
  polynomialCovering_of_normalizedSplit (normalizedSplit_of_fiberSplit h)

#print axioms normalizedSplit_of_fiberSplit
#check @polynomialCovering_of_fiberSplit
#print axioms polynomialCovering_of_fiberSplit
end Erdos509
