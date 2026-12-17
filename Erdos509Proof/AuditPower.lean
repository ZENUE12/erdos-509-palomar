module

public import Erdos509Proof.AuditCut
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Monic polynomial contraction of a cut disk without capacity theory. -/
namespace Erdos509
open Filter Polynomial Set Metric

noncomputable def correction (A B : ℂ) (n : ℕ) : ℂ[X] :=
  C (B - A) * ∑ i ∈ Finset.range n, X ^ i * C (B ^ (n - 1 - i))

noncomputable def lensPolynomial (A B : ℂ) (n : ℕ) : ℂ[X] :=
  X ^ n + correction A B n

theorem correction_degree (A B : ℂ) {n : ℕ} (hn : 0 < n) :
    (correction A B n).natDegree < (X ^ n : ℂ[X]).natDegree :=
  let f (i : ℕ) : ℂ[X] := X ^ i * C (B ^ (n - 1 - i))
  let h (i : ℕ) (hi : i ∈ Finset.range n) : (f i).natDegree ≤ n - 1 :=
    ((natDegree_mul_C_le (X ^ i : ℂ[X]) _).trans_eq (natDegree_X_pow i)).trans
      (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  let hs := natDegree_sum_le_of_forall_le (Finset.range n) f h
  ((natDegree_C_mul_le _ _).trans hs).trans_lt
    ((Nat.sub_lt hn zero_lt_one).trans_eq (natDegree_X_pow n).symm)

theorem monic_lensPolynomial (A B : ℂ) {n : ℕ} (hn : 0 < n) :
    (lensPolynomial A B n).Monic :=
  (monic_X_pow n).add_of_left (degree_lt_degree (correction_degree A B hn))

theorem natDegree_lensPolynomial (A B : ℂ) {n : ℕ} (hn : 0 < n) :
    (lensPolynomial A B n).natDegree = n :=
  (natDegree_add_eq_left_of_natDegree_lt (correction_degree A B hn)).trans
    (natDegree_X_pow _)

theorem eval_lensPolynomial (A B z : ℂ) (n : ℕ) :
    (lensPolynomial A B n).eval z =
      z ^ n + (B - A) * ∑ i ∈ Finset.range n, z ^ i * B ^ (n - 1 - i) := by
  simp [lensPolynomial, correction, eval_finsetSum]


theorem mul_eval_lensPolynomial (A B z : ℂ) (n : ℕ) :
    (lensPolynomial A B n).eval z * (z - B) = z ^ n * (z - A) - (B - A) * B ^ n :=
  (congrArg (· * (z - B)) (eval_lensPolynomial A B z n)).trans <|
    by linear_combination (B - A) * geom_sum₂_mul z B n

theorem eval_lensPolynomial_lt {A B z : ℂ} {n : ℕ} (hz : ‖z‖ ≤ 1)
    (h : ‖B - A‖ * ‖B‖ ^ n < ‖z - B‖ - ‖z - A‖) :
    ‖(lensPolynomial A B n).eval z‖ < 1 :=
  let w := (lensPolynomial A B n).eval z
  let h1 : ‖z ^ n * (z - A)‖ ≤ ‖z - A‖ :=
    (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_pow _ n).trans_le (pow_le_one₀ (norm_nonneg _) hz)))
  let h2 : ‖(B - A) * B ^ n‖ < ‖z - B‖ - ‖z - A‖ :=
    ((norm_mul _ _).trans (congrArg (‖B - A‖ * ·) (norm_pow B n))).trans_lt h
  let he : ‖w * (z - B)‖ < ‖z - B‖ :=
    (congrArg norm (mul_eval_lensPolynomial A B z n)).trans_lt <|
      (norm_sub_le _ _).trans_lt ((add_le_add_left h1 _).trans_lt (lt_sub_iff_add_lt'.mp h2))
  let hmul : ‖w‖ * ‖z - B‖ < 1 * ‖z - B‖ :=
    (norm_mul _ _).symm.trans_lt (he.trans_eq (one_mul _).symm)
  lt_of_mul_lt_mul_right hmul (norm_nonneg _)

private theorem norm_radial {θ : ℂ} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖r • θ‖ = r :=
  (norm_smul _ _).trans ((congrArg₂ (· * ·)
    ((Real.norm_eq_abs r).trans (abs_of_pos hr)) hθ).trans (mul_one _))

private theorem radial_formula {θ : ℂ} (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖z - r • θ‖ ^ 2 = ‖z‖ ^ 2 - 2 * (r * inner ℝ θ z) + r ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm θ z, norm_radial hθ hr]

theorem radial_gap {θ z : ℂ} {t ρ : ℝ} (hθ : ‖θ‖ = 1)
    (ht : 0 < t) (hρ : t < ρ) (hz : z ∈ closedLens θ t) :
    ‖z - t • θ‖ < ‖z - ρ • θ‖ :=
  let hx : inner ℝ θ z ≤ t := hz.2
  let h := mul_pos (sub_pos.mpr hρ)
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx) (sub_pos.mpr (hx.trans_lt hρ)))
  (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    (radial_formula hθ ht z).trans_lt <| LT.lt.trans_eq
      (by linear_combination h) (radial_formula hθ (ht.trans hρ) z).symm

#print axioms monic_lensPolynomial
#print axioms natDegree_lensPolynomial
#print axioms eval_lensPolynomial_lt
#print axioms radial_gap

/-- There is a monic nonconstant polynomial uniformly below one on each closed cut disk. -/
theorem contract_closedLens {θ : ℂ} {t : ℝ} (hθ : ‖θ‖ = 1)
    (ht : 0 < t) (ht' : t < 1) :
    ∃ q : ℂ[X], q.Monic ∧ 1 ≤ q.natDegree ∧ ∀ z ∈ closedLens θ t, ‖q.eval z‖ < 1 :=
  let ⟨ρ, hρ, hρ'⟩ := exists_between ht'
  let A := t • θ
  let B := ρ • θ
  let f := fun z : ℂ => ‖z - B‖ - ‖z - A‖
  let hB : ‖B‖ < 1 := (norm_radial hθ (ht.trans hρ)).trans_lt hρ'
  let hf : Continuous f := (continuous_id.sub continuous_const).norm.sub
    (continuous_id.sub continuous_const).norm
  let h₀ := lens_subset_closedLens θ t (zero_mem_lens θ ht)
  let ⟨x, hx, hm⟩ := (compact_closedLens θ t).exists_isMinOn ⟨0, h₀⟩ hf.continuousOn
  let hpos : 0 < f x := sub_pos.mpr (radial_gap hθ ht hρ hx)
  let limit := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hB).const_mul ‖B - A‖
  let hn := limit.eventually_lt_const ((mul_zero _).trans_lt hpos)
  let ⟨n, hn₀, hn'⟩ := ((eventually_gt_atTop 0).and hn).exists
  ⟨lensPolynomial A B n, monic_lensPolynomial A B hn₀,
    (show 1 ≤ n from hn₀).trans_eq (natDegree_lensPolynomial A B hn₀).symm,
    fun z hz => eval_lensPolynomial_lt
      ((dist_zero_right z).symm.trans_le (mem_closedBall.mp hz.1)) (hn'.trans_le (hm hz))⟩

theorem contract_preimage {p : ℂ[X]} (hm : p.Monic) (hp : 1 ≤ p.natDegree)
    {θ : ℂ} {t : ℝ} (hθ : ‖θ‖ = 1) (ht : 0 < t) (ht' : t < 1) :
    ∃ q : ℂ[X], q.Monic ∧ 1 ≤ q.natDegree ∧
      ∀ z ∈ p.eval ⁻¹' closedLens θ t, ‖q.eval z‖ < 1 :=
  let ⟨q, hq, hd, he⟩ := contract_closedLens hθ ht ht'
  ⟨q.comp p, hq.comp hm (Nat.ne_of_gt hp),
    (Nat.mul_pos hd hp).trans_eq natDegree_comp.symm,
    fun z hz => (congrArg norm eval_comp).trans_lt (he (p.eval z) hz)⟩

#print axioms contract_closedLens
#print axioms contract_preimage
end Erdos509
