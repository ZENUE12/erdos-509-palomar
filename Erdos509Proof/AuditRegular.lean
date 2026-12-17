module

public import Erdos509Proof.AuditPower
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Slight enlargement to a regular level of a nonconstant polynomial. -/
namespace Erdos509
open Polynomial Set
open scoped Classical

theorem derivative_eval_unitPolynomial (p : ℂ[X]) (ε : ℝ) (z : ℂ) :
    (unitPolynomial p ε).derivative.eval z =
      ((ε : ℂ) ^ p.natDegree)⁻¹ * ((ε : ℂ) * p.derivative.eval ((ε : ℂ) * z)) := by
  rw [unitPolynomial, derivative_C_mul, derivative_comp, derivative_C_mul_X,
    eval_C_mul, eval_C_mul, eval_comp, eval_C_mul, eval_X]

theorem regular_unitPolynomial {p : ℂ[X]} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z : ℂ, ‖p.eval z‖ = ε ^ p.natDegree → p.derivative.eval z ≠ 0) :
    ∀ z : ℂ, ‖(unitPolynomial p ε).eval z‖ = 1 →
      (unitPolynomial p ε).derivative.eval z ≠ 0 :=
  fun z hz =>
    let hn := Complex.ofReal_ne_zero.mpr hε.ne'
    let he := norm_eval_unitPolynomial p hε ((ε : ℂ) * z)
    let heq := (div_eq_one_iff_eq (pow_ne_zero p.natDegree hε.ne')).mp <|
      he.symm.trans <| (congrArg (fun w => ‖(unitPolynomial p ε).eval w‖)
        (mul_div_cancel_left₀ z hn)).trans hz
    (derivative_eval_unitPolynomial p ε z).trans_ne
      (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hn)) (mul_ne_zero hn (h _ heq)))

theorem choose_regular_scale {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ t < ε ^ p.natDegree ∧
      ∀ z : ℂ, ‖p.eval z‖ = ε ^ p.natDegree → p.derivative.eval z ≠ 0 :=
  let hd := derivative_ne_zero.mpr (Nat.ne_of_gt hp)
  let R : Set ℂ := ↑p.derivative.roots.toFinset
  let hr : R.Finite := Finset.finite_toSet _
  let ⟨u, hu, havoid⟩ := (Set.Ioo_infinite ht').exists_notMem_finite
    (hr.image (fun z => ‖p.eval z‖))
  let hu₀ := ht.trans hu.1
  let ha : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
  let he := Real.rpow_inv_natCast_pow hu₀.le (Nat.ne_of_gt hp)
  ⟨u ^ (p.natDegree : ℝ)⁻¹, Real.rpow_pos_of_pos hu₀ _, Real.rpow_lt_one hu₀.le hu.2 ha,
    hu.1.trans_eq he.symm,
    fun z hz hzero => havoid ⟨z, Multiset.mem_toFinset.mpr
      ((mem_roots hd).mpr (IsRoot.def.mpr hzero)), hz.trans he⟩⟩

#print axioms derivative_eval_unitPolynomial
#print axioms regular_unitPolynomial
#print axioms choose_regular_scale

variable (h : ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree →
    (∀ z : ℂ, ‖p.eval z‖ = 1 → p.derivative.eval z ≠ 0) →
    ∀ b : ℝ, 2 < b → ∃ n : ℕ, HasDiskCover (closedSublevel p 1) n b)

include h in
/-- The weak regular estimate implies a strict bound on compact subsets of the open sublevel. -/
theorem cover_inside_openFiber {p : ℂ[X]} (hm : p.Monic) (hp : 1 ≤ p.natDegree)
    {K : Set ℂ} (hK : IsCompact K) (hsub : ∀ z ∈ K, ‖p.eval z‖ < 1) :
    ∃ n : ℕ, HasDiskCover K n 2 :=
  let ⟨_, ht, ht', hu⟩ := compact_lt_one_uniform hK p.continuous.norm hsub
  let ⟨ε, hε, hε', hbound, hreg⟩ := choose_regular_scale hp ht ht'
  let hb : 2 < 2 / ε := (lt_div_iff₀ hε).mpr (mul_lt_of_lt_one_right zero_lt_two hε')
  let ⟨n, hc⟩ := h (unitPolynomial p ε) (monic_unitPolynomial hm hε)
    (hp.trans_eq (natDegree_unitPolynomial p hε).symm) (regular_unitPolynomial hε hreg) _ hb
  let hs (z : ℂ) (hz : z ∈ K) : z ∈ closedSublevel p ε := ((hu z hz).trans hbound).le
  let cover := hc.of_div hε (K := K) (fun z hz => div_mem_unitPolynomial hε (hs z hz))
  ⟨n, div_mul_cancel₀ (2 : ℝ) hε.ne' ▸ cover⟩

include h in
/-- No a priori bound on the number of disks for the auxiliary polynomial is required. -/
theorem cover_closedLens_preimage {p : ℂ[X]} (hm : p.Monic) (hp : 1 ≤ p.natDegree)
    {θ : ℂ} {t : ℝ} (hθ : ‖θ‖ = 1) (ht : 0 < t) (ht' : t < 1) :
    ∃ n : ℕ, HasDiskCover (p.eval ⁻¹' closedLens θ t) n 2 :=
  let ⟨_, hq, hd, he⟩ := contract_preimage hm hp hθ ht ht'
  cover_inside_openFiber h hq hd
    ((p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hp)).isCompact_preimage
      (compact_closedLens θ t)) he

#print axioms cover_inside_openFiber
#print axioms cover_closedLens_preimage
end Erdos509
