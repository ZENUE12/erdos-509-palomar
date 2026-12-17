module

public import Erdos509Proof.AuditMargin
public import Erdos509Proof.AuditInduction

@[expose] public section


/-! Centering the finite certificate and rotating towards a point outside the candidate disk. -/
namespace Erdos509
open Set Metric

noncomputable def centerOfPoints {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  (∑ i, z i) / (n : ℂ)

theorem sum_sub_centerOfPoints {n : ℕ} (z : Fin n → ℂ) (hn : 0 < n) :
    (∑ i, (z i - centerOfPoints z)) = 0 :=
  let hₙ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, centerOfPoints, mul_div_cancel₀ _ hₙ, sub_self]

theorem sum_re_centered {n : ℕ} (z : Fin n → ℂ) (hn : 0 < n) (u : ℂ) :
    (∑ i, (u * (z i - centerOfPoints z)).re) = 0 :=
  let he := (Finset.mul_sum Finset.univ (fun i => z i - centerOfPoints z) u).symm.trans
    ((congrArg (u * ·) (sum_sub_centerOfPoints z hn)).trans (mul_zero u))
  (Complex.re_sum _ _).symm.trans ((congrArg Complex.re he).trans Complex.zero_re)

theorem rotate_to_real {v : ℂ} (hv : v ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u * v).re = ‖v‖ :=
  let u := (‖v‖ : ℂ) / v
  let hnorm := (Complex.norm_real ‖v‖).trans
    ((Real.norm_eq_abs _).trans (abs_of_nonneg (norm_nonneg _)))
  let hu : ‖u‖ = 1 :=
    (norm_div _ _).trans ((div_eq_one_iff_eq (norm_ne_zero_iff.mpr hv)).mpr hnorm)
  ⟨u, hu, (congrArg Complex.re (div_mul_cancel₀ _ hv)).trans (Complex.ofReal_re _)⟩

#print axioms sum_re_centered
#print axioms rotate_to_real

theorem split_from_far_point (h : NormalizedSplit) {k : ℕ} {K : Fin k → Set ℂ}
    (hk : 0 < k) (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, IsConnected (K i))
    {l : ℝ} {n : ℕ} {z : Fin n → ℂ} {r : ℝ} (hn' : 0 < n) (hr : 0 < r)
    (hz : ∀ i, z i ∈ ⋃ i, K i)
    (hprod : ∀ w ∈ ⋃ i, K i, (∏ i, (‖w - z i‖ + 2 * r)) < Real.exp ((n : ℝ) * l))
    {w : ℂ} (hw : w ∈ ⋃ i, K i) (hfar : 2 * Real.exp l < dist w (centerOfPoints z)) :
    ∃ N : ℕ, 1 < N ∧ ∃ (p : Fin k → Fin N) (d : Fin N → ℝ),
      Function.Surjective p ∧ (∑ j, 2 * Real.exp (d j)) ≤ 2 * Real.exp l ∧
      ∀ j, ProductBound (⋃ i : {i // p i = j}, K i.1) (d j) :=
  let m := centerOfPoints z
  let hdist := hfar.trans_eq (dist_eq_norm _ _)
  let hv := norm_pos_iff.mp ((mul_pos zero_lt_two (Real.exp_pos _)).trans hdist)
  let ⟨u, hu, hw'⟩ := rotate_to_real hv
  let F := fun x : ℂ => u * (x - m)
  let hF : Continuous F := continuous_const.mul (continuous_id.sub continuous_const)
  let he (x y : ℂ) : ‖F x - F y‖ = ‖x - y‖ :=
    (norm_sub_affine u m x y).trans
      ((congrArg (· * ‖x - y‖) hu).trans (one_mul _))
  let T := fun i => F '' K i
  let hT : F '' (⋃ i, K i) = ⋃ i, T i := Set.image_iUnion
  let hi (x : ℂ) (hx : x ∈ ⋃ i, K i) : F x ∈ ⋃ i, T i := hT.subset ⟨x, hx, rfl⟩
  let hp (x : ℂ) (hx : x ∈ ⋃ i, T i) :
      (∏ i, (‖x - F (z i)‖ + 2 * r)) < Real.exp ((n : ℝ) * l) :=
    let ⟨y, hy, hxy⟩ := hT.symm.subset hx
    let hd (i : Fin n) : ‖x - F (z i)‖ = ‖y - z i‖ :=
      (congrArg (fun a => ‖a - F (z i)‖) hxy.symm).trans (he y (z i))
    (Finset.prod_congr rfl (fun i _ => congrArg (· + 2 * r) (hd i))).trans_lt
      (hprod y hy)
  let ⟨N, hN, p, d, hs, hsum, hj⟩ := h k T hk (fun i => (hc i).image hF)
    (fun i => (hn i).image F hF.continuousOn) l n (F ∘ z) r hn' hr
    (fun i => hi _ (hz i)) (sum_re_centered z hn' u) hp
    ⟨F w, hi w hw, hdist.le.trans_eq hw'.symm⟩
  ⟨N, hN, p, d, hs, hsum, fun j =>
    let hU : F '' (⋃ i : {i // p i = j}, K i.val) =
        ⋃ i : {i // p i = j}, T i.val := Set.image_iUnion
    let prod := (congrArg (fun X => ProductBound X (d j)) hU).mpr (hj j)
    prod.of_image_isometry he⟩

#print axioms split_from_far_point

theorem productSplit_of_normalizedSplit (h : NormalizedSplit) : ProductSplit :=
  fun _ K hk hc hn _ _ hp hb =>
    let ⟨l, hl, _, hn', z, hz, _, hr, hprod⟩ := hp.choose_margin (isCompact_iUnion hc) hb
    let c := centerOfPoints z
    let R := 2 * Real.exp l
    open Classical in
    if hcover : ∀ w ∈ ⋃ i, K i, dist w c ≤ R then
      .inl ⟨c, R, mul_pos zero_lt_two (Real.exp_pos _), hl, fun w hw => hcover w hw⟩
    else
      let ⟨_, hw⟩ := not_forall.mp hcover
      let ⟨hw', hfar⟩ := not_imp.mp hw
      let ⟨N, hN, p, d, hs, hsum, hj⟩ :=
        split_from_far_point h hk hc hn hn' hr hz hprod hw' (lt_of_not_ge hfar)
      .inr ⟨N, hN, p, d, hs, hsum.trans_lt hl, hj⟩

theorem polynomialCovering_of_normalizedSplit (h : NormalizedSplit) : PolynomialCovering :=
  polynomialCovering_of_productSplit (productSplit_of_normalizedSplit h)

#print axioms productSplit_of_normalizedSplit
#print axioms polynomialCovering_of_normalizedSplit
end Erdos509
