module

public import Erdos509Proof.Normalized

@[expose] public section


/-! Pulling finite product certificates back through positive similarities.
The same list length and all repeated points are retained. -/
namespace Erdos509
open Set

theorem ProductBound.of_image_similarity {K : Set ℂ} {l : ℝ} {F : ℂ → ℂ}
    (h : ProductBound (F '' K) l) {s : ℝ} (hs : 0 < s)
    (hf : ∀ z w, ‖F z - F w‖ = s * ‖z - w‖) :
    ProductBound K (l - Real.log s) :=
  fun ε hε =>
    let ⟨n, hn, z, hz, hprod⟩ := h ε hε
    let w (i : Fin n) := (hz i).choose
    let hw (i : Fin n) : w i ∈ K ∧ F (w i) = z i := (hz i).choose_spec
    let he (x : ℂ) : (∏ i, ‖F x - z i‖) = s ^ n * ∏ i, ‖x - w i‖ :=
      let he₁ (i : Fin n) : ‖F x - z i‖ = s * ‖x - w i‖ :=
        (congrArg (fun t => ‖F x - t‖) (hw i).2.symm).trans (hf x (w i))
      let he₂ : (∏ _ : Fin n, s) = s ^ n :=
        (Finset.prod_const s).trans (congrArg (s ^ ·) (Finset.card_univ.trans (Fintype.card_fin _)))
      (Finset.prod_congr rfl (fun i _ => he₁ i)).trans <|
        Finset.prod_mul_distrib.trans (congrArg (· * ∏ i, ‖x - w i‖) he₂)
    let hpow : Real.exp ((n : ℝ) * (l + ε)) =
        s ^ n * Real.exp ((n : ℝ) * (l - Real.log s + ε)) :=
      let harg : (n : ℝ) * (l + ε) =
          n * Real.log s + n * (l - Real.log s + ε) := by ring
      (congrArg Real.exp harg).trans <| (Real.exp_add _ _).trans <|
        congrArg (· * Real.exp ((n : ℝ) * (l - Real.log s + ε)))
          ((Real.exp_natCast_mul _ _).trans (congrArg (· ^ n) (Real.exp_log hs)))
    ⟨n, hn, w, fun i => (hw i).1, fun x hx =>
      le_of_mul_le_mul_left
        ((he x).symm.trans_le ((hprod (F x) ⟨x, hx, rfl⟩).trans_eq hpow)) (pow_pos hs _)⟩

#print axioms ProductBound.of_image_similarity

theorem ProductBound.of_image_isometry {K : Set ℂ} {l : ℝ} {F : ℂ → ℂ}
    (h : ProductBound (F '' K) l) (hf : ∀ z w, ‖F z - F w‖ = ‖z - w‖) :
    ProductBound K l :=
  let h' := h.of_image_similarity zero_lt_one (fun z w => (hf z w).trans (one_mul _).symm)
  ((congrArg (l - ·) Real.log_one).trans (sub_zero _)) ▸ h'

theorem norm_sub_affine (u b : ℂ) (z w : ℂ) :
    ‖u * (z - b) - u * (w - b)‖ = ‖u‖ * ‖z - w‖ := by
  rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul]

theorem ProductBound.of_image_affine {K : Set ℂ} {l : ℝ} {u b : ℂ}
    (h : ProductBound ((fun z => u * (z - b)) '' K) l) (hu : u ≠ 0) :
    ProductBound K (l - Real.log ‖u‖) :=
  h.of_image_similarity (norm_pos_iff.mpr hu) (norm_sub_affine u b)

#print axioms ProductBound.of_image_isometry
#print axioms ProductBound.of_image_affine
end Erdos509
