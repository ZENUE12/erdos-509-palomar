module

public import Erdos509Proof.AuditSimilarity

@[expose] public section


/-! Uniform product slack for compact sets and horizontally thickened sources. -/
namespace Erdos509
open Set Filter
open scoped Topology

theorem uniform_product_margin {K : Set ℂ} (hK : IsCompact K) {n : ℕ} (z : Fin n → ℂ)
    {B : ℝ} (h : ∀ w ∈ K, (∏ i, ‖w - z i‖) < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ K, (∏ i, (‖w - z i‖ + 2 * r)) < B :=
  let f (v : ℝ × ℂ) := ∏ i, (‖v.2 - z i‖ + 2 * v.1)
  let hf : Continuous f :=
    continuous_finsetProd Finset.univ (fun _ _ =>
      (continuous_snd.sub continuous_const).norm.add (continuous_const.mul continuous_fst))
  let A := {v | f v < B}
  let ha : IsOpen A := isOpen_lt hf continuous_const
  let he (w : ℂ) : f (0,w) = ∏ i, ‖w - z i‖ := by simp [f]
  let h₀ : ({0} : Set ℝ) ×ˢ K ⊆ A :=
    fun v hv =>
      let hzero : v.1 = 0 := hv.1
      ((congrArg (fun r => f (r, v.2)) hzero).trans (he v.2)).trans_lt (h _ hv.2)
  let ⟨U, _, ho, _, hu, hv, hsub⟩ := generalized_tube_lemma isCompact_singleton hK ha h₀
  let hui : 0 ∈ U := hu (mem_singleton _)
  let hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  let hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ U := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hui)
  let ⟨r, hr, hr'⟩ := (hpos.and hc).exists
  ⟨r, hr, fun w hw => hsub (show (r,w) ∈ U ×ˢ _ from ⟨hr', hv hw⟩)⟩

#print axioms uniform_product_margin

theorem ProductBound.choose_margin {K : Set ℂ} {l b : ℝ}
    (h : ProductBound K l) (hK : IsCompact K) (hb : 2 * Real.exp l < b) :
    ∃ t : ℝ, 2 * Real.exp t < b ∧ ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ,
      (∀ i, z i ∈ K) ∧ ∃ r : ℝ, 0 < r ∧
      ∀ w ∈ K, (∏ i, (‖w - z i‖ + 2 * r)) < Real.exp ((n : ℝ) * t) :=
  let ha := (lt_div_iff₀' zero_lt_two).mpr hb
  let hpos := (Real.exp_pos _).trans ha
  let ⟨t, ht, ht'⟩ := exists_between ((Real.lt_log_iff_exp_lt hpos).mpr ha)
  let ⟨s, hs, hs'⟩ := exists_between ht
  let ⟨n, hn, z, hz, hp⟩ := h _ (sub_pos.mpr hs)
  let hlt : Real.exp ((n : ℝ) * (l + (s - l))) < Real.exp ((n : ℝ) * t) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ((add_sub_cancel _ _).trans_lt hs')
      (Nat.cast_pos.mpr hn))
  let hmargin := uniform_product_margin hK z (fun w hw => (hp w hw).trans_lt hlt)
  ⟨t, (lt_div_iff₀' zero_lt_two).mp ((Real.lt_log_iff_exp_lt hpos).mp ht'),
    n, hn, z, hz, hmargin⟩

#print axioms ProductBound.choose_margin
end Erdos509
