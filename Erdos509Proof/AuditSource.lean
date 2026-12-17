module

public import Erdos509Proof.AuditSegmentBounds

@[expose] public section


/-! From strict finite product margin to the full regular source law.
The horizontal half-length and the test height are each r/2. -/
namespace Erdos509
open MeasureTheory Set Filter CoveringObstacle.Exact
open scoped NNReal ENNReal
noncomputable section

variable {n : ℕ} {r R l : ℝ} {z : Fin n → ℂ} {K : Set ℂ} {w : ℂ}

theorem average_lt_of_prod_lt {F D : Fin n → ℝ} {A : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hd : ∀ i, 0 < D i)
    (hprod : (∏ i, D i) < Real.exp ((n:ℝ) * l))
    (hf : ∀ i, F i ≤ A * Real.log (D i)) :
    (n : ℝ)⁻¹ * ∑ i, F i < A * l :=
  let hlog : (∑ i, Real.log (D i)) < (n:ℝ) * l :=
    (Real.log_prod (fun i _ => (hd i).ne')).symm.trans_lt <|
      (Real.log_lt_iff_lt_exp (Finset.prod_pos (fun i _ => hd i))).mpr hprod
  (inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr <|
    (Finset.sum_le_sum (fun i _ => hf i)).trans_lt <|
      (Finset.mul_sum _ (fun i => Real.log (D i)) A).symm.trans_lt <|
        (mul_lt_mul_of_pos_left hlog hA).trans_eq (by ring)

theorem exists_dist_le_of_sweep (hw : w ∈ sweep K r) :
    ∃ x ∈ K, ‖w-x‖ ≤ r :=
  let ⟨x, hx, t, ht, e⟩ := hw
  let he : ‖w-x‖ = |t| :=
    by rw [e, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  ⟨x, hx, he.le.trans (abs_le.mpr ht)⟩

def segmentFamily (z : Fin n → ℂ) (R : ℝ) : Measure ℂ :=
  uniformMixture (fun i => segmentLaw (z i) R)

theorem shadow_segmentFamily (z : Fin n → ℂ) (R : ℝ) :
    shadow (segmentFamily z R) = uniformMixture (fun i => flatLaw (z i).re R) :=
  let h := uniformMixture_map (fun i => segmentLaw (z i) R) Complex.measurable_re
  h.trans <| congrArg uniformMixture (funext (fun i => shadow_segmentLaw (z i) R))

theorem center_shadow_segmentFamily (hR : 0 < R) (hz : (∑ i, (z i).re) = 0) :
    (∫ t, t ∂shadow (segmentFamily z R)) = 0 :=
  let h₁ (i : Fin n) : Integrable (fun t => t) (flatLaw (z i).re R) :=
    flatLaw_integrable_of_continuous _ hR continuous_id
  let h₂ : (∑ i, ∫ t, t ∂flatLaw (z i).re R) = 0 :=
    (Finset.sum_congr rfl (fun i _ => flat_moment (z i).re hR)).trans hz
  by rw [shadow_segmentFamily, uniformMixture_integral h₁, h₂, mul_zero]

theorem continuous_raw_segmentFamily_restrict (z : Fin n → ℂ) (hR : 0 < R) (a b : ℝ) :
    Continuous (raw ((segmentFamily z R).restrict (strip a b))) :=
  let F (i : Fin n) := raw ((segmentLaw (z i) R).restrict (strip a b))
  let hc : Continuous (fun w : ℂ => ∑ i, F i w) :=
    continuous_finsetSum _ (fun i _ => continuous_raw_segmentLaw_restrict (z i) R a b)
  let he (w : ℂ) : raw ((segmentFamily z R).restrict (strip a b)) w =
      (n : ℝ)⁻¹ * ∑ i, F i w :=
    let h₁ (i : Fin n) := (segmentLaw_integrable (z i) w hR).restrict (s := strip a b)
    by simpa only [segmentFamily, uniformMixture_restrict, F, raw] using uniformMixture_integral h₁
  ((continuous_const (y := (n : ℝ)⁻¹)).mul hc).congr (fun w => (he w).symm)

theorem raw_segmentFamily_upper (hn : 0 < n) (hr : 0 < r)
    (hprod : ∀ x ∈ K, ∏ i, (‖x - z i‖ + 2*r) < Real.exp ((n:ℝ) * l)) (hw : w ∈ sweep K r) :
    raw (segmentFamily z (r/2)) w < l :=
  let ⟨x, hx, hwx⟩ := exists_dist_le_of_sweep hw
  let h₁ (i : Fin n) := segmentLaw_integrable (z i) w (half_pos hr)
  let h₂ (i : Fin n) : raw (segmentLaw (z i) (r/2)) w ≤ 1 * Real.log (‖x - z i‖ + 2*r) :=
    (raw_segmentLaw_le (z i) hr hwx).trans_eq (one_mul _).symm
  let h₃ := average_lt_of_prod_lt hn one_pos
    (fun i => add_pos_of_nonneg_of_pos (norm_nonneg (x-z i)) (mul_pos two_pos hr)) (hprod x hx) h₂
  (uniformMixture_integral h₁).trans_lt (h₃.trans_eq (one_mul _))

theorem mix_shadow_segmentFamily_upper (hn : 0 < n) (hr : 0 < r)
    (hprod : ∀ x ∈ K, ∏ i, (‖x - z i‖ + 2*r) < Real.exp ((n:ℝ) * l)) (hw : w ∈ sweep K r) :
    mix (shadow (segmentFamily z (r/2))) (height (r/2)) w.re < (r/2) * l :=
  let ⟨x, hx, hwx⟩ := exists_dist_le_of_sweep hw
  let δ : ℝ≥0 := ⟨r/2, (half_pos hr).le⟩
  let hδ : δ ≠ 0 := NNReal.coe_ne_zero.mp (half_pos hr).ne'
  let h₁ (i : Fin n) := height_shift_integrable (z i).re w.re (half_pos hr) hδ
  let h₂ (i : Fin n) := mix_flatLaw_height_le (z i) hr hwx
  let h₃ := average_lt_of_prod_lt hn (half_pos hr)
    (fun i => add_pos_of_nonneg_of_pos (norm_nonneg (x-z i)) (mul_pos two_pos hr)) (hprod x hx) h₂
  let he := (uniformMixture_integral h₁).trans_lt h₃
  (congrArg (fun μ => mix μ (height (r/2)) w.re) (shadow_segmentFamily z (r/2))).trans_lt he

theorem paperSource_of_margin : MarginSource :=
  fun _ hK _ _ z r hn hr hz hcenter hprod =>
    let hR := half_pos hr
    let δ : ℝ≥0 := ⟨r/2, hR.le⟩
    let hd : NullSingletonClass (uniformMixture (fun i => flatLaw (z i).re (r/2))) :=
      uniformMixture_diffuse (fun i => flatLaw_diffuse (z i).re _)
    ⟨segmentFamily z (r/2), uniformMixture_prob hn (fun i => segmentLaw_prob (z i) hR),
      { supp := uniformMixture_ae (fun i => segmentLaw_ae hK (hz i) (half_le_self hr.le))
        diffuse := (shadow_segmentFamily z (r/2)).symm ▸ hd
        center := center_shadow_segmentFamily hR hcenter
        proj := ⟨δ, NNReal.coe_ne_zero.mp hR.ne',
          fun _ hw => mix_shadow_segmentFamily_upper hn hr hprod hw⟩
        finite := fun w => uniformMixture_integrable hn (fun i => segmentLaw_integrable (z i) w hR)
        cont := continuous_raw_segmentFamily_restrict z hR
        upper := fun _ hw => raw_segmentFamily_upper hn hr hprod hw }⟩

#print axioms raw_segmentFamily_upper
#print axioms mix_shadow_segmentFamily_upper
#print axioms paperSource_of_margin
#print axioms average_lt_of_prod_lt
#print axioms shadow_segmentFamily
#print axioms center_shadow_segmentFamily
#print axioms continuous_raw_segmentFamily_restrict
end
end Erdos509
