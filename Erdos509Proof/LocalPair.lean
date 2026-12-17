module

public import Erdos509Proof.ProjectionGap

@[expose] public section


/-! Rescale an interval and its associated planar strip by the same similarity. -/
namespace Erdos509
open Set MeasureTheory Filter Topology CoveringObstacle.Exact LocalComparison
noncomputable section

def originalX (a b x : ℝ) := x * ((b-a)/2) + (a+b)/2
def originalZ (a b v : ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨originalX a b p.1, p.2 * ((b-a)/2) + v⟩

section Affine
variable {a b x : ℝ}

lemma original_normX (h : a < b) (x : ℝ) : originalX a b (normX a b x) = x := by
  rw [originalX, normX, div_mul_cancel₀ _ (half_pos (sub_pos.mpr h)).ne', sub_add_cancel]

lemma norm_originalX (h : a < b) (x : ℝ) : normX a b (originalX a b x) = x := by
  rw [normX, originalX, add_sub_cancel_right, mul_div_cancel_right₀ _ (half_pos (sub_pos.mpr h)).ne']

lemma norm_originalZ (h : a < b) (v : ℝ) (p : ℝ × ℝ) :
    normZ a b v (originalZ a b v p) = Smooth.asComplex p := by
  apply Complex.ext <;> simp only [normZ, originalZ, norm_originalX h, Smooth.asComplex,
    add_sub_cancel_right, mul_div_cancel_right₀ _ (half_pos (sub_pos.mpr h)).ne']

lemma original_normZ (h : a < b) (v : ℝ) (w : ℂ) :
    originalZ a b v (Smooth.coords (normZ a b v w)) = w := by
  apply Complex.ext <;> simp only [normZ, originalZ, original_normX h, Smooth.coords,
    div_mul_cancel₀ _ (half_pos (sub_pos.mpr h)).ne', sub_add_cancel]

lemma originalX_cont (a b : ℝ) : Continuous (originalX a b) :=
  (continuous_id'.mul continuous_const).add continuous_const

lemma originalZ_cont (a b v : ℝ) : Continuous (originalZ a b v) :=
  Smooth.asComplex_cont.comp (((originalX_cont a b).comp continuous_fst).prodMk
    ((continuous_snd.mul continuous_const).add continuous_const))

lemma normX_le (h : a < b) : |normX a b x| ≤ 1 ↔ x ∈ Icc a b := by
  have hh := half_pos (sub_pos.mpr h)
  rw [normX, abs_le, le_div_iff₀ hh, div_le_iff₀ hh, mem_Icc]
  constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith

lemma normX_lt (h : a < b) : |normX a b x| < 1 ↔ x ∈ Ioo a b := by
  have hh := half_pos (sub_pos.mpr h)
  rw [normX, abs_lt, lt_div_iff₀ hh, div_lt_iff₀ hh, mem_Ioo]
  constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith

lemma mem_originalX (h : a < b) (hx : x ∈ Icc (-1 : ℝ) 1) : originalX a b x ∈ Icc a b := by
  rw [← normX_le h, norm_originalX h]
  exact abs_le.mpr hx

lemma normalized_order {μ : Measure ℂ} {σ : Measure ℝ}
    (h : IntervalMatch (shadow μ) σ a b) (k : ℝ → ℝ) (hk : ConvexOn ℝ univ k) :
    (∫ z in strip a b, k (normX a b z.re) ∂μ) ≤ ∫ t in Icc a b, k (normX a b t) ∂σ := by
  have hc : Continuous k := continuousOn_univ.mp (hk.continuousOn isOpen_univ)
  have ht : Continuous (fun t => k (normX a b t)) := hc.comp (continuous_normX a b)
  rw [← map_strip ht.measurable]
  refine h.convex _ ht.continuousOn ⟨convex_Icc .., ?_⟩
  intro u _ v _ c d hc' hd he
  have heq : normX a b (c • u + d • v) = c • normX a b u + d • normX a b v := by
    simp only [normX, smul_eq_mul, div_eq_mul_inv]
    linear_combination ((a+b)*2⁻¹*((b-a)*2⁻¹)⁻¹) * he
  dsimp only
  rw [heq]
  exact hk.2 (mem_univ _) (mem_univ _) hc' hd he

lemma nz_norm {ν : Measure ℝ} [NullSingletonClass ν] (h : a < b) (x : ℝ) :
    ∀ᵐ t ∂ν, x ≠ normX a b t := by
  have hn : ∀ᵐ t ∂ν, t ≠ originalX a b x := ae_iff.mpr (by simp)
  filter_upwards [hn] with t ht
  rintro rfl
  exact ht (original_normX h t).symm
end Affine

variable {K : Set ℂ} {l : ℝ} {μ : Measure ℂ} {σ : Measure ℝ}
  {n : ℕ} {a b : Fin n → ℝ}
namespace Alignment
variable (A : Alignment K l μ σ a b)

include A
lemma mass_eq (i : Fin n) :
    (μ.restrict (strip (a i) (b i))).real univ = (σ.restrict (Icc (a i) (b i))).real univ := by
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, Measure.real, Measure.real,
    A.mass_strip i]

lemma mass_pos_real [IsFiniteMeasure μ] (i : Fin n) :
    0 < (μ.restrict (strip (a i) (b i))).real univ := by
  rw [measureReal_restrict_apply_univ]
  exact ENNReal.toReal_pos (A.mass_pos i).ne' (measure_ne_top _ _)

lemma yb (i : Fin n) (v : ℝ) : ∃ C : ℝ, ∀ z ∈ K, ‖(normZ (a i) (b i) v z).im‖ ≤ C :=
  A.compact.exists_bound_of_continuousOn
    (Complex.continuous_im.comp (continuous_normZ (a i) (b i) v)).continuousOn

def pair (i : Fin n) (v : ℝ) :
    Sources (μ.restrict (strip (a i) (b i))) (σ.restrict (Icc (a i) (b i))) where
  X := fun z => normX (a i) (b i) z.re
  W := fun z => (normZ (a i) (b i) v z).im
  T := normX (a i) (b i)
  mx := ((continuous_normX ..).comp Complex.continuous_re).measurable
  mw := (Complex.continuous_im.comp (continuous_normZ ..)).measurable
  mt := (continuous_normX ..).measurable
  bound := max (A.yb i v).choose 0
  nonneg := le_max_right _ _
  bx := (ae_restrict_mem (strip_meas _ _)).mono
    (fun _ hz => (normX_le (A.parts.nondeg i)).mpr hz)
  bw := (ae_restrict_of_ae A.source.supp).mono (fun z hz =>
    (Real.norm_eq_abs _).symm.trans_le (((A.yb i v).choose_spec z hz).trans (le_max_left ..)))
  bt := (ae_restrict_mem measurableSet_Icc).mono
    (fun _ ht => (normX_le (A.parts.nondeg i)).mpr ht)
  ax := fun x => by
    let := A.source.diffuse
    exact ae_restrict_of_ae (ae_of_ae_map Complex.continuous_re.measurable.aemeasurable
      (nz_norm (ν := shadow μ) (A.parts.nondeg i) x))
  at' := fun x => by
    let := A.initial.diffuse
    exact ae_restrict_of_ae (nz_norm (ν := σ) (A.parts.nondeg i) x)
  mass := A.mass_eq i
  order := normalized_order (A.parts.matched i)

end Alignment

#print axioms Alignment.pair
end
end Erdos509
