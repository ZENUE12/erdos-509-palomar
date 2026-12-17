module

public import Erdos509Proof.PaperSource
public import Erdos509Proof.MatchPotential
public import Erdos509Proof.AuditFiber
public import Erdos509Proof.TrialProduct

@[expose] public section


/-!
Assembly of the projected real model for a compact planar source with a
strict margin. The single-interval case is excluded using its exact midpoint.
-/
namespace Erdos509
open Set MeasureTheory Filter Topology CoveringObstacle.Exact
noncomputable section

structure Alignment (K : Set ℂ) (l : ℝ) (μ : Measure ℂ) (σ : Measure ℝ)
    {n : ℕ} (a b : Fin n → ℝ) : Prop where
  compact : IsCompact K
  source : PaperSource K l μ
  initial : RealObstacle (shadow μ) σ l
  bounded : ∃ M, boundedSupport σ M
  parts : ComponentMatching (shadow μ) σ (Complex.re '' K) n a b

variable {μ : Measure ℂ} {σ : Measure ℝ} {K : Set ℂ} {l : ℝ}
  {n : ℕ} {a b : Fin n → ℝ}

lemma shadow_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (shadow μ) := by
  constructor
  rw [shadow, Measure.map_apply Complex.continuous_re.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem align (hK : IsCompact K) [IsProbabilityMeasure μ] (hμ : PaperSource K l μ) :
    ∃ (σ : Measure ℝ) (n : ℕ) (a b : Fin n → ℝ), IsProbabilityMeasure σ ∧
      Alignment K l μ σ a b := by
  let hp := shadow_prob (μ := μ)
  have hL := hK.image Complex.continuous_re
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn continuous_id'.continuousOn
  have hs : ∀ᵐ t ∂shadow μ, t ∈ Complex.re '' K :=
    (ae_map_iff Complex.continuous_re.measurable.aemeasurable hL.measurableSet).mpr
      (hμ.supp.mono (fun z hz => ⟨z,hz,rfl⟩))
  have hm : boundedSupport (shadow μ) M :=
    hs.mono (fun t ht => (Real.norm_eq_abs _).symm.trans_le (hM _ ht))
  obtain ⟨σ,hσ,hb,ho⟩ := exists_real_obstacle hm l
  have hm' := supported_mono hm (le_add_of_nonneg_right
    (show 0 ≤ max (12*M) (Real.exp (l+2)) + 1 by
      linarith only [Real.exp_pos (l+2), le_max_right (12*M) (Real.exp (l+2))]))
  rw [← add_assoc] at hm'
  obtain ⟨δ,hd,hgap⟩ := hμ.proj
  have hg (x : ℝ) (hx : x ∈ Complex.re '' K) :
      0 < (mix σ hinge - mix (shadow μ) hinge) x := by
    obtain ⟨w,hw,rfl⟩ := hx
    exact sub_pos.mpr (ho.strict_of_height hm' hb hd (hgap w hw))
  obtain ⟨n,a,b,H⟩ := matching_components hL hs hm' hb ho.compact
    (fun x => sub_nonneg.mpr (ho.order x)) hg
  exact ⟨σ,n,a,b,hσ, hK,hμ,ho,⟨_,hb⟩,H⟩

namespace Alignment
variable (A : Alignment K l μ σ a b)
include A

lemma log_real [IsProbabilityMeasure σ] (i : Fin n) (x : ℝ) (hx : x ∈ Icc (a i) (b i)) :
    (∫ t, Real.log (x-t) ∂σ) = l :=
  (mix_log_reverse σ x).symm.trans
    (matched_log_eq A.parts A.initial A.bounded.choose_spec i x hx)

lemma log_cont [IsProbabilityMeasure σ] (i : Fin n) :
    Continuous (fun x => ∫ t in Icc (a i) (b i), Real.log (x-t) ∂σ) :=
  matched_restriction_continuous A.parts A.initial A.bounded.choose_spec i

lemma total_length [IsProbabilityMeasure σ] :
    (∑ i, (b i - a i)) ≤ 4 * Real.exp l :=
  matched_length A.parts A.initial.log_input

lemma multiple [IsProbabilityMeasure σ] (hfar : ∃ w ∈ K, 2 * Real.exp l ≤ w.re) :
    1 < n := by
  rcases (Nat.one_le_iff_ne_zero.mpr A.parts.nonempty.ne').eq_or_lt with he|hlt
  · subst n
    obtain ⟨h1,h2⟩ := matched_single A.parts A.initial.log_input
    obtain ⟨w,hw,hx⟩ := hfar
    obtain ⟨i,hi⟩ := mem_iUnion.mp (A.parts.inside ⟨w,hw,rfl⟩)
    rw [Subsingleton.elim i (0 : Fin 1)] at hi
    rw [A.initial.moment, A.source.center] at h2
    linarith only [hi.2,h1,h2,hx]
  · exact hlt

lemma mass_strip (i : Fin n) :
    μ (strip (a i) (b i)) = σ (Icc (a i) (b i)) :=
  (Measure.map_apply Complex.continuous_re.measurable measurableSet_Icc).symm.trans
    (A.parts.matched i).mass

lemma mass_pos (i : Fin n) : 0 < μ (strip (a i) (b i)) :=
  (A.parts.positive i).2.trans_eq (A.mass_strip i).symm

lemma hit (i : Fin n) : (slab K (a i) (b i)).Nonempty := by
  have hp : (μ.restrict (strip (a i) (b i))) ≠ 0 :=
    fun he => (A.mass_pos i).ne' (by rw [← Measure.restrict_apply_univ, he]; rfl)
  have hkm : ∀ᵐ z ∂μ.restrict (strip (a i) (b i)), z ∈ K :=
    ae_restrict_of_ae A.source.supp
  have h' : ∀ᵐ z ∂μ.restrict (strip (a i) (b i)), z ∈ strip (a i) (b i) :=
    ae_restrict_mem (measurableSet_Icc.preimage Complex.continuous_re.measurable)
  let : NeZero (μ.restrict (strip (a i) (b i))) := ⟨hp⟩
  exact (hkm.and h').exists

lemma interior (i : Fin n) {w : ℂ} (hw : w ∈ slab K (a i) (b i)) :
    w.re ∈ Ioo (a i) (b i) := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.parts.inside ⟨w,hw.1,rfl⟩)
  by_cases h : j = i
  · exact h ▸ hj
  · exact False.elim (disjoint_left.mp (A.parts.disjoint h) (Ioo_subset_Icc_self hj) hw.2)
end Alignment

lemma unswept_hit {r : ℝ} (A : Alignment (sweep K r) l μ σ a b) (hr : 0 < r)
    (i : Fin n) : (slab K (a i) (b i)).Nonempty := by
  let F := fun t : K => ({t.val} : Set ℂ)
  have he : ⋃ t, F t = K := iUnion_of_singleton_coe K
  have hc : Complex.re '' sweep (⋃ t, F t) r ⊆ ⋃ i, Ioo (a i) (b i) := by
    rw [he]
    exact A.parts.inside
  have hm (j : Fin n) : (slab (sweep (⋃ t, F t) r) (a j) (b j)).Nonempty := by
    rw [he]
    exact A.hit j
  obtain ⟨p,hp,hs,_⟩ := assign_swept_intervals (K := F) (fun _ => isConnected_singleton)
    hr A.parts.disjoint hc hm
  obtain ⟨t,ht⟩ := hp i
  have hg := hs i
  rw [he] at hg
  exact ⟨t.val,hg.subset (mem_iUnion.mpr ⟨⟨t,ht⟩,mem_singleton _⟩)⟩

#print axioms align
#print axioms Alignment.multiple
#print axioms unswept_hit
end
end Erdos509
