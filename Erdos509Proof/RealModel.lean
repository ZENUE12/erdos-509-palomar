module

public import Erdos509Proof.LocalPair

@[expose] public section


/-! The normalized line potential, including exterior source data on both
sides of the slit and the precise logarithmic shift of all levels. -/
namespace Erdos509
open Set MeasureTheory Filter Topology CoveringObstacle.Exact LocalComparison CenteredExclusion
noncomputable section

lemma logKernel_axis (d : ℝ) : logKernel d 0 0 = Real.log d := by
  simp [logKernel, Real.log_pow]

lemma normX_change {a b t x : ℝ} (hab : a < b) (hne : t ≠ originalX a b x) :
    Real.log (x - normX a b t) =
      Real.log (originalX a b x - t) - Real.log ((b-a)/2) := by
  have hr := half_pos (sub_pos.mpr hab)
  rw [← Real.log_div (sub_ne_zero.mpr hne.symm) hr.ne']
  congr 1
  unfold originalX normX
  field_simp
  ring

lemma normX_change_ae {ν : Measure ℝ} [NullSingletonClass ν] {a b : ℝ} (hab : a < b)
    (x : ℝ) : ∀ᵐ t ∂ν, Real.log (x - normX a b t) =
      Real.log (originalX a b x - t) - Real.log ((b-a)/2) := by
  have h : ∀ᵐ t ∂ν, t ≠ originalX a b x := ae_iff.mpr (by simp)
  exact h.mono (fun _ ht => normX_change hab ht)

variable {K : Set ℂ} {l : ℝ} {μ : Measure ℂ} {σ : Measure ℝ}
  {n : ℕ} {a b : Fin n → ℝ}

namespace Alignment
variable (A : Alignment K l μ σ a b)
include A

lemma v_axis (i : Fin n) (v x : ℝ) :
    (A.pair i v).v x 0 = ∫ t in Icc (a i) (b i), Real.log (x - normX (a i) (b i) t) ∂σ :=
  integral_congr_ae (Eventually.of_forall (fun _ => logKernel_axis _))

lemma integrable_real (x : ℝ) : Integrable (fun t => Real.log (x-t)) σ :=
  (A.initial.finite x).congr (Eventually.of_forall (log_flip x))

variable [IsProbabilityMeasure σ]

lemma integrable_normX (i : Fin n) (x : ℝ) :
    Integrable (fun t => Real.log (x - normX (a i) (b i) t)) σ := by
  let := A.initial.diffuse
  exact ((A.integrable_real _).sub (integrable_const _)).congr
    ((normX_change_ae (ν := σ) (A.parts.nondeg i) x).mono (fun _ h => h.symm))

lemma v_change (i : Fin n) (v x : ℝ) :
    (A.pair i v).v x 0 =
      (∫ t in Icc (a i) (b i), Real.log (originalX (a i) (b i) x - t) ∂σ) -
        σ.real (Icc (a i) (b i)) * Real.log ((b i - a i)/2) := by
  let := A.initial.diffuse
  rw [A.v_axis, integral_congr_ae (ae_restrict_of_ae
    (normX_change_ae (ν := σ) (A.parts.nondeg i) x)),
    integral_sub (A.integrable_real _).integrableOn (integrable_const _),
    setIntegral_const, smul_eq_mul]

lemma v_cont (i : Fin n) (v : ℝ) : Continuous (fun x => (A.pair i v).v x 0) := by
  simp_rw [A.v_change]
  exact ((A.log_cont i).comp (originalX_cont ..)).sub continuous_const

lemma v_total (i : Fin n) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∫ t, Real.log (x - normX (a i) (b i) t) ∂σ) = l - Real.log ((b i - a i)/2) := by
  let := A.initial.diffuse
  have hi := A.parts.nondeg i
  rw [integral_congr_ae (normX_change_ae (ν := σ) hi x),
    integral_sub (A.integrable_real _) (integrable_const _), integral_const, probReal_univ,
    one_smul, A.log_real i _ (mem_originalX hi hx)]

omit A in
def others (σ : Measure ℝ) (a b : ℝ) : Measure ℝ :=
  (σ.restrict (Icc a b)ᶜ).map (normX a b)

omit [IsProbabilityMeasure σ] in
lemma exterior_bounds (i : Fin n) :
    ∃ ε B : ℝ, 0 < ε ∧
      ∀ᵐ t ∂others σ (a i) (b i), 1 + ε ≤ |t| ∧ |t| ≤ B := by
  let J := Icc (a i) (b i)
  let T := ⋃ j : {j // j ≠ i}, Icc (a j.val) (b j.val)
  let E := insert (2:ℝ) (normX (a i) (b i) '' T)
  have hT : IsCompact T := isCompact_iUnion fun _ => isCompact_Icc
  have hE : IsCompact E := (hT.image (continuous_normX ..)).insert _
  have hne : E.Nonempty := ⟨2,mem_insert _ _⟩
  have hmad (t : ℝ) (ht : t ∈ E) : 1 < |t| := by
    rcases (mem_insert_iff.mp ht) with he|⟨x,hx,rfl⟩
    · rw [he]; norm_num
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact lt_of_not_ge (fun h => disjoint_left.mp (A.parts.disjoint j.property)
      hj ((normX_le (A.parts.nondeg i)).mp h))
  obtain ⟨m,hm,hmin⟩ := hE.exists_isMinOn hne continuous_abs.continuousOn
  obtain ⟨M,hM,hmax⟩ := hE.exists_isMaxOn hne continuous_abs.continuousOn
  have ht : ∀ᵐ x ∂σ.restrict Jᶜ, x ∈ T := by
    filter_upwards [ae_restrict_of_ae A.parts.supported,
      ae_restrict_mem measurableSet_Icc.compl] with x hx hx'
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have ne : j ≠ i := fun e => hx' (by subst j; exact hj)
    exact mem_iUnion.mpr ⟨⟨j,ne⟩,hj⟩
  have he : ∀ᵐ t ∂others σ (a i) (b i), t ∈ E :=
    (ae_map_iff (continuous_normX _ _).measurable.aemeasurable hE.measurableSet).mpr
      (ht.mono (fun x hx => mem_insert_of_mem _ ⟨x,hx,rfl⟩))
  refine ⟨|m|-1, |M|, sub_pos.mpr (hmad m hm), ?_⟩
  filter_upwards [he] with t ht'
  rw [add_sub_cancel]
  exact ⟨hmin ht', hmax ht'⟩

theorem model (i : Fin n) (v : ℝ) : (A.pair i v).Model := by
  obtain ⟨ε,B,he,hb⟩ := A.exterior_bounds i
  refine ⟨fun x => (A.integrable_normX i x).integrableOn, A.v_cont i v,
    others σ (a i) (b i), by unfold others; infer_instance, ε, B,
    l - Real.log ((b i - a i)/2), he, hb, ?_⟩
  intro x hx
  have hs := integral_add_compl (measurableSet_Icc (a := a i) (b := b i))
    (A.integrable_normX i x)
  rw [A.v_total i x hx] at hs
  rw [A.v_axis, others, integral_map (f := fun u => Real.log (x-u)) (continuous_normX _ _).measurable.aemeasurable
    (measurable_const.sub measurable_id).log.aestronglyMeasurable]
  exact eq_sub_of_add_eq hs

end Alignment
#print axioms Alignment.model
end
end Erdos509
