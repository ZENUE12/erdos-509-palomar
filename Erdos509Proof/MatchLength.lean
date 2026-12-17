module

public import Erdos509Proof.MatchCompress

@[expose] public section


namespace CoveringObstacle.Exact
open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Length budget and the one-interval center

A contraction followed by the unnormalised arcsine test gives the length
budget. For a single interval the first cosine coefficient additionally fixes
the mean, with no use of uniqueness of an equilibrium law.
-/

variable {ν σ : Measure ℝ} [IsProbabilityMeasure σ] {ℓ : ℝ}

/-- Only a finite exceptional set on the compact model is allowed.
Integrability is required for all other evaluation points in that model. -/
theorem compact_length_bound {P E : Set ℝ}
    (hc : IsCompact P) (hne : P.Nonempty) (he : E.Finite)
    (hlog : ∀ x ∈ P, x ∉ E →
      Integrable (fun t => Real.log (x - t)) σ ∧ (∫ t, Real.log (x - t) ∂σ) = ℓ) :
    volume.real P ≤ 4 * Real.exp ℓ :=
  if hp : 0 < volume.real P then
    let r := volume.real P / 2
    let hr : 0 < r := half_pos hp
    let hI : Icc (r-r) (r+r) = Icc 0 (volume.real P) :=
      congrArg₂ Icc (sub_self r) (add_halves _)
    let ht : ∀ᵐ t ∂σ, closeGaps P t ∈ Icc (r-r) (r+r) :=
      Eventually.of_forall fun t => hI.symm ▸ closeGaps_mem hc t
    let hlift (y : ℝ) (hy : y ∈ Icc (r-r) (r+r)) (ho : y ∉ closeGaps P '' E) :
        ∃ x, closeGaps P x = y ∧ Integrable (fun t => Real.log (x-t)) σ ∧
          (∫ t, Real.log (x-t) ∂σ) = ℓ :=
      let ⟨x,hx,hxy⟩ := closeGaps_onto hc hne (hI ▸ hy)
      ⟨x,hxy,hlog x hx (fun h => ho ⟨x,h,hxy⟩)⟩
    let h := Arc.contracted_potential hr (closeGaps_lipschitz hc).continuous.measurable
      (closeGaps_nonexpanding hc) ht (he.image (closeGaps P)) hlift
    let hz : volume.real P / 2 / 2 ≤ Real.exp ℓ :=
      (Real.exp_log (half_pos hr)).symm.trans_le (Real.exp_le_exp.mpr h)
    show volume.real P ≤ 4 * Real.exp ℓ from by linarith only [hz]
  else (le_of_not_gt hp).trans (mul_nonneg (by norm_num) (Real.exp_pos ℓ).le)

theorem single_interval_mean {a b : ℝ} {E : Set ℝ}
    (hab : a < b) (hs : ∀ᵐ t ∂σ, t ∈ Icc a b) (he : E.Finite)
    (hlog : ∀ x ∈ Icc a b, x ∉ E → (∫ t, Real.log (x - t) ∂σ) = ℓ) :
    b - a = 4 * Real.exp ℓ ∧ (∫ t, t ∂σ) = (a + b) / 2 :=
  let m := (a+b)/2
  let r := (b-a)/2
  let hr : 0 < r := half_pos (sub_pos.mpr hab)
  let hI : Icc (m-r) (m+r) = Icc a b :=
    congrArg₂ Icc (show (a+b)/2 - (b-a)/2 = a from by ring)
      (show (a+b)/2 + (b-a)/2 = b from by ring)
  let ht : ∀ᵐ t ∂σ, t ∈ Icc (m-r) (m+r) := hs.mono fun _ h => hI.symm ▸ h
  let h := Arc.constant_potential hr ht he (fun x hx => hlog x (hI ▸ hx))
  let hlen : (b-a)/2/2 = Real.exp ℓ :=
    (Real.exp_log (half_pos hr)).symm.trans (congrArg Real.exp h.1)
  ⟨by linarith only [hlen], h.2⟩

variable {L : Set ℝ}

theorem matched_length {n : ℕ} {a b : Fin n → ℝ}
    (H : ComponentMatching ν σ L n a b)
    (hlog : ∀ x, 0 < (mix σ hinge - mix ν hinge) x →
      Integrable (fun t => Real.log (x - t)) σ ∧ (∫ t, Real.log (x - t) ∂σ) = ℓ) :
    ∑ i, (b i - a i) ≤ 4 * Real.exp ℓ :=
  let hc : IsCompact (⋃ i, Icc (a i) (b i)) := isCompact_iUnion (fun _ => isCompact_Icc)
  let hne : (⋃ i, Icc (a i) (b i)).Nonempty := H.supported.exists
  (volume_finite_intervals H.nondeg H.disjoint).symm.trans_le <|
    compact_length_bound hc hne H.exceptional (fun x hx ho =>
      hlog x (by_contra fun h => ho ⟨hx,h⟩))

theorem matched_single {a b : Fin 1 → ℝ}
    (H : ComponentMatching ν σ L 1 a b)
    (hlog : ∀ x, 0 < (mix σ hinge - mix ν hinge) x →
      Integrable (fun t => Real.log (x - t)) σ ∧ (∫ t, Real.log (x - t) ∂σ) = ℓ) :
    b 0 - a 0 = 4 * Real.exp ℓ ∧ (∫ t, t ∂σ) = (a 0 + b 0) / 2 :=
  let hs : ∀ᵐ t ∂σ, t ∈ Icc (a 0) (b 0) :=
    H.supported.mono fun _ ht =>
      let ⟨i,hi⟩ := mem_iUnion.mp ht
      Fin.eq_zero i ▸ hi
  single_interval_mean (H.nondeg 0) hs H.exceptional
    (fun x hx ho => (hlog x (by_contra fun h => ho ⟨mem_iUnion.mpr ⟨0,hx⟩,h⟩)).2)

#print axioms compact_length_bound
#print axioms single_interval_mean
#print axioms matched_length
#print axioms matched_single

end
end CoveringObstacle.Exact
