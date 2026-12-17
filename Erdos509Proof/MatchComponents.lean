module

public import Erdos509Proof.MatchClosed

@[expose] public section


namespace CoveringObstacle.Exact
open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Closed interval matching obtained from the positivity set

This is the geometric and convex-order part of Section 2.3. It requires the
compactly supported nonnegative hinge excess and its strict positivity on the
source set. The potential identities are separate analytic statements.
-/

structure ComponentMatching (ν σ : Measure ℝ) (L : Set ℝ) (n : ℕ)
    (a b : Fin n → ℝ) : Prop where
  nonempty : 0 < n
  nondeg : ∀ i, a i < b i
  disjoint : Pairwise (Disjoint on fun i => Icc (a i) (b i))
  closure_eq : closure {x | 0 < (mix σ hinge - mix ν hinge) x} = ⋃ i, Icc (a i) (b i)
  exceptional : ((⋃ i, Icc (a i) (b i)) \ {x | 0 < (mix σ hinge - mix ν hinge) x}).Finite
  inside : L ⊆ ⋃ i, Ioo (a i) (b i)
  supported : ∀ᵐ t ∂σ, t ∈ ⋃ i, Icc (a i) (b i)
  matched : ∀ i, IntervalMatch ν σ (a i) (b i)
  positive : ∀ i, 0 < ν (Icc (a i) (b i)) ∧ 0 < σ (Icc (a i) (b i))

variable {L : Set ℝ} {M : ℝ} {ν σ : Measure ℝ} [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ]

theorem matching_components (hL : IsCompact L) (hv : ∀ᵐ t ∂ν, t ∈ L)
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hc : HasCompactSupport (mix σ hinge - mix ν hinge))
    (hd : ∀ x, 0 ≤ (mix σ hinge - mix ν hinge) x)
    (hp : ∀ x ∈ L, 0 < (mix σ hinge - mix ν hinge) x) :
    ∃ (n : ℕ) (a b : Fin n → ℝ), ComponentMatching ν σ L n a b :=
  let D := mix σ hinge - mix ν hinge
  let Ω := {x | 0 < D x}
  let hsub : L ⊆ Ω := fun x hx => hp x hx
  let ho : IsOpen Ω := isOpen_lt continuous_const
    ((mix_continuous hsM hinge_continuous).sub (mix_continuous hnM hinge_continuous))
  let hcl : IsCompact (closure Ω) :=
    (show IsCompact (tsupport D) from hc).closure_of_subset
      (fun x hx => subset_tsupport D (show 0 < D x from hx).ne')
  let hhit := fun x (hx : x ∈ Ω) => positive_component_meets hv hnM hsM rfl ho hcl hx
  let ⟨_,ht,hf,hcov⟩ := finite_component_selection hL hsub ho hhit
  let hexc := finite_component_exceptions ho hcl (ht.trans hsub) hf hcov
  let ⟨n,a,b,hn,hdisj,he,hopen,hpos⟩ := merged_intervals ho hcl (ht.trans hsub) hf hcov
  let P := ⋃ i, Icc (a i) (b i)
  let hΩP : Ω ⊆ P := subset_closure.trans he.subset
  let hνP : ∀ᵐ t ∂ν, t ∈ P := hv.mono (fun _ hx => hΩP (hsub hx))
  let hne : 0 < n :=
    let ⟨_,hz⟩ := hνP.exists
    let ⟨i,_⟩ := mem_iUnion.mp hz
    i.pos
  let hle := fun x => sub_nonneg.mp (hd x)
  let hgap (x : ℝ) (hx : x ∉ P) : mix ν hinge x = mix σ hinge x :=
    le_antisymm (hle x) (le_of_not_gt fun h => hx (hΩP (sub_pos.mpr h)))
  let H := simultaneous_matching_positive hn hdisj hνP hnM hsM hle hgap hpos
  ⟨n,a,b,hne,hn,hdisj,he,he ▸ hexc,hsub.trans hopen,H.1,
    fun i => (H.2 i).1,fun i => (H.2 i).2⟩

#print axioms matching_components

end
end CoveringObstacle.Exact
