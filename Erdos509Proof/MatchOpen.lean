module

public import Erdos509Proof.MatchIntervals
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section


namespace CoveringObstacle.Exact

open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Components of the open positivity set

Every open component meets the compact source set. Otherwise the source
hinges are affine on its closure, and subtracting them leaves a convex
function bounded above by zero at the two endpoints. Compactness of the
source set then gives a finite subcover. This does not require the source
set itself to have finitely many complementary intervals.
-/

variable {L Ω : Set ℝ} {x a b M : ℝ} {D : ℝ → ℝ}
variable {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]

theorem convex_excess_on_gap (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hg : ∀ᵐ t ∂ν, t ≤ a ∨ b ≤ t) :
    ConvexOn ℝ (Icc a b) (mix σ hinge - mix ν hinge) :=
  let hI : Convex ℝ (Icc a b) := convex_Icc _ _
  let hσ := convex_of_second (mix_continuous hsM hinge_continuous) (mix_hinge_second hsM)
  let ha : ConvexOn ℝ (Icc a b) (fun x => ν.real (Ici b) * x) :=
    (convexOn_id hI).smul measureReal_nonneg
  let hν : ConcaveOn ℝ (Icc a b) (mix ν hinge) :=
    ((concaveOn_const (∫ t in Ici b, t ∂ν) hI).sub ha).congr
      (fun _ hx => (hinge_on_gap hnM hg hx).symm)
  (hσ.subset (subset_univ _) hI).sub hν

lemma open_component_interval (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hx : x ∈ Ω) :
    connectedComponentIn Ω x =
      Ioo (sInf (connectedComponentIn Ω x)) (sSup (connectedComponentIn Ω x)) :=
  let U := connectedComponentIn Ω x
  let hs : U ⊆ closure Ω := (connectedComponentIn_subset Ω x).trans subset_closure
  let hl := hc.bddBelow.mono hs
  let hr := hc.bddAbove.mono hs
  let h₁ : U ⊆ interior (Icc (sInf U) (sSup U)) :=
    interior_maximal (subset_Icc_csInf_csSup hl hr) ho.connectedComponentIn
  let h₂ := (isConnected_connectedComponentIn_iff.mpr hx).Ioo_csInf_csSup_subset hl hr
  Subset.antisymm ((interior_Icc (a := sInf U) (b := sSup U)) ▸ h₁) h₂

lemma open_component_frontier (ho : IsOpen Ω) {y : ℝ}
    (hy : y ∈ closure (connectedComponentIn Ω x))
    (hout : y ∉ connectedComponentIn Ω x) : y ∉ Ω :=
  fun h =>
    let ⟨_, hi, hj⟩ := mem_closure_iff_nhds.mp hy _ (connectedComponentIn_mem_nhds (ho.mem_nhds h))
    let he := (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm
    hout (he ▸ mem_connectedComponentIn h)

lemma open_component_endpoints (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hx : x ∈ Ω) :
    sInf (connectedComponentIn Ω x) ∉ Ω ∧ sSup (connectedComponentIn Ω x) ∉ Ω :=
  let U := connectedComponentIn Ω x
  let a := sInf U
  let b := sSup U
  let hU := open_component_interval ho hc hx
  let hmem : x ∈ Ioo a b := hU ▸ mem_connectedComponentIn hx
  let hab := hmem.1.trans hmem.2
  let hcl : closure U = Icc a b := (congrArg closure hU).trans (closure_Ioo hab.ne)
  let ha : a ∈ closure U := hcl.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
  let hb : b ∈ closure U := hcl.symm ▸ (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)
  let hnot₁ : a ∉ U := fun h =>
    let h' : a ∈ Ioo a b := hU ▸ h
    h'.1.false
  let hnot₂ : b ∉ U := fun h =>
    let h' : b ∈ Ioo a b := hU ▸ h
    h'.2.false
  ⟨open_component_frontier ho ha hnot₁,open_component_frontier ho hb hnot₂⟩

theorem positive_component_meets (hv : ∀ᵐ t ∂ν, t ∈ L)
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hΩ : Ω = {x | 0 < (mix σ hinge - mix ν hinge) x})
    (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) (hx : x ∈ Ω) :
    ∃ t ∈ L, t ∈ connectedComponentIn Ω x :=
  by_contra fun hn =>
    let U := connectedComponentIn Ω x
    let a := sInf U
    let b := sSup U
    let hU := open_component_interval ho hc hx
    let hmem : x ∈ Ioo a b := hU ▸ mem_connectedComponentIn hx
    let hab := hmem.1.trans hmem.2
    let gap : ∀ᵐ t ∂ν, t ≤ a ∨ b ≤ t :=
      hv.mono fun t ht => or_iff_not_imp_left.mpr fun h =>
        le_of_not_gt fun h' => hn ⟨t,ht,hU.symm ▸
          (show t ∈ Ioo a b from ⟨lt_of_not_ge h,h'⟩)⟩
    let bound := (convex_excess_on_gap hnM hsM gap).le_max_of_mem_Icc
      ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ (Ioo_subset_Icc_self hmem)
    let he := open_component_endpoints ho hc hx
    let nonpos (z : ℝ) (hz : z ∉ Ω) : (mix σ hinge - mix ν hinge) z ≤ 0 :=
      le_of_not_gt fun hp => hz (hΩ.symm ▸ hp)
    let hpos : 0 < (mix σ hinge - mix ν hinge) x := (Set.ext_iff.mp hΩ x).mp hx
    hpos.not_ge (bound.trans (max_le (nonpos a he.1) (nonpos b he.2)))

lemma finite_component_selection (hL : IsCompact L) (hsub : L ⊆ Ω) (ho : IsOpen Ω)
    (hh : ∀ x ∈ Ω, ∃ t ∈ L, t ∈ connectedComponentIn Ω x) :
    ∃ t ⊆ L, t.Finite ∧ closure Ω ⊆ ⋃ i ∈ t, closure (connectedComponentIn Ω i) :=
  let cover : L ⊆ ⋃ i ∈ L, connectedComponentIn Ω i :=
    fun i hi => mem_iUnion₂.mpr ⟨i,hi,mem_connectedComponentIn (hsub hi)⟩
  let ⟨t,ht,hf,hcov⟩ := hL.elim_finite_subcover_image
    (fun _ _ => ho.connectedComponentIn) cover
  let cover' : Ω ⊆ ⋃ i ∈ t, closure (connectedComponentIn Ω i) :=
    fun z hz =>
      let ⟨_,hy,hzy⟩ := hh z hz
      let ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (hcov hy)
      let hEq := (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hiy).symm
      let hzi : z ∈ connectedComponentIn Ω i := hEq ▸ mem_connectedComponentIn hz
      mem_iUnion₂.mpr ⟨i,hi,subset_closure hzi⟩
  ⟨t,ht,hf,closure_minimal cover' (hf.isClosed_biUnion (fun _ _ => isClosed_closure))⟩

lemma finite_component_exceptions {t : Set ℝ} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (ht : t ⊆ Ω) (hf : t.Finite)
    (hcov : closure Ω ⊆ ⋃ i ∈ t, closure (connectedComponentIn Ω i)) :
    (closure Ω \ Ω).Finite :=
  let U := connectedComponentIn Ω
  let ends := fun i => ({sInf (U i),sSup (U i)} : Set ℝ)
  let fin : (⋃ i ∈ t, ends i).Finite := hf.biUnion (fun _ _ => (finite_singleton _).insert _)
  fin.subset fun z hz =>
    let ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hcov hz.1)
    let hu := open_component_interval ho hc (ht hi)
    let hm : i ∈ Ioo (sInf (U i)) (sSup (U i)) := hu ▸ mem_connectedComponentIn (ht hi)
    let he := (congrArg closure hu).trans (closure_Ioo (hm.1.trans hm.2).ne)
    let hclosed : z ∈ Icc (sInf (U i)) (sSup (U i)) := he ▸ hzi
    let hnot : z ∉ Ioo (sInf (U i)) (sSup (U i)) :=
      fun h => hz.2 (connectedComponentIn_subset Ω i (hu.symm ▸ h))
    let hz' : z ∈ ends i :=
      if h : z = sInf (U i) then Or.inl h
      else Or.inr (hclosed.2.eq_of_not_lt fun h' => hnot ⟨hclosed.1.lt_of_ne (Ne.symm h),h'⟩)
    mem_iUnion₂.mpr ⟨i,hi,hz'⟩

#print axioms positive_component_meets
#print axioms finite_component_exceptions

end
end CoveringObstacle.Exact
