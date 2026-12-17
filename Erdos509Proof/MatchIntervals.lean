module

public import Erdos509Proof.MatchGap

@[expose] public section


namespace CoveringObstacle.Exact
open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Matching restrictions on every component simultaneously

The same two measures and the same finite family occur in every conclusion.
There is no sectional rescaling or replacement of measures.
-/

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}
variable {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ] {M : ℝ}

theorem gaps_of_finite_disjoint (hn : ∀ i, a i < b i)
    (hd : Pairwise (Disjoint on fun i => Icc (a i) (b i))) (i : ι) :
    IntervalGaps (⋃ j, Icc (a j) (b j)) (a i) (b i) :=
  let P := ⋃ j, Icc (a j) (b j)
  let Q := ⋃ j ∈ {j | j ≠ i}, Icc (a j) (b j)
  let hc : IsClosed Q := (Set.toFinite {j | j ≠ i}).isClosed_biUnion
    (fun _ _ => isClosed_Icc)
  let hsub (t : ℝ) (ht : t ∈ Icc (a i) (b i)) : t ∉ Q :=
    fun h =>
      let ⟨_,hji,hj⟩ := mem_iUnion₂.mp h
      disjoint_left.mp (hd hji) hj ht
  let hout (t : ℝ) (ht : t ∉ Q) (hi : t ∉ Icc (a i) (b i)) : t ∉ P :=
    fun h =>
      let ⟨j,hj⟩ := mem_iUnion.mp h
      if hji : j = i then hi (hji ▸ hj) else ht (mem_iUnion₂.mpr ⟨j,hji,hj⟩)
  let ⟨_,_,hl,hl'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.isOpen_compl.mem_nhds (hsub (a i) ⟨le_rfl,(hn i).le⟩))
  let ⟨_,_,hr,hr'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.isOpen_compl.mem_nhds (hsub (b i) ⟨(hn i).le,le_rfl⟩))
  let ⟨x,hx,hxa⟩ := exists_between hl.1
  let ⟨y,hby,hy⟩ := exists_between hr.2
  ⟨⟨x,hxa,fun t ht =>
      hout t (hl' ⟨hx.trans_le ht.1, ht.2.trans hl.2⟩) (fun h => ht.2.not_ge h.1)⟩,
    ⟨y,hby,fun t ht =>
      hout t (hr' ⟨hr.1.trans ht.1, ht.2.trans_lt hy⟩) (fun h => ht.1.not_ge h.2)⟩⟩

theorem simultaneous_matching_strong (hn : ∀ i, a i < b i)
    (hd : Pairwise (Disjoint on fun i => Icc (a i) (b i)))
    (hv : ∀ᵐ t ∂ν, t ∈ ⋃ i, Icc (a i) (b i))
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hle : ∀ x, mix ν hinge x ≤ mix σ hinge x)
    (he : ∀ x ∉ ⋃ i, Icc (a i) (b i), mix ν hinge x = mix σ hinge x) :
    (∀ᵐ t ∂σ, t ∈ ⋃ i, Icc (a i) (b i)) ∧
      ∀ i, IntervalMatch ν σ (a i) (b i) ∧
        ∀ x ∈ Icc (a i) (b i),
          mix (σ.restrict (Icc (a i) (b i))) hinge x -
              mix (ν.restrict (Icc (a i) (b i))) hinge x =
            mix σ hinge x - mix ν hinge x :=
  let hs := supported_of_gap_coincidence (isClosed_iUnion_of_finite (fun _ => isClosed_Icc))
    hv hnM hsM he
  ⟨hs, fun i =>
    match_from_gaps (hn i) (gaps_of_finite_disjoint hn hd i) hv hs hnM hsM hle he⟩

theorem simultaneous_matching (hn : ∀ i, a i < b i)
    (hd : Pairwise (Disjoint on fun i => Icc (a i) (b i)))
    (hv : ∀ᵐ t ∂ν, t ∈ ⋃ i, Icc (a i) (b i))
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hle : ∀ x, mix ν hinge x ≤ mix σ hinge x)
    (he : ∀ x ∉ ⋃ i, Icc (a i) (b i), mix ν hinge x = mix σ hinge x) :
    (∀ᵐ t ∂σ, t ∈ ⋃ i, Icc (a i) (b i)) ∧ ∀ i, IntervalMatch ν σ (a i) (b i) :=
  let H := simultaneous_matching_strong hn hd hv hnM hsM hle he
  ⟨H.1, fun i => (H.2 i).1⟩

/-- Positivity follows from a strict hinge inequality somewhere on each
interval. It does not require any assertion about the equilibrium potential. -/
theorem simultaneous_matching_positive (hn : ∀ i, a i < b i)
    (hd : Pairwise (Disjoint on fun i => Icc (a i) (b i)))
    (hv : ∀ᵐ t ∂ν, t ∈ ⋃ i, Icc (a i) (b i))
    (hnM : boundedSupport ν M) (hsM : boundedSupport σ M)
    (hle : ∀ x, mix ν hinge x ≤ mix σ hinge x)
    (he : ∀ x ∉ ⋃ i, Icc (a i) (b i), mix ν hinge x = mix σ hinge x)
    (hpos : ∀ i, ∃ x ∈ Icc (a i) (b i), 0 < mix σ hinge x - mix ν hinge x) :
    (∀ᵐ t ∂σ, t ∈ ⋃ i, Icc (a i) (b i)) ∧
      ∀ i, IntervalMatch ν σ (a i) (b i) ∧ 0 < ν (Icc (a i) (b i)) ∧
        0 < σ (Icc (a i) (b i)) :=
  let H := simultaneous_matching_strong hn hd hv hnM hsM hle he
  ⟨H.1, fun i =>
    let S := Icc (a i) (b i)
    let ⟨x,hx,hp⟩ := hpos i
    let hi := H.2 i
    let h0 : 0 ≤ mix (ν.restrict S) hinge x := integral_nonneg (fun _ => le_max_right _ _)
    let hp' : 0 < mix (σ.restrict S) hinge x :=
      h0.trans_lt (sub_pos.mp (hp.trans_eq (hi.2 x hx).symm))
    let hσ : 0 < σ S := pos_iff_ne_zero.mpr fun hz =>
      hp'.ne' ((congrArg (fun μ => mix μ hinge x) (Measure.restrict_eq_zero.mpr hz)).trans
        (integral_zero_measure _))
    ⟨hi.1, hσ.trans_eq hi.1.mass.symm, hσ⟩⟩

#print axioms simultaneous_matching
#print axioms simultaneous_matching_positive

end
end CoveringObstacle.Exact
