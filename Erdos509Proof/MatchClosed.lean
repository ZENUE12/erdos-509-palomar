module

public import Erdos509Proof.MatchOpen

@[expose] public section


namespace CoveringObstacle.Exact
open Filter Topology Set MeasureTheory
open scoped Classical Function
noncomputable section

/-!
# Merging touching intervals

The closure of the open set is covered by closures of finitely many open
components. We deduplicate the components of the closed set itself. Each
resulting interval contains an original open point in its interior.
-/

variable {Ω P t : Set ℝ} {x : ℝ}

lemma compact_component_interval (hc : IsCompact P) (hx : x ∈ P) :
    connectedComponentIn P x =
      Icc (sInf (connectedComponentIn P x)) (sSup (connectedComponentIn P x)) :=
  let hs := connectedComponentIn_subset P x
  let hcl := closure_minimal hs hc.isClosed
  let hp : IsPreconnected (closure (connectedComponentIn P x)) :=
    isPreconnected_connectedComponentIn.closure
  let hu : IsClosed (connectedComponentIn P x) := isClosed_of_closure_subset
    (hp.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) hcl)
  eq_Icc_of_connected_compact (isConnected_connectedComponentIn_iff.mpr hx)
    (hc.of_isClosed_subset hu hs)

lemma closure_component_subset (hx : x ∈ Ω) :
    closure (connectedComponentIn Ω x) ⊆ connectedComponentIn (closure Ω) x :=
  isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx)) (closure_mono (connectedComponentIn_subset Ω x))

lemma open_point_in_closed_component {y : ℝ} {a b : ℝ} (ho : IsOpen Ω)
    (hx : x ∈ Ω) (hxy : x ∈ connectedComponentIn (closure Ω) y)
    (he : connectedComponentIn (closure Ω) y = Icc a b) :
    x ∈ Ioo a b :=
  let eq : connectedComponentIn (closure Ω) x = Icc a b :=
    (connectedComponentIn_eq hxy).symm.trans he
  let hsub : connectedComponentIn Ω x ⊆ Icc a b :=
    eq ▸ connectedComponentIn_mono x subset_closure
  let h := interior_maximal hsub ho.connectedComponentIn (mem_connectedComponentIn hx)
  (interior_Icc (a := a) (b := b)) ▸ h

/-- The closed component intervals are pairwise disjoint. Touching
closures of open components have therefore already been merged. -/
theorem merged_intervals (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (ht : t ⊆ Ω) (hf : t.Finite)
    (hcov : closure Ω ⊆ ⋃ i ∈ t, closure (connectedComponentIn Ω i)) :
    ∃ (n : ℕ) (a b : Fin n → ℝ),
      (∀ i, a i < b i) ∧
      Pairwise (Disjoint on fun i => Icc (a i) (b i)) ∧
      closure Ω = ⋃ i, Icc (a i) (b i) ∧
      Ω ⊆ ⋃ i, Ioo (a i) (b i) ∧
      ∀ i, ∃ x ∈ Icc (a i) (b i), x ∈ Ω :=
  let P := closure Ω
  let F := connectedComponentIn P '' t
  letI : Fintype F := (hf.image (connectedComponentIn P)).fintype
  let n := Fintype.card F
  let e : Fin n ≃ F := (Fintype.equivFin F).symm
  let I : Fin n → Set ℝ := fun i => (e i).val
  let a := fun i => sInf (I i)
  let b := fun i => sSup (I i)
  let data (i : Fin n) : ∃ y ∈ t, connectedComponentIn P y = I i := (e i).property
  let eq (i : Fin n) : I i = Icc (a i) (b i) :=
    let ⟨_,hy,he⟩ := data i
    let h := compact_component_interval hc (subset_closure (ht hy))
    he.symm.trans (h.trans (congrArg (fun s => Icc (sInf s) (sSup s)) he))
  let open_mem (i : Fin n) (z : ℝ) (hz : z ∈ Ω) (hzi : z ∈ I i) :
      z ∈ Ioo (a i) (b i) :=
    let ⟨_,_,he⟩ := data i
    open_point_in_closed_component ho hz (he.symm ▸ hzi) (he.trans (eq i))
  let hits (i : Fin n) : ∃ x ∈ I i, x ∈ Ω :=
    let ⟨y,hy,he⟩ := data i
    ⟨y,he ▸ mem_connectedComponentIn (subset_closure (ht hy)),ht hy⟩
  let nondeg (i : Fin n) : a i < b i :=
    let ⟨z,hzi,hz⟩ := hits i
    let h := open_mem i z hz hzi
    h.1.trans h.2
  let disj : Pairwise (Disjoint on fun i => Icc (a i) (b i)) :=
    fun i j hij => disjoint_left.mpr fun z hzi hzj =>
      let ⟨y,_,hy⟩ := data i
      let ⟨w,_,hw⟩ := data j
      let hyz : z ∈ connectedComponentIn P y := (hy.trans (eq i)).symm ▸ hzi
      let hwz : z ∈ connectedComponentIn P w := (hw.trans (eq j)).symm ▸ hzj
      let hij' := hy.symm.trans ((connectedComponentIn_eq hyz).trans
        ((connectedComponentIn_eq hwz).symm.trans hw))
      hij (e.injective (Subtype.ext hij'))
  let cover (z : ℝ) (hz : z ∈ P) : ∃ i, z ∈ I i :=
    let ⟨y,hy,hzy⟩ := mem_iUnion₂.mp (hcov hz)
    let v : F := ⟨connectedComponentIn P y,mem_image_of_mem _ hy⟩
    let i := e.symm v
    let he : connectedComponentIn P y = I i := congrArg Subtype.val (e.apply_symm_apply v).symm
    ⟨i,he ▸ closure_component_subset (ht hy) hzy⟩
  let closed_cover : P = ⋃ i, Icc (a i) (b i) :=
    Subset.antisymm
      (fun z hz =>
        let ⟨i,hzi⟩ := cover z hz
        mem_iUnion.mpr ⟨i,eq i ▸ hzi⟩)
      (iUnion_subset fun i =>
        let ⟨y,_,he⟩ := data i
        (he.trans (eq i)) ▸ connectedComponentIn_subset P y)
  let open_cover : Ω ⊆ ⋃ i, Ioo (a i) (b i) :=
    fun z hz =>
      let ⟨i,hzi⟩ := cover z (subset_closure hz)
      mem_iUnion.mpr ⟨i,open_mem i z hz hzi⟩
  ⟨n,a,b,nondeg,disj,closed_cover,open_cover,
    fun i =>
      let ⟨z,hzi,hz⟩ := hits i
      ⟨z,eq i ▸ hzi,hz⟩⟩

#print axioms merged_intervals

end
end CoveringObstacle.Exact
