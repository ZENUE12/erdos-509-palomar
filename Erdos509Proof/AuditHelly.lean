module

public import Erdos509Proof.AuditMerge
public import Mathlib.Analysis.Convex.Radon

@[expose] public section


/-! Compactness and planar Helly provide finite enclosing-disk witnesses.
All radii remain closed. No uniqueness of a center is needed. -/
namespace Erdos509
open Set Metric
open scoped Classical

/-- If a set can be enclosed at every larger radius, it can be enclosed at this radius. -/
theorem enclosing_center_limit {K : Set ℂ} (hne : K.Nonempty) {r : ℝ}
    (h : ∀ s : ℝ, r < s → ∃ c : ℂ, K ⊆ closedBall c s) :
    ∃ c : ℂ, K ⊆ closedBall c r :=
  let ⟨z, hz⟩ := hne
  let R := {s : ℝ // r < s}
  let r₀ : R := ⟨r + 1, lt_add_one r⟩
  let B := closedBall z r₀.val
  let D (s : R) := ⋂ x : K, closedBall (x : ℂ) s.val
  let hd (s : R) : IsClosed (D s) := isClosed_iInter (fun _ => isClosed_closedBall)
  let hF (I : Finset R) : (B ∩ ⋂ s ∈ I, D s).Nonempty :=
    let ⟨s, _, hs⟩ := (insert r₀ I : Finset R).exists_min_image
      (fun a => a.val) (Finset.insert_nonempty r₀ I)
    let ⟨c, hc⟩ := h s.val s.property
    let hc' (x : ℂ) (hx : x ∈ K) : dist c x ≤ s.val :=
      (dist_comm _ _).trans_le (mem_closedBall.mp (hc hx))
    ⟨c, mem_closedBall.mpr ((hc' z hz).trans (hs r₀ (Finset.mem_insert_self _ _))),
      mem_iInter₂.mpr (fun a ha => mem_iInter.mpr (fun x : K => mem_closedBall.mpr
        ((hc' x x.property).trans (hs a (Finset.mem_insert_of_mem ha)))))⟩
  let ⟨c, _, hc⟩ := (isCompact_closedBall z r₀.val).inter_iInter_nonempty D hd hF
  ⟨c, fun x hx => mem_closedBall.mpr <| le_of_forall_gt_imp_ge_of_dense <| fun s hs =>
    (dist_comm _ _).trans_le (mem_closedBall.mp
      (mem_iInter.mp (mem_iInter.mp hc ⟨s, hs⟩) ⟨x, hx⟩))⟩

#print axioms enclosing_center_limit

/-- Planar Helly at one radius. A triple may repeat points. -/
theorem enclosing_center_of_triples {K : Set ℂ} (hne : K.Nonempty) {r : ℝ}
    (h : ∀ v : Fin 3 → K, ∃ c : ℂ, ∀ i, dist (v i : ℂ) c ≤ r) :
    ∃ c : ℂ, K ⊆ closedBall c r :=
  let D (x : K) := closedBall (x : ℂ) r
  let hF (I : Finset K) (hi : I.card ≤ Module.finrank ℝ ℂ + 1) :
      (⋂ x ∈ I, D x).Nonempty :=
    let hcard : Fintype.card I ≤ Fintype.card (Fin 3) :=
      (Fintype.card_coe I).trans_le <| hi.trans_eq <|
        (congrArg (· + 1) Complex.finrank_real_complex).trans (Fintype.card_fin _).symm
    let e := (Function.Embedding.nonempty_of_card_le hcard).some
    let d := fun _ : Fin 3 => (⟨hne.choose, hne.choose_spec⟩ : K)
    let v := Function.extend e (fun a : I => a.val) d
    let hv (a : I) : v (e a) = a.val := e.injective.extend_apply _ _ _
    let ⟨c, hc⟩ := h v
    ⟨c, mem_iInter₂.mpr (fun x hx =>
      let a : I := ⟨x, hx⟩
      let he := congrArg (fun z : K => dist (z : ℂ) c) (hv a)
      mem_closedBall.mpr ((dist_comm _ _).trans_le (he.symm.trans_le (hc (e a)))))⟩
  let ⟨c, hc⟩ := Convex.helly_theorem_compact' (F := D) (fun _ => convex_closedBall _ _)
    (fun _ => isCompact_closedBall _ _) hF
  ⟨c, fun x hx => mem_closedBall.mpr ((dist_comm _ _).trans_le
    (mem_closedBall.mp (mem_iInter.mp hc ⟨x, hx⟩)))⟩

#print axioms enclosing_center_of_triples

/-- Tuples that meet or exceed r from every proposed center. -/
def obstructingTriples (K : Set ℂ) (r : ℝ) : Set (Fin 3 → K) :=
  ⋂ c : ℂ, ⋃ i : Fin 3, {v | r ≤ dist (v i : ℂ) c}

theorem closed_obstructingTriples (K : Set ℂ) (r : ℝ) :
    IsClosed (obstructingTriples K r) :=
  isClosed_iInter (fun _ => isClosed_iUnion_of_finite (fun i =>
    isClosed_le continuous_const
      ((continuous_subtypeVal.comp (continuous_apply i)).dist continuous_const)))

theorem obstructingTriples_antitone (K : Set ℂ) : Antitone (obstructingTriples K) :=
  fun _ _ h _ hv => mem_iInter.mpr (fun c =>
    let ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hv c)
    mem_iUnion.mpr ⟨i, h.trans hi⟩)

theorem obstructingTriples_nonempty {K : Set ℂ} (hne : K.Nonempty) {r : ℝ}
    (h : ¬∃ c : ℂ, K ⊆ closedBall c r) : (obstructingTriples K r).Nonempty :=
  let hbad : ¬∀ v : Fin 3 → K, ∃ c : ℂ, ∀ i, dist (v i : ℂ) c ≤ r :=
    fun hx => h (enclosing_center_of_triples hne hx)
  let ⟨v, hv⟩ := not_forall.mp hbad
  ⟨v, mem_iInter.mpr (fun c =>
    let ⟨i, hi⟩ := not_forall.mp (not_exists.mp hv c)
    mem_iUnion.mpr ⟨i, (lt_of_not_ge hi).le⟩)⟩

theorem universal_triple {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ v : Fin 3 → K, ∀ r : ℝ, (¬∃ c : ℂ, K ⊆ closedBall c r) →
      v ∈ obstructingTriples K r :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R := {r : ℝ // ¬∃ c : ℂ, K ⊆ closedBall c r}
  let hneg : ¬∃ c : ℂ, K ⊆ closedBall c (-1) :=
    fun h =>
      let ⟨_, hc⟩ := h
      (not_le.mpr (lt_of_lt_of_le neg_one_lt_zero dist_nonneg)) (mem_closedBall.mp
        (hc hne.choose_spec))
  let r₀ : R := ⟨-1, hneg⟩
  let D (a : R) := obstructingTriples K a.val
  let hF (I : Finset R) : (univ ∩ ⋂ a ∈ I, D a).Nonempty :=
    let ⟨s, _, hs⟩ := (insert r₀ I : Finset R).exists_max_image
      (fun a => a.val) (Finset.insert_nonempty _ _)
    let ⟨v, hv⟩ := obstructingTriples_nonempty hne s.property
    ⟨v, mem_univ _, mem_iInter₂.mpr (fun a ha =>
      obstructingTriples_antitone K (hs a (Finset.mem_insert_of_mem ha)) hv)⟩
  let ⟨v, _, hv⟩ := isCompact_univ.inter_iInter_nonempty D
    (fun _ => closed_obstructingTriples _ _) hF
  ⟨v, fun r hr => mem_iInter.mp hv ⟨r, hr⟩⟩

#print axioms universal_triple

theorem finite_witness {K : Set ℂ} (hK : IsCompact K) :
    ∃ W : Set ℂ, W.Finite ∧ W ⊆ K ∧
      ∀ c : ℂ, ∀ r : ℝ, W ⊆ closedBall c r → ∃ d : ℂ, K ⊆ closedBall d r :=
  if hne : K.Nonempty then
    let ⟨v, hv⟩ := universal_triple hK hne
    let f := fun i : Fin 3 => (v i : ℂ)
    ⟨range f, finite_range f, range_subset_iff.mpr (fun i => (v i).property),
      fun c _ hc => enclosing_center_limit hne <| fun s hs =>
        Classical.byContradiction (fun hneg =>
          let ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp (hv s hneg) c)
          let hle : s ≤ dist (v i : ℂ) c := hi
          hs.not_ge (hle.trans (mem_closedBall.mp (hc (mem_range_self i)))))⟩
  else
    ⟨∅, finite_empty, empty_subset _, fun c _ _ => ⟨c, fun z hz => (hne ⟨z, hz⟩).elim⟩⟩

/-- One finite set preserves every subfamily's enclosing-radius constraints. -/
theorem simultaneous_witnesses {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) :
    ∃ W : Set ℂ, W.Finite ∧ W ⊆ ⋃ i, K i ∧
      ∀ I : Set ι, ∀ c : ℂ, ∀ r : ℝ, (∀ i ∈ I, W ∩ K i ⊆ closedBall c r) →
        ∃ d : ℂ, ∀ i ∈ I, K i ⊆ closedBall d r :=
  let A (I : Set ι) := ⋃ i : I, K i.val
  let ha (I : Set ι) : IsCompact (A I) := isCompact_iUnion (fun i : I => hK i.val)
  let X (I : Set ι) := (finite_witness (ha I)).choose
  let hx (I : Set ι) := (finite_witness (ha I)).choose_spec
  let W := ⋃ I, X I
  let hW : W.Finite := finite_iUnion (fun I => (hx I).1)
  let hsub : W ⊆ ⋃ i, K i := iUnion_subset (fun I =>
    (hx I).2.1.trans (iUnion_subset (fun i : I => subset_iUnion K i.val)))
  ⟨W, hW, hsub, fun I c r hc =>
    let hbound : X I ⊆ closedBall c r :=
      fun _ hz =>
        let ⟨i, hi⟩ := mem_iUnion.mp ((hx I).2.1 hz)
        hc i.val i.property ⟨subset_iUnion X I hz, hi⟩
    let ⟨d, hd⟩ := (hx I).2.2 c r hbound
    ⟨d, fun i hi => (subset_iUnion (fun j : I => K j.val) ⟨i, hi⟩).trans hd⟩⟩

#print axioms finite_witness
#print axioms simultaneous_witnesses
end Erdos509
