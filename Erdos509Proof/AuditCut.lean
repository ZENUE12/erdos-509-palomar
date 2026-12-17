module

public import Erdos509Proof.AuditPoly
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section


/-! Truncating the unit disk in the value plane retains the required witnesses.
A compact collection of paths keeps roots in each old open component connected. -/
namespace Erdos509
open Set Metric Polynomial
open scoped Classical

private theorem compact_link (p : ℂ[X]) (r s : RootIndex p) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ openFiber p ∧
      ((s : ℂ) ∈ connectedComponentIn (openFiber p) (r : ℂ) →
        ∀ U : Set ℂ, L ⊆ U → (s : ℂ) ∈ connectedComponentIn U (r : ℂ)) :=
  if h : (s : ℂ) ∈ connectedComponentIn (openFiber p) (r : ℂ) then
    let hr := mem_connectedComponentIn (root_mem_openFiber p r)
    let hconn : IsConnected (connectedComponentIn (openFiber p) (r : ℂ)) :=
      ⟨⟨r, hr⟩, isPreconnected_connectedComponentIn⟩
    let hp := (isOpen_openFiber p).connectedComponentIn.isConnected_iff_isPathConnected.mp hconn
    let hj := hp.joinedIn _ hr _ h
    let path := hj.somePath
    ⟨range path, isCompact_range path.continuous,
      range_subset_iff.mpr (fun t => connectedComponentIn_subset _ _ (hj.somePath_mem t)),
      fun _ _ hu => (isPreconnected_range path.continuous).subset_connectedComponentIn
        path.source_mem_range hu path.target_mem_range⟩
  else ⟨∅, isCompact_empty, empty_subset _, fun hs => (h hs).elim⟩

theorem compact_root_paths (p : ℂ[X]) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ openFiber p ∧
      ∀ r s : RootIndex p, (s : ℂ) ∈ connectedComponentIn (openFiber p) (r : ℂ) →
        ∀ U : Set ℂ, L ⊆ U → (s : ℂ) ∈ connectedComponentIn U (r : ℂ) :=
  let f (r s : RootIndex p) := (compact_link p r s).choose
  let h (r s : RootIndex p) := (compact_link p r s).choose_spec
  ⟨⋃ r, ⋃ s, f r s, isCompact_iUnion (fun r => isCompact_iUnion (fun s => (h r s).1)),
    iUnion_subset (fun r => iUnion_subset (fun s => (h r s).2.1)),
    fun r s hr U hu => (h r s).2.2 hr U <|
      (subset_iUnion_of_subset r (subset_iUnion (f r) s)).trans hu⟩

#print axioms compact_root_paths

theorem exists_norm_one_outside {W : Set ℂ} (hW : W.Finite) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ ∉ W :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : Infinite Circle := Infinite.of_injective _
    (AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero)
  let hco : Function.Injective (fun z : Circle => (z : ℂ)) := Circle.coe_injective
  let ⟨θ, hθ⟩ := (hW.preimage hco.injOn).exists_notMem
  ⟨θ, Circle.norm_coe θ, hθ⟩

noncomputable def lens (θ : ℂ) (t : ℝ) :=
  ball (0 : ℂ) 1 ∩ {w : ℂ | inner ℝ θ w < t}

theorem isOpen_lens (θ : ℂ) (t : ℝ) : IsOpen (lens θ t) :=
  isOpen_ball.inter (isOpen_lt ((innerSL ℝ θ).continuous) continuous_const)

theorem convex_lens (θ : ℂ) (t : ℝ) : Convex ℝ (lens θ t) :=
  (convex_ball 0 1).inter (convex_halfSpace_lt (innerSL ℝ θ).toLinearMap.isLinear t)

theorem zero_mem_lens (θ : ℂ) {t : ℝ} (ht : 0 < t) : 0 ∈ lens θ t :=
  ⟨mem_ball_self zero_lt_one, (inner_zero_right (𝕜 := ℝ) θ).trans_lt ht⟩

theorem inner_lt_one_of_mem_ball {θ w : ℂ} (hθ : ‖θ‖ = 1)
    (hw : w ∈ ball (0 : ℂ) 1) : inner ℝ θ w < 1 :=
  let hh := (dist_zero_right w).symm.trans_lt (mem_ball.mp hw)
  (real_inner_le_norm θ w).trans_lt
    (((congrArg (· * ‖w‖) hθ).trans (one_mul _)).trans_lt hh)

theorem compact_lt_one_uniform {K : Set ℂ} {g : ℂ → ℝ}
    (hK : IsCompact K) (hg : Continuous g) (h : ∀ z ∈ K, g z < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ z ∈ K, g z < t :=
  if hn : K.Nonempty then
    let ⟨z, hz, hm⟩ := hK.exists_isMaxOn hn hg.continuousOn
    let ⟨t, hlt, ht⟩ := exists_between (max_lt zero_lt_one (h z hz))
    ⟨t, (le_max_left _ _).trans_lt hlt, ht, fun _ hy =>
      (hm hy).trans_lt ((le_max_right _ _).trans_lt hlt)⟩
  else
    let ⟨t, ht, ht'⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
    ⟨t, ht, ht', fun y hy => (hn ⟨y, hy⟩).elim⟩

theorem choose_lens {p : ℂ[X]} {L W : Set ℂ} (hL : IsCompact L)
    (hl : L ⊆ openFiber p) (hW : W.Finite) (hw : W ⊆ closedSublevel p 1) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      L ⊆ p.eval ⁻¹' lens θ t ∧ ∀ z ∈ W, inner ℝ θ (p.eval z) < t :=
  let ⟨θ, hθ, hn⟩ := exists_norm_one_outside (hW.image p.eval)
  let h (z : ℂ) (hz : z ∈ L ∪ W) : inner ℝ θ (p.eval z) < 1 :=
    hz.elim (fun hl' => inner_lt_one_of_mem_ball hθ (hl hl')) (fun hw' =>
      let hle : ‖p.eval z‖ ≤ 1 := (show ‖p.eval z‖ ≤ (1 : ℝ) ^ _ from hw hw').trans_eq
        (one_pow _)
      hle.eq_or_lt.elim (fun he => (inner_lt_one_iff_real_of_norm_eq_one hθ he).mpr
        (fun heq => hn ⟨z, hw', heq.symm⟩))
        (fun hlt => inner_lt_one_of_mem_ball hθ
          (mem_ball.mpr ((dist_zero_right _).trans_lt hlt))))
  let ⟨t, ht, ht', hu⟩ := compact_lt_one_uniform (hL.union hW.isCompact)
    ((innerSL ℝ θ).continuous.comp p.continuous) h
  ⟨θ, hθ, t, ht, ht', fun z hz => ⟨hl hz, hu z (.inl hz)⟩,
    fun z hz => hu z (.inr hz)⟩

#print axioms exists_norm_one_outside
#print axioms choose_lens

theorem lens_inter_component {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    (θ : ℂ) {t : ℝ} (ht : 0 < t)
    (link : ∀ r s : RootIndex p, (s : ℂ) ∈ connectedComponentIn (openFiber p) (r : ℂ) →
      (s : ℂ) ∈ connectedComponentIn (p.eval ⁻¹' lens θ t) (r : ℂ))
    (r : RootIndex p) :
    {z | inner ℝ θ (p.eval z) < t} ∩ connectedComponentIn (openFiber p) (r : ℂ) ⊆
      connectedComponentIn (p.eval ⁻¹' lens θ t) (r : ℂ) :=
  fun z hz =>
    let D := p.eval ⁻¹' lens θ t
    let hD : D ⊆ openFiber p := preimage_mono inter_subset_left
    let hx : z ∈ D := ⟨connectedComponentIn_subset (openFiber p) _ hz.2, hz.1⟩
    let ⟨s, hs⟩ := component_has_root hp (isOpen_lens θ t)
      (convex_lens θ t).isPreconnected (zero_mem_lens θ ht) hx
    let hr := link r s ((connectedComponentIn_eq hz.2).symm.subset
      (connectedComponentIn_mono z hD hs))
    (connectedComponentIn_eq hr).symm.subset
      ((connectedComponentIn_eq hs).subset (mem_connectedComponentIn hx))

/-- Truncation by a closed half-plane, used for the polynomial contraction. -/
noncomputable def closedLens (θ : ℂ) (t : ℝ) :=
  closedBall (0 : ℂ) 1 ∩ {w : ℂ | inner ℝ θ w ≤ t}

theorem closed_closedLens (θ : ℂ) (t : ℝ) : IsClosed (closedLens θ t) :=
  isClosed_closedBall.inter (isClosed_le (innerSL ℝ θ).continuous continuous_const)

theorem compact_closedLens (θ : ℂ) (t : ℝ) : IsCompact (closedLens θ t) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (closed_closedLens θ t) inter_subset_left

theorem lens_subset_closedLens (θ : ℂ) (t : ℝ) : lens θ t ⊆ closedLens θ t :=
  fun w hw => ⟨ball_subset_closedBall hw.1, (show inner ℝ θ w < t from hw.2).le⟩

/-- Preserve every selected witness in its own connected piece, even at a critical level. -/
theorem preserve_witnesses {p : ℂ[X]} (hp : 1 ≤ p.natDegree) {W : Set ℂ}
    (hW : W.Finite) (hw : W ⊆ closedSublevel p 1) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∃ S : RootIndex p → Set ℂ, ∀ r, IsConnected (S r) ∧
        W ∩ rootPiece p r ⊆ S r ∧ S r ⊆ p.eval ⁻¹' closedLens θ t :=
  let ⟨_, hL, hl, paths⟩ := compact_root_paths p
  let ⟨θ, hθ, t, ht, ht', hsub, hkeep⟩ := choose_lens hL hl hW hw
  let link := fun r s h => paths r s h _ hsub
  let D := p.eval ⁻¹' lens θ t
  let o : IsOpen {z | inner ℝ θ (p.eval z) < t} :=
    isOpen_lt ((innerSL ℝ θ).continuous.comp p.continuous) continuous_const
  let hD : D ⊆ p.eval ⁻¹' closedLens θ t := preimage_mono (lens_subset_closedLens θ t)
  let hroot (r : RootIndex p) : (r : ℂ) ∈ D :=
    (congrArg (fun z => z ∈ lens θ t) (eval_rootIndex p r)).mpr (zero_mem_lens θ ht)
  ⟨θ, hθ, t, ht, ht', fun r => closure (connectedComponentIn D (r : ℂ)), fun r =>
    ⟨⟨⟨r, subset_closure (mem_connectedComponentIn (hroot r))⟩,
      isPreconnected_connectedComponentIn.closure⟩,
      fun z hz => closure_mono (lens_inter_component hp θ ht link r)
        (o.inter_closure ⟨hkeep z hz.1, hz.2⟩),
      closure_minimal ((connectedComponentIn_subset D _).trans hD)
        ((closed_closedLens θ t).preimage p.continuous)⟩⟩

#print axioms lens_inter_component
#print axioms compact_closedLens
#print axioms preserve_witnesses
end Erdos509
