module

public import Erdos509Proof.AuditScale
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section


/-! Root indexing of the closed sublevel, including critical boundary points. -/
namespace Erdos509
open Polynomial Set Metric

theorem closure_component_inter {F : Set ℂ} {x : ℂ} (hx : x ∈ F) :
    closure (connectedComponentIn F x) ∩ F ⊆ connectedComponentIn F x :=
  let h := connectedComponentIn_subset F x
  let hc := isPreconnected_connectedComponentIn.subset_closure
    (subset_inter subset_closure h) inter_subset_left
  hc.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩ inter_subset_right

/-- The image of any component over a connected open target is that entire target. -/
theorem subset_eval_image_component {p : ℂ[X]} (hp : 1 ≤ p.natDegree) {D : Set ℂ}
    (ho : IsOpen D) (hc : IsPreconnected D) {x : ℂ} (hx : p.eval x ∈ D) :
    D ⊆ p.eval '' connectedComponentIn (p.eval ⁻¹' D) x :=
  let f := p.isOpenQuotientMap_eval (Nat.ne_of_gt hp)
  let o : IsOpen (connectedComponentIn (p.eval ⁻¹' D) x) :=
    (ho.preimage f.continuous).connectedComponentIn
  let hmem := mem_connectedComponentIn (show x ∈ p.eval ⁻¹' D from hx)
  hc.subset_of_closure_inter_subset (f.isOpenMap _ o)
    ⟨p.eval x, hx, x, hmem, rfl⟩
    (fun _ hy =>
      let ⟨z, hz, he⟩ := p.isClosedMap_eval.closure_image_subset _ hy.1
      ⟨z, closure_component_inter (show x ∈ p.eval ⁻¹' D from hx)
        ⟨hz, show p.eval z ∈ D from (congrArg (fun w => w ∈ D) he).mpr hy.2⟩, he⟩)

#print axioms subset_eval_image_component

open scoped Classical

/-- Distinct roots index a covering family. Different indices may yield the same piece. -/
noncomputable abbrev RootIndex (p : ℂ[X]) := ↥p.roots.toFinset

theorem card_rootIndex (p : ℂ[X]) : Fintype.card (RootIndex p) ≤ p.natDegree :=
  (Fintype.card_coe p.roots.toFinset).trans_le
    (p.roots.toFinset_card_le.trans p.card_roots')

theorem eval_rootIndex (p : ℂ[X]) (r : RootIndex p) : p.eval (r : ℂ) = 0 :=
  IsRoot.def.mp (isRoot_of_mem_roots (Multiset.mem_toFinset.mp r.property))

theorem component_has_root {p : ℂ[X]} (hp : 1 ≤ p.natDegree) {D : Set ℂ}
    (ho : IsOpen D) (hc : IsPreconnected D) (h₀ : 0 ∈ D)
    {x : ℂ} (hx : x ∈ p.eval ⁻¹' D) :
    ∃ r : RootIndex p, (r : ℂ) ∈ connectedComponentIn (p.eval ⁻¹' D) x :=
  let ⟨z, hz, he⟩ := subset_eval_image_component hp ho hc hx h₀
  let hr := (mem_roots (ne_zero_of_natDegree_gt hp)).mpr (IsRoot.def.mpr he)
  ⟨⟨z, Multiset.mem_toFinset.mpr hr⟩, hz⟩

noncomputable def openFiber (p : ℂ[X]) := p.eval ⁻¹' ball (0 : ℂ) 1

noncomputable def rootPiece (p : ℂ[X]) (r : RootIndex p) :=
  closure (connectedComponentIn (openFiber p) (r : ℂ))

theorem isOpen_openFiber (p : ℂ[X]) : IsOpen (openFiber p) :=
  isOpen_ball.preimage p.continuous

theorem root_mem_openFiber (p : ℂ[X]) (r : RootIndex p) : (r : ℂ) ∈ openFiber p :=
  (congrArg (fun z => z ∈ ball (0 : ℂ) 1) (eval_rootIndex p r)).mpr
    (mem_ball_self zero_lt_one)

theorem openFiber_eq_iUnion {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    openFiber p = ⋃ r : RootIndex p, connectedComponentIn (openFiber p) (r : ℂ) :=
  Subset.antisymm
    (fun _ hz =>
      let ⟨r, hr⟩ := component_has_root hp isOpen_ball (convex_ball 0 1).isPreconnected
        (mem_ball_self zero_lt_one) hz
      mem_iUnion.mpr ⟨r, (connectedComponentIn_eq hr).subset (mem_connectedComponentIn hz)⟩)
    (iUnion_subset (fun _ => connectedComponentIn_subset _ _))

theorem closedSublevel_eq_preimage (p : ℂ[X]) (ε : ℝ) :
    closedSublevel p ε = p.eval ⁻¹' closedBall (0 : ℂ) (ε ^ p.natDegree) :=
  Set.ext (fun z => iff_of_eq <| congrArg (fun d => d ≤ ε ^ p.natDegree)
    (dist_zero_right (p.eval z)).symm)

theorem compact_closedSublevel {p : ℂ[X]} (hp : 1 ≤ p.natDegree) (ε : ℝ) :
    IsCompact (closedSublevel p ε) :=
  (closedSublevel_eq_preimage p ε).symm ▸
    (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hp)).isCompact_preimage
      (isCompact_closedBall 0 _)

theorem closedSublevel_eq_closure {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    closedSublevel p 1 = closure (openFiber p) :=
  let f := p.isOpenQuotientMap_eval (Nat.ne_of_gt hp)
  (closedSublevel_eq_preimage p 1).trans <|
    (congrArg (fun r => p.eval ⁻¹' closedBall (0 : ℂ) r) (one_pow _)).trans <|
      (congrArg (fun s => p.eval ⁻¹' s) (closure_ball (0 : ℂ) one_ne_zero).symm).trans
        (f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous _)

theorem closedSublevel_eq_rootPieces {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    closedSublevel p 1 = ⋃ r, rootPiece p r :=
  (closedSublevel_eq_closure hp).trans <| (congrArg closure (openFiber_eq_iUnion hp)).trans
    (closure_iUnion_of_finite _)

theorem connected_rootPiece (p : ℂ[X]) (r : RootIndex p) : IsConnected (rootPiece p r) :=
  ⟨⟨r, subset_closure (mem_connectedComponentIn (root_mem_openFiber p r))⟩,
    isPreconnected_connectedComponentIn.closure⟩

theorem compact_rootPiece {p : ℂ[X]} (hp : 1 ≤ p.natDegree) (r : RootIndex p) :
    IsCompact (rootPiece p r) :=
  (compact_closedSublevel hp 1).of_isClosed_subset isClosed_closure
    ((subset_iUnion (rootPiece p) r).trans (closedSublevel_eq_rootPieces hp).symm.subset)

#print axioms card_rootIndex
#print axioms component_has_root
#print axioms compact_closedSublevel
#print axioms closedSublevel_eq_rootPieces
#print axioms connected_rootPiece
#print axioms compact_rootPiece
end Erdos509
