module

public import Erdos509Proof.AuditPoly
public import Erdos509Proof.Certificate

@[expose] public section


/-! The finite product certificate uses the full root multiset.
This differs from indexing components, where distinct roots suffice. -/
namespace Erdos509
open Polynomial

theorem product_root_list {p : ℂ[X]} (hm : p.Monic) (w : ℂ) :
    ∏ i, ‖w - p.roots.toList.get i‖ = ‖p.eval w‖ :=
  let f := fun x : ℂ => w - x
  let g := p.roots.toList.get
  let ht : List.ofFn (f ∘ g) = p.roots.toList.map f :=
    List.map_ofFn.symm.trans (congrArg (List.map f) (List.ofFn_get _))
  let hprod : (∏ i, (f ∘ g) i) = p.eval w :=
    (Fin.prod_ofFn (f ∘ g)).symm.trans <| (congrArg List.prod ht).trans <|
      (Multiset.prod_map_toList p.roots f).trans
        ((IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm w).symm
  (norm_prod Finset.univ (f ∘ g)).symm.trans (congrArg norm hprod)

theorem productBound_unit {p : ℂ[X]} (hm : p.Monic) (hp : 1 ≤ p.natDegree) :
    ProductBound (closedSublevel p 1) 0 :=
  fun _ hε =>
    let g := p.roots.toList.get
    let hd := p.roots.length_toList.trans IsAlgClosed.card_roots_eq_natDegree
    let hn : 0 < p.roots.toList.length := (show 0 < p.natDegree from hp).trans_eq hd.symm
    let hroot (i : Fin p.roots.toList.length) : p.eval (g i) = 0 :=
      IsRoot.def.mp (isRoot_of_mem_roots (Multiset.mem_toList.mp (List.get_mem _ i)))
    let hmem (i : Fin p.roots.toList.length) : g i ∈ closedSublevel p 1 :=
      show ‖p.eval (g i)‖ ≤ (1 : ℝ) ^ p.natDegree from
        ((congrArg norm (hroot i)).trans norm_zero).trans_le (pow_nonneg zero_le_one _)
    ⟨_, hn, g, hmem, fun w hw =>
      let hle : ‖p.eval w‖ ≤ 1 :=
        (show ‖p.eval w‖ ≤ (1 : ℝ) ^ _ from hw).trans_eq (one_pow _)
      (product_root_list hm w).trans_le (hle.trans
        (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (add_nonneg le_rfl hε.le))))⟩

theorem nonempty_rootIndex {p : ℂ[X]} (hp : 1 ≤ p.natDegree) : Nonempty (RootIndex p) :=
  let ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hp)
  ⟨⟨z, Multiset.mem_toFinset.mpr ((mem_roots (ne_zero_of_natDegree_gt hp)).mpr hz)⟩⟩

#print axioms product_root_list
#print axioms productBound_unit
#print axioms nonempty_rootIndex
end Erdos509
