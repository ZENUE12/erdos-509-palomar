module

public import Erdos509Proof.AuditAssign
public import Erdos509Proof.AuditFiberBasics

@[expose] public section


/-! A horizontal sweep of a connected piece remains connected, so every
interval that receives a swept point also receives an original point. -/
namespace Erdos509
open Set

theorem sweep_iUnion {ι : Type*} (K : ι → Set ℂ) (r : ℝ) :
    sweep (⋃ i, K i) r = ⋃ i, sweep (K i) r :=
  Set.ext (fun _ =>
    ⟨fun hz =>
      let ⟨w, hw, t, ht, he⟩ := hz
      let ⟨i, hi⟩ := mem_iUnion.mp hw
      mem_iUnion.mpr ⟨i, w, hi, t, ht, he⟩,
     fun hz =>
      let ⟨i, hi⟩ := mem_iUnion.mp hz
      let ⟨w, hw, t, ht, he⟩ := hi
      ⟨w, subset_iUnion K i hw, t, ht, he⟩⟩)

theorem slab_eq_of_assignment {ι κ : Type*} {K : ι → Set ℂ} {a b : κ → ℝ} (p : ι → κ)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hc : ∀ i, K i ⊆ Complex.re ⁻¹' Icc (a (p i)) (b (p i))) (j : κ) :
    (⋃ i : {i // p i = j}, K i.val) = slab (⋃ i, K i) (a j) (b j) :=
  Subset.antisymm
    (iUnion_subset (fun i : {i // p i = j} =>
      let he := congrArg (fun l => Complex.re ⁻¹' Icc (a l) (b l)) i.property
      subset_inter (subset_iUnion K i.val) ((hc i.val).trans he.subset)))
    (fun z hz =>
      let ⟨i, hi⟩ := mem_iUnion.mp hz.1
      let he : p i = j := Classical.byContradiction
        (fun hne => Set.disjoint_left.mp (hd hne)
          (show z.re ∈ Icc (a (p i)) (b (p i)) from hc i hi) hz.2)
      mem_iUnion.mpr ⟨⟨i, he⟩, hi⟩)

theorem assign_swept_intervals {ι κ : Type*} [Finite κ] {K : ι → Set ℂ}
    (hK : ∀ i, IsConnected (K i)) {r : ℝ} (hr : 0 < r) {a b : κ → ℝ}
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hcov : Complex.re '' sweep (⋃ i, K i) r ⊆ ⋃ j, Ioo (a j) (b j))
    (hmeet : ∀ j, (slab (sweep (⋃ i, K i) r) (a j) (b j)).Nonempty) :
    ∃ p : ι → κ, Function.Surjective p ∧
      (∀ j, (⋃ i : {i // p i = j}, K i.val) = slab (⋃ i, K i) (a j) (b j)) ∧
      (∀ j, (⋃ i : {i // p i = j}, sweep (K i.val) r) =
        slab (sweep (⋃ i, K i) r) (a j) (b j)) :=
  let S := fun i => sweep (K i) r
  let hS := fun i => isConnected_sweep (hK i) hr
  let he : sweep (⋃ i, K i) r = ⋃ i, S i := sweep_iUnion K r
  let hc (z : ℂ) (hz : z ∈ ⋃ i, S i) : ∃ j, z.re ∈ Icc (a j) (b j) :=
    let ⟨j, hj⟩ := mem_iUnion.mp (hcov ⟨z, he.symm.subset hz, rfl⟩)
    ⟨j, Ioo_subset_Icc_self hj⟩
  let hm (j : κ) : ∃ z ∈ ⋃ i, S i, z.re ∈ Icc (a j) (b j) :=
    let ⟨z, hz⟩ := hmeet j
    ⟨z, he.subset hz.1, hz.2⟩
  let ⟨p, hp, hi, _⟩ := assign_intervals hS hd hc hm
  ⟨p, hp, slab_eq_of_assignment p hd (fun i => (subset_sweep (K i) hr).trans (hi i)),
    fun j => (slab_eq_of_assignment p hd hi j).trans
      (congrArg (fun X => slab X (a j) (b j)) he.symm)⟩

#print axioms sweep_iUnion
#print axioms slab_eq_of_assignment
#print axioms assign_swept_intervals
end Erdos509
