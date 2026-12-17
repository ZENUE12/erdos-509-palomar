module

public import Erdos509Proof.AuditOrient

@[expose] public section


/-! Assign each connected piece to one member of a disjoint closed family. -/
namespace Erdos509
open Set

theorem assign_closed_sets {ι κ : Type*} [Finite κ] {K : ι → Set ℂ}
    (hK : ∀ i, IsConnected (K i)) (D : κ → Set ℂ)
    (hc : ∀ j, IsClosed (D j)) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hcov : ∀ z ∈ ⋃ i, K i, ∃ j, z ∈ D j)
    (hmeet : ∀ j, ∃ z ∈ ⋃ i, K i, z ∈ D j) :
    ∃ p : ι → κ, Function.Surjective p ∧ (∀ i, K i ⊆ D (p i)) ∧
      ∀ j, (⋃ i : {i // p i = j}, K i.val) = (⋃ i, K i) ∩ D j :=
  let h (i : ι) := connected_in_one D hc hd (hK i)
    (fun z hz => hcov z (subset_iUnion K i hz))
  let p := fun i => (h i).choose
  let hp (i : ι) : K i ⊆ D (p i) := (h i).choose_spec
  let unique (i : ι) (j : κ) {z : ℂ} (hz : z ∈ K i) (hj : z ∈ D j) : p i = j :=
    Classical.byContradiction (fun hne => Set.disjoint_left.mp (hd hne) (hp i hz) hj)
  let hs : Function.Surjective p :=
    fun j =>
      let ⟨_, hw, hj⟩ := hmeet j
      let ⟨i, hi⟩ := mem_iUnion.mp hw
      ⟨i, unique i j hi hj⟩
  ⟨p, hs, hp, fun j =>
    Subset.antisymm
      (iUnion_subset (fun i : {i // p i = j} =>
        subset_inter (subset_iUnion K i.val) ((hp i.val).trans (congrArg D i.property).subset)))
      (fun _ hz =>
        let ⟨i, hi⟩ := mem_iUnion.mp hz.1
        mem_iUnion.mpr ⟨⟨i, unique i j hi hz.2⟩, hi⟩)⟩

theorem assign_intervals {ι κ : Type*} [Finite κ] {K : ι → Set ℂ}
    (hK : ∀ i, IsConnected (K i)) {a b : κ → ℝ}
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hcov : ∀ z ∈ ⋃ i, K i, ∃ j, z.re ∈ Icc (a j) (b j))
    (hmeet : ∀ j, ∃ z ∈ ⋃ i, K i, z.re ∈ Icc (a j) (b j)) :
    ∃ p : ι → κ, Function.Surjective p ∧
      (∀ i, K i ⊆ Complex.re ⁻¹' Icc (a (p i)) (b (p i))) ∧
      ∀ j, (⋃ i : {i // p i = j}, K i.val) =
        (⋃ i, K i) ∩ Complex.re ⁻¹' Icc (a j) (b j) :=
  assign_closed_sets hK (fun j => Complex.re ⁻¹' Icc (a j) (b j))
    (fun _ => isClosed_Icc.preimage Complex.continuous_re)
    (fun _ _ hij => (hd hij).preimage Complex.re) hcov hmeet

#print axioms assign_closed_sets
#print axioms assign_intervals
end Erdos509
