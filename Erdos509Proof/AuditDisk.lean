module

public import Erdos509Proof.Target
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section


/-! Elementary assembly of genuine finite closed-disk covers. -/
namespace Erdos509
open Set Metric

namespace HasDiskCover
variable {K J : Set ℂ} {m n : ℕ} {b c : ℝ}

theorem mono (h : HasDiskCover K m b) (hs : J ⊆ K) (hn : m ≤ n) (hb : b ≤ c) :
    HasDiskCover J n c :=
  let ⟨k, hk, x, r, hr, ht, hc⟩ := h
  ⟨k, hk.trans hn, x, r, hr, ht.trans_le hb, fun z hz => hc z (hs hz)⟩

theorem of_fintype {ι : Type*} [Fintype ι] (x : ι → ℂ) (r : ι → ℝ)
    (hn : Fintype.card ι ≤ n) (hr : ∀ i, 0 < r i) (ht : (∑ i, r i) < b)
    (hc : ∀ z ∈ K, ∃ i, z ∈ closedBall (x i) (r i)) : HasDiskCover K n b :=
  let e := (Fintype.equivFin ι).symm
  ⟨Fintype.card ι, hn, x ∘ e, r ∘ e, fun i => hr (e i),
    (e.sum_comp r).trans_lt ht,
    fun z hz =>
      let ⟨i, hi⟩ := hc z hz
      ⟨e.symm i, (congrArg (fun j => z ∈ closedBall (x j) (r j))
        (e.apply_symm_apply i)).mpr hi⟩⟩

theorem of_finset {ι : Type*} (s : Finset ι) (x : ι → ℂ) (r : ι → ℝ)
    (hn : s.card ≤ n) (hr : ∀ i ∈ s, 0 < r i) (ht : (∑ i ∈ s, r i) < b)
    (hc : ∀ z ∈ K, ∃ i ∈ s, z ∈ closedBall (x i) (r i)) : HasDiskCover K n b :=
  of_fintype (fun i : s => x i) (fun i : s => r i) ((Fintype.card_coe s).trans_le hn)
    (fun i => hr i i.property) ((Finset.sum_coe_sort s r).trans_lt ht) <|
      fun z hz =>
        let ⟨i, hi, hx⟩ := hc z hz
        ⟨⟨i, hi⟩, hx⟩

theorem single {x : ℂ} {r : ℝ} (hn : 1 ≤ n) (hr : 0 < r)
    (ht : r < b) (hk : K ⊆ closedBall x r) : HasDiskCover K n b :=
  ⟨1, hn, fun _ => x, fun _ => r, fun _ => hr, (Fin.sum_univ_one _).trans_lt ht,
    fun _ hz => ⟨0, hk hz⟩⟩

/-- Combine all families, retaining every index in the strict total cost. -/
theorem iUnion {ι : Type*} [Fintype ι] {K : ι → Set ℂ} {n : ι → ℕ} {b : ι → ℝ}
    (h : ∀ i, HasDiskCover (K i) (n i) (b i)) [Nonempty ι] :
    HasDiskCover (⋃ i, K i) (∑ i, n i) (∑ i, b i) :=
  let k (i : ι) := (h i).choose
  let x (i : ι) := (h i).choose_spec.2.choose
  let r (i : ι) := (h i).choose_spec.2.choose_spec.choose
  let hc (i : ι) := (h i).choose_spec.2.choose_spec.choose_spec
  let D := fun i : ι => Fin (k i)
  let hn (i : ι) : Fintype.card (D i) ≤ n i :=
    (Fintype.card_fin _).trans_le (h i).choose_spec.1
  let hs (i : ι) : (∑ j, r i j) < b i := (hc i).2.1
  of_fintype (fun a : Sigma D => x a.1 a.2) (fun a => r a.1 a.2)
    (Fintype.card_sigma.trans_le (Finset.sum_le_sum (fun i _ => hn i)))
    (fun a => (hc a.1).1 a.2)
    ((Fintype.sum_sigma' r).trans_lt
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hs i)))
    (fun z hz =>
      let ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      let ⟨j, hj⟩ := (hc i).2.2 z hi
      ⟨⟨i, j⟩, hj⟩)

#print axioms iUnion
#print axioms mono
#print axioms of_fintype
#print axioms of_finset
#print axioms single
end HasDiskCover
end Erdos509
