module

public import Erdos509Proof.Normalized

@[expose] public section


namespace Erdos509
open Set
noncomputable section

def sweep (K : Set ℂ) (r : ℝ) : Set ℂ :=
  {z | ∃ w ∈ K, ∃ t ∈ Icc (-r) r, z = w + (t:ℂ)}

def slab (K : Set ℂ) (a b : ℝ) : Set ℂ := {w ∈ K | w.re ∈ Icc a b}

def normX (a b t : ℝ) := (t - (a+b)/2) / ((b-a)/2)

def normZ (a b v : ℝ) (z : ℂ) : ℂ :=
  ⟨normX a b z.re, (z.im-v) / ((b-a)/2)⟩

def FiberSplit : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ (l : ℝ) (n : ℕ) (z : Fin n → ℂ) (r : ℝ),
    0 < n → 0 < r → (∀ i, z i ∈ K) → (∑ i, (z i).re) = 0 →
    (∀ w ∈ K, ∏ i, (‖w - z i‖ + 2*r) < Real.exp ((n:ℝ) * l)) →
    (∃ w ∈ K, 2 * Real.exp l ≤ w.re) →
    ∃ N : ℕ, 1 < N ∧ ∃ (a b : Fin N → ℝ), (∀ i, a i < b i) ∧
      Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      (Complex.re '' sweep K r ⊆ ⋃ i, Ioo (a i) (b i)) ∧
      (∀ i, (slab (sweep K r) (a i) (b i)).Nonempty) ∧
      (∑ i, (b i - a i)) ≤ 4 * Real.exp l ∧
      ∀ i, ∃ v : ℝ, ProductBound (normZ (a i) (b i) v '' slab K (a i) (b i)) (-Real.log 2)

end
end Erdos509
