module

public import Erdos509Proof.DiscreteEnergy
public import Erdos509Proof.Certificate

@[expose] public section


/-! From a trial on a compact group to an actual product bound with centers
in the original set. The finite lists are constructed by greedy extension.
A common cutoff is fixed before their lengths are chosen. -/
namespace LocalComparison.Smooth
open Set MeasureTheory Filter Topology Sources Erdos509
noncomputable section

def coords (z : ℂ) : Point := (z.re,z.im)

lemma coords_dist (z w : ℂ) : rad (coords w - coords z) = ‖w-z‖ :=
  (asComplex_norm (coords w - coords z)).symm

lemma softLog_dominates (r : ℝ) (z w : ℂ) :
    ‖w-z‖ ≤ Real.exp (softLog r (coords z) (coords w)) := by
  rw [← coords_dist]
  rcases (rad_nonneg (coords w-coords z)).eq_or_lt with he|hp
  · exact he.symm.le.trans (Real.exp_pos _).le
  · exact (Real.log_le_iff_le_exp hp).mp (softLog_ge_log _ _ _ hp)

lemma tuple_dominates {n : ℕ} (r : ℝ) (z : Fin n → ℂ) (w : ℂ) :
    (∏ i, ‖w-z i‖) ≤ Real.exp (∑ i, softLog r (coords (z i)) (coords w)) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => softLog_dominates ..)

lemma insert_interaction {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Fin n → ℂ) (w : ℂ) :
    interaction r (coords ∘ Fin.cons w z) =
    interaction r (coords ∘ z) + Real.log (r^2/3)/2 +
      2 * ∑ i, softLog r (coords (z i)) (coords w) := by
  have hs : (∑ i, softLog r (coords w) (coords (z i))) =
      ∑ i, softLog r (coords (z i)) (coords w) :=
    Finset.sum_congr rfl (fun _ _ => softLog_symm ..)
  simp only [interaction, Fin.sum_univ_succ, Function.comp_apply, Fin.cons_zero, Fin.cons_succ,
    softLog_diag hr, Finset.sum_add_distrib, hs]
  ring

lemma greedy_lists {K : Set ℂ} (hK : K.Nonempty) {b r : ℝ} (hr : 0 < r)
    (h : ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) →
      ∃ w ∈ K, Real.exp ((n:ℝ)*b) < ∏ i, ‖w-z i‖) (n : ℕ) :
    ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧
      b*(n:ℝ)*((n:ℝ)-1) + (n:ℝ)*(Real.log (r^2/3)/2) ≤ interaction r (coords ∘ z) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [interaction]⟩
  | succ n ih =>
    obtain ⟨z,hz,hq⟩ := ih
    have hw : ∃ w ∈ K, (n:ℝ)*b ≤ ∑ i, softLog r (coords (z i)) (coords w) := by
      rcases n.eq_zero_or_pos with he|hp
      · subst n
        exact ⟨hK.choose,hK.choose_spec,by simp⟩
      obtain ⟨w,hw,he⟩ := h n hp z hz
      exact ⟨w,hw,(Real.exp_lt_exp.mp (he.trans_le (tuple_dominates r z w))).le⟩
    obtain ⟨w,hw,hb⟩ := hw
    refine ⟨Fin.cons w z, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hw
      | succ j => simpa using hz j
    · rw [insert_interaction hr, Nat.cast_succ]
      linarith only [hq,hb]

/-- No general equilibrium measure is assumed in the transfer to products. -/
theorem Trial.product {S : Set Point} {c : ℝ} (T : Trial S c) (hs : IsCompact S)
    {K : Set ℂ} (hK : K.Nonempty) (hin : ∀ w ∈ K, coords w ∈ S) {b : ℝ} (hb : -c < b) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ, (∀ i, z i ∈ K) ∧
      ∀ w ∈ K, ∏ i, ‖w-z i‖ ≤ Real.exp ((n:ℝ)*b) := by
  by_contra! h
  obtain ⟨r,hr,hbound⟩ := T.interaction_bound hs
  have hp : 0 < b+c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((b - Real.log (r^2/3)/2)/(b+c)))
  have hn0 : (0:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hx := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨z,hz,hg⟩ := greedy_lists hK hr h n
  have hu := hbound n (by exact_mod_cast hn0) (coords ∘ z) (fun i => hin _ (hz i))
  linarith only [hg,hu,mul_lt_mul_of_pos_right hx hn0]

theorem HasTrials.productBound {S : Set Point} (h : HasTrials S) (hs : IsCompact S)
    {K : Set ℂ} (hK : K.Nonempty) (hin : ∀ w ∈ K, coords w ∈ S) :
    ProductBound K (-Real.log 2) := by
  intro ε he
  obtain ⟨c,hc,⟨T⟩⟩ := h (ε/2) (half_pos he)
  exact T.product hs hK hin (by linarith only [hc,he])

#print axioms HasTrials.productBound
end
end LocalComparison.Smooth
