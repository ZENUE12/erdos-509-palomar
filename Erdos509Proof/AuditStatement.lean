module

public import Erdos509Proof.Target

@[expose] public section


/-! The frozen target is equivalent to the statement with explicit norm
inequalities and at least one disk. The latter follows from the root theorem. -/
namespace Erdos509
open Polynomial

theorem closedSublevel_nonempty {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    {ε : ℝ} (hε : 0 ≤ ε) : (closedSublevel p ε).Nonempty :=
  let ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hp)
  ⟨z, show ‖p.eval z‖ ≤ ε ^ p.natDegree from
    ((congrArg norm (IsRoot.def.mp hz)).trans norm_zero).trans_le (pow_nonneg hε _)⟩

#print axioms closedSublevel_nonempty

theorem polynomialCovering_explicit_iff :
    PolynomialCovering ↔
    ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ p.natDegree ∧ ∃ (c : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ i, 0 < r i) ∧ (∑ i, r i) < 2 * ε ∧
      ∀ z : ℂ, ‖p.eval z‖ ≤ ε ^ p.natDegree → ∃ i : Fin k, ‖z - c i‖ ≤ r i :=
  ⟨fun h p hm hp ε hε =>
    let ⟨k, hk, c, r, hr, hs, hc⟩ := h p hm hp ε hε
    let ⟨z, hz⟩ := closedSublevel_nonempty hp hε.le
    let ⟨i, _⟩ := hc z hz
    ⟨k, i.pos, hk, c, r, hr, hs, fun w hw =>
      let ⟨j, hj⟩ := hc w hw
      ⟨j, (dist_eq_norm w (c j)).symm.trans_le (Metric.mem_closedBall.mp hj)⟩⟩,
   fun h p hm hp ε hε =>
    let ⟨k, _, hk, c, r, hr, hs, hc⟩ := h p hm hp ε hε
    ⟨k, hk, c, r, hr, hs, fun w hw =>
      let ⟨j, hj⟩ := hc w hw
      ⟨j, Metric.mem_closedBall.mpr ((dist_eq_norm w (c j)).trans_le hj)⟩⟩⟩

#print axioms polynomialCovering_explicit_iff
end Erdos509
