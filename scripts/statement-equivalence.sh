#!/usr/bin/env bash
# Prove in Lean, against the built project, that
#   (1) the Challenge statement is equivalent to the original Erdos509.PolynomialCovering;
#   (2) the Challenge statement at ε = 1 implies the (transcribed) Formal Conjectures erdos_509;
#   (3) the sublevel set in the Challenge is never empty (no vacuity);
#   (4) the proved Solution declaration has exactly the Challenge statement.
# The probe (first written by independent Reviewer 1) is written to a temporary
# directory so that no non-module `.lean` file is added to the repository.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/erdos509-equiv.XXXXXX")
trap 'rm -rf "$probe_dir"' EXIT
cat > "$probe_dir/EquivalenceProbe.lean" <<'LEAN'
import Erdos509Proof
import Solution
open Polynomial

/-- The Challenge statement, restated as a proposition. -/
def ChallengeForm : Prop := ∀ (f : ℂ[X]) (_hf : f.Monic) (_hdeg : 0 < f.natDegree) (ε : ℝ) (_hε : 0 < ε),
  ∃ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ), k ≤ f.natDegree ∧ (∀ i, 0 < r i) ∧ ∑ i, r i < 2 * ε ∧
    {z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} ⊆ ⋃ i, Metric.closedBall (c i) (r i)

theorem challenge_iff_original : ChallengeForm ↔ Erdos509.PolynomialCovering := by
  constructor
  · intro h p hm hn ε hε
    obtain ⟨k, c, r, hk, hr, hs, hcov⟩ := h p hm hn ε hε
    exact ⟨k, hk, c, r, hr, hs, fun z hz => Set.mem_iUnion.mp (hcov hz)⟩
  · intro h f hf hdeg ε hε
    obtain ⟨k, hk, c, r, hr, hs, hcov⟩ := h f hf hdeg ε hε
    exact ⟨k, c, r, hk, hr, hs, fun z hz => Set.mem_iUnion.mpr (hcov z hz)⟩

theorem challenge_to_formal_conjectures (h : ChallengeForm) : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (Erdos509.Official.BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) := by
  intro f hf hn
  obtain ⟨k, c, r, -, hr, hs, hcov⟩ := h f hf (Nat.pos_of_ne_zero hn) 1 one_pos
  refine ⟨Fin k, ⟨⟨c, r, ?_, (hasSum_fintype r).summable, ?_, hr⟩⟩⟩
  · intro z hz; apply hcov; simpa using hz
  · rw [tsum_fintype]; linarith

theorem sublevel_nonempty (f : ℂ[X]) (hdeg : 0 < f.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ({z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} : Set ℂ).Nonempty := by
  obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hdeg)
  exact ⟨z, by simp [IsRoot.def.mp hz, (pow_pos hε _).le]⟩

/-- The proved Solution declaration has exactly the Challenge statement. -/
theorem solution_is_challenge_form : ChallengeForm := ErdosProblem509.erdos_509

#print axioms challenge_iff_original
#print axioms challenge_to_formal_conjectures
#print axioms sublevel_nonempty
#print axioms solution_is_challenge_form
LEAN
output=$(lake env lean "$probe_dir/EquivalenceProbe.lean" 2>&1) || { echo "$output"; echo "EQUIVALENCE PROBE FAILED" >&2; exit 1; }
echo "$output"
count=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$output" || true)
if [ "$count" -ne 4 ] || grep -q "error" <<<"$output"; then
  echo "EQUIVALENCE PROBE FAILED ($count of 4 standard-axiom reports)" >&2; exit 1
fi
echo "EQUIVALENCE PROBE PASSED: 4 results proved with exactly [propext, Classical.choice, Quot.sound]"
