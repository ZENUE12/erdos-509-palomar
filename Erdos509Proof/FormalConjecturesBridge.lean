/-
Portions (the structure `BoundedDiscCover` and the statements of `erdos_509` and
its variants) are transcribed from google-deepmind/formal-conjectures,
FormalConjectures/ErdosProblems/509.lean:

Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Note on this snapshot: the module docstring below is the original text of
`Official509.lean`, kept byte for byte. In this file the module-system keywords
are restored, and the proof imports `Erdos509Proof.Closed509` (the ported
module proving `Erdos509.polynomial_covering`) instead of the original
standalone `Erdos509.lean`.
-/
module

public import Erdos509Proof.Closed509

@[expose] public section


/-!
# Bridge to the Formal Conjectures statement of Erdős Problem 509

The Formal Conjectures repository (google-deepmind/formal-conjectures, revision
77fb06af3eb469516ed713f80bc559ffa86dbd49, file
`FormalConjectures/ErdosProblems/509.lean`) states Erdős #509 using the
structure `BoundedDiscCover`. That repository is pinned to Lean v4.33.1 and its
own Mathlib, so it cannot be imported directly into the Lean v4.37.0-rc1 /
Mathlib 31ce06ea environment in which `Erdos509.lean` is verified.

This file therefore transcribes the definition `BoundedDiscCover` and the
statement `erdos_509` from that revision **verbatim in mathematical content**.
The only changes are: removal of the Lean module-system keywords
(`module`, `public import`, `@[expose] public section`), removal of the
repository-specific `@[category ...]`/`@[AMS ...]` attributes, and placement in
the namespace `Erdos509.Official` to avoid a name clash with the proof file.
The field names, binders, universe structure, the closed sublevel
`{z | ‖f.eval z‖ ≤ 1}`, the non-strict budget `≤ 2`, and the hypotheses
`f.Monic` and `f.natDegree ≠ 0` are unchanged. A maintainer should re-check the
bridge against the then-current upstream file inside the upstream toolchain.
-/

namespace Erdos509.Official

open Polynomial

universe u v

variable {M : Type u} [MetricSpace M]

/-- Transcribed from Formal Conjectures: an $r$-bounded disc cover of a subset
of a metric space is an indexed family of closed discs whose radii sum to at
most $r$, with all radii strictly positive. -/
structure BoundedDiscCover (S : Set M) (r : ℝ) (ι : Type v) where
  (C : ι → M)
  (R : ι → ℝ)
  (h_cover : S ⊆ ⋃ (i : ι), Metric.closedBall (C i) (R i))
  (h_summable : Summable (fun i : ι => R i))
  (h_bdd : ∑' i, R i ≤ r)
  (h_pos : ∀ i, 0 < R i)

/-- Any finite family produced by `Erdos509.polynomial_covering` at scale `1`
gives a `BoundedDiscCover` of the unit sublevel with budget `2`. -/
theorem cover_of_polynomial (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    Nonempty (BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2
      (Fin (Classical.choose (Erdos509.polynomial_covering f hm
        (Nat.one_le_iff_ne_zero.mpr hn) 1 one_pos)))) := by
  have h := Classical.choose_spec (Erdos509.polynomial_covering f hm
    (Nat.one_le_iff_ne_zero.mpr hn) 1 one_pos)
  obtain ⟨_, c, r, hr, hsum, hcov⟩ := h
  refine ⟨{ C := c, R := r, h_cover := ?_, h_summable := ?_, h_bdd := ?_, h_pos := hr }⟩
  · intro z hz
    have hz' : ‖f.eval z‖ ≤ (1 : ℝ) ^ f.natDegree := by
      rw [one_pow]; exact hz
    obtain ⟨i, hi⟩ := hcov z hz'
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · exact (hasSum_fintype r).summable
  · rw [tsum_fintype]
    linarith

/-- The Formal Conjectures statement `Erdos509.erdos_509`
(`@[category research open]` at revision 77fb06a), proved. -/
theorem erdos_509 : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  fun f hm hn => ⟨_, cover_of_polynomial f hm hn⟩

/-- Monotonicity of the budget. -/
def cover_mono {S : Set M} {r r' : ℝ} {ι : Type v} (h : r ≤ r')
    (d : BoundedDiscCover S r ι) : BoundedDiscCover S r' ι :=
  { C := d.C, R := d.R, h_cover := d.h_cover, h_summable := d.h_summable,
    h_bdd := d.h_bdd.trans h, h_pos := d.h_pos }

/-- Formal Conjectures variant `erdos_509.variants.Cartan_bound` (budget 2e). -/
theorem erdos_509_Cartan_bound : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} (2 * Real.exp 1) ι) := by
  intro f hm hn
  obtain ⟨ι, ⟨d⟩⟩ := erdos_509 f hm hn
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  exact ⟨ι, ⟨cover_mono (by linarith) d⟩⟩

/-- Formal Conjectures variant `erdos_509.variants.Pommerenke_bound` (budget 2.59). -/
theorem erdos_509_Pommerenke_bound : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2.59 ι) := by
  intro f hm hn
  obtain ⟨ι, ⟨d⟩⟩ := erdos_509 f hm hn
  exact ⟨ι, ⟨cover_mono (by norm_num) d⟩⟩

/-- Formal Conjectures variant `erdos_509.variants.Pommerenke_connected`
(the connectivity hypothesis is not needed). -/
theorem erdos_509_Pommerenke_connected : ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    IsConnected {z | ‖f.eval z‖ ≤ 1} →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι) :=
  fun f hm hn _ => erdos_509 f hm hn

#print axioms erdos_509
#print axioms erdos_509_Cartan_bound
#print axioms erdos_509_Pommerenke_bound
#print axioms erdos_509_Pommerenke_connected
#check @erdos_509

end Erdos509.Official
