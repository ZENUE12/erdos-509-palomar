# Erdős Problem 509 — a Lean proof for polynomial sublevel sets

A Lean 4 / Mathlib formalization, prepared for submission to the
[Palomar registry](https://palomar-registry.org/). The submission form is at
<https://submit.palomar-registry.org/>.

## Theorem

**Theorem** (`ErdosProblem509.erdos_509`, [`Challenge.lean`](Challenge.lean)).
Let f ∈ ℂ[z] be monic of degree n ≥ 1 and let ε > 0. The closed set
{ z ∈ ℂ : |f(z)| ≤ εⁿ } is covered by **at most n** closed disks of strictly
positive radii whose radii sum to **strictly less than 2ε**.

```lean
theorem erdos_509 (f : ℂ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℂ) (r : Fin k → ℝ),
      k ≤ f.natDegree ∧ (∀ i, 0 < r i) ∧ ∑ i, r i < 2 * ε ∧
        {z : ℂ | ‖f.eval z‖ ≤ ε ^ f.natDegree} ⊆ ⋃ i, Metric.closedBall (c i) (r i)
```

**Sharpness** (`Erdos509.unit_scale_sharp`, in the proof development). For
every C < 2 there is a monic polynomial f of positive degree such that every
finite cover of { |f(z)| ≤ 1 } by closed disks of positive radii has total
radius greater than C.

## Relation to Erdős Problem 509

[Erdős Problem 509](https://www.erdosproblems.com/509) asks whether, for a monic
non-constant f ∈ ℂ[z], the set {|f(z)| ≤ 1} can be covered by closed discs whose
radii sum to at most 2. The question goes back to Erdős, Herzog and Piranian
(*Metric properties of polynomials*, J. Analyse Math. 6, 1958) and Erdős (1961,
1976), and it is listed as Problem 4.7 in Hayman and Lingham's *Research Problems
in Function Theory*. Cartan's lemma (1928) gives the bound 2e. Pommerenke proved
the bound 2 for connected sublevel sets (Michigan Math. J. 6, 1959) and the
general bound 2.59 (Math. Ann. 141, 1960). Recent public, unrefereed work reports
bounds down to 2.172. At ε = 1 the theorem above answers the question
affirmatively, with a strict inequality and at most deg f disks. Full
bibliographic details are in `formalization.yaml` and
[docs/TECHNICAL_NOTE.tex](docs/TECHNICAL_NOTE.tex).

[`Erdos509Proof/FormalConjecturesBridge.lean`](Erdos509Proof/FormalConjecturesBridge.lean)
proves the [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
statement `erdos_509` and its three variants, from the main theorem at ε = 1.
Formal Conjectures is pinned to a different Lean version, so the bridge proves a
**transcription** of the upstream `BoundedDiscCover` structure and statement. It
has not been checked inside the upstream repository.

**Not claimed:**
* the general inequality H(K) ≤ 2·cap(K) for arbitrary compact sets;
* the degree-dependent bound 2^(1−1/n);
* priority or novelty. A literature search found no earlier complete answer, but the search was not exhaustive;
* human peer review, which has not taken place. Palomar registration is not peer review.

## Repository map

| Path | Content |
|---|---|
| `Challenge.lean` | The statement a reader should audit: one theorem, Mathlib definitions only, `sorry` as placeholder |
| `Solution.lean` | The same declaration, proved from `Erdos509.polynomial_covering` |
| `Erdos509Proof/` | The proof development: 147 modules plus `FormalConjecturesBridge.lean` |
| `Erdos509Proof.lean` | Library root importing every module |
| `comparator.json` | The declaration that `lake comparator` checks |
| `formalization.yaml` | Palomar metadata: provenance, automation, review, fidelity |
| `provenance/` | Hashes of the original sources; the original-to-port map; every documented import addition and proof repair |
| `scripts/` | Palomar's template checks (`check-lean-sources.py`, `verify-comparator.sh`, `validate-formalization.rb`) and this project's checks (`check_port_fidelity.py`, `axiom-audit.sh`, `compare-statements.sh`, `port_modules.py`) |
| `docs/` | Proof guide, polynomial reduction, hypothesis ledger, technical note (`.tex`), original verification report |
| `verification/` | Sanitised logs of local checks on snapshot S1, whose Lean sources and configuration are identical to this snapshot's, and the records of the original release candidate |
| `PALOMAR_VERIFICATION_REPORT.md`, `PROOF_PRESERVATION_REPORT.md`, `STATEMENT_FIDELITY_REPORT.md` | Reports on this snapshot's Lean content and its verification |
| `INDEPENDENT_REVIEW_REPORT.md` | AI reviews, each with the revision it examined (mainly development commit `4994350`), and the changes made after them |
| `AI_DISCLOSURE.md`, `CITATION.cff`, `LICENSE`, `NOTICE` | Disclosure, citation, Apache-2.0 licence, attribution |

## Verification

Toolchain `leanprover/lean4:v4.37.0-rc1` with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. These are the pins of the original verified development; Mathlib's own `lean-toolchain` at that commit is the same release candidate. Results:

* **`lake build`:** passes. Every one of the 383 `#print axioms` reports lists exactly `propext`, `Classical.choice`, `Quot.sound`. The only warning is the deliberate `sorry` in `Challenge.lean`.
* **`./scripts/verify-comparator.sh`:** passes. This runs `lake comparator` under bubblewrap. The Lean kernel, con-ron and NanoDa all accept the solution.
* **`python3 scripts/check-lean-sources.py`:** passes. Every `.lean` file is a module with at most 10,000 lines.
* **`ruby scripts/validate-formalization.rb`:** passes.
* **Proof preservation:** `scripts/check_port_fidelity.py` re-derives every module from the original sources. `scripts/compare-statements.sh` shows that the elaborated statements of the 19 root declarations, and the 5 statement definitions, equal those of the original standalone build. See [PROOF_PRESERVATION_REPORT.md](PROOF_PRESERVATION_REPORT.md).

Full details are in [PALOMAR_VERIFICATION_REPORT.md](PALOMAR_VERIFICATION_REPORT.md) and [REPRODUCE.md](REPRODUCE.md).

These are mechanical checks, not editorial review. The AI reviews are described in [INDEPENDENT_REVIEW_REPORT.md](INDEPENDENT_REVIEW_REPORT.md): each review is listed with the revision it examined, and none examined this exact commit.

**Versions.** Release v1.1.1 corrects metadata and documentation only. The Lean development, the toolchain and dependency pins, and the Lake package version (`1.1.0` in `lakefile.toml`) are unchanged from v1.1.0.

## How the proof works

The proof does not use capacity theory. It works with finite product certificates ∏|w − zᵢ| ≤ e^{m(l+δ)} and proceeds by induction on the number of connected pieces of the sublevel set. Either a piece fits in one disk, or a projected measure on the real axis is matched, through an obstacle problem and in convex order, with an equilibrium measure on at least two intervals. The total length of those intervals is at most 4e^L. For each interval, a smooth trial function is built from the Green function of [−1,1], and a Dirichlet-energy comparison on expanding squares shows that it does not exceed the model. A discrete energy inequality for smoothed logarithmic poles converts this back into a product certificate at the right level. Strictness and the bound of at most n disks come from an explicit auxiliary polynomial and from merging disks. See [docs/PROOF_GUIDE.md](docs/PROOF_GUIDE.md).

## AI assistance

The proof and the formalization were produced with substantial assistance from AI systems (OpenAI Codex, ChatGPT and Anthropic Claude), directed by the author. The machine-checked result relies on Lean's kernel and on the independent checkers, not on trust in those systems. Whether the formal statement faithfully represents the problem has so far been reviewed only by AI systems. See [AI_DISCLOSURE.md](AI_DISCLOSURE.md).

## Author, licence and citation

Zhu Jiaqi. Licensed under the Apache License 2.0 ([LICENSE](LICENSE)). [NOTICE](NOTICE) records the material transcribed from Formal Conjectures (© 2025 The Formal Conjectures Authors, Apache-2.0). To cite this work, see [CITATION.cff](CITATION.cff).
