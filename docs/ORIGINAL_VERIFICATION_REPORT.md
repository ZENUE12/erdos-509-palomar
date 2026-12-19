# Verification Report — Erdős #509, Lean formalisation

> **Historical record.** This report concerns the original standalone release candidate (commit `fce901b42913707a3e28e608769837403f3a750f`, files `Erdos509.lean` and `Official509.lean`). Those files are not part of this Palomar snapshot; their SHA-256 values are in `provenance/ORIGINAL_LEAN_SOURCES.sha256`. The verification of this snapshot is in `PALOMAR_VERIFICATION_REPORT.md`.

Version: private release candidate 1 (prepared 2026-12-16 UTC). Author: Zhu Jiaqi.

## 1. Claim under verification

`Erdos509.erdos_509 : Erdos509.PolynomialCovering`: for every monic p ∈ ℂ[X] with natDegree p = n ≥ 1 and every real ε > 0, there exist k ≤ n, centres c : Fin k → ℂ and radii r : Fin k → ℝ with every r i > 0, Σ r i < 2ε, and every z with ‖p(z)‖ ≤ εⁿ in some closed ball of centre c i and radius r i. Also `Erdos509.unit_scale_sharp` (no constant C < 2 works) and the Formal Conjectures statement `Erdos509.Official.erdos_509`.

Out of scope: the compact-set capacity inequality H(K) ≤ 2 cap(K); the degree-dependent constant 2^{1−1/n}; novelty/priority; the correctness of any informal manuscript.

## 2. Environment

| Item | Value |
|---|---|
| Lean | 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (and the 8 further pinned packages in `lake-manifest.json`) |
| Standalone source | `Erdos509.lean`, 16,959 lines, 755,088 bytes, SHA-256 `96e0f7d5a33f5e2cd0ff8522215152093911ab18f91c69f5c185ec36817b13a8` |
| Bridge source | `Official509.lean`, SHA-256 `3d23fa38b60574468d8986b0d0b337b2b059fe1b16947ddfb7a375eed1b4b6ac` |
| Machine | x86-64 Linux (WSL2), 8 logical CPUs, 7.8 GB RAM |

## 3. Checks and results

| # | Check | Performed by | Result |
|---|---|---|---|
| 1 | Clean modular build, 147 modules, empty local library | Codex campaign, 2026-12-16 | Pass: 0 warnings; every .olean byte-identical to the development build (`matched.tsv`) |
| 2 | Standalone single-file build | Codex campaign, 2026-12-16 | Pass: exit 0, 0 warnings, 257 s |
| 3 | Standalone single-file build, independent rerun | Claude, 2026-12-16 22:54–23:10 UTC | Pass: exit 0, 0 Lean warnings/errors, 379 `#print axioms` reports; output .olean SHA-256 `a441c52e…cf025bd6` **identical** to run 2 |
| 4 | Axiom audit | Codex (379 reports, 377 declarations) and Claude (re-read of run-3 log) | Every report is exactly `[propext, Classical.choice, Quot.sound]` |
| 5 | Source scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` | Codex and Claude | None present (one match of the word "externally" in a comment only) |
| 6 | Kernel replay of full proof export (SHA-256 `5887c684…0dec`, 461,639,427 bytes) | Codex campaign | Accepted by `leanchecker`, `leanchecker-paranoid`, `lean4lean` (61,012 declarations), Nanoda (63,263 declarations, 3-axiom allow-list) |
| 7 | Kernel replay of standalone export (SHA-256 `236688f7…10bd`) | Codex campaign | Accepted by both module replayers and Nanoda (63,269 declarations) |
| 8 | Statement fidelity: definitions vs intended problem | Codex statement reviewer; Claude (manual reading of lines 73–86 and of the scope section) | Match. Closed sublevel `≤ ε^natDegree`; closed balls; positive radii; strict budget 2ε; at most natDegree disks; no extra hypotheses on p |
| 9 | Statement robustness | Codex | Proven equivalences to a real-coordinate formulation, a root-list formulation and an explicit-norm formulation |
| 10 | Hypothesis-free endpoint | Codex; Claude (read `#print erdos_509` output) | `erdos_509` has type exactly `PolynomialCovering`, no arguments |
| 11 | Bridge to Formal Conjectures | Claude, 2026-12-16 23:11 UTC | `Official509.lean` compiles, 0 warnings, standard axioms only; structure and statement text identical to upstream revision `77fb06a` (diff-checked) |
| 12 | Lake packaging | Claude | `lake build --no-build` resolved all pinned dependencies offline and reported only the project's own module as needing a build. A full `lake build` from a fresh clone with network access has **not** been run |

## 4. Interpretation

Checks 3, 4, 8 and 11 were carried out independently of the system that wrote the proof. Together with the four-checker replay (6, 7) they give strong evidence that the Lean kernel accepts a proof of exactly the stated proposition, using only standard axioms.

Independent rebuilds confirm that the stated theorem is proved in Lean's logic. They do not confirm that an informal manuscript is correct. They also do not establish that the result is new.

## 5. Limitations

* At the time of this report, all verification had been carried out by AI systems (OpenAI Codex for the formalisation and its internal reviews; Anthropic Claude for the independent rebuild and the bridge). No human specialist has reviewed the Lean development or the statement.
* Lean 4.37.0-rc1 is a release candidate. The external checkers reduce, but do not eliminate, reliance on the elaborator and kernel of that version.
* The bridge is checked against a transcription of the upstream definition, not inside the upstream repository (which pins Lean v4.33.1).
* The proof route (smooth energy comparison on expanding squares, finite product certificates) differs in several places from an earlier informal manuscript (R1, not included here); see `docs/PROOF_GUIDE.md` and `docs/ASSUMPTIONS.md`.

## 6. Evidence index

* `verification/claude_rebuild_20261217/` — `build.log` (full compiler output, run 3), `time.log`, `official.log` (run 11), `start.txt`.
* `verification/codex_campaign_20261216/` — `clean-final.log`, `axioms.tsv`, `matched.tsv`, `confirmed.json`, `census.tsv`, `layouts.json`, `compare.log`, `portable.log`, `logs/Closed509.log`, `logs/Scope509.log`, `replay-full/`, `replay-portable-replay/`, `binaries.sha256`, `pins.json`.
* `docs/` — `PROOF_GUIDE.md` (guide to the formal proof), `ASSUMPTIONS.md` (ledger of how every hypothesis of the earlier conditional cores is discharged), `REDUCTION.md` (polynomial reduction and strictness). Internal review notes of the formalisation campaign are not part of this repository.

Machine-specific paths in logs are replaced by placeholders (`<HOME>`, `<PROJECT>`, `<CAMPAIGN>`, `<BUILD>`, `<ELAN_HOME>`).
