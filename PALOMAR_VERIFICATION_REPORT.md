# Palomar verification report

This report covers the snapshot's Lean sources and configuration, which are byte-identical to those of the verified snapshot S1:
- S1 was exported from development commit `6d256f46a7780252ced27fe54749a0251cb74517` of the author's private development repository, which is not part of this repository's public history;
- its git tree is `e907f64200039a489d59167249c2c26ecf86ee5a`.

Every later snapshot, including `5c3881bf` and this commit, leaves every `.lean` file, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `comparator.json` byte-identical to S1's. The other changes were documentation, metadata, logs, a comment in the CI workflow, and the added `scripts/statement-equivalence.sh`.

**All checks in this report are mechanical verification, not editorial review.** The AI reviews are described separately in `INDEPENDENT_REVIEW_REPORT.md`, with the revision each one examined.

The verification ran on 2026-12-18 on S1. The sanitised logs are in [`verification/palomar_20261218/`](verification/palomar_20261218/).

**Scope of these results.** They are local verification results. They are **not** Palomar acceptance. Palomar runs its own mechanical verification and editorial review after submission; registration is offered only if Palomar's review finds no blocking problem, and happens only if the author then chooses to register.

## Environment

| Item | Value |
|---|---|
| OS | Linux 6.6.87.2 (WSL2), x86_64, 8 logical CPUs, 7.7 GiB RAM |
| Lean | 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321` (`lean-toolchain`) |
| Lake | 5.0.0-src+0b77e12 |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; its own `lean-toolchain` is v4.37.0-rc1 |
| Dependencies | all 9 packages at their `lake-manifest.json` revisions, with clean checkouts (`deps-state.log`) |
| Sandbox | bubblewrap 0.9.0 |
| Kernels | the Lean default kernel; con-ron and NanoDa bundled with the toolchain, registered by Palomar's `verify-comparator.sh` |

## Results

| # | Check | Command | Exit | Duration | Result | Log |
|---|---|---|---|---|---|---|
| B1 | Integrity | `sha256sum -c SHA256SUMS` | 0 | <1 s | 233/233 OK | `B1-integrity.log` |
| B2 | Palomar source rules (module header, ≤ 10,000 lines, no symlinks) | `python3 scripts/check-lean-sources.py` | 0 | 1 s | no violations among 151 `.lean` files | `B2-check-lean-sources.log` |
| B3 | Mathlib cache | `lake exe cache get` | 0 | 22 s | prebuilt Mathlib objects present | `B3-cache-get.log` |
| B4 | Full project build from no project build | `lake build` | 0 | 88 s | 6775 jobs. All 151 project modules compiled ("Built"). 383 `#print axioms` reports, every one exactly `[propext, Classical.choice, Quot.sound]`. The only warning is the deliberate `sorry` in `Challenge.lean`. Peak RSS 1.42 GB | `B4-build.log` |
| B5 | Axiom audit of 11 headline declarations | `./scripts/axiom-audit.sh` | 0 | 13 s | all 11 exactly the three standard axioms | `B5-axiom-audit.log` |
| B6 | Port fidelity against the original release candidate | `python3 scripts/check_port_fidelity.py <ORIGINAL> .` | 0 | <1 s | 147 modules plus the bridge; 8 documented extra imports; 2 documented repairs; 0 failures | `B6-port-fidelity.log` |
| B7 | Elaborated statements against the original build | `./scripts/compare-statements.sh <ORIGINAL_BUILD>` | 0 | 25 s | 19 declaration types and 5 definition bodies identical in `pp.all`, up to auxiliary `_proof_N` names, all of type `(1 + 1).AtLeastTwo` | `B7-compare-statements.log` |
| B8 | Metadata | `ruby scripts/validate-formalization.rb` | 0 | <1 s | no TEMPLATE values | `B8-validate-metadata.log` |
| B9 | Template validator tests | `ruby test/validate_formalization_test.rb` | 0 | 1 s | 16 runs, 0 failures | `B9-validator-tests.log` |
| — | Statement equivalence probe | `./scripts/statement-equivalence.sh`, after a rebuild (`B10-rebuild-for-probe.log`) | 0 | — | Challenge ⇔ original `PolynomialCovering`; Challenge ⇒ Formal Conjectures `erdos_509`; the sublevel set is nonempty; Solution = Challenge statement; all with the three standard axioms | `statement-equivalence.log` |
| **C** | **Actual Comparator** (Palomar's procedure) | `./scripts/verify-comparator.sh` | **0** | 336 s | **"Your solution is okay!"** Challenge built (6135 jobs); Solution built in the sandbox (6758 jobs). **con-ron accepted 60,982 declarations**; NanoDa accepts; **the Lean default kernel accepts**. The `ErdosProblem509.erdos_509` statements are identical, and the axioms are within `propext`, `Quot.sound`, `Classical.choice` | `C-verify-comparator.log` |

**Notes on run C.**
- **Precondition.** Run C started with the dependency packages present and no project build (`C-precondition.log`), which is the state Palomar's CI is in after `lake exe cache get`.
- **The sandbox was real.** `C-bwrap-samples.log` holds 306 process samples showing `/usr/bin/bwrap --ro-bind / / --tmpfs /home … --clearenv …` during the Solution build. The script was the unmodified template script, and `--inadvisably-no-sandbox` was not used.
- **Metadata schema.**
  - At development commit `4994350`, Reviewer 3 validated that revision's `formalization.yaml` against the v0.4 JSON schema (0 errors) and checked its arXiv and MSC codes against PalomarSubmission's taxonomy snapshots.
  - The file has changed since. The current file is validated mechanically before publication: the v0.4 schema through `jsonschema`, and the template validator (B8 above). That record is kept outside the snapshot.

## Earlier runs (development history)

| Run | Tree | Result |
|---|---|---|
| Comparator run 1 | commit `ad15a9d` (same Lean declarations; it differs from this snapshot only in the Challenge module docstring, a comment before the bridge's `module` header, the lakefile `version` string, documentation, and files later removed from the snapshot) | exit 0, 14 min 30 s, the same three kernels accepted, "Your solution is okay!" |
| Full build in the working repository | commit `ad15a9d` | 6775 jobs, exit 0, 383 standard-axiom reports |

## Verification of the published commits

| Commit | Where verified | Result |
|---|---|---|
| `5c3881bffb3409efac485bda5703b140e66a5538` (tree `c6aa2e842004aec4aa026b5fb5ab75c6348c2b83`) | locally, on the exported tree before publication (full run as above, including `lake comparator`) | all steps exit 0; "Your solution is okay!" (Lean kernel, con-ron, NanoDa) |
| same | GitHub CI (this repository's workflow) | all four jobs succeeded |
| same | Palomar mechanical verification, PalomarSubmission Actions run 50172676473 | succeeded |
| this commit | locally, on its exported tree, before publication (the full run, including `lake comparator`) | recorded outside the snapshot, which cannot contain its own verification record. GitHub CI and Palomar rerun their checks on the pushed commit. |

Local runs, this repository's GitHub CI and Palomar's own verification are separate executions of overlapping mechanical checks:
- Comparator, the build and the metadata validation run in all of them;
- the port-fidelity and statement comparisons against the private original run only locally.

None of them is an editorial review or Palomar acceptance.

## What these checks do not establish

- **Fidelity to the source problem.** Comparator establishes that the Solution proves exactly the Challenge statement with the permitted axioms. Whether the Challenge faithfully represents Erdős Problem 509 is argued in `STATEMENT_FIDELITY_REPORT.md`, and has so far been reviewed only by AI systems.
- **Mathematical significance, novelty or peer review.** None of these checks establishes them.
- **The toolchain itself.** Lean 4.37.0-rc1 is a release candidate. The independent kernels (con-ron, NanoDa) reduce reliance on any single checker.
