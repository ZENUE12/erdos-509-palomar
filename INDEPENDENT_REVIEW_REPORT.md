# Independent review report

**These are AI reviews of a development commit, not of the submitted commits.** No human specialist has reviewed this work.

## Scope and provenance

- **Revision reviewed.** All four passes examined development commit `4994350d3588ba426824066c0f02401107db07c7`. It is in the author's private development repository and is **not part of this public repository's history**. The public commits came later: they contain the fixes listed below and later packaging.
- **When.**
  - Launched on 2026-12-17 between 16:00:37 and 16:01:24 UTC.
  - Reports delivered at 16:03:25 (Reviewer 1), 16:05:11 (Reviewer 4), 16:05:21 (Reviewer 2) and 16:05:46 (Reviewer 3) UTC.
- **Reviewers.**
  - Four separate Anthropic Claude subagents (Claude Opus 5.5), launched by the implementing Claude Code session. They are of the same model family as the implementing agent.
  - Each had a self-contained, read-only brief that named commit `4994350`. None had performed the conversion.
  - Each had to give explicit PASS/FAIL findings with evidence, and was told not to approve by default.
- **Working tree during the reviews.**
  - All four started on a clean checkout of `4994350`.
  - While they were running, the implementing agent:
    - appended two lines to `.gitignore` (16:02:48 UTC);
    - once Reviewer 1 had reported, applied fixes for its findings to nine tracked files (16:04:14 UTC).
  - Reviewers 2, 3 and 4 noticed these uncommitted changes in the last minute of their runs (finding R2-1).
  - Their verdicts refer to `4994350`.
- **Fixes.**
  - Every finding was addressed afterwards by **the implementing agent, not by the reviewers**, in later commits of the private development repository.
  - **No reviewer re-examined the fixes or any later revision**, including the submitted commits.
  - The "Remediation" and "Resolution" entries below record what the implementing agent changed. They are not reviewer approvals.
- **Later checks.** Section 6 lists them. They were mechanical, not editorial reviews.

## Verdicts

| Reviewer | Scope | Verdict on `4994350` | Remediation (by the implementing agent; not re-reviewed) |
|---|---|---|---|
| 1 | Mathematical statement fidelity | PASS WITH MINOR FINDINGS | every finding addressed |
| 2 | Proof preservation | PASS WITH MINOR FINDINGS | addressed; mechanical reruns in `PALOMAR_VERIFICATION_REPORT.md` |
| 3 | Palomar compliance | FAIL (editorial and packaging; no mechanical blocker) | every finding addressed |
| 4 | Reproducibility and publication hygiene | FAIL (packaging items not yet done; checker anchoring) | every finding addressed; R5 remains a disclosed limitation |

## 1. Statement fidelity (Reviewer 1)

**Checks.**
- Quantifiers, monic hypothesis and degree (`0 < natDegree`, equivalent to `≠ 0` and to `≥ 1`).
- `ε > 0`, the closed sublevel set `≤ εⁿ`, closed Euclidean disks.
- `k ≤ n`, positive radii, strict `< 2ε`, a cover of the whole set, no vacuity.
- That ε = 1 gives the authentic problem.
- That the Challenge implies Formal Conjectures, at the same strength as the original.

All passed.

**Evidence.**
- The bridge code is identical to upstream, diffed with `gh api` at revisions 77fb06a and 2f040ce.
- A Lean probe, now `scripts/statement-equivalence.sh`, proved four results with standard axioms only:
  - Challenge ⇔ original `PolynomialCovering`;
  - Challenge ⇒ Formal Conjectures `erdos_509`;
  - the sublevel set is nonempty;
  - the Solution has exactly the Challenge type.

| ID | Finding | Resolution |
|---|---|---|
| C1 | The Challenge docstring said "proves" | changed to "states" |
| C2 | Links to reports not yet written | the reports were added |
| C3 | Sharpness holds only for finite covers, but was stated without that qualifier | "finite covers" added in `formalization.yaml` and `CITATION.cff` |
| C4 | The bridge docstring is stale: module keywords are mentioned as removed | a clarifying note was added in the leading comment; the bridge's original body is kept byte for byte |
| C5 | Erdős 1961/1976 references could not be checked | now attributed to the technical note's bibliography; listed as residual risk |
| C6 | "Text identical to upstream" overstated the match | now "code identical; docstrings paraphrased" |
| C7 | The bridge is not checked by Comparator | already disclosed; also added to the Challenge docs |

## 2. Proof preservation (Reviewer 2)

**Checks.**
- The original repository is intact: clean, 214/214 checksums OK, both principal hashes as expected, and 149/149 provenance hashes OK.
- An independent difflib classification of all 148 ported files shows only:
  - header changes;
  - 257 import rewrites;
  - exactly the 8 documented extra imports;
  - exactly the 2 documented repairs;
  - the bridge's attribution comment.

**Assessment.**
- A static closure analysis shows that all 8 extra imports were already in each file's original transitive import closure. They change only visibility.
- `import all Mathlib.Basic.Real.Basic` adds no instances.
- The two repairs supply the only well-typed arguments. A `pp.all` print of both lemma statements is identical to the original build.
- `compare-statements.sh` passes. The `_proof_N` difference involves only Prop-valued `AtLeastTwo` proofs and was already recorded in the original campaign's `layouts.json`.
- There are 383 axiom reports and all of them are standard. There are no forbidden constructs.
- The Solution adds no mathematics.

| ID | Finding | Resolution |
|---|---|---|
| R2-1 | The working tree changed during the review | the changes were the implementing agent's fixes for Reviewer 1's findings and a `.gitignore` edit. They were committed, and all later checks were rerun mechanically on exported snapshots. |
| R2-2 | The Comparator log does not record its commit | the final runs record the snapshot tree hash; Comparator was rerun on the exact final snapshot |

## 3. Palomar compliance (Reviewer 3)

The reviewer fetched PalomarPolicy `CONTRIBUTING.md`, `docs/specification.md` and `rubric.json`; PalomarSubmission's `toolchains.json`, `verso-toolchains.json` and taxonomies; and the v0.4 schema. All of these mechanical checks passed:
- the toolchain (minimum v4.35.0-rc2) and the match with Mathlib's own pin;
- the manifest URLs and SHAs;
- the module and size rules;
- the Challenge limits;
- `comparator.json`;
- the schema (0 errors);
- the arXiv and MSC codes;
- the licence (byte-identical to the template's Apache-2.0);
- hygiene.

| ID | Sev. | Finding | Resolution |
|---|---|---|---|
| F1–F3 | major | Missing reports and logs; stale `SHA256SUMS` | added; regenerated |
| F4 | major | Literature account too thin for a famous open problem | 7 background sources added (Erdős–Herzog–Piranian 1958, Erdős 1961 and 1976, Pommerenke 1959 and 1960, Hayman–Lingham Problem 4.7, Cooke's unrefereed repository); README literature paragraph |
| F5 | minor | The Palomar entry PALOMAR-2026-12-13-000005 (Cartan variant) was not mentioned | added to `related_formalizations` |
| F6 | minor | Aider use not disclosed | disclosed in `AI_DISCLOSURE.md` and `formalization.yaml`: one failed and one successful API connectivity test, then two short sessions whose proposed script was created empty; no mathematical or other substantive contribution is used (wording corrected 2026-12-18 after a later review) |
| F7 | minor | `reviewers: []` | the AI reviewing systems are listed |
| F8 | minor | The "1.5 h" figure is credible only with a source | attributed to the session records |
| F9 | minor | The Challenge says Formal Conjectures "follows" | now says this is proved in the bridge and not compared |
| F10 | minor | Legacy `repository.role` | removed |
| F11 | note | v4.37.0-rc1 is outside the Verso support window (it has a fork entry) | disclosed; rendering is best-effort |
| F12–F15 | note | Docs CI job removed (optional); version mismatch; namespaces; research interest | version aligned; others noted |

## 4. Reproducibility and hygiene (Reviewer 4)

Checks passed:
- **Pins.** All 9 packages match the manifest. `lean-toolchain` and `lake-manifest.json` are identical to the original.
- **Privacy.** There are no paths, e-mail addresses, tokens or private URLs in the exported files.
- **Licence and attribution.**
- **Scripts.** `compare-statements.sh` and `axiom-audit.sh` are sound.

| ID | Sev. | Finding | Resolution |
|---|---|---|---|
| R1–R3 | blocker | Missing reports and logs; stale `SHA256SUMS` | added; regenerated |
| R4 | major | `check_port_fidelity.py` trusted any self-consistent "original" | now anchored to `provenance/ORIGINAL_LEAN_SOURCES.sha256` and `ORIGINAL_MODULES.json`, and checks `PORT_MAP.tsv`; a tampered "original" is now rejected (tested) |
| R5 | major | The original release candidate is private, so third parties cannot rerun the preservation checks | **disclosed limitation** (REPRODUCE.md, PROOF_PRESERVATION_REPORT.md); publishing it is the author's decision |
| R6 | minor | The technical note's version line described the snapshot | now labelled as describing the original; it points to this snapshot's reports |
| R7 | minor | Broken historical links in the docs | marked historical; repointed where possible |
| R8 | minor | Version and model naming inconsistent | aligned at the time (1.1.0; Claude Opus 5.5 for the conversion) |
| R9 | minor | `axiom-audit.sh` printed no diagnostics on failure | it now prints them |
| R10 | note | Stale comment in the port script; root-import check | fixed |
| R11 | note | A plain push of the working branch would publish `campaign/` and its history | `.gitattributes` `export-ignore`; the recommendation is a fresh single-commit repository |

## 5. Reviewer 1's Lean probe

Reviewer 1 wrote this probe while reviewing `4994350`. It is kept as `scripts/statement-equivalence.sh` and is rerun mechanically. The logged result is in `verification/palomar_20261218/statement-equivalence.log`, for snapshot S1, whose Lean sources and configuration are identical to this commit's.

## 6. Checks after these reviews (mechanical, or limited in scope)

None of the items below is a re-review by Reviewers 1–4.

1. **Wording corrections.** A review of an earlier publication archive, arranged by the author, reported two wording inconsistencies:
   - statements that the module bodies were ported byte for byte did not mention the two `MatchPrimitiveTail` repairs;
   - the account of Aider's role was incomplete.

   The implementing agent corrected both before commit `5c3881bffb3409efac485bda5703b140e66a5538`. They were not re-reviewed.
2. **Mechanical verification of exported snapshots** (local; see `PALOMAR_VERIFICATION_REPORT.md`): builds, axiom audits, port-fidelity and statement checks, the equivalence probe, and `lake comparator` with the Lean kernel, con-ron and NanoDa.
3. **GitHub CI** on `5c3881bffb3409efac485bda5703b140e66a5538`: all four jobs succeeded. These were the Comparator job, the build, metadata and licence detection, and the README submission link.
4. **Palomar**, for `5c3881bffb3409efac485bda5703b140e66a5538`:
   - mechanical verification (PalomarSubmission Actions run 50172676473) succeeded;
   - Challenge rendering passed, as reported on the submission's status page;
   - Palomar's automated editorial review asked that the metadata attribute these four passes to `4994350` and describe the scope of any follow-up review. That correction is made in the commits that follow `5c3881bf`.
