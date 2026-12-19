# AI Use Disclosure

This work was produced with substantial assistance from AI systems, under the direction of Zhu Jiaqi. The human author retains responsibility for, and final authority over, every claim and the decision to publish.

| Stage | System | Contribution |
|---|---|---|
| Informal proof candidate and its revision R1 (16 Dec 2026) | OpenAI Codex (agentic coding model) | Wrote the informal argument: matching, Dirichlet comparison, compact-set passage, strictness and sharpness |
| Audit of the informal candidate | ChatGPT (OpenAI) | Audit comments, incorporated in R1 |
| Independent review of the informal candidate (16 Dec 2026) | Anthropic Claude (Claude Code) with three sub-reviewers | Found no false lemma and supplied routine repairs. Rebuilt the earlier conditional Lean cores |
| Lean formalisation (16 Dec 2026, about 1.5 h wall clock) | OpenAI Codex, one lead and three helper agents | Wrote all 147 modules and the standalone file. Developed new proof steps, including the smooth energy comparison on squares, the finite-product transfer, the strictness argument and the sharpness construction. Ran the build, the replays and two internal reviews |
| Independent rebuild, bridge to Formal Conjectures, packaging and documents (2026-12-16 UTC) | Anthropic Claude (Claude Code, Opus) | Recompiled the standalone file and obtained a byte-identical object. Audited the axioms. Wrote and compiled `Official509.lean`. Wrote this repository's documentation, including the technical note |
| Conversion to the Palomar layout (2026-12-17) | Anthropic Claude Opus 5.5 (Claude Code). Four separate Claude reviewer subagents examined development commit 4994350; the implementing agent fixed their findings, which were not re-reviewed (`INDEPENDENT_REVIEW_REPORT.md`) | Ported the 147 modules to Lean's module system with deterministic scripts. Added 8 documented imports and 2 documented equivalent proof repairs (`provenance/`). Wrote `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` and the reports. Ran the build, the axiom audit, the statement comparison and `lake comparator` |
| Aider trial (2026-12-17, about 12 minutes, before the conversion was done with Claude Code) | Aider v0.86.2 with `openai/gpt-6.2-sol` | Two API connectivity tests: the first failed (unsupported `temperature` parameter), the second succeeded (the model replied "OK"). In two short working sessions the model received the conversion brief and some project files; it asked for files, then proposed a conversion script, but the script file was created empty and the proposed commands were interrupted. **No mathematical, Lean, script or documentation contribution from Aider is used.** Its only change in this repository is the `.aider*` line in `.gitignore`, added by Aider's setup prompt |
| Review-attribution correction (2026-12-19) | Anthropic Claude Opus 5.5 (Claude Code) | After Palomar's editorial review of commit 5c3881bf, corrected the review attribution in `formalization.yaml` and the reports. No Lean or proof-configuration file changed |
| Human | Zhu Jiaqi | Chose and directed the research, set the verification standards, and makes the release decision. Personally ran a fresh clean build of the original release candidate (6475 jobs, exit status 0, 383 axiom reports, all standard axioms only) |

Notes:
* Agreement between AI systems is not proof. The formal guarantee rests on the Lean kernel and on the independent checkers listed in `PALOMAR_VERIFICATION_REPORT.md` and `docs/ORIGINAL_VERIFICATION_REPORT.md`. The faithfulness of the formal statement to the intended problem was reviewed by AI systems only.
* None of the AI systems is an author. Check the venue's policy on AI authorship and acknowledgement (Zenodo, arXiv and journals differ).
* The model names and versions above come from the session records. The exact model versions for the Codex and ChatGPT sessions were not recorded.
