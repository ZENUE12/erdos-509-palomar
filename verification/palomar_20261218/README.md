# Verification logs of the Palomar snapshot (2026-12-18)

These logs were produced on snapshot S1:
- exported from development commit `6d256f46a7780252ced27fe54749a0251cb74517` (private development repository, not public);
- git tree `e907f64200039a489d59167249c2c26ecf86ee5a`.

S1's `.lean` files, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `comparator.json` are byte-identical to those of this snapshot. The driver was `final_verify_inplace.sh`, which ran the steps sequentially in one directory.

`summary.tsv` lists, for each step, the command, exit status, duration and start time. `PALOMAR_VERIFICATION_REPORT.md` interprets the results.

Machine-specific paths are replaced by placeholders:
- `<PROJECT>`: the verification checkout;
- `<ELAN_HOME>`: the elan installation;
- `<HOME>`: the user's home directory;
- `<TMP>`: temporary directories;
- `<ORIGINAL>` and `<ORIGINAL_BUILD>`: the original release candidate and its build;
- `<HOST_PATH>`: the host's `PATH` entries outside the verification checkout. This placeholder was added on 2026-12-19 in `C-bwrap-samples.log`; the log is otherwise unchanged.

| Log | Content |
|---|---|
| `environment.log`, `deps-state.log` | toolchain and tool versions; dependency revisions and clean state |
| `B1`–`B9` | integrity, source rules, cache, build, axiom audit, port fidelity, statement comparison, metadata |
| `B10-rebuild-for-probe.log`, `statement-equivalence.log` | rebuild and Lean equivalence probe |
| `C-precondition.log`, `C-verify-comparator.log`, `C-bwrap-samples.log` | Comparator, as Palomar runs it, with sandbox process samples |
