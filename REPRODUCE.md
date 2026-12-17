# Reproducing the verification

## Requirements

* Linux, with the following installed:
  * [elan](https://github.com/leanprover/elan). elan installs the toolchain in `lean-toolchain`: `leanprover/lean4:v4.37.0-rc1`, Lean commit `0b77e12952ad39077d80d8bd6b66d601f225c321`.
  * Git, Python 3 and Ruby.
  * `bwrap` (bubblewrap), which `lake comparator` uses to sandbox the build it judges.
* Network access for `lake exe cache get`, which fetches prebuilt Mathlib objects.
* About 8 GiB of free disk space.
* RAM: the recorded runs used at most 1.5 GB resident memory per process, on a machine with 7.7 GiB of RAM.

Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (tag `v4.37.0-rc1`), with its dependencies, in `lake-manifest.json`.

## 1. Integrity

```bash
sha256sum -c SHA256SUMS
```

## 2. Source requirements (non-executing, before any build)

```bash
python3 scripts/check-lean-sources.py          # expect exit status 0, no output
```

## 3. Build

```bash
lake exe cache get
lake build 2>&1 | tee build.log
grep -c 'depends on axioms' build.log      # expect 383 on a clean build
grep 'depends on axioms' build.log | grep -v '\[propext, Classical.choice, Quot.sound\]'   # expect no output
grep -E '(warning|error):' build.log       # expect only: Challenge.lean … declaration uses `sorry`
```

Lake replays stored messages when it reuses a module, so an incremental `lake build` prints the reports again.

## 4. Comparator: the check Palomar runs

```bash
./scripts/verify-comparator.sh             # expect "Your solution is okay!" and exit status 0
```

The script is Palomar's template script, unchanged. It registers the toolchain's bundled independent kernels, NanoDa and con-ron, and runs `lake comparator`. That command builds `Challenge` and `Solution` in a bubblewrap sandbox and checks three things:

* `ErdosProblem509.erdos_509` has the same statement in both files.
* Its axioms are within `propext`, `Quot.sound` and `Classical.choice`.
* The Lean kernel, con-ron and NanoDa accept the proof.

On WSL2 and Ubuntu 24.04 hosts, unprivileged user namespaces must be available for `bwrap`. The recorded run used WSL2 with the default settings.

## 5. Axiom audit and statement preservation

```bash
./scripts/axiom-audit.sh                   # 11 headline declarations, exactly the three standard axioms
python3 scripts/check_port_fidelity.py ORIGINAL_REPOSITORY .
./scripts/compare-statements.sh ORIGINAL_BUILT_PROJECT
```

`ORIGINAL_REPOSITORY` is a checkout of the original release candidate, commit `fce901b42913707a3e28e608769837403f3a750f`. It contains `modular/` and `Official509.lean`. `check_port_fidelity.py` accepts only sources whose SHA-256 values equal those recorded in `provenance/ORIGINAL_LEAN_SOURCES.sha256` and `provenance/ORIGINAL_MODULES.json`.
`ORIGINAL_BUILT_PROJECT` is a built copy of that release candidate. The script only reads it.

**Availability.** The original release candidate is not public at the time of this snapshot. Until it is published, third parties can verify the hashes in `provenance/` but cannot rerun these two preservation checks. Steps 1–4 and 6 need only this repository. Comparator in step 4 independently certifies the submitted theorem, whatever the result of the preservation checks.

## 6. Metadata

```bash
ruby scripts/validate-formalization.rb     # expect "formalization.yaml contains no TEMPLATE values"
ruby test/validate_formalization_test.rb   # the template's validator tests
```

## Recorded results

The results of these checks for this snapshot are in `PALOMAR_VERIFICATION_REPORT.md`. Their logs, with machine paths replaced by placeholders, are in `verification/palomar_20261218/`.
