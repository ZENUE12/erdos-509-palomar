# Proof preservation report

This report compares the Palomar snapshot with the original verified release candidate of the Erdős 509 development. The original is commit `fce901b42913707a3e28e608769837403f3a750f`, in the author's private repository (not public). Its toolchain is Lean `v4.37.0-rc1`, with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

**Conclusion.** The snapshot keeps the proof of the original development. The conversion made three kinds of change:

* structural changes: module headers, import visibility, eight documented extra imports, and the library layout;
* two equivalent proof repairs, each of which supplies two arguments explicitly in one term;
* no substantive mathematical changes.

The elaborated statements of every root declaration are identical to those of the original build. Every proved declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

## 1. What was ported

| Original (release candidate) | Snapshot | Method |
|---|---|---|
| `modular/<M>.lean`, 147 files | `Erdos509Proof/<M>.lean` | `scripts/port_modules.py` (deterministic) |
| `Official509.lean` (the Formal Conjectures bridge) | `Erdos509Proof/FormalConjecturesBridge.lean` | `scripts/port_modules.py` |
| `Erdos509.lean` (standalone, 16,959 lines) | not included | Over Palomar's 10,000-line limit. The 147 modules are its modular form and were built and audited in the original campaign (`verification/codex_campaign_20261216/layouts.json`). It is kept unchanged in the original repository, and its hash is recorded in `provenance/ORIGINAL_LEAN_SOURCES.sha256`. |
| `modular/modules.json` | `provenance/ORIGINAL_MODULES.json` | byte-identical copy |

The original-to-snapshot map, with both SHA-256 values for every file, is in `provenance/PORT_MAP.tsv`. The hashes of all 149 original Lean sources are in `provenance/ORIGINAL_LEAN_SOURCES.sha256`. The original pins are in `provenance/ORIGINAL_PINS.txt`. `lean-toolchain` and `lake-manifest.json` are byte-identical to the original.

## 2. Classified change log

### Structural changes (no effect on any proof term)

1. **Module header.** Each file starts with `module`, and the declarations are placed in `@[expose] public section`. `@[expose]` makes definition bodies visible to importing modules, as they were before Lean's module system existed. Declarations marked `private` in the original stay private.
2. **Imports.** Each `import X` of a sibling module becomes `public import Erdos509Proof.X`. Each `import Mathlib.…` becomes `public import Mathlib.…`.
3. **Eight extra imports** are listed in `provenance/EXTRA_IMPORTS.tsv`, each with its reason. At this pin Mathlib is itself module-ised, so a module sees only the public-import closure of its imports.
   - Four `public import` lines expose Mathlib modules that were already in the file's original transitive import closure: `Mathlib.MeasureTheory.Group.Integral`, `Mathlib.Analysis.Calculus.Deriv.Prod`, `Mathlib.Analysis.SpecialFunctions.Log.NegMulLog` and `Mathlib.Analysis.SpecialFunctions.Sqrt`.
   - Four private `import all Mathlib.Basic.Real.Basic` lines restore the unfolding of the `@[no_expose]` real-number order and arithmetic instances. A non-module file performs that unfolding automatically. `Mathlib.Basic.Real.Basic` has no private, local or scoped instances, so these lines cannot change instance resolution.
   - No new declaration or instance enters any file's environment.
4. **Library layout.**
   - `Erdos509Proof.lean` is the library root.
   - `Challenge.lean` and `Solution.lean` are the Palomar statement and solution modules.
   - `lakefile.toml` declares these targets. Its package name, Mathlib requirement and options match the original.
5. **Bridge file.** An Apache-2.0 attribution comment for the transcribed Formal Conjectures material is added. The import `Erdos509` (the standalone file) becomes `Erdos509Proof.Closed509`, the module that proves the same theorem `Erdos509.polynomial_covering`.
6. **Snapshot contents.**
   - Removed from the snapshot: the standalone file, `Official509.lean` and `modular/*.lean`, which are not modules or are over the size limit, together with the preview PDFs.
   - Added: documentation, Palomar metadata and the scripts.

### Equivalent proof repairs (statement unchanged)

There are two, both in `Erdos509Proof/MatchPrimitiveTail.lean` and recorded in `provenance/BODY_REPAIRS.json`.

| Lemma | Original term | Repaired term |
|---|---|---|
| `derivs` | `(Dx_congr hw).trans (deriv_const _ _)` | `(Dx_congr hw).trans (deriv_const w.1 (w.2 / m + c))`; the binder `_` of the enclosing `fun` is also named `w` |
| `dx_Q_horizontal` | `(Dx_congr hn).trans (deriv_const _ _)` | `(Dx_congr hn).trans (deriv_const x ((s - L) * (1 / m) ^ 2))` |

**Why.** Under the module system, `fderiv` is `@[no_expose]`. Inferring the two arguments of `deriv_const` by unification would require unfolding it, and Lean reports 118 failed unfolding attempts.

**Why the repair is equivalent.** `Dx F z` is defined as `deriv (fun t => F (t, z.2)) z.1`, so the arguments written in the repair are the only ones that typecheck. They are exactly what unification inferred in the original build. A `pp.all` print of the statements of both lemmas is byte-identical between the original standalone build and the snapshot (Reviewer 2 checked this independently at development commit `4994350`; both lemmas are unchanged since).

### Substantive mathematical changes

None. No theorem was weakened, no hypothesis was added, and no proof was replaced by a different argument.

## 3. Mechanical evidence

| Check | Command | Result | Log |
|---|---|---|---|
| Port fidelity | `python3 scripts/check_port_fidelity.py ORIGINAL_REPOSITORY .` | 147 modules + bridge checked; 8 documented extra imports; 2 documented body repairs; 0 failures | `verification/palomar_20261218/B6-port-fidelity.log` |
| Statement identity | `./scripts/compare-statements.sh ORIGINAL_BUILT_PROJECT` | 19 root declaration types and 5 definition bodies identical; the only difference is in auxiliary names (see below) | `verification/palomar_20261218/B7-compare-statements.log` |
| Axiom audit | `./scripts/axiom-audit.sh` | the 11 headline declarations each depend on exactly `[propext, Classical.choice, Quot.sound]` | `verification/palomar_20261218/B5-axiom-audit.log` |
| Full build | `lake build` | 383 `#print axioms` reports, all exactly the three standard axioms | `verification/palomar_20261218/B4-build.log` |
| Comparator | `./scripts/verify-comparator.sh` | `ErdosProblem509.erdos_509` matches the Challenge, uses only the permitted axioms, and is accepted by the Lean kernel, con-ron and NanoDa | `verification/palomar_20261218/C-verify-comparator.log` |

**How `check_port_fidelity.py` works.**
- It first verifies each original source against `provenance/ORIGINAL_LEAN_SOURCES.sha256` and `provenance/ORIGINAL_MODULES.json`, so an "original" directory with altered sources is rejected.
- It then regenerates every snapshot file from its original and requires:
  - byte equality after the import header;
  - that the only header lines added are the documented module keywords and extra imports;
  - that the body changes are exactly the documented repairs;
  - that every file matches `provenance/PORT_MAP.tsv`.
- It also rejects any undocumented `.lean` file under `Erdos509Proof/`.

**Auxiliary names.** `compare-statements.sh` normalises one difference. The auxiliary constant `PolynomialCovering._proof_1` of the standalone build appears in the modular build as `LiteralCovering._proof_1` or `RootCovering._proof_1`. All three have type `(1 + 1).AtLeastTwo`, which is a `Prop`, so by proof irrelevance the statements are equal. This difference already exists between the original's own standalone and modular layouts (`verification/codex_campaign_20261216/layouts.json`), so the port did not introduce it.

**Scan for forbidden constructs.** The scan covers `Erdos509Proof/`, `Erdos509Proof.lean` and `Solution.lean`. It finds no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `set_option debug`, custom macro or elaborator, or `#eval`. The only `sorry` in the repository is the statement placeholder in `Challenge.lean`, which is outside the Solution's dependency closure. Comparator confirms that the Solution's axioms are only the three permitted ones.

## 4. Relation to the original verification

The original release candidate was checked by:
- a clean build (379 axiom reports);
- `leanchecker` and `leanchecker-paranoid`;
- `lean4lean`;
- NanoDa;
- an independent Claude rebuild;
- the author's own fresh clean build (6,475 jobs, exit 0, 383 axiom reports).

See `docs/ORIGINAL_VERIFICATION_REPORT.md` and `verification/`.

Those results are evidence for the original files. They do not certify the ported files. The ported files are certified separately by the build, the axiom audit and Comparator runs recorded in `PALOMAR_VERIFICATION_REPORT.md`. Comparator certifies the submitted theorem whatever the result of the preservation checks.

**Availability.** The original release candidate is not public at the time of this snapshot. Until it is, third parties can check the published hashes but cannot rerun `check_port_fidelity.py` or `compare-statements.sh`.
