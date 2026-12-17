#!/usr/bin/env python3
"""Deterministically port the original non-module Lean sources to Lean's module system.

Inputs (read-only): a directory holding the original modular sources and their
`modules.json` manifest, and the original `Official509.lean`.
Output: `Erdos509Proof/<Module>.lean`, `Erdos509Proof/FormalConjecturesBridge.lean`,
`Erdos509Proof.lean`.

Transformation of each file, and nothing else:
  * the leading block of `import X` lines is replaced by
        module
        <blank>
        public import Mathlib.…            (Mathlib imports, original order)
        public import Erdos509Proof.X      (local imports, original order)
        <blank>
        @[expose] public section
        <blank>
    followed by the import lines listed for that module in
    provenance/EXTRA_IMPORTS.tsv (each with its documented reason);
  * every byte after the original import block is copied unchanged, except
    for the exact, unique replacements listed in provenance/BODY_REPAIRS.json
    (equivalent proof repairs, each with its documented reason).

Usage: port_modules.py ORIGINAL_MODULAR_DIR ORIGINAL_OFFICIAL509 OUTPUT_ROOT
"""
import hashlib
import json
import sys
from pathlib import Path

PREFIX = "Erdos509Proof"
HEADER_END = "@[expose] public section\n\n"
# The bridge transcribes `BoundedDiscCover` and `erdos_509` from Formal Conjectures;
# its Apache-2.0 notice is retained as a comment before the module header.
FC_NOTICE = """/-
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
"""


def split_imports(text: str):
    lines = text.splitlines(keepends=True)
    i = 0
    while i < len(lines) and lines[i].startswith("import "):
        i += 1
    imports = [l[len("import "):].strip() for l in lines[:i]]
    body = "".join(lines[i:])
    return imports, body


def load_extra_imports(path: Path) -> dict[str, list[str]]:
    """Documented header-only additions, needed because only public imports re-export."""
    extra: dict[str, list[str]] = {}
    for line in path.read_text(encoding="utf-8").splitlines()[1:]:
        module, import_line, _reason = line.split("\t", 2)
        extra.setdefault(module, []).append(import_line)
    return extra


def load_body_repairs(path: Path) -> dict[str, list[dict]]:
    """Documented equivalent proof repairs: exact, unique text replacements in a body."""
    repairs: dict[str, list[dict]] = {}
    for item in json.loads(path.read_text(encoding="utf-8")):
        repairs.setdefault(item["module"], []).append(item)
    return repairs


def apply_repairs(name: str, body: str, repairs: list[dict]) -> str:
    for item in repairs:
        if body.count(item["old"]) != 1:
            raise SystemExit(f"error: repair text for {name} does not occur exactly once")
        body = body.replace(item["old"], item["new"])
    return body


def write_if_changed(path: Path, text: str) -> None:
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text, encoding="utf-8")


def port(text: str, local_names: set[str], extra: list[str] = (), repairs: list[dict] = (),
         name: str = "") -> str:
    imports, body = split_imports(text)
    body = apply_repairs(name, body, repairs)
    out = ["module\n", "\n"]
    for name in imports:
        target = f"{PREFIX}.{name}" if name in local_names else name
        out.append(f"public import {target}\n")
    out += [f"{line}\n" for line in extra]
    out.append("\n")
    out.append(HEADER_END)
    # The body (everything after the original import block, including its
    # leading blank lines) is appended unchanged.
    return "".join(out) + body


def main() -> int:
    src, official, root = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    manifest = json.loads((src / "modules.json").read_text(encoding="utf-8"))
    names = list(manifest.keys())
    local = set(names)
    (root / PREFIX).mkdir(parents=True, exist_ok=True)
    record = []
    extra = load_extra_imports(root / "provenance" / "EXTRA_IMPORTS.tsv")
    repairs = load_body_repairs(root / "provenance" / "BODY_REPAIRS.json")
    for name in names:
        path = src / f"{name}.lean"
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != manifest[name]["sha256"]:
            print(f"error: {path} hash {digest} != modules.json {manifest[name]['sha256']}", file=sys.stderr)
            return 1
        text = raw.decode("utf-8")
        ported = port(text, local, extra.get(name, []), repairs.get(name, []), name)
        dest = root / PREFIX / f"{name}.lean"
        write_if_changed(dest, ported)
        record.append((name, digest, hashlib.sha256(ported.encode()).hexdigest()))
    # Bridge: Official509.lean imported the standalone `Erdos509`; its content is
    # the polynomial theorem, so it now imports the module that proves it.
    raw = official.read_bytes()
    text = raw.decode("utf-8")
    imports, body = split_imports(text)
    if imports != ["Erdos509"]:
        print(f"error: unexpected imports in {official}: {imports}", file=sys.stderr)
        return 1
    bridge = (FC_NOTICE + "module\n\npublic import " + PREFIX + ".Closed509\n\n" + HEADER_END + body)
    write_if_changed(root / PREFIX / "FormalConjecturesBridge.lean", bridge)
    record.append(("FormalConjecturesBridge<-Official509", hashlib.sha256(raw).hexdigest(),
                   hashlib.sha256(bridge.encode()).hexdigest()))
    # Library root importing every module (manifest order is a topological order).
    lines = ["module\n", "\n"]
    lines += [f"public import {PREFIX}.{n}\n" for n in names]
    lines.append(f"public import {PREFIX}.FormalConjecturesBridge\n")
    lines.append("\n/-! Root of the ported proof development; imports every module. -/\n")
    write_if_changed(root / f"{PREFIX}.lean", "".join(lines))
    with open(root / "provenance" / "PORT_MAP.tsv", "w", encoding="utf-8") as f:
        f.write("module\toriginal_sha256\tported_sha256\n")
        for r in record:
            f.write("\t".join(r) + "\n")
    print(f"ported {len(names)} modules + bridge")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
