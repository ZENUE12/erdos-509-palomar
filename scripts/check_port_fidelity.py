#!/usr/bin/env python3
"""Independently check that every ported module differs from its original only in its header.

For each `Erdos509Proof/<M>.lean` this script, without reusing port_modules.py:
  1. checks every original input (modular/<M>.lean, Official509.lean,
     modules.json) against the hashes recorded in provenance/
     (ORIGINAL_LEAN_SOURCES.sha256, ORIGINAL_MODULES.json), so that only the
     genuine original release candidate can serve as the reference;
  2. parses the ported header: `module`, blank, `public import` lines, blank,
     `@[expose] public section`, blank;
  3. checks that the imports equal the original imports in order, with each
     local name `X` written as `Erdos509Proof.X`, followed only by the documented
     additions in provenance/EXTRA_IMPORTS.tsv;
  4. checks that the remainder of the ported file is byte-identical to the
     remainder of the original file after its `import` block, once the exact
     replacements in provenance/BODY_REPAIRS.json (each unique in the original)
     are applied.
It also checks every ported file against provenance/PORT_MAP.tsv, and that no other `.lean` file under Erdos509Proof/ exists except the
bridge, and that the root module imports exactly the ported set.

Usage: check_port_fidelity.py ORIGINAL_REPOSITORY [PORTED_ROOT]
Exit status 0 iff every check passes.
"""
import hashlib
import json
import sys
from pathlib import Path


def original_split(text):
    lines = text.splitlines(keepends=True)
    n = 0
    while n < len(lines) and lines[n].startswith("import "):
        n += 1
    return [l.split(None, 1)[1].strip() for l in lines[:n]], "".join(lines[n:])


def ported_split(text):
    lines = text.splitlines(keepends=True)
    assert lines[0] == "module\n" and lines[1] == "\n", "bad module header"
    i = 2
    imports = []
    while lines[i].startswith(("public import ", "import ")):
        imports.append(lines[i].rstrip("\n"))
        i += 1
    assert lines[i] == "\n", "missing blank after imports"
    assert lines[i + 1] == "@[expose] public section\n", "missing expose section"
    assert lines[i + 2] == "\n", "missing blank after section"
    return imports, "".join(lines[i + 3:])


def main():
    orig = Path(sys.argv[1])
    root = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(".")
    failures = 0
    # Anchor the supplied "original" directory to the hashes recorded in provenance/,
    # so that only the genuine original release candidate (fce901b) can pass.
    anchors = {}
    for line in (root / "provenance" / "ORIGINAL_LEAN_SOURCES.sha256").read_text().splitlines():
        digest, path = line.split(None, 1)
        anchors[path.strip().removeprefix("./")] = digest
    if (orig / "modular" / "modules.json").read_bytes() != (root / "provenance" / "ORIGINAL_MODULES.json").read_bytes():
        print("FAIL original modules.json differs from provenance/ORIGINAL_MODULES.json"); failures += 1
    manifest = json.loads((root / "provenance" / "ORIGINAL_MODULES.json").read_text())
    local = set(manifest)
    if set(anchors) != {f"modular/{n}.lean" for n in manifest} | {"Erdos509.lean", "Official509.lean"}:
        print("FAIL provenance/ORIGINAL_LEAN_SOURCES.sha256 does not list exactly the original sources"); failures += 1
    repairs = {}
    for item in json.loads((root / "provenance" / "BODY_REPAIRS.json").read_text()):
        assert item["reason"].strip() and item["category"] == "equivalent proof repair"
        repairs.setdefault(item["module"], []).append(item)
    applied = 0
    extra = {}
    for line in (root / "provenance" / "EXTRA_IMPORTS.tsv").read_text().splitlines()[1:]:
        m, imp, reason = line.split("\t", 2)
        assert reason.strip(), f"undocumented extra import for {m}"
        extra.setdefault(m, []).append(imp)
    for name, info in manifest.items():
        o = (orig / "modular" / f"{name}.lean").read_bytes()
        digest = hashlib.sha256(o).hexdigest()
        if digest != info["sha256"] or digest != anchors.get(f"modular/{name}.lean"):
            print(f"FAIL {name}: original hash differs from provenance"); failures += 1; continue
        p = (root / "Erdos509Proof" / f"{name}.lean").read_text(encoding="utf-8")
        oi, ob = original_split(o.decode())
        try:
            pi, pb = ported_split(p)
        except (AssertionError, IndexError) as e:
            print(f"FAIL {name}: {e}"); failures += 1; continue
        expected = [f"public import Erdos509Proof.{x}" if x in local else f"public import {x}"
                    for x in oi] + extra.get(name, [])
        if pi != expected:
            print(f"FAIL {name}: imports {pi} != {expected}"); failures += 1
        for item in repairs.get(name, []):
            if ob.count(item["old"]) != 1:
                print(f"FAIL {name}: repair text not unique in original"); failures += 1
            ob = ob.replace(item["old"], item["new"]); applied += 1
        if pb != ob:
            print(f"FAIL {name}: body differs from original (after documented repairs)"); failures += 1
        if oi != info["imports"]:
            print(f"FAIL {name}: original imports disagree with modules.json"); failures += 1
    # Bridge
    o = (orig / "Official509.lean").read_bytes()
    if hashlib.sha256(o).hexdigest() != anchors.get("Official509.lean"):
        print("FAIL Official509.lean hash differs from provenance"); failures += 1
    oi, ob = original_split(o.decode())
    btext = (root / "Erdos509Proof" / "FormalConjecturesBridge.lean").read_text()
    notice_end = btext.index("-/\n") + 3  # one leading licence comment, then `module`
    if not (btext.startswith("/-\n") and "Copyright 2025 The Formal Conjectures Authors." in btext[:notice_end]):
        print("FAIL FormalConjecturesBridge: missing Formal Conjectures licence notice"); failures += 1
    pi, pb = ported_split(btext[notice_end:])
    if oi != ["Erdos509"] or pi != ["public import Erdos509Proof.Closed509"] or pb != ob:
        print("FAIL FormalConjecturesBridge vs Official509"); failures += 1
    if any(p.parent != root / "Erdos509Proof" for p in (root / "Erdos509Proof").rglob("*.lean")):
        print("FAIL unexpected Lean file in a subdirectory of Erdos509Proof/"); failures += 1
    present = {p.stem for p in (root / "Erdos509Proof").glob("*.lean")}
    unexpected = present - local - {"FormalConjecturesBridge"}
    missing = local - present
    if unexpected or missing:
        print(f"FAIL file set: extra {sorted(unexpected)} missing {sorted(missing)}"); failures += 1
    root_lines = [l for l in (root / "Erdos509Proof.lean").read_text().splitlines() if l.split()[:1] in (["import"], ["public"], ["private"], ["meta"])]
    if any(not l.startswith("public import ") for l in root_lines):
        print("FAIL root module has a non-public import line"); failures += 1
    root_imports = [l.split()[2] for l in root_lines if l.startswith("public import ")]
    if set(root_imports) != {f"Erdos509Proof.{x}" for x in present}:
        print("FAIL root module does not import exactly the ported set"); failures += 1
    # The recorded map of ported files must match the files present.
    for line in (root / "provenance" / "PORT_MAP.tsv").read_text().splitlines()[1:]:
        module, _orig_digest, ported_digest = line.split("\t")
        name = module.split("<-")[0]
        actual = hashlib.sha256((root / "Erdos509Proof" / f"{name}.lean").read_bytes()).hexdigest()
        if actual != ported_digest:
            print(f"FAIL {name}: differs from provenance/PORT_MAP.tsv"); failures += 1
    print(f"checked {len(manifest)} modules + bridge; {sum(len(v) for v in extra.values())} documented "
          f"extra imports; {applied} documented body repairs; {failures} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
