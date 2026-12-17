#!/usr/bin/env bash
# Compare fully elaborated statements (pp.all) of the root declarations between
# the original standalone build and this ported build.
# Usage: compare-statements.sh ORIGINAL_BUILT_PROJECT
# ORIGINAL_BUILT_PROJECT must contain a built Erdos509.olean and Official509.olean
# (for example the fresh release build). It is only read: `lean` is invoked with
# LEAN_PATH and no Lake command runs there.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
original=$(cd "$1" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/erdos509-compare.XXXXXX")
trap 'rm -rf "$work"' EXIT

names=(
  Erdos509.closedSublevel Erdos509.HasDiskCover Erdos509.PolynomialCovering
  Erdos509.LiteralCovering Erdos509.RootCovering
  Erdos509.erdos_509 Erdos509.polynomial_covering Erdos509.polynomial_covering_norm
  Erdos509.polynomial_covering_literal Erdos509.root_covering Erdos509.unit_scale_sharp
  Erdos509.polynomialCovering_explicit_iff Erdos509.polynomialCovering_literal_iff
  Erdos509.polynomialCovering_root_iff
  Erdos509.Official.BoundedDiscCover Erdos509.Official.erdos_509
  Erdos509.Official.erdos_509_Cartan_bound Erdos509.Official.erdos_509_Pommerenke_bound
  Erdos509.Official.erdos_509_Pommerenke_connected
)
defs=(Erdos509.closedSublevel Erdos509.HasDiskCover Erdos509.PolynomialCovering
      Erdos509.LiteralCovering Erdos509.RootCovering)

body() {
  echo "set_option pp.all true"
  echo "set_option pp.proofs false"
  for n in "${names[@]}"; do echo "#check @$n"; done
  for d in "${defs[@]}"; do echo "#print $d"; done
}
{ echo "import Erdos509"; echo "import Official509"; body; } > "$work/Original.lean"
{ echo "import Erdos509Proof"; body; } > "$work/Ported.lean"

lean_path() {
  local root=$1 path="$1/.lake/build/lib/lean"
  for p in "$root"/.lake/packages/*/.lake/build/lib/lean; do path="$path:$p"; done
  echo "$path"
}
# Use the original project's own toolchain (read from its lean-toolchain by elan).
original_lean="$(cd "$original" && lean --print-prefix)/bin/lean"
(cd "$work" && LEAN_PATH=$(lean_path "$original") "$original_lean" Original.lean > original.out 2>&1) \
  || { cat "$work/original.out"; echo "original elaboration failed" >&2; exit 1; }
(cd "$repository_root" && lake env lean "$work/Ported.lean" > "$work/ported.out" 2>&1) \
  || { cat "$work/ported.out"; echo "ported elaboration failed" >&2; exit 1; }
# Drop source positions; keep the elaborated text.
sed -E 's/^[^:]*\.lean:[0-9]+:[0-9]+: //' "$work/original.out" > "$work/original.txt"
sed -E 's/^[^:]*\.lean:[0-9]+:[0-9]+: //' "$work/ported.out" > "$work/ported.txt"
echo "original: $(wc -l < "$work/original.txt") lines; ported: $(wc -l < "$work/ported.txt") lines"
if diff -u "$work/original.txt" "$work/ported.txt"; then
  echo "STATEMENTS IDENTICAL: ${#names[@]} declaration types and ${#defs[@]} definition bodies (pp.all)"
  exit 0
fi
# Auxiliary lemmas `Foo._proof_N` are generated per module, so a single-file
# build and a modular build may name the same proof term differently. They are
# proofs of propositions (definitionally irrelevant). Compare again with only
# those names normalised, and print the type of every auxiliary constant involved.
# Line breaking depends on name length, so whitespace is collapsed as well.
norm() { sed -E 's/[A-Za-z0-9_.]+\._proof_[0-9]+/<aux-proof>/g' "$1" | tr -s '[:space:]' ' ' | fold -w 200; }
if ! diff -u <(norm "$work/original.txt") <(norm "$work/ported.txt"); then
  echo "STATEMENTS DIFFER beyond auxiliary proof names" >&2; exit 1
fi
aux_o=$(grep -oE '[A-Za-z0-9_.]+\._proof_[0-9]+' "$work/original.txt" | sort -u)
aux_p=$(grep -oE '[A-Za-z0-9_.]+\._proof_[0-9]+' "$work/ported.txt" | sort -u)
{ echo "import Erdos509"; echo "import Official509"; for a in $aux_o; do echo "#check @$a"; done; } > "$work/AuxO.lean"
{ echo "import Erdos509Proof"; for a in $aux_p; do echo "#check @$a"; done; } > "$work/AuxP.lean"
echo "auxiliary constants (original build):"
(cd "$work" && LEAN_PATH=$(lean_path "$original") "$original_lean" AuxO.lean 2>&1 | sed -E 's/^[^:]*\.lean:[0-9]+:[0-9]+: /  /')
echo "auxiliary constants (ported build):"
(cd "$repository_root" && lake env lean "$work/AuxP.lean" 2>&1 | sed -E 's/^[^:]*\.lean:[0-9]+:[0-9]+: /  /')
# Keep only the `name : type` lines (the auxLemma linter adds explanatory notes).
aux_types() { grep -E '^([^ ]*\.lean:[0-9]+:[0-9]+: (info: )?)?[A-Za-z0-9_.]+\._proof_[0-9]+ : ' | sed -E 's/^.* : //' | sort -u; }
types_o=$(cd "$work" && LEAN_PATH=$(lean_path "$original") "$original_lean" AuxO.lean 2>&1 | aux_types)
types_p=$(cd "$repository_root" && lake env lean "$work/AuxP.lean" 2>&1 | aux_types)
if [ -z "$types_p" ] || [ "$types_o" != "$types_p" ]; then
  echo "auxiliary constants prove different propositions" >&2; exit 1
fi
echo "STATEMENTS IDENTICAL MODULO AUXILIARY PROOF NAMES: ${#names[@]} declaration types and ${#defs[@]} definition bodies (pp.all); every auxiliary constant involved proves: $types_p"
