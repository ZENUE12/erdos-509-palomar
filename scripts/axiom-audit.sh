#!/usr/bin/env bash
# Print and check the transitive axiom closure of the headline declarations.
# Run after `lake build`. The probe file is written to a temporary directory so
# that no non-module `.lean` file is added to the repository.
set -euo pipefail
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/erdos509-axioms.XXXXXX")
trap 'rm -rf "$probe_dir"' EXIT
probe="$probe_dir/AxiomProbe.lean"
declarations=(
  ErdosProblem509.erdos_509
  Erdos509.erdos_509
  Erdos509.polynomial_covering
  Erdos509.polynomial_covering_norm
  Erdos509.polynomial_covering_literal
  Erdos509.root_covering
  Erdos509.unit_scale_sharp
  Erdos509.Official.erdos_509
  Erdos509.Official.erdos_509_Cartan_bound
  Erdos509.Official.erdos_509_Pommerenke_bound
  Erdos509.Official.erdos_509_Pommerenke_connected
)
{
  echo "import Solution"
  echo "import Erdos509Proof"
  for d in "${declarations[@]}"; do echo "#print axioms $d"; done
} > "$probe"

output=$(lake env lean "$probe" 2>&1) || { echo "$output"; echo "AXIOM AUDIT FAILED: Lean reported errors" >&2; exit 1; }
echo "$output"
expected="[propext, Classical.choice, Quot.sound]"
count=$(grep -c "depends on axioms: \\$expected" <<<"$output" || true)
if [ "$count" -ne "${#declarations[@]}" ] || grep -q "error" <<<"$output"; then
  echo "AXIOM AUDIT FAILED: $count of ${#declarations[@]} declarations report exactly $expected" >&2
  exit 1
fi
echo "AXIOM AUDIT PASSED: all ${#declarations[@]} declarations depend exactly on $expected"
