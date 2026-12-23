#!/usr/bin/env bash
# Checks the source hashes, builds the certificate library and audits the axioms of the main theorems.
# Run from a clone:  bash verify.sh            (complete check; see README.md for the resources it needs)
#                    bash verify.sh --hashes   (source hashes only; about a minute)
# Requires Git, Bash, GNU coreutils and Elan. Writes only to .lake/ and verification-run/.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export LC_ALL=C

echo "=== Source hashes ==="
sha256sum --strict --quiet -c PUBLICATION_SHA256SUMS
(cd cert && sha256sum --strict --quiet -c ../provenance/P12Cert_MANIFEST.sha256)
listed=$(wc -l < provenance/P12Cert_MANIFEST.sha256)
present=$(find cert -name '*.lean' | wc -l)
[ "$listed" -eq "$present" ] || { echo "FAIL: $present modules present, $listed listed" >&2; exit 1; }
echo "PASS: $present library modules and all publication files match"
[ "${1:-}" = "--hashes" ] && exit 0

echo "=== Pinned dependencies and Mathlib cache ==="
lake exe cache get

echo "=== Build ==="
lake build P12Cert.Final

echo "=== Statements and axioms ==="
mkdir -p verification-run
lake env lean scripts/Audit.lean | tee verification-run/audit.txt
for t in p12_claims p12_main lowerBound farFieldO; do
  grep -Fqx "'P12.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" verification-run/audit.txt \
    || { echo "FAIL: unexpected or missing axiom report for P12.$t" >&2; exit 1; }
done
echo "PASS: the main theorems depend only on propext, Classical.choice and Quot.sound"
