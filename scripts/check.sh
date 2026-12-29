#!/bin/sh
# Recompute the exact probabilities and replay the three finite checks.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -E -s -m experiments.threshold > "$tmp/threshold.csv"
diff -u results/threshold.csv "$tmp/threshold.csv"
for check in blocks intervals moments; do
    python3 -I "tests/$check.py"
done > "$tmp/checks.txt"
diff -u results/checks.txt "$tmp/checks.txt"
cat "$tmp/threshold.csv" "$tmp/checks.txt"
