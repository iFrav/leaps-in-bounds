#!/bin/sh
# Build the proof, check the statement files, and run the unchanged platform checker scripts/check_lean.lean on
# replay.json. PASS: the bound is accepted and exactly the two negative controls are rejected on type.
# Set REPLAY_OUT to a new file to keep the checker's raw JSON output.
set -eu
cd "$(dirname "$0")/../.."
d=attest/BookRamsey4722
python3 "$d/check_replay.py"
lake build LeapsInBounds.Proofs.BookRamsey4722.Upper
sh "$d/check_match.sh"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env lean --run ../scripts/check_lean.lean "$d/replay.json" > "$out"
cat "$out"; echo
python3 "$d/check_replay.py" "$out"
if [ -n "${REPLAY_OUT:-}" ]; then (set -C; cat "$out" > "$REPLAY_OUT"); fi
