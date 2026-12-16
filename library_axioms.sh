#!/usr/bin/env bash
# List the axioms used by EVERY theorem and lemma of the library Bargmann/ (not only by the
# statements of Challenge.lean).  Each line of the output should mention no axiom other than
# propext, Classical.choice and Quot.sound.  Requires a built project (`lake build`).
#
#   ./scripts/library_axioms.sh [LOGFILE]        (default LOGFILE: library_axioms.log)
set -u
cd "$(dirname "$0")/.."
LOG=${1:-library_axioms.log}
TMP=$(mktemp --suffix=.lean)
trap 'rm -f "$TMP"' EXIT
{
  echo "import Bargmann"
  grep -h -o -E '^(theorem|lemma) [^ :({\[]+' Bargmann/*.lean | awk '{print "#print axioms Bargmann." $2}'
} > "$TMP"
lake env lean "$TMP" 2>&1 | tee "$LOG"
echo "----- summary" | tee -a "$LOG"
echo "declarations checked: $(grep -c '^#print axioms' "$TMP")" | tee -a "$LOG"
grep -o "depends on axioms: \[.*\]\|does not depend on any axioms" "$LOG" | sort | uniq -c | tee -a "$LOG"
if grep "depends on axioms" "$LOG" | sed 's/propext//; s/Classical.choice//; s/Quot.sound//' | grep -q "\[[^]]*[A-Za-z_]"; then
  echo "NON-STANDARD AXIOM FOUND" | tee -a "$LOG"; exit 1
else
  echo "only propext, Classical.choice and Quot.sound are used" | tee -a "$LOG"
fi
