#!/usr/bin/env bash
# Replay the WHOLE library through all checkers, not only the statements of Challenge.lean:
# every theorem, lemma and definition of Bargmann/*.lean and every statement of Solution.lean is
# exported together with everything it depends on (about 40 000 declarations of Lean's core
# library and of Mathlib), and the export is checked by `lake check --paranoid`: Lean's kernel,
# its hardened build, lean4lean, nanoda, con-leche and con-ron, plus the test that no axiom other
# than propext, Classical.choice and Quot.sound is used.  Takes about as long as ./verify.sh.
#
#   ./scripts/library_check.sh [LOGFILE]        (default LOGFILE: library_check.log)
#
# Why not simply `lake check --paranoid` (which is what `./verify.sh --full` runs)?  That command
# replays every declaration of every imported Mathlib file, used or not: about 370 000
# declarations and a 2.2 GB export.  It needs more than 16 GB of memory and close to an hour.
set -u
cd "$(dirname "$0")/.."
LOG=${1:-library_check.log}
EXPORT=$(mktemp --suffix=.ndjson)
NAMES=$(mktemp)
trap 'rm -f "$EXPORT" "$NAMES"' EXIT
stamp() { while IFS= read -r line; do printf '[%s] %s\n' "$(date -u +%H:%M:%S)" "$line"; done; }
LEANEXPORT="$(lean --print-prefix)/bin/leanexport"
[ -x "$LEANEXPORT" ] || { echo "leanexport not found in the Lean toolchain (Lean >= 4.35 is needed)"; exit 2; }
{
  grep -h -o -E '^(theorem|lemma) [^ :({\[]+' Bargmann/*.lean | awk '{print "Bargmann." $2}'
  grep -h -o -E '^(noncomputable +|private +|protected +)*(def|abbrev) [^ :({\[]+' Bargmann/*.lean | awk '{print "Bargmann." $NF}'
  grep -h -o -E '^theorem [^ :({\[]+' Solution.lean | awk '{print "Paper." $2}'
} > "$NAMES"
{
  echo "===== Replay of the whole library through all checkers"
  echo "date (UTC): $(date -u '+%Y-%m-%d %H:%M:%S')"
  echo "lean:       $(lean --version)"
  echo "names:      $(wc -l < "$NAMES") declarations named explicitly (theorems, lemmas and definitions of"
  echo "            Bargmann/*.lean, statements of Solution.lean); their dependencies are added by the exporter"
  echo
  echo "===== 1. Build, then export the named declarations and everything they depend on"
  lake build Bargmann Solution 2>&1 | tail -n 1
  lake env "$LEANEXPORT" Solution -- $(tr '\n' ' ' < "$NAMES") > "$EXPORT"
  echo "exit code of the export: $?"
  echo "export: $(stat -c %s "$EXPORT") bytes, $(grep -c -E '^\{"(thm|def|axiom|opaque|quot|inductive)"' "$EXPORT") declaration records"
  echo
  echo "===== 2. lake check --from-export <export> --paranoid"
  lake check --from-export "$EXPORT" --paranoid 2>&1 | stamp
  rc=${PIPESTATUS[0]}
  echo "exit code of 'lake check --from-export <export> --paranoid': $rc   (0 means accepted)"
  echo "finished (UTC): $(date -u '+%Y-%m-%d %H:%M:%S')"
} 2>&1 | tee "$LOG"
