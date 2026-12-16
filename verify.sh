#!/usr/bin/env bash
# Re-run the machine checks of the Lean certificate of "Bargmann Scenarios" and record a log.
#
#   ./verify.sh [--full] [LOGFILE]        (default LOGFILE: verification.log)
#
# Requirements
#   * elan (it installs the Lean version named in `lean-toolchain`, which must be >= 4.35);
#   * Mathlib, either from the community cache (`lake exe cache get`) or built locally by Lake;
#   * bubblewrap (`bwrap`), which provides the sandbox of `lake comparator` and `lake check`.
#
# What is run
#   1. `lake comparator --paranoid`
#        every statement of Challenge.lean is proved in Solution.lean, literally the same
#        statement, with no axiom beyond propext, Quot.sound and Classical.choice, and the
#        proofs are accepted by Lean's kernel, by its hardened build, and by the four other
#        kernels shipped with Lean (lean4lean, nanoda, con-leche, con-ron);
#   2. `#print axioms` for each statement (a human-readable list);
#   3. only with --full: `lake check --paranoid`, the same replay for every declaration of every
#      imported Mathlib file, used or not (about 370 000 declarations, a 2.2 GB export).  It takes
#      about an hour and needs more than 16 GB of memory: see README.md before using it.  To
#      replay the whole of THIS library with its dependencies, use scripts/library_check.sh.
#
# The script first deletes this project's own build products, so that everything is rebuilt
# inside the sandbox.  Compiler warnings in the log are style lints and do not affect validity.
# One advisory, printed once per imported Mathlib file ("... is designed for use with the module
# system; consider adding `module` ..."), is left out of the log; nothing else is filtered.
#
# Exit codes of `lake comparator` and `lake check`: 0 accepted, 1 rejected, 2 could not start.
set -u
cd "$(dirname "$0")"
FULL=0
if [ "${1:-}" = "--full" ]; then FULL=1; shift; fi
LOG=${1:-verification.log}
stamp() { while IFS= read -r line; do printf '[%s] %s\n' "$(date -u +%H:%M:%S)" "$line"; done; }
quiet() { grep --line-buffered -v "designed for use with the module system"; }
SOURCES="lean-toolchain lakefile.toml lake-manifest.json comparator.json Bargmann.lean Challenge.lean Solution.lean Bargmann/*.lean"
{
  echo "===== Lean certificate of 'Bargmann Scenarios': verification log"
  echo "date (UTC): $(date -u '+%Y-%m-%d %H:%M:%S')"
  echo "system:     $(uname -srm), $(nproc) cores, $(awk '/MemTotal/ {printf "%.0f GB RAM", $2/1e6}' /proc/meminfo)"
  echo "lean:       $(lean --version)"
  echo "lake:       $(lake --version)"
  echo "bwrap:      $(bwrap --version 2>&1)"
  echo "toolchain:  $(cat lean-toolchain)"
  echo "mathlib:    $(python3 -c "import json;m=json.load(open('lake-manifest.json'));p=[x for x in m['packages'] if x['name']=='mathlib'][0];print(p['inputRev'], p['rev'])")"
  echo
  echo "===== SHA-256 of the checked sources"
  sha256sum $SOURCES
  echo
  echo "===== 0. Remove this project's own build products (Mathlib's are kept)"
  rm -rf .lake/build && echo "removed .lake/build"
  echo
  echo "===== 1. lake comparator --paranoid"
  lake comparator --paranoid 2>&1 | quiet | stamp
  rc1=${PIPESTATUS[0]}
  echo "exit code of 'lake comparator --paranoid': $rc1"
  echo
  echo "===== 2. #print axioms for every statement of Challenge.lean, as proved in Solution.lean"
  lake env lean scripts/PrintAxioms.lean 2>&1 | stamp
  rc2=${PIPESTATUS[0]}
  echo "exit code of '#print axioms': $rc2"
  echo
  rc3="not run"
  if [ "$FULL" = 1 ]; then
    echo "===== 3. lake check --paranoid"
    lake check --paranoid 2>&1 | quiet | stamp
    rc3=${PIPESTATUS[0]}
    echo "exit code of 'lake check --paranoid': $rc3"
    echo
  fi
  echo "===== Summary (0 means accepted)"
  echo "lake comparator --paranoid: $rc1"
  echo "#print axioms:              $rc2"
  echo "lake check --paranoid:      $rc3"
  echo "finished (UTC): $(date -u '+%Y-%m-%d %H:%M:%S')"
} 2>&1 | tee "$LOG"
