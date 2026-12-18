#!/usr/bin/env bash
# Why "it compiles" is not a certificate: a false statement closed with `sorry` passes
# `lake build` (with one warning) and is rejected by `lake check`.  The toy project is in
# demo/sorry/ and does not use Mathlib, so this takes a few seconds.
#
#   ./scripts/sorry_demo.sh [LOGFILE]        (default LOGFILE: sorry_demo.log)
set -u
cd "$(dirname "$0")/.."
LOG=$(realpath -m "${1:-sorry_demo.log}")
cd demo/sorry
{
  echo "===== Why 'it compiles' is not a certificate: a false statement closed with sorry"
  echo "date (UTC): $(date -u '+%Y-%m-%d %H:%M:%S'); $(lean --version)"
  echo
  echo "----- SorryDemo.lean"
  cat SorryDemo.lean
  echo
  echo "----- loose: lake build"
  rm -rf .lake
  lake build 2>&1
  echo "exit code of 'lake build': $?"
  echo
  echo "----- standard: lake check"
  lake check 2>&1
  echo "exit code of 'lake check': $?"
} 2>&1 | tee "$LOG"
rm -rf .lake
