#!/usr/bin/env bash
# "Testing the test": check that `lake comparator` REJECTS three deliberately wrong solutions.
#
#   N1  one hypothesis of one statement is changed (`1 ≤ k l` becomes `2 ≤ k l` in
#       Proposition 2), and the changed statement is proved correctly;
#   N2  one proof is replaced by `sorry` (the chain of hulls, Eq. (7));
#   N3  the text of a statement is unchanged, but a definition it uses is shadowed by a
#       different one, which makes part of the statement a tautology (`𝔅dim` in Appendix D).
#
# Each test must end with a non-zero exit code.  Solution.lean is restored afterwards.
#
#   ./scripts/negative_tests.sh        (about two minutes)
set -u
cd "$(dirname "$0")/.."
cp Solution.lean Solution.lean.orig
restore() { cp Solution.lean.orig Solution.lean; }
trap 'restore; rm -f Solution.lean.orig' EXIT

run() {  # run NAME
  echo "===== $1"
  diff Solution.lean.orig Solution.lean | sed 's/^/    /'
  lake comparator 2>&1 | grep --line-buffered -v -E "designed for use with the module system|^warning|^Hint|^  |^$|^Note|^⚠|^✔|\`\`\`|^open Lean|^macro|^If you|^consider|^omit|^The goal|^The difference|^But this" | cut -c1-400
  rc=${PIPESTATUS[0]}
  echo "exit code: $rc   ($([ "$rc" -ne 0 ] && echo 'rejected, as it should be' || echo 'ACCEPTED: THE TEST FAILED'))"
  echo
  restore
}

python3 - <<'PY'
p='Solution.lean'; s=open(p).read()
a="(k : L → ℕ) (hk : ∀ l, 1 ≤ k l)\n    (hcount : ∀ i l, 2 ≤ (𝒲 i).length → l ∈ 𝒲 i → (𝒲 i).count l = k l) :\n    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) :=\n  Bargmann.uniform_multiplicity 𝒲 hne hdist k hk hcount"
b="(k : L → ℕ) (hk : ∀ l, 2 ≤ k l)\n    (hcount : ∀ i l, 2 ≤ (𝒲 i).length → l ∈ 𝒲 i → (𝒲 i).count l = k l) :\n    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) :=\n  Bargmann.uniform_multiplicity 𝒲 hne hdist k (fun l => by have := hk l; omega) hcount"
assert s.count(a)==1; open(p,'w').write(s.replace(a,b))
PY
run "N1: a hypothesis of one statement is changed"

python3 - <<'PY'
p='Solution.lean'; s=open(p).read()
a="convexHull ℝ (𝔅 𝒲) ⊆ convexHull ℝ (𝔔 𝒲) :=\n  Bargmann.hull_chain 𝒲"
b="convexHull ℝ (𝔅 𝒲) ⊆ convexHull ℝ (𝔔 𝒲) := by\n  sorry"
assert s.count(a)==1; open(p,'w').write(s.replace(a,b))
PY
run "N2: one proof is replaced by sorry"

python3 - <<'PY'
p='Solution.lean'; s=open(p).read()
a="open Bargmann\n\nnamespace Paper\n"
b='''open Bargmann hiding 𝔅dim

namespace Paper

/-- Not the paper's set of points realizable in dimension `n`: it ignores the dimension. -/
def 𝔅dim {L : Type} {ι : Type*} (𝒲 : ι → List L) (_n : ℕ) : Set (ι → ℂ) := 𝔅 𝒲
'''
assert s.count(a)==1; s=s.replace(a,b)
a="  ⟨Bargmann.B_W_1212_1122_eq, Bargmann.B_W_1212_1122_eq_B2, Bargmann.Q_W_1212_1122_eq_cone⟩"
b="  ⟨Bargmann.B_W_1212_1122_eq, rfl, Bargmann.Q_W_1212_1122_eq_cone⟩"
assert s.count(a)==1; open(p,'w').write(s.replace(a,b))
PY
run "N3: same text, but a definition is shadowed (part of the statement becomes a tautology)"
