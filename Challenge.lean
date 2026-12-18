/-
# Bargmann scenarios: the statements ("the question")

This file states, *without proofs*, the results of the paper that have been formalized: the
results proved in Appendices A to E, and the chain of hulls of the main text.  Each proof is
replaced by `sorry` here, on purpose; the actual proofs live in the library `Bargmann/` and are
attached to these statements in `Solution.lean`.

`lake comparator` (see `comparator.json`) certifies that, for each theorem below, `Solution.lean`
proves *literally the same statement*, using no axioms beyond `propext`, `Quot.sound` and
`Classical.choice`, and that the proof is accepted by Lean's kernel.

So, to trust the results, a reader only has to check that the statements in this file, read with
the definitions of `Bargmann/Defs.lean`, say what the paper says.  Nothing else in the repository
needs to be read.  `README.md` goes through this file statement by statement.

Reading guide (see also `Bargmann/Defs.lean`):
* The names are the symbols of the paper.  A function is applied by writing its argument after
  it, so `ℑ 𝒲`, `ℌ 𝒲`, `𝔅 𝒲`, `𝔔 𝒲` and `ℭ 𝒲` stand for `ℑ(𝒲)`, `ℌ(𝒲)`, `𝔅(𝒲)`, `𝔔(𝒲)` and
  `ℭ(𝒲)`; `Δ ρ w` stands for `Δ(ρ_w)`; and `V 𝒲` is the set `{v_π | π a partition of L}`.
* The scenario is `𝒲 : ι → List L`, and its words are the lists `𝒲 i`.  A point of `ℂ^𝒲` is
  `z : ι → ℂ`, and `z i` is its coordinate `z_w` for the word `w = 𝒲 i`.
* `hne : ∀ i, 𝒲 i ≠ []` says that no word is empty, which the paper assumes throughout.
* `(𝒲 i).Nodup` says that the word is *simple* (its letters are pairwise distinct).
* For a complex number `x`, `x.re` and `x.im` are its real and imaginary parts.
* Results are numbered as in the single-file version of the paper of 29 November 2026:
  Theorem 1, Propositions 2 and 4, Eqs. (3), (6), (7), (C1) and (D1).  The LaTeX label of each
  result is given in parentheses.  (Proposition 3, on complete scenarios, is quoted in the paper
  from other works and is not formalized here.)

Each statement ends with a line **Lean proof vs written proof**, which says whether the formal
proof differs significantly from the proof written in the paper.  This was checked by reading the
two proofs side by side.  The details are in `README.md` (section "Lean proofs and written
proofs") and in the header of the library file named in that line.  It does not affect what is
certified: the certificate is about the *statements* below, whatever the route of the proof.
-/
import Bargmann.Defs

open Matrix Finset
open scoped ComplexOrder
open Bargmann

namespace Paper

/-! ## Two checks of the definitions

These two statements are not results of the appendices.  They are kept as guards: they confirm
that the definitions of `Δ` and of `ℑ(𝒲)` in `Bargmann/Defs.lean` mean what the paper means. -/

/-- **Check of the definition of `Δ` (Eq. (3), `eq:quantum_realizable_points`).**  For words of
length one, two and three, `Δ(ρ_w)` is `Tr(ρ_a)`, `Tr(ρ_a ρ_b)` and `Tr(ρ_a ρ_b ρ_c)`: the
factors appear in the order of the word.

**Lean proof vs written proof:** nothing to compare: this unfolds a definition. -/
theorem bargmann_examples {L : Type} {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : L → Matrix d d ℂ) (a b c : L) :
    Δ ρ [a] = (ρ a).trace ∧ Δ ρ [a, b] = (ρ a * ρ b).trace ∧
      Δ ρ [a, b, c] = (ρ a * ρ b * ρ c).trace := by
  sorry

/-- **Check of the definition of `ℑ(𝒲)` (Eq. (6), `eq:incoherent_definition`).**  The set
`ℑ(𝒲)`, defined in `Defs.lean` through states that are diagonal in a common basis, is the set of
the paper: `z ∈ ℑ(𝒲)` iff there are a finite alphabet `Λ` and probability distributions
`p^{(ℓ)}` on `Λ` such that `z_w = ∑_λ p^{(ℓ₁)}_λ ⋯ p^{(ℓₘ)}_λ` for every word `w = (ℓ₁,…,ℓₘ)`.

**Lean proof vs written proof:** the paper gives this formula with the definition, without
proof; the Lean proof is the direct computation (`Bargmann/Basic.lean`). -/
theorem incoherent_definition {L : Type} {ι : Type*} (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (z : ι → ℂ) :
    z ∈ ℑ 𝒲 ↔ ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (p : L → Λ → ℝ),
      (∀ l k, 0 ≤ p l k) ∧ (∀ l, ∑ k, p l k = 1) ∧
      ∀ i, z i = ∑ k, ((𝒲 i).map (fun l => (p l k : ℂ))).prod := by
  sorry

/-! ## Main text: the chain of hulls -/

/-- **The chain of hulls (Eq. (7), `eq:hull_chain`).**  For every Bargmann scenario,
`ℑ(𝒲) ⊆ ℌ(𝒲) ⊆ Conv[𝔅(𝒲)] ⊆ Conv[𝔔(𝒲)]`.

**Lean proof vs written proof:** not significantly different: same argument as in the main text
(`Bargmann/Chain.lean`). -/
theorem hull_chain {L : Type} {ι : Type*} (𝒲 : ι → List L) :
    ℑ 𝒲 ⊆ ℌ 𝒲 ∧ ℌ 𝒲 ⊆ convexHull ℝ (𝔅 𝒲) ∧
      convexHull ℝ (𝔅 𝒲) ⊆ convexHull ℝ (𝔔 𝒲) := by
  sorry

/-! ## Appendix A: length-homogeneous scenarios -/

/-- **App. A, convex cone.**  If all words of `𝒲` have the same length `m ≥ 1`, then `𝔔(𝒲)` is a
convex cone: it is convex, closed under multiplication by `t ≥ 0`, contains `0`, and
`Conv[𝔔(𝒲)] = 𝔔(𝒲)`.

**Lean proof vs written proof:** not significantly different: the paper's constructions
`α^{1/m} ρ_ℓ ⊕ (1-α)^{1/m} σ_ℓ` and `λ^{1/m} ρ_ℓ` (`Bargmann/Geometry.lean`). -/
theorem appA_convex_cone {L : Type} {ι : Type*} (𝒲 : ι → List L) (m : ℕ) (hm : m ≠ 0)
    (hlen : ∀ i, (𝒲 i).length = m) :
    Convex ℝ (𝔔 𝒲) ∧ (∀ z ∈ 𝔔 𝒲, ∀ t : ℝ, 0 ≤ t → t • z ∈ 𝔔 𝒲) ∧
      (0 : ι → ℂ) ∈ 𝔔 𝒲 ∧ convexHull ℝ (𝔔 𝒲) = 𝔔 𝒲 := by
  sorry

/-- **App. A, pointed cone.**  If moreover `𝒲` contains the word `(ℓ,…,ℓ)` for every letter
`ℓ`, the cone `𝔔(𝒲)` is pointed: `z ∈ 𝔔(𝒲)` and `-z ∈ 𝔔(𝒲)` imply `z = 0`.

**Lean proof vs written proof:** not significantly different: the paper's argument through the
spectrum, `Tr(ρ_ℓ^m) = ∑ λ^m`.  The terms of the paper's functional `f` are used one by one
(`Bargmann/Geometry.lean`). -/
theorem appA_pointed {L : Type} {ι : Type*} (𝒲 : ι → List L) (m : ℕ) (hm : m ≠ 0)
    (hlen : ∀ i, (𝒲 i).length = m) (hrep : ∀ l, ∃ i, 𝒲 i = List.replicate m l)
    (z : ι → ℂ) (hz : z ∈ 𝔔 𝒲) (hz' : -z ∈ 𝔔 𝒲) : z = 0 := by
  sorry

/-! ## Appendix B: normalized states -/

/-- **App. B, star-shapedness.**  If all words of `𝒲` have the same length `m ≥ 1` and every
word contains two distinct letters, then `0 ∈ 𝔅(𝒲)` and `𝔅(𝒲)` is star-shaped: `ν z ∈ 𝔅(𝒲)`
for all `z ∈ 𝔅(𝒲)` and `ν ∈ [0,1]`.

**Lean proof vs written proof:** not significantly different: the paper's construction
`ν^{1/m} ρ_ℓ ⊕ (1-ν^{1/m}) |ℓ⟩⟨ℓ|` (`Bargmann/Geometry.lean`). -/
theorem appB_star_shaped {L : Type} {ι : Type*} [Fintype L] [DecidableEq L]
    (𝒲 : ι → List L) (m : ℕ) (hm : m ≠ 0) (hlen : ∀ i, (𝒲 i).length = m)
    (hdist : ∀ i, ∃ a ∈ 𝒲 i, ∃ b ∈ 𝒲 i, a ≠ b) :
    (0 : ι → ℂ) ∈ 𝔅 𝒲 ∧ ∀ z ∈ 𝔅 𝒲, ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → ν • z ∈ 𝔅 𝒲 := by
  sorry

/-- **App. B, Hadamard products.**  For every scenario, `𝔅(𝒲)` is closed under the entrywise
(Hadamard) product: `z₁, z₂ ∈ 𝔅(𝒲)` implies `z₁ ⊙ z₂ ∈ 𝔅(𝒲)`.

**Lean proof vs written proof:** not significantly different: the paper's construction `ρ_ℓ ⊗ σ_ℓ`
(`Bargmann/Geometry.lean`). -/
theorem appB_hadamard {L : Type} {ι : Type*} (𝒲 : ι → List L) (z₁ z₂ : ι → ℂ)
    (h₁ : z₁ ∈ 𝔅 𝒲) (h₂ : z₂ ∈ 𝔅 𝒲) : (fun i => z₁ i * z₂ i) ∈ 𝔅 𝒲 := by
  sorry

/-! ## Appendix C: Bargmann hulls and polytopes -/

/-- **Theorem 1, the main structural result (`thm:main`).**  If every word of `𝒲` is simple,
then `ℌ(𝒲) = ℭ(𝒲) = conv{v_π | π a partition of L}`.  The `v_π` are finitely many 0/1 vectors,
so `ℌ(𝒲)` is a convex 0/1-polytope, and its extreme points are exactly the `v_π`.

**Lean proof vs written proof:** not significantly different: the Lean proof follows the written
proof step by step.  The last item (the extreme points) is stated in the main text without proof
(`Bargmann/MainTheorem.lean`). -/
theorem thm_main {L : Type} {ι : Type*} [Fintype L] [DecidableEq L] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (hsimple : ∀ i, (𝒲 i).Nodup) :
    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) ∧ (V 𝒲).Finite ∧
      (∀ v ∈ V 𝒲, ∀ i, v i = 0 ∨ v i = 1) ∧ (ℌ 𝒲).extremePoints ℝ = V 𝒲 := by
  sorry

/-- **App. C, for arbitrary scenarios** (repeated letters allowed): `ℭ(𝒲) = conv{v_π}` is a
convex 0/1-polytope, the `v_π` being finitely many 0/1 vectors; its extreme points are exactly
the `v_π`; and `ℭ(𝒲) ⊆ ℌ(𝒲)`.

**Lean proof vs written proof:** not significantly different: these are the steps of the proof of
Theorem 1 that do not use simple words.  The extreme points are stated in the main text without
proof (`Bargmann/Basic.lean`, `Bargmann/MainTheorem.lean`). -/
theorem C_eq_polytope_subset_H {L : Type} {ι : Type*} [Fintype L] [DecidableEq L]
    (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) :
    ℭ 𝒲 = convexHull ℝ (V 𝒲) ∧ (V 𝒲).Finite ∧
      (∀ v ∈ V 𝒲, ∀ i, v i = 0 ∨ v i = 1) ∧ (ℭ 𝒲).extremePoints ℝ = V 𝒲 ∧ ℭ 𝒲 ⊆ ℌ 𝒲 := by
  sorry

/-- **Proposition 2, uniform multiplicities (`prop:uniform_multiplicity`).**  Suppose that every
word of length at least two contains two distinct letters, and that every letter `ℓ` occurs the
same number of times `k ℓ ≥ 1` in all words of length at least two that contain it.  Then
`ℌ(𝒲) = ℭ(𝒲) = conv{v_π}`.

**Lean proof vs written proof:** not significantly different: the paper's construction on the
enlarged alphabet `Λ ⊔ {⋆_ℓ}` (`Bargmann/RepeatedLetters.lean`). -/
theorem prop_uniform_multiplicity {L : Type} {ι : Type*} [Fintype L] [DecidableEq L]
    (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ [])
    (hdist : ∀ i, 2 ≤ (𝒲 i).length → ∃ a ∈ 𝒲 i, ∃ b ∈ 𝒲 i, a ≠ b)
    (k : L → ℕ) (hk : ∀ l, 1 ≤ k l)
    (hcount : ∀ i l, 2 ≤ (𝒲 i).length → l ∈ 𝒲 i → (𝒲 i).count l = k l) :
    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) := by
  sorry

/-- **App. C, a sound relaxation.**  Let `split` be a relabelling of the words of `𝒲` into
words with pairwise distinct letters of a new alphabet `L'`, where `f : L' → L` forgets the
relabelling.  Then `ℌ(𝒲) ⊆ ℭ(𝒲_split)`, and `ℭ(𝒲_split) = conv{v_π}` is a convex 0/1-polytope.
Hence every inequality valid on that polytope holds for all incoherent tuples.

**Lean proof vs written proof:** not significantly different: the paper's argument with independent
random variables (`Bargmann/RepeatedLetters.lean`). -/
theorem split_relaxation {L L' : Type} {ι : Type*} [Fintype L'] [DecidableEq L']
    (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) (f : L' → L) (split : ι → List L')
    (hnd : ∀ i, (split i).Nodup) (hmap : ∀ i, (split i).map f = 𝒲 i) :
    ℌ 𝒲 ⊆ ℭ split ∧ ℭ split = convexHull ℝ (V split) := by
  sorry

/-- **App. C, a sound relaxation: existence.**  Such a relabelling exists for every scenario
whose words have length at most `N`: the new letters are pairs `(ℓ, j)` with `j < N`, as in the
paper's `𝒲_split`, where the `j`-th occurrence of `ℓ` in a word becomes `(ℓ, j)`.

**Lean proof vs written proof:** not significantly different: the relabelling, which the paper
describes in words, is constructed explicitly (`Bargmann/Split.lean`). -/
theorem split_exists {L : Type} {ι : Type*} [Fintype L] [DecidableEq L] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (N : ℕ) (hN : ∀ i, (𝒲 i).length ≤ N) :
    ∃ split : ι → List (L × Fin N), (∀ i, (split i).Nodup) ∧
      (∀ i, (split i).map Prod.fst = 𝒲 i) ∧ ℌ 𝒲 ⊆ ℭ split := by
  sorry

/-- **App. C, `ℑ(𝒲)` need not be convex.**  For `𝒲 = {(1,1),(1,2),(2,2)}` the point `(1,½,1)`
belongs to `ℌ(𝒲)` and to `𝔅(𝒲)` but not to `ℑ(𝒲)`.

**Lean proof vs written proof:** the first claim is proved as in the paper (midpoint of two
incoherent points).  The paper states the other two claims without proof; their Lean proofs
are described in `Bargmann/Examples.lean`. -/
theorem midpoint_example :
    ![1, 1/2, 1] ∈ ℌ W_11_12_22 ∧ ![1, 1/2, 1] ∈ 𝔅 W_11_12_22 ∧
      ![1, 1/2, 1] ∉ ℑ W_11_12_22 := by
  sorry

/-- **App. C, the six-word scenario** `𝒲 = {1212, 1122, 1313, 1133, 2323, 2233}`.  It satisfies
Proposition 2 with `k_ℓ = 2`, so that `ℌ(𝒲) = ℭ(𝒲)`.  The polytope `ℭ(𝒲)` is the convex hull of
the five listed 0/1 points, which are exactly its extreme points; and on it one has
`z₁₁₂₂ + z₁₁₃₃ - z₂₂₃₃ ≤ 1`, its two sign permutations, and `z_{ℓℓ'ℓℓ'} = z_{ℓℓℓ'ℓ'}`.

**Lean proof vs written proof:** `ℌ(𝒲) = ℭ(𝒲)` as in the paper (Proposition 2).  The five
vertices are found by the paper's criterion, the transitivity of equality, organized by the
partitions of the letters instead of the 2⁶ points with entries 0/1.  The paper states the
inequalities without proof (`Bargmann/Examples.lean`). -/
theorem six_word_example :
    ℌ W_six = ℭ W_six ∧
      ℭ W_six = convexHull ℝ ({![0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1], ![1, 1, 0, 0, 0, 0],
        ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]} : Set (Fin 6 → ℂ)) ∧
      (ℭ W_six).extremePoints ℝ = ({![0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1],
        ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1]} : Set (Fin 6 → ℂ)) ∧
      ∀ z ∈ ℭ W_six, (z 1 + z 3 - z 5).re ≤ 1 ∧ (z 1 - z 3 + z 5).re ≤ 1 ∧
        (-z 1 + z 3 + z 5).re ≤ 1 ∧ z 0 = z 1 ∧ z 2 = z 3 ∧ z 4 = z 5 := by
  sorry

/-! ## Appendix D: the two-word scenario -/

/-- **App. D (Eq. (D1), `eq:quantum_set_proof_appendix`).**  For `𝒲 = {(1,2,1,2),(1,1,2,2)}` and
`(x,y) = (z₁₂₁₂, z₁₁₂₂)`: `𝔅(𝒲) = {(x,y) ∈ ℝ² | 0 ≤ y² ≤ x ≤ y ≤ 1}`; qubits suffice,
`𝔅(𝒲) = 𝔅^{(2)}(𝒲)`; and `𝔔(𝒲) = {t z | t ≥ 0, z ∈ 𝔅(𝒲)}` is the cone generated by `𝔅(𝒲)`.

**Lean proof vs written proof:** not significantly different.  The inclusion "⊆" follows the
paper step by step: eigenbasis of `ρ₁`, Schur product theorem, Gram vectors, Cauchy–Schwarz.
The paper's second derivation of "⊆", for qubits in Bloch coordinates, is not formalized (it is
the case `d = 2`).  The inclusion "⊇" and the cone are proved as in the paper
(`Bargmann/AppD.lean`). -/
theorem appD_quantum_set :
    𝔅 W_1212_1122 = {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ 0 ≤ (z 1).re ^ 2 ∧
        (z 1).re ^ 2 ≤ (z 0).re ∧ (z 0).re ≤ (z 1).re ∧ (z 1).re ≤ 1} ∧
      𝔅 W_1212_1122 = 𝔅dim W_1212_1122 2 ∧
      𝔔 W_1212_1122 = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ 𝔅 W_1212_1122, z = t • b} := by
  sorry

/-! ## Appendix E: the fourth-order inequality -/

/-- **App. E, validity on the hull.**  Let `𝒲` be a scenario with simple words that contains the
words `(1,4)`, `(1,4,2)`, `(1,4,3)` and `(1,4,2,3)` (for four letters `l₁ l₂ l₃ l₄`).  Then the
inequality `-z₁₄ + z₁₄₂ + z₁₄₃ - z₁₄₂₃ ≤ 0` holds on `ℌ(𝒲)`.

**Lean proof vs written proof:** not significantly different: `ℌ(𝒲) = ℭ(𝒲) = conv{v_π}` by
Theorem 1, as in the paper.  That the inequality holds on this polytope is taken from the main
text in the paper, without a computation; here it is checked on the vertices `v_π`
(`Bargmann/AppE.lean`). -/
theorem appE_valid_on_hull {L : Type} {ι : Type*} [Fintype L] [DecidableEq L]
    (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) (hsimple : ∀ i, (𝒲 i).Nodup)
    (l₁ l₂ l₃ l₄ : L) (i₁₄ i₁₄₂ i₁₄₃ i₁₄₂₃ : ι)
    (h₁₄ : 𝒲 i₁₄ = [l₁, l₄]) (h₁₄₂ : 𝒲 i₁₄₂ = [l₁, l₄, l₂])
    (h₁₄₃ : 𝒲 i₁₄₃ = [l₁, l₄, l₃]) (h₁₄₂₃ : 𝒲 i₁₄₂₃ = [l₁, l₄, l₂, l₃]) :
    ∀ z ∈ ℌ 𝒲, (-z i₁₄ + z i₁₄₂ + z i₁₄₃ - z i₁₄₂₃).re ≤ 0 := by
  sorry

/-- **App. E, the functional `F`.**  For the tuple `(ρ₁,ρ₂,ρ₃,ρ₄) = (ρ,ρ,σ,σ)`, the left-hand
side `-Δ(ρ₁₄) + Δ(ρ₁₄₂) + Δ(ρ₁₄₃) - Δ(ρ₁₄₂₃)` of the inequality is `F(ρ,σ)`.  (In Lean the letters
`1,2,3,4` are numbered `0,1,2,3`.)

**Lean proof vs written proof:** the paper states this without proof; the Lean proof is the
direct substitution, with `Tr(ρσρ) = Tr(ρ²σ)` (`Bargmann/AppE.lean`). -/
theorem appE_functional {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) :
    -Δ ![ρ, ρ, σ, σ] [0, 3] + Δ ![ρ, ρ, σ, σ] [0, 3, 1] +
      Δ ![ρ, ρ, σ, σ] [0, 3, 2] - Δ ![ρ, ρ, σ, σ] [0, 3, 1, 2] = F ρ σ := by
  sorry

/-- **Proposition 4, the fourth-order inequality (`prop:fourth_order`).**  For all density
matrices `ρ, σ`, in every dimension, `F(ρ,σ)` is real and `F(ρ,σ) ≤ 1/4`.  The last three lines
are the chain of inequalities displayed in the proof:
`F(ρ,σ) ≤ Tr(σρ²) - Tr(σρ)² ≤ Tr(ρσ)(1 - Tr(ρσ)) ≤ 1/4`.

**Lean proof vs written proof:** not significantly different: the paper's computation in the
eigenbasis of `ρ`, for an arbitrary state `ρ`.  One small difference: the Lean proof does not
separate the terms `i = j` of the double sum; it bounds all of them by `|σ_ij|² ≤ s_i s_j`,
an equality for `i = j` (`Bargmann/AppE.lean`). -/
theorem prop_fourth_order {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    (F ρ σ).im = 0 ∧ (F ρ σ).re ≤ 1 / 4 ∧
      (F ρ σ).re ≤ (σ * ρ * ρ).trace.re - (σ * ρ).trace.re ^ 2 ∧
      (σ * ρ * ρ).trace.re - (σ * ρ).trace.re ^ 2 ≤
        (ρ * σ).trace.re * (1 - (ρ * σ).trace.re) ∧
      (ρ * σ).trace.re * (1 - (ρ * σ).trace.re) ≤ 1 / 4 := by
  sorry

/-- **Proposition 4, equality case.**  The value `1/4` is attained by the qubit states
`ρ = |0⟩⟨0|` and `σ = |+⟩⟨+|`, which are written here as explicit 2×2 matrices.

**Lean proof vs written proof:** the paper states this without proof; the Lean proof is a
direct computation (`Bargmann/AppE.lean`). -/
theorem prop_fourth_order_equality :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ∧
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 ∧
      (!![1/2, 1/2; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ∧
      (!![1/2, 1/2; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℂ).trace = 1 ∧
      F (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) !![1/2, 1/2; 1/2, 1/2] = 1 / 4 := by
  sorry

end Paper
