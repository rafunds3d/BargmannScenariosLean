# Lean 4 certificate for "Bargmann Scenarios"

This repository contains machine-checked proofs of the results proved in the appendices of the
arXiv paper

> Rafael Wagner, *Bargmann Scenarios*, [arXiv:2604.18833](https://arxiv.org/abs/2604.18833) (2026),

The proofs are written in the proof assistant
[Lean 4](https://lean-lang.org) with its mathematical library
[Mathlib](https://github.com/leanprover-community/mathlib4). 

This page is written for readers who have never used a proof assistant. The full Lean-formalized code was generated with Claude's Fable 5.2. Below we provide detailed explanations on aspects of the Lean prover:

| Section | Content |
|---|---|
| [1. What the certificate guarantees](#1-what-the-certificate-guarantees) | Here one finds certifications of what does one gain from a machine-checked proof, as well as what such a certificate cannot guarantee |
| [2. The results that are covered](#2-the-results-that-are-covered) | Mapping of results (some of which are more than what can be found in the paper) and a guide connected to the paper |
| [3. Step by step: the lines a human must check](#3-step-by-step-the-lines-a-human-must-check) | Even if LLMs provide a long Lean code, here one can learn exactly which parts of such a certificate/code it is important for a human (intersted in the problem) to check it |
| [4. Lean proofs and written proofs](#4-lean-proofs-and-written-proofs) | Here is a place where we have tried to compare the distinctions (if present) between the human-made (or the human-AI collaborated) proofs made with the Lean code |
| [5. What is not covered](#5-what-is-not-covered) | Here one can find the statements made in the paper which had no formal counterpart (if any) |
| [6. How to run the checks yourself](#6-how-to-run-the-checks-yourself) | Here is an explanation of how one can go about, if interested in replicating the results found on their own |
| [7. What was run, and the results](#7-what-was-run-and-the-results) | Here one can find the implemented computer-checked parts |
| [8. The files](#8-the-files) | Here is an explanation of everything that can be found in this repository |
| [9. What remains to be trusted](#9-what-remains-to-be-trusted) | Here one learns what does the certificate (still) rests on |
| [10. Authorship and citation](#10-authorship-and-citation) | Referencing |

The Lean code was written by an AI system (Claude, by Anthropic) under the author's direction.
This is the situation for which the checks below are designed: the proofs need not be trusted, or
even read. However, the *definitions* and the *statements* should be read (and checked or verified) by a human.

## 1. What the certificate guarantees

Lean is a proof assistant: a program that reads a proof one logical step at a time and rejects
every step that is not justified. It plays the part of a referee who never gets tired and takes
nothing on trust. A proof accepted by Lean replaces the question "is every step of this proof
correct?" by questions that can be answered without reading the proof.

**What is guaranteed.** For each of the 19 statements of the file
[`Challenge.lean`](Challenge.lean):

1. There is a complete formal proof of exactly that statement, read with the definitions of
   [`Bargmann/Defs.lean`](Bargmann/Defs.lean). A tool, `lake comparator`, checks that the
   statement that was proved is identical to the one in `Challenge.lean`, down to every
   definition it mentions.
2. The proof uses no assumption beyond the three standard axioms of Lean and Mathlib (`propext`,
   `Quot.sound`, `Classical.choice`). In particular it contains no `sorry`, which is Lean's
   placeholder for a missing proof, and no axiom added by hand.
3. The proof is accepted by Lean's kernel, by a hardened build of it, and by four other kernels
   that are distributed with Lean (`lean4lean`, `nanoda`, `con-leche`, `con-ron`). So is
   everything that the 19 proofs use from Lean's core library and from Mathlib:
   39 384 definitions and theorems in all.

**What is not guaranteed.**

* *That the formal statements say what the paper says.* Lean checks proofs, not meanings. A
  definition that is accidentally empty, or a hypothesis that can never hold, makes a theorem
  true for trivial reasons, and no checker objects. Comparing the definitions and the statements
  with the paper is the one task that is left to a human. It concerns 434 lines in
  two files, and [section 3](#3-step-by-step-the-lines-a-human-must-check) is a guide to it.
* *That the formal proof is the proof of the paper.* A certificate is about statements: Lean
  guarantees that each statement holds, by whatever route. Whether the formal proofs follow the
  written ones is a separate question. It was examined by reading the two side by side, and
  [section 4](#4-lean-proofs-and-written-proofs) reports every difference.
* *Anything about results that have no formal statement.*
  [Section 5](#5-what-is-not-covered) lists what is not covered.

**Five questions.** The checks are organized around five questions that a non-expert can ask of
any machine-checked proof. The table gives the short answers,
[`docs/certificate.pdf`](docs/certificate.pdf) explains each question, and
[section 7](#7-what-was-run-and-the-results) gives the evidence.

| | Question | Answer for this repository |
|---|---|---|
| 1 | The assumptions: did Lean let anything through that it should not? | No `sorry` and no added axiom. Each of the 19 statements, and each of the 123 theorems and lemmas of the library, depends only on the three standard axioms. |
| 2 | The words: does every symbol mean what we want it to mean? | The 13 definitions used in the statements are in one file of 123 lines, to be read by a human ([step 1](#step-1-the-definitions-bargmanndefslean)). Two statements test the definitions of Δ and of ℑ(𝒲) against the formulas of the paper. |
| 3 | The question: is the sentence that was proved the one we care about? | The 19 statements are in one file, without proofs, to be read by a human ([step 2](#step-2-the-statements-challengelean)). The comparator certifies that the proofs prove literally these statements, and it rejects three deliberately corrupted copies of the proofs. |
| 4 | The run: who ran the check, and on what? | One script, pinned versions, a sandbox, and a log that starts with the hashes of the checked files. The logs provided are those of runs of 29 November 2026. You can repeat them ([section 6](#6-how-to-run-the-checks-yourself)). |
| 5 | The checker: can Lean itself be wrong? | Six checkers accept the 19 statements and everything they depend on: Lean's kernel, a hardened build of it, and four other kernels (`lean4lean`, `nanoda`, `con-leche`, `con-ron`). |

## 2. The results that are covered

Results are numbered as in the single-file version of the paper of 29 November 2026. This is a
revision of arXiv:2604.18833v2, and the numbers do not apply to that earlier version, which does
not contain all of these results. If the appendices are in a separate Supplemental Material, the
same results are Theorem S1 and Propositions S2 to S4, and the equations of the appendices are
numbered (S1), (S2), and so on. For this reason each result is also described by its content,
here and in `Challenge.lean`.
Every formal statement carries the prefix `Paper.` in Lean. The column "Lines" points to the
statement in `Challenge.lean`. The last column summarizes
[section 4](#4-lean-proofs-and-written-proofs).

| Result of the paper | Lean statement | Lines | Does the Lean proof follow the written proof? |
|---|---|---|---|
| Eq. (7), the chain of hulls ℑ(𝒲) ⊆ ℌ(𝒲) ⊆ Conv[𝔅(𝒲)] ⊆ Conv[𝔔(𝒲)] | `hull_chain` | [82–85](Challenge.lean#L82-L85) | Yes, same argument |
| App. A: for words of equal length, 𝔔(𝒲) is a convex cone and Conv[𝔔(𝒲)] = 𝔔(𝒲) | `appA_convex_cone` | [95–99](Challenge.lean#L95-L99) | Yes, same constructions |
| App. A: the cone is pointed when all words (ℓ,…,ℓ) are present | `appA_pointed` | [107–110](Challenge.lean#L107-L110) | Yes, one small difference |
| App. B: 𝔅(𝒲) is star-shaped with centre 0 | `appB_star_shaped` | [120–124](Challenge.lean#L120-L124) | Yes, same construction |
| App. B: 𝔅(𝒲) is closed under Hadamard products | `appB_hadamard` | [131–133](Challenge.lean#L131-L133) | Yes, same construction |
| Theorem 1: for simple words ℌ(𝒲) = ℭ(𝒲) = conv{v_π}, a convex 0/1-polytope | `thm_main` | [144–148](Challenge.lean#L144-L148) | Yes, step by step |
| App. C: for every scenario ℭ(𝒲) = conv{v_π} is a convex 0/1-polytope, its extreme points are the v_π, and ℭ(𝒲) ⊆ ℌ(𝒲) | `C_eq_polytope_subset_H` | [157–161](Challenge.lean#L157-L161) | Yes, these are steps of the proof of Theorem 1 |
| Proposition 2 (uniform multiplicities) | `prop_uniform_multiplicity` | [170–176](Challenge.lean#L170-L176) | Yes, same construction |
| App. C: the relaxation ℌ(𝒲) ⊆ ℭ(𝒲_split) | `split_relaxation`, `split_exists` | [185–189](Challenge.lean#L185-L189), [197–201](Challenge.lean#L197-L201) | Yes, same argument |
| App. C: for 𝒲 = {(1,1),(1,2),(2,2)} the point (1,½,1) lies in ℌ(𝒲) and 𝔅(𝒲) but not in ℑ(𝒲) | `midpoint_example` | [209–212](Challenge.lean#L209-L212) | First claim as in the paper. The paper states the other two without proof |
| App. C: the six-word scenario (ℌ = ℭ, its five extreme points, its inequalities) | `six_word_example` | [223–231](Challenge.lean#L223-L231) | Same criterion, organized differently. The paper states the inequalities without proof |
| App. D: 𝔅(𝒲) = {0 ≤ y² ≤ x ≤ y ≤ 1} (Eq. (D1)), 𝔅(𝒲) = 𝔅⁽²⁾(𝒲), and 𝔔(𝒲) = Cone[𝔅(𝒲)] | `appD_quantum_set` | [244–249](Challenge.lean#L244-L249) | Yes, step by step. The second derivation of the paper, in Bloch coordinates, is not formalized |
| App. E: the fourth-order inequality is valid on ℌ(𝒲) | `appE_valid_on_hull` | [261–267](Challenge.lean#L261-L267) | Yes, by Theorem 1, plus a check on the vertices |
| App. E: for tuples (ρ,ρ,σ,σ) its left-hand side is F(ρ,σ) | `appE_functional` | [275–278](Challenge.lean#L275-L278) | The paper states this without proof |
| Proposition 4: F(ρ,σ) ≤ 1/4 for all states, in every dimension | `prop_fourth_order` | [289–296](Challenge.lean#L289-L296) | Yes, same computation, one small difference |
| Proposition 4: equality for ρ = \|0⟩⟨0\| and σ = \|+⟩⟨+\| | `prop_fourth_order_equality` | [303–309](Challenge.lean#L303-L309) | The paper states this without proof |
| Two checks of the definitions: Δ on short words (Eq. (3)), and the formula of Eq. (6) for incoherent tuples | `bargmann_examples`, `incoherent_definition` | [55–59](Challenge.lean#L55-L59), [68–73](Challenge.lean#L68-L73) | Nothing to compare |

## 3. Step by step: the lines a human must check

Only two files have to be read. They are written to be read next to the paper.

| File | Lines | Role |
|---|---|---|
| [`Bargmann/Defs.lean`](Bargmann/Defs.lean) | 123 | "The words": the 13 definitions used in the statements. |
| [`Challenge.lean`](Challenge.lean) | 311 | "The question": the 19 statements, each with a comment that names the result of the paper. Every proof is replaced by `sorry` here, on purpose. |

Nothing else needs to be read. The proofs (about 2 000 lines, in the other files of
`Bargmann/`) are attached to the statements in `Solution.lean`, and the comparator checks that
`Solution.lean` proves literally the statements of `Challenge.lean`.

### Step 0. How to read Lean

The two files use a small part of Lean's notation. This table is enough to read them.

| Lean | Meaning |
|---|---|
| `f x`, `f x y` | The function `f` applied to `x`, or to `x` and `y`. Lean writes the arguments after the function, without parentheses. So `ℌ 𝒲` is ℌ(𝒲), and `Δ ρ w` is Δ(ρ_w). |
| `x : T` | "`x` is of type `T`", that is, `x` is an element of `T`. |
| `A → B` | Between sets: the functions from `A` to `B`. Between statements: "`A` implies `B`". |
| `List L`, `[a, b, c]`, `[]` | The finite sequences of elements of `L` (the words); the word (a, b, c); the empty word. |
| `𝒲 : ι → List L` | A scenario: a word `𝒲 i` for each index `i`. |
| `z : ι → ℂ` | A point of ℂ^𝒲: one complex coordinate `z i` for each word `𝒲 i`. |
| `Set X`, `{z \| P z}` | The subsets of `X`; the set of all `z` such that `P z` holds. |
| `∀`, `∃`, `∧`, `∨`, `¬`, `↔` | For all, there exists, and, or, not, if and only if. |
| `∈`, `∉`, `⊆`, `=`, `≠`, `≤` | As in mathematics. |
| `∑ k, f k` | The sum of `f k` over all `k` of a finite set. `∑ α ∈ S, f α` is the sum over the `α` in `S`. |
| `Matrix d d ℂ` | The complex square matrices whose rows and columns are indexed by the finite set `d`: the operators on ℂ^d. |
| `ρ.PosSemidef`, `ρ.trace`, `A * B` | `ρ` is positive semidefinite; the trace of `ρ`; the matrix product. |
| `convexHull ℝ S`, `Convex ℝ S`, `S.extremePoints ℝ`, `S.Finite` | The convex hull of `S`; "`S` is convex"; the set of extreme points of `S`; "`S` is finite". These are the notions of Mathlib. |
| `t • z` | The vector `z` multiplied by the number `t`. |
| `z.re`, `z.im` | The real and the imaginary part of a complex number. |
| `(𝒲 i).Nodup`, `(𝒲 i).length`, `(𝒲 i).count l`, `List.replicate m l` | The word `𝒲 i` has no repeated letter (it is *simple*); its length; the number of times the letter `l` occurs in it; the word (l,…,l) of length `m`. |
| `![a, b, c]`, `!![a, b; c, d]` | The vector with entries a, b, c; the 2×2 matrix with rows (a, b) and (c, d). |
| `Fin n` | The set {0, 1, …, n−1}. Lean counts from 0: the paper's letter 1 is the letter `0`, and `z 0` is the first coordinate. |
| `theorem name (h₁ : A) (h₂ : B) : C` | A theorem called `name`: if `A` and `B` hold, then `C` holds. The hypotheses come first, each in parentheses with a name (`h₁`, `h₂`). The conclusion comes after the colon that follows the last hypothesis. |
| `{L : Type}`, `[Fintype L]`, `[DecidableEq L]` | "Let `L` be a set"; "`L` is finite"; and a technical condition that every set satisfies (the equality of two elements can be decided). |
| `:= by sorry` | "Proof omitted". In `Challenge.lean` every proof is omitted on purpose. The proofs are elsewhere, and the comparator checks them. |

### Step 1. The definitions: `Bargmann/Defs.lean`

Read each definition next to the equation of the paper that it formalizes. The question to ask
is always the same: *is this the object of the paper?*

**The Bargmann invariant** (lines [47–49](Bargmann/Defs.lean#L47-L49), Eq. (3) of the paper).

```lean
def Δ {L : Type} {d : Type*} [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (w : List L) : ℂ :=
  ((w.map ρ).prod).trace
```

`w.map ρ` replaces each letter of the word `w` by its operator, `.prod` multiplies the operators
in the order of the word, and `.trace` takes the trace. So `Δ ρ [a, b, c]` is Tr(ρ_a ρ_b ρ_c).
The statement `bargmann_examples` confirms this for words of length one, two and three.

**The quantum sets** (lines [54–56](Bargmann/Defs.lean#L54-L56) and [60–62](Bargmann/Defs.lean#L60-L62), Eq. (3)).

```lean
def 𝔔 {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : L → Matrix d d ℂ),
      (∀ l, (ρ l).PosSemidef) ∧ ∀ i, z i = Δ ρ (𝒲 i)}
```

Read: `z` belongs to 𝔔(𝒲) if there exist a finite set `d` (so that the Hilbert space is ℂ^d)
and operators `ρ l`, one for each letter, such that every `ρ l` is positive semidefinite and
every coordinate `z i` is the Bargmann invariant of the word `𝒲 i`. Check that nothing more is
required, and that the dimension is not fixed. The definition of `𝔅` is the same with one more
condition, `(ρ l).trace = 1`. The set `𝔅dim 𝒲 n` (lines [65–67](Bargmann/Defs.lean#L65-L67)) is 𝔅⁽ⁿ⁾(𝒲) of App. D: the
same with matrices of size `n`.

**The incoherent set** (lines [73–77](Bargmann/Defs.lean#L73-L77), Eq. (6)).

```lean
def ℑ {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (U : Matrix.unitaryGroup d ℂ)
      (p : L → d → ℝ), (∀ l k, 0 ≤ p l k) ∧ (∀ l, ∑ k, p l k = 1) ∧
      ∀ i, z i = Δ (fun l => (U : Matrix d d ℂ) * diagonal (fun k => (p l k : ℂ)) *
        star (U : Matrix d d ℂ)) (𝒲 i)}
```

Read: there exist a finite set `d`, a unitary `U`, and numbers `p l k`, such that for each letter
`l` the numbers `p l k` are nonnegative and sum to one, and `z i` is the Bargmann invariant of the
word `𝒲 i` for the states σ_l = U diag(p l) U†. Check two points. First, there is one unitary `U`
for all letters: the states are diagonal in one common basis. Second, the size of `d` is not
constrained. The statement `incoherent_definition` proves that this set is the one given by the
formula of Eq. (6).

**The hull** (line [80](Bargmann/Defs.lean#L80)). `ℌ 𝒲` is `convexHull ℝ (ℑ 𝒲)`: the convex hull of ℑ(𝒲).

**The polytope of equal-output probabilities** (lines [86–90](Bargmann/Defs.lean#L86-L90), Eqs. (8) and (C1)).

```lean
def ℭ {L : Type} {ι : Type*} [Fintype L] [DecidableEq L] (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (q : (L → Λ) → ℝ),
      (∀ α, 0 ≤ q α) ∧ ∑ α, q α = 1 ∧
      ∀ i, z i = ∑ α ∈ univ.filter (fun α : L → Λ => ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, α a = α b),
        (q α : ℂ)}
```

Read: there exist a finite alphabet `Λ` and numbers `q α`, one for each assignment `α : L → Λ` of
an output to every letter, such that `q` is a probability distribution (nonnegative, summing to
one) and `z i` is the total probability of the assignments that give the same output to all the
letters of the word `𝒲 i`. An assignment `α` is a joint outcome of the random variables
(M_ℓ)_{ℓ ∈ L}, and `q` is their joint distribution, so that `z i` is
p(M_{ℓ₁} = ⋯ = M_{ℓₘ}).

**The vertices** (lines [96–97](Bargmann/Defs.lean#L96-L97) and [100](Bargmann/Defs.lean#L100), Theorem 1).

```lean
def vπ {L : Type} {ι : Type*} (𝒲 : ι → List L) (π : Setoid L) : ι → ℂ :=
  fun i => if ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, π a b then 1 else 0
```

A partition `π` of the letters is given as an equivalence relation (`Setoid L`): `π a b` means
that `a` and `b` lie in the same block. So `vπ 𝒲 π` has the coordinate 1 on the words whose
letters lie in a single block, and 0 on the others. `V 𝒲` is the set of all these vectors.

**The remaining definitions.**

| Lines | Lean | Paper | What to check |
|---|---|---|---|
| [104–105](Bargmann/Defs.lean#L104-L105) | `F ρ σ` | F(ρ,σ) = −Tr(ρσ) + Tr(ρ²σ) + Tr(ρσ²) − Tr(ρσρσ), App. E | The four traces and their signs. |
| [114](Bargmann/Defs.lean#L114) | `W_11_12_22` | 𝒲 = {(1,1),(1,2),(2,2)}, App. C | The three words, in this order, with the letters 1, 2 written `0`, `1`. |
| [117](Bargmann/Defs.lean#L117) | `W_1212_1122` | 𝒲 = {(1,2,1,2),(1,1,2,2)}, App. D | `z 0` is x = z₁₂₁₂ and `z 1` is y = z₁₁₂₂. |
| [120–121](Bargmann/Defs.lean#L120-L121) | `W_six` | The six-word scenario of App. C | The six words, in the order 1212, 1122, 1313, 1133, 2323, 2233. |

**Three modelling choices** to keep in mind while reading
(see also [section 4.4](#44-differences-in-the-way-the-statements-are-modelled)):

* Hilbert spaces are finite dimensional, and operators are matrices.
* A scenario is a family of words `𝒲 i` indexed by a set `ι`, and a point of ℂ^𝒲 is a function
  on `ι`. In the paper a scenario is a finite set of words.
* A partition of the letters is an equivalence relation.

### Step 2. The statements: `Challenge.lean`

Each statement comes with a comment that says, in words, which result of the paper it is. The
formal statement follows. For each one, check two things:

* **the hypotheses** are those of the paper and no more. An extra hypothesis that can never hold
  would make the theorem empty;
* **the conclusion** is the claim of the paper.

*A worked example: Theorem 1* (lines [144–148](Challenge.lean#L144-L148)).

```lean
theorem thm_main {L : Type} {ι : Type*} [Fintype L] [DecidableEq L] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (hsimple : ∀ i, (𝒲 i).Nodup) :
    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) ∧ (V 𝒲).Finite ∧
      (∀ v ∈ V 𝒲, ∀ i, v i = 0 ∨ v i = 1) ∧ (ℌ 𝒲).extremePoints ℝ = V 𝒲 := by
  sorry
```

* `{L : Type} {ι : Type*} [Fintype L] [DecidableEq L]`: let `L` be a finite set (the letters) and
  `ι` a set (the indices of the words).
* `(𝒲 : ι → List L)`: let 𝒲 be a scenario.
* `(hne : ∀ i, 𝒲 i ≠ [])`: no word is empty.
* `(hsimple : ∀ i, (𝒲 i).Nodup)`: every word is simple.
* After the colon, the conclusion is made of five claims joined by `∧`: ℌ(𝒲) = ℭ(𝒲); ℌ(𝒲) is the
  convex hull of the vectors v_π; there are finitely many of them; each of their coordinates is 0
  or 1; and they are exactly the extreme points of ℌ(𝒲).
* `:= by sorry`: the proof is not in this file.

So the hypotheses are exactly "every word is simple", and the conclusion is Theorem 1 of the
paper, with the description of the extreme points added.

*All the statements.* The table lists what to compare with the paper.

| Lines | Statement | Hypotheses, in words | Conclusion, in words |
|---|---|---|---|
| [55–59](Challenge.lean#L55-L59) | `bargmann_examples` | None: any operators, any letters a, b, c. | Δ on the words (a), (a,b), (a,b,c) is Tr(ρ_a), Tr(ρ_a ρ_b), Tr(ρ_a ρ_b ρ_c). |
| [68–73](Challenge.lean#L68-L73) | `incoherent_definition` | No word is empty. | z ∈ ℑ(𝒲) if and only if z_w = ∑_λ p^(ℓ₁)_λ ⋯ p^(ℓₘ)_λ for some probability distributions p^(ℓ) on a finite alphabet. |
| [82–85](Challenge.lean#L82-L85) | `hull_chain` | None: every scenario. | The three inclusions of Eq. (7). |
| [95–99](Challenge.lean#L95-L99) | `appA_convex_cone` | All words have the same length m ≥ 1 (`hm`, `hlen`). | 𝔔(𝒲) is convex; it is closed under multiplication by t ≥ 0; it contains 0; Conv[𝔔(𝒲)] = 𝔔(𝒲). |
| [107–110](Challenge.lean#L107-L110) | `appA_pointed` | The same, and for every letter ℓ the word (ℓ,…,ℓ) of length m is in the scenario (`hrep`). | If z and −z are in 𝔔(𝒲), then z = 0. |
| [120–124](Challenge.lean#L120-L124) | `appB_star_shaped` | Finitely many letters; all words have the same length m ≥ 1; every word contains two distinct letters (`hdist`). | 0 ∈ 𝔅(𝒲), and ν z ∈ 𝔅(𝒲) for all z ∈ 𝔅(𝒲) and 0 ≤ ν ≤ 1. |
| [131–133](Challenge.lean#L131-L133) | `appB_hadamard` | None on the scenario; z₁, z₂ ∈ 𝔅(𝒲). | The entrywise product of z₁ and z₂ is in 𝔅(𝒲). |
| [144–148](Challenge.lean#L144-L148) | `thm_main` | Finitely many letters; no empty word; every word is simple. | See the worked example above. |
| [157–161](Challenge.lean#L157-L161) | `C_eq_polytope_subset_H` | Finitely many letters; no empty word. Repeated letters are allowed. | ℭ(𝒲) = conv{v_π}; the v_π are finitely many 0/1 vectors; they are the extreme points of ℭ(𝒲); ℭ(𝒲) ⊆ ℌ(𝒲). |
| [170–176](Challenge.lean#L170-L176) | `prop_uniform_multiplicity` | Every word of length ≥ 2 contains two distinct letters (`hdist`); there are numbers k_ℓ ≥ 1 (`hk`) such that every letter ℓ occurs exactly k_ℓ times in every word of length ≥ 2 that contains it (`hcount`). | ℌ(𝒲) = ℭ(𝒲) = conv{v_π}. |
| [185–189](Challenge.lean#L185-L189) | `split_relaxation` | `split` is a family of simple words over a new finite alphabet L′ (`hnd`), and a map f : L′ → L turns each of them, letter by letter, into the corresponding word of 𝒲 (`hmap`). | ℌ(𝒲) ⊆ ℭ(𝒲_split), and ℭ(𝒲_split) = conv{v_π}. |
| [197–201](Challenge.lean#L197-L201) | `split_exists` | Finitely many letters; no empty word; all words have length at most N. | Such a relabelling exists, with the new letters (ℓ, j), j < N, of the paper. `Prod.fst` is the map (ℓ, j) ↦ ℓ. |
| [209–212](Challenge.lean#L209-L212) | `midpoint_example` | None. | For 𝒲 = {(1,1),(1,2),(2,2)}: (1,½,1) ∈ ℌ(𝒲), (1,½,1) ∈ 𝔅(𝒲), (1,½,1) ∉ ℑ(𝒲). |
| [223–231](Challenge.lean#L223-L231) | `six_word_example` | None. | For the six-word scenario: ℌ(𝒲) = ℭ(𝒲); ℭ(𝒲) is the convex hull of the five listed points; these are exactly its extreme points; on ℭ(𝒲), z₁₁₂₂ + z₁₁₃₃ − z₂₂₃₃ ≤ 1 with its two sign permutations, and z₁₂₁₂ = z₁₁₂₂, z₁₃₁₃ = z₁₁₃₃, z₂₃₂₃ = z₂₂₃₃. |
| [244–249](Challenge.lean#L244-L249) | `appD_quantum_set` | None. | For 𝒲 = {(1,2,1,2),(1,1,2,2)}: 𝔅(𝒲) is the set of real pairs (x, y) with 0 ≤ y² ≤ x ≤ y ≤ 1; 𝔅(𝒲) = 𝔅⁽²⁾(𝒲); 𝔔(𝒲) = {t z : t ≥ 0, z ∈ 𝔅(𝒲)}. |
| [261–267](Challenge.lean#L261-L267) | `appE_valid_on_hull` | Finitely many letters; no empty word; every word is simple; four of the words are (1,4), (1,4,2), (1,4,3), (1,4,2,3), for four letters called l₁, l₂, l₃, l₄. | −z₁₄ + z₁₄₂ + z₁₄₃ − z₁₄₂₃ ≤ 0 for every z ∈ ℌ(𝒲). |
| [275–278](Challenge.lean#L275-L278) | `appE_functional` | None: any two matrices ρ, σ. | For (ρ₁,ρ₂,ρ₃,ρ₄) = (ρ,ρ,σ,σ): −Δ(ρ₁₄) + Δ(ρ₁₄₂) + Δ(ρ₁₄₃) − Δ(ρ₁₄₂₃) = F(ρ,σ). The letters 1, 2, 3, 4 are written `0`, `1`, `2`, `3`. |
| [289–296](Challenge.lean#L289-L296) | `prop_fourth_order` | ρ and σ are positive semidefinite with trace one, in any finite dimension. | F(ρ,σ) is real; F(ρ,σ) ≤ 1/4; and the chain F ≤ Tr(σρ²) − Tr(σρ)² ≤ Tr(ρσ)(1 − Tr(ρσ)) ≤ 1/4 displayed in the proof. |
| [303–309](Challenge.lean#L303-L309) | `prop_fourth_order_equality` | None. | The matrices of \|0⟩⟨0\| and \|+⟩⟨+\| are states, and F(\|0⟩⟨0\|, \|+⟩⟨+\|) = 1/4. |

*Two remarks on the hypotheses.* The hypothesis "no word is empty" (`hne`) excludes the empty
word, which the paper does not consider: its words have length m ≥ 1. And the hypotheses of the
general statements can all be satisfied: Proposition 2 is applied in this repository to the
six-word scenario, the relaxation is applied to the relabelling built in `split_exists`, and the
hypotheses of the other statements only ask for words of equal length, for simple words, or for
states.

### Step 3. Confirm that the machine checked these very files

1. Open [`comparator.json`](comparator.json). It lists the 19 names of the
   statements and the three permitted axioms. This is all that the comparator is told.
2. Run `./verify.sh` ([section 6](#6-how-to-run-the-checks-yourself)), or open
   [`logs/verification.log`](logs/verification.log). The log starts with the SHA-256 hashes of
   the checked files. Compare them with the output of
   `sha256sum Challenge.lean Bargmann/Defs.lean` on your copy.
3. In the log, look for the line `Your solution is okay!` and for
   `exit code of 'lake comparator --paranoid': 0`. Part 2 of the log lists the axioms used by
   each statement.

## 4. Lean proofs and written proofs

This section compares each formal proof with the proof written in the paper (version of
29 November 2026). The comparison was made by reading the two side by side. It is not something a
machine can certify, and it does not affect what is certified. The header comment of each file of
`Bargmann/` gives the correspondence in more detail, lemma by lemma.

### 4.1 Summary

* **Every formal proof follows the argument of the written proof.** No result is proved by a
  route that is significantly different from the one in the paper.
* **The differences that remain are of four kinds.** They are all listed in
  [section 4.2](#42-every-difference-result-by-result).
  1. *Details that the paper leaves to the reader, and that Lean must spell out.* Examples: that
     U diag(p) U† is a state; y ≤ 1 and Tr(σ²) ≤ 1 in App. D; the check of the fourth-order
     inequality on the vertices in App. E.
  2. *Steps that are organized or read differently, with the same idea.* The functional f of
     App. A is used term by term. The computation displayed in the proof of Theorem 1 is read as
     a statement about ℭ(𝒲), and the alphabet is not fixed in advance. The vertices of the
     six-word example are found from the partitions of the letters. The qubit state of App. D
     is chosen explicitly for each point. The diagonal terms are not separated in Proposition 4.
  3. *Two statements that are slightly more general than those of the paper:* the relaxation of
     App. C, for every relabelling into simple words, and the validity of the fourth-order
     inequality, for every simple-word scenario that contains its four words.
  4. *One part of a written proof that has no formal counterpart:* the second derivation of
     App. D, in Bloch coordinates.
* **Some claims that the paper states without proof are proved here.** They are listed in
  [section 4.3](#43-claims-that-the-paper-states-without-proof-and-that-are-proved-here).

### 4.2 Every difference, result by result

**Eq. (7), the chain of hulls** (`hull_chain`; file `Bargmann/Chain.lean`).
Same argument as in the main text: incoherent states are normalized states, normalized states are
positive operators, and convex hulls preserve inclusions.

* *Difference.* One verification is added: U diag(p) U† is positive semidefinite and has unit
  trace when p is a probability distribution. The paper takes this as evident.

**App. A, convex cone** (`appA_convex_cone`; `Bargmann/Geometry.lean`).
Same constructions: ϱ_ℓ = α^{1/m} ρ_ℓ ⊕ (1−α)^{1/m} σ_ℓ for convexity, and λ^{1/m} ρ_ℓ for the
cone property.

* *Differences.* None in the argument. The direct sum is a block-diagonal matrix. The identity
  Tr ∏(a ρ_{ℓᵢ} ⊕ b σ_{ℓᵢ}) = aᵐ Tr ∏ρ_{ℓᵢ} + bᵐ Tr ∏σ_{ℓᵢ}, which the paper displays, is
  proved. The claim 0 ∈ 𝔔(𝒲), which the paper states without proof, is realized by the zero
  operators.

**App. A, pointed cone** (`appA_pointed`; `Bargmann/Geometry.lean`, `Bargmann/Spectral.lean`).
Same argument through the spectrum: Tr(ρ_ℓᵐ) = ∑ λᵐ over the eigenvalues λ ≥ 0 of ρ_ℓ, which is
nonnegative, and which vanishes only if ρ_ℓ = 0.

* *Difference.* The paper adds the coordinates of the words (ℓ,…,ℓ) into one functional
  f(z) = ∑_ℓ z_(ℓ,…,ℓ), and argues that f ≥ 0 on the cone and that f(z) = 0 only for z = 0. The
  Lean proof uses each term of this sum on its own: if z and −z both lie in the cone, then
  z_(ℓ,…,ℓ) = Tr(ρ_ℓᵐ) = 0 for each ℓ, hence ρ_ℓ = 0 for each ℓ, hence z = 0. The idea is the
  same. No sum over the letters is formed, so the set of letters need not be finite.

**App. B, star-shapedness** (`appB_star_shaped`; `Bargmann/Geometry.lean`).
Same construction: ϱ_ℓ = ν^{1/m} ρ_ℓ ⊕ (1−ν^{1/m}) |ℓ⟩⟨ℓ|.

* *Differences.* None in the argument. The claim 0 ∈ 𝔅(𝒲), which the paper notes without proof,
  is realized by the basis states ρ_ℓ = |ℓ⟩⟨ℓ|.

**App. B, Hadamard products** (`appB_hadamard`; `Bargmann/Geometry.lean`).
Same construction: ϱ_ℓ = ρ_ℓ ⊗ σ_ℓ, with Tr ∏(ρ_{ℓᵢ} ⊗ σ_{ℓᵢ}) = Tr ∏ρ_{ℓᵢ} · Tr ∏σ_{ℓᵢ}.

* *Differences.* None.

**Theorem 1** (`thm_main`; `Bargmann/Basic.lean`, `Bargmann/MainTheorem.lean`).
The Lean proof follows the written proof step by step.

1. ℭ(𝒲) is convex: the mixture of two joint distributions, supported on two disjoint copies
   Λ ⊔ Λ′ of their alphabets (`convex_C`).
2. ℭ(𝒲) = conv{λ_α} = conv{v_π} for every scenario: every joint distribution is a mixture of
   deterministic assignments (`C_eq_convexHull_V`).
3. For simple words ℑ(𝒲) ⊆ ℭ(𝒲): the weights q_α = ∏_ℓ p^(ℓ)_α(ℓ) and the computation displayed
   in the paper (`indep_mem_C`, `I_subset_C_of_simple`). As in the paper, this is the only step
   that uses that the words are simple.
4. v_π ∈ ℑ(𝒲) for every scenario: delta distributions (`V_subset_I`).
5. Steps 1 and 3 give ℌ(𝒲) ⊆ ℭ(𝒲), and steps 2 and 4 give the converse (`main_theorem`).

* *Difference (a), a reading of step 3.* The paper concludes the displayed computation with
  "z = ∑_α q_α λ_α, therefore z ∈ conv{λ_α}". The Lean proof reads the same computation as "z is
  the vector of equal-output probabilities of the product distribution q", that is, z ∈ ℭ(𝒲).
  The two readings agree by step 2.
* *Difference (b), the alphabet.* The paper first fixes the alphabet Λ = {1,…,|L|} "without loss
  of generality", with a citation, and later lets Λ label the incoherent basis, of arbitrary
  size. In Lean, ℭ(𝒲) is defined with alphabets of arbitrary finite size from the start, and
  step 2 shows that the size does not matter: every λ_α is a v_π, and every v_π is the λ_α of an
  assignment with values in L itself. So this "without loss of generality" is proved.
* *Difference (c), an addition.* The Lean statement also says that the extreme points of the
  polytope are exactly the v_π. The paper states this in the main text without proof. The Lean
  proof is the standard one: a 0/1 point of a subset of the cube [0,1]^𝒲 is an extreme point of
  that subset.

**App. C, arbitrary scenarios** (`C_eq_polytope_subset_H`).
These are steps 1, 2 and 4 above, which do not use simple words, and the same addition on the
extreme points.

* *Differences.* None beyond (b) and (c).

**Proposition 2** (`prop_uniform_multiplicity`; `Bargmann/RepeatedLetters.lean`).
Same construction: the enlarged alphabet Λ ⊔ {⋆_ℓ : ℓ ∈ L}, the distributions
q^(ℓ)_λ = (p^(ℓ)_λ)^{k_ℓ} with the remaining mass on ⋆_ℓ, and independent random variables with
these laws. Words of length one are treated separately, as in the paper.

* *Differences.* None in the argument. The inequality 1 − ∑_λ (p^(ℓ)_λ)^{k_ℓ} ≥ 0, which the
  paper states, is proved.

**App. C, the relaxation ℌ(𝒲) ⊆ ℭ(𝒲_split)** (`split_relaxation`, `split_exists`;
`Bargmann/RepeatedLetters.lean`, `Bargmann/Split.lean`).
Same argument: independent random variables M_(ℓ,j) with law p^(ℓ), and the convexity of
ℭ(𝒲_split).

* *Difference (a), generality.* `split_relaxation` holds for every relabelling of the words into
  simple words, which is slightly more general than the 𝒲_split of the paper.
* *Difference (b), a construction.* The paper describes 𝒲_split in words. `split_exists`
  constructs it (the j-th occurrence of ℓ in a word becomes the letter (ℓ, j)) and proves that
  the new words are simple and that forgetting j gives back the original words. The paper takes
  both facts for granted. A bound N on the lengths of the words is assumed, so that the new
  alphabet is finite.

**App. C, the midpoint example** (`midpoint_example`; `Bargmann/Examples.lean`).
(1,½,1) ∈ ℌ(𝒲) is proved as in the paper: it is the midpoint of the incoherent points (1,0,1)
and (1,1,1).

* *Difference.* The paper states the other two claims without proof. Here (1,½,1) ∈ 𝔅(𝒲) is
  realized by the pure states |0⟩⟨0| and |+⟩⟨+|, whose overlap is ½. And (1,½,1) ∉ ℑ(𝒲) because
  ∑_λ (p_λ)² = 1 forces a probability distribution to be a point mass, so that
  z₁₂ = ∑_λ p^(1)_λ p^(2)_λ would be 0 or 1.

**App. C, the six-word example** (`six_word_example`; `Bargmann/Examples.lean`).
ℌ(𝒲) = ℭ(𝒲) by Proposition 2 with k_ℓ = 2, as in the paper.

* *Difference (a), the vertices.* The paper starts from the 2⁶ points with entries 0/1 and
  discards those that violate the transitivity of equality, with two examples. The Lean proof
  reaches the same five points from the other end: ℭ(𝒲) = conv{v_π}, and the vectors v_π are
  computed for all assignments of the three letters. The transitivity of equality is what leaves
  five patterns only. The criterion is the same. It is organized by the partitions of the letters
  instead of by the 0/1 points.
* *Difference (b).* The paper states the inequalities and the equalities without proof. Here
  they are checked on the five vertices and extended to the polytope by convexity.

**App. D, the inclusion "⊆" of Eq. (D1)** (`appD_quantum_set`; `Bargmann/AppD.lean`,
`Bargmann/Spectral.lean`).
The Lean proof follows the first derivation of the paper step by step.

1. Pass to the eigenbasis of ρ₁: ρ₁ = diag(λ) with 0 ≤ λᵢ ≤ 1, and σ is ρ₂ in that basis.
2. Expand: x = ∑ λᵢ λⱼ |σᵢⱼ|² and y = ∑ λᵢ² |σᵢⱼ|².
3. y − x = ½ ∑ (λᵢ − λⱼ)² |σᵢⱼ|² ≥ 0.
4. The matrix Mᵢⱼ = |σᵢⱼ|² is positive semidefinite by the Schur product theorem, because
   M = σ ⊙ σ*.
5. Hence M is a Gram matrix, Mᵢⱼ = ⟨vᵢ|vⱼ⟩.
6. The Cauchy–Schwarz inequality for the vectors ∑ λᵢ vᵢ and ∑ vⱼ.
7. With λᵢ² ≤ λᵢ and ∑ |σᵢⱼ|² = Tr(σ²) ≤ 1, this gives y² ≤ x.

The Schur product theorem and the Cauchy–Schwarz inequality are those of Mathlib.

* *Difference (a).* The paper writes "x ≤ y ≤ 1" and gives the argument for x ≤ y. Here y ≤ 1 is
  obtained from y ≤ ∑ |σᵢⱼ|² = Tr(σ²) ≤ 1.
* *Difference (b).* The paper uses Tr(σ²) ≤ 1 as known. Here it is derived from σ² ≤ σ.
* *Difference (c).* In step 4 the complex conjugate σ* is written as the transpose σᵀ. The two
  agree because σ is Hermitian.
* *Difference (d).* The paper treats x and y as real numbers from the start. In Lean the
  coordinates are complex numbers, and the statement that their imaginary parts vanish is part of
  what is proved.
* *Not formalized.* The paper then proves the inclusion "⊆" a second time for qubits, by an
  explicit computation in Bloch coordinates (the formulas for Δ(ρ₁₁₂₂) and Δ(ρ₁₂₁₂) in terms of
  r, s, θ, and the factorization of 64(x − y²)). This second computation has no formal
  counterpart. Its conclusion is the case d = 2 of the inclusion above, which is proved in every
  dimension.

**App. D, the inclusion "⊇" and 𝔅(𝒲) = 𝔅⁽²⁾(𝒲)** (`appD_quantum_set`; `Bargmann/AppD.lean`).
The states are those of the paper: ρ₁ = |0⟩⟨0| and a real qubit state ρ₂.

* *Difference.* The paper writes ρ₂ = ½(𝟙 + s sin θ X + s cos θ Z) and argues that, for fixed
  p = ⟨0|ρ₂|0⟩, the value y runs over the whole interval [x, √x]. The Lean proof writes the same
  state with its entries, ρ₂ = [[p, c], [c, 1−p]], where p = ½(1 + s cos θ) and c = ½ s sin θ.
  For a given point (x, y) of the region it takes p = √x and c = √(y − x), and checks directly
  that this matrix is positive semidefinite, which in the paper is the condition s ≤ 1. The
  argument "y takes every value" is replaced by this explicit choice.

**App. D, 𝔔(𝒲) = Cone[𝔅(𝒲)]** (`appD_quantum_set`; `Bargmann/AppD.lean`).
Same argument: rescale each operator by its trace, and if a trace vanishes both invariants
vanish.

* *Differences.* None in the argument. That a positive semidefinite operator with zero trace is
  zero, and the converse inclusion, which "holds trivially" in the paper, are proved.

**App. E, validity of the fourth-order inequality on ℌ(𝒲)** (`appE_valid_on_hull`;
`Bargmann/AppE.lean`).
Same argument: the words are simple, so ℌ(𝒲) = ℭ(𝒲) = conv{v_π} by Theorem 1, and the
inequality holds on this polytope.

* *Difference.* The paper takes the validity of the inequality on the polytope from the main
  text, where it is introduced as one of the inequalities bounding ℭ(𝒲), and gives no
  computation. Here it is checked on the vertices: on v_π the left-hand side equals
  −a(1−b)(1−c), where a, b, c ∈ {0,1} say whether the letters 4, 2, 3 lie in the block of the
  letter 1. A linear inequality that holds on the vertices holds on their convex hull.
* *Statement.* The Lean statement holds for every simple-word scenario that contains the four
  words, not only for the scenario of the main text.

**App. E, the functional F** (`appE_functional`; `Bargmann/AppE.lean`).
The paper states without proof that the left-hand side of the inequality is F(ρ,σ) for tuples
(ρ,ρ,σ,σ). The Lean proof is the direct substitution, with Tr(ρσρ) = Tr(ρ²σ).

**Proposition 4** (`prop_fourth_order`; `Bargmann/AppE.lean`, `Bargmann/Spectral.lean`).
Same computation: in the eigenbasis of ρ, with sᵢ = σᵢᵢ and μ = Tr(ρσ), the entries of σ satisfy
the bound |σᵢⱼ|² ≤ sᵢ sⱼ, hence F ≤ Tr(σρ²) − μ² ≤ Tr(σρ) − μ² = μ(1−μ) ≤ 1/4.

* *Difference.* The paper splits the double sum ∑ λᵢ(1−λⱼ)|σᵢⱼ|² into its diagonal terms
  i = j and the rest, and bounds the off-diagonal terms. The Lean proof bounds all the terms at
  once by |σᵢⱼ|² ≤ sᵢ sⱼ, which is an equality for i = j. The resulting bound is the same.
* *A note on the comments in the code.* The comments on Proposition 4 in `Challenge.lean`,
  `Solution.lean` and `Bargmann/AppE.lean` name a second difference: a reduction to pure ρ that
  the written proof announces and that the Lean proof does not make. They refer to an earlier
  draft, whose proof opened with "take ρ pure without loss of generality". The paper does not
  contain this sentence: its proof treats an arbitrary state ρ, as the Lean proof does. The
  comments are left as they were, so that these three files remain, byte for byte, the files
  whose hashes are recorded in the logs.
* *Additions.* That F(ρ,σ) is a real number is part of the Lean statement. The three facts that
  the paper uses without proof are proved: |σᵢⱼ|² ≤ sᵢ sⱼ for a positive semidefinite σ, ρ² ≤ ρ
  for a state, and Tr(XY) ≥ 0 for positive semidefinite X and Y.

**Proposition 4, equality** (`prop_fourth_order_equality`; `Bargmann/AppE.lean`).
The paper states the equality case without proof. The Lean proof is a direct computation with
2×2 matrices.

**The two checks of the definitions** (`bargmann_examples`, `incoherent_definition`;
`Bargmann/Basic.lean`).
There is nothing to compare. The first unfolds the definition of Δ. The second is the formula of
Eq. (6), which the paper gives with the definition of ℑ(𝒲), without proof.

### 4.3 Claims that the paper states without proof, and that are proved here

*Claims that are part of the 19 certified statements.*

| Claim | Where the paper states it | Lean statement |
|---|---|---|
| For incoherent tuples, z_w = ∑_λ ∏ᵢ p^(ℓᵢ)_λ | Main text, Eq. (6), with the definition of ℑ(𝒲) | `incoherent_definition` |
| The extreme points of the polytope ℭ(𝒲) are exactly the deterministic assignments v_π | Main text ("a convex set whose extreme points are deterministic assignments") and App. C | `C_eq_polytope_subset_H`, `thm_main` |
| 0 ∈ 𝔔(𝒲) | App. A ("Note that 0 ∈ 𝔔(𝒲) for every scenario") | `appA_convex_cone`, for the scenarios of App. A. The lemma `zero_mem_Q` of the library proves it for every scenario without the empty word |
| 0 ∈ 𝔅(𝒲) when every word contains two distinct letters | App. B ("First, note that …") | `appB_star_shaped` |
| For arbitrary scenarios ℭ(𝒲) ⊆ ℌ(𝒲) | App. C, after the proof of Theorem 1 ("the same argument still gives") | `C_eq_polytope_subset_H` |
| 𝒲_split is a simple-word scenario, and forgetting the index j gives back 𝒲 | App. C, implicit in the description of 𝒲_split | `split_exists` |
| (1,½,1) ∈ 𝔅(𝒲) and (1,½,1) ∉ ℑ(𝒲) for 𝒲 = {(1,1),(1,2),(2,2)} | App. C | `midpoint_example` |
| The six-word scenario satisfies the hypotheses of Proposition 2 with k_ℓ = 2 | App. C | `six_word_example` |
| The five listed points are exactly the extreme points of ℭ(𝒲) for the six-word scenario | App. C ("Proceeding in this manner we see that the allowed points are") | `six_word_example` |
| z₁₁₂₂ + z₁₁₃₃ − z₂₂₃₃ ≤ 1, its two sign permutations, and z_ℓℓ′ℓℓ′ = z_ℓℓℓ′ℓ′ hold on that polytope | App. C | `six_word_example` |
| The points of 𝔅(𝒲) for the two-word scenario are real | App. D (the set is described in ℝ²) | `appD_quantum_set` |
| y ≤ 1 | App. D ("from which we conclude x ≤ y ≤ 1") | `appD_quantum_set` |
| The fourth-order inequality holds on the polytope ℭ(𝒲) | App. E, which takes it from the main text | `appE_valid_on_hull` |
| For tuples (ρ,ρ,σ,σ) the left-hand side of the inequality is F(ρ,σ) | App. E | `appE_functional` |
| F(ρ,σ) is a real number | Implicit in Proposition 4 | `prop_fourth_order` |
| F = 1/4 for ρ = \|0⟩⟨0\| and σ = \|+⟩⟨+\| | Proposition 4 ("one attains that value") | `prop_fourth_order_equality` |

*Steps that the written proofs use without proof.* They are proved in the library. They are
checked by the same kernels as everything else, but their statements are in the files of
`Bargmann/`, not in `Challenge.lean`.

| Step | Where the paper uses it | Lemma of the library |
|---|---|---|
| U diag(p) U† is a state when p is a probability distribution | Main text, before Eq. (7) | `posSemidef_conj_diagonal`, `trace_conj_diagonal` (`Chain.lean`) |
| Bargmann invariants do not change under a common unitary | App. D and App. E (passage to an eigenbasis) | `bargmann_conj` (`Basic.lean`), `exists_eigenbasis` (`Spectral.lean`) |
| λ_α depends on α only through the partition of L into the fibres of α, and equals v_π | App. C | `vα_eq_vπ_ker`, `vπ_eq_vα` (`Basic.lean`) |
| The alphabet can be taken to be {1,…,\|L\|} without loss of generality | App. C, with a citation | `C_eq_convexHull_V`, `vπ_eq_vα` (`Basic.lean`) |
| The mixture q of two joint distributions is normalized and nonnegative | App. C ("It is immediate that") | inside `convex_C` (`Basic.lean`) |
| Every joint distribution is a convex mixture of deterministic assignments | App. C | `C_eq_convexHull_V` (`Basic.lean`) |
| 1 − ∑_λ (p^(ℓ)_λ)^{k_ℓ} ≥ 0 | Proposition 2 | inside `uniform_multiplicity` (`RepeatedLetters.lean`) |
| The eigenvalues of a state lie in [0,1] | App. D, App. E | `eigenvalues_le_one` (`Spectral.lean`) |
| Tr(σ²) ≤ 1 for a state σ | App. D | inside `mem_regionD_of_density` (`AppD.lean`), from `sub_sq_posSemidef` |
| The matrix (\|σᵢⱼ\|²) is positive semidefinite, and a positive semidefinite matrix is a Gram matrix | App. D, text and footnote | `PosSemidef.normSq_posSemidef`, `PosSemidef.exists_gram` (`AppD.lean`) |
| A positive semidefinite operator with zero trace vanishes, so that both invariants vanish | App. D, the cone | inside `Q_W_1212_1122_eq_cone` (`AppD.lean`) |
| The expansions of the traces in the eigenbasis of ρ | App. D, App. E ("a direct expansion gives") | `trace_diagonal_mul_diagonal_mul`, `trace_diagonal_mul_mul`, `trace_mul_self_eq_sum_normSq` (`Spectral.lean`) |
| \|σᵢⱼ\|² ≤ σᵢᵢ σⱼⱼ for a positive semidefinite σ | Proposition 4 | `PosSemidef.normSq_le` (`AppE.lean`) |
| ρ² ≤ ρ for a state ρ, and Tr(XY) ≥ 0 for positive semidefinite X, Y | Proposition 4 | `sub_sq_posSemidef`, `trace_mul_nonneg` (`Spectral.lean`) |
| The traces of products of direct sums and of tensor products | App. A, App. B (displayed) | `bargmann_fromBlocks`, `bargmann_kronecker` (`Geometry.lean`) |

### 4.4 Differences in the way the statements are modelled

These are not differences between proofs. They are choices made when writing the definitions and
the statements, and a reader of [section 3](#3-step-by-step-the-lines-a-human-must-check) should
know them.

* **Scenarios.** In the paper a scenario is a finite set of words, and L is the set of letters
  that appear in them. In Lean a scenario is a family of words `𝒲 : ι → List L` indexed by a set
  `ι`. The index set may be infinite, a word may be listed twice, and `L` may contain letters
  that appear in no word. The statements therefore cover the scenarios of the paper and somewhat
  more. The paper also assumes that a scenario contains at most one word of each class of
  cyclically equivalent words. No Lean statement needs this assumption.
* **Finiteness.** Statements that need finitely many letters say so (`[Fintype L]`). The chain
  of hulls, App. A and the Hadamard product do not need it.
* **Hilbert spaces** are finite dimensional: ℂ^d for a finite set `d`, with operators as
  matrices. The sets 𝔔(𝒲), 𝔅(𝒲) and ℑ(𝒲) range over all finite `d`.
* **Partitions** of L are equivalence relations on L.
* **Real and complex numbers.** The points are complex vectors. "x is real and x ≤ c" is written
  with the imaginary and the real part (`x.im = 0`, `x.re ≤ c`).
* **The empty word**, which the paper does not consider, is excluded by a hypothesis (`hne`)
  where a statement needs it.
* **Numbering.** In the example scenarios, letters and coordinates are numbered from 0.

## 5. What is not covered

* **Proposition 3 (complete scenarios).** The paper quotes it from other works. It is not part
  of this certificate.
* **Statements of the main text that are not proved in the appendices.** For example: the
  non-convexity of 𝔔(𝒲) for 𝒲 = {(1),(2),(1,2)}; the statement that, with repeated letters,
  ℌ(𝒲) can be strictly larger than ℭ(𝒲) and need not be a polytope; the remark that a scenario
  admits a linear witness of set coherence if and only if the closures of ℌ(𝒲) and Conv[𝔅(𝒲)]
  differ; the facet-defining property of the inequalities; and the families of states of Fig. 2.
  A formal treatment of scenarios with repeated letters beyond Proposition 2 and the relaxation
  of App. C, and of linear witnesses, is left for future work.
* **Within the appendices.**
  * App. D: the second derivation of the inclusion "⊆", for qubits in Bloch coordinates. Its
    conclusion is covered, as the case d = 2 of the first derivation.
  * App. C: the remark that Proposition 2 applies to a scenario that consists exactly of the
    words (ℓ,ℓ,ℓ′,ℓ′) and (ℓ,ℓ′,ℓ,ℓ′) is formalized for three letters only (this is the six-word
    example).
  * App. C, the six-word example: Lean proves that the listed inequalities and equalities hold on
    the polytope, and that the five points are its extreme points. It does not prove that these
    constraints, together with z ≥ 0, describe the polytope completely.
  * App. E: Lean proves that the fourth-order inequality is valid. It does not prove that it is
    facet-defining for the scenario of the main text.
* **Infinite-dimensional Hilbert spaces.** All statements concern finite dimensions, as in the
  paper.

## 6. How to run the checks yourself

Requirements: Linux, [elan](https://github.com/leanprover/elan) (it installs the Lean version
named in `lean-toolchain`), `git`, `python3`, and `bubblewrap` (the sandbox used by Lean's
checking commands; on Debian or Ubuntu: `sudo apt-get install bubblewrap`).

```
git clone https://github.com/rafunds3d/BargmannScenariosLean.git
cd BargmannScenariosLean
lake exe cache get             # download compiled Mathlib (otherwise Lake compiles it, which takes hours)
lake build                     # optional: compiles the library and Solution.lean
./verify.sh                    # questions 1, 3 and 5; writes verification.log; about five minutes
./scripts/negative_tests.sh    # "testing the test": each of the three corrupted copies must be rejected
./scripts/library_axioms.sh    # question 1 for every theorem and lemma of the library
./scripts/library_check.sh     # question 5 for the whole library, not only the 19 statements
./scripts/sorry_demo.sh        # a toy example: why "it compiles" is not a certificate
```

Exit code 0 of `lake comparator` or `lake check` means accepted, 1 means rejected, and 2 means
that the check could not start (usually because `bwrap` is missing).

Notes.

* If a script is not executable in your copy ("Permission denied"), run it with `bash`, for
  example `bash verify.sh`.
* The checks build and run the code inside a sandbox, which needs `bubblewrap` with unprivileged
  user namespaces (the default on most Linux distributions).
* The build prints one advisory for each imported Mathlib file ("… is designed for use with the
  module system; consider adding `module` …"). It is harmless, and `verify.sh` leaves it out of
  the log. Building `Challenge.lean` prints 19 warnings "declaration uses `sorry`".
  They are expected: that file contains no proofs.
* `./verify.sh --full` adds `lake check --paranoid` for every declaration of every imported
  Mathlib file, used here or not (about 370 000 declarations). It takes about an hour and needs
  more than 16 GB of memory. It is not part of the certificate, and it was not run on the present
  files. `./scripts/library_check.sh` replays everything that this library uses.
* If you change a statement: `Solution.lean`, `comparator.json` and `scripts/PrintAxioms.lean`
  are generated from `Challenge.lean` by `python3 scripts/make_solution.py`. Run that script, then
  `./verify.sh`. If a statement no longer matches its proof, the build of `Solution.lean` fails,
  which is the intended behaviour.

## 7. What was run, and the results

All runs were made on 29 November 2026 with Lean 4.36.0 and Mathlib v4.36.0, by the AI system that
wrote the code, in a disposable Linux cloud machine (x86-64, 4 cores, 16 GB). They were made in a
fresh copy of the files of this repository, to which only the Mathlib packages with their
compiled files had been added. Please repeat them on your own machine before relying on them.

| Question | Check | Result | Evidence |
|---|---|---|---|
| 1. The assumptions | The axioms used by each of the 19 statements, and by each of the 123 theorems and lemmas of the library. | Only `propext`, `Quot.sound`, `Classical.choice`. No `sorry`, no added axiom. | [`logs/verification.log`](logs/verification.log) (part 2), [`logs/library_axioms.log`](logs/library_axioms.log) |
| 2. The words | All definitions used by the statements are in one file. Two statements test the definitions against the formulas of the paper. | To be read by a human: [step 1](#step-1-the-definitions-bargmanndefslean). | [`Bargmann/Defs.lean`](Bargmann/Defs.lean) |
| 3. The question | `lake comparator`: the theorems of `Solution.lean` are identical to those of `Challenge.lean`, including the definitions they use; only the three axioms; the proofs are accepted. | "Your solution is okay!", exit code 0. To be read by a human: [step 2](#step-2-the-statements-challengelean). | [`logs/verification.log`](logs/verification.log) (part 1) |
| 3′. Testing the test | Three deliberately wrong copies of `Solution.lean`: a changed hypothesis, a proof replaced by `sorry`, and a definition silently replaced by another one. | All three are rejected. | [`logs/negative_tests.log`](logs/negative_tests.log) |
| 4. The run | One script, pinned versions, a sandbox, and the hashes of the checked files in the log. | Log included. | [`verify.sh`](verify.sh), [`logs/verification.log`](logs/verification.log) |
| 5. The checker | `--paranoid`: Lean's kernel, its hardened build, `lean4lean`, `nanoda`, `con-leche` and `con-ron`, on the 19 statements and everything they depend on (39 384 declarations). | All six accept. | [`logs/verification.log`](logs/verification.log) (part 1) |

Two more runs go beyond the 19 statements.

* [`logs/library_check.log`](logs/library_check.log) is the output of
  `./scripts/library_check.sh`. Every theorem, lemma and definition of the library
  (164 names, the 19 statements included) is exported with everything
  it depends on, 39 380 declarations in all, and replayed through the same six checkers.
  All of them accept, and only the three standard axioms are used.
* [`logs/sorry_demo.log`](logs/sorry_demo.log) is the output of `./scripts/sorry_demo.sh`. It
  illustrates question 1 on a toy file: a false statement closed with `sorry` passes `lake build`
  (exit code 0, one warning) and is rejected by `lake check`
  (`Axiom 'sorryAx' is not permitted`, exit code 1). The toy project is in
  [`demo/sorry/`](demo/sorry).

## 8. The files

| Path | Content |
|---|---|
| `Bargmann/Defs.lean` | The definitions (to be read). |
| `Challenge.lean` | The 19 statements without proofs (to be read). |
| `Solution.lean` | The same statements, each proved in a line or two from the theorems of the library (generated). |
| `Bargmann/*.lean`, `Bargmann.lean` | The proofs. `Basic`, `Chain`, `MainTheorem`, `RepeatedLetters`, `Split` and `Examples` cover the main text and App. C; `Geometry` covers App. A and B; `Spectral`, `AppD` and `AppE` cover App. D and E. The header of each file relates it to the written proofs. |
| `comparator.json` | What `lake comparator` checks: the 19 theorem names and the three permitted axioms. |
| `verify.sh`, `scripts/` | The verification script, the negative tests, the axiom list and the kernel replay of the whole library, the toy example, and the generator of `Solution.lean`. |
| `logs/` | The logs of the runs of 29 November 2026 on the present files. |
| `demo/sorry/` | The toy project behind `logs/sorry_demo.log`. |
| `docs/` | `certificate.pdf`: the appendix on Lean of the paper, in its full form, with references. `certificate.tex` and `lean_refs.bib` are its sources. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | The project configuration, with pinned versions. |

## 9. What remains to be trusted

* That Lean's logic, with the three axioms, is consistent.
* That no bug is shared by all the kernels, or sits in the export and comparison tools, the
  compilers, or the hardware.
* That `Bargmann/Defs.lean` and `Challenge.lean` say what the paper says. This is the human part,
  and [section 3](#3-step-by-step-the-lines-a-human-must-check) is the guide to it.

The scope is limited to the statements of [section 2](#2-the-results-that-are-covered), which
concern finite-dimensional Hilbert spaces.

## 10. Authorship and citation

The Lean code, the scripts and this page were generated with LLM assistance (Claude, by
Anthropic) under the direction of the author of the paper.

If you use this repository, please cite the paper: Rafael Wagner, *Bargmann Scenarios*,
[arXiv:2604.18833](https://arxiv.org/abs/2604.18833) (2026).
