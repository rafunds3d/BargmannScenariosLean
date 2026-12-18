/-
# Bargmann scenarios: the definitions ("the words")

This file contains *every* definition of this project that appears in the statements of
`Challenge.lean`.  Together with `Challenge.lean` it is the only part of the development that a
human reader has to compare with the paper: the proofs (all other files) are checked by Lean.
`README.md` goes through this file definition by definition.

Notation.  The names are the symbols of the paper.  In Lean a function is applied by writing its
argument after it, without parentheses, so `ℌ 𝒲` stands for `ℌ(𝒲)`:

    paper                              Lean
    Δ(ρ_w)                             Δ ρ w
    𝔔(𝒲),  𝔅(𝒲),  𝔅^{(n)}(𝒲)            𝔔 𝒲,  𝔅 𝒲,  𝔅dim 𝒲 n
    ℑ(𝒲),  ℌ(𝒲),  ℭ(𝒲)                 ℑ 𝒲,  ℌ 𝒲,  ℭ 𝒲
    v_π,  {v_π | π a partition of L}   vπ 𝒲 π,  V 𝒲
    F(ρ,σ)                             F ρ σ

Conventions.

* A Bargmann scenario is a family of words `𝒲 : ι → List L` over a set of letters `L`: its words
  are the lists `𝒲 i`, where `i` runs over an index set `ι`.  (In the paper the scenario is the
  set of its words; here the words are listed, and `ι` is the set of their positions in the
  list.)  A point of `ℂ^𝒲` is a function `z : ι → ℂ`, and `z i` is the coordinate `z_w` of the
  word `w = 𝒲 i`.
* A (finite-dimensional) Hilbert space is `ℂ^d` for a finite type `d`.  Operators are matrices
  `Matrix d d ℂ`.  A state is a matrix `ρ` with `ρ.PosSemidef` and `ρ.trace = 1`.
* `Matrix.PosSemidef`, `Matrix.trace`, `Matrix.unitaryGroup`, `Matrix.diagonal`, `convexHull`,
  `Set.extremePoints`, ... are the standard notions of Mathlib.
* `open scoped ComplexOrder` activates Mathlib's partial order on `ℂ`
  (`z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im`), which `Matrix.PosSemidef` needs for complex matrices.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Matrix.Order
import Mathlib.Order.Setoid.Basic

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace Bargmann

/-- **The Bargmann invariant `Δ(ρ_w)`** (Eq. (3)) of a word `w = (ℓ₁,…,ℓₘ)` for a tuple of
operators `ρ = (ρ_ℓ)_{ℓ ∈ L}`: `Δ(ρ_w) = Tr(ρ_{ℓ₁} ρ_{ℓ₂} ⋯ ρ_{ℓₘ})`. -/
def Δ {L : Type} {d : Type*} [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (w : List L) : ℂ :=
  ((w.map ρ).prod).trace

/-- **`𝔔(𝒲)`** (Eq. (3)): the points `z ∈ ℂ^𝒲` that are quantum realizable, `z_w = Δ(ρ_w)` for
all words `w ∈ 𝒲`, by positive semidefinite operators `ρ_ℓ` (not necessarily normalized) on some
finite-dimensional Hilbert space. -/
def 𝔔 {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : L → Matrix d d ℂ),
      (∀ l, (ρ l).PosSemidef) ∧ ∀ i, z i = Δ ρ (𝒲 i)}

/-- **`𝔅(𝒲)`**: the points realized, in the same way, by normalized states (density matrices)
on some finite-dimensional Hilbert space. -/
def 𝔅 {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (ρ : L → Matrix d d ℂ),
      (∀ l, (ρ l).PosSemidef) ∧ (∀ l, (ρ l).trace = 1) ∧ ∀ i, z i = Δ ρ (𝒲 i)}

/-- **`𝔅^{(n)}(𝒲)`** (App. D): the points realized by normalized states on `ℂⁿ`. -/
def 𝔅dim {L : Type} {ι : Type*} (𝒲 : ι → List L) (n : ℕ) : Set (ι → ℂ) :=
  {z | ∃ ρ : L → Matrix (Fin n) (Fin n) ℂ, (∀ l, (ρ l).PosSemidef) ∧ (∀ l, (ρ l).trace = 1) ∧
    ∀ i, z i = Δ ρ (𝒲 i)}

/-- **`ℑ(𝒲)`** (Eq. (6)): the points realized by *incoherent* states, i.e. by normalized states
`σ_ℓ = ∑_λ p^{(ℓ)}_λ |λ⟩⟨λ| = U diag(p^{(ℓ)}) U†` that are all diagonal in one orthonormal basis
`|λ⟩ = U e_λ`; here `p^{(ℓ)}` is a probability distribution on the finite set `d`, whose size is
arbitrary. -/
def ℑ {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (U : Matrix.unitaryGroup d ℂ)
      (p : L → d → ℝ), (∀ l k, 0 ≤ p l k) ∧ (∀ l, ∑ k, p l k = 1) ∧
      ∀ i, z i = Δ (fun l => (U : Matrix d d ℂ) * diagonal (fun k => (p l k : ℂ)) *
        star (U : Matrix d d ℂ)) (𝒲 i)}

/-- **`ℌ(𝒲) = Conv[ℑ(𝒲)]`**: the (incoherent) Bargmann hull, the convex hull of `ℑ(𝒲)`. -/
def ℌ {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) := convexHull ℝ (ℑ 𝒲)

/-- **`ℭ(𝒲)`** (Eqs. (8) and (C1)): the polytope of equal-output probabilities.  There are a
finite alphabet `Λ` and a joint probability distribution `q` on `Λ^L` (the joint law of random
variables `(M_ℓ)_{ℓ ∈ L}`) such that `z_w = q(M_{ℓ₁} = ⋯ = M_{ℓₘ})`: the sum of `q α` over all
assignments `α : L → Λ` that are constant on the letters of the word `w`. -/
def ℭ {L : Type} {ι : Type*} [Fintype L] [DecidableEq L] (𝒲 : ι → List L) : Set (ι → ℂ) :=
  {z | ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (q : (L → Λ) → ℝ),
      (∀ α, 0 ≤ q α) ∧ ∑ α, q α = 1 ∧
      ∀ i, z i = ∑ α ∈ univ.filter (fun α : L → Λ => ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, α a = α b),
        (q α : ℂ)}

open Classical in
/-- **The vertex `v_π`** (Theorem 1) of a partition `π` of the letters (a partition is encoded
as an equivalence relation `π : Setoid L`, its blocks being the equivalence classes):
`(v_π)_w = 1` if all letters of `w` lie in a single block of `π`, and `0` otherwise. -/
def vπ {L : Type} {ι : Type*} (𝒲 : ι → List L) (π : Setoid L) : ι → ℂ :=
  fun i => if ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, π a b then 1 else 0

/-- **The vertex set** `{v_π | π a partition of L}`. -/
def V {L : Type} {ι : Type*} (𝒲 : ι → List L) : Set (ι → ℂ) := Set.range (vπ 𝒲)

/-- **The fourth-order functional** of App. E:
`F(ρ,σ) = -Tr(ρσ) + Tr(ρ²σ) + Tr(ρσ²) - Tr(ρσρσ)`. -/
def F {d : Type*} [Fintype d] (ρ σ : Matrix d d ℂ) : ℂ :=
  -(ρ * σ).trace + (ρ * ρ * σ).trace + (ρ * σ * σ).trace - (ρ * σ * ρ * σ).trace

/-! ## The example scenarios of the paper

In Lean the letters are numbered from `0` (the paper's letter `1` is `0`, etc.), and the words of
a scenario are listed in a fixed order: `z 0` is the coordinate of the first word, `z 1` of the
second word, and so on. -/

/-- `𝒲 = {(1,1), (1,2), (2,2)}` (App. C), in this order. -/
def W_11_12_22 : Fin 3 → List (Fin 2) := ![[0, 0], [0, 1], [1, 1]]

/-- `𝒲 = {(1,2,1,2), (1,1,2,2)}` (App. D): `x = z 0 = z₁₂₁₂` and `y = z 1 = z₁₁₂₂`. -/
def W_1212_1122 : Fin 2 → List (Fin 2) := ![[0, 1, 0, 1], [0, 0, 1, 1]]

/-- The six-word scenario `𝒲 = {1212, 1122, 1313, 1133, 2323, 2233}` of App. C, in this order. -/
def W_six : Fin 6 → List (Fin 3) :=
  ![[0, 1, 0, 1], [0, 0, 1, 1], [0, 2, 0, 2], [0, 0, 2, 2], [1, 2, 1, 2], [1, 1, 2, 2]]

end Bargmann
