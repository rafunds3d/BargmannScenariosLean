/-
# Eigenvalues and eigenbases: the spectral facts used in Appendices A, D and E

The written proofs of Appendices A, D and E argue with the eigenvalues of a state and in its
eigenbasis.  This file provides these steps, derived from the spectral theorem of Mathlib:

* App. A: `Tr(ρ^m) = ∑_λ λ^m` over the spectrum of `ρ` (`IsHermitian.trace_pow_eq`), and its
  consequence that a positive semidefinite `ρ` with `Tr(ρ^m) = 0` vanishes
  (`PosSemidef.eq_zero_of_trace_pow_eq_zero`).
* App. D and E: the passage to the eigenbasis of `ρ` (`exists_eigenbasis`): a unitary `U` with
  `U ρ U† = diag(λ)`, `0 ≤ λ_i ≤ 1`, and `σ' = U σ U†`; all Bargmann invariants of the pair
  `(ρ, σ)` equal those of `(diag(λ), σ')`.
* App. D and E: the expansions in that basis, in terms of the matrix elements `σ_ij`
  (`trace_diagonal_mul_diagonal_mul`, `trace_diagonal_mul_mul`, `trace_mul_self_eq_sum_normSq`):
  `Tr(diag(a) σ diag(b) σ) = ∑_{ij} a_i b_j |σ_ij|²`, `Tr(diag(a) σ²) = ∑_{ij} a_i |σ_ij|²` and
  `Tr(σ²) = ∑_{ij} |σ_ij|²`.
* The operator inequality `ρ² ≤ ρ` for a state `ρ` (`sub_sq_posSemidef`), and `Tr(XY) ≥ 0` for
  positive semidefinite `X, Y` (`trace_mul_nonneg`), which turns it into `Tr(ρ²σ) ≤ Tr(ρσ)`.
  The paper uses these two facts without proof.

All inequalities between complex numbers use the partial order of `ℂ`
(`z ≤ w ↔ z.re ≤ w.re ∧ z.im = w.im`), so `0 ≤ Tr X` means that the trace is real and
nonnegative.
-/
import Bargmann.Chain

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Spectral decomposition in the form `A = U diag(λ) U⋆`. -/
lemma IsHermitian.spectral' {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix d d ℂ) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix d d ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply]
  rfl

omit [DecidableEq d] in
lemma conj_sub {U : Matrix d d ℂ} (X Y : Matrix d d ℂ) :
    U * X * star U - U * Y * star U = U * (X - Y) * star U := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

lemma PosSemidef.exists_eq_conjTranspose_mul_self {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    ∃ X : Matrix d d ℂ, A = Xᴴ * X := by
  set U := hA.1.eigenvectorUnitary
  set S : Matrix d d ℂ := diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
  refine ⟨S * star (U : Matrix d d ℂ), ?_⟩
  have hS : Sᴴ = S := by simp [S, diagonal_conjTranspose]
  have hSS : S * S = diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) := by
    simp only [S, diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rw [conjTranspose_mul, hS, star_eq_conjTranspose, conjTranspose_conjTranspose]
  conv_lhs => rw [IsHermitian.spectral' hA.1]
  rw [← hSS]; simp only [Matrix.mul_assoc, star_eq_conjTranspose]; rfl

/-- `Tr(XY) ≥ 0` for positive semidefinite `X, Y`. -/
lemma trace_mul_nonneg {X Y : Matrix d d ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  obtain ⟨Z, rfl⟩ := PosSemidef.exists_eq_conjTranspose_mul_self hX
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have := (hY.mul_mul_conjTranspose_same Z).trace_nonneg
  rwa [Matrix.mul_assoc] at this

/-- The eigenvalues of a state are at most `1`. -/
lemma eigenvalues_le_one {A : Matrix d d ℂ} (hA : A.PosSemidef) (h1 : A.trace = 1) (i : d) :
    hA.1.eigenvalues i ≤ 1 := by
  have htr : ∑ j, hA.1.eigenvalues j = 1 := by
    have := congrArg Complex.re hA.1.trace_eq_sum_eigenvalues
    rw [h1] at this
    simpa [Complex.re_sum] using this.symm
  exact htr ▸ Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- `ρ² ≤ ρ` for a state `ρ`: the operator `ρ - ρ²` is positive semidefinite. -/
lemma sub_sq_posSemidef {A : Matrix d d ℂ} (hA : A.PosSemidef) (h1 : A.trace = 1) :
    (A - A * A).PosSemidef := by
  set U := hA.1.eigenvectorUnitary
  set D := diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ))
  have hAA : A * A = (U : Matrix d d ℂ) * (D * D) * star (U : Matrix d d ℂ) := by
    conv_lhs => rw [IsHermitian.spectral' hA.1]
    have hU : star (U : Matrix d d ℂ) * (U : Matrix d d ℂ) = 1 := Unitary.coe_star_mul_self U
    calc (U : Matrix d d ℂ) * D * star (U : Matrix d d ℂ) * ((U : Matrix d d ℂ) * D *
          star (U : Matrix d d ℂ))
        = (U : Matrix d d ℂ) * D * (star (U : Matrix d d ℂ) * (U : Matrix d d ℂ)) * D *
          star (U : Matrix d d ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h : A - A * A = (U : Matrix d d ℂ) *
      diagonal (fun i => ((hA.1.eigenvalues i - hA.1.eigenvalues i * hA.1.eigenvalues i : ℝ) : ℂ)) *
      star (U : Matrix d d ℂ) := by
    rw [hAA]
    conv_lhs => rw [IsHermitian.spectral' hA.1]
    rw [conj_sub]
    simp only [D, diagonal_mul_diagonal, diagonal_sub]
    congr 2; funext i; push_cast; rfl
  rw [h]
  exact Bargmann.posSemidef_conj_diagonal U _ fun i => by
    nlinarith [eigenvalues_le_one hA h1 i, hA.eigenvalues_nonneg i]

omit [DecidableEq d] in
/-- A trace that equals the trace of its adjoint is real. -/
lemma im_trace_eq_zero_of {M : Matrix d d ℂ} (h : Mᴴ.trace = M.trace) : M.trace.im = 0 := by
  rw [trace_conjTranspose] at h
  exact Complex.conj_eq_iff_im.mp h

/-! ## Traces of powers and the spectrum (App. A) -/

/-- `Tr(A^m) = ∑_k λ_k^m`, the sum running over the eigenvalues `λ_k` of the Hermitian matrix `A`
(for `m ≥ 1`). -/
lemma IsHermitian.trace_pow_eq {A : Matrix d d ℂ} (hA : A.IsHermitian) {m : ℕ} (hm : m ≠ 0) :
    (A ^ m).trace = ((∑ k, hA.eigenvalues k ^ m : ℝ) : ℂ) := by
  have hw : List.replicate m () ≠ [] := fun h => hm (by simpa using congrArg List.length h)
  have h := bargmann_conj hA.eigenvectorUnitary
    (fun _ : Unit => diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) hw
  simp only [Δ, List.map_replicate, List.prod_replicate] at h
  rw [← IsHermitian.spectral' hA, diagonal_pow, trace_diagonal] at h
  rw [h]
  simp only [Pi.pow_apply, Complex.ofReal_sum, Complex.ofReal_pow]

/-- For a positive semidefinite `A`, `Tr(A^m) = ∑_k λ_k^m ≥ 0`. -/
lemma PosSemidef.trace_pow_nonneg {A : Matrix d d ℂ} (hA : A.PosSemidef) {m : ℕ} (hm : m ≠ 0) :
    0 ≤ (A ^ m).trace := by
  rw [IsHermitian.trace_pow_eq hA.1 hm]
  exact Complex.zero_le_real.mpr
    (Finset.sum_nonneg fun k _ => pow_nonneg (hA.eigenvalues_nonneg k) m)

/-- App. A: if `A` is positive semidefinite and `Tr(A^m) = ∑_k λ_k^m = 0`, then all eigenvalues
of `A` vanish, hence `A = 0`. -/
lemma PosSemidef.eq_zero_of_trace_pow_eq_zero {A : Matrix d d ℂ} (hA : A.PosSemidef) {m : ℕ}
    (hm : m ≠ 0) (h : (A ^ m).trace = 0) : A = 0 := by
  rw [IsHermitian.trace_pow_eq hA.1 hm] at h
  have hsum : ∑ k, hA.1.eigenvalues k ^ m = 0 := by exact_mod_cast h
  have hzero : ∀ k, hA.1.eigenvalues k = 0 := fun k =>
    (pow_eq_zero_iff hm).mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) m)).mp hsum k (Finset.mem_univ k))
  rw [IsHermitian.spectral' hA.1]
  simp [hzero]

/-! ## The eigenbasis of `ρ` (App. D and E) -/

/-- **Passage to the eigenbasis of `ρ`.**  For states `ρ, σ` there are eigenvalues
`λ_i ∈ [0,1]` of `ρ` and a state `σ'` (the matrix of `σ` in the eigenbasis of `ρ`) such that every
Bargmann invariant of the pair `(ρ, σ)` equals that of the pair `(diag(λ), σ')`. -/
lemma exists_eigenbasis {ρ σ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    ∃ (lam : d → ℝ) (σ' : Matrix d d ℂ), (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i ≤ 1) ∧
      σ'.PosSemidef ∧ σ'.trace = 1 ∧
      ∀ w : List (Fin 2), w ≠ [] →
        Δ ![ρ, σ] w = Δ ![diagonal fun i => (lam i : ℂ), σ'] w := by
  set U := hρ.1.eigenvectorUnitary
  set lam := hρ.1.eigenvalues
  set D : Matrix d d ℂ := diagonal fun i => (lam i : ℂ)
  set σ' := star (U : Matrix d d ℂ) * σ * (U : Matrix d d ℂ)
  have hρD : ρ = (U : Matrix d d ℂ) * D * star (U : Matrix d d ℂ) := IsHermitian.spectral' hρ.1
  have hσ' : σ = (U : Matrix d d ℂ) * σ' * star (U : Matrix d d ℂ) := by
    simp only [σ', ← Matrix.mul_assoc, U_mul_star, Matrix.one_mul]
    rw [Matrix.mul_assoc, U_mul_star, Matrix.mul_one]
  have hσ'psd : σ'.PosSemidef := by
    have := hσ.conjTranspose_mul_mul_same (U : Matrix d d ℂ)
    simpa [σ', star_eq_conjTranspose] using this
  have hσ'1 : σ'.trace = 1 := by
    simp only [σ']; rw [trace_mul_cycle, U_mul_star, Matrix.one_mul, hσ1]
  refine ⟨lam, σ', fun i => hρ.eigenvalues_nonneg i, fun i => eigenvalues_le_one hρ hρ1 i,
    hσ'psd, hσ'1, fun w hw => ?_⟩
  have hfun : (fun l => (U : Matrix d d ℂ) * (![D, σ'] : Fin 2 → Matrix d d ℂ) l *
      star (U : Matrix d d ℂ)) = ![ρ, σ] := by
    funext l; fin_cases l
    · exact hρD.symm
    · exact hσ'.symm
  rw [← hfun]
  exact bargmann_conj U _ hw

omit [Fintype d] [DecidableEq d] in
/-- For a Hermitian matrix, `σ_ij σ_ji = |σ_ij|²`. -/
lemma IsHermitian.mul_swap_eq_normSq {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (i j : d) :
    σ i j * σ j i = (Complex.normSq (σ i j) : ℂ) := by
  have hji : σ j i = star (σ i j) := by
    have := congrFun (congrFun hσ.eq i) j
    rw [conjTranspose_apply] at this
    rw [← this, star_star]
  rw [hji, Complex.star_def, Complex.mul_conj]

omit [Fintype d] [DecidableEq d] in
/-- For a Hermitian matrix, `|σ_ij|² = |σ_ji|²`. -/
lemma IsHermitian.normSq_swap {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (i j : d) :
    Complex.normSq (σ i j) = Complex.normSq (σ j i) := by
  have hji : σ j i = star (σ i j) := by
    have := congrFun (congrFun hσ.eq i) j
    rw [conjTranspose_apply] at this
    rw [← this, star_star]
  rw [hji, Complex.star_def, Complex.normSq_conj]

/-- `Tr(diag(a) σ diag(b) σ) = ∑_{i,j} a_i b_j |σ_ij|²` for Hermitian `σ` and real `a, b`. -/
lemma trace_diagonal_mul_diagonal_mul (a b : d → ℝ) {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    ((diagonal fun i => (a i : ℂ)) * σ * (diagonal fun i => (b i : ℂ)) * σ).trace =
      ((∑ i, ∑ j, a i * b j * Complex.normSq (σ i j) : ℝ) : ℂ) := by
  have hentry : ∀ i j, ((diagonal fun i => (a i : ℂ)) * σ * (diagonal fun i => (b i : ℂ))) i j =
      (a i : ℂ) * σ i j * (b j : ℂ) := fun i j => by
    rw [mul_diagonal, diagonal_mul]
  simp only [trace, Matrix.diag]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hentry, ← IsHermitian.mul_swap_eq_normSq hσ i j]
  ring

/-- `Tr(diag(a) σ²) = ∑_{i,j} a_i |σ_ij|²` for Hermitian `σ` and real `a`. -/
lemma trace_diagonal_mul_mul (a : d → ℝ) {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    ((diagonal fun i => (a i : ℂ)) * σ * σ).trace =
      ((∑ i, ∑ j, a i * Complex.normSq (σ i j) : ℝ) : ℂ) := by
  have h := trace_diagonal_mul_diagonal_mul a (fun _ => 1) hσ
  simpa only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, mul_one] using h

/-- `Tr(σ²) = ∑_{i,j} |σ_ij|²` for Hermitian `σ`. -/
lemma trace_mul_self_eq_sum_normSq {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) :
    (σ * σ).trace = ((∑ i, ∑ j, Complex.normSq (σ i j) : ℝ) : ℂ) := by
  have h := trace_diagonal_mul_diagonal_mul (fun _ => 1) (fun _ => 1) hσ
  simpa only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, Matrix.one_mul, mul_one,
    one_mul] using h

end Bargmann
