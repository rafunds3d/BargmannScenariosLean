/-
# Appendix D: the quantum set of the two-word scenario `{(1,2,1,2),(1,1,2,2)}`

With `x = z₁₂₁₂` and `y = z₁₁₂₂`:
`𝔅(𝒲) = {(x,y) ∈ ℝ² | 0 ≤ y² ≤ x ≤ y ≤ 1}` (Eq. (D1)), `𝔅(𝒲) = 𝔅^{(2)}(𝒲)` (qubits suffice),
and `𝔔(𝒲) = Cone[𝔅(𝒲)]`.

## Relation to the written proof

* Inclusion "⊆" (`mem_regionD_of_density`): THE ARGUMENT OF THE PAPER, step by step.
  1. Pass to the eigenbasis of `ρ₁`: `ρ₁ = diag(λ)` with `0 ≤ λ_i ≤ 1`, and `σ` is `ρ₂` in that
     basis (`exists_eigenbasis`, in `Bargmann/Spectral.lean`).
  2. Expand: `x = ∑ λ_i λ_j |σ_ij|²` and `y = ∑ λ_i² |σ_ij|²` (`trace_diagonal_mul_diagonal_mul`,
     `trace_diagonal_mul_mul`).
  3. `y - x = ½ ∑ (λ_i - λ_j)² |σ_ij|² ≥ 0` (`sum_sub_sq_mul_symm`).
  4. The matrix `M_ij = |σ_ij|²` is positive semidefinite by the Schur product theorem, because
     `M = σ ⊙ σ*` (`PosSemidef.normSq_posSemidef`; the Schur product theorem is
     `Matrix.PosSemidef.hadamard` of Mathlib).
  5. Hence `M` is a Gram matrix, `M_ij = ⟨v_i|v_j⟩` (`PosSemidef.exists_gram`).
  6. Cauchy–Schwarz for the vectors `∑ λ_i v_i` and `∑ v_j`:
     `(∑ λ_i |σ_ij|²)² ≤ (∑ λ_i λ_j |σ_ij|²)(∑ |σ_ij|²)` (`cauchySchwarz_normSq`; the
     Cauchy–Schwarz inequality is `inner_mul_inner_self_le` of Mathlib).
  7. With `λ_i² ≤ λ_i` and `∑ |σ_ij|² = Tr(σ²) ≤ 1`: `y² ≤ x` (`regionD_real`).
  Three details are added to the written proof.  (a) The paper writes "`x ≤ y ≤ 1`" and gives
  the argument for `x ≤ y` only; here `y ≤ 1` is obtained from `y ≤ ∑ |σ_ij|² = Tr(σ²) ≤ 1`.
  (b) The paper uses `Tr(σ²) ≤ 1` as known; here it is derived from `σ² ≤ σ`.  (c) In step 4 the
  complex conjugate `σ*` is written as the transpose `σᵀ`; the two agree because `σ` is
  Hermitian.
* The paper then proves the inclusion "⊆" a second time for qubits, by an explicit computation
  in Bloch coordinates (the formulas for `Δ(ρ₁₁₂₂)` and `Δ(ρ₁₂₁₂)` in terms of `r, s, θ`, and the
  factorization of `64 (x - y²)`).  This second computation is NOT formalized.  Its conclusion
  is the case `d = 2` of the inclusion above, which is proved here in every dimension.
* Inclusion "⊇" with qubits (`regionD_subset_B2`): the states of the paper, in other
  coordinates.  The paper takes `ρ₁ = |0⟩⟨0|` and `ρ₂ = ½(𝟙 + s sin θ X + s cos θ Z)`, and
  argues that `y` takes every value in `[x, √x]`.  Here `ρ₂` is the same real qubit state,
  written with its entries: `ρ₂ = [[p, c], [c, 1-p]]`, where `p = ⟨0|ρ₂|0⟩ = ½(1 + s cos θ)` and
  `c = ½ s sin θ`.  For a given point `(x, y)` of the region one takes `p = √x` and
  `c = √(y - x)` and checks directly that this matrix is positive semidefinite (in the paper:
  `s ≤ 1`).
* `𝔔(𝒲) = Cone[𝔅(𝒲)]` (`Q_W_1212_1122_eq_cone`): the argument of the paper (rescale each
  operator by its trace; if a trace vanishes, both invariants vanish).
-/
import Bargmann.Geometry
import Mathlib.Analysis.InnerProductSpace.GramMatrix

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

/-- The region `{(x,y) ∈ ℝ² | 0 ≤ y² ≤ x ≤ y ≤ 1}`. -/
def regionD : Set (Fin 2 → ℂ) :=
  {z | (z 0).im = 0 ∧ (z 1).im = 0 ∧ 0 ≤ (z 1).re ^ 2 ∧ (z 1).re ^ 2 ≤ (z 0).re ∧
    (z 0).re ≤ (z 1).re ∧ (z 1).re ≤ 1}

lemma Bdim_subset_B {L : Type} {ι : Type*} (𝒲 : ι → List L) (n : ℕ) : 𝔅dim 𝒲 n ⊆ 𝔅 𝒲 :=
  fun _ ⟨ρ, h1, h2, h3⟩ => ⟨Fin n, inferInstance, inferInstance, ρ, h1, h2, h3⟩

section
variable {d : Type*} [Fintype d] [DecidableEq d]

lemma bargmannD0 (ρ : Fin 2 → Matrix d d ℂ) :
    Δ ρ (W_1212_1122 0) = (ρ 0 * ρ 1 * ρ 0 * ρ 1).trace := by
  simp [Δ, W_1212_1122, Matrix.mul_assoc]

lemma bargmannD1 (ρ : Fin 2 → Matrix d d ℂ) :
    Δ ρ (W_1212_1122 1) = (ρ 0 * ρ 0 * ρ 1 * ρ 1).trace := by
  simp [Δ, W_1212_1122, Matrix.mul_assoc]

/-! ### The inclusion "⊆": the steps of the written proof -/

omit [Fintype d] [DecidableEq d] in
/-- **Step 4 (Schur product theorem).**  For a positive semidefinite `σ`, the matrix
`M_ij = |σ_ij|²` is positive semidefinite: `M = σ ⊙ σ*`, the entrywise product of `σ` with its
complex conjugate `σ* = σᵀ`, which is positive semidefinite too. -/
lemma PosSemidef.normSq_posSemidef {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    (Matrix.of fun i j => (Complex.normSq (σ i j) : ℂ)).PosSemidef := by
  have h := hσ.hadamard hσ.transpose
  have e : σ ⊙ σᵀ = Matrix.of fun i j => (Complex.normSq (σ i j) : ℂ) := by
    ext i j
    simp only [hadamard_apply, transpose_apply, Matrix.of_apply]
    exact IsHermitian.mul_swap_eq_normSq hσ.1 i j
  rwa [e] at h

/-- **Step 5 (Gram vectors).**  A positive semidefinite matrix `M` is the Gram matrix of some
vectors `v_i`: `M_ij = ⟨v_i|v_j⟩`. -/
lemma PosSemidef.exists_gram {M : Matrix d d ℂ} (hM : M.PosSemidef) :
    ∃ v : d → EuclideanSpace ℂ d, M = Matrix.gram ℂ v := by
  obtain ⟨X, rfl⟩ := PosSemidef.exists_eq_conjTranspose_mul_self hM
  refine ⟨fun j => WithLp.toLp 2 (fun k => X k j), ?_⟩
  ext i j
  rw [Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply]
  simp only [dotProduct, conjTranspose_apply, Pi.star_apply, mul_comm]

omit [DecidableEq d] in
/-- If `N_ij = ⟨v_i|v_j⟩` is a Gram matrix with real entries, then for real coefficients
`⟨∑_i a_i v_i | ∑_j b_j v_j⟩ = ∑_{i,j} a_i b_j N_ij`. -/
lemma inner_sum_smul_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : d → d → ℝ) (v : d → E)
    (hv : (Matrix.of fun i j => (N i j : ℂ)) = Matrix.gram ℂ v) (a b : d → ℝ) :
    inner ℂ (∑ i, (a i : ℂ) • v i) (∑ i, (b i : ℂ) • v i) =
      ((∑ i, ∑ j, a i * b j * N i j : ℝ) : ℂ) := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℂ) v (fun i => (a i : ℂ))
    (fun i => (b i : ℂ))
  rw [← hv] at h
  rw [← h]
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype d] [DecidableEq d] in
/-- The Cauchy–Schwarz inequality `|⟨a|b⟩|² ≤ ‖a‖² ‖b‖²`, when the three inner products
`⟨a|b⟩ = u`, `⟨a|a⟩ = x` and `⟨b|b⟩ = v` are real. -/
lemma inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : E)
    (u x v : ℝ) (hab : inner ℂ a b = (u : ℂ)) (haa : inner ℂ a a = (x : ℂ))
    (hbb : inner ℂ b b = (v : ℂ)) : u ^ 2 ≤ x * v := by
  have hcs := inner_mul_inner_self_le (𝕜 := ℂ) a b
  rw [← norm_inner_symm (𝕜 := ℂ) a b, hab, haa, hbb] at hcs
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self, RCLike.re_to_complex,
    Complex.ofReal_re] at hcs
  rw [sq]
  exact hcs

/-- **Step 6 (Cauchy–Schwarz).**  With the Gram vectors `v_i` of `M_ij = |σ_ij|²`, the
Cauchy–Schwarz inequality for `∑_i λ_i v_i` and `∑_j v_j` reads
`(∑ λ_i |σ_ij|²)² ≤ (∑ λ_i λ_j |σ_ij|²) (∑ |σ_ij|²)`. -/
lemma cauchySchwarz_normSq {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (lam : d → ℝ) :
    (∑ i, ∑ j, lam i * Complex.normSq (σ i j)) ^ 2 ≤
      (∑ i, ∑ j, lam i * lam j * Complex.normSq (σ i j)) *
        ∑ i, ∑ j, Complex.normSq (σ i j) := by
  obtain ⟨v, hv⟩ := PosSemidef.exists_gram (PosSemidef.normSq_posSemidef hσ)
  have h := inner_sq_le (∑ i, (lam i : ℂ) • v i) (∑ i, ((1 : ℝ) : ℂ) • v i) _ _ _
    (inner_sum_smul_gram (fun i j => Complex.normSq (σ i j)) v hv lam (fun _ => 1))
    (inner_sum_smul_gram (fun i j => Complex.normSq (σ i j)) v hv lam lam)
    (inner_sum_smul_gram (fun i j => Complex.normSq (σ i j)) v hv (fun _ => 1) (fun _ => 1))
  simpa only [mul_one, one_mul] using h

omit [DecidableEq d] in
/-- **Step 3.**  For a symmetric `N`:
`∑ (λ_i - λ_j)² N_ij = 2 (∑ λ_i² N_ij - ∑ λ_i λ_j N_ij)`, that is, `y - x = ½ ∑ (λ_i-λ_j)² N_ij`. -/
lemma sum_sub_sq_mul_symm (lam : d → ℝ) (N : d → d → ℝ) (hN : ∀ i j, N i j = N j i) :
    ∑ i, ∑ j, (lam i - lam j) ^ 2 * N i j =
      2 * (∑ i, ∑ j, lam i * lam i * N i j - ∑ i, ∑ j, lam i * lam j * N i j) := by
  have hswap : ∑ i, ∑ j, lam j * lam j * N i j = ∑ i, ∑ j, lam i * lam i * N i j := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN j i]
  have hexp : ∑ i, ∑ j, (lam i - lam j) ^ 2 * N i j =
      ∑ i, ∑ j, lam i * lam i * N i j - 2 * ∑ i, ∑ j, lam i * lam j * N i j +
        ∑ i, ∑ j, lam j * lam j * N i j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, hswap]; ring

omit [DecidableEq d] in
/-- **Steps 3 and 7, in real numbers.**  Let `0 ≤ λ_i ≤ 1`, and let `N_ij ≥ 0` be symmetric with
`∑ N_ij ≤ 1` and satisfy the Cauchy–Schwarz inequality of step 6.  Then `x = ∑ λ_i λ_j N_ij` and
`y = ∑ λ_i² N_ij` satisfy `y² ≤ x ≤ y ≤ 1`. -/
lemma regionD_real (lam : d → ℝ) (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1) (N : d → d → ℝ)
    (hN0 : ∀ i j, 0 ≤ N i j) (hNsymm : ∀ i j, N i j = N j i)
    (hCS : (∑ i, ∑ j, lam i * N i j) ^ 2 ≤
      (∑ i, ∑ j, lam i * lam j * N i j) * ∑ i, ∑ j, N i j)
    (hN1 : ∑ i, ∑ j, N i j ≤ 1) :
    (∑ i, ∑ j, lam i * lam i * N i j) ^ 2 ≤ ∑ i, ∑ j, lam i * lam j * N i j ∧
      ∑ i, ∑ j, lam i * lam j * N i j ≤ ∑ i, ∑ j, lam i * lam i * N i j ∧
      ∑ i, ∑ j, lam i * lam i * N i j ≤ 1 := by
  have hx0 : 0 ≤ ∑ i, ∑ j, lam i * lam j * N i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hl0 i) (hl0 j)) (hN0 i j)
  have hy0 : 0 ≤ ∑ i, ∑ j, lam i * lam i * N i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hl0 i) (hl0 i)) (hN0 i j)
  -- `λ_i² ≤ λ_i`, hence `y ≤ ∑ λ_i N_ij`
  have hyu : ∑ i, ∑ j, lam i * lam i * N i j ≤ ∑ i, ∑ j, lam i * N i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (hl0 i) (sub_nonneg.mpr (hl1 i))]) (hN0 i j)
  -- `λ_i ≤ 1`, hence `∑ λ_i N_ij ≤ ∑ N_ij`
  have huv : ∑ i, ∑ j, lam i * N i j ≤ ∑ i, ∑ j, N i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hl1 i)) (hN0 i j)]
  -- `y - x = ½ ∑ (λ_i - λ_j)² N_ij ≥ 0`
  have hdiff := sum_sub_sq_mul_symm lam N hNsymm
  have hsq : 0 ≤ ∑ i, ∑ j, (lam i - lam j) ^ 2 * N i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hN0 i j)
  refine ⟨?_, by linarith, by linarith⟩
  -- `y² ≤ (∑ λ_i N_ij)² ≤ x · ∑ N_ij ≤ x`
  nlinarith [mul_self_le_mul_self hy0 hyu, mul_le_mul_of_nonneg_left hN1 hx0]

/-- The inclusion `⊆` for a pair of density matrices on any finite-dimensional space. -/
theorem mem_regionD_of_density {ρ₁ ρ₂ : Matrix d d ℂ} (h₁ : ρ₁.PosSemidef)
    (h₁' : ρ₁.trace = 1) (h₂ : ρ₂.PosSemidef) (h₂' : ρ₂.trace = 1) :
    (![(ρ₁ * ρ₂ * ρ₁ * ρ₂).trace, (ρ₁ * ρ₁ * ρ₂ * ρ₂).trace] : Fin 2 → ℂ) ∈ regionD := by
  -- Step 1: the eigenbasis of `ρ₁`, where `ρ₁ = diag(λ)` and `ρ₂` has the matrix `σ`
  obtain ⟨lam, σ, hl0, hl1, hσ, hσ1, hbasis⟩ := exists_eigenbasis h₁ h₁' h₂ h₂'
  -- Step 2: `x = Δ(ρ₁₂₁₂) = ∑ λ_i λ_j |σ_ij|²`
  have ex : (ρ₁ * ρ₂ * ρ₁ * ρ₂).trace =
      ((∑ i, ∑ j, lam i * lam j * Complex.normSq (σ i j) : ℝ) : ℂ) := by
    have h := hbasis (W_1212_1122 0) (by simp [W_1212_1122])
    rw [bargmannD0, bargmannD0] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [h, trace_diagonal_mul_diagonal_mul lam lam hσ.1]
  -- Step 2: `y = Δ(ρ₁₁₂₂) = ∑ λ_i² |σ_ij|²`
  have ey : (ρ₁ * ρ₁ * ρ₂ * ρ₂).trace =
      ((∑ i, ∑ j, lam i * lam i * Complex.normSq (σ i j) : ℝ) : ℂ) := by
    have h := hbasis (W_1212_1122 1) (by simp [W_1212_1122])
    rw [bargmannD1, bargmannD1] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [h, diagonal_mul_diagonal]
    simpa only [Complex.ofReal_mul] using trace_diagonal_mul_mul (fun i => lam i * lam i) hσ.1
  -- `∑ |σ_ij|² = Tr(σ²) ≤ 1`
  have hN1 : ∑ i, ∑ j, Complex.normSq (σ i j) ≤ 1 := by
    have h := (sub_sq_posSemidef hσ hσ1).trace_nonneg
    rw [trace_sub, sub_nonneg, hσ1, trace_mul_self_eq_sum_normSq hσ.1] at h
    simpa using (Complex.le_def.mp h).1
  -- Steps 3 to 7
  obtain ⟨hyx, hxy, hy1⟩ := regionD_real lam hl0 hl1 (fun i j => Complex.normSq (σ i j))
    (fun i j => Complex.normSq_nonneg _) (IsHermitian.normSq_swap hσ.1)
    (cauchySchwarz_normSq hσ lam) hN1
  rw [ex, ey]
  refine ⟨by simp, by simp, sq_nonneg _, ?_, ?_, ?_⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Complex.ofReal_re] using hyx
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Complex.ofReal_re] using hxy
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Complex.ofReal_re] using hy1
end

/-- **App. D, inclusion "⊆"**: `𝔅(𝒲) ⊆ {0 ≤ y² ≤ x ≤ y ≤ 1}`. -/
theorem B_W_1212_1122_subset : 𝔅 W_1212_1122 ⊆ regionD := by
  rintro z ⟨d, _, _, ρ, hρ, hρ1, hz⟩
  have : z = ![(ρ 0 * ρ 1 * ρ 0 * ρ 1).trace, (ρ 0 * ρ 0 * ρ 1 * ρ 1).trace] := by
    funext i; fin_cases i
    · simp [hz 0, bargmannD0]
    · simp [hz 1, bargmannD1]
  rw [this]
  exact mem_regionD_of_density (hρ 0) (hρ1 0) (hρ 1) (hρ1 1)

/-- **App. D, inclusion "⊇"** with qubits: every point of the region is realized by
`ρ₁ = |0⟩⟨0|` and a qubit state `ρ₂`, so `regionD ⊆ 𝔅^{(2)}(𝒲)`. -/
theorem regionD_subset_B2 : regionD ⊆ 𝔅dim W_1212_1122 2 := by
  rintro z ⟨hx0, hy0, -, hyx, hxy, hy1⟩
  set x := (z 0).re
  set y := (z 1).re
  have hx : 0 ≤ x := le_trans (sq_nonneg _) hyx
  have hy : 0 ≤ y := le_trans hx hxy
  set p := Real.sqrt x
  set c := Real.sqrt (y - x)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hpp : p * p = x := Real.mul_self_sqrt hx
  have hcc : c * c = y - x := Real.mul_self_sqrt (by linarith)
  have hyp : y ≤ p := Real.le_sqrt_of_sq_le hyx
  have hp1 : p ≤ 1 := by nlinarith
  set ρ₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
  set ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(p : ℂ), (c : ℂ); (c : ℂ), ((1 - p : ℝ) : ℂ)]
  have hρ₂ : ρ₂.PosSemidef := by
    rcases hp0.lt_or_eq with hp | hp
    · -- Cholesky: `ρ₂ = a a⋆ + t e₁ e₁⋆`
      set t : ℝ := 1 - p - c * c / p
      have ht : 0 ≤ t := by
        have : c * c ≤ p * (1 - p) := by nlinarith
        have : c * c / p ≤ 1 - p := by rw [div_le_iff₀ hp]; nlinarith
        simp only [t]; linarith
      have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
      have hsp0 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
      let ar : Fin 2 → ℝ := ![Real.sqrt p, c / Real.sqrt p]
      let br : Fin 2 → ℝ := ![0, Real.sqrt t]
      let a : Fin 2 → ℂ := fun i => ((ar i : ℝ) : ℂ)
      let b : Fin 2 → ℂ := fun i => ((br i : ℝ) : ℂ)
      have hentry : ∀ i j, ρ₂ i j = ((ar i * ar j + br i * br j : ℝ) : ℂ) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [ρ₂, ar, br] <;> norm_num <;> norm_cast
        · rw [hsp]
        · field_simp
        · field_simp
        · rw [div_mul_div_comm, hsp, hst]; simp only [t]; field_simp; ring
      have : ρ₂ = vecMulVec a (star a) + vecMulVec b (star b) := by
        ext i j
        rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, hentry]
        simp [a, b, Pi.star_apply]
      rw [this]
      exact (posSemidef_vecMulVec_self_star a).add (posSemidef_vecMulVec_self_star b)
    · -- `p = 0` forces `x = y = 0` and `c = 0`
      have hc : c = 0 := by
        have : y - x = 0 := by nlinarith
        simp [c, this]
      have : ρ₂ = diagonal ![0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₂, ← hp, hc]
      rw [this]
      exact PosSemidef.diagonal fun k => by fin_cases k <;> simp
  have t0 : (ρ₁ * ρ₂ * ρ₁ * ρ₂).trace = ((p * p : ℝ) : ℂ) := by
    simp [ρ₁, ρ₂, trace, Fin.sum_univ_two, Matrix.mul_apply]
  have t1 : (ρ₁ * ρ₁ * ρ₂ * ρ₂).trace = ((p * p + c * c : ℝ) : ℂ) := by
    simp [ρ₁, ρ₂, trace, Fin.sum_univ_two, Matrix.mul_apply]
  have hρ₁ : ρ₁.PosSemidef := PosSemidef.diagonal fun k => by fin_cases k <;> simp
  refine ⟨![ρ₁, ρ₂], ?_, ?_, ?_⟩
  · intro l; fin_cases l
    · exact hρ₁
    · exact hρ₂
  · intro l; fin_cases l
    · simp [ρ₁, trace, Fin.sum_univ_two]
    · simp [ρ₂, trace, Fin.sum_univ_two]
  · intro i; fin_cases i
    · show z 0 = Δ ![ρ₁, ρ₂] (W_1212_1122 0)
      rw [bargmannD0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [t0, hpp]
      exact Complex.ext rfl (by simp [hx0])
    · show z 1 = Δ ![ρ₁, ρ₂] (W_1212_1122 1)
      rw [bargmannD1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [t1, hpp, hcc]
      exact Complex.ext (by simp [y]) (by simp [hy0])

/-- **App. D, Eq. (D1)**:
`𝔅({1212,1122}) = {(x,y) ∈ ℝ² | 0 ≤ y² ≤ x ≤ y ≤ 1}`. -/
theorem B_W_1212_1122_eq : 𝔅 W_1212_1122 = regionD :=
  B_W_1212_1122_subset.antisymm (regionD_subset_B2.trans (Bdim_subset_B _ _))

/-- **App. D**: qubits suffice, `𝔅(𝒲) = 𝔅^{(2)}(𝒲)`. -/
theorem B_W_1212_1122_eq_B2 : 𝔅 W_1212_1122 = 𝔅dim W_1212_1122 2 :=
  (B_W_1212_1122_eq ▸ regionD_subset_B2).antisymm (Bdim_subset_B _ _)

/-- **App. D (final remark)**: `𝔔(𝒲) = Cone[𝔅(𝒲)] = {t • b | t ≥ 0, b ∈ 𝔅(𝒲)}`. -/
theorem Q_W_1212_1122_eq_cone :
    𝔔 W_1212_1122 = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ b ∈ 𝔅 W_1212_1122, z = t • b} := by
  have hlen : LengthHomogeneous W_1212_1122 4 := by intro i; fin_cases i <;> rfl
  ext z
  constructor
  · rintro ⟨d, _, _, ρ, hρ, hz⟩
    set t : Fin 2 → ℝ := fun l => (ρ l).trace.re
    have ht0 : ∀ l, 0 ≤ t l := fun l => (Complex.le_def.mp (hρ l).trace_nonneg).1
    have htr : ∀ l, (ρ l).trace = (t l : ℂ) := fun l =>
      Complex.ext rfl (by simpa using ((Complex.le_def.mp (hρ l).trace_nonneg).2).symm)
    by_cases hzero : ∃ l, t l = 0
    · obtain ⟨l, hl⟩ := hzero
      have hρl : ρ l = 0 := (hρ l).trace_eq_zero_iff.mp (by rw [htr, hl]; simp)
      refine ⟨0, le_rfl, ![1, 1], ⟨Unit, inferInstance, inferInstance, fun _ => 1,
        fun _ => PosSemidef.one, fun _ => by simp [trace], fun i => by
          fin_cases i <;> simp [Δ, W_1212_1122, trace]⟩, ?_⟩
      funext i
      simp only [Pi.smul_apply, zero_smul]
      rw [hz i, Δ]
      have hmem : ρ l ∈ (W_1212_1122 i).map ρ := by
        fin_cases i <;> fin_cases l <;> simp [W_1212_1122]
      rw [List.prod_eq_zero (hρl ▸ hmem), trace_zero]
    · push Not at hzero
      have htpos : ∀ l, 0 < t l := fun l => (ht0 l).lt_of_ne (hzero l).symm
      set σ : Fin 2 → Matrix d d ℂ := fun l => ((t l)⁻¹ : ℂ) • ρ l
      refine ⟨t 0 ^ 2 * t 1 ^ 2, by positivity, fun i => Δ σ (W_1212_1122 i),
        ⟨d, inferInstance, inferInstance, σ, fun l => ?_, fun l => ?_, fun i => rfl⟩, ?_⟩
      · exact (hρ l).smul (by
          have := inv_nonneg.mpr (ht0 l)
          exact_mod_cast Complex.zero_le_real.mpr this)
      · simp only [σ, trace_smul, htr, smul_eq_mul]
        have : (t l : ℂ) ≠ 0 := by exact_mod_cast (htpos l).ne'
        field_simp
      · funext i
        have h0 : (t 0 : ℂ) ≠ 0 := by exact_mod_cast (htpos 0).ne'
        have h1 : (t 1 : ℂ) ≠ 0 := by exact_mod_cast (htpos 1).ne'
        simp only [Pi.smul_apply, Complex.real_smul, σ]
        rw [hz i, bargmann_smul]
        fin_cases i <;> simp [W_1212_1122] <;> field_simp
  · rintro ⟨t, ht, b, hb, rfl⟩
    exact smul_mem_Q W_1212_1122 (by norm_num) hlen (B_subset_Q W_1212_1122 hb) ht

end Bargmann
