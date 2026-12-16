/-
# Appendix E: maximal violation of the fourth-order inequality

`-z₁₄ + z₁₄₂ + z₁₄₃ - z₁₄₂₃ ≤ 0` holds on `ℌ(𝒲)`, and for tuples `(ρ,ρ,σ,σ)` its left-hand side
`F(ρ,σ) = -Tr(ρσ) + Tr(ρ²σ) + Tr(ρσ²) - Tr(ρσρσ)` satisfies `F(ρ,σ) ≤ 1/4` in every dimension
(Proposition 4, `prop:fourth_order`), with equality for `ρ = |0⟩⟨0|` and `σ = |+⟩⟨+|`.

## Relation to the written proofs

* Validity on `ℌ(𝒲)` (`fourth_order_valid_on_H`): THE ARGUMENT OF THE PAPER.  The words of the
  scenario are simple, so `ℌ(𝒲) = ℭ(𝒲) = conv{v_π}` by Theorem 1 (`main_theorem`), and the
  inequality holds on this polytope.  The paper takes the last point from the main text, where
  the inequality is introduced as one of the inequalities bounding `ℭ(𝒲)`, and gives no
  computation.  Here it is checked on the vertices (`fourth_order_vertex`): on `v_π` the
  left-hand side equals `-a (1-b) (1-c)`, where `a, b, c ∈ {0,1}` say whether the letters `4`, `2`,
  `3` lie in the block of the letter `1`; a linear inequality that holds on the vertices holds
  on their convex hull.
* "For tuples `(ρ,ρ,σ,σ)` its left-hand side is `F(ρ,σ)`" (`fourth_order_functional`): direct
  substitution, with `Tr(ρσρ) = Tr(ρ²σ)`.
* Proposition 4 (`fourth_order_bound`, `F_diag_le`): THE COMPUTATION OF THE PAPER.  In the
  eigenbasis of `ρ` (`exists_eigenbasis`), with `s_i = σ_ii`, one has `|σ_ij|² ≤ s_i s_j`, hence
  `F ≤ Tr(σρ²) - μ² ≤ Tr(σρ) - μ² = μ(1-μ) ≤ 1/4` with `μ = Tr(ρσ)`.  Two small differences.
  (a) The written proof opens with "take `ρ` pure without loss of generality".  The Lean proof
  makes no such reduction and treats an arbitrary density matrix `ρ`; the computation displayed
  in the paper is already valid for all eigenvalues `λ_i ∈ [0,1]`.  (b) The paper splits the
  double sum `∑_{i,j} λ_i (1-λ_j) |σ_ij|²` into its diagonal terms `i = j` and the rest, and
  bounds the off-diagonal terms.  The Lean proof bounds all terms at once by
  `|σ_ij|² ≤ s_i s_j`, which is an equality for `i = j`; the resulting bound is the same.
* Equality case (`F_ket0_ketPlus`): the paper states it; here it is a direct computation with
  2×2 matrices.
-/
import Bargmann.MainTheorem
import Bargmann.Spectral

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

variable {L : Type} {ι : Type*}

/-- All letters of a word are in one block of `π` iff they are all in the block of a given
letter `a` of the word. -/
lemma all_rel_iff (π : Setoid L) (a : L) (w : List L) (ha : a ∈ w) :
    (∀ x ∈ w, ∀ y ∈ w, π x y) ↔ ∀ x ∈ w, π a x :=
  ⟨fun h x hx => h a ha x hx, fun h x hx y hy => π.trans' (π.symm' (h x hx)) (h y hy)⟩

open Classical in
/-- The coordinate of `v_π` at a word containing the letter `a`: it is `1` iff all letters of the
word are in the block of `a`. -/
lemma vπ_apply_of_mem (𝒲 : ι → List L) (π : Setoid L) (i : ι) {a : L} (ha : a ∈ 𝒲 i) :
    vπ 𝒲 π i = if ∀ x ∈ 𝒲 i, π a x then 1 else 0 := by
  unfold vπ
  exact if_congr (all_rel_iff π a _ ha) rfl rfl

/-- The inequality holds on every vertex `v_π`: its left-hand side is `-a (1-b) (1-c)`, where
`a, b, c ∈ {0,1}` say whether the letters `4`, `2`, `3` are in the block of the letter `1`.
(The letters are called `a, b, c, e` here, in place of `1, 2, 3, 4`.) -/
lemma fourth_order_vertex (𝒲 : ι → List L) {a b c e : L} {i₁ i₂ i₃ i₄ : ι}
    (h₁ : 𝒲 i₁ = [a, e]) (h₂ : 𝒲 i₂ = [a, e, b]) (h₃ : 𝒲 i₃ = [a, e, c])
    (h₄ : 𝒲 i₄ = [a, e, b, c]) (π : Setoid L) :
    (-vπ 𝒲 π i₁ + vπ 𝒲 π i₂ + vπ 𝒲 π i₃ - vπ 𝒲 π i₄).re ≤ 0 := by
  classical
  have v1 : vπ 𝒲 π i₁ = if π a e then 1 else 0 := by
    rw [vπ_apply_of_mem 𝒲 π i₁ (a := a) (by rw [h₁]; simp), h₁]
    simp
  have v2 : vπ 𝒲 π i₂ = if π a e ∧ π a b then 1 else 0 := by
    rw [vπ_apply_of_mem 𝒲 π i₂ (a := a) (by rw [h₂]; simp), h₂]
    simp
  have v3 : vπ 𝒲 π i₃ = if π a e ∧ π a c then 1 else 0 := by
    rw [vπ_apply_of_mem 𝒲 π i₃ (a := a) (by rw [h₃]; simp), h₃]
    simp
  have v4 : vπ 𝒲 π i₄ = if π a e ∧ π a b ∧ π a c then 1 else 0 := by
    rw [vπ_apply_of_mem 𝒲 π i₄ (a := a) (by rw [h₄]; simp), h₄]
    simp
  rw [v1, v2, v3, v4]
  by_cases hP : π a e <;> by_cases hQ : π a b <;> by_cases hR : π a c <;> simp [hP, hQ, hR]

/-- **App. E, validity on the hull.**  If all words of the scenario are simple, then
`ℌ(𝒲) = conv{v_π}` by Theorem 1, and the inequality `-z₁₄ + z₁₄₂ + z₁₄₃ - z₁₄₂₃ ≤ 0`, which
holds on the vertices `v_π`, holds on `ℌ(𝒲)`.  (The letters are called `a, b, c, e` here, in
place of `1, 2, 3, 4`.) -/
theorem fourth_order_valid_on_H [Fintype L] [DecidableEq L] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (hs : ∀ i, (𝒲 i).Nodup) {a b c e : L} {i₁ i₂ i₃ i₄ : ι}
    (h₁ : 𝒲 i₁ = [a, e]) (h₂ : 𝒲 i₂ = [a, e, b]) (h₃ : 𝒲 i₃ = [a, e, c])
    (h₄ : 𝒲 i₄ = [a, e, b, c]) :
    ∀ z ∈ ℌ 𝒲, (-z i₁ + z i₂ + z i₃ - z i₄).re ≤ 0 := by
  have hconv : Convex ℝ {z : ι → ℂ | (-z i₁ + z i₂ + z i₃ - z i₄).re ≤ 0} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.neg_re,
      Complex.sub_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    nlinarith [mul_nonneg hs (neg_nonneg.mpr hx), mul_nonneg ht (neg_nonneg.mpr hy)]
  -- Theorem 1: `ℌ(𝒲) = conv{v_π}`
  rw [(main_theorem 𝒲 hne hs).2.1]
  refine convexHull_min ?_ hconv
  rintro _ ⟨π, rfl⟩
  exact fourth_order_vertex 𝒲 h₁ h₂ h₃ h₄ π

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **App. E.**  For the tuple `(ρ₁,ρ₂,ρ₃,ρ₄) = (ρ,ρ,σ,σ)`, the left-hand side
`-Δ₁₄ + Δ₁₄₂ + Δ₁₄₃ - Δ₁₄₂₃` of the inequality is `F(ρ,σ)`.  (Letters are numbered from `0`.) -/
theorem fourth_order_functional (ρ σ : Matrix d d ℂ) :
    -Δ ![ρ, ρ, σ, σ] [0, 3] + Δ ![ρ, ρ, σ, σ] [0, 3, 1] +
      Δ ![ρ, ρ, σ, σ] [0, 3, 2] - Δ ![ρ, ρ, σ, σ] [0, 3, 1, 2] = F ρ σ := by
  have hcyc : (ρ * σ * ρ).trace = (ρ * ρ * σ).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  simp [Δ, F, ← Matrix.mul_assoc, hcyc]

omit [Fintype d] [DecidableEq d] in
lemma PosSemidef.normSq_le {S : Matrix d d ℂ} (hS : S.PosSemidef) (i j : d) :
    Complex.normSq (S i j) ≤ (S i i).re * (S j j).re := by
  have h := (hS.submatrix ![i, j]).det_nonneg
  rw [det_fin_two] at h
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hji : S j i = star (S i j) := by
    have := congrFun (congrFun hS.1.eq i) j
    rw [conjTranspose_apply] at this
    rw [← this, star_star]
  have hii : (S i i).im = 0 := by
    have := (Complex.le_def.mp (hS.diag_nonneg (i := i))).2; simpa using this.symm
  have hjj : (S j j).im = 0 := by
    have := (Complex.le_def.mp (hS.diag_nonneg (i := j))).2; simpa using this.symm
  have := (Complex.le_def.mp h).1
  rw [hji] at this
  simp only [Complex.sub_re, Complex.mul_re, hii, hjj, mul_zero, sub_zero, Complex.zero_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at this
  rw [Complex.normSq_apply]
  linarith

/-- The core estimate when `ρ = diag(λ)` with `λ ∈ [0,1]`. -/
lemma F_diag_le (lam : d → ℝ) (hl0 : ∀ i, 0 ≤ lam i) (hl1 : ∀ i, lam i ≤ 1)
    {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    (F (diagonal fun i => (lam i : ℂ)) σ).re ≤
      ((σ * (diagonal fun i => (lam i : ℂ)) * (diagonal fun i => (lam i : ℂ))).trace).re -
        ((σ * (diagonal fun i => (lam i : ℂ))).trace).re ^ 2 := by
  set D := diagonal fun i => (lam i : ℂ)
  set s : d → ℝ := fun i => (σ i i).re
  set N : d → d → ℝ := fun i j => Complex.normSq (σ i j)
  have hs0 : ∀ i, 0 ≤ s i := fun i => (Complex.le_def.mp (hσ.diag_nonneg (i := i))).1
  have hsum : ∑ i, s i = 1 := by
    have := congrArg Complex.re hσ1
    simpa [trace, s, Complex.re_sum] using this
  have hN : ∀ i j, N i j ≤ s i * s j := fun i j => PosSemidef.normSq_le hσ i j
  -- explicit traces
  have t1 : ((D * σ).trace).re = ∑ i, lam i * s i := by
    simp [D, trace, diagonal_mul, Complex.re_sum, s]
  have t2 : ((D * D * σ).trace).re = ∑ i, lam i * lam i * s i := by
    simp [D, trace, diagonal_mul, diagonal_mul_diagonal, Complex.re_sum, s, mul_assoc]
  -- `Tr(ρσ²) = ∑ λ_i |σ_ij|²` and `Tr(ρσρσ) = ∑ λ_i λ_j |σ_ij|²`
  have t3 : ((D * σ * σ).trace).re = ∑ i, ∑ j, lam i * N i j :=
    (congrArg Complex.re (trace_diagonal_mul_mul lam hσ.1)).trans (Complex.ofReal_re _)
  have t4 : ((D * σ * D * σ).trace).re = ∑ i, ∑ j, lam i * lam j * N i j :=
    (congrArg Complex.re (trace_diagonal_mul_diagonal_mul lam lam hσ.1)).trans
      (Complex.ofReal_re _)
  have c1 : (σ * D).trace = (D * σ).trace := trace_mul_comm _ _
  have c2 : (σ * D * D).trace = (D * D * σ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]
  rw [c1, c2]
  unfold F
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re]
  rw [t1, t2, t3, t4]
  set μ := ∑ i, lam i * s i
  -- ∑ λᵢ(1-λⱼ)Nᵢⱼ ≤ ∑ λᵢ(1-λⱼ)sᵢsⱼ = μ(1-μ)
  have key : ∑ i, ∑ j, lam i * (1 - lam j) * N i j ≤ μ * (1 - μ) := by
    calc ∑ i, ∑ j, lam i * (1 - lam j) * N i j
        ≤ ∑ i, ∑ j, lam i * (1 - lam j) * (s i * s j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hN i j) (mul_nonneg (hl0 i) (sub_nonneg.mpr (hl1 j)))
      _ = μ * (1 - μ) := by
          have : ∑ j, (1 - lam j) * s j = 1 - μ := by
            simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hsum, μ]
          rw [← this, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have expand : ∑ i, ∑ j, lam i * N i j - ∑ i, ∑ j, lam i * lam j * N i j =
      ∑ i, ∑ j, lam i * (1 - lam j) * N i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  nlinarith [key, expand]

/-- **Proposition 4 (`prop:fourth_order`), the chain of inequalities of its proof.**  For all
density matrices `ρ, σ` in every dimension,
`F(ρ,σ) ≤ Tr(σρ²) - Tr(σρ)² ≤ Tr(ρσ)(1 - Tr(ρσ)) ≤ 1/4`.  (All quantities are real; we compare
real parts, and `F_im_eq_zero` shows that `F` is real.) -/
theorem fourth_order_bound {ρ σ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    (F ρ σ).re ≤ (σ * ρ * ρ).trace.re - (σ * ρ).trace.re ^ 2 ∧
      (σ * ρ * ρ).trace.re - (σ * ρ).trace.re ^ 2 ≤
        (ρ * σ).trace.re * (1 - (ρ * σ).trace.re) ∧
      (ρ * σ).trace.re * (1 - (ρ * σ).trace.re) ≤ 1 / 4 := by
  -- second and third inequalities
  have h2 : (σ * ρ * ρ).trace.re ≤ (σ * ρ).trace.re := by
    have := (Complex.le_def.mp (trace_mul_nonneg (sub_sq_posSemidef hρ hρ1) hσ)).1
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re, Complex.zero_re, sub_nonneg] at this
    have e1 : (ρ * σ).trace = (σ * ρ).trace := trace_mul_comm _ _
    have e2 : (ρ * ρ * σ).trace = (σ * ρ * ρ).trace := by rw [trace_mul_cycle]
    rwa [e1, e2] at this
  have hc : (ρ * σ).trace = (σ * ρ).trace := trace_mul_comm _ _
  refine ⟨?_, by rw [hc]; nlinarith, by nlinarith [sq_nonneg ((ρ * σ).trace.re - 1 / 2)]⟩
  -- first inequality: pass to the eigenbasis of ρ
  obtain ⟨lam, σ', hl0, hl1, hσ'psd, hσ'1, e⟩ := exists_eigenbasis hρ hρ1 hσ hσ1
  set D : Matrix d d ℂ := diagonal fun i => (lam i : ℂ)
  have eF : F ρ σ = F D σ' := by
    have a1 := e [0, 1] (by simp)
    have a2 := e [0, 0, 1] (by simp)
    have a3 := e [0, 1, 1] (by simp)
    have a4 := e [0, 1, 0, 1] (by simp)
    simp [Δ] at a1 a2 a3 a4
    simp only [F, Matrix.mul_assoc, a1, a2, a3, a4]
  have eA : (σ * ρ * ρ).trace = (σ' * D * D).trace := by
    have := e [1, 0, 0] (by simp); simpa [Δ, Matrix.mul_assoc] using this
  have eB : (σ * ρ).trace = (σ' * D).trace := by
    have := e [1, 0] (by simp); simpa [Δ, Matrix.mul_assoc] using this
  rw [eF, eA, eB]
  exact F_diag_le lam hl0 hl1 hσ'psd hσ'1

omit [DecidableEq d] in
/-- `F(ρ,σ)` is real. -/
theorem F_im_eq_zero {ρ σ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (F ρ σ).im = 0 := by
  have r1 : ((ρ * σ).trace).im = 0 := im_trace_eq_zero_of (by
    rw [conjTranspose_mul, hρ.eq, hσ.eq, trace_mul_comm])
  have r2 : ((ρ * ρ * σ).trace).im = 0 := im_trace_eq_zero_of (by
    simp only [conjTranspose_mul, hρ.eq, hσ.eq]
    rw [trace_mul_comm])
  have r3 : ((ρ * σ * σ).trace).im = 0 := im_trace_eq_zero_of (by
    simp only [conjTranspose_mul, hρ.eq, hσ.eq]
    rw [trace_mul_comm, Matrix.mul_assoc, trace_mul_comm])
  have r4 : ((ρ * σ * ρ * σ).trace).im = 0 := im_trace_eq_zero_of (by
    simp only [conjTranspose_mul, hρ.eq, hσ.eq]
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc])
  simp [F, r1, r2, r3, r4]

/-- **Equality case**: `ρ = |0⟩⟨0|`, `σ = |+⟩⟨+|` gives `F = 1/4`. -/
theorem F_ket0_ketPlus : F ket0 ketPlus = 1 / 4 := by
  simp [F, ket0, ketPlus, trace, Fin.sum_univ_two]
  norm_num

/-- **Proposition 4 (`prop:fourth_order`).**  `F(ρ,σ) ≤ 1/4` for all density matrices `ρ, σ`,
in every dimension. -/
theorem fourth_order_le_quarter {ρ σ : Matrix d d ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) : (F ρ σ).re ≤ 1 / 4 := by
  obtain ⟨h1, h2, h3⟩ := fourth_order_bound hρ hρ1 hσ hσ1
  linarith

end Bargmann
