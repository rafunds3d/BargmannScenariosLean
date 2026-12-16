/-
# Appendices A and B: geometry of the quantum sets

* App. A: for length-homogeneous scenarios `𝔔(𝒲)` is a convex cone, so `Conv[𝔔(𝒲)] = 𝔔(𝒲)`;
  if moreover all words `(ℓ,…,ℓ)` belong to `𝒲`, the cone is pointed.
* App. B: for length-homogeneous scenarios whose words contain two distinct letters, `𝔅(𝒲)` is
  star-shaped with centre `0`; for every scenario `𝔅(𝒲)` is closed under the Hadamard
  (entrywise) product.

## Relation to the written proofs

* Convexity and cone property of `𝔔(𝒲)` (`convex_Q`, `smul_mem_Q`): the constructions of the
  paper, `ϱ_ℓ = α^{1/m} ρ_ℓ ⊕ (1-α)^{1/m} σ_ℓ` and `λ^{1/m} ρ_ℓ`.
* Pointedness (`Q_pointed`): the argument of the paper.  The coordinates of the words `(ℓ,…,ℓ)`
  are `z_{(ℓ,…,ℓ)} = Tr(ρ_ℓ^m) = ∑_{λ ∈ spec(ρ_ℓ)} λ^m ≥ 0` (`IsHermitian.trace_pow_eq`, in
  `Bargmann/Spectral.lean`), so `z ∈ 𝔔(𝒲)` and `-z ∈ 𝔔(𝒲)` force `Tr(ρ_ℓ^m) = 0`; then all
  eigenvalues of `ρ_ℓ` vanish and `ρ_ℓ = 0` (`PosSemidef.eq_zero_of_trace_pow_eq_zero`).  One
  small difference: the paper adds these coordinates into a single functional
  `f(z) = ∑_ℓ z_{(ℓ,…,ℓ)}`, whereas the Lean proof uses each term of this sum on its own.  The
  argument is the same, and it avoids assuming that the set of letters is finite.
* Star-shapedness (`B_starShaped`, `zero_mem_B`): the construction of the paper,
  `ϱ_ℓ = ν^{1/m} ρ_ℓ ⊕ (1-ν^{1/m}) |ℓ⟩⟨ℓ|`.
* Hadamard products (`hadamard_mem_B`): the construction of the paper, `ϱ_ℓ = ρ_ℓ ⊗ σ_ℓ`.
-/
import Bargmann.Spectral
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Matrix Finset
open scoped ComplexOrder
open scoped Kronecker Pointwise

namespace Bargmann

variable {L : Type} {ι : Type*}

section Blocks
variable {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']

lemma list_prod_map_fromBlocks (ρ : L → Matrix d d ℂ) (σ : L → Matrix d' d' ℂ) (w : List L) :
    (w.map (fun l => fromBlocks (ρ l) 0 0 (σ l))).prod =
      fromBlocks (w.map ρ).prod 0 0 (w.map σ).prod := by
  induction w with
  | nil => simp [fromBlocks_one]
  | cons a w ih => simp [ih, fromBlocks_multiply]

omit [DecidableEq d] [DecidableEq d'] in
lemma trace_fromBlocks_eq (X₁₁ : Matrix d d ℂ) (X₁₂ : Matrix d d' ℂ) (X₂₁ : Matrix d' d ℂ)
    (X₂₂ : Matrix d' d' ℂ) : (fromBlocks X₁₁ X₁₂ X₂₁ X₂₂).trace = X₁₁.trace + X₂₂.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- Bargmann invariants of a direct sum `ρ ⊕ σ` add up. -/
lemma bargmann_fromBlocks (ρ : L → Matrix d d ℂ) (σ : L → Matrix d' d' ℂ) (w : List L) :
    Δ (fun l => fromBlocks (ρ l) 0 0 (σ l)) w = Δ ρ w + Δ σ w := by
  simp only [Δ, list_prod_map_fromBlocks, trace_fromBlocks_eq]

omit [DecidableEq d] [DecidableEq d'] in
lemma posSemidef_fromBlocks_diag {A : Matrix d d ℂ} {D : Matrix d' d' ℂ} (hA : A.PosSemidef)
    (hD : D.PosSemidef) : (fromBlocks A 0 0 D).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.fromBlocks (by simp) hD.1) fun x => ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, add_zero, zero_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

lemma list_prod_map_smul (c : L → ℂ) (ρ : L → Matrix d d ℂ) (w : List L) :
    (w.map (fun l => c l • ρ l)).prod = (w.map c).prod • (w.map ρ).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]; rw [smul_smul, mul_comm]

lemma bargmann_smul (c : L → ℂ) (ρ : L → Matrix d d ℂ) (w : List L) :
    Δ (fun l => c l • ρ l) w = (w.map c).prod * Δ ρ w := by
  simp [Δ, list_prod_map_smul, trace_smul]

lemma bargmann_smul_const (c : ℂ) (ρ : L → Matrix d d ℂ) (w : List L) :
    Δ (fun l => c • ρ l) w = c ^ w.length * Δ ρ w := by
  rw [bargmann_smul (fun _ => c)]; simp

lemma list_prod_map_kronecker (ρ : L → Matrix d d ℂ) (σ : L → Matrix d' d' ℂ) (w : List L) :
    (w.map (fun l => ρ l ⊗ₖ σ l)).prod = (w.map ρ).prod ⊗ₖ (w.map σ).prod := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_kronecker_mul]

/-- Bargmann invariants of a tensor product `ρ ⊗ σ` multiply. -/
lemma bargmann_kronecker (ρ : L → Matrix d d ℂ) (σ : L → Matrix d' d' ℂ) (w : List L) :
    Δ (fun l => ρ l ⊗ₖ σ l) w = Δ ρ w * Δ σ w := by
  simp [Δ, list_prod_map_kronecker, trace_kronecker]

end Blocks

lemma root_pow_eq {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : m ≠ 0) :
    (((a ^ (m⁻¹ : ℝ) : ℝ) : ℂ)) ^ m = (a : ℂ) := by
  rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ha hm]

lemma ofReal_nonneg_smul_posSemidef {d : Type*} [Fintype d] {A : Matrix d d ℂ}
    (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hc)

/-! ## Appendix A -/

/-- App. A: for a length-homogeneous scenario (all words of length `m ≥ 1`), `𝔔(𝒲)` is convex. -/
theorem convex_Q (𝒲 : ι → List L) {m : ℕ} (hm : m ≠ 0) (h : LengthHomogeneous 𝒲 m) :
    Convex ℝ (𝔔 𝒲) := by
  rintro z₁ ⟨d, _, _, ρ, hρ, hz₁⟩ z₂ ⟨d', _, _, σ, hσ, hz₂⟩ a b ha hb hab
  set ca : ℝ := a ^ (m⁻¹ : ℝ)
  set cb : ℝ := b ^ (m⁻¹ : ℝ)
  refine ⟨d ⊕ d', inferInstance, inferInstance,
    fun l => fromBlocks ((ca : ℂ) • ρ l) 0 0 ((cb : ℂ) • σ l),
    fun l => posSemidef_fromBlocks_diag
      (ofReal_nonneg_smul_posSemidef (hρ l) (Real.rpow_nonneg ha _))
      (ofReal_nonneg_smul_posSemidef (hσ l) (Real.rpow_nonneg hb _)), fun i => ?_⟩
  rw [bargmann_fromBlocks, bargmann_smul_const, bargmann_smul_const, h i, root_pow_eq ha hm,
    root_pow_eq hb hm, ← hz₁ i, ← hz₂ i]
  simp [Complex.real_smul]

/-- App. A: for a length-homogeneous scenario, `𝔔(𝒲)` is a cone. -/
theorem smul_mem_Q (𝒲 : ι → List L) {m : ℕ} (hm : m ≠ 0) (h : LengthHomogeneous 𝒲 m)
    {z : ι → ℂ} (hz : z ∈ 𝔔 𝒲) {t : ℝ} (ht : 0 ≤ t) : t • z ∈ 𝔔 𝒲 := by
  obtain ⟨d, _, _, ρ, hρ, hz⟩ := hz
  refine ⟨d, inferInstance, inferInstance, fun l => ((t ^ (m⁻¹ : ℝ) : ℝ) : ℂ) • ρ l,
    fun l => ofReal_nonneg_smul_posSemidef (hρ l) (Real.rpow_nonneg ht _), fun i => ?_⟩
  rw [bargmann_smul_const, h i, root_pow_eq ht hm, ← hz i]
  simp [Complex.real_smul]

/-- App. A: `Conv[𝔔(𝒲)] = 𝔔(𝒲)` for length-homogeneous scenarios (used after Eq. (7)). -/
theorem convexHull_Q_eq (𝒲 : ι → List L) {m : ℕ} (hm : m ≠ 0) (h : LengthHomogeneous 𝒲 m) :
    convexHull ℝ (𝔔 𝒲) = 𝔔 𝒲 :=
  (convex_Q 𝒲 hm h).convexHull_eq

lemma zero_mem_Q (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) : (0 : ι → ℂ) ∈ 𝔔 𝒲 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, fun _ => PosSemidef.zero, fun i => ?_⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne i)
  simp only [Pi.zero_apply, Δ]
  rw [List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, rfl⟩), trace_zero]

/-- App. A: if `𝒲` is length-homogeneous and contains every word `(ℓ,…,ℓ)`, the cone `𝔔(𝒲)` is
pointed: `𝔔(𝒲) ∩ -𝔔(𝒲) = {0}`. -/
theorem Q_pointed (𝒲 : ι → List L) {m : ℕ} (hm : m ≠ 0) (h : LengthHomogeneous 𝒲 m)
    (hrep : ∀ l, ∃ i, 𝒲 i = List.replicate m l) :
    𝔔 𝒲 ∩ (-𝔔 𝒲) = {0} := by
  have hne : ∀ i, 𝒲 i ≠ [] := fun i hi => hm (by rw [← h i, hi]; rfl)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨d, _, _, ρ, hρ, hz⟩, ⟨d', _, _, σ, hσ, hz'⟩⟩
    have hrepval : ∀ l i, 𝒲 i = List.replicate m l →
        z i = (ρ l ^ m).trace ∧ -z i = (σ l ^ m).trace := by
      intro l i hi
      refine ⟨by rw [hz i, hi]; simp [Δ], ?_⟩
      have := hz' i; simp only [Pi.neg_apply] at this; rw [this, hi]; simp [Δ]
    have hρ0 : ∀ l, ρ l = 0 := by
      intro l
      obtain ⟨i, hi⟩ := hrep l
      obtain ⟨h1, h2⟩ := hrepval l i hi
      -- `Tr(ρ_ℓ^m) = ∑ λ^m ≥ 0` over the spectrum, and likewise for `σ_ℓ`
      have n1 : 0 ≤ (ρ l ^ m).trace := PosSemidef.trace_pow_nonneg (hρ l) hm
      have n2 : 0 ≤ (σ l ^ m).trace := PosSemidef.trace_pow_nonneg (hσ l) hm
      have : (ρ l ^ m).trace = 0 := by
        rw [← h1] at n1; rw [← h2] at n2
        rw [← h1]; exact le_antisymm (neg_nonneg.mp n2) n1
      -- `∑ λ^m = 0` forces all eigenvalues of `ρ_ℓ` to vanish
      exact PosSemidef.eq_zero_of_trace_pow_eq_zero (hρ l) hm this
    funext i
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne i)
    rw [hz i, Pi.zero_apply, Δ, List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, hρ0 a⟩),
      trace_zero]
  · rintro rfl
    exact ⟨zero_mem_Q 𝒲 hne, by simpa using zero_mem_Q 𝒲 hne⟩

/-! ## Appendix B -/

section StarShaped
variable [Fintype L] [DecidableEq L]

/-- The basis projectors `|ℓ⟩⟨ℓ|` on `ℂ^L`. -/
def basisProj (l : L) : Matrix L L ℂ := diagonal (fun k => if k = l then 1 else 0)

lemma bargmann_basisProj (w : List L) (hw : ∃ a ∈ w, ∃ b ∈ w, a ≠ b) :
    Δ basisProj w = 0 := by
  unfold basisProj
  rw [bargmann_diagonal]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := hw
  by_cases hk : k = a
  · subst hk
    exact List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, by simp [hab]⟩)
  · exact List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, by simp [hk]⟩)

omit [Fintype L] in
lemma basisProj_posSemidef (l : L) : (basisProj l).PosSemidef :=
  PosSemidef.diagonal fun k => by dsimp; split_ifs <;> simp

lemma basisProj_trace (l : L) : (basisProj l).trace = 1 := by
  simp [basisProj, trace_diagonal]

/-- App. B: `0 ∈ 𝔅(𝒲)` when every word contains two distinct letters. -/
theorem zero_mem_B (𝒲 : ι → List L) (hdist : ∀ i, ∃ a ∈ 𝒲 i, ∃ b ∈ 𝒲 i, a ≠ b) :
    (0 : ι → ℂ) ∈ 𝔅 𝒲 :=
  ⟨L, inferInstance, inferInstance, basisProj, basisProj_posSemidef, basisProj_trace,
    fun i => (bargmann_basisProj _ (hdist i)).symm⟩

/-- App. B: for length-homogeneous scenarios in which every word contains at least two distinct
letters, `𝔅(𝒲)` is star-shaped with centre `0`. -/
theorem B_starShaped (𝒲 : ι → List L) {m : ℕ} (hm : m ≠ 0) (h : LengthHomogeneous 𝒲 m)
    (hdist : ∀ i, ∃ a ∈ 𝒲 i, ∃ b ∈ 𝒲 i, a ≠ b) {z : ι → ℂ} (hz : z ∈ 𝔅 𝒲)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) : ν • z ∈ 𝔅 𝒲 := by
  obtain ⟨d, _, _, ρ, hρ, hρ1, hz⟩ := hz
  set c : ℝ := ν ^ (m⁻¹ : ℝ)
  have hc0 : 0 ≤ c := Real.rpow_nonneg hν0 _
  have hc1 : c ≤ 1 := Real.rpow_le_one hν0 hν1 (by positivity)
  refine ⟨d ⊕ L, inferInstance, inferInstance,
    fun l => fromBlocks ((c : ℂ) • ρ l) 0 0 (((1 - c : ℝ) : ℂ) • basisProj l),
    fun l => posSemidef_fromBlocks_diag (ofReal_nonneg_smul_posSemidef (hρ l) hc0)
      (ofReal_nonneg_smul_posSemidef (basisProj_posSemidef l) (by linarith)),
    fun l => ?_, fun i => ?_⟩
  · rw [trace_fromBlocks_eq, trace_smul, trace_smul, hρ1, basisProj_trace]
    simp
  · rw [bargmann_fromBlocks, bargmann_smul_const, bargmann_smul_const,
      bargmann_basisProj _ (hdist i), h i, root_pow_eq hν0 hm, ← hz i]
    simp [Complex.real_smul]

end StarShaped

/-- App. B: `𝔅(𝒲)` is closed under the Hadamard product, for every scenario. -/
theorem hadamard_mem_B (𝒲 : ι → List L) {z₁ z₂ : ι → ℂ} (h₁ : z₁ ∈ 𝔅 𝒲)
    (h₂ : z₂ ∈ 𝔅 𝒲) : z₁ * z₂ ∈ 𝔅 𝒲 := by
  obtain ⟨d, _, _, ρ, hρ, hρ1, hz₁⟩ := h₁
  obtain ⟨d', _, _, σ, hσ, hσ1, hz₂⟩ := h₂
  refine ⟨d × d', inferInstance, inferInstance, fun l => ρ l ⊗ₖ σ l,
    fun l => (hρ l).kronecker (hσ l), fun l => by rw [trace_kronecker, hρ1, hσ1, one_mul],
    fun i => ?_⟩
  rw [bargmann_kronecker, Pi.mul_apply, hz₁ i, hz₂ i]

end Bargmann
