/-
# The chain of hulls `ℑ(𝒲) ⊆ ℌ(𝒲) ⊆ Conv[𝔅(𝒲)] ⊆ Conv[𝔔(𝒲)]`  (Eq. (7), `eq:hull_chain`)

## Relation to the written proof

Same argument as in the main text of the paper: incoherent states are normalized states
(`I_subset_B`), normalized states are positive operators (`B_subset_Q`), and taking convex hulls
preserves inclusions.  The only detail that is added is the verification that `U diag(p) U†` is
positive semidefinite and has unit trace.

The file also defines the two qubit states `|0⟩⟨0|` and `|+⟩⟨+|` used in the examples.
-/
import Bargmann.Basic

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

variable {L : Type} {ι : Type*}

/-- Incoherent states are positive semidefinite. -/
lemma posSemidef_conj_diagonal {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ k, 0 ≤ p k) :
    ((U : Matrix d d ℂ) * diagonal (fun k => (p k : ℂ)) * star (U : Matrix d d ℂ)).PosSemidef := by
  have hD : (diagonal (fun k => (p k : ℂ))).PosSemidef :=
    PosSemidef.diagonal fun k => by simpa using Complex.zero_le_real.mpr (hp k)
  simpa [Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same (U : Matrix d d ℂ)

lemma trace_conj_diagonal {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (p : d → ℝ) :
    ((U : Matrix d d ℂ) * diagonal (fun k => (p k : ℂ)) * star (U : Matrix d d ℂ)).trace =
      ((∑ k, p k : ℝ) : ℂ) := by
  rw [trace_conj, trace_diagonal]; push_cast; rfl

/-- `ℑ(𝒲) ⊆ 𝔅(𝒲)`: incoherent tuples are tuples of normalized states. -/
theorem I_subset_B (𝒲 : ι → List L) : ℑ 𝒲 ⊆ 𝔅 𝒲 := by
  rintro z ⟨d, _, _, U, p, hp0, hp1, hz⟩
  exact ⟨d, inferInstance, inferInstance, _, fun l => posSemidef_conj_diagonal U (p l) (hp0 l),
    fun l => by rw [trace_conj_diagonal, hp1]; simp, hz⟩

/-- `𝔅(𝒲) ⊆ 𝔔(𝒲)`: normalized states are positive operators. -/
theorem B_subset_Q (𝒲 : ι → List L) : 𝔅 𝒲 ⊆ 𝔔 𝒲 := by
  rintro z ⟨d, _, _, ρ, hρ, -, hz⟩
  exact ⟨d, inferInstance, inferInstance, ρ, hρ, hz⟩

/-- **The chain of hulls**, Eq. (7):
`ℑ(𝒲) ⊆ ℌ(𝒲) ⊆ Conv[𝔅(𝒲)] ⊆ Conv[𝔔(𝒲)]`, for every Bargmann scenario. -/
theorem hull_chain (𝒲 : ι → List L) :
    ℑ 𝒲 ⊆ ℌ 𝒲 ∧ ℌ 𝒲 ⊆ convexHull ℝ (𝔅 𝒲) ∧
      convexHull ℝ (𝔅 𝒲) ⊆ convexHull ℝ (𝔔 𝒲) :=
  ⟨subset_convexHull ℝ _, convexHull_mono (I_subset_B 𝒲),
    convexHull_mono (B_subset_Q 𝒲)⟩

/-! ## Two qubit states used in examples -/

/-- `|0⟩⟨0|`. -/
def ket0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- `|+⟩⟨+|`. -/
noncomputable def ketPlus : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/2; 1/2, 1/2]

lemma ket0_eq_diagonal : ket0 = diagonal ![1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ket0]

lemma ket0_posSemidef : ket0.PosSemidef := by
  rw [ket0_eq_diagonal]; exact PosSemidef.diagonal fun k => by fin_cases k <;> simp

lemma ketPlus_eq : ketPlus = ((1 / 2 : ℝ) : ℂ) • vecMulVec ![1, 1] (star ![1, 1]) := by
  ext i j; rw [Matrix.smul_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [ketPlus]

lemma ketPlus_posSemidef : ketPlus.PosSemidef := by
  rw [ketPlus_eq]
  exact (posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (by norm_num))

lemma ket0_trace : ket0.trace = 1 := by simp [ket0, trace, Fin.sum_univ_two]

lemma ketPlus_trace : ketPlus.trace = 1 := by
  simp [ketPlus, trace, Fin.sum_univ_two]; norm_num

end Bargmann
