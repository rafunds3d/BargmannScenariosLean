/-
# App. C: the two worked examples

* `W_11_12_22_midpoint`: for `𝒲 = {(1,1),(1,2),(2,2)}`, the point `(1,½,1)` lies in `ℌ(𝒲)` and
  in `𝔅(𝒲)` but not in `ℑ(𝒲)`.
* `W_six_C`, `W_six_inequalities`: the six-word scenario at the end of App. C.

## Relation to the written proofs

* Midpoint example.  `(1,½,1) ∈ ℌ(𝒲)`: as in the paper, it is the midpoint of the incoherent
  points `(1,0,1)` and `(1,1,1)`.  The paper states the other two claims without proof.  Here,
  `(1,½,1) ∈ 𝔅(𝒲)` is realized by the pure states `|0⟩⟨0|` and `|+⟩⟨+|`, whose overlap is `½`;
  and `(1,½,1) ∉ ℑ(𝒲)` because `∑_λ p_λ² = 1` forces a probability vector to be a point mass,
  so that `∑_λ p^{(1)}_λ p^{(2)}_λ` would be `0` or `1`.
* Six-word example.  `ℌ(𝒲) = ℭ(𝒲)` by Proposition 2 with `k_ℓ = 2`, as in the paper.  The paper
  finds the five vertices by discarding the 0/1 points that violate the transitivity of equality.
  Here the same five points are reached from the other end: `ℭ(𝒲) = conv{v_π}`, and the vectors
  `v_π` are computed for all assignments of the three letters (`W_six_V`); transitivity of
  equality is what rules out the three other 0/1 patterns.  The paper states the inequalities
  without proof; here they are checked on the five vertices and extended by convexity.
-/
import Bargmann.RepeatedLetters

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

/-! ## The scenario `{(1,1),(1,2),(2,2)}` -/

lemma W_11_12_22_ne : ∀ i, W_11_12_22 i ≠ [] := by decide

/-- The two points `(1,0,1)` and `(1,1,1)` of the paper are incoherent: they are the vectors of
the deterministic assignments "different outputs" and "equal outputs". -/
lemma W_11_12_22_points_mem_I :
    (![1, 0, 1] : Fin 3 → ℂ) ∈ ℑ W_11_12_22 ∧ (![1, 1, 1] : Fin 3 → ℂ) ∈ ℑ W_11_12_22 := by
  have hv1 : vα W_11_12_22 (fun l : Fin 2 => l) = ![1, 0, 1] := by
    funext i; fin_cases i <;> simp [vα, W_11_12_22]
  have hv2 : vα W_11_12_22 (fun _ : Fin 2 => (0 : Fin 2)) = ![1, 1, 1] := by
    funext i; fin_cases i <;> simp [vα, W_11_12_22]
  constructor
  · rw [← hv1, vα_eq_vπ_ker]; exact V_subset_I W_11_12_22 W_11_12_22_ne ⟨_, rfl⟩
  · rw [← hv2, vα_eq_vπ_ker]; exact V_subset_I W_11_12_22 W_11_12_22_ne ⟨_, rfl⟩

/-- A probability vector with `∑ p² = 1` takes only the values `0` and `1`. -/
lemma sum_sq_eq_one_zero_one {d : Type*} [Fintype d] {p : d → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (hsq : ∑ k, p k * p k = 1) (k : d) : p k = 0 ∨ p k = 1 := by
  have hterm : ∀ j ∈ (univ : Finset d), 0 ≤ p j - p j * p j := fun j _ => by
    nlinarith [hp0 j, prob_le_one hp0 hp1 j]
  have hsum : ∑ j, (p j - p j * p j) = 0 := by rw [Finset.sum_sub_distrib, hp1, hsq]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum k (Finset.mem_univ k)
  have h' : p k * (1 - p k) = 0 := by linarith
  rcases mul_eq_zero.mp h' with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- **App. C, the midpoint example.**  For `{11,12,22}`, the midpoint `(1,½,1)` of two
incoherent points lies in `ℌ(𝒲)` and in `𝔅(𝒲)` but not in `ℑ(𝒲)`, so `ℑ(𝒲)` is not convex and
`ℑ(𝒲) ≠ ℌ(𝒲)`. -/
theorem W_11_12_22_midpoint :
    ![1, 1/2, 1] ∈ ℌ W_11_12_22 ∧ ![1, 1/2, 1] ∈ 𝔅 W_11_12_22 ∧ ![1, 1/2, 1] ∉ ℑ W_11_12_22 := by
  refine ⟨?_, ?_, ?_⟩
  · -- the midpoint of the two incoherent points `(1,0,1)` and `(1,1,1)`, as in the paper
    obtain ⟨h1, h2⟩ := W_11_12_22_points_mem_I
    show (![1, 1/2, 1] : Fin 3 → ℂ) ∈ convexHull ℝ (ℑ W_11_12_22)
    have := convex_convexHull ℝ (ℑ W_11_12_22) (subset_convexHull ℝ _ h1)
      (subset_convexHull ℝ _ h2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    funext i; fin_cases i <;> simp [Complex.real_smul] <;> norm_num
  · -- `ρ₁ = |0⟩⟨0|`, `ρ₂ = |+⟩⟨+|`
    let ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![ket0, ketPlus]
    refine ⟨Fin 2, inferInstance, inferInstance, ρ, ?_, ?_, ?_⟩
    · intro l; fin_cases l
      · exact ket0_posSemidef
      · exact ketPlus_posSemidef
    · intro l; fin_cases l
      · exact ket0_trace
      · exact ketPlus_trace
    · intro i
      fin_cases i <;> simp [ρ, ket0, ketPlus, W_11_12_22, Δ, trace, Fin.sum_univ_two]
      norm_num
  · intro hz
    obtain ⟨d, _, _, p, hp0, hp1, hz⟩ := (mem_I_iff W_11_12_22 W_11_12_22_ne _).mp hz
    have e0 := hz 0
    have e1 := hz 1
    have e2 := hz 2
    simp only [W_11_12_22, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at e0 e1 e2
    norm_cast at e0 e1 e2
    have h0 := sum_sq_eq_one_zero_one (hp0 0) (hp1 0) (by exact_mod_cast e0.symm)
    have h1 := sum_sq_eq_one_zero_one (hp0 1) (hp1 1) (by exact_mod_cast e2.symm)
    have e1' : ∑ k, p 0 k * p 1 k = 1 / 2 := by
      have h := e1.symm
      have h' : ((∑ k, p 0 k * p 1 k : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by rw [h]; push_cast; ring
      exact Complex.ofReal_injective h'
    classical
    have hcount : ∑ k, p 0 k * p 1 k =
        ((univ.filter (fun k => p 0 k * p 1 k = 1)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases h0 k with h | h <;> rcases h1 k with h' | h' <;> simp [h, h']
    rw [hcount] at e1'
    have : (2 * (univ.filter (fun k => p 0 k * p 1 k = 1)).card : ℝ) = 1 := by linarith
    norm_cast at this
    omega

/-! ## The six-word scenario at the end of App. C -/

/-- The five vertices listed in the paper. -/
def W_sixVertices : Set (Fin 6 → ℂ) :=
  {![0, 0, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1], ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 1, 1]}

lemma all_eq_iff_aux (α : Fin 3 → Fin 3) (x y : Fin 3) (w : List (Fin 3))
    (hw : ∀ a, a ∈ w ↔ a = x ∨ a = y) (hx : x ∈ w) (hy : y ∈ w) :
    (∀ a ∈ w, ∀ b ∈ w, α a = α b) ↔ α x = α y := by
  constructor
  · intro h; exact h x hx y hy
  · intro h a ha b hb
    rcases (hw a).mp ha with rfl | rfl <;> rcases (hw b).mp hb with rfl | rfl <;> simp [h]

lemma ite_one_zero_congr {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    (if p then (1 : ℂ) else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

lemma vα_W_six (α : Fin 3 → Fin 3) :
    vα W_six α = ![if α 0 = α 1 then 1 else 0, if α 0 = α 1 then 1 else 0,
      if α 0 = α 2 then 1 else 0, if α 0 = α 2 then 1 else 0,
      if α 1 = α 2 then 1 else 0, if α 1 = α 2 then 1 else 0] := by
  funext i
  fin_cases i
  · exact ite_one_zero_congr (all_eq_iff_aux α 0 1 [0, 1, 0, 1] (by decide) (by decide) (by decide))
  · exact ite_one_zero_congr (all_eq_iff_aux α 0 1 [0, 0, 1, 1] (by decide) (by decide) (by decide))
  · exact ite_one_zero_congr (all_eq_iff_aux α 0 2 [0, 2, 0, 2] (by decide) (by decide) (by decide))
  · exact ite_one_zero_congr (all_eq_iff_aux α 0 2 [0, 0, 2, 2] (by decide) (by decide) (by decide))
  · exact ite_one_zero_congr (all_eq_iff_aux α 1 2 [1, 2, 1, 2] (by decide) (by decide) (by decide))
  · exact ite_one_zero_congr (all_eq_iff_aux α 1 2 [1, 1, 2, 2] (by decide) (by decide) (by decide))

lemma W_six_V : V W_six = W_sixVertices := by
  rw [V_eq_range_vα]
  ext v
  simp only [Set.mem_range, W_sixVertices, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, rfl⟩
    rw [vα_W_six]
    by_cases h01 : α 0 = α 1 <;> by_cases h02 : α 0 = α 2 <;> by_cases h12 : α 1 = α 2
    · right; left; simp [h01, h12]
    · exact absurd (h01.symm.trans h02) h12
    · exact absurd (h01.trans h12) h02
    · right; right; left; simp [h01, h12]
    · exact absurd (h02.trans h12.symm) h01
    · right; right; right; left; simp [h02, h12, Ne.symm h12]
    · right; right; right; right; simp [h02, h12]
    · left; simp [h01, h02, h12]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨![0, 1, 2], by rw [vα_W_six]; simp⟩
    · exact ⟨![0, 0, 0], by rw [vα_W_six]; simp⟩
    · exact ⟨![0, 0, 1], by rw [vα_W_six]; simp⟩
    · exact ⟨![0, 1, 0], by rw [vα_W_six]; simp⟩
    · exact ⟨![0, 1, 1], by rw [vα_W_six]; simp⟩

/-- The six-word scenario satisfies the hypotheses of Proposition 2 with `k_ℓ = 2`, so that
`ℌ(𝒲) = ℭ(𝒲)`.  The polytope `ℭ(𝒲)` is the convex hull of the five listed points, and these are
exactly its extreme points. -/
theorem W_six_C : ℌ W_six = ℭ W_six ∧ ℭ W_six = convexHull ℝ W_sixVertices ∧
    (ℭ W_six).extremePoints ℝ = W_sixVertices := by
  have hne : ∀ i, W_six i ≠ [] := by decide
  have h := uniform_multiplicity W_six hne (by decide) (fun _ => 2) (fun _ => by norm_num)
    (by decide)
  have hC : ℭ W_six = convexHull ℝ W_sixVertices := by rw [C_eq_convexHull_V, W_six_V]
  refine ⟨h.1, hC, ?_⟩
  rw [hC, ← W_six_V, extremePoints_convexHull_V]

/-- The inequality `z₁₁₂₂ + z₁₁₃₃ - z₂₂₃₃ ≤ 1` (and its sign permutations) holds on `ℭ(𝒲)`, as do
the equalities `z_{ℓℓℓ'ℓ'} = z_{ℓℓ'ℓℓ'}`. -/
theorem W_six_inequalities :
    ∀ z ∈ ℭ W_six, (z 1 + z 3 - z 5).re ≤ 1 ∧ (z 1 - z 3 + z 5).re ≤ 1 ∧
      (-z 1 + z 3 + z 5).re ≤ 1 ∧ z 0 = z 1 ∧ z 2 = z 3 ∧ z 4 = z 5 := by
  rw [W_six_C.2.1]
  refine convexHull_min (t := {z : Fin 6 → ℂ | (z 1 + z 3 - z 5).re ≤ 1 ∧ (z 1 - z 3 + z 5).re ≤ 1 ∧
      (-z 1 + z 3 + z 5).re ≤ 1 ∧ z 0 = z 1 ∧ z 2 = z 3 ∧ z 4 = z 5}) ?_ ?_
  · intro v hv
    simp only [W_sixVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx y hy s t hs ht hst
    obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
    obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.sub_re,
      Complex.neg_re, Complex.smul_re, smul_eq_mul] at hx1 hx2 hx3 hy1 hy2 hy3 ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by rw [hx4, hy4], by rw [hx5, hy5],
      by rw [hx6, hy6]⟩

end Bargmann
