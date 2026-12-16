/-
# Theorem 1 (the main structural result, `thm:main`, App. C)

If every word of `𝒲` has pairwise distinct letters, then
`ℌ(𝒲) = ℭ(𝒲) = conv{v_π | π a partition of L}`, a convex 0/1-polytope whose extreme points
are exactly the vectors `v_π`.

## Relation to the written proof

The Lean proof follows the proof written in App. C, step by step.

1. `ℭ(𝒲)` is convex (`convex_C`, in `Basic.lean`): a mixture supported on two disjoint copies of
   the alphabets.
2. `ℭ(𝒲) = conv{v_π}` for every scenario (`C_eq_convexHull_V`, in `Basic.lean`).
3. For simple words `ℑ(𝒲) ⊆ ℭ(𝒲)` (`I_subset_C_of_simple`): the weights
   `q_α = ∏_ℓ p^{(ℓ)}_{α(ℓ)}` of the paper, that is, independent random variables.  As in the
   paper, this is the only step that uses that the words are simple.
4. `v_π ∈ ℑ(𝒲)` for every scenario (`V_subset_I`): delta distributions, as in the paper.  Hence
   `ℭ(𝒲) ⊆ ℌ(𝒲)` for every scenario (`C_subset_H`).
5. Steps 1 and 3 give `ℌ(𝒲) ⊆ ℭ(𝒲)`, and step 4 gives the converse (`main_theorem`).

One fact is added to what the paper proves: the extreme points of `ℭ(𝒲) = conv{v_π}`, in every
scenario, and hence of `ℌ(𝒲)` when the words are simple, are exactly the `v_π`
(`extremePoints_convexHull_V`).  The paper says so in the main text without proof.  The argument
here is the standard one: a 0/1 point of a subset of the cube `[0,1]^𝒲` is an extreme point of it.
-/
import Bargmann.Chain

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

variable {L : Type} {ι : Type*} [Fintype L] [DecidableEq L]

/-- Deterministic assignments are incoherent: `v_π ∈ ℑ(𝒲)` for every scenario
(any multiplicities). -/
theorem V_subset_I (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) : V 𝒲 ⊆ ℑ 𝒲 := by
  rintro _ ⟨π, rfl⟩
  rw [vπ_eq_vα]
  set α : L → L := fun l => (Quotient.mk π l).out
  rw [mem_I_iff 𝒲 hne]
  refine ⟨L, inferInstance, inferInstance, fun l k => if α l = k then 1 else 0,
    fun l k => by show (0:ℝ) ≤ if α l = k then 1 else 0; split_ifs <;> norm_num,
    fun l => by simp, fun i => ?_⟩
  have hS : (𝒲 i).toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne i)
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  have key : ∀ k, ((𝒲 i).map (fun l => (((if α l = k then 1 else 0 : ℝ)) : ℂ))).prod =
      ((∏ l ∈ (𝒲 i).toFinset, (if α l = k then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    intro k
    rw [Finset.prod_list_map_count]
    push_cast
    refine Finset.prod_congr rfl fun l hl => ?_
    have hc : (𝒲 i).count l ≠ 0 := (List.count_pos_iff.mpr (List.mem_toFinset.mp hl)).ne'
    split_ifs <;> simp [hc]
  simp_rw [key]
  rw [← Complex.ofReal_sum, ← const_indicator _ hS]
  unfold vα
  simp only [List.mem_toFinset]
  split_ifs <;> simp

/-- For arbitrary scenarios `ℭ(𝒲) ⊆ ℌ(𝒲)`. -/
theorem C_subset_H (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) : ℭ 𝒲 ⊆ ℌ 𝒲 := by
  rw [C_eq_convexHull_V]
  exact convexHull_mono (V_subset_I 𝒲 hne)

/-- The only step that uses simplicity: for simple words, incoherent tuples are equal-output
probabilities of independent random variables, hence `ℑ(𝒲) ⊆ ℭ(𝒲)`. -/
theorem I_subset_C_of_simple (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ [])
    (hs : ∀ i, (𝒲 i).Nodup) : ℑ 𝒲 ⊆ ℭ 𝒲 := by
  intro z hz
  obtain ⟨d, _, _, p, hp0, hp1, hz⟩ := (mem_I_iff 𝒲 hne z).mp hz
  have : z = fun i => ∑ k, ∏ l ∈ (𝒲 i).toFinset, (p l k : ℂ) := by
    funext i
    rw [hz i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.prod_toFinset _ (hs i)]
  rw [this]
  exact indep_mem_C 𝒲 hne p hp0 hp1

/-- The cube `[0,1]^𝒲` (real points). -/
def cube (ι : Type*) : Set (ι → ℂ) := {z | ∀ i, (z i).im = 0 ∧ 0 ≤ (z i).re ∧ (z i).re ≤ 1}

lemma convex_cube : Convex ℝ (cube ι) := by
  intro x hx y hy a b ha hb hab i
  obtain ⟨hx1, hx2, hx3⟩ := hx i
  obtain ⟨hy1, hy2, hy3⟩ := hy i
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.add_re, Complex.smul_im,
    Complex.smul_re, smul_eq_mul, hx1, hy1, mul_zero, add_zero]
  refine ⟨trivial, by positivity, by nlinarith⟩

omit [Fintype L] [DecidableEq L] in
lemma V_subset_cube (𝒲 : ι → List L) : V 𝒲 ⊆ cube ι := by
  rintro _ ⟨π, rfl⟩ i
  rcases vπ_zero_or_one 𝒲 π i with h | h <;> simp [h]

/-- A 0/1 point of a subset of the cube is an extreme point of it. -/
lemma mem_extremePoints_of_zeroOne {A : Set (ι → ℂ)} (hA : A ⊆ cube ι) {v : ι → ℂ}
    (hv : v ∈ A) (h01 : ∀ i, v i = 0 ∨ v i = 1) : v ∈ A.extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨hv, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hv'⟩ := hxy
  have hcoord : ∀ i, x i = v i ∧ y i = v i := by
    intro i
    obtain ⟨hx1, hx2, hx3⟩ := hA hx i
    obtain ⟨hy1, hy2, hy3⟩ := hA hy i
    have hre : (v i).re = a * (x i).re + b * (y i).re := by
      rw [← hv']; simp
    rcases h01 i with h | h
    · rw [h] at hre ⊢
      simp only [Complex.zero_re] at hre
      have h1 : (x i).re = 0 := by nlinarith [mul_nonneg ha.le hx2, mul_nonneg hb.le hy2]
      have h2 : (y i).re = 0 := by nlinarith [mul_nonneg ha.le hx2, mul_nonneg hb.le hy2]
      exact ⟨Complex.ext (by simp [h1]) (by simp [hx1]), Complex.ext (by simp [h2]) (by simp [hy1])⟩
    · rw [h] at hre ⊢
      simp only [Complex.one_re] at hre
      have h1 : (x i).re = 1 := by
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx3), mul_nonneg hb.le (sub_nonneg.mpr hy3)]
      have h2 : (y i).re = 1 := by
        nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx3), mul_nonneg hb.le (sub_nonneg.mpr hy3)]
      exact ⟨Complex.ext (by simp [h1]) (by simp [hx1]), Complex.ext (by simp [h2]) (by simp [hy1])⟩
  exact ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2⟩

omit [Fintype L] [DecidableEq L] in
/-- The extreme points of `conv{v_π}` are exactly the `v_π`. -/
theorem extremePoints_convexHull_V (𝒲 : ι → List L) :
    (convexHull ℝ (V 𝒲)).extremePoints ℝ = V 𝒲 := by
  refine (extremePoints_convexHull_subset).antisymm fun v hv => ?_
  refine mem_extremePoints_of_zeroOne (convexHull_min (V_subset_cube 𝒲) convex_cube)
    (subset_convexHull ℝ _ hv) ?_
  obtain ⟨π, rfl⟩ := hv
  exact vπ_zero_or_one 𝒲 π

/-- **Theorem 1 (`thm:main`).**  Let `𝒲` be a Bargmann scenario in which every word is
simple (pairwise distinct letters).  Then
* `ℌ(𝒲) = ℭ(𝒲)`;
* `ℌ(𝒲) = conv{v_π | π a partition of L}`;
* the set `{v_π}` is finite and consists of 0/1 vectors (so `ℌ(𝒲)` is a convex 0/1-polytope);
* the extreme points of `ℌ(𝒲)` are exactly the `v_π`. -/
theorem main_theorem (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) (hs : ∀ i, (𝒲 i).Nodup) :
    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) ∧ (V 𝒲).Finite ∧
      (∀ v ∈ V 𝒲, ∀ i, v i = 0 ∨ v i = 1) ∧ (ℌ 𝒲).extremePoints ℝ = V 𝒲 := by
  have hHC : ℌ 𝒲 = ℭ 𝒲 :=
    (convexHull_min (I_subset_C_of_simple 𝒲 hne hs) (convex_C 𝒲)).antisymm
      (C_subset_H 𝒲 hne)
  have hHV : ℌ 𝒲 = convexHull ℝ (V 𝒲) := hHC.trans (C_eq_convexHull_V 𝒲)
  refine ⟨hHC, hHV, V_finite 𝒲, ?_, by rw [hHV, extremePoints_convexHull_V]⟩
  rintro _ ⟨π, rfl⟩ i
  exact vπ_zero_or_one 𝒲 π i

end Bargmann
