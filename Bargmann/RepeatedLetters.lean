/-
# App. C: scenarios with repeated letters

* `uniform_multiplicity`: Proposition 2 (uniform multiplicities, `prop:uniform_multiplicity`).
* `split_relaxation`: the sound relaxation `ℌ(𝒲) ⊆ ℭ(𝒲_split)`.

## Relation to the written proofs

* Proposition 2: same construction as in the paper.  On the enlarged alphabet
  `Λ ⊔ {⋆_ℓ | ℓ ∈ L}` (here the sum type `d ⊕ L`) one takes `q^{(ℓ)}_λ = (p^{(ℓ)}_λ)^{k_ℓ}`,
  puts the remaining mass of `q^{(ℓ)}` on `⋆_ℓ`, and uses independent random variables with these
  laws.  Words of length one are treated separately, as in the paper.
* Splitting relaxation: same argument as in the paper (independent random variables `M_{(ℓ,j)}`
  with law `p^{(ℓ)}`, and convexity of `ℭ(𝒲_split)`).  The statement is slightly more general:
  it holds for every relabelling of the words into words with pairwise distinct letters.  The
  relabelling `(ℓ,j)` of the paper is constructed in `Split.lean`.
-/
import Bargmann.MainTheorem

open Matrix Finset
open scoped ComplexOrder

namespace Bargmann

variable {L : Type} {ι : Type*}

/-! ## Proposition 2: uniform multiplicities -/

/-- **Proposition 2 (uniform multiplicities).**  Suppose that every word of length at least two
contains two distinct letters, and that each letter `ℓ` occurs the same number of times
`k ℓ ≥ 1` in all words of length at least two containing it.  Then `ℌ(𝒲) = ℭ(𝒲) = conv{v_π}`,
a convex 0/1-polytope. -/
theorem uniform_multiplicity [Fintype L] [DecidableEq L] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ [])
    (hdist : ∀ i, 2 ≤ (𝒲 i).length → ∃ a ∈ 𝒲 i, ∃ b ∈ 𝒲 i, a ≠ b)
    (k : L → ℕ) (hk : ∀ l, 1 ≤ k l)
    (hcount : ∀ i l, 2 ≤ (𝒲 i).length → l ∈ 𝒲 i → (𝒲 i).count l = k l) :
    ℌ 𝒲 = ℭ 𝒲 ∧ ℌ 𝒲 = convexHull ℝ (V 𝒲) := by
  have hIC : ℑ 𝒲 ⊆ ℭ 𝒲 := by
    intro z hz
    obtain ⟨d, _, _, p, hp0, hp1, hz⟩ := (mem_I_iff 𝒲 hne z).mp hz
    classical
    let q : L → d ⊕ L → ℝ := fun l => Sum.elim (fun κ => p l κ ^ k l)
      (fun l' => if l' = l then 1 - ∑ κ, p l κ ^ k l else 0)
    have hpow : ∀ l, ∑ κ, p l κ ^ k l ≤ 1 := fun l =>
      (Finset.sum_le_sum fun κ _ => pow_le_of_le_one (hp0 l κ) (prob_le_one (hp0 l) (hp1 l) κ)
        (by have := hk l; omega)).trans (hp1 l).le
    have hq0 : ∀ l x, 0 ≤ q l x := by
      intro l x
      rcases x with κ | l'
      · exact pow_nonneg (hp0 l κ) _
      · simp only [q, Sum.elim_inr]; split_ifs <;> linarith [hpow l]
    have hq1 : ∀ l, ∑ x, q l x = 1 := by
      intro l
      rw [Fintype.sum_sum_type]
      simp only [q, Sum.elim_inl, Sum.elim_inr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hzq : z = fun i => ∑ x, ∏ l ∈ (𝒲 i).toFinset, (q l x : ℂ) := by
      funext i
      rw [hz i]
      by_cases hlen : (𝒲 i).length = 1
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        rw [ha]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.prod_singleton]
        rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, hp1 a, hq1 a]
      · have h2 : 2 ≤ (𝒲 i).length := by
          have := List.length_pos_iff.mpr (hne i); omega
        obtain ⟨a, ha, b, hb, hab⟩ := hdist i h2
        rw [Fintype.sum_sum_type]
        have hinr : ∑ l' : L, ∏ l ∈ (𝒲 i).toFinset, ((q l (Sum.inr l')) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun l' _ => ?_
          by_cases hl' : l' = a
          · subst hl'
            exact Finset.prod_eq_zero (List.mem_toFinset.mpr hb) (by simp [q, hab])
          · exact Finset.prod_eq_zero (List.mem_toFinset.mpr ha) (by simp [q, hl'])
        rw [hinr, add_zero]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [Finset.prod_list_map_count]
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [hcount i l h2 (List.mem_toFinset.mp hl)]
        simp [q]
    rw [hzq]
    exact indep_mem_C 𝒲 hne q hq0 hq1
  have hHC : ℌ 𝒲 = ℭ 𝒲 :=
    (convexHull_min hIC (convex_C 𝒲)).antisymm (C_subset_H 𝒲 hne)
  exact ⟨hHC, hHC.trans (C_eq_convexHull_V 𝒲)⟩

/-! ## A sound relaxation by splitting repeated letters -/

/-- **Splitting relaxation.**  Let `split i` be a relabelling of the word `𝒲 i` into pairwise
distinct new letters (`(split i).map f = 𝒲 i`, `(split i).Nodup`).  Then
`ℌ(𝒲) ⊆ ℭ(𝒲_split)`.  This covers the relabelling of the `j`-th occurrence of `ℓ` as `(ℓ,j)`
used in the paper (see `paperSplit` below). -/
theorem split_relaxation {L' : Type} [Fintype L'] [DecidableEq L'] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (f : L' → L) (split : ι → List L') (hnd : ∀ i, (split i).Nodup)
    (hmap : ∀ i, (split i).map f = 𝒲 i) : ℌ 𝒲 ⊆ ℭ split := by
  refine convexHull_min ?_ (convex_C split)
  intro z hz
  obtain ⟨d, _, _, p, hp0, hp1, hz⟩ := (mem_I_iff 𝒲 hne z).mp hz
  have hne' : ∀ i, split i ≠ [] := fun i h => hne i (by rw [← hmap i, h]; rfl)
  have : z = fun i => ∑ k, ∏ l ∈ (split i).toFinset, ((p (f l) k : ℝ) : ℂ) := by
    funext i
    rw [hz i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.prod_toFinset _ (hnd i), ← hmap i, List.map_map]
    rfl
  rw [this]
  exact indep_mem_C split hne' (fun l k => p (f l) k) (fun l k => hp0 _ k) (fun l => hp1 _)

end Bargmann
