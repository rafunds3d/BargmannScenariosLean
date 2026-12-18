/-
# App. C: the paper's splitting `𝒲_split` (the `j`-th occurrence of `ℓ` becomes the letter `(ℓ,j)`)

## Relation to the written proof

The paper describes this relabelling in words.  Here it is constructed (`paperSplit`), and it is
proved that the new words have pairwise distinct letters (`paperSplit_nodup`) and that forgetting
the index `j` gives back the original word (`paperSplit_map_fst`).  The paper takes both facts
for granted.  The inclusion `ℌ(𝒲) ⊆ ℭ(𝒲_split)` is then `split_relaxation` of
`RepeatedLetters.lean`.
-/
import Bargmann.RepeatedLetters

open Finset

namespace Bargmann

variable {L : Type} {ι : Type*} [DecidableEq L]

/-- Relabel the `j`-th occurrence (counted from `0`) of each letter `ℓ` in `w` as `(ℓ, j)`.
The bound `N ≥ |w|` makes the new alphabet `L × Fin N` finite. -/
def paperSplit {N : ℕ} (w : List L) (hw : w.length ≤ N) : List (L × Fin N) :=
  List.ofFn fun p : Fin w.length =>
    (w.get p, ⟨(w.take p).count (w.get p),
      lt_of_le_of_lt (List.count_le_length.trans (by simp)) (lt_of_lt_of_le p.2 hw)⟩)

lemma paperSplit_map_fst {N : ℕ} (w : List L) (hw : w.length ≤ N) :
    (paperSplit w hw).map Prod.fst = w := by
  simp [paperSplit, List.map_ofFn, Function.comp_def]

lemma count_take_lt {w : List L} {p q : ℕ} (hpq : p < q) (_hq : q ≤ w.length) (hp : p < w.length) :
    (w.take p).count (w.get ⟨p, hp⟩) < (w.take q).count (w.get ⟨p, hp⟩) := by
  have h1 : w.take (p + 1) = w.take p ++ [w.get ⟨p, hp⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hp]; rfl
  have h2 : (w.take (p + 1)).count (w.get ⟨p, hp⟩) = (w.take p).count (w.get ⟨p, hp⟩) + 1 := by
    rw [h1, List.count_append]; simp
  have h3 : (w.take (p + 1)).Sublist (w.take q) := by
    exact (List.take_prefix_take_left (by omega)).sublist
  have := h3.count_le (w.get ⟨p, hp⟩)
  omega

lemma paperSplit_nodup {N : ℕ} (w : List L) (hw : w.length ≤ N) : (paperSplit w hw).Nodup := by
  unfold paperSplit
  rw [List.nodup_ofFn]
  intro p q hpq
  simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
  obtain ⟨hl, hc⟩ := hpq
  by_contra hne
  simp only [List.get_eq_getElem] at hl hc
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := count_take_lt (w := w) h q.2.le p.2
    simp only [List.get_eq_getElem] at this
    rw [hl] at this hc
    exact absurd hc (Nat.ne_of_lt this)
  · have := count_take_lt (w := w) h p.2.le q.2
    simp only [List.get_eq_getElem] at this
    rw [hl] at hc
    exact absurd hc.symm (Nat.ne_of_lt this)

/-- **Sound relaxation (App. C), for the paper's `𝒲_split`.**  `ℌ(𝒲) ⊆ ℭ(𝒲_split)`, where
`𝒲_split` relabels the `j`-th occurrence of `ℓ` as `(ℓ,j)` and coordinates stay indexed by `𝒲`. -/
theorem H_subset_C_paperSplit [Fintype L] (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ [])
    (N : ℕ) (hN : ∀ i, (𝒲 i).length ≤ N) :
    ℌ 𝒲 ⊆ ℭ (fun i => paperSplit (𝒲 i) (hN i)) :=
  split_relaxation 𝒲 hne Prod.fst _ (fun _ => paperSplit_nodup _ _)
    (fun _ => paperSplit_map_fst _ _)

end Bargmann
