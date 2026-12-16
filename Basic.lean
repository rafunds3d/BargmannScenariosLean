/-
# Basic lemmas

The definitions (`Δ`, `𝔔`, `𝔅`, `ℑ`, `ℌ`, `ℭ`, `vπ`, `V`, ...) are in `Bargmann/Defs.lean`.
This file proves the elementary facts about them that the rest of the library uses:

* the vertices `v_π` are the deterministic vectors `λ_α` of assignments `α : L → Λ`;
* Bargmann invariants of diagonal operators, and their invariance under a common unitary;
* Eq. (6) of the paper (`eq:incoherent_definition`): `mem_I_iff`;
* `ℭ(𝒲)` is convex and equals `conv{v_π}` for every scenario (the first half of the proof of
  Theorem 1);
* equal-output probabilities of independent random variables (`indep_mem_C`): the computation at
  the heart of the proofs of Theorem 1, of Proposition 2 and of the splitting relaxation.

## Relation to the written proofs (App. C of the paper)

* `convex_C` is the paper's argument: the mixture of two joint distributions, supported on two
  disjoint copies `Λ ⊔ Λ'` of their alphabets.
* `C_eq_convexHull_V` is the paper's argument: every joint distribution is a mixture of
  deterministic assignments, whose equal-output vectors are the `λ_α`; and `λ_α = v_π` for the
  partition `π` of `L` into the fibres of `α` (`vα_eq_vπ_ker`, `vπ_eq_vα`).
* `indep_mem_C` is the computation displayed in the proof of Theorem 1, with the weights
  `q_α = ∏_ℓ p^{(ℓ)}_{α(ℓ)}`: the assignments are grouped by the common value `λ` of the letters
  of the word, and each letter outside the word contributes a factor `∑_μ p^{(ℓ)}_μ = 1`.  The
  paper reads the result as `z = ∑_α q_α λ_α ∈ conv{λ_α}`.  Here the same computation is read as
  "`z` is the vector of equal-output probabilities of the product distribution `q`", that is,
  `z ∈ ℭ(𝒲)`; the two readings agree by `C_eq_convexHull_V`.
-/
import Bargmann.Defs

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace Bargmann

variable {L : Type} {ι : Type*}

/-- The deterministic vector `λ_α` of an assignment `α : L → Λ` of outputs to letters. -/
def vα {Λ : Type*} [DecidableEq Λ] (𝒲 : ι → List L) (α : L → Λ) : ι → ℂ :=
  fun i => if ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, α a = α b then 1 else 0

/-- Length-homogeneous scenarios: all words have length `m`. -/
def LengthHomogeneous (𝒲 : ι → List L) (m : ℕ) : Prop := ∀ i, (𝒲 i).length = m

/-- Sanity check of the definition of the Bargmann invariant on words of length 1, 2, 3:
the factors appear in the order of the word. -/
theorem bargmann_examples {d : Type*} [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (a b c : L) :
    Δ ρ [a] = (ρ a).trace ∧ Δ ρ [a, b] = (ρ a * ρ b).trace ∧
      Δ ρ [a, b, c] = (ρ a * ρ b * ρ c).trace := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Δ, Matrix.mul_assoc]

/-! ## Elementary facts on vertices -/

lemma vα_eq_vπ_ker {Λ : Type*} [DecidableEq Λ] (𝒲 : ι → List L) (α : L → Λ) :
    vα 𝒲 α = vπ 𝒲 (Setoid.ker α) := by
  classical
  funext i
  unfold vα vπ
  by_cases h : ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, α a = α b
  · rw [ite_eq_left h, ite_eq_left (by simpa [Setoid.ker_def] using h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa [Setoid.ker_def] using h)]

/-- Every partition is the kernel of an assignment into `L` itself (pick representatives). -/
lemma vπ_eq_vα (𝒲 : ι → List L) [DecidableEq L] (π : Setoid L) :
    vπ 𝒲 π = vα 𝒲 (fun l => (Quotient.mk π l).out) := by
  rw [vα_eq_vπ_ker]
  congr 1
  ext a b
  simp only [Setoid.ker_def]
  constructor
  · intro h; exact congrArg Quotient.out (Quotient.sound h)
  · intro h
    have := congrArg (Quotient.mk π) h
    simp only [Quotient.out_eq] at this
    exact Quotient.exact this

lemma V_eq_range_vα (𝒲 : ι → List L) [DecidableEq L] :
    V 𝒲 = Set.range (fun α : L → L => vα 𝒲 α) := by
  ext v
  constructor
  · rintro ⟨π, rfl⟩; exact ⟨_, (vπ_eq_vα 𝒲 π).symm⟩
  · rintro ⟨α, rfl⟩; exact ⟨_, (vα_eq_vπ_ker 𝒲 α).symm⟩

lemma vπ_zero_or_one (𝒲 : ι → List L) (π : Setoid L) (i : ι) :
    vπ 𝒲 π i = 0 ∨ vπ 𝒲 π i = 1 := by
  unfold vπ; split_ifs <;> simp

instance [Finite L] : Finite (Setoid L) :=
  Finite.of_injective (fun π : Setoid L => (⇑π : L → L → Prop))
    (fun _ _ h => Setoid.eq_iff_rel_eq.mpr h)

lemma V_finite [Finite L] (𝒲 : ι → List L) : (V 𝒲).Finite := Set.finite_range _

lemma prob_le_one {d : Type*} [Fintype d] {p : d → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (k : d) : p k ≤ 1 :=
  hp1 ▸ Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ k)

/-! ## Unitaries -/

lemma U_mul_star {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ) :
    (U : Matrix d d ℂ) * star (U : Matrix d d ℂ) = 1 := Unitary.mul_star_self_of_mem U.2

/-! ## Traces of products -/

lemma list_prod_map_diagonal {d : Type*} [Fintype d] [DecidableEq d] (f : L → d → ℂ)
    (w : List L) :
    (w.map (fun l => diagonal (f l))).prod = diagonal (fun k => (w.map (fun l => f l k)).prod) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, diagonal_mul_diagonal]

lemma bargmann_diagonal {d : Type*} [Fintype d] [DecidableEq d] (f : L → d → ℂ) (w : List L) :
    Δ (fun l => diagonal (f l)) w = ∑ k, (w.map (fun l => f l k)).prod := by
  simp [Δ, list_prod_map_diagonal, trace_diagonal]

lemma list_prod_map_conj {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (ρ : L → Matrix d d ℂ) :
    ∀ w : List L, w ≠ [] →
      (w.map (fun l => (U : Matrix d d ℂ) * ρ l * star (U : Matrix d d ℂ))).prod =
        (U : Matrix d d ℂ) * (w.map ρ).prod * star (U : Matrix d d ℂ)
  | [], h => (h rfl).elim
  | [a], _ => by simp
  | a :: b :: w, _ => by
    rw [List.map_cons, List.prod_cons, list_prod_map_conj U ρ (b :: w) (by simp),
      List.map_cons, List.prod_cons]
    have hU : star (U : Matrix d d ℂ) * (U : Matrix d d ℂ) = 1 := Unitary.coe_star_mul_self U
    calc (U : Matrix d d ℂ) * ρ a * star (U : Matrix d d ℂ) *
          ((U : Matrix d d ℂ) * (List.map ρ (b :: w)).prod * star (U : Matrix d d ℂ))
        = (U : Matrix d d ℂ) * ρ a * (star (U : Matrix d d ℂ) * (U : Matrix d d ℂ)) *
          (List.map ρ (b :: w)).prod * star (U : Matrix d d ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]

lemma trace_conj {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (M : Matrix d d ℂ) :
    ((U : Matrix d d ℂ) * M * star (U : Matrix d d ℂ)).trace = M.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Bargmann invariants of nonempty words are unitarily invariant. -/
lemma bargmann_conj {d : Type*} [Fintype d] [DecidableEq d] (U : Matrix.unitaryGroup d ℂ)
    (ρ : L → Matrix d d ℂ) {w : List L} (hw : w ≠ []) :
    Δ (fun l => (U : Matrix d d ℂ) * ρ l * star (U : Matrix d d ℂ)) w = Δ ρ w := by
  unfold Δ
  rw [list_prod_map_conj U ρ w hw, trace_conj]

/-- Eq. (6) of the paper: for incoherent tuples, `z_w = ∑_λ ∏_i p^{(ℓ_i)}_λ`. -/
lemma mem_I_iff (𝒲 : ι → List L) (hne : ∀ i, 𝒲 i ≠ []) (z : ι → ℂ) :
    z ∈ ℑ 𝒲 ↔ ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (p : L → d → ℝ),
      (∀ l k, 0 ≤ p l k) ∧ (∀ l, ∑ k, p l k = 1) ∧
      ∀ i, z i = ∑ k, ((𝒲 i).map (fun l => (p l k : ℂ))).prod := by
  constructor
  · rintro ⟨d, _, _, U, p, hp0, hp1, hz⟩
    refine ⟨d, inferInstance, inferInstance, p, hp0, hp1, fun i => ?_⟩
    rw [hz i, bargmann_conj U _ (hne i), bargmann_diagonal]
  · rintro ⟨d, _, _, p, hp0, hp1, hz⟩
    refine ⟨d, inferInstance, inferInstance, 1, p, hp0, hp1, fun i => ?_⟩
    rw [hz i, bargmann_conj 1 (fun l => diagonal (fun k => (p l k : ℂ))) (hne i),
      bargmann_diagonal]

/-! ## Joint distributions -/

section Polytope
variable [Fintype L] [DecidableEq L]

lemma event_sum_eq {Λ : Type} [Fintype Λ] [DecidableEq Λ] (𝒲 : ι → List L)
    (q : (L → Λ) → ℝ) (i : ι) :
    ∑ α ∈ univ.filter (fun α : L → Λ => ∀ a ∈ 𝒲 i, ∀ b ∈ 𝒲 i, α a = α b), (q α : ℂ) =
      ∑ α, (q α : ℂ) * vα 𝒲 α i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold vα; split_ifs <;> simp

/-- Mixtures of deterministic assignments lie in `ℭ`: if `r` is a probability vector on a finite
set `K` and `g k : L → Λ` are assignments, then `∑ₖ r k • λ_{g k} ∈ ℭ`. -/
lemma mixture_mem_C {K Λ : Type} [Fintype K] [Fintype Λ] [DecidableEq Λ] (𝒲 : ι → List L)
    (r : K → ℝ) (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∑ k, r k = 1) (g : K → L → Λ) :
    (∑ k, r k • vα 𝒲 (g k)) ∈ ℭ 𝒲 := by
  classical
  refine ⟨Λ, inferInstance, inferInstance, fun β => ∑ k ∈ univ.filter (fun k => g k = β), r k,
    fun β => Finset.sum_nonneg fun k _ => hr0 k, ?_, fun i => ?_⟩
  · rw [Finset.sum_fiberwise univ g r]; exact hr1
  · rw [event_sum_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise univ g (fun k => (r k : ℂ) * vα 𝒲 (g k) i)]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]

lemma vα_mem_C {Λ : Type} [Fintype Λ] [DecidableEq Λ] (𝒲 : ι → List L) (α : L → Λ) :
    vα 𝒲 α ∈ ℭ 𝒲 := by
  simpa using mixture_mem_C 𝒲 (K := Unit) (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => α)

lemma V_subset_C (𝒲 : ι → List L) : V 𝒲 ⊆ ℭ 𝒲 := by
  rintro _ ⟨π, rfl⟩
  rw [vπ_eq_vα]
  exact vα_mem_C (Λ := L) 𝒲 _

/-- `ℭ(𝒲)` is convex (App. C: mixture on two disjoint copies of the alphabets). -/
theorem convex_C (𝒲 : ι → List L) : Convex ℝ (ℭ 𝒲) := by
  classical
  rintro x ⟨Λ, _, _, q, hq0, hq1, hx⟩ y ⟨Λ', _, _, q', hq0', hq1', hy⟩ a b ha hb hab
  have key : a • x + b • y =
      ∑ k : (L → Λ) ⊕ (L → Λ'),
        (Sum.elim (fun α => a * q α) (fun α => b * q' α) k) •
          vα 𝒲 (Sum.elim (fun α => (Sum.inl ∘ α : L → Λ ⊕ Λ'))
            (fun α => (Sum.inr ∘ α : L → Λ ⊕ Λ')) k) := by
    funext i
    rw [Fintype.sum_sum_type]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Sum.elim_inl, Sum.elim_inr,
      hx i, hy i, event_sum_eq, Complex.real_smul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => ?_
      have : vα 𝒲 (Sum.inl ∘ α : L → Λ ⊕ Λ') i = vα 𝒲 α i := by
        unfold vα; simp [Sum.inl_injective.eq_iff]
      rw [this]; push_cast; ring
    · refine Finset.sum_congr rfl fun α _ => ?_
      have : vα 𝒲 (Sum.inr ∘ α : L → Λ ⊕ Λ') i = vα 𝒲 α i := by
        unfold vα; simp [Sum.inr_injective.eq_iff]
      rw [this]; push_cast; ring
  rw [key]
  refine mixture_mem_C (K := (L → Λ) ⊕ (L → Λ')) (Λ := Λ ⊕ Λ') 𝒲 _ ?_ ?_ _
  · rintro (α | α)
    · exact mul_nonneg ha (hq0 α)
    · exact mul_nonneg hb (hq0' α)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hq1, hq1', mul_one, hab]

lemma C_subset_convexHull_V (𝒲 : ι → List L) : ℭ 𝒲 ⊆ convexHull ℝ (V 𝒲) := by
  rintro z ⟨Λ, _, _, q, hq0, hq1, hz⟩
  have : z = ∑ α, q α • vα 𝒲 α := by
    funext i; rw [hz i, event_sum_eq]; simp [Complex.real_smul]
  rw [this]
  refine (convex_convexHull ℝ _).sum_mem (fun α _ => hq0 α) hq1 fun α _ => ?_
  exact subset_convexHull ℝ _ ⟨_, (vα_eq_vπ_ker 𝒲 α).symm⟩

/-- App. C: `ℭ(𝒲) = conv{v_π}` for every scenario. -/
theorem C_eq_convexHull_V (𝒲 : ι → List L) : ℭ 𝒲 = convexHull ℝ (V 𝒲) :=
  (C_subset_convexHull_V 𝒲).antisymm (convexHull_min (V_subset_C 𝒲) (convex_C 𝒲))

/-- The indicator of "all letters of the nonempty set `S` take the same value" as a sum over
the common value of products of indicators. -/
lemma const_indicator {Λ : Type} [Fintype Λ] [DecidableEq Λ] (S : Finset L) (hS : S.Nonempty)
    (α : L → Λ) :
    (if ∀ a ∈ S, ∀ b ∈ S, α a = α b then (1 : ℝ) else 0) =
      ∑ k, ∏ l ∈ S, (if α l = k then (1 : ℝ) else 0) := by
  obtain ⟨l₀, hl₀⟩ := hS
  split_ifs with h
  · rw [Finset.sum_eq_single (α l₀)]
    · rw [Finset.prod_eq_one]; intro l hl; rw [ite_eq_left (h l hl l₀ hl₀)]
    · intro k _ hk
      exact Finset.prod_eq_zero hl₀ (ite_eq_right (fun h => hk h.symm))
    · simp
  · symm
    refine Finset.sum_eq_zero fun k _ => ?_
    push Not at h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    by_cases hak : α a = k
    · exact Finset.prod_eq_zero hb (ite_eq_right fun hbk => hab (hak.trans hbk.symm))
    · exact Finset.prod_eq_zero ha (ite_eq_right hak)

/-- Independent random variables: if `M_ℓ` are independent with laws `q ℓ`, then for every
nonempty word `q(M_{ℓ₁} = ⋯ = M_{ℓₘ}) = ∑_λ ∏_{ℓ ∈ S_w} q^{(ℓ)}_λ`.  In particular this
vector lies in `ℭ(𝒲)`.  (No simplicity of the words is needed here.) -/
theorem indep_mem_C {Λ : Type} [Fintype Λ] [DecidableEq Λ] (𝒲 : ι → List L)
    (hne : ∀ i, 𝒲 i ≠ []) (q : L → Λ → ℝ) (hq0 : ∀ l k, 0 ≤ q l k)
    (hq1 : ∀ l, ∑ k, q l k = 1) :
    (fun i => ∑ k, ∏ l ∈ (𝒲 i).toFinset, (q l k : ℂ)) ∈ ℭ 𝒲 := by
  classical
  refine ⟨Λ, inferInstance, inferInstance, fun α => ∏ l, q l (α l),
    fun α => Finset.prod_nonneg fun l _ => hq0 l (α l), ?_, fun i => ?_⟩
  · rw [← Fintype.prod_sum (fun l k => q l k)]; simp [hq1]
  · rw [event_sum_eq]
    have hS : (𝒲 i).toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne i)
      exact ⟨a, List.mem_toFinset.mpr ha⟩
    have hv : ∀ α : L → Λ, vα 𝒲 α i =
        ((∑ k, ∏ l ∈ (𝒲 i).toFinset, (if α l = k then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      intro α
      rw [← const_indicator _ hS]
      unfold vα
      simp only [List.mem_toFinset]
      split_ifs <;> simp
    have hreal : ∑ α : L → Λ, (∏ l, q l (α l)) *
        (∑ k, ∏ l ∈ (𝒲 i).toFinset, (if α l = k then (1 : ℝ) else 0)) =
          ∑ k, ∏ l ∈ (𝒲 i).toFinset, q l k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∀ α : L → Λ, (∏ l, q l (α l)) *
          ∏ l ∈ (𝒲 i).toFinset, (if α l = k then (1:ℝ) else 0) =
          ∏ l, (q l (α l) * if l ∈ (𝒲 i).toFinset then (if α l = k then 1 else 0) else 1) := by
        intro α
        rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem]
      simp_rw [this]
      rw [← Fintype.prod_sum
        (fun l μ => q l μ * if l ∈ (𝒲 i).toFinset then (if μ = k then (1:ℝ) else 0) else 1)]
      rw [← Fintype.prod_ite_mem (𝒲 i).toFinset (fun l => q l k)]
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs with hl
      · simp
      · simp [hq1]
    simp_rw [hv]
    rw [show (∑ k, ∏ l ∈ (𝒲 i).toFinset, (q l k : ℂ)) =
      ((∑ k, ∏ l ∈ (𝒲 i).toFinset, q l k : ℝ) : ℂ) by push_cast; rfl, ← hreal]
    push_cast
    rfl

end Polytope

end Bargmann
