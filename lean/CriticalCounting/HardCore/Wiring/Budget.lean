import CriticalCounting.HardCore.Wiring.Steps

/-!
# The coefficient bound is polynomial: `coefB ≤ (n + 2)^{O_d(h + 1)}`

Paper, §2: "The projection `v_f` has coefficient `ℓ¹` norm, hence sup norm, at most
`(n + 2)^{C(h+1)}`: each exact subset component is a signed sum of at most `2^h` conditional means,
tabulated on its specified seeds." and "Quantile partitions refined over all possible endpoint
pairs give polynomial-size rational alphabets".

`SpecProjection.lean` bounds the coefficients by `‖f‖_∞ · specBudget M Ω h` and `Steps.lean` uses
the explicit `coefB P s H h = ((8d)^d + 2) Σ_{t ≤ H} specBudget + 1`. This file shows that these
numbers are polynomial:

* `specBudget_le`: `specBudget M Ω h ≤ ((M + 1)² · max K 1)^h` when every alphabet has at most `K`
  letters (`|N_h(B)| ≤ #{A : |A| ≤ h} ≤ (M + 1)^h`, at most `K^{|B|}` specifications with domain
  `B`, at most `(M + 1)^h` domains of size `≤ h`);
* `card_atoms_le`: the refined quantile alphabet of a family indexed by `ι` on `β` has at most
  `2 + 2|ι||β|` letters;
* `coefB_le`: `coefB P s H h ≤ ((8d)^d + 2)(H + 1)((2H + 1)² (2 + 2N³))^h + 1` with
  `N = |NState V d| = 1 + |V|(d + 1)`, i.e. `(n + 2)^{O_d(h + 1)}` for `H = n + 1`.

## Deviations

* The constant in the exponent is explicit but not optimised.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Wiring

open Finset CriticalCounting.Seeds

section General

variable {M : ℕ} {Ω : Fin M → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- At most `(M + 1)^h` subsets of `Fin M` have at most `h` elements. -/
lemma card_small_le (M h : ℕ) :
    ((univ : Finset (Finset (Fin M))).filter (fun A => A.card ≤ h)).card ≤ (M + 1) ^ h := by
  classical
  let enc : (Fin h → Option (Fin M)) → Finset (Fin M) := fun g => univ.biUnion fun j => (g j).toFinset
  have hsub : (univ : Finset (Finset (Fin M))).filter (fun A => A.card ≤ h) ⊆ univ.image enc := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    refine mem_image.mpr ⟨fun j => if hj : (j : ℕ) < A.card then
      some (A.equivFin.symm ⟨j, hj⟩).1 else none, mem_univ _, ?_⟩
    ext x
    simp only [enc, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with h1
      · simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hj
        rw [← hj]; exact (A.equivFin.symm ⟨j, h1⟩).2
      · simp at hj
    · intro hx
      set k := A.equivFin ⟨x, hx⟩ with hk
      refine ⟨⟨k, lt_of_lt_of_le k.isLt hA⟩, ?_⟩
      rw [dif_pos k.isLt]
      simp [hk]
  calc _ ≤ (univ.image enc).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin h → Option (Fin M))).card := card_image_le
    _ = (M + 1) ^ h := by simp

lemma abs_signCount_le (h : ℕ) (B : Finset (Fin M)) :
    |signCount M h B| ≤ (((M + 1) ^ h : ℕ) : ℝ) := by
  unfold signCount
  calc |∑ A ∈ univ.filter (fun A : Finset (Fin M) => B ⊆ A ∧ A.card ≤ h),
          (-1 : ℝ) ^ (A.card - B.card)|
      ≤ ∑ A ∈ univ.filter (fun A : Finset (Fin M) => B ⊆ A ∧ A.card ≤ h),
          |(-1 : ℝ) ^ (A.card - B.card)| := abs_sum_le_sum_abs _ _
    _ = ((univ.filter (fun A : Finset (Fin M) => B ⊆ A ∧ A.card ≤ h)).card : ℝ) := by
        simp
    _ ≤ (((univ : Finset (Finset (Fin M))).filter (fun A => A.card ≤ h)).card : ℝ) := by
        exact_mod_cast card_le_card (fun A hA => by
          simp only [mem_filter, mem_univ, true_and] at hA ⊢; exact hA.2)
    _ ≤ (((M + 1) ^ h : ℕ) : ℝ) := by exact_mod_cast card_small_le M h

/-- At most `K^{|B|}` specifications have domain `B`. -/
lemma card_dom_eq_le {K : ℕ} (hK : ∀ i, Fintype.card (Ω i) ≤ K) (B : Finset (Fin M)) :
    (univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B)).card ≤ K ^ B.card := by
  classical
  let S : ∀ i, Finset (Option (Ω i)) := fun i =>
    if i ∈ B then (univ : Finset (Ω i)).map Function.Embedding.some else {none}
  have hsub : univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B)
      ⊆ Fintype.piFinset S := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ B
    · have hs : (τ i).isSome := by rw [← hτ] at hi; simpa [specDom] using hi
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
      simp [S, hi, hb]
    · have hn : ¬ (τ i).isSome := by rw [← hτ] at hi; simpa [specDom] using hi
      have : τ i = none := Option.not_isSome_iff_eq_none.mp hn
      simp [S, hi, this]
  calc _ ≤ (Fintype.piFinset S).card := card_le_card hsub
    _ = ∏ i, (S i).card := Fintype.card_piFinset S
    _ ≤ ∏ i, (if i ∈ B then K else 1) := by
        refine Finset.prod_le_prod' fun i _ => ?_
        by_cases hi : i ∈ B
        · simp [S, hi, hK i]
        · simp [S, hi]
    _ = K ^ B.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **The coefficient budget is polynomial**: `specBudget ≤ ((M + 1)² max(K, 1))^h`. -/
theorem specBudget_le (h : ℕ) {K : ℕ} (hK : ∀ i, Fintype.card (Ω i) ≤ K) :
    specBudget M Ω h ≤ ((((M + 1) ^ 2 * max K 1) ^ h : ℕ) : ℝ) := by
  classical
  unfold specBudget
  rw [← Finset.sum_fiberwise (univ : Finset (∀ i, Option (Ω i))) specDom]
  have hB : ∀ B : Finset (Fin M),
      ∑ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B),
        |signCount M h (specDom τ)|
      ≤ if B.card ≤ h then (((M + 1) ^ h * max K 1 ^ h : ℕ) : ℝ) else 0 := by
    intro B
    have e : ∑ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B),
        |signCount M h (specDom τ)|
        = ((univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B)).card : ℝ)
          * |signCount M h B| := by
      rw [Finset.sum_congr rfl fun τ hτ => by rw [(mem_filter.mp hτ).2], sum_const,
        nsmul_eq_mul]
    rw [e]
    split_ifs with hBh
    · have h1 : ((univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B)).card : ℝ)
          ≤ ((max K 1 ^ h : ℕ) : ℝ) := by
        have := card_dom_eq_le hK B
        have h2 : K ^ B.card ≤ max K 1 ^ h :=
          (Nat.pow_le_pow_left (le_max_left K 1) _).trans
            (Nat.pow_le_pow_right (by omega) hBh)
        exact_mod_cast this.trans h2
      have h3 := abs_signCount_le h B
      push_cast at h1 h3 ⊢
      rw [mul_comm (((M : ℝ) + 1) ^ h)]
      exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
    · rw [signCount_eq_zero (by omega), abs_zero, mul_zero]
  calc ∑ B, ∑ τ ∈ univ.filter (fun τ : (∀ i, Option (Ω i)) => specDom τ = B),
          |signCount M h (specDom τ)|
      ≤ ∑ B : Finset (Fin M), if B.card ≤ h then (((M + 1) ^ h * max K 1 ^ h : ℕ) : ℝ) else 0 :=
        Finset.sum_le_sum fun B _ => hB B
    _ = (((univ : Finset (Finset (Fin M))).filter (fun A => A.card ≤ h)).card : ℝ)
          * (((M + 1) ^ h * max K 1 ^ h : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (((M + 1) ^ h : ℕ) : ℝ) * (((M + 1) ^ h * max K 1 ^ h : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_small_le M h) (by positivity)
    _ = ((((M + 1) ^ 2 * max K 1) ^ h : ℕ) : ℝ) := by
        push_cast
        rw [mul_pow, ← pow_mul]
        ring

end General

/-! ### Alphabet sizes -/

/-- The refined quantile alphabet of a family indexed by `ι` on `β` has at most `2 + 2|ι||β|`
letters. -/
lemma card_atoms_le {ι β : Type*} [Fintype ι] [Fintype β] [LinearOrder β] (P : ι → β → ℝ) :
    (atoms P).card ≤ 2 + 2 * Fintype.card ι * Fintype.card β := by
  classical
  unfold atoms bps
  refine (card_filter_le _ _).trans ?_
  refine (card_insert_le _ _).trans ?_
  have h1 := card_insert_le (1 : ℝ) (univ.biUnion fun j =>
    univ.image (cdfLo (P j)) ∪ univ.image (cdfHi (P j)))
  have h2 : (univ.biUnion fun j => univ.image (cdfLo (P j)) ∪ univ.image (cdfHi (P j))).card
      ≤ 2 * Fintype.card ι * Fintype.card β := by
    refine card_biUnion_le.trans ?_
    calc ∑ j, (univ.image (cdfLo (P j)) ∪ univ.image (cdfHi (P j))).card
        ≤ ∑ _j : ι, 2 * Fintype.card β := by
          refine Finset.sum_le_sum fun j _ => (card_union_le _ _).trans ?_
          have := card_image_le (s := (univ : Finset β)) (f := cdfLo (P j))
          have := card_image_le (s := (univ : Finset β)) (f := cdfHi (P j))
          simp only [card_univ] at *
          omega
      _ = 2 * Fintype.card ι * Fintype.card β := by
          rw [sum_const, card_univ, smul_eq_mul]; ring
  omega

/-! ### The coefficient bound of the step -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The seed alphabets have at most `2 + 2N³` letters, `N = |NState V d|`. -/
lemma card_seedAlph_le (t : ℕ) (j : Fin (2 ^ PortNumbering.padExp t)) :
    Fintype.card (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t) j)
      ≤ 2 + 2 * Fintype.card (NState V d) ^ 3 := by
  rw [Fintype.card_coe]
  refine (card_atoms_le _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  have : Fintype.card (NState V d) * Fintype.card (NState V d) * Fintype.card (NState V d)
      = Fintype.card (NState V d) ^ 3 := by ring
  nlinarith

/-- **The explicit coefficient bound is polynomial**:
`coefB P s H h ≤ ((8d)^d + 2)(H + 1)((2H + 1)²(2 + 2N³))^h + 1`, `N = 1 + |V|(d + 1)`. -/
theorem coefB_le (H h : ℕ) :
    coefB P s H h ≤ ((8 * (d : ℝ)) ^ d + 2) * ((H : ℝ) + 1)
      * ((((2 * H + 2) ^ 2 * (2 + 2 * Fintype.card (NState V d) ^ 3)) ^ h : ℕ) : ℝ) + 1 := by
  unfold coefB tBudget
  have hK1 : 1 ≤ 2 + 2 * Fintype.card (NState V d) ^ 3 := by omega
  have hterm : ∀ t : Fin (H + 1),
      specBudget (2 ^ PortNumbering.padExp (t : ℕ))
        (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h
      ≤ ((((2 * H + 2) ^ 2 * (2 + 2 * Fintype.card (NState V d) ^ 3)) ^ h : ℕ) : ℝ) := by
    intro t
    refine (specBudget_le h (card_seedAlph_le P s t)).trans ?_
    have hM : 2 ^ PortNumbering.padExp (t : ℕ) + 1 ≤ 2 * H + 2 := by
      have := PortNumbering.two_pow_padExp_le (t : ℕ)
      have ht := t.isLt
      omega
    rw [max_eq_left hK1]
    exact_mod_cast Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2)) h
  have hsum : ∑ t : Fin (H + 1), specBudget (2 ^ PortNumbering.padExp (t : ℕ))
        (Seeds.SAlph (P.padQ t) (rootDart s) (PortNumbering.padExp t)) h
      ≤ ((H : ℝ) + 1)
        * ((((2 * H + 2) ^ 2 * (2 + 2 * Fintype.card (NState V d) ^ 3)) ^ h : ℕ) : ℝ) := by
    refine (Finset.sum_le_sum fun t _ => hterm t).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h8 : 0 ≤ (8 * (d : ℝ)) ^ d + 2 := by positivity
  have := mul_le_mul_of_nonneg_left hsum h8
  linarith

end CriticalCounting.Wiring
