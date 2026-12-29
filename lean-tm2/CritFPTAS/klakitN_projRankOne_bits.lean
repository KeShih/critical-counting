import CritFPTAS.klakitDefsLA

/-!
# klakit node `projRankOne_bits` (bits of one rank-one projector update; statement review P6)

Node file of the klakit v1 parallel plan (`reports/KLA-design.md` §12.5–§12.6, row 12; node-file
convention §12.5): namespace `CritFPTAS.KLA.N`, main theorem `projRankOne_bits` with the frozen
statement `CritFPTAS.KLA.projRankOne_bits` (`KLANodes.lean:154`) copied verbatim; no `may_assume`
entries, hence no `H_` hypotheses.  `projRankOne_bits_proof` is the same statement under the name
requested by the prover task.

Source: K-PROJ row "`Q − bbᵀ/‖b‖²`", COMPUTABLE-SIMPLIFIED §2.

**This is a one-step bound.**  Iterating it is exponential in the number of updates (compress.md
§4.4: "naive bit bounds grow geometrically with `i`"); SEL-HS must use the closed form
`Q_k = Q₀ − Σ_i b_i b_iᵀ/‖b_i‖²` with exactly orthogonal rounded `b_i` (report §12.1, P6 handoff).

## Proof

`projRankOne Q b i j = Q i j − b i · b j / β` with `β = Σ_k b k · b k` (`rfl`).  Every summand of
`β` has size `≤ 2s` (`sizeQ_mul_le`); after `Fin.sum_univ_def` the old clearing-denominators bound
`sizeQ_list_sum_le` gives `sizeQ β ≤ sumSz n (2s) = 4ns + 2s + size n + 4`.  Then `sizeQ_mul_le`,
`sizeQ_div_le` and `sizeQ_sub_le` give
`sizeQ (projRankOne Q b i j) ≤ 2(s + 2s + sumSz n (2s)) + 1 ≤ 8ns + 10s + 2n + 9`
(`size_le_self`), and `8ns + 10s + 2n + 9 ≤ 4X² ≤ X⁴` for `X = n + s + 2 ≥ 2`.  So `C = 4`.
`β = 0` (i.e. `b = 0`) is harmless: `x / 0 = 0` in Lean and `sizeQ_div_le` holds for every pair.

Reuse (exact names): `CritFPTAS.KLA.projRankOne` (`KLADefs`);
`CriticalCounting.Walks.Cost.{sizeQ_list_sum_le, sumSz}` (`Walks/Cost/HCLevelBase.lean`);
`CriticalCounting.Ising.Cost.{sizeQ, sizeQ_mul_le, sizeQ_div_le, sizeQ_sub_le, size_le_self}`
(`Ising/Cost/TimeM.lean`); Mathlib `Fin.sum_univ_def`, `List.mem_map`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- The squared norm `Σ_k b k · b k` of a vector with entries of size `≤ s` has size
`≤ sumSz n (s + s)` (old clearing-denominators bound `sizeQ_list_sum_le`). -/
theorem projRankOne_bits_sizeQ_normSq {n s : ℕ} (b : Fin n → ℚ) (hb : ∀ i, sizeQ (b i) ≤ s) :
    sizeQ (∑ k, b k * b k) ≤ CriticalCounting.Walks.Cost.sumSz n (s + s) := by
  rw [Fin.sum_univ_def]
  refine CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (fun x hx => ?_) (by simp)
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
  exact (sizeQ_mul_le _ _).trans (Nat.add_le_add (hb k) (hb k))

/-- The final polynomial absorption: `8ns + 10s + 2n + 9 ≤ (n + s + 2)⁴`. -/
theorem projRankOne_bits_poly (n s : ℕ) :
    8 * (n * s) + 10 * s + 2 * n + 9 ≤ (n + s + 2) ^ 4 := by
  have hX : 2 ≤ n + s + 2 := by omega
  have h4 : 4 ≤ (n + s + 2) ^ 2 := by nlinarith
  have hsq : (n + s + 2) ^ 2 = n * n + s * s + 2 * (n * s) + 4 * n + 4 * s + 4 := by ring
  have h1 : 8 * (n * s) + 10 * s + 2 * n + 9 ≤ 4 * (n + s + 2) ^ 2 := by
    rw [hsq]; nlinarith [Nat.zero_le (n * n), Nat.zero_le (s * s)]
  have h2 : 4 * (n + s + 2) ^ 2 ≤ (n + s + 2) ^ 2 * (n + s + 2) ^ 2 :=
    Nat.mul_le_mul_right _ h4
  calc 8 * (n * s) + 10 * s + 2 * n + 9 ≤ 4 * (n + s + 2) ^ 2 := h1
    _ ≤ (n + s + 2) ^ 2 * (n + s + 2) ^ 2 := h2
    _ = (n + s + 2) ^ 4 := by ring

/-- **[PROVED] (v1, statement review P6) Bits of one projector update** (source: K-PROJ row
"`Q − bbᵀ/‖b‖²`", COMPUTABLE-SIMPLIFIED §2).  **Iterating this one-step bound is exponential in the
number of updates** (compress.md §4.4: "naive bit bounds grow geometrically with `i`"); SEL-HS must
use the closed form `Q_k = Q₀ − Σ_i b_i b_iᵀ/‖b_i‖²` with exactly orthogonal rounded `b_i` (report
§12.1, P6 handoff). -/
theorem projRankOne_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ s) → (∀ i, sizeQ (b i) ≤ s) →
      ∀ i j, sizeQ (projRankOne Q b i j) ≤ (n + s + 2) ^ C := by
  refine ⟨4, fun n s Q b hQ hb i j => ?_⟩
  have hβ := projRankOne_bits_sizeQ_normSq b hb
  have h1 : sizeQ (b i * b j) ≤ s + s :=
    (sizeQ_mul_le _ _).trans (Nat.add_le_add (hb i) (hb j))
  have h2 : sizeQ (b i * b j / ∑ k, b k * b k) ≤
      s + s + CriticalCounting.Walks.Cost.sumSz n (s + s) :=
    (sizeQ_div_le _ _).trans (Nat.add_le_add h1 hβ)
  have h3 : sizeQ (projRankOne Q b i j) ≤
      2 * (s + (s + s + CriticalCounting.Walks.Cost.sumSz n (s + s))) + 1 :=
    (sizeQ_sub_le (Q i j) _).trans (by have := hQ i j; omega)
  have hn : Nat.size n ≤ n := size_le_self n
  have hp := projRankOne_bits_poly n s
  unfold CriticalCounting.Walks.Cost.sumSz at h3
  have e : n * (s + s) = 2 * (n * s) := by ring
  rw [e] at h3
  omega

/-- The same statement under the name requested by the prover task. -/
theorem projRankOne_bits_proof :
    ∃ C : ℕ, ∀ (n s : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ s) → (∀ i, sizeQ (b i) ≤ s) →
      ∀ i j, sizeQ (projRankOne Q b i j) ≤ (n + s + 2) ^ C :=
  projRankOne_bits

end CritFPTAS.KLA.N
