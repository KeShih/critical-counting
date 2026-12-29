import CritFPTAS.SCTransportBasic
import CritFPTAS.SCTransportN_resid
import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [Q2W] `q2_density`: proof

The statement of `q2_density_proof` is verbatim the frozen node `SCTransport.q2_density`
(`SCTransportNodes.lean:94`; Prop form `Q2WStmt` in `SCTransportStmts.lean`). No `may assume`
hypotheses: it uses only proved, sorry-free modules.

Source: transport.md §1, proof of (Q2): "The remaining density `W_u` satisfies `R_u W_u ≤ CK`. In
fact `s < 2u` contributes at most `CKs/u` per scale. For `s ≥ 2u` use `R_u sR_s ≤ 2R_u` entrywise
and sum using the common restriction `t_x ≤ u`."

Proof (`s = 2^{-k}`, `B_k = src k ∖ H_u`, constant `C = C₁K(4 + 2m)`):
* scales `s < 2u`: `B_k ⊆ A ∖ H_s`, so `R_s 1_{B_k} ≤ K` (`maxPrinciple_ret`); `R_u ≥ 0` with row
  sums `1/u` (`resolv_basic'`), so the term is `≤ C₁Ks/u`; the dyadic sum of `s < 2u` is `< 4u`
  (`q2w_dyadic_sum_le`, from Mathlib `sum_geometric_two_le`);
* scales `s ≥ 2u`: `sR_uR_s ≤ 2R_u` entrywise (`q2w_resolv_mul_le_two`, from `resolv_identity_proof`
  and `R_s ≥ 0`), `Σ_k 1_{B_k} ≤ m 1_{A∖H_u}` (multiplicity), and `R_u 1_{A∖H_u} ≤ K`
  (`maxPrinciple_ret` at `s = u`).

Reused: `resolv_basic'`, `maxPrinciple_ret` (`SCTransportBasic`), `resolv_identity_proof`
(`SCTransportN_resid`); Mathlib `sum_geometric_two_le`, `Finset.sum_Ico_eq_sum_range`,
`Matrix.mulVec_mulVec`, `Finset.sum_boole`, `Finset.sum_filter_add_sum_filter_not`.

All of this is AI work; nothing here is human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

/-- A finite set of dyadic scales `2^{-k}`, all `< 2u`, has total mass `≤ 4u`. -/
lemma q2w_dyadic_sum_le {S₁ : Finset ℕ} {u : ℝ} (hu : 0 < u)
    (h : ∀ k ∈ S₁, (1 / 2 : ℝ) ^ k < 2 * u) :
    ∑ k ∈ S₁, (1 / 2 : ℝ) ^ k ≤ 4 * u := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]; linarith
  have hk0 : S₁.min' hne ∈ S₁ := S₁.min'_mem hne
  have hsub : S₁ ⊆ Finset.Ico (S₁.min' hne) (S₁.sup id + 1) := by
    intro k hk
    rw [Finset.mem_Ico]
    exact ⟨S₁.min'_le k hk, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  have h1 : ∑ k ∈ S₁, (1 / 2 : ℝ) ^ k ≤
      ∑ k ∈ Finset.Ico (S₁.min' hne) (S₁.sup id + 1), (1 / 2 : ℝ) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : ∑ k ∈ Finset.Ico (S₁.min' hne) (S₁.sup id + 1), (1 / 2 : ℝ) ^ k ≤
      2 * (1 / 2 : ℝ) ^ (S₁.min' hne) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    have hg := sum_geometric_two_le (S₁.sup id + 1 - S₁.min' hne)
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S₁.min' hne) := by positivity
    nlinarith
  have h3 := h _ hk0
  linarith

/-- `R_s φ ≤ K/s` for `φ ≤ K` (`R_s ≥ 0`, row sums `1/s`). -/
lemma q2w_resolv_mulVec_le_div {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) (φ : V → ℝ) {K : ℝ} (hφ : ∀ y, φ y ≤ K) (z : V) :
    (resolv G d s *ᵥ φ) z ≤ K / s := by
  obtain ⟨h0, h1, -⟩ := resolv_basic' hd G hdeg hs
  calc (resolv G d s *ᵥ φ) z = ∑ y, resolv G d s z y * φ y := rfl
    _ ≤ ∑ y, resolv G d s z y * K :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hφ y) (h0 z y)
    _ = K / s := by rw [← Finset.sum_mul, h1 z]; ring

/-- G2-check S5: `s R_u R_s ≤ 2 R_u` entrywise for `s ≥ 2u` (from `R_u − R_s = (s−u) R_u R_s`
and `R_s ≥ 0`). -/
lemma q2w_resolv_mul_le_two {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {u s : ℝ}
    (hu : 0 < u) (hsu : 2 * u ≤ s) (x y : V) :
    s * (resolv G d u * resolv G d s) x y ≤ 2 * resolv G d u x y := by
  have hs : 0 < s := by linarith
  have hid := congrFun (congrFun (resolv_identity_proof hd G hdeg hu hs) x) y
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hid
  obtain ⟨h0s, -⟩ := resolv_basic' hd G hdeg hs
  obtain ⟨h0u, -⟩ := resolv_basic' hd G hdeg hu
  have hRR : 0 ≤ (resolv G d u * resolv G d s) x y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h0u x j) (h0s j y)
  have h1 := h0s x y
  nlinarith [mul_nonneg (sub_nonneg.2 hsu) hRR]

lemma q2w_ind_nonneg {V : Type*} [DecidableEq V] (B : Finset V) (y : V) : 0 ≤ ind B y := by
  unfold ind; split_ifs <;> norm_num

/-- **[Q2W]** (proof of the frozen node `q2_density`; the constant is `C = C₁K(4 + 2m)`). -/
theorem q2_density_proof {d : ℕ} (hd : 2 ≤ d) (K C₁ : ℝ) (m : ℕ) (hK : 0 < K) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V),
        (∀ k ∈ S, src k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A) →
        (∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) →
        ∀ u : ℝ, 0 < u → ∀ z : V,
          (resolv G d u *ᵥ (fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
            (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y)) z ≤ C := by
  refine ⟨C₁ * K * (4 + 2 * m), by positivity, ?_⟩
  intro V _ _ G _ hdeg A S src hsrc hmult u hu z
  obtain ⟨hRu0, -, -⟩ := resolv_basic' hd G hdeg hu
  -- linearity: the potential of the sum is the sum of the potentials
  have hlin : (resolv G d u *ᵥ (fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y)) z =
      ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k * (resolv G d u *ᵥ
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A))) z := by
    change ∑ y, resolv G d u z y * ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y =
      ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k * ∑ y, resolv G d u z y *
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hlin, ← Finset.sum_filter_add_sum_filter_not S (fun k => (1 / 2 : ℝ) ^ k < 2 * u)]
  -- scales `s < 2u`
  have hsmall : ∑ k ∈ S.filter (fun k => (1 / 2 : ℝ) ^ k < 2 * u),
      C₁ * (1 / 2 : ℝ) ^ k * (resolv G d u *ᵥ
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A))) z ≤ 4 * (C₁ * K) := by
    have hTk : ∀ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k * (resolv G d u *ᵥ
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A))) z ≤
        C₁ * K / u * (1 / 2 : ℝ) ^ k := by
      intro k hk
      have hs : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have hφ := maxPrinciple_ret hd G hdeg hs hK.le A (src k \ Hset G d K u A)
        (Finset.sdiff_subset.trans (hsrc k hk))
      have hX := q2w_resolv_mulVec_le_div hd G hdeg hu _ hφ z
      calc C₁ * (1 / 2 : ℝ) ^ k * (resolv G d u *ᵥ
            (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A))) z
          ≤ C₁ * (1 / 2 : ℝ) ^ k * (K / u) :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg hC₁ hs.le)
        _ = C₁ * K / u * (1 / 2 : ℝ) ^ k := by ring
    have hgeo := q2w_dyadic_sum_le hu (S₁ := S.filter (fun k => (1 / 2 : ℝ) ^ k < 2 * u))
      (fun k hk => (Finset.mem_filter.1 hk).2)
    calc _ ≤ ∑ k ∈ S.filter (fun k => (1 / 2 : ℝ) ^ k < 2 * u), C₁ * K / u * (1 / 2 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk => hTk k (Finset.mem_filter.1 hk).1
      _ = C₁ * K / u * ∑ k ∈ S.filter (fun k => (1 / 2 : ℝ) ^ k < 2 * u), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ C₁ * K / u * (4 * u) :=
          mul_le_mul_of_nonneg_left hgeo (div_nonneg (mul_nonneg hC₁ hK.le) hu.le)
      _ = 4 * (C₁ * K) := by field_simp
  -- multiplicity: `Σ_k 1_{src k ∖ H_u} ≤ m 1_{A ∖ H_u}`
  have hmul : ∀ (S₂ : Finset ℕ), S₂ ⊆ S → ∀ y,
      ∑ k ∈ S₂, ind (src k \ Hset G d K u A) y ≤ (m : ℝ) * ind (A \ Hset G d K u A) y := by
    intro S₂ hS₂ y
    by_cases hy : y ∈ A \ Hset G d K u A
    · rw [show ind (A \ Hset G d K u A) y = 1 from if_pos hy, mul_one]
      calc ∑ k ∈ S₂, ind (src k \ Hset G d K u A) y ≤ ∑ k ∈ S₂, ind (src k) y := by
            refine Finset.sum_le_sum fun k _ => ?_
            unfold ind
            by_cases h1 : y ∈ src k \ Hset G d K u A
            · rw [if_pos h1, if_pos (Finset.mem_sdiff.1 h1).1]
            · rw [if_neg h1]; split_ifs <;> norm_num
        _ ≤ ∑ k ∈ S, ind (src k) y :=
            Finset.sum_le_sum_of_subset_of_nonneg hS₂ fun k _ _ => q2w_ind_nonneg _ y
        _ = ((S.filter (fun k => y ∈ src k)).card : ℝ) := by
            unfold ind; rw [Finset.sum_boole]
        _ ≤ m := by exact_mod_cast hmult y
    · rw [show ind (A \ Hset G d K u A) y = 0 from if_neg hy, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun k hk => ?_)
      unfold ind
      rw [if_neg]
      intro hyk
      apply hy
      have hyA := hsrc k (hS₂ hk) (Finset.mem_sdiff.1 hyk).1
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hyA).1, (Finset.mem_sdiff.1 hyk).2⟩
  -- scales `s ≥ 2u`
  have hbig : ∑ k ∈ S.filter (fun k => ¬ (1 / 2 : ℝ) ^ k < 2 * u),
      C₁ * (1 / 2 : ℝ) ^ k * (resolv G d u *ᵥ
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A))) z ≤
        2 * C₁ * m * K := by
    have hTk : ∀ k, ¬ (1 / 2 : ℝ) ^ k < 2 * u → C₁ * (1 / 2 : ℝ) ^ k * (resolv G d u *ᵥ
        (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A))) z ≤
        2 * C₁ * (resolv G d u *ᵥ ind (src k \ Hset G d K u A)) z := by
      intro k hks
      have hsu : 2 * u ≤ (1 / 2 : ℝ) ^ k := not_lt.1 hks
      rw [Matrix.mulVec_mulVec]
      have hY : (1 / 2 : ℝ) ^ k * ((resolv G d u * resolv G d ((1 / 2 : ℝ) ^ k)) *ᵥ
          ind (src k \ Hset G d K u A)) z ≤
          2 * (resolv G d u *ᵥ ind (src k \ Hset G d K u A)) z := by
        change (1 / 2 : ℝ) ^ k * ∑ y, (resolv G d u * resolv G d ((1 / 2 : ℝ) ^ k)) z y *
            ind (src k \ Hset G d K u A) y ≤
          2 * ∑ y, resolv G d u z y * ind (src k \ Hset G d K u A) y
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have h2 := q2w_resolv_mul_le_two hd G hdeg hu hsu z y
        have hi := q2w_ind_nonneg (src k \ Hset G d K u A) y
        calc (1 / 2 : ℝ) ^ k * ((resolv G d u * resolv G d ((1 / 2 : ℝ) ^ k)) z y *
              ind (src k \ Hset G d K u A) y)
            = ((1 / 2 : ℝ) ^ k * (resolv G d u * resolv G d ((1 / 2 : ℝ) ^ k)) z y) *
              ind (src k \ Hset G d K u A) y := by ring
          _ ≤ (2 * resolv G d u z y) * ind (src k \ Hset G d K u A) y :=
              mul_le_mul_of_nonneg_right h2 hi
          _ = 2 * (resolv G d u z y * ind (src k \ Hset G d K u A) y) := by ring
      calc C₁ * (1 / 2 : ℝ) ^ k * ((resolv G d u * resolv G d ((1 / 2 : ℝ) ^ k)) *ᵥ
            ind (src k \ Hset G d K u A)) z
          = C₁ * ((1 / 2 : ℝ) ^ k * ((resolv G d u * resolv G d ((1 / 2 : ℝ) ^ k)) *ᵥ
            ind (src k \ Hset G d K u A)) z) := by ring
        _ ≤ C₁ * (2 * (resolv G d u *ᵥ ind (src k \ Hset G d K u A)) z) :=
            mul_le_mul_of_nonneg_left hY hC₁
        _ = 2 * C₁ * (resolv G d u *ᵥ ind (src k \ Hset G d K u A)) z := by ring
    have hmax := maxPrinciple_ret hd G hdeg hu hK.le A (A \ Hset G d K u A)
      (Finset.Subset.refl _) z
    have hmS := hmul (S.filter (fun k => ¬ (1 / 2 : ℝ) ^ k < 2 * u)) (Finset.filter_subset _ _)
    calc _ ≤ ∑ k ∈ S.filter (fun k => ¬ (1 / 2 : ℝ) ^ k < 2 * u),
            2 * C₁ * (resolv G d u *ᵥ ind (src k \ Hset G d K u A)) z :=
          Finset.sum_le_sum fun k hk => hTk k (Finset.mem_filter.1 hk).2
      _ = 2 * C₁ * ∑ y, resolv G d u z y *
            ∑ k ∈ S.filter (fun k => ¬ (1 / 2 : ℝ) ^ k < 2 * u),
              ind (src k \ Hset G d K u A) y := by
          rw [← Finset.mul_sum]
          congr 1
          change ∑ k ∈ S.filter (fun k => ¬ (1 / 2 : ℝ) ^ k < 2 * u),
              ∑ y, resolv G d u z y * ind (src k \ Hset G d K u A) y = _
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ 2 * C₁ * ∑ y, resolv G d u z y * ((m : ℝ) * ind (A \ Hset G d K u A) y) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hmS y) (hRu0 z y)
      _ = 2 * C₁ * m * (resolv G d u *ᵥ ind (A \ Hset G d K u A)) z := by
          change _ = 2 * C₁ * m * ∑ y, resolv G d u z y * ind (A \ Hset G d K u A) y
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 * C₁ * m * K := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [hsmall, hbig]

/-- The Prop form `Q2WStmt d` (`SCTransportStmts.lean`) holds. -/
theorem q2_density_stmt {d : ℕ} (hd : 2 ≤ d) : Q2WStmt d :=
  fun K C₁ m hK hC₁ => q2_density_proof hd K C₁ m hK hC₁

end SCTransport
end CritFPTAS
