import CritFPTAS.SCTransportStmts
import CritFPTAS.SCCubeDefsPlace

/-!
# SC-TRANSPORT-A node [WKL] `wk_lemma1`: W-K Lemma 1 (Step 6) from [WK1] and [WK5]

`wk_lemma1_proof hd h_wk_step1 h_wk_step5 : WKLStmt d`, where `WKLStmt d` is the Prop form of the
frozen node `SCTransport.wk_lemma1` (`SCTransportStmts`; identity checked by `rfl` in
`StmtCheck.lean`). The two `may_assume` statements of report §14 are explicit hypotheses, verbatim:
`WK1Stmt.{0} d` (W-K Step 1, `|H_s| ≤ 2|D_s|` at `K = 4m`) and `WK5Stmt d` (W-K Steps 2–5,
`P_v(N_A ≥ m) ≤ e^{-2} + C₁/m + C₂ W_{i,r}` for every owner `i` of `v`).

Source: `reports/WK-theta.md` §3.1, Step 6: "By Steps 1 and 5,
`∫_{(1/(2r),1/r]}|H_s|ds ≤ (1/(2r))·2(d+2)·#{i : W_{i,r} > c_*} ≤ (d+2)/(c_*² r) Σ_i W_{i,r}²`.
Cauchy–Schwarz with `Σ_h d^{-|h-i|} ≤ (d+1)/(d-1)` gives `Σ_i W_{i,r}² ≤ ((d+1)/(d-1))² Σ_h F_{h,16r}²`.
Finally `Σ_r F_{h,16r}²/r = 16 Σ_{r' ≥ 16} F_{h,r'}²/r'`."

## Constants (all fixed before the graph; P16)

From [WK5] take `C₁, C₂ ≥ 0`. Put `m = ⌈10 C₁⌉₊ + 1` (the source's `m = ⌈10C₁⌉`, plus one so that
`m ≥ 1` also when `C₁ = 0`; then `C₁/m ≤ 1/10`), `K₀ = 4m`, and
`C_Θ = 400 (d+2) C₂² ((d+1)/(d-1))²` (`= 16 · 25 (d+2) C₂² S²`, `S = (d+1)/(d-1)`).

## Proof (dyadic form)

* Scale `k`, `s = 2^{-k}`, `r = 2^k`: `H^K_s ⊆ H^{4m}_s` for `K ≥ 4m` (`Hset_mono`), so
  `|H^K_s| ≤ 2|D_s|` by [WK1], `D_s = {v ∈ A : P_v(N_A ≥ m) > 1/2}`.
* `v ∈ D_s` with owner `i` (`v = X_i` or `v ∼ X_i`): [WK5] and `e^{-2} ≤ 1/5`, `C₁/m ≤ 1/10` give
  `C₂ W_{i,r} > 1/5`, so `1 ≤ 25 C₂² W_{i,r}²` (the source uses `e^{-2} < 0.14` and `c_*`; only the
  constant changes).
* Each `i` owns at most `d+2` sites (`owner_card_le`), so `|D_s| ≤ 25 C₂² (d+2) Σ_i W_{i,r}²`.
* Cauchy–Schwarz with row/column sums `Σ_h d^{-|h-i|} ≤ (d+1)/(d-1)` (`sum_sq_conv_le`, reusing
  `SCCube.row_sum_pow_natAbs_le`): `Σ_i W_{i,r}² ≤ S² Σ_h F_{h,16r}²`.
* `2^{-k-1}|H_{2^{-k}}| ≤ C_Θ Σ_h F_{h,2^{k+4}}²/2^{k+4}`; summing over `k` and dropping the first
  four scales (`tsum_shift_le`) gives `Θ_dy ≤ C_Θ Σ_h Σ_j F_{h,2^j}²/2^j = C_Θ · costT2`
  (summability: `Walks.costF_summable`).

Helpers (namespace `SCTransport.WKLAux`): `exp_neg_two_le`, `tsum_shift_le`, `row_sum_dpow_le`,
`col_sum_dpow_le`, `sum_sq_conv_le`, `Hset_mono`, `owner_card_le`, `exists_owner`.

Reused: `Walks.costF_summable` (`w15bFinal`), `SCCube.row_sum_pow_natAbs_le` (`SCCubeDefsPlace`),
Mathlib `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `Summable.sum_add_tsum_nat_add`,
`Summable.tsum_le_tsum`, `Summable.tsum_finsetSum`, `summable_nat_add_iff`,
`Real.quadratic_le_exp_of_nonneg`, `List.mem_iff_get`. Imports only sorry-free modules.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks

/-! ## Elementary helpers (namespace `WKLAux`, to avoid clashes with parallel node files) -/

namespace WKLAux

/-- `e^{-2} ≤ 1/5` (from `e^2 ≥ 1 + 2 + 2 = 5`). -/
lemma exp_neg_two_le : Real.exp (-2) ≤ 1 / 5 := by
  have h1 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
  have h2 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    norm_num at this; linarith
  have h3 : 0 < Real.exp (-2) := Real.exp_pos _
  nlinarith

/-- Dropping the first `N` terms of a nonnegative summable series. -/
lemma tsum_shift_le {g : ℕ → ℝ} (hg : Summable g) (h0 : ∀ j, 0 ≤ g j) (N : ℕ) :
    ∑' k, g (k + N) ≤ ∑' j, g j := by
  rw [← hg.sum_add_tsum_nat_add N]
  have : 0 ≤ ∑ i ∈ range N, g i := Finset.sum_nonneg fun i _ => h0 i
  linarith

/-- Row sums of `d^{-|h-i|}` over the sites `h` of a path: at most `(d+1)/(d-1)`
(reuses `SCCube.row_sum_pow_natAbs_le`). -/
lemma row_sum_dpow_le {d : ℕ} (hd : 2 ≤ d) (n i : ℕ) :
    ∑ h : Fin n, ((d : ℝ)⁻¹) ^ Int.natAbs (((h : ℕ) : ℤ) - (i : ℤ)) ≤
      (1 + (d : ℝ)⁻¹) / (1 - (d : ℝ)⁻¹) := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hr1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinj : Set.InjOn (fun h : Fin n => ((h : ℕ) : ℤ)) ((univ : Finset (Fin n)) : Set (Fin n)) := by
    intro a _ b _ hab
    simp only [Nat.cast_inj] at hab
    exact Fin.ext hab
  have e : ∑ h : Fin n, ((d : ℝ)⁻¹) ^ Int.natAbs (((h : ℕ) : ℤ) - (i : ℤ)) =
      ∑ j ∈ (univ : Finset (Fin n)).image (fun h : Fin n => ((h : ℕ) : ℤ)),
        ((d : ℝ)⁻¹) ^ Int.natAbs ((i : ℤ) - j) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    omega
  rw [e]
  exact SCCube.row_sum_pow_natAbs_le _ _ hr0 hr1

/-- Column sums of `d^{-|h-i|}` (by symmetry of `|h-i|`). -/
lemma col_sum_dpow_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (h : Fin n) :
    ∑ i : Fin n, ((d : ℝ)⁻¹) ^ Int.natAbs (((h : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ≤
      (1 + (d : ℝ)⁻¹) / (1 - (d : ℝ)⁻¹) := by
  have e : ∀ i : Fin n, ((d : ℝ)⁻¹) ^ Int.natAbs (((h : ℕ) : ℤ) - ((i : ℕ) : ℤ)) =
      ((d : ℝ)⁻¹) ^ Int.natAbs (((i : ℕ) : ℤ) - ((h : ℕ) : ℤ)) := fun i => by
    congr 1; omega
  simp_rw [e]
  exact row_sum_dpow_le hd n h

/-- **Cauchy–Schwarz / Schur** for a nonnegative kernel with row and column sums `≤ S`:
`Σ_i (Σ_h a_{ih} F_h)² ≤ S² Σ_h F_h²` (any real `F`). -/
lemma sum_sq_conv_le {n : ℕ} (a : Fin n → Fin n → ℝ) (ha : ∀ i h, 0 ≤ a i h) {S : ℝ}
    (hS : 0 ≤ S) (hrow : ∀ i, ∑ h, a i h ≤ S) (hcol : ∀ h, ∑ i, a i h ≤ S) (F : Fin n → ℝ) :
    ∑ i, (∑ h, a i h * F h) ^ 2 ≤ S ^ 2 * ∑ h, F h ^ 2 := by
  have h1 : ∀ i, (∑ h, a i h * F h) ^ 2 ≤ S * ∑ h, a i h * F h ^ 2 := by
    intro i
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin n))
      (r := fun h => a i h * F h) (f := fun h => a i h) (g := fun h => a i h * F h ^ 2)
      (fun h _ => ha i h) (fun h _ => mul_nonneg (ha i h) (sq_nonneg _))
      (fun h _ => le_of_eq (by ring))
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun h _ => mul_nonneg (ha i h) (sq_nonneg _)))
  calc ∑ i, (∑ h, a i h * F h) ^ 2 ≤ ∑ i, S * ∑ h, a i h * F h ^ 2 :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = S * ∑ h, F h ^ 2 * ∑ i, a i h := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ S * ∑ h, F h ^ 2 * S := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) hS
        exact mul_le_mul_of_nonneg_left (hcol h) (sq_nonneg _)
    _ = S ^ 2 * ∑ h, F h ^ 2 := by rw [← Finset.sum_mul]; ring

/-- `H_s` shrinks as `K` grows. -/
lemma Hset_mono {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {K K' : ℝ} (hK : K ≤ K') (s : ℝ) (A : Finset V) :
    Hset G d K' s A ⊆ Hset G d K s A := by
  intro x hx
  simp only [Hset, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_le_of_lt hK hx.2⟩

/-- Each site `i` of the path owns at most `d + 2` vertices (`X_i` and its neighbours). -/
lemma owner_card_le {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    (univ.filter (fun v => x = v ∨ G.Adj x v)).card ≤ d + 2 := by
  have hsub : univ.filter (fun v => x = v ∨ G.Adj x v) ⊆ insert x (G.neighborFinset x) := by
    intro v hv
    rcases (Finset.mem_filter.1 hv).2 with h | h
    · exact Finset.mem_insert.2 (Or.inl h.symm)
    · exact Finset.mem_insert.2 (Or.inr ((SimpleGraph.mem_neighborFinset G x v).2 h))
  calc (univ.filter (fun v => x = v ∨ G.Adj x v)).card ≤ (insert x (G.neighborFinset x)).card :=
        Finset.card_le_card hsub
    _ ≤ (G.neighborFinset x).card + 1 := Finset.card_insert_le _ _
    _ = G.degree x + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ d + 2 := by have := hdeg x; omega

/-- Every vertex of `A = P ∪ N(P)` has an owner `i` (`X_i = v` or `X_i ∼ v`). -/
lemma exists_owner {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : List V) {v : V} (hv : v ∈ setA G P) :
    ∃ i : Fin P.length, P.get i = v ∨ G.Adj (P.get i) v := by
  unfold setA at hv
  rcases Finset.mem_union.1 hv with h | h
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 h)
    exact ⟨i, Or.inl hi⟩
  · obtain ⟨x, hx, hxv⟩ := Finset.mem_biUnion.1 h
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hx)
    refine ⟨i, Or.inr ?_⟩
    rw [hi]
    exact (SimpleGraph.mem_neighborFinset G x v).1 hxv

end WKLAux

/-! ## W-K Lemma 1 -/

open WKLAux in
/-- **[WKL] W-K Lemma 1** from [WK1] and [WK5] (`reports/WK-theta.md` §3.1, Step 6: "By Steps 1
and 5, `∫_{(1/(2r),1/r]}|H_s|ds ≤ … ≤ (d+2)/(c_*² r) Σ_i W_{i,r}²`. Cauchy–Schwarz with
`Σ_h d^{-|h-i|} ≤ (d+1)/(d-1)` … Finally `Σ_r F_{h,16r}²/r = 16 Σ_{r' ≥ 16} F_{h,r'}²/r'`.").
`K₀ = 4(⌈10C₁⌉₊ + 1)`, `C_Θ = 400 (d+2) C₂² ((d+1)/(d-1))²`. -/
theorem wk_lemma1_proof {d : ℕ} (hd : 2 ≤ d) (h_wk_step1 : WK1Stmt.{0} d)
    (h_wk_step5 : WK5Stmt d) : WKLStmt d := by
  obtain ⟨C₁, C₂, hC₁, hC₂, H5⟩ := h_wk_step5
  set m : ℕ := ⌈10 * C₁⌉₊ + 1 with hm_def
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmC : C₁ / m ≤ 1 / 10 := by
    rw [div_le_iff₀ hm0]
    have h1 := Nat.le_ceil (10 * C₁)
    have h2 : (m : ℝ) = (⌈10 * C₁⌉₊ : ℝ) + 1 := by rw [hm_def]; push_cast; ring
    linarith
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set S : ℝ := (1 + (d : ℝ)⁻¹) / (1 - (d : ℝ)⁻¹) with hS_def
  have hS0 : 0 ≤ S := by
    have : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have : 0 ≤ (d : ℝ)⁻¹ := by positivity
    rw [hS_def]; exact div_nonneg (by linarith) (by linarith)
  set c₀ : ℝ := 400 * ((d : ℝ) + 2) * C₂ ^ 2 * S ^ 2 with hc₀_def
  have hc₀ : 0 ≤ c₀ := by positivity
  refine ⟨4 * m, c₀, ?_, hc₀, ?_⟩
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  intro K hK V _ _ G _ hdeg P hP
  set A := setA G P with hA_def
  -- `F_{h,2^j}` and `W_{i,2^k}`
  set F : Fin P.length → ℕ → ℝ := fun h j => costF G d P h (P.get h) (2 ^ j) with hF_def
  set a : Fin P.length → Fin P.length → ℝ :=
    fun i h => ((d : ℝ)⁻¹) ^ Int.natAbs (((h : ℕ) : ℤ) - ((i : ℕ) : ℤ)) with ha_def
  have ha0 : ∀ i h, 0 ≤ a i h := fun i h => by rw [ha_def]; positivity
  have hW : ∀ (i : Fin P.length) (k : ℕ),
      wkW G d P i (2 ^ k) = ∑ h, a i h * F h (k + 4) := by
    intro i k
    unfold wkW
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hF_def, ha_def]
    simp only
    congr 2
    rw [pow_add]; norm_num; ring
  -- the per-scale bound
  have hscale : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ) ≤
      c₀ * ∑ h, F h (k + 4) ^ 2 / (2 : ℝ) ^ (k + 4) := by
    intro k
    set s : ℝ := (1 / 2 : ℝ) ^ k with hs_def
    have hs : 0 < s := by positivity
    set D := A.filter (fun v => 1 / 2 < killTail G d s A m v) with hD_def
    -- Step 1 and monotonicity in `K`
    have hH1 : ((Hset G d K s A).card : ℝ) ≤ ((Hset G d (4 * m) s A).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Hset_mono G hK s A)
    have hH2 : ((Hset G d (4 * m) s A).card : ℝ) ≤ 2 * (D.card : ℝ) :=
      h_wk_step1 G hdeg m hm1 hs A
    -- Step 5: every `v ∈ D` has an owner with a large `W`
    set own : V → Finset (Fin P.length) :=
      fun v => univ.filter (fun i : Fin P.length => P.get i = v ∨ G.Adj (P.get i) v) with hown
    have hv : ∀ v ∈ D, (1 : ℝ) ≤ 25 * C₂ ^ 2 * ∑ i ∈ own v, wkW G d P i (2 ^ k) ^ 2 := by
      intro v hvD
      obtain ⟨hvA, hkill⟩ := Finset.mem_filter.1 hvD
      obtain ⟨i, hi⟩ := exists_owner G P hvA
      have h5 := H5 V G hdeg P hP k m hm1 v hvA i hi
      have he := exp_neg_two_le
      have hlarge : 1 / 5 < C₂ * wkW G d P i (2 ^ k) := by
        have : 1 / 2 < Real.exp (-2) + C₁ / m + C₂ * wkW G d P i (2 ^ k) :=
          lt_of_lt_of_le hkill h5
        linarith
      have hsq : (1 : ℝ) ≤ 25 * C₂ ^ 2 * wkW G d P i (2 ^ k) ^ 2 := by nlinarith
      have hmem : i ∈ own v := by rw [hown]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      have hle : wkW G d P i (2 ^ k) ^ 2 ≤ ∑ j ∈ own v, wkW G d P j (2 ^ k) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin P.length => wkW G d P j (2 ^ k) ^ 2)
          (fun j _ => sq_nonneg _) hmem
      have : 0 ≤ 25 * C₂ ^ 2 := by positivity
      nlinarith
    -- owners: `|D| ≤ 25 C₂² (d+2) Σ_i W_i²`
    have hD : (D.card : ℝ) ≤ 25 * C₂ ^ 2 * ((d : ℝ) + 2) * ∑ i : Fin P.length, wkW G d P i (2 ^ k) ^ 2 := by
      have hswap : ∑ v : V, ∑ i ∈ own v, wkW G d P i (2 ^ k) ^ 2 =
          ∑ i : Fin P.length, ((univ.filter (fun v => P.get i = v ∨ G.Adj (P.get i) v)).card : ℝ) *
            wkW G d P i (2 ^ k) ^ 2 := by
        simp only [hown, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcnt : ∀ i : Fin P.length,
          ((univ.filter (fun v => P.get i = v ∨ G.Adj (P.get i) v)).card : ℝ) ≤ (d : ℝ) + 2 := by
        intro i
        have := owner_card_le G hdeg (P.get i)
        exact_mod_cast this
      calc (D.card : ℝ) = ∑ v ∈ D, (1 : ℝ) := by simp
        _ ≤ ∑ v ∈ D, 25 * C₂ ^ 2 * ∑ i ∈ own v, wkW G d P i (2 ^ k) ^ 2 :=
            Finset.sum_le_sum hv
        _ ≤ ∑ v : V, 25 * C₂ ^ 2 * ∑ i ∈ own v, wkW G d P i (2 ^ k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        _ = 25 * C₂ ^ 2 * ∑ i : Fin P.length,
              ((univ.filter (fun v => P.get i = v ∨ G.Adj (P.get i) v)).card : ℝ) *
                wkW G d P i (2 ^ k) ^ 2 := by rw [← Finset.mul_sum, hswap]
        _ ≤ 25 * C₂ ^ 2 * ∑ i : Fin P.length, ((d : ℝ) + 2) * wkW G d P i (2 ^ k) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (hcnt i) (sq_nonneg _)
        _ = 25 * C₂ ^ 2 * ((d : ℝ) + 2) * ∑ i : Fin P.length, wkW G d P i (2 ^ k) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    -- Cauchy–Schwarz
    have hCS : ∑ i : Fin P.length, wkW G d P i (2 ^ k) ^ 2 ≤ S ^ 2 * ∑ h, F h (k + 4) ^ 2 := by
      simp_rw [hW]
      refine sum_sq_conv_le a ha0 hS0 (fun i => ?_) (fun h => ?_) (fun h => F h (k + 4))
      · exact row_sum_dpow_le hd P.length i
      · exact col_sum_dpow_le hd P.length h
    -- assemble the scale
    set X := ∑ h, F h (k + 4) ^ 2 with hX
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun h _ => sq_nonneg _
    have hcard : ((Hset G d K s A).card : ℝ) ≤ 50 * C₂ ^ 2 * ((d : ℝ) + 2) * S ^ 2 * X := by
      have := mul_le_mul_of_nonneg_left hCS (show (0 : ℝ) ≤ 25 * C₂ ^ 2 * ((d : ℝ) + 2) by
        positivity)
      nlinarith
    have hR : c₀ * ∑ h, F h (k + 4) ^ 2 / (2 : ℝ) ^ (k + 4) =
        (1 / 2 : ℝ) ^ (k + 1) * (50 * C₂ ^ 2 * ((d : ℝ) + 2) * S ^ 2 * X) := by
      rw [← Finset.sum_div, ← hX, hc₀_def]
      rw [show (1 / 2 : ℝ) ^ (k + 1) = 8 / (2 : ℝ) ^ (k + 4) by
        rw [one_div_pow, pow_add, pow_add]; field_simp; norm_num]
      ring
    rw [hR]
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  -- summation over the scales
  have hg : ∀ h : Fin P.length, Summable (fun j => F h j ^ 2 / (2 : ℝ) ^ j) := fun h =>
    costF_summable (G := G) (d := d) P h (P.get h)
  have hg0 : ∀ (h : Fin P.length) (j : ℕ), 0 ≤ F h j ^ 2 / (2 : ℝ) ^ j := fun h j =>
    div_nonneg (sq_nonneg _) (by positivity)
  have hsumR : Summable (fun k => c₀ * ∑ h, F h (k + 4) ^ 2 / (2 : ℝ) ^ (k + 4)) :=
    (summable_sum fun h _ =>
      (summable_nat_add_iff (f := fun j => F h j ^ 2 / (2 : ℝ) ^ j) 4).2 (hg h)).mul_left c₀
  have hsumL : Summable
      (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_two.mul_left (1 / 2 : ℝ)).mul_right (A.card : ℝ))
    have : ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ k) (1 / 2)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  unfold thetaDy
  calc ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * ((Hset G d K ((1 / 2 : ℝ) ^ k) A).card : ℝ)
      ≤ ∑' k : ℕ, c₀ * ∑ h, F h (k + 4) ^ 2 / (2 : ℝ) ^ (k + 4) :=
        Summable.tsum_le_tsum hscale hsumL hsumR
    _ = c₀ * ∑ h, ∑' k : ℕ, F h (k + 4) ^ 2 / (2 : ℝ) ^ (k + 4) := by
        rw [Summable.tsum_mul_left _ (summable_sum fun h _ =>
          (summable_nat_add_iff (f := fun j => F h j ^ 2 / (2 : ℝ) ^ j) 4).2 (hg h))]
        rw [Summable.tsum_finsetSum fun h _ =>
          (summable_nat_add_iff (f := fun j => F h j ^ 2 / (2 : ℝ) ^ j) 4).2 (hg h)]
    _ ≤ c₀ * ∑ h, ∑' j : ℕ, F h j ^ 2 / (2 : ℝ) ^ j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) hc₀
        exact tsum_shift_le (g := fun j => F h j ^ 2 / (2 : ℝ) ^ j) (hg h) (hg0 h) 4
    _ = c₀ * costT2 G d P := rfl

end SCTransport
end CritFPTAS
