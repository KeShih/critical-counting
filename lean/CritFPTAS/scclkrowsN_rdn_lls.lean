import CritFPTAS.SCClkRowsRd
import Mathlib.Analysis.PSeries

/-!
# scclkrows plan-v2 node `rdn_lls` ([REST-LLS]): proof (sorry-free)

Frozen statement: `SCClkRowsRdNodes.lean:73` (`CritFPTAS.SCClkRows.N.rdn_lls`, template sha256
`9ced1a9c…`), proposition `RdLLsNode` of `SCClkRowsRd.lean:3059` (module sha256 `6f864e4a…`), with
`RdLLsStmt` (`:3006`) and `RdC11Out` (`:3023`); prover signature copied verbatim from
`frozen/scclkrows/plan2/PlanSigs2.lean:65`. Names: `NP.rdn_lls` (plan name), `NP.rdn_lls_proof`
(name requested by the prover task, same statement). Helpers are prefixed `rdn_lls_` (theorems) and `rdnL` / `RdnL` (definitions).
Of the eight `may_assume` hypotheses only `H_intW_sq_le`, `H_rdn_chain` and `H_dyadic_cs` are
used. AI work, Lean-checked; not human-reviewed.

Source (clocks.md §5): "For two long pieces, if the smaller dyadic scale is `< b^{α/2}/2`, then
`bt ≥ √b` and the larger piece gives exponential decay in `√b`. In the other case the small source
row in (C11) gains an arbitrarily large inverse power of `b^{α/2}`. Choose that cutoff exponent
last … By Cauchy–Schwarz on the dyadic sum, the total squared norm of the remaining entries of row
`v` on a target set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`".

## Proof (per target `x`, then summed over `U`; `C_n = 0`)

1. §1 **Rows as path sums.** At an available source the posterior covariance is the hard-core
   covariance on the available graph (`rdn_lls_postCov_eq_covf`, from `postE_eq_hcE`,
   `postCov_of_mem`, `covf_eq_hcCov`), so `SCGen.op_cov` writes `R_r` as the full ordered-path sum
   (`rdn_lls_R_eq`); unavailable sources, unclocked targets and impossible records give zero rows
   (`rdn_lls_rows_zero`). Splitting the path list three ways (short / long-large / long-small) and
   (C10) (`rd_R_paths_le`) give `|R^l − R^{l,+}| ≤ C_R Σ_{m > cutL, small at ⌊log₂ m⌋} IW_m` and
   `|R^l| ≤ C_R Σ_{m > cutL} IW_m` (`rdn_lls_Rm_le`, `rdn_lls_Rl_le`; `IW = rdIntRowT`).
2. §2 **Prefix expansion.** `|B_r| ≤ B̃_r = ∏(1 + εÃ)` (`rdB_abs_le`, `rd_abs_A_le_At`) and the
   noncommutative expansion `∏_{i<k}(1 + Σ_l Y_{i,l}) = Σ_{σ} ∏_{q∈σ} Y_q` over selections
   (`rdnLSel`, `rdn_lls_expand`) write `B̃_r = Σ_σ (εC_A)^{|σ|} K_{chain(σ)}` (`rdn_lls_Bt_eq`).
3. §3 **The entry** `|(rdLL − rdLLp)(v,x)| ≤ Σ_k Σ_r P(r) ε C_R² Σ_{σ₁,m₁,σ₂,m₂}
   (εC_A)^{|σ₁|+|σ₂|} X(σ₁,m₁,σ₂,m₂)` with the matched entry `X = Σ_z U₁U₂` of the two arms
   (`rdn_lls_E_le`, via `rd_sum_sub`, `rdn_lls_entry_le`, `rdn_lls_rearr`).
4. §4 **Two bounds per term.** (T1) chains: `X ≤ C'^{n+3} ∏(1+l)² (G^{G[T]}_{≤L})^{1/p}`
   (`rdn_lls_X_chain`, from `RdChainStmt`, dropping the small-row filter). (T2) rows:
   Cauchy–Schwarz over `z`, Minkowski over the sources, (C11) on the small source row and
   `intW_sq_le` on the other main piece and on the prefix row sums (`rdn_lls_X_row`).
5. §5 **Analysis.** The prefix series with polynomial weights `(l+2)^D` is
   `≤ exp(2·3^{D+1}K)` for `α(D+1) ≤ 1/2` (discrete (C16), `rdn_lls_prefix_le`, via
   `SCClock.riemann_rpow`); prefix moments are multiplicative (`rdn_lls_moment`); the two-case
   decay (`rdn_lls_decay`): with `s = t_{k+1} ≤ 2t_k` and both lengths `> s^{-α}`, either
   `s√b ≥ 1` (then `t b ≥ √b/2` and `e^{-x} ≤ n!/x^n`), or `m₁ > s^{-α} > b^{α/2}` (then the
   small-row factor `(2^{⌊log₂ m₁⌋})^{-2J} ≤ 2^{2J} b^{-αJ}`), so the product is `≤ K b^{-2N}`
   with `αJ = 2N`.
6. §6 **Groups** by `q = min(⌈log₂ size⌉, |V|)`, size `= max(1 + Σ(1+l), max(m₁,m₂))`
   (`rdnLSz`, `rdnLCls`, `rdnLD`): the groups partition the majorant (`rdn_lls_D_sum`); the second
   (C15) bound `D_q ≤ K₂(2^q)^6 (G^{G[T]}_{≤10·2^q})^{1/p}` (`rdn_lls_D_second`: length
   monotonicity and saturation of `G_{≤h}` for the capped class); the first (C15) bound
   `D_q ≤ C₁ 2^{-qJ₁₅}` (`rdn_lls_D_first`: prefix-heavy terms by `J₁₅+2` moments, main-heavy
   terms by the decay and `Σ m^{-2} ≤ 2`).
7. §7 `dyadic_cs` at `(J₁₅, 6p, p, max(C₁, K₂^p))` (`rdn_lls_core`), `G[T] ≤ H`
   (`SCGreen.greenLe_mono_graph`), sum over `U`. Early steps: for `j ≥ |V|^{⌈1/α⌉}` the first
   cut exceeds `|V|`, so step `0` has no long pieces (`rdn_lls_j0`) and every nonzero term has
   `k ≥ 1`, `t_{k+1} ≤ 2t_k`.

## Constants (P16 rule 1)

`c_I, C_I` (`intW_sq_le`), `p ∈ (1,2), C_ch` (`rdn_chain`); for the rate `c`:
`J₁₅ = ⌈(6p+11)/(2−p)⌉`, `D = J₁₅ + 4`, `α₀ = 1/(2(D+1))`; for `α ≤ α₀`: `J = 2(J₁₅+6)/α`; for
every `c11` output `(A, M', C₁₁, C_J)`: `δ₀ = 1`; for `δ ∈ (0,1]`: `C = C'` of `dyadic_cs`;
per instance `C_n = 0`, `j₀ = |V|^{⌈1/α⌉}`.

## Reuse (exact names)

`SCClkRowsRd`: `rdR`, `rdRs`, `rdRl`, `rdRlp`, `rdBm`, `rdB`, `rdAf`, `rdM`, `rdLL`, `rdLLp`,
`rdKappa`, `rdAt`, `rdIntRowT`, `rdChainK`, `RdPieceOK`, `rdOrd`, `rdOrd_isSlotOrder`,
`rd_R_paths_le`, `rd_abs_A_le_At`, `rdB_abs_le`, `rdB_eq_prod`, `rd_sum_sub`, `rd_minkowski`,
`rd_filter_sum_le_family`, `rd_opathsN_len`, `rd_intRow_nonneg`, `rd_intW_nonneg`,
`rd_greenLe_nonneg`, `rd_postLaw_eq_zero`, `rd_eps_facts`, `rd_eps_pos`, `rdM_valid`, `rdM_Keps`,
`rd_gridT_nonneg`, `rdCR`, `rdCR_nonneg`, `rdCA`, `one_le_rdCA`. Root: `SCGen.op_cov`,
`SCGen.covf_eq_hcCov`, `SCGen.one_le_Zf`, `SCClock.ClockData.{postE_eq_hcE, postCov_of_mem,
mem_avail, actK_nonneg, recordProb_nonneg, sum_recordProb, length_of_mem_recs}`,
`SCClock.C9.postCov_symm`, `SCClock.mem_indepSets`, `SCClock.riemann_rpow`, `SCClock.gridT`,
`SCGreen.greenLe_mono`, `SCGreen.greenLe_mono_graph`, `Walks.{sum_path_eq_sum_live,
sum_pl_to_live, sum_pl_symm, live_ne_nil, mem_liveSet, liveWt, survLen, survLen_le_one}`,
`DirectedProblem.GS_degree_le`. Copied: `NP.c8_sum_greenLen_le` (`scclkrowsN_c8.lean`) as
`rdn_lls_sum_greenLen_le`. Mathlib: `Real.pow_div_factorial_le_exp`, `sum_Ioo_inv_sq_le`,
`Nat.clog`, `Nat.le_pow_clog`, `Nat.pow_pred_clog_lt_self`, `Nat.lt_two_pow_self`,
`Real.sum_mul_le_sqrt_mul_sqrt`, `Real.rpow_{neg, natCast, mul, le_rpow_of_nonpos, lt_rpow,
rpow_inv, inv_rpow}`, `Real.mul_rpow`, `Real.add_one_le_exp`, `List.append_inj'`,
`Finset.sum_union`, `Finset.sum_image`, `Finset.sum_mul_sum`, `Finset.sum_comm`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph
open scoped Matrix

/-! ## §1. The posterior covariance as a hard-core covariance, and the long rows as path sums -/

section bridge

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rdn_lls_hcE_congr_fun (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ)
    (S : Finset V) {f g : Finset V → ℝ} (h : ∀ J ∈ indepSets G S, f J = g J) :
    SCClock.hcE G c S f = SCClock.hcE G c S g := by
  unfold SCClock.hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [h J hJ]

theorem rdn_lls_hcE_zero (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℝ) (S : Finset V) :
    SCClock.hcE G c S (fun _ => 0) = 0 := by
  unfold SCClock.hcE; simp

variable {M : SCClock.ClockData V}

/-- Unavailable sources carry no posterior covariance. -/
theorem rdn_lls_postCov_notAvail (hM : M.Valid) (A : Finset V) (k : ℕ) {x : V}
    (hx : x ∉ M.avail A) (z : V) : M.postCov A k x z = 0 := by
  by_cases hA : A ∈ indepSets M.G M.S
  · by_cases hxA : x ∈ A
    · rw [SCClock.C9.postCov_symm]
      exact SCClock.ClockData.postCov_of_mem hM hA k hxA z
    · have h0 : ∀ J ∈ indepSets M.G (M.avail A), SCClock.occ x (A ∪ J) = 0 := by
        intro J hJ
        have hJs := (SCClock.mem_indepSets.mp hJ).1
        unfold SCClock.occ
        rw [if_neg]
        intro hm
        rcases mem_union.mp hm with h | h
        · exact hxA h
        · exact hx (hJs h)
      have e1 : M.postE A k (fun I => SCClock.occ x I * SCClock.occ z I) = 0 := by
        rw [SCClock.ClockData.postE_eq_hcE hM hA,
          rdn_lls_hcE_congr_fun _ _ _ (g := fun _ => 0)
            (fun J hJ => by simp only [h0 J hJ, zero_mul]),
          rdn_lls_hcE_zero]
      have e2 : M.postMean A k x = 0 := by
        unfold SCClock.ClockData.postMean
        rw [SCClock.ClockData.postE_eq_hcE hM hA,
          rdn_lls_hcE_congr_fun _ _ _ (g := fun _ => 0) (fun J hJ => h0 J hJ), rdn_lls_hcE_zero]
      unfold SCClock.ClockData.postCov
      rw [e1, e2]; ring
  · unfold SCClock.ClockData.postCov SCClock.ClockData.postMean SCClock.ClockData.postE
    simp [rd_postLaw_eq_zero hA]

/-- **The posterior covariance at an available source is the hard-core covariance on the available
graph** at the posterior activities (clocks.md §2 "remove the announcing vertices and their
neighbors … On the available graph the activities are multiplied by `e^{-t}`"). -/
theorem rdn_lls_postCov_eq_covf (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) {x : V} (hx : x ∈ M.avail A) (z : V) :
    M.postCov A k x z = SCGen.covf M.G (M.actK k) (M.avail A) x z := by
  have hxA : x ∉ A := (SCClock.ClockData.mem_avail.mp hx).2.1
  have hox : ∀ J, SCClock.occ x (A ∪ J) = SCClock.occ x J := by
    intro J; unfold SCClock.occ; simp [mem_union, hxA]
  rw [SCGen.covf_eq_hcCov]
  by_cases hzA : z ∈ A
  · rw [SCClock.ClockData.postCov_of_mem hM hA k hzA x]
    have hzav : z ∉ M.avail A := fun h => (SCClock.ClockData.mem_avail.mp h).2.1 hzA
    have h0 : ∀ J ∈ indepSets M.G (M.avail A), SCClock.occ z J = 0 := by
      intro J hJ
      unfold SCClock.occ
      rw [if_neg (fun h => hzav ((SCClock.mem_indepSets.mp hJ).1 h))]
    unfold SCClock.hcCov
    rw [rdn_lls_hcE_congr_fun _ _ _ (g := fun _ => 0)
        (fun J hJ => by simp only [h0 J hJ, mul_zero]),
      rdn_lls_hcE_congr_fun _ _ _ (f := SCClock.occ z) (g := fun _ => 0) h0, rdn_lls_hcE_zero]
    ring
  · have hoz : ∀ J, SCClock.occ z (A ∪ J) = SCClock.occ z J := by
      intro J; unfold SCClock.occ; simp [mem_union, hzA]
    unfold SCClock.ClockData.postCov SCClock.ClockData.postMean SCClock.hcCov
    rw [SCClock.ClockData.postE_eq_hcE hM hA, SCClock.ClockData.postE_eq_hcE hM hA,
      SCClock.ClockData.postE_eq_hcE hM hA]
    simp only [hox, hoz]

end bridge

/-! ### List-sum bookkeeping -/

section lists

theorem rdn_lls_list_split {α : Type*} (f : α → ℝ) (P : α → Prop) [DecidablePred P] :
    ∀ L : List α, (L.map f).sum =
      ((L.filter (fun a => P a)).map f).sum + ((L.filter (fun a => ¬ P a)).map f).sum
  | [] => by simp
  | a :: L => by
    have ih := rdn_lls_list_split f P L
    by_cases h : P a
    · simp only [List.filter_cons, h, decide_true, decide_false, not_true_eq_false,
        if_true, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, ih]
      ring
    · simp only [List.filter_cons, h, decide_true, decide_false, not_false_eq_true,
        if_true, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, ih]
      ring

theorem rdn_lls_filter_congr {α : Type*} (f : α → ℝ) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, P a ↔ Q a) (L : List α) :
    ((L.filter (fun a => P a)).map f).sum = ((L.filter (fun a => Q a)).map f).sum := by
  congr 2
  exact List.filter_congr fun a _ => by simp [h a]

/-- A filtered list sum whose predicate depends only on the length, regrouped by lengths. -/
theorem rdn_lls_sum_filter_len {α : Type*} (g : List α → ℝ) (Q : ℕ → Prop) [DecidablePred Q]
    (N : ℕ) : ∀ L : List (List α), (∀ Γ ∈ L, Γ.length ≤ N) →
      ((L.filter (fun Γ => Q Γ.length)).map g).sum =
        ∑ m ∈ range (N + 1), if Q m then ((L.filter (fun Γ => Γ.length = m)).map g).sum else 0
  | [], _ => by simp
  | a :: L, hL => by
    have ih := rdn_lls_sum_filter_len g Q N L (fun Γ hΓ => hL Γ (List.mem_cons_of_mem a hΓ))
    have ha : a.length ≤ N := hL a List.mem_cons_self
    have e : ∀ m, (if Q m then (((a :: L).filter (fun Γ => Γ.length = m)).map g).sum else 0) =
        (if a.length = m then (if Q m then g a else 0) else 0) +
          (if Q m then ((L.filter (fun Γ => Γ.length = m)).map g).sum else 0) := by
      intro m
      by_cases hq : Q m <;> by_cases h : a.length = m <;> simp [hq, h]
    rw [sum_congr rfl (fun m _ => e m), sum_add_distrib, ← ih, sum_ite_eq]
    rw [if_pos (mem_range.mpr (by omega))]
    by_cases hq : Q a.length <;> simp [hq]

/-- A sub-filter of nonnegative terms has a smaller sum. -/
theorem rdn_lls_filter_mono {α : Type*} (h : α → ℝ) (hh : ∀ a, 0 ≤ h a) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a, P a → Q a) (L : List α) :
    ((L.filter (fun a => P a)).map h).sum ≤ ((L.filter (fun a => Q a)).map h).sum := by
  have := rd_filter_sum_le_family h hh P ({()} : Finset Unit) (fun _ a => Q a) L
    (fun a _ hP => ⟨(), mem_singleton_self _, hPQ a hP⟩)
  simpa using this

/-- Three-way split of a list sum by mutually exclusive, exhaustive predicates. -/
theorem rdn_lls_list_split3 {α : Type*} (f : α → ℝ) (P Q R : α → Prop) [DecidablePred P]
    [DecidablePred Q] [DecidablePred R] (h1 : ∀ a, P a ∨ Q a ∨ R a) (h2 : ∀ a, P a → ¬ Q a)
    (h3 : ∀ a, P a → ¬ R a) (h4 : ∀ a, Q a → ¬ R a) :
    ∀ L : List α, (L.map f).sum = ((L.filter (fun a => P a)).map f).sum +
      ((L.filter (fun a => Q a)).map f).sum + ((L.filter (fun a => R a)).map f).sum
  | [] => by simp
  | a :: L => by
    have ih := rdn_lls_list_split3 f P Q R h1 h2 h3 h4 L
    rcases h1 a with hP | hQ | hR
    · have hQ := h2 a hP
      have hR := h3 a hP
      simp only [List.filter_cons, hP, hQ, hR, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, ih]
      ring
    · have hP : ¬ P a := fun h => h2 a h hQ
      have hR := h4 a hQ
      simp only [List.filter_cons, hP, hQ, hR, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, ih]
      ring
    · have hP : ¬ P a := fun h => h3 a h hR
      have hQ : ¬ Q a := fun h => h4 a h hR
      simp only [List.filter_cons, hP, hQ, hR, decide_true, decide_false, if_true,
        Bool.false_eq_true, if_false, List.map_cons, List.sum_cons, ih]
      ring

end lists

/-! ### The long rows of the model as path sums ((C10) for `R^l` and `R^l − R^{l,+}`) -/

section rows

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {δ : ℝ}

theorem rdn_lls_rdIntRowT_nonneg {d : ℕ} (hb : ∀ v, 0 ≤ b v) (κ : DescCfg V) (hκ : κ.b = b)
    (l : ℕ) (x z : V) : 0 ≤ rdIntRowT G d κ l x z := by
  unfold rdIntRowT
  split_ifs
  · exact rd_intRow_nonneg hb κ hκ x l z
  · exact le_rfl

/-- At an impossible record (non-independent announced set) the posterior occupancies vanish. -/
theorem rdn_lls_postMean_notIndep {M : SCClock.ClockData V} {A : Finset V}
    (hA : A ∉ indepSets M.G M.S) (k : ℕ) (z : V) : M.postMean A k z = 0 := by
  unfold SCClock.ClockData.postMean SCClock.ClockData.postE
  exact sum_eq_zero fun I _ => by rw [rd_postLaw_eq_zero hA k I, zero_mul]

/-- **`R_r` at the model as the full ordered-path sum** (`SCGen.op_cov` on the available graph at
the posterior activities; positive activities are not needed, `Z ≥ 1`). -/
theorem rdn_lls_R_eq (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (j : ℕ) (r : List (Finset V))
    (hA : SCClock.annSet r ∈ indepSets G T) {w z : V}
    (hw : w ∈ (rdM G T b δ j).avail (SCClock.annSet r)) (hz : z ∈ T) :
    rdR (rdM G T b δ j) r w z =
      SCGen.varf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r)) w *
        ((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) w z).map
          (SCGen.opathW G ((rdM G T b δ j).actK r.length))).sum /
        ((rdM G T b δ j).a w *
          Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z)) := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  have hc : ∀ v, 0 ≤ (rdM G T b δ j).actK r.length v :=
    SCClock.ClockData.actK_nonneg hM r.length
  have hZ : ∀ R ⊆ (rdM G T b δ j).avail (SCClock.annSet r),
      SCGen.Zf G ((rdM G T b δ j).actK r.length) R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hc R)).ne'
  unfold rdR
  rw [if_pos (show z ∈ (rdM G T b δ j).B from hz),
    rdn_lls_postCov_eq_covf hM hA r.length hw z]
  change SCGen.covf G ((rdM G T b δ j).actK r.length) ((rdM G T b δ j).avail (SCClock.annSet r))
    w z / _ = _
  rw [SCGen.op_cov (G := G) _ (rdOrd_isSlotOrder G) hw z hZ]

/-- Descent paths of any vertex set have length at most `|V|`. -/
theorem rdn_lls_opaths_len (ord : Finset V → V → List V) (S : Finset V) (w z : V) :
    ∀ Γ ∈ SCGen.opaths ord S w z, Γ.length ≤ Fintype.card V := by
  intro Γ hΓ
  have h := rd_opathsN_len ord z _ S w Γ hΓ
  have hS : S.card ≤ Fintype.card V := card_le_univ S
  omega

/-- Outside the good case (available source, clocked target, possible record) the three row
matrices vanish. -/
theorem rdn_lls_rows_zero (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) {d : ℕ} (α A M' : ℝ) (j : ℕ)
    (r : List (Finset V)) (w z : V)
    (hbad : ¬ (w ∈ (rdM G T b δ j).avail (SCClock.annSet r) ∧ z ∈ T ∧
      SCClock.annSet r ∈ indepSets G T)) :
    rdR (rdM G T b δ j) r w z = 0 ∧ rdRs (rdM G T b δ j) (rdOrd G) α δ j r w z = 0 ∧
      rdRlp G T b α δ d A M' j r w z = 0 := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  by_cases hw : w ∈ (rdM G T b δ j).avail (SCClock.annSet r)
  · by_cases hz : z ∈ T
    · have hA : SCClock.annSet r ∉ indepSets G T := fun h => hbad ⟨hw, hz, h⟩
      have hp : (rdM G T b δ j).postMean (SCClock.annSet r) r.length z = 0 :=
        rdn_lls_postMean_notIndep (M := rdM G T b δ j) hA r.length z
      refine ⟨?_, ?_, ?_⟩
      · unfold rdR; rw [hp]; simp
      · unfold rdRs; rw [hp]; simp
      · unfold rdRlp; rw [hp]; simp
    · refine ⟨?_, ?_, ?_⟩
      · unfold rdR; rw [if_neg (show z ∉ (rdM G T b δ j).B from hz)]
      · unfold rdRs; rw [if_neg (fun h => hz h.2.2)]
      · unfold rdRlp; rw [if_neg (fun h => hz h.2.2)]
  · refine ⟨?_, ?_, ?_⟩
    · unfold rdR
      rw [rdn_lls_postCov_notAvail hM _ _ hw z]
      simp
    · unfold rdRs; rw [if_neg (fun h => hw h.2.1)]
    · unfold rdRlp; rw [if_neg (fun h => hw h.2.1)]

theorem rdn_lls_sumIRT_nonneg {d : ℕ} (hb : ∀ v, 0 ≤ b v) (j : ℕ) (r : List (Finset V))
    (Q : ℕ → Prop) [DecidablePred Q] (w z : V) :
    0 ≤ ∑ m ∈ range (Fintype.card V + 1),
      if Q m then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0 :=
  sum_nonneg fun m _ => by
    split_ifs
    · exact rdn_lls_rdIntRowT_nonneg hb _ rfl m w z
    · exact le_rfl

/-- The filtered path sum of interior weights, regrouped into the fixed-length rows `IW_m`. -/
theorem rdn_lls_paths_to_IRT {d : ℕ} (j : ℕ) (r : List (Finset V)) (Q : ℕ → Prop)
    [DecidablePred Q] {w : V} (hw : w ∈ (rdM G T b δ j).avail (SCClock.annSet r)) (z : V) :
    (((SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) w z).filter
        (fun Γ => Q Γ.length)).map
        (intW G d (bDisc b (SCClock.gridT (rdM G T b δ j).ε r.length)))).sum =
      ∑ m ∈ range (Fintype.card V + 1),
        if Q m then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0 := by
  rw [rdn_lls_sum_filter_len _ Q _ _ (rdn_lls_opaths_len _ _ w z)]
  refine sum_congr rfl fun m _ => ?_
  have hT : w ∈ (rdKappa G T b δ j (rdOrd G) r).T := hw
  unfold rdIntRowT
  rw [if_pos hT]
  rfl

/-- **(C10) for `R^l − R^{l,+}`** (the long paths whose source row is small at their dyadic
scale): `|(R^l_r − R^{l,+}_r)(w,z)| ≤ C_R Σ_{m > cutL, w small at ⌊log₂ m⌋} IW_m(κ_r)(w,z)`. -/
theorem rdn_lls_Rm_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α A M' : ℝ) (j : ℕ) (r : List (Finset V))
    (hr : r.length < j + 1) (w z : V) :
    |rdRl G T b α δ j r w z - rdRlp G T b α δ d A M' j r w z| ≤
      rdCR d * ∑ m ∈ range (Fintype.card V + 1),
        if cutL α δ (j + 1) r.length < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w then
          rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0 := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hRHS := mul_nonneg (rdCR_nonneg d) (rdn_lls_sumIRT_nonneg (G := G) (T := T) (δ := δ)
    (d := d) hb0 j r (fun m => cutL α δ (j + 1) r.length < m ∧
      ¬ IsLargeRow G d A M' (Nat.log 2 m) w) w z)
  have hRl : rdRl G T b α δ j r w z =
      rdR (rdM G T b δ j) r w z - rdRs (rdM G T b δ j) (rdOrd G) α δ j r w z := rfl
  by_cases hgood : w ∈ (rdM G T b δ j).avail (SCClock.annSet r) ∧ z ∈ T ∧
      SCClock.annSet r ∈ indepSets G T
  swap
  · obtain ⟨h1, h2, h3⟩ := rdn_lls_rows_zero (d := d) hb0 hδ α A M' j r w z hgood
    rw [hRl, h1, h2, h3]
    simpa using hRHS
  obtain ⟨hw, hz, hA⟩ := hgood
  set L := SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) w z
  set f := SCGen.opathW G ((rdM G T b δ j).actK r.length)
  set V0 := SCGen.varf G ((rdM G T b δ j).actK r.length)
    ((rdM G T b δ j).avail (SCClock.annSet r)) w
  set D := (rdM G T b δ j).a w *
    Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z)
  set cut := cutL α δ (j + 1) r.length
  have e1 : rdR (rdM G T b δ j) r w z = V0 * (L.map f).sum / D :=
    rdn_lls_R_eq hb0 hδ j r hA hw hz
  have e2 : rdRs (rdM G T b δ j) (rdOrd G) α δ j r w z =
      V0 * ((L.filter (fun Γ => Γ.length ≤ cut)).map f).sum / D := by
    unfold rdRs; rw [if_pos ⟨hr, hw, hz⟩]; rfl
  have e3 : rdRlp G T b α δ d A M' j r w z =
      V0 * ((L.filter (fun Γ => cut < Γ.length ∧
        IsLargeRow G d A M' (Nat.log 2 Γ.length) w)).map f).sum / D := by
    unfold rdRlp; rw [if_pos ⟨hr, hw, hz⟩]
  have hsplit := rdn_lls_list_split3 f (fun Γ : List (Finset V × V) => Γ.length ≤ cut)
    (fun Γ => cut < Γ.length ∧ IsLargeRow G d A M' (Nat.log 2 Γ.length) w)
    (fun Γ => cut < Γ.length ∧ ¬ IsLargeRow G d A M' (Nat.log 2 Γ.length) w)
    (fun Γ => by
      by_cases h1 : Γ.length ≤ cut
      · exact Or.inl h1
      · by_cases h2 : IsLargeRow G d A M' (Nat.log 2 Γ.length) w
        · exact Or.inr (Or.inl ⟨by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨by omega, h2⟩))
    (fun Γ h1 h2 => by omega) (fun Γ h1 h2 => by omega) (fun Γ h1 h2 => h2.2 h1.2) L
  have hid : rdRl G T b α δ j r w z - rdRlp G T b α δ d A M' j r w z =
      V0 * ((L.filter (fun Γ => cut < Γ.length ∧
        ¬ IsLargeRow G d A M' (Nat.log 2 Γ.length) w)).map f).sum / D := by
    rw [hRl, e1, e2, e3, hsplit]; ring
  rw [hid]
  refine (rd_R_paths_le hd hdeg hb hδ (rdOrd_isSlotOrder G) j r w z
    (fun Γ => cut < Γ.length ∧ ¬ IsLargeRow G d A M' (Nat.log 2 Γ.length) w)
    (by simp)).trans (le_of_eq ?_)
  rw [rdn_lls_paths_to_IRT j r (fun m => cut < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w) hw z]

/-- **(C10) for `R^l`**: `|R^l_r(w,z)| ≤ C_R Σ_{m > cutL} IW_m(κ_r)(w,z)`. -/
theorem rdn_lls_Rl_le {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (α : ℝ) (j : ℕ) (r : List (Finset V))
    (hr : r.length < j + 1) (w z : V) :
    |rdRl G T b α δ j r w z| ≤
      rdCR d * ∑ m ∈ range (Fintype.card V + 1),
        if cutL α δ (j + 1) r.length < m then
          rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0 := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hRHS := mul_nonneg (rdCR_nonneg d) (rdn_lls_sumIRT_nonneg (G := G) (T := T) (δ := δ)
    (d := d) hb0 j r (fun m => cutL α δ (j + 1) r.length < m) w z)
  have hRl : rdRl G T b α δ j r w z =
      rdR (rdM G T b δ j) r w z - rdRs (rdM G T b δ j) (rdOrd G) α δ j r w z := rfl
  by_cases hgood : w ∈ (rdM G T b δ j).avail (SCClock.annSet r) ∧ z ∈ T ∧
      SCClock.annSet r ∈ indepSets G T
  swap
  · obtain ⟨h1, h2, -⟩ := rdn_lls_rows_zero (d := d) hb0 hδ α 0 0 j r w z hgood
    rw [hRl, h1, h2]
    simpa using hRHS
  obtain ⟨hw, hz, hA⟩ := hgood
  set L := SCGen.opaths (rdOrd G) ((rdM G T b δ j).avail (SCClock.annSet r)) w z
  set f := SCGen.opathW G ((rdM G T b δ j).actK r.length)
  set V0 := SCGen.varf G ((rdM G T b δ j).actK r.length)
    ((rdM G T b δ j).avail (SCClock.annSet r)) w
  set D := (rdM G T b δ j).a w *
    Real.sqrt ((rdM G T b δ j).postMean (SCClock.annSet r) r.length z)
  set cut := cutL α δ (j + 1) r.length
  have e1 : rdR (rdM G T b δ j) r w z = V0 * (L.map f).sum / D :=
    rdn_lls_R_eq hb0 hδ j r hA hw hz
  have e2 : rdRs (rdM G T b δ j) (rdOrd G) α δ j r w z =
      V0 * ((L.filter (fun Γ => Γ.length ≤ cut)).map f).sum / D := by
    unfold rdRs; rw [if_pos ⟨hr, hw, hz⟩]; rfl
  have hsplit := rdn_lls_list_split f (fun Γ : List (Finset V × V) => Γ.length ≤ cut) L
  have hcongr := rdn_lls_filter_congr f (fun Γ : List (Finset V × V) => ¬ Γ.length ≤ cut)
    (fun Γ => cut < Γ.length) (fun Γ => not_le) L
  have hid : rdRl G T b α δ j r w z =
      V0 * ((L.filter (fun Γ => cut < Γ.length)).map f).sum / D := by
    rw [hRl, e1, e2, hsplit, hcongr]; ring
  rw [hid]
  refine (rd_R_paths_le hd hdeg hb hδ (rdOrd_isSlotOrder G) j r w z
    (fun Γ => cut < Γ.length) (by simp)).trans (le_of_eq ?_)
  rw [rdn_lls_paths_to_IRT j r (fun m => cut < m) hw z]

end rows

/-! ## §2. Expansion of the prefix majorant `B̃_r = ∏(1 + εÃ)` into chains of pieces

`rdnLSel F k`: the selections `σ` = increasing lists of `(step i, length l)` with `i < k`,
`l ∈ F i` (each step contributes the identity or one piece). For a ring,
`∏_{i<k}(1 + Σ_{l∈F i} Y i l) = Σ_{σ ∈ rdnLSel F k} ∏_{q∈σ} Y q` (`rdn_lls_expand`), in order. -/

/-- The selections of pieces along `k` steps. -/
def rdnLSel (F : ℕ → Finset ℕ) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | k + 1 => rdnLSel F k ∪ (rdnLSel F k ×ˢ F k).image (fun p => p.1 ++ [(k, p.2)])

theorem rdnLSel_fst_lt (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, ∀ q ∈ σ, q.1 < k
  | 0, σ, h, q, hq => by
    simp only [rdnLSel, mem_singleton] at h; subst h; simp at hq
  | k + 1, σ, h, q, hq => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', hl⟩, rfl⟩
    · exact Nat.lt_succ_of_lt (rdnLSel_fst_lt F k σ h q hq)
    · rcases List.mem_append.mp hq with h | h
      · exact Nat.lt_succ_of_lt (rdnLSel_fst_lt F k σ' hσ' q h)
      · rw [List.mem_singleton] at h; subst h; exact Nat.lt_succ_self k

theorem rdnLSel_snd_mem (F : ℕ → Finset ℕ) :
    ∀ k, ∀ σ ∈ rdnLSel F k, ∀ q ∈ σ, q.2 ∈ F q.1
  | 0, σ, h, q, hq => by
    simp only [rdnLSel, mem_singleton] at h; subst h; simp at hq
  | k + 1, σ, h, q, hq => by
    simp only [rdnLSel, mem_union, mem_image, mem_product] at h
    rcases h with h | ⟨⟨σ', l⟩, ⟨hσ', hl⟩, rfl⟩
    · exact rdnLSel_snd_mem F k σ h q hq
    · rcases List.mem_append.mp hq with h | h
      · exact rdnLSel_snd_mem F k σ' hσ' q h
      · rw [List.mem_singleton] at h; subst h; exact hl

/-- **Noncommutative expansion of an ordered product of `1 + Σ` factors.** -/
theorem rdn_lls_expand {R : Type*} [Ring R] (F : ℕ → Finset ℕ) (Y : ℕ → ℕ → R) :
    ∀ k, ((List.range k).map (fun i => 1 + ∑ l ∈ F i, Y i l)).prod =
      ∑ σ ∈ rdnLSel F k, (σ.map (fun q => Y q.1 q.2)).prod
  | 0 => by simp [rdnLSel]
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, rdn_lls_expand F Y k]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hdisj : Disjoint (rdnLSel F k)
        ((rdnLSel F k ×ˢ F k).image (fun p => p.1 ++ [(k, p.2)])) := by
      rw [Finset.disjoint_left]
      intro σ hσ hσ'
      obtain ⟨⟨σ', l⟩, -, rfl⟩ := mem_image.mp hσ'
      have := rdnLSel_fst_lt F k _ hσ (k, l) (by simp)
      exact lt_irrefl k this
    have hinj : Set.InjOn (fun p : List (ℕ × ℕ) × ℕ => p.1 ++ [(k, p.2)])
        (rdnLSel F k ×ˢ F k : Finset _) := by
      intro p _ p' _ h
      have h' := List.append_inj' h (by simp)
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h'
      exact Prod.ext h'.1 h'.2
    rw [rdnLSel, sum_union hdisj, sum_image hinj, mul_add, mul_one, sum_mul, sum_product]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp [List.map_append, List.prod_append]

/-- Scalars pull out of an ordered product of matrices. -/
theorem rdn_lls_prod_smul {V ι : Type*} [Fintype V] [DecidableEq V] (c : ℝ)
    (X : ι → Matrix V V ℝ) : ∀ σ : List ι,
      (σ.map (fun q => c • X q)).prod = c ^ σ.length • (σ.map X).prod
  | [] => by simp
  | q :: σ => by
    rw [List.map_cons, List.prod_cons, rdn_lls_prod_smul c X σ, List.map_cons, List.prod_cons,
      smul_mul_smul, List.length_cons, pow_succ']

section chains

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (δ : ℝ) (j : ℕ)

/-- The configuration of the `i`-th prefix of the record `r` (the record after `i` steps). -/
def rdnLKap (r : List (Finset V)) (i : ℕ) : DescCfg V :=
  rdKappa G T b δ j (rdOrd G) (r.drop (r.length - i))

/-- The admissible prefix lengths at step `i`: `l ≤ cutL(t_{i+1})`. -/
def rdnLF (α : ℝ) : ℕ → Finset ℕ := fun i => range (cutL α δ (j + 1) i + 1)

/-- The chain of pieces of a selection. -/
def rdnLCh (r : List (Finset V)) (σ : List (ℕ × ℕ)) : List (DescCfg V × ℕ) :=
  σ.map (fun q => (rdnLKap G T b δ j r q.1, q.2))

variable {G T b δ j}

theorem rdn_lls_rdAt_eq {α : ℝ} {d : ℕ} (r' : List (Finset V)) (hr' : r'.length < j + 1) :
    rdAt G T b α δ d j r' = rdCA d • ∑ l ∈ range (cutL α δ (j + 1) r'.length + 1),
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r') l := by
  ext x z
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  unfold rdAt rdIntRowT
  by_cases hx : x ∈ (rdM G T b δ j).avail (SCClock.annSet r')
  · rw [if_pos ⟨hr', hx⟩]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [if_pos (show x ∈ (rdKappa G T b δ j (rdOrd G) r').T from hx)]
  · rw [if_neg (fun h => hx h.2)]
    have : ∀ l, (if x ∈ (rdKappa G T b δ j (rdOrd G) r').T then
        intRow G d (rdKappa G T b δ j (rdOrd G) r') x l z else 0) = 0 := fun l =>
      if_neg (show x ∉ (rdKappa G T b δ j (rdOrd G) r').T from hx)
    simp only [this, sum_const_zero, mul_zero]

/-- **`B̃_r` as a sum of chains**: `B̃_r = Σ_{σ} (εC_A)^{|σ|} K_{chain(σ)}`. -/
theorem rdn_lls_Bt_eq {α : ℝ} {d : ℕ} (r : List (Finset V)) (hr : r.length ≤ j) :
    rdB (rdM G T b δ j) (rdAt G T b α δ d j) r =
      ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length,
        ((rdM G T b δ j).ε * rdCA d) ^ σ.length • rdChainK G d (rdnLCh G T b δ j r σ) := by
  rw [rdB_eq_prod]
  have hfac : ∀ i ∈ List.range r.length,
      (1 : Matrix V V ℝ) + (rdM G T b δ j).ε • rdAt G T b α δ d j (r.drop (r.length - i)) =
        1 + ∑ l ∈ rdnLF δ j α i,
          ((rdM G T b δ j).ε * rdCA d) • rdIntRowT G d (rdnLKap G T b δ j r i) l := by
    intro i hi
    have hi' : i < r.length := List.mem_range.mp hi
    have hlen : (r.drop (r.length - i)).length = i := by rw [List.length_drop]; omega
    rw [rdn_lls_rdAt_eq _ (by omega), hlen, smul_smul, Finset.smul_sum]
    rfl
  rw [List.map_congr_left hfac, rdn_lls_expand]
  refine sum_congr rfl fun σ _ => ?_
  rw [rdn_lls_prod_smul]
  unfold rdChainK rdnLCh
  rw [List.map_map]
  rfl

end chains

/-! ## §3. The entry `(rdLL − rdLLp)(v,x)` bounded by a sum over matched chains -/

/-- Entry bound for `B (R_m R_lᵀ) Bᵀ` through nonnegative majorants. -/
theorem rdn_lls_entry_le {V : Type*} [Fintype V] (B Bt Rm Rl F₁ F₂ : Matrix V V ℝ)
    (hB : ∀ u w, |B u w| ≤ Bt u w) (hm : ∀ w z, |Rm w z| ≤ F₁ w z)
    (hl : ∀ w z, |Rl w z| ≤ F₂ w z) (v x : V) :
    |(B * (Rm * Rlᵀ) * Bᵀ) v x| ≤
      ∑ z, (∑ w, Bt v w * F₁ w z) * (∑ w, Bt x w * F₂ w z) := by
  have e : (B * (Rm * Rlᵀ) * Bᵀ) v x =
      ∑ w', ∑ w, ∑ z, B v w * (Rm w z * Rl w' z) * B x w' := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun w' _ => ?_
    rw [Matrix.transpose_apply, Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply, mul_sum, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [Matrix.transpose_apply]
  have e2 : ∑ z, (∑ w, Bt v w * F₁ w z) * (∑ w, Bt x w * F₂ w z) =
      ∑ w', ∑ w, ∑ z, Bt v w * (F₁ w z * F₂ w' z) * Bt x w' := by
    simp_rw [Finset.sum_mul_sum]
    calc ∑ z, ∑ w, ∑ w', Bt v w * F₁ w z * (Bt x w' * F₂ w' z)
        = ∑ w, ∑ z, ∑ w', Bt v w * F₁ w z * (Bt x w' * F₂ w' z) := Finset.sum_comm
      _ = ∑ w, ∑ w', ∑ z, Bt v w * F₁ w z * (Bt x w' * F₂ w' z) :=
          sum_congr rfl fun w _ => Finset.sum_comm
      _ = ∑ w', ∑ w, ∑ z, Bt v w * F₁ w z * (Bt x w' * F₂ w' z) := Finset.sum_comm
      _ = _ := sum_congr rfl fun w' _ => sum_congr rfl fun w _ => sum_congr rfl fun z _ => by ring
  rw [e, e2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w' _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have h1 := hB v w
  have h2 := hm w z
  have h3 := hl w' z
  have h4 := hB x w'
  have h20 : 0 ≤ F₁ w z := (abs_nonneg _).trans h2
  have h10 : 0 ≤ Bt v w := (abs_nonneg _).trans h1
  exact mul_le_mul (mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) h20)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h10) h4 (abs_nonneg _)
    (mul_nonneg h10 (mul_nonneg h20 ((abs_nonneg _).trans h3)))

/-- Moving the target sum inside a fourfold product expansion. -/
theorem rdn_lls_rearr {V ι κ : Type*} [Fintype V] (S : Finset ι) (R : Finset κ) (a : ι → ℝ)
    (U₁ U₂ : ι → κ → V → ℝ) (C : ℝ) :
    ∑ z, (C * ∑ σ ∈ S, ∑ m ∈ R, a σ * U₁ σ m z) * (C * ∑ σ ∈ S, ∑ m ∈ R, a σ * U₂ σ m z) =
      C ^ 2 * ∑ σ₁ ∈ S, ∑ m₁ ∈ R, ∑ σ₂ ∈ S, ∑ m₂ ∈ R,
        a σ₁ * a σ₂ * ∑ z, U₁ σ₁ m₁ z * U₂ σ₂ m₂ z := by
  have h1 : ∀ z, (C * ∑ σ ∈ S, ∑ m ∈ R, a σ * U₁ σ m z) * (C * ∑ σ ∈ S, ∑ m ∈ R, a σ * U₂ σ m z) =
      C ^ 2 * ∑ σ₁ ∈ S, ∑ m₁ ∈ R, ∑ σ₂ ∈ S, ∑ m₂ ∈ R,
        a σ₁ * a σ₂ * (U₁ σ₁ m₁ z * U₂ σ₂ m₂ z) := by
    intro z
    rw [show ∀ X Y : ℝ, (C * X) * (C * Y) = C ^ 2 * (X * Y) from fun X Y => by ring]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m₂ _ => ?_
    ring
  simp_rw [h1]
  rw [← mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m₁ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ₂ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun m₂ _ => ?_
  rw [mul_sum]

section terms

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (A M' : ℝ) (j : ℕ) (v x : V)

/-- The small-source main arm from `v`: prefix chain `σ` then a long main piece of length `m`
whose source row is small at its dyadic scale. -/
def rdnLU1 (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) (z : V) : ℝ :=
  ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) v w *
    (if cutL α δ (j + 1) r.length < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0)

/-- The long main arm from `x`: prefix chain `σ` then a long main piece of length `m`. -/
def rdnLU2 (r : List (Finset V)) (σ : List (ℕ × ℕ)) (m : ℕ) (z : V) : ℝ :=
  ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) x w *
    (if cutL α δ (j + 1) r.length < m then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0)

/-- The matched entry of one term. -/
def rdnLX (r : List (Finset V)) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) : ℝ :=
  ∑ z, rdnLU1 G T b α δ d A M' j v r σ₁ m₁ z * rdnLU2 G T b α δ d j x r σ₂ m₂ z

/-- The term sum of one record: `C_R² Σ (εC_A)^{|σ₁|+|σ₂|} X`. -/
def rdnLRec (r : List (Finset V)) : ℝ :=
  rdCR d ^ 2 * ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₁ ∈ range (Fintype.card V + 1),
    ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₂ ∈ range (Fintype.card V + 1),
      ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length * ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length *
        rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂

variable {G T b α δ d A M' j v x}

/-- **One record**: `|(B_r (R^l_r − R^{l,+}_r) R^{lᵀ}_r B_rᵀ)(v,x)| ≤ rdnLRec r`. -/
theorem rdn_lls_rec_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V)) (hr : r.length ≤ j) :
    |(rdBm G T b α δ j r * ((rdRl G T b α δ j r - rdRlp G T b α δ d A M' j r) *
        (rdRl G T b α δ j r)ᵀ) * (rdBm G T b α δ j r)ᵀ) v x| ≤
      rdnLRec G T b α δ d A M' j v x r := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  set Bt := rdB (rdM G T b δ j) (rdAt G T b α δ d j) r
  have hB : ∀ u w, |rdBm G T b α δ j r u w| ≤ Bt u w :=
    rdB_abs_le (rdM G T b δ j) hε _ _ (fun r' y w =>
      rd_abs_A_le_At hd hdeg hb hδ α j r' y w) r
  set F₁ : Matrix V V ℝ := fun w z => rdCR d * ∑ m ∈ range (Fintype.card V + 1),
    if cutL α δ (j + 1) r.length < m ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m) w then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0
  set F₂ : Matrix V V ℝ := fun w z => rdCR d * ∑ m ∈ range (Fintype.card V + 1),
    if cutL α δ (j + 1) r.length < m then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0
  have h1 := rdn_lls_entry_le _ Bt (rdRl G T b α δ j r - rdRlp G T b α δ d A M' j r)
    (rdRl G T b α δ j r) F₁ F₂ hB
    (fun w z => by rw [Matrix.sub_apply]; exact rdn_lls_Rm_le hd hdeg hb hδ α A M' j r (by omega) w z)
    (fun w z => rdn_lls_Rl_le hd hdeg hb hδ α j r (by omega) w z) v x
  refine h1.trans (le_of_eq ?_)
  have hBt := rdn_lls_Bt_eq (G := G) (T := T) (b := b) (δ := δ) (α := α) (d := d) r hr
  set c := (rdM G T b δ j).ε * rdCA d
  set S := rdnLSel (rdnLF δ j α) r.length
  have hexp : ∀ (y : V) (Q : ℕ → V → Prop) [∀ m w, Decidable (Q m w)] (z : V),
      ∑ w, Bt y w * (rdCR d * ∑ m ∈ range (Fintype.card V + 1),
        if Q m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) =
      rdCR d * ∑ σ ∈ S, ∑ m ∈ range (Fintype.card V + 1), c ^ σ.length *
        ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) y w *
          (if Q m w then rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0) := by
    intro y Q _ z
    have hBy : ∀ w, Bt y w = ∑ σ ∈ S, c ^ σ.length * rdChainK G d (rdnLCh G T b δ j r σ) y w := by
      intro w
      change rdB (rdM G T b δ j) (rdAt G T b α δ d j) r y w = _
      rw [hBt, Matrix.sum_apply]
      rfl
    simp_rw [hBy, sum_mul, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    refine sum_congr rfl fun w _ => ?_
    ring
  simp_rw [F₁, F₂, hexp]
  rw [rdn_lls_rearr]
  unfold rdnLRec rdnLX rdnLU1 rdnLU2
  rfl

/-- **The entry of `rdLL − rdLLp`** is bounded by the record-weighted term sums. -/
theorem rdn_lls_E_le (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) :
    |rdLL G T b α δ j v x - rdLLp G T b α δ d A M' j v x| ≤
      ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ((rdM G T b δ j).ε * rdnLRec G T b α δ d A M' j v x r) := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  unfold rdLL rdLLp
  rw [← rd_sum_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
  have hk' : r.length ≤ j := by rw [hlen]; exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [abs_mul, abs_of_nonneg (SCClock.ClockData.recordProb_nonneg hM r)]
  refine mul_le_mul_of_nonneg_left ?_ (SCClock.ClockData.recordProb_nonneg hM r)
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hε, ← Matrix.sub_mul]
  exact mul_le_mul_of_nonneg_left (rdn_lls_rec_le hd hdeg hb hδ r hk') hε

end terms

/-! ## §4. Per-term bounds: rows (Cauchy–Schwarz with (C11) and `intW_sq_le`) and chains -/

section greenRow

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `Σ_y G_l(x,y) ≤ (d+1)/d` (copied from the round-1 node `c8`, `NP.c8_sum_greenLen_le`,
`scclkrowsN_c8.lean`; node files do not import each other). -/
theorem rdn_lls_sum_greenLen_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, Walks.greenLen G d l x y ≤ ((d : ℝ) + 1) / d := by
  set f : ℕ → ℝ := fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0 with hf
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ y, Walks.greenLen G d l x y = ∑ c ∈ Walks.pl G x y, f (c.length - 1) := by
    intro y
    unfold Walks.greenLen
    rw [Finset.sum_filter]
    exact Walks.sum_path_eq_sum_live G f x y
  have h2 : ∑ y, ∑ c ∈ Walks.pl G x y, f (c.length - 1) =
      ∑ c ∈ Walks.liveSet G x, f (c.length - 1) := by
    rw [← Walks.sum_pl_to_live (G := G) (fun c => f (c.length - 1)) x]
    exact Finset.sum_congr rfl fun y _ => Walks.sum_pl_symm (G := G) (fun n => f (n - 1)) x y
  have h3 : ∀ c ∈ Walks.liveSet G x, f (c.length - 1) ≤
      ((d : ℝ) + 1) / d * (if c.length = l + 1 then Walks.liveWt d c else 0) := by
    intro c hc
    have hne := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hc)
    have hpos : 1 ≤ c.length := List.length_pos_iff.2 hne
    by_cases hj : c.length = l + 1
    · have hlj : c.length - 1 = l := by omega
      rw [if_pos hj, hf]
      simp only
      rw [if_pos hlj, hlj]
      unfold Walks.liveWt
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hdpos, one_mul]
        linarith
      · rw [if_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        have hk : c.length - 2 = k := by omega
        rw [hk]
        refine le_of_eq ?_
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
        rw [pow_succ]
        field_simp
    · have hlj : ¬ c.length - 1 = l := by omega
      rw [if_neg hj, mul_zero, hf]
      simp only
      rw [if_neg hlj]
  calc ∑ y, Walks.greenLen G d l x y = ∑ c ∈ Walks.liveSet G x, f (c.length - 1) := by
        rw [← h2]; exact Finset.sum_congr rfl fun y _ => h1 y
    _ ≤ ∑ c ∈ Walks.liveSet G x,
          ((d : ℝ) + 1) / d * (if c.length = l + 1 then Walks.liveWt d c else 0) :=
        Finset.sum_le_sum h3
    _ = ((d : ℝ) + 1) / d * Walks.survLen G d x (l + 1) := by
        rw [← Finset.mul_sum, Walks.survLen, Finset.sum_filter]
    _ ≤ ((d : ℝ) + 1) / d * 1 :=
        mul_le_mul_of_nonneg_left (Walks.survLen_le_one hd hdeg x (l + 1)) (by positivity)
    _ = ((d : ℝ) + 1) / d := mul_one _

theorem rdn_lls_sum_greenLen_le_two (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ)
    (x : V) : ∑ y, Walks.greenLen G d l x y ≤ 2 := by
  refine (rdn_lls_sum_greenLen_le G d hd hdeg l x).trans ?_
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ hdpos]; linarith

theorem rdn_lls_greenLen_le_two (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ)
    (x y : V) : Walks.greenLen G d l x y ≤ 2 :=
  (single_le_sum (f := fun y => Walks.greenLen G d l x y)
    (fun y _ => sum_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _)
    (mem_univ y)).trans (rdn_lls_sum_greenLen_le_two G d hd hdeg l x)

end greenRow

section pieces

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- A piece configuration valid at every vertex of its set. -/
def RdnLGood (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (κ : DescCfg V) : Prop :=
  (∀ v, 0 ≤ κ.b v ∧ κ.b v ≤ lamc d) ∧ 0 ≤ κ.τ ∧ SCGen.IsSlotOrder G κ.ord

theorem rdn_lls_good_valid {κ : DescCfg V} (h : RdnLGood G d κ) {y : V} (hy : y ∈ κ.T) :
    κ.Valid G d y := ⟨hy, h.1, h.2.1, h.2.2⟩

theorem rdn_lls_piece_nonneg {κ : DescCfg V} (h : RdnLGood G d κ) (l : ℕ) (y z : V) :
    0 ≤ rdIntRowT G d κ l y z :=
  rdn_lls_rdIntRowT_nonneg (fun v => (h.1 v).1) κ rfl l y z

theorem rdn_lls_exp_le_one {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (l : ℝ) (hl : 0 ≤ l) :
    Real.exp (-(c * min t 1 * l)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (mul_nonneg hc (le_min ht zero_le_one)) hl

variable {cI CI : ℝ}

/-- **Row sums of a piece**: `Σ_z IW_l(y,z) ≤ √(2 C_I)` (`intW_sq_le` with `f = 1`). -/
theorem rdn_lls_piece_rowsum (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hcI : 0 < cI)
    (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} (hκ : RdnLGood G d κ) (l : ℕ) (y : V) :
    ∑ z, rdIntRowT G d κ l y z ≤ Real.sqrt (2 * CI) := by
  unfold rdIntRowT
  by_cases hy : y ∈ κ.T
  · simp only [if_pos hy]
    have h0 : 0 ≤ ∑ z, intRow G d κ y l z := sum_nonneg fun z _ =>
      rd_intRow_nonneg (fun v => (hκ.1 v).1) κ rfl y l z
    have h1 := hI κ y (rdn_lls_good_valid hκ hy) l (fun _ => 1)
    simp only [mul_one, one_pow] at h1
    have he := rdn_lls_exp_le_one hcI.le hκ.2.1 (l : ℝ) (Nat.cast_nonneg l)
    have hg := rdn_lls_sum_greenLen_le_two G d hd hdeg l y
    have hg0 : 0 ≤ ∑ z, Walks.greenLen G d l y z :=
      sum_nonneg fun z _ => sum_nonneg fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
    have h2 : (∑ z, intRow G d κ y l z) ^ 2 ≤ 2 * CI := by
      calc _ ≤ _ := h1
        _ ≤ CI * 1 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left he hCI) hg hg0 (by positivity)
        _ = 2 * CI := by ring
    calc ∑ z, intRow G d κ y l z = Real.sqrt ((∑ z, intRow G d κ y l z) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (2 * CI) := Real.sqrt_le_sqrt h2
  · simp only [if_neg hy, sum_const_zero]
    exact Real.sqrt_nonneg _

/-- **Squared rows of a piece**: `Σ_z IW_m(w,z)² ≤ 2 C_I e^{-c_I min(τ,1) m}`. -/
theorem rdn_lls_piece_sq (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {κ : DescCfg V} (hκ : RdnLGood G d κ) (m : ℕ) (w : V) :
    ∑ z, rdIntRowT G d κ m w z ^ 2 ≤ 2 * CI * Real.exp (-(cI * min κ.τ 1 * m)) := by
  have hE0 : 0 ≤ 2 * CI * Real.exp (-(cI * min κ.τ 1 * m)) := by positivity
  unfold rdIntRowT
  by_cases hw : w ∈ κ.T
  · simp only [if_pos hw]
    set u : V → ℝ := fun z => intRow G d κ w m z
    set S := ∑ z, u z ^ 2
    have hS0 : 0 ≤ S := sum_nonneg fun z _ => sq_nonneg _
    have h1 := hI κ w (rdn_lls_good_valid hκ hw) m u
    have hSS : ∑ z, intRow G d κ w m z * u z = S := sum_congr rfl fun z _ => (sq (u z)).symm
    rw [hSS] at h1
    have hg : ∑ z, Walks.greenLen G d m w z * u z ^ 2 ≤ 2 * S := by
      rw [mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (rdn_lls_greenLen_le_two G d hd hdeg m w z) (sq_nonneg _)
    have h2 : S ^ 2 ≤ (2 * CI * Real.exp (-(cI * min κ.τ 1 * m))) * S := by
      calc S ^ 2 ≤ _ := h1
        _ ≤ CI * Real.exp (-(cI * min κ.τ 1 * m)) * (2 * S) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by ring
    change S ≤ _
    rcases hS0.eq_or_lt with h | h
    · rw [← h]; exact hE0
    · nlinarith
  · simp only [if_neg hw]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    exact hE0

/-- A fixed-length row is part of its dyadic block: `Σ_z IW_m(w,z)² ≤ blockInt(κ,w,⌊log₂ m⌋)`. -/
theorem rdn_lls_piece_block (hb : ∀ v, 0 ≤ (κ : DescCfg V).b v) {m : ℕ} (hm : 1 ≤ m) (w : V) :
    ∑ z, rdIntRowT G d κ m w z ^ 2 ≤ blockInt G d κ w (Nat.log 2 m) := by
  unfold blockInt rdIntRowT
  have hW0 : ∀ Γ, 0 ≤ intW G d (bDisc κ.b κ.τ) Γ := fun Γ =>
    rd_intW_nonneg d (fun v => mul_nonneg (hb v) (Real.exp_pos _).le) Γ
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · unfold intRow
    have h0 : 0 ≤ (((SCGen.opaths κ.ord κ.T w z).filter (fun Γ => Γ.length = m)).map
        (intW G d (bDisc κ.b κ.τ))).sum :=
      List.sum_nonneg fun y hy => by
        rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact hW0 Γ
    refine pow_le_pow_left₀ h0 ?_ 2
    refine rdn_lls_filter_mono _ hW0 _ _ (fun Γ hΓ => ?_) _
    rw [hΓ]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _

end pieces

section chainsBd

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem rdn_lls_chainK_cons (q : DescCfg V × ℕ) (L : List (DescCfg V × ℕ)) :
    rdChainK G d (q :: L) = rdIntRowT G d q.1 q.2 * rdChainK G d L := by
  unfold rdChainK; rw [List.map_cons, List.prod_cons]

theorem rdn_lls_chainK_append_single (L : List (DescCfg V × ℕ)) (q : DescCfg V × ℕ) :
    rdChainK G d (L ++ [q]) = rdChainK G d L * rdIntRowT G d q.1 q.2 := by
  unfold rdChainK; rw [List.map_append, List.prod_append]; simp

theorem rdn_lls_chain_nonneg :
    ∀ L : List (DescCfg V × ℕ), (∀ q ∈ L, RdnLGood G d q.1) → ∀ y z, 0 ≤ rdChainK G d L y z
  | [], _, y, z => by
    unfold rdChainK; simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | q :: L, h, y, z => by
    rw [rdn_lls_chainK_cons, Matrix.mul_apply]
    exact sum_nonneg fun u _ => mul_nonneg (rdn_lls_piece_nonneg (h q List.mem_cons_self) _ _ _)
      (rdn_lls_chain_nonneg L (fun q' hq' => h q' (List.mem_cons_of_mem q hq')) u z)

theorem rdn_lls_chain_rowsum {R : ℝ} (hR0 : 0 ≤ R) :
    ∀ L : List (DescCfg V × ℕ), (∀ q ∈ L, RdnLGood G d q.1) →
      (∀ q ∈ L, ∀ y, ∑ z, rdIntRowT G d q.1 q.2 y z ≤ R) →
      ∀ y, ∑ z, rdChainK G d L y z ≤ R ^ L.length
  | [], _, _, y => by
    unfold rdChainK
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, sum_ite_eq, mem_univ, if_true,
      List.length_nil, pow_zero, le_refl]
  | q :: L, hg, hR, y => by
    simp_rw [rdn_lls_chainK_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    have ih := rdn_lls_chain_rowsum hR0 L (fun q' hq' => hg q' (List.mem_cons_of_mem q hq'))
      (fun q' hq' => hR q' (List.mem_cons_of_mem q hq'))
    calc ∑ u, ∑ z, rdIntRowT G d q.1 q.2 y u * rdChainK G d L u z
        = ∑ u, rdIntRowT G d q.1 q.2 y u * ∑ z, rdChainK G d L u z :=
          sum_congr rfl fun u _ => (mul_sum _ _ _).symm
      _ ≤ ∑ u, rdIntRowT G d q.1 q.2 y u * R ^ L.length :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u)
            (rdn_lls_piece_nonneg (hg q List.mem_cons_self) _ _ _)
      _ = (∑ u, rdIntRowT G d q.1 q.2 y u) * R ^ L.length := (sum_mul _ _ _).symm
      _ ≤ R * R ^ L.length := mul_le_mul_of_nonneg_right (hR q List.mem_cons_self y)
          (pow_nonneg hR0 _)
      _ = R ^ (q :: L).length := by rw [List.length_cons, pow_succ']

end chainsBd

theorem rdn_lls_one_le_prod {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) :
    ∀ σ : List ι, 1 ≤ (σ.map f).prod
  | [] => by simp
  | a :: σ => by
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a) (rdn_lls_one_le_prod f hf σ)

/-- `Y ≤ K g^{1/p}` from `Y^p ≤ K g`, `K ≥ 1`, `p ≥ 1`. -/
theorem rdn_lls_rpow_aux {Y K g p : ℝ} (hY : 0 ≤ Y) (hK : 1 ≤ K) (hg : 0 ≤ g) (hp : 1 ≤ p)
    (h : Y ^ p ≤ K * g) : Y ≤ K * g ^ p⁻¹ := by
  have hp0 : p ≠ 0 := by linarith
  have hK0 : 0 ≤ K := by linarith
  calc Y = (Y ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv hY hp0).symm
    _ ≤ (K * g) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hY _) h (inv_nonneg.mpr (by linarith))
    _ = K ^ p⁻¹ * g ^ p⁻¹ := Real.mul_rpow hK0 hg
    _ ≤ K ^ (1 : ℝ) * g ^ p⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hg _)
        exact Real.rpow_le_rpow_of_exponent_le hK (inv_le_one_of_one_le₀ hp)
    _ = K * g ^ p⁻¹ := by rw [Real.rpow_one]

/-- Cauchy–Schwarz arm bound: `‖Σ_w K(y,w) g(w,·)‖₂ ≤ (Σ_w K(y,w)) · max_w ‖g(w,·)‖₂`. -/
theorem rdn_lls_arm_le {V : Type*} [Fintype V] (K : Matrix V V ℝ) (y : V)
    (hK0 : ∀ w, 0 ≤ K y w) {R μ : ℝ} (hR : ∑ w, K y w ≤ R) (hμ : 0 ≤ μ) (g : V → V → ℝ)
    (hg : ∀ w, K y w ≠ 0 → Real.sqrt (∑ z, g w z ^ 2) ≤ μ) :
    Real.sqrt (∑ z, (∑ w, K y w * g w z) ^ 2) ≤ R * μ := by
  have hR0 : 0 ≤ R := (sum_nonneg fun w _ => hK0 w).trans hR
  have h1 := rd_minkowski (univ : Finset V) (fun w z => K y w * g w z)
  have h2 : ∀ w, Real.sqrt (∑ z, (K y w * g w z) ^ 2) ≤ K y w * μ := by
    intro w
    have e : ∑ z, (K y w * g w z) ^ 2 = K y w ^ 2 * ∑ z, g w z ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hK0 w)]
    by_cases hw : K y w = 0
    · rw [hw, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hg w hw) (hK0 w)
  have h3 : ∑ w, Real.sqrt (∑ z, (K y w * g w z) ^ 2) ≤ R * μ := by
    calc _ ≤ ∑ w, K y w * μ := sum_le_sum fun w _ => h2 w
      _ = (∑ w, K y w) * μ := (sum_mul _ _ _).symm
      _ ≤ R * μ := mul_le_mul_of_nonneg_right hR hμ
  have h4 : ∑ z, (∑ w, K y w * g w z) ^ 2 ≤ (R * μ) ^ 2 :=
    h1.trans (pow_le_pow_left₀ (sum_nonneg fun w _ => Real.sqrt_nonneg _) h3 2)
  calc Real.sqrt (∑ z, (∑ w, K y w * g w z) ^ 2) ≤ Real.sqrt ((R * μ) ^ 2) := Real.sqrt_le_sqrt h4
    _ = R * μ := Real.sqrt_sq (mul_nonneg hR0 hμ)

section termBd

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d : ℕ} {A M' : ℝ} {j : ℕ} {v x : V}

theorem rdn_lls_kappa_good (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ)
    (r : List (Finset V)) : RdnLGood G d (rdKappa G T b δ j (rdOrd G) r) :=
  ⟨hb, rd_gridT_nonneg hδ j _, rdOrd_isSlotOrder G⟩

theorem rdn_lls_ch_good (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V))
    (σ : List (ℕ × ℕ)) : ∀ q ∈ rdnLCh G T b δ j r σ, RdnLGood G d q.1 := by
  intro q hq
  unfold rdnLCh at hq
  obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
  exact rdn_lls_kappa_good hb hδ _

theorem rdn_lls_kappa_sub (r : List (Finset V)) : (rdKappa G T b δ j (rdOrd G) r).T ⊆ T :=
  fun _ hy => (SCClock.ClockData.mem_avail.mp hy).1

variable {cI CI : ℝ}

/-- **(T2) The row bound of a term** (Cauchy–Schwarz over the common endpoint, Minkowski over the
source of each main piece, (C11) on the small source row, `intW_sq_le` on the other main piece,
row sums of the prefix chains). -/
theorem rdn_lls_X_row (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c CJ J : ℝ} (hCJ : 0 ≤ CJ)
    (hblk : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ, ¬ IsLargeRow G d A M' k x →
      blockInt G d κ x k ≤ CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)))
    (r : List (Finset V)) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ)
    (hm₁ : cutL α δ (j + 1) r.length < m₁) :
    rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ ≤
      (Real.sqrt (2 * CI) ^ σ₁.length *
        Real.sqrt (CJ * Real.exp (-(c * min (rdKappa G T b δ j (rdOrd G) r).τ 1 *
          2 ^ Nat.log 2 m₁)) * ((2 : ℝ) ^ Nat.log 2 m₁) ^ (-(2 * J)))) *
      (Real.sqrt (2 * CI) ^ σ₂.length *
        Real.sqrt (2 * CI * Real.exp (-(cI * min (rdKappa G T b δ j (rdOrd G) r).τ 1 * m₂)))) := by
  set κ := rdKappa G T b δ j (rdOrd G) r with hκdef
  have hκ : RdnLGood G d κ := rdn_lls_kappa_good hb hδ r
  have hgood := rdn_lls_ch_good (G := G) (T := T) (b := b) (j := j) hb hδ r
  have hCr : 0 ≤ Real.sqrt (2 * CI) := Real.sqrt_nonneg _
  have hrow : ∀ σ y, ∑ w, rdChainK G d (rdnLCh G T b δ j r σ) y w ≤
      Real.sqrt (2 * CI) ^ σ.length := by
    intro σ y
    have := rdn_lls_chain_rowsum hCr (rdnLCh G T b δ j r σ) (hgood σ)
      (fun q hq y => rdn_lls_piece_rowsum hd hdeg hcI hCI hI (hgood σ q hq) q.2 y) y
    unfold rdnLCh at this ⊢
    rwa [List.length_map] at this
  have hK0 : ∀ σ y w, 0 ≤ rdChainK G d (rdnLCh G T b δ j r σ) y w := fun σ y w =>
    rdn_lls_chain_nonneg _ (hgood σ) y w
  unfold rdnLX
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
    (mul_nonneg (pow_nonneg hCr _) (Real.sqrt_nonneg _)))
  · unfold rdnLU1
    refine rdn_lls_arm_le _ v (hK0 σ₁ v) (hrow σ₁ v) (Real.sqrt_nonneg _) _ (fun w _ => ?_)
    by_cases hQ : cutL α δ (j + 1) r.length < m₁ ∧ ¬ IsLargeRow G d A M' (Nat.log 2 m₁) w
    · simp only [if_pos hQ]
      by_cases hw : w ∈ κ.T
      · refine Real.sqrt_le_sqrt ((rdn_lls_piece_block (fun v => (hb v).1) (by omega) w).trans ?_)
        exact hblk κ w (rdn_lls_good_valid hκ hw) _ hQ.2
      · have h0 : ∀ z, rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m₁ w z = 0 := fun z => by
          unfold rdIntRowT; rw [if_neg hw]
        simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
          Real.sqrt_zero]
        exact Real.sqrt_nonneg _
    · simp only [if_neg hQ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero, Real.sqrt_zero]
      exact Real.sqrt_nonneg _
  · unfold rdnLU2
    refine rdn_lls_arm_le _ x (hK0 σ₂ x) (hrow σ₂ x) (Real.sqrt_nonneg _) _ (fun w _ => ?_)
    by_cases hQ : cutL α δ (j + 1) r.length < m₂
    · simp only [if_pos hQ]
      exact Real.sqrt_le_sqrt (rdn_lls_piece_sq hd hdeg hCI hI hκ m₂ w)
    · simp only [if_neg hQ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero, Real.sqrt_zero]
      exact Real.sqrt_nonneg _

/-- The term vanishes unless both main pieces are long. -/
theorem rdn_lls_X_zero (r : List (Finset V)) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ))
    (m₂ : ℕ) (h : ¬ (cutL α δ (j + 1) r.length < m₁ ∧ cutL α δ (j + 1) r.length < m₂)) :
    rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ = 0 := by
  unfold rdnLX rdnLU1 rdnLU2
  refine sum_eq_zero fun z _ => ?_
  by_cases h1 : cutL α δ (j + 1) r.length < m₁
  · have h2 : ¬ cutL α δ (j + 1) r.length < m₂ := fun h2 => h ⟨h1, h2⟩
    simp only [if_neg h2, mul_zero, sum_const_zero]
  · simp only [h1, false_and, if_false, mul_zero, sum_const_zero, zero_mul]

theorem rdn_lls_X_nonneg (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) (r : List (Finset V))
    (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) :
    0 ≤ rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ := by
  have hκ := rdn_lls_kappa_good (G := G) (T := T) (j := j) hb hδ r
  have hgood := rdn_lls_ch_good (G := G) (T := T) (b := b) (j := j) hb hδ r
  unfold rdnLX rdnLU1 rdnLU2
  refine sum_nonneg fun z _ => mul_nonneg (sum_nonneg fun w _ => mul_nonneg
    (rdn_lls_chain_nonneg _ (hgood σ₁) v w) ?_) (sum_nonneg fun w _ => mul_nonneg
    (rdn_lls_chain_nonneg _ (hgood σ₂) x w) ?_)
  · split_ifs
    · exact rdn_lls_piece_nonneg hκ _ _ _
    · exact le_rfl
  · split_ifs
    · exact rdn_lls_piece_nonneg hκ _ _ _
    · exact le_rfl

/-- **(T1) The chain bound of a term** (`RdChainStmt`, Hölder–splice; the small-row filter is
dropped, a nonnegative majorant). -/
theorem rdn_lls_X_chain (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) {p Cch : ℝ}
    (hp : 1 < p) (hCch : 0 ≤ Cch)
    (hch : ∀ (L₁ L₂ : List (DescCfg V × ℕ)), (∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q) → ∀ v x : V,
      (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
        Cch ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          SCGreen.greenLe (restr G T) d ((L₁ ++ L₂).map Prod.snd).sum v x)
    (r : List (Finset V)) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) :
    rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ ≤
      max Cch 1 ^ (σ₁.length + σ₂.length + 3) *
        ((σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2)) *
        SCGreen.greenLe (restr G T) d
          ((σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂) v x ^ p⁻¹ := by
  set κ := rdKappa G T b δ j (rdOrd G) r with hκdef
  have hκ : RdnLGood G d κ := rdn_lls_kappa_good hb hδ r
  have hgood := rdn_lls_ch_good (G := G) (T := T) (b := b) (j := j) hb hδ r
  have hgl0 := rd_greenLe_nonneg (restr G T) d
    ((σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂) v x
  have hP1 : ∀ σ : List (ℕ × ℕ), 1 ≤ (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod := by
    intro σ
    refine rdn_lls_one_le_prod _ (fun q => ?_) σ
    have : (1 : ℝ) ≤ (q.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) q.2; linarith
    nlinarith
  have hRHS0 : 0 ≤ max Cch 1 ^ (σ₁.length + σ₂.length + 3) *
        ((σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2)) *
        SCGreen.greenLe (restr G T) d
          ((σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂) v x ^ p⁻¹ := by
    have := hP1 σ₁; have := hP1 σ₂
    have : (0 : ℝ) ≤ max Cch 1 := le_trans zero_le_one (le_max_right _ _)
    positivity
  by_cases hm : cutL α δ (j + 1) r.length < m₁ ∧ cutL α δ (j + 1) r.length < m₂
  swap
  · rw [rdn_lls_X_zero r σ₁ m₁ σ₂ m₂ hm]; exact hRHS0
  set L₁ := rdnLCh G T b δ j r σ₁ ++ [(κ, m₁)]
  set L₂ := rdnLCh G T b δ j r σ₂ ++ [(κ, m₂)]
  -- step 1: drop the small-row filter
  have hX : rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ ≤
      ∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z := by
    unfold rdnLX rdnLU1 rdnLU2
    refine sum_le_sum fun z _ => ?_
    rw [rdn_lls_chainK_append_single, rdn_lls_chainK_append_single, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [if_pos hm.2]
    refine mul_le_mul_of_nonneg_right (sum_le_sum fun w _ => ?_)
      (sum_nonneg fun w _ => mul_nonneg (rdn_lls_chain_nonneg _ (hgood σ₂) x w)
        (rdn_lls_piece_nonneg hκ _ _ _))
    refine mul_le_mul_of_nonneg_left ?_ (rdn_lls_chain_nonneg _ (hgood σ₁) v w)
    split_ifs
    · exact le_rfl
    · exact rdn_lls_piece_nonneg hκ _ _ _
  -- step 2: the chain bound
  have hok : ∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q := by
    intro q hq
    have hq' : RdnLGood G d q.1 ∧ q.1.T ⊆ T := by
      simp only [L₁, L₂, List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | rfl) | (hq | rfl)
      · refine ⟨hgood σ₁ q hq, ?_⟩
        unfold rdnLCh at hq; obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
        exact rdn_lls_kappa_sub _
      · exact ⟨hκ, rdn_lls_kappa_sub r⟩
      · refine ⟨hgood σ₂ q hq, ?_⟩
        unfold rdnLCh at hq; obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
        exact rdn_lls_kappa_sub _
      · exact ⟨hκ, rdn_lls_kappa_sub r⟩
    exact ⟨hq'.2, hq'.1.1, hq'.1.2.1, hq'.1.2.2⟩
  have hc := hch L₁ L₂ hok v x
  have hlen : (L₁ ++ L₂).length + 1 = σ₁.length + σ₂.length + 3 := by
    simp only [L₁, L₂, rdnLCh, List.length_append, List.length_map, List.length_singleton]; ring
  have hprod : ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod =
      (σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
        (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2) := by
    simp only [L₁, L₂, rdnLCh, List.map_append, List.prod_append, List.map_map, List.map_singleton,
      List.prod_singleton]
    have e : ∀ σ : List (ℕ × ℕ), (σ.map ((fun q : DescCfg V × ℕ => ((q.2 : ℝ) + 1) ^ 2) ∘
        (fun q : ℕ × ℕ => (rdnLKap G T b δ j r q.1, q.2)))).prod =
        (σ.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod := fun σ => rfl
    rw [e, e]; ring
  have hsum : ((L₁ ++ L₂).map Prod.snd).sum =
      (σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂ := by
    simp only [L₁, L₂, rdnLCh, List.map_append, List.sum_append, List.map_map, List.map_singleton,
      List.sum_singleton]
    have e : ∀ σ : List (ℕ × ℕ), (σ.map (Prod.snd ∘
        (fun q : ℕ × ℕ => (rdnLKap G T b δ j r q.1, q.2)))).sum = (σ.map Prod.snd).sum :=
      fun σ => rfl
    rw [e, e]; ring
  rw [hlen, hprod, hsum] at hc
  have hY0 : 0 ≤ ∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z := by
    have hg1 : ∀ q ∈ L₁, RdnLGood G d q.1 := fun q hq => by
      simp only [L₁, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hgood σ₁ q hq
      · exact hκ
    have hg2 : ∀ q ∈ L₂, RdnLGood G d q.1 := fun q hq => by
      simp only [L₂, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hgood σ₂ q hq
      · exact hκ
    exact sum_nonneg fun z _ => mul_nonneg (rdn_lls_chain_nonneg _ hg1 v z)
      (rdn_lls_chain_nonneg _ hg2 x z)
  have hCmax : Cch ^ (σ₁.length + σ₂.length + 3) ≤ max Cch 1 ^ (σ₁.length + σ₂.length + 3) :=
    pow_le_pow_left₀ hCch (le_max_left _ _) _
  have hK1 : 1 ≤ max Cch 1 ^ (σ₁.length + σ₂.length + 3) *
        ((σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2)) := by
    have h1 := hP1 σ₁; have h2 := hP1 σ₂
    have h3 : 1 ≤ max Cch 1 ^ (σ₁.length + σ₂.length + 3) := one_le_pow₀ (le_max_right _ _)
    have h4 : (1 : ℝ) ≤ ((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2 := by
      have a1 : (1 : ℝ) ≤ (m₁ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m₁; linarith
      have a2 : (1 : ℝ) ≤ (m₂ : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m₂; linarith
      have := one_le_pow₀ (n := 2) a1; have := one_le_pow₀ (n := 2) a2; nlinarith
    have h5 : 1 ≤ (σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
        (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2) := by
      have := one_le_mul_of_one_le_of_one_le h1 h2
      exact one_le_mul_of_one_le_of_one_le this h4
    exact one_le_mul_of_one_le_of_one_le h3 h5
  have hc' : (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
      (max Cch 1 ^ (σ₁.length + σ₂.length + 3) *
        ((σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2))) *
        SCGreen.greenLe (restr G T) d
          ((σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂) v x := by
    have h1 := hP1 σ₁; have h2 := hP1 σ₂
    have h0 : 0 ≤ (σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
        (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2) := by
      have : (0 : ℝ) ≤ (σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod := by linarith
      have : (0 : ℝ) ≤ (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod := by linarith
      positivity
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax h0) hgl0)
  exact hX.trans (rdn_lls_rpow_aux hY0 hK1 hgl0 hp.le hc')

end termBd

/-! ## §5. Analysis: the prefix series ((C16)), moments, grid times, and the two-case decay -/

theorem rdn_lls_prod_le_exp (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∀ k, ((List.range k).map (fun i => 1 + a i)).prod ≤ Real.exp (∑ i ∈ range k, a i)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, sum_range_succ, Real.exp_add]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h0 : 0 ≤ ((List.range k).map (fun i => 1 + a i)).prod :=
      List.prod_nonneg fun y hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; linarith [ha i]
    have h1 := rdn_lls_prod_le_exp a ha k
    have h2 : 1 + a k ≤ Real.exp (a k) := by linarith [Real.add_one_le_exp (a k)]
    exact mul_le_mul h1 h2 (by linarith [ha k]) (Real.exp_pos _).le

theorem rdn_lls_gridT_eq {δ : ℝ} (j k : ℕ) :
    SCClock.gridT (epsJ δ (j + 1)) k = (k : ℝ) * δ / ((j : ℝ) + 1) := by
  unfold SCClock.gridT epsJ
  rw [sub_sub_cancel, Real.log_exp]
  push_cast
  ring

/-- The cut value bound `cutL_i ≤ t_{i+1}^{-α}`. -/
theorem rdn_lls_cutL_le {α δ : ℝ} (hδ : 0 ≤ δ) (j i : ℕ) :
    (cutL α δ (j + 1) i : ℝ) ≤ (((i : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) ^ (-α) := by
  unfold cutL
  exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)

/-- A long length exceeds `t_{i+1}^{-α}`. -/
theorem rdn_lls_lt_of_cutL_lt {α δ : ℝ} (j i m : ℕ) (h : cutL α δ (j + 1) i < m) :
    (((i : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) ^ (-α) < m := by
  unfold cutL at h
  have := Nat.lt_floor_add_one ((((i : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) ^ (-α))
  have h' : (⌊(((i : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) ^ (-α)⌋₊ : ℝ) + 1 ≤ m := by
    exact_mod_cast h
  linarith

/-- **The prefix series** (clocks.md (C16), discrete): for `α(D+1) ≤ 1/2`,
`Σ_σ ∏_{(i,l)∈σ} ε K (l+2)^D = ∏_{i<k}(1 + ε K Σ_{l ≤ cutL_i}(l+2)^D) ≤ exp(2·3^{D+1}K)`. -/
theorem rdn_lls_prefix_le {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {D : ℕ}
    (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) {K : ℝ} (hK : 0 ≤ K) (j k : ℕ) (hk : k ≤ j + 1) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      (σ.map (fun q => epsJ δ (j + 1) * (K * ((q.2 : ℝ) + 2) ^ D))).prod ≤
        Real.exp (2 * 3 ^ (D + 1) * K) := by
  set ε := epsJ δ (j + 1) with hεdef
  have hε0 : 0 < ε := rd_eps_pos hδ0 j
  have hεf := rd_eps_facts hδ0.le j
  have hεle : ε ≤ δ / ((j : ℝ) + 1) := hεf.2.2.1
  have hexp := rdn_lls_expand (R := ℝ) (rdnLF δ j α)
    (fun _ l => ε * (K * ((l : ℝ) + 2) ^ D)) k
  rw [← hexp]
  set a : ℝ := α * ((D : ℝ) + 1) with ha_def
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by linarith
  have hterm : ∀ i ∈ range k, ∑ l ∈ rdnLF δ j α i, ε * (K * ((l : ℝ) + 2) ^ D) ≤
      K * 3 ^ (D + 1) * (ε * (((i : ℝ) + 1) * ε) ^ (-a)) := by
    intro i hi
    have hik : i < k := mem_range.mp hi
    set sI : ℝ := ((i : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) with hsI
    have hsI0 : 0 < sI := by positivity
    have hsI1 : sI ≤ 1 := by
      rw [hsI, div_le_one (by positivity)]
      have : ((i : ℝ) + 1) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega : i + 1 ≤ j + 1)
      nlinarith
    set u : ℝ := sI ^ (-α) with hu
    have hu1 : 1 ≤ u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hsI0 hsI1 (by linarith)
    have hcut : (cutL α δ (j + 1) i : ℝ) ≤ u := rdn_lls_cutL_le hδ0.le j i
    have hl : ∀ l ∈ rdnLF δ j α i, ((l : ℝ) + 2) ^ D ≤ (3 * u) ^ D := by
      intro l hl
      have hl' : (l : ℝ) ≤ cutL α δ (j + 1) i := by
        exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)
      exact pow_le_pow_left₀ (by positivity) (by linarith) D
    have hcard : ((rdnLF δ j α i).card : ℝ) ≤ 3 * u := by
      unfold rdnLF; rw [card_range]; push_cast; linarith
    calc ∑ l ∈ rdnLF δ j α i, ε * (K * ((l : ℝ) + 2) ^ D)
        ≤ ∑ l ∈ rdnLF δ j α i, ε * (K * (3 * u) ^ D) :=
          sum_le_sum fun l hl' => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hl l hl') hK) hε0.le
      _ = ((rdnLF δ j α i).card : ℝ) * (ε * (K * (3 * u) ^ D)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (3 * u) * (ε * (K * (3 * u) ^ D)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = K * 3 ^ (D + 1) * (ε * u ^ (D + 1)) := by ring
      _ ≤ K * 3 ^ (D + 1) * (ε * (((i : ℝ) + 1) * ε) ^ (-a)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hε0.le) (by positivity)
          have e : u ^ (D + 1) = sI ^ (-a) := by
            rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hsI0.le]
            congr 1; rw [ha_def]; push_cast; ring
          rw [e]
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          rw [hsI]
          have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ hj]
          have : ε * ((j + 1 : ℕ) : ℝ) ≤ δ := by
            have hj' : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
            rw [hj']
            have := mul_le_mul_of_nonneg_right hεle (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
            rwa [div_mul_cancel₀ _ (by positivity)] at this
          have hi0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
          nlinarith
  have hsumY : ∀ i, 0 ≤ ∑ l ∈ rdnLF δ j α i, ε * (K * ((l : ℝ) + 2) ^ D) := fun i =>
    sum_nonneg fun l _ => by positivity
  refine (rdn_lls_prod_le_exp _ hsumY k).trans (Real.exp_le_exp.mpr ?_)
  have hR := SCClock.riemann_rpow ha0 ha1 hε0 k
  have hKe : (k : ℝ) * ε ≤ 1 := by
    have h1 : (k : ℝ) * ε ≤ ((j + 1 : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε0.le
    have h2 : ((j + 1 : ℕ) : ℝ) * ε ≤ δ := by
      have := rdM_Keps (G := (⊥ : SimpleGraph Unit)) (T := ∅) (b := fun _ => 0) hδ0.le j
      exact this
    linarith
  have hpow : ((k : ℝ) * ε) ^ (1 - a) ≤ 1 :=
    Real.rpow_le_one (by positivity) hKe (by linarith)
  have hR' : ∑ i ∈ range k, ε * (((i : ℝ) + 1) * ε) ^ (-a) ≤ 2 := by
    refine hR.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc ∑ i ∈ range k, ∑ l ∈ rdnLF δ j α i, ε * (K * ((l : ℝ) + 2) ^ D)
      ≤ ∑ i ∈ range k, K * 3 ^ (D + 1) * (ε * (((i : ℝ) + 1) * ε) ^ (-a)) := sum_le_sum hterm
    _ = K * 3 ^ (D + 1) * ∑ i ∈ range k, ε * (((i : ℝ) + 1) * ε) ^ (-a) := (mul_sum _ _ _).symm
    _ ≤ K * 3 ^ (D + 1) * 2 := mul_le_mul_of_nonneg_left hR' (by positivity)
    _ = 2 * 3 ^ (D + 1) * K := by ring

/-- Moments of the prefix size are multiplicative: `1 + Σ(1+l) ≤ ∏(l+2)`. -/
theorem rdn_lls_moment : ∀ σ : List (ℕ × ℕ),
    (1 : ℝ) + (σ.map (fun q => (1 : ℝ) + q.2)).sum ≤ (σ.map (fun q => (q.2 : ℝ) + 2)).prod
  | [] => by simp
  | q :: σ => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
    have ih := rdn_lls_moment σ
    have hS : 0 ≤ (σ.map (fun q => (1 : ℝ) + q.2)).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨q', -, rfl⟩ := List.mem_map.mp hy; positivity
    have hl : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
    nlinarith

/-- **The two-case decay of a long–long pair** (clocks.md §5 "if the smaller dyadic scale is
`< b^{α/2}/2`, then `bt ≥ √b` and the larger piece gives exponential decay in `√b`. In the other
case the small source row in (C11) gains an arbitrarily large inverse power of `b^{α/2}`"), with
`s = t_{k+1} ≤ 2t`, both lengths `> s^{-α}`, and `αJ = 2N`: the product of the decay factor and the
small-row factor is at most `K b^{-2N}`, `b = max(m₁, m₂)`. -/
theorem rdn_lls_decay {α J c₀ t s : ℝ} {Nb : ℕ} (hα : 0 < α) (hJ : α * J = 2 * Nb)
    (hc₀ : 0 < c₀) (hs : 0 < s) (hst : s ≤ 2 * t) {m₁ m₂ : ℕ} (hm₁ : s ^ (-α) < m₁)
    (hm₂ : s ^ (-α) < m₂) :
    Real.exp (-(c₀ * t * ((2 : ℝ) ^ Nat.log 2 m₁ + m₂))) *
        ((2 : ℝ) ^ Nat.log 2 m₁) ^ (-(2 * J)) ≤
      max ((Nat.factorial (4 * Nb) : ℝ) * (4 / c₀) ^ (4 * Nb)) ((2 : ℝ) ^ (2 * J)) *
        ((((max m₁ m₂ : ℕ) : ℝ))⁻¹) ^ (2 * Nb) := by
  have hsα : 0 < s ^ (-α) := Real.rpow_pos_of_pos hs _
  have hm₁0 : (0 : ℝ) < m₁ := lt_trans hsα hm₁
  have hm₁1 : 1 ≤ m₁ := by exact_mod_cast hm₁0
  set B : ℝ := (((max m₁ m₂ : ℕ) : ℝ)) with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]; exact_mod_cast le_trans hm₁1 (le_max_left _ _)
  have hB0 : 0 < B := by linarith
  set i := Nat.log 2 m₁ with hidef
  have h2i : (m₁ : ℝ) < 2 * 2 ^ i := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m₁
    rw [← hidef, pow_succ] at this
    have : (m₁ : ℝ) < ((2 ^ i * 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h2i1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have ht0 : 0 < t := by linarith
  have hJ0 : 0 ≤ J := by
    have : 0 ≤ α * J := by rw [hJ]; positivity
    by_contra hneg
    have := mul_neg_of_pos_of_neg hα (lt_of_not_ge hneg)
    linarith
  have hR1 : ((2 : ℝ) ^ i) ^ (-(2 * J)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2i1 (by linarith)
  have hR0 : 0 ≤ ((2 : ℝ) ^ i) ^ (-(2 * J)) := Real.rpow_nonneg (by positivity) _
  have hE1 : Real.exp (-(c₀ * t * ((2 : ℝ) ^ i + m₂))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have hE0 : 0 ≤ Real.exp (-(c₀ * t * ((2 : ℝ) ^ i + m₂))) := (Real.exp_pos _).le
  have hBinv0 : 0 ≤ (B⁻¹) ^ (2 * Nb) := by positivity
  by_cases hcase : 1 ≤ s * Real.sqrt B
  · -- the larger piece decays
    have hsqB : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB0.le
    have hsq0 : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB0
    have hmax : B ≤ 2 * 2 ^ i + 2 * (m₂ : ℝ) := by
      rw [hBdef, Nat.cast_max]
      have : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
      exact max_le (by linarith) (by linarith)
    have hx : c₀ * Real.sqrt B / 4 ≤ c₀ * t * ((2 : ℝ) ^ i + m₂) := by
      have h1 : Real.sqrt B ≤ s * B := by nlinarith
      have h2 : s * B ≤ 2 * t * (2 * 2 ^ i + 2 * (m₂ : ℝ)) := by
        have := mul_le_mul hst hmax hB0.le (by linarith)
        linarith
      nlinarith
    set x := c₀ * Real.sqrt B / 4 with hxdef
    have hx0 : 0 < x := by positivity
    have hexp : Real.exp (-(c₀ * t * ((2 : ℝ) ^ i + m₂))) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfac := Real.pow_div_factorial_le_exp (x := x) hx0.le (4 * Nb)
    have hxn : x ^ (4 * Nb) = (c₀ / 4) ^ (4 * Nb) * B ^ (2 * Nb) := by
      rw [hxdef, show c₀ * Real.sqrt B / 4 = (c₀ / 4) * Real.sqrt B by ring, mul_pow,
        show 4 * Nb = 2 * (2 * Nb) by ring, pow_mul (Real.sqrt B), Real.sq_sqrt hB0.le]
    have hfpos : (0 : ℝ) < (Nat.factorial (4 * Nb) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hexpx : Real.exp (-x) ≤
        (Nat.factorial (4 * Nb) : ℝ) * (4 / c₀) ^ (4 * Nb) * (B⁻¹) ^ (2 * Nb) := by
      rw [Real.exp_neg]
      have hxpos : 0 < x ^ (4 * Nb) / (Nat.factorial (4 * Nb) : ℝ) := by positivity
      calc (Real.exp x)⁻¹ ≤ (x ^ (4 * Nb) / (Nat.factorial (4 * Nb) : ℝ))⁻¹ :=
            inv_anti₀ hxpos hfac
        _ = (Nat.factorial (4 * Nb) : ℝ) * (4 / c₀) ^ (4 * Nb) * (B⁻¹) ^ (2 * Nb) := by
            rw [hxn, inv_div, inv_pow, div_pow]
            field_simp
            rw [← mul_pow]
            congr 1
            field_simp
    calc Real.exp (-(c₀ * t * ((2 : ℝ) ^ i + m₂))) * ((2 : ℝ) ^ i) ^ (-(2 * J))
        ≤ Real.exp (-x) * 1 := mul_le_mul hexp hR1 hR0 (Real.exp_pos _).le
      _ ≤ (Nat.factorial (4 * Nb) : ℝ) * (4 / c₀) ^ (4 * Nb) * (B⁻¹) ^ (2 * Nb) := by
          rw [mul_one]; exact hexpx
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hBinv0
  · -- the small source row gains `b^{-αJ}`
    have hcase' : s * Real.sqrt B < 1 := lt_of_not_ge hcase
    have hsq0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    have hsB : Real.sqrt B < s⁻¹ := by
      rw [← one_div, lt_div_iff₀ hs]
      linarith [mul_comm s (Real.sqrt B)]
    have hpow : Real.sqrt B ^ α < s ^ (-α) := by
      rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
      exact Real.rpow_lt_rpow hsq0 hsB hα
    set y := Real.sqrt B ^ α / 2 with hydef
    have hy0 : 0 < y := by
      have : 0 < Real.sqrt B ^ α := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hB0) _
      positivity
    have hy : y ≤ 2 ^ i := by
      rw [hydef]; linarith
    have hR : ((2 : ℝ) ^ i) ^ (-(2 * J)) ≤ y ^ (-(2 * J)) :=
      Real.rpow_le_rpow_of_nonpos hy0 hy (by linarith)
    have hyR : y ^ (-(2 * J)) = (2 : ℝ) ^ (2 * J) * (B⁻¹) ^ (2 * Nb) := by
      rw [hydef, Real.div_rpow (Real.rpow_nonneg hsq0 _) (by norm_num), ← Real.rpow_mul hsq0,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      have e1 : α * -(2 * J) = -((4 * Nb : ℕ) : ℝ) := by push_cast; linarith
      rw [e1, Real.rpow_neg hsq0, Real.rpow_natCast,
        show 4 * Nb = 2 * (2 * Nb) by ring, pow_mul (Real.sqrt B), Real.sq_sqrt hB0.le, inv_pow]
      ring
    calc Real.exp (-(c₀ * t * ((2 : ℝ) ^ i + m₂))) * ((2 : ℝ) ^ i) ^ (-(2 * J))
        ≤ 1 * y ^ (-(2 * J)) := mul_le_mul hE1 hR hR0 zero_le_one
      _ = (2 : ℝ) ^ (2 * J) * (B⁻¹) ^ (2 * Nb) := by rw [one_mul, hyR]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hBinv0

/-! ## §6. Grouping by the dyadic size and the two (C15) bounds -/

/-- The size of a term: `max(1 + Σ_{prefix pieces}(1+l), max(m₁,m₂))` (clocks.md §5 "Group terms by
the least dyadic `r ≥ max(1+k+L, b)`"). -/
def rdnLSz (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) : ℕ :=
  max (1 + (σ₁.map (fun q => 1 + q.2)).sum + (σ₂.map (fun q => 1 + q.2)).sum) (max m₁ m₂)

/-- The dyadic class `⌈log₂ size⌉`, capped at `N` (the terms beyond are grouped with `N`). -/
def rdnLCls (N : ℕ) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) : ℕ :=
  min (Nat.clog 2 (rdnLSz σ₁ m₁ σ₂ m₂)) N

theorem rdn_lls_cls_lt (N : ℕ) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) :
    rdnLCls N σ₁ m₁ σ₂ m₂ < N + 1 := Nat.lt_succ_of_le (min_le_right _ _)

theorem rdn_lls_cls_m {N : ℕ} {σ₁ : List (ℕ × ℕ)} {m₁ : ℕ} {σ₂ : List (ℕ × ℕ)} {m₂ : ℕ}
    (hm₁ : m₁ ≤ N) (hm₂ : m₂ ≤ N) {q : ℕ} (hq : rdnLCls N σ₁ m₁ σ₂ m₂ = q) :
    m₁ ≤ 2 ^ q ∧ m₂ ≤ 2 ^ q := by
  unfold rdnLCls at hq
  by_cases hc : Nat.clog 2 (rdnLSz σ₁ m₁ σ₂ m₂) ≤ N
  · rw [min_eq_left hc] at hq
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (rdnLSz σ₁ m₁ σ₂ m₂)
    rw [hq] at h
    unfold rdnLSz at h
    exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h⟩
  · rw [min_eq_right (by omega)] at hq
    subst hq
    have := Nat.lt_two_pow_self (n := N)
    exact ⟨by omega, by omega⟩

theorem rdn_lls_cls_len {N : ℕ} {σ₁ : List (ℕ × ℕ)} {m₁ : ℕ} {σ₂ : List (ℕ × ℕ)} {m₂ : ℕ}
    {q : ℕ} (hq : rdnLCls N σ₁ m₁ σ₂ m₂ = q) :
    (σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂ ≤ 10 * 2 ^ q ∨ q = N := by
  unfold rdnLCls at hq
  by_cases hc : Nat.clog 2 (rdnLSz σ₁ m₁ σ₂ m₂) ≤ N
  · left
    rw [min_eq_left hc] at hq
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (rdnLSz σ₁ m₁ σ₂ m₂)
    rw [hq] at h
    have hs : ∀ σ : List (ℕ × ℕ), (σ.map Prod.snd).sum ≤ (σ.map (fun q => 1 + q.2)).sum := by
      intro σ
      induction σ with
      | nil => simp
      | cons a σ ih => simp only [List.map_cons, List.sum_cons]; omega
    have h1 := hs σ₁
    have h2 := hs σ₂
    unfold rdnLSz at h
    have h3 := le_max_left (1 + (σ₁.map (fun q => 1 + q.2)).sum + (σ₂.map (fun q => 1 + q.2)).sum)
      (max m₁ m₂)
    have h4 := le_max_right (1 + (σ₁.map (fun q => 1 + q.2)).sum + (σ₂.map (fun q => 1 + q.2)).sum)
      (max m₁ m₂)
    have h5 := le_max_left m₁ m₂
    have h6 := le_max_right m₁ m₂
    omega
  · right
    rw [min_eq_right (by omega)] at hq
    exact hq.symm

/-- In class `q`, the prefix size or the larger main length exceeds `2^q/2`. -/
theorem rdn_lls_cls_big {N : ℕ} {σ₁ : List (ℕ × ℕ)} {m₁ : ℕ} {σ₂ : List (ℕ × ℕ)} {m₂ : ℕ}
    {q : ℕ} (hq : rdnLCls N σ₁ m₁ σ₂ m₂ = q) :
    (2 : ℝ) ^ q / 2 <
        ((1 + (σ₁.map (fun q => 1 + q.2)).sum + (σ₂.map (fun q => 1 + q.2)).sum : ℕ) : ℝ) ∨
      (2 : ℝ) ^ q / 2 < ((max m₁ m₂ : ℕ) : ℝ) := by
  set P := 1 + (σ₁.map (fun q => 1 + q.2)).sum + (σ₂.map (fun q => 1 + q.2)).sum with hP
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · left
    rw [h0, pow_zero]
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
    linarith
  · have hc : q ≤ Nat.clog 2 (rdnLSz σ₁ m₁ σ₂ m₂) := by
      unfold rdnLCls at hq; rw [← hq]; exact min_le_left _ _
    have hsz : 1 < rdnLSz σ₁ m₁ σ₂ m₂ := by
      by_contra h
      have := Nat.clog_of_right_le_one (b := 2) (by omega : rdnLSz σ₁ m₁ σ₂ m₂ ≤ 1)
      omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hsz
    rw [Nat.pred_eq_sub_one] at hlt
    have hle : 2 ^ (q - 1) ≤ 2 ^ (Nat.clog 2 (rdnLSz σ₁ m₁ σ₂ m₂) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (q - 1) < rdnLSz σ₁ m₁ σ₂ m₂ := lt_of_le_of_lt hle hlt
    have hq' : (2 : ℝ) ^ q / 2 = ((2 ^ (q - 1) : ℕ) : ℝ) := by
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      push_cast; rw [pow_succ]; simp
    rw [hq']
    rcases le_total P (max m₁ m₂) with h | h
    · right
      have e : rdnLSz σ₁ m₁ σ₂ m₂ = max m₁ m₂ := by unfold rdnLSz; exact max_eq_right h
      rw [e] at h2; exact_mod_cast h2
    · left
      have e : rdnLSz σ₁ m₁ σ₂ m₂ = P := by unfold rdnLSz; exact max_eq_left h
      rw [e] at h2; exact_mod_cast h2

/-- `G_{≤h}` saturates beyond `|V| − 1` (simple paths have fewer than `|V|` edges). -/
theorem rdn_lls_greenLe_sat {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (d : ℕ) {h h' : ℕ} (hh' : Fintype.card V ≤ h' + 1) (x y : V) :
    SCGreen.greenLe H d h x y ≤ SCGreen.greenLe H d h' x y := by
  unfold SCGreen.greenLe
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  rw [mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have := p.2.length_lt
  omega

/-- The fourfold sum of a product form factorizes. -/
theorem rdn_lls_fact4 {ι κ : Type*} (S : Finset ι) (R : Finset κ) (f : ι → ℝ) (a : κ → ℝ)
    (K : ℝ) :
    ∑ σ₁ ∈ S, ∑ m₁ ∈ R, ∑ σ₂ ∈ S, ∑ m₂ ∈ R, f σ₁ * a m₁ * (f σ₂ * a m₂) * K =
      K * ((∑ σ ∈ S, f σ) * (∑ m ∈ R, a m)) ^ 2 := by
  set Y := ∑ σ ∈ S, ∑ m ∈ R, f σ * a m with hY
  calc ∑ σ₁ ∈ S, ∑ m₁ ∈ R, ∑ σ₂ ∈ S, ∑ m₂ ∈ R, f σ₁ * a m₁ * (f σ₂ * a m₂) * K
      = ∑ σ₁ ∈ S, ∑ m₁ ∈ R, f σ₁ * a m₁ * (K * Y) := by
        refine sum_congr rfl fun σ₁ _ => sum_congr rfl fun m₁ _ => ?_
        rw [hY, mul_sum, mul_sum]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun m₂ _ => ?_
        ring
    _ = Y * (K * Y) := by
        rw [hY, sum_mul]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [sum_mul]
    _ = K * ((∑ σ ∈ S, f σ) * (∑ m ∈ R, a m)) ^ 2 := by
        rw [sum_mul_sum, ← hY]; ring

theorem rdn_lls_prod_mono {ι : Type*} (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∀ σ : List ι, (σ.map f).prod ≤ (σ.map g).prod
  | [] => by simp
  | a :: σ => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have h0 : 0 ≤ (σ.map f).prod := List.prod_nonneg fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; exact hf i
    exact mul_le_mul (hfg a) (rdn_lls_prod_mono f g hf hfg σ) h0 ((hf a).trans (hfg a))

theorem rdn_lls_prod_nonneg {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (σ : List ι) :
    0 ≤ (σ.map f).prod :=
  List.prod_nonneg fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; exact hf i

theorem rdn_lls_prod_mul3 {ι : Type*} (c C : ℝ) (g : ι → ℝ) :
    ∀ σ : List ι, c ^ σ.length * (C ^ σ.length * (σ.map g).prod) =
      (σ.map (fun q => c * (C * g q))).prod
  | [] => by simp
  | a :: σ => by
    rw [List.length_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      ← rdn_lls_prod_mul3 c C g σ]
    ring

section perTerm

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d : ℕ} {A M' : ℝ} {j : ℕ} {v x : V}

/-- **Per-term second (C15) bound** (`D_r^{p'} ≤ C r^{D₀} G^H_{≤10r}`, one term). -/
theorem rdn_lls_term_second (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ : 0 ≤ δ) {p Cch : ℝ}
    (hp : 1 < p) (hCch : 0 ≤ Cch)
    (hch : ∀ (L₁ L₂ : List (DescCfg V × ℕ)), (∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q) → ∀ v x : V,
      (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
        Cch ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          SCGreen.greenLe (restr G T) d ((L₁ ++ L₂).map Prod.snd).sum v x)
    {cε : ℝ} (hcε : 0 ≤ cε) (r : List (Finset V)) (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ)
    (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) (hm₁ : m₁ ≤ Fintype.card V) (hm₂ : m₂ ≤ Fintype.card V)
    (q : ℕ) :
    (if rdnLCls (Fintype.card V) σ₁ m₁ σ₂ m₂ = q then
        cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ else 0) ≤
      (σ₁.map (fun q' => cε * (max Cch 1 * ((q'.2 : ℝ) + 1) ^ 2))).prod *
          (if m₁ ≤ 2 ^ q then (1 : ℝ) else 0) *
        ((σ₂.map (fun q' => cε * (max Cch 1 * ((q'.2 : ℝ) + 1) ^ 2))).prod *
          (if m₂ ≤ 2 ^ q then (1 : ℝ) else 0)) *
        (max Cch 1 ^ 3 * ((2 : ℝ) ^ q + 1) ^ 4 *
          SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x ^ p⁻¹) := by
  set C' := max Cch 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hW : ∀ σ : List (ℕ × ℕ), 0 ≤ (σ.map (fun q' => cε * (C' * ((q'.2 : ℝ) + 1) ^ 2))).prod :=
    fun σ => rdn_lls_prod_nonneg _ (fun q' => by positivity) σ
  have hg0 : 0 ≤ SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x := rd_greenLe_nonneg _ _ _ _ _
  have hK0 : 0 ≤ C' ^ 3 * ((2 : ℝ) ^ q + 1) ^ 4 *
      SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x ^ p⁻¹ := by
    have := Real.rpow_nonneg hg0 p⁻¹
    have : (0 : ℝ) ≤ C' := by linarith
    positivity
  split_ifs with hcls h1 h2 h2
  · -- the class `q`
    obtain ⟨hq1, hq2⟩ := rdn_lls_cls_m hm₁ hm₂ hcls
    have hX := rdn_lls_X_chain (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (A := A)
      (M' := M') (j := j) (v := v) (x := x) hb hδ hp hCch hch r σ₁ m₁ σ₂ m₂
    set L := (σ₁.map Prod.snd).sum + (σ₂.map Prod.snd).sum + m₁ + m₂
    have hGL : SCGreen.greenLe (restr G T) d L v x ≤
        SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x := by
      rcases rdn_lls_cls_len hcls with h | h
      · exact SCGreen.greenLe_mono _ _ h v x
      · refine rdn_lls_greenLe_sat _ _ ?_ v x
        rw [h]
        have := Nat.lt_two_pow_self (n := Fintype.card V)
        omega
    have hGLp : SCGreen.greenLe (restr G T) d L v x ^ p⁻¹ ≤
        SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x ^ p⁻¹ :=
      Real.rpow_le_rpow (rd_greenLe_nonneg _ _ _ _ _) hGL (inv_nonneg.mpr (by linarith))
    have hm1 : ((m₁ : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ q + 1) ^ 2 := by
      have : (m₁ : ℝ) ≤ 2 ^ q := by exact_mod_cast hq1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hm2 : ((m₂ : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ q + 1) ^ 2 := by
      have : (m₂ : ℝ) ≤ 2 ^ q := by exact_mod_cast hq2
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hP : ∀ σ : List (ℕ × ℕ), 0 ≤ (σ.map (fun q' => ((q'.2 : ℝ) + 1) ^ 2)).prod := fun σ =>
      rdn_lls_prod_nonneg _ (fun q' => by positivity) σ
    have hW1 := rdn_lls_prod_mul3 cε C' (fun q' : ℕ × ℕ => ((q'.2 : ℝ) + 1) ^ 2) σ₁
    have hW2 := rdn_lls_prod_mul3 cε C' (fun q' : ℕ × ℕ => ((q'.2 : ℝ) + 1) ^ 2) σ₂
    have hc1 := pow_nonneg hcε σ₁.length
    have hc2 := pow_nonneg hcε σ₂.length
    have hC0 : (0 : ℝ) ≤ C' := by linarith
    have hGLp0 := Real.rpow_nonneg (rd_greenLe_nonneg (restr G T) d L v x) p⁻¹
    have hP1 := hP σ₁
    have hP2 := hP σ₂
    calc cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂
        ≤ cε ^ σ₁.length * cε ^ σ₂.length * (C' ^ (σ₁.length + σ₂.length + 3) *
            ((σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
              (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
                (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2)) *
            SCGreen.greenLe (restr G T) d L v x ^ p⁻¹) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (cε ^ σ₁.length * (C' ^ σ₁.length * (σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod)) *
            (cε ^ σ₂.length * (C' ^ σ₂.length * (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod)) *
            (C' ^ 3 * (((m₁ : ℝ) + 1) ^ 2 * ((m₂ : ℝ) + 1) ^ 2) *
              SCGreen.greenLe (restr G T) d L v x ^ p⁻¹) := by
          rw [pow_add, pow_add]; ring
      _ ≤ (cε ^ σ₁.length * (C' ^ σ₁.length * (σ₁.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod)) *
            (cε ^ σ₂.length * (C' ^ σ₂.length * (σ₂.map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod)) *
            (C' ^ 3 * (((2 : ℝ) ^ q + 1) ^ 2 * ((2 : ℝ) ^ q + 1) ^ 2) *
              SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x ^ p⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hm1 hm2 (by positivity) (by positivity)) (by positivity)) hGLp hGLp0
            (by positivity)
      _ = _ := by rw [hW1, hW2]; simp only [mul_one]; ring
  · exact absurd (rdn_lls_cls_m hm₁ hm₂ hcls).2 h2
  · exact absurd (rdn_lls_cls_m hm₁ hm₂ hcls).1 h1
  · exact absurd (rdn_lls_cls_m hm₁ hm₂ hcls).1 h1
  · have := hW σ₁; have := hW σ₂
    positivity
  · have := hW σ₁; have := hW σ₂
    simp
  · simp
  · simp

theorem rdn_lls_cast_sum (σ : List (ℕ × ℕ)) :
    (((σ.map (fun q => 1 + q.2)).sum : ℕ) : ℝ) = (σ.map (fun q => (1 : ℝ) + q.2)).sum := by
  induction σ with
  | nil => simp
  | cons a σ ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, ih]

theorem rdn_lls_prod_const {ι : Type*} (a : ℝ) : ∀ σ : List ι, (σ.map (fun _ => a)).prod = a ^ σ.length
  | [] => by simp
  | q :: σ => by rw [List.map_cons, List.prod_cons, rdn_lls_prod_const a σ, List.length_cons, pow_succ']

theorem rdn_lls_prod_pow {ι : Type*} (f : ι → ℝ) (n : ℕ) :
    ∀ σ : List ι, (σ.map (fun q => f q ^ n)).prod = (σ.map f).prod ^ n
  | [] => by simp
  | q :: σ => by
    rw [List.map_cons, List.prod_cons, rdn_lls_prod_pow f n σ, List.map_cons, List.prod_cons, mul_pow]

/-- **Per-term first (C15) bound** (`D_r ≤ C_J r^{-J}`, one term): prefix-heavy terms pay with
`J'` moments of the prefix size; main-heavy terms with the two-case decay. -/
theorem rdn_lls_term_first (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c CJ J : ℝ} (hc : 0 < c) (hCJ : 0 ≤ CJ)
    (hblk : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ, ¬ IsLargeRow G d A M' k x →
      blockInt G d κ x k ≤ CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)))
    {Nb J' : ℕ} (hNb : 4 ≤ Nb) (hJ : α * J = 2 * Nb) {cε : ℝ} (hcε : 0 ≤ cε)
    (hj0 : Fintype.card V ≤ cutL α δ (j + 1) 0) (r : List (Finset V)) (hr : r.length ≤ j)
    (σ₁ : List (ℕ × ℕ)) (m₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (m₂ : ℕ) (hm₁ : m₁ ≤ Fintype.card V)
    (hm₂ : m₂ ≤ Fintype.card V) (q : ℕ) :
    (if rdnLCls (Fintype.card V) σ₁ m₁ σ₂ m₂ = q then
        cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ else 0) ≤
      (σ₁.map (fun q' => cε * (Real.sqrt (2 * CI) * ((q'.2 : ℝ) + 2) ^ J'))).prod *
          (if m₁ ≤ 2 ^ q then (1 : ℝ) else 0) *
        ((σ₂.map (fun q' => cε * (Real.sqrt (2 * CI) * ((q'.2 : ℝ) + 2) ^ J'))).prod *
          (if m₂ ≤ 2 ^ q then (1 : ℝ) else 0)) *
        (Real.sqrt (2 * CI * CJ) * (((2 : ℝ) ^ q / 2)⁻¹) ^ J') +
      (σ₁.map (fun _ => cε * Real.sqrt (2 * CI))).prod * (((m₁ : ℝ))⁻¹) ^ 2 *
        ((σ₂.map (fun _ => cε * Real.sqrt (2 * CI))).prod * (((m₂ : ℝ))⁻¹) ^ 2) *
        (Real.sqrt (2 * CI * CJ) *
          Real.sqrt (max ((Nat.factorial (4 * Nb) : ℝ) * (4 / min c cI) ^ (4 * Nb))
            ((2 : ℝ) ^ (2 * J))) * (((2 : ℝ) ^ q / 2)⁻¹) ^ (Nb - 4)) := by
  set Crow := Real.sqrt (2 * CI) with hCrow
  have hCr0 : 0 ≤ Crow := Real.sqrt_nonneg _
  set Kdec := max ((Nat.factorial (4 * Nb) : ℝ) * (4 / min c cI) ^ (4 * Nb)) ((2 : ℝ) ^ (2 * J))
  have hKdec0 : 0 ≤ Kdec := le_trans (by positivity) (le_max_right _ _)
  set Q : ℝ := (2 : ℝ) ^ q / 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set Wa := fun σ : List (ℕ × ℕ) => (σ.map (fun q' => cε * (Crow * ((q'.2 : ℝ) + 2) ^ J'))).prod
  set Wb := fun σ : List (ℕ × ℕ) => (σ.map (fun _ => cε * Crow)).prod
  have hWa : ∀ σ, 0 ≤ Wa σ := fun σ => rdn_lls_prod_nonneg _ (fun q' => by positivity) σ
  have hWb : ∀ σ, 0 ≤ Wb σ := fun σ => rdn_lls_prod_nonneg _ (fun q' => by positivity) σ
  have hRHS0 : 0 ≤ Wa σ₁ * (if m₁ ≤ 2 ^ q then (1 : ℝ) else 0) *
        (Wa σ₂ * (if m₂ ≤ 2 ^ q then (1 : ℝ) else 0)) *
        (Real.sqrt (2 * CI * CJ) * (Q⁻¹) ^ J') +
      Wb σ₁ * (((m₁ : ℝ))⁻¹) ^ 2 * (Wb σ₂ * (((m₂ : ℝ))⁻¹) ^ 2) *
        (Real.sqrt (2 * CI * CJ) * Real.sqrt Kdec * (Q⁻¹) ^ (Nb - 4)) := by
    have h1 : (0 : ℝ) ≤ (if m₁ ≤ 2 ^ q then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ (if m₂ ≤ 2 ^ q then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have := hWa σ₁; have := hWa σ₂; have := hWb σ₁; have := hWb σ₂
    positivity
  by_cases hcls : rdnLCls (Fintype.card V) σ₁ m₁ σ₂ m₂ = q
  swap
  · rw [if_neg hcls]; exact hRHS0
  rw [if_pos hcls]
  obtain ⟨hq1, hq2⟩ := rdn_lls_cls_m hm₁ hm₂ hcls
  by_cases hlong : cutL α δ (j + 1) r.length < m₁ ∧ cutL α δ (j + 1) r.length < m₂
  swap
  · rw [rdn_lls_X_zero r σ₁ m₁ σ₂ m₂ hlong, mul_zero]; exact hRHS0
  rw [if_pos hq1, if_pos hq2, mul_one, mul_one]
  set k := r.length with hkdef
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this] at hlong
    omega
  have hm₁1 : 1 ≤ m₁ := by omega
  have hm₂1 : 1 ≤ m₂ := by omega
  -- the row bound
  have hX := rdn_lls_X_row (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (A := A)
    (M' := M') (j := j) (v := v) (x := x) hd hdeg hb hδ0.le hcI hCI hI hCJ hblk r σ₁ m₁ σ₂ m₂
    hlong.1
  set τ := (rdKappa G T b δ j (rdOrd G) r).τ with hτdef
  have hτ : τ = (k : ℝ) * δ / ((j : ℝ) + 1) := rdn_lls_gridT_eq j k
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by
    rw [hτ, div_le_one hj1]
    have : (k : ℝ) ≤ j := by exact_mod_cast hr
    nlinarith
  have hmin : min τ 1 = τ := min_eq_left hτ1
  rw [hmin] at hX
  set i := Nat.log 2 m₁
  set E₁ := Real.exp (-(c * τ * 2 ^ i))
  set E₂ := Real.exp (-(cI * τ * m₂))
  set R₁ := ((2 : ℝ) ^ i) ^ (-(2 * J))
  have hE₁ : 0 ≤ E₁ := (Real.exp_pos _).le
  have hE₂ : 0 ≤ E₂ := (Real.exp_pos _).le
  have hR₁ : 0 ≤ R₁ := Real.rpow_nonneg (by positivity) _
  have hJ0 : 0 ≤ J := by
    have : 0 ≤ α * J := by rw [hJ]; positivity
    by_contra hneg
    have := mul_neg_of_pos_of_neg hα (lt_of_not_ge hneg)
    linarith
  have hF1 : E₁ * E₂ * R₁ ≤ 1 := by
    have a1 : E₁ ≤ 1 := by rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have a2 : E₂ ≤ 1 := by rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have a3 : R₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num))
      (by linarith)
    calc E₁ * E₂ * R₁ ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul a1 a2 hE₂ zero_le_one) a3 hR₁ (by norm_num)
      _ = 1 := by norm_num
  have hμ : Real.sqrt (CJ * E₁ * R₁) * Real.sqrt (2 * CI * E₂) =
      Real.sqrt (2 * CI * CJ) * Real.sqrt (E₁ * E₂ * R₁) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hXF : cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ ≤
      (cε ^ σ₁.length * Crow ^ σ₁.length) * (cε ^ σ₂.length * Crow ^ σ₂.length) *
        (Real.sqrt (2 * CI * CJ) * Real.sqrt (E₁ * E₂ * R₁)) := by
    rw [← hμ]
    calc cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂
        ≤ cε ^ σ₁.length * cε ^ σ₂.length *
            ((Crow ^ σ₁.length * Real.sqrt (CJ * E₁ * R₁)) *
              (Crow ^ σ₂.length * Real.sqrt (2 * CI * E₂))) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring
  have hWbσ : ∀ σ : List (ℕ × ℕ), cε ^ σ.length * Crow ^ σ.length = Wb σ := by
    intro σ
    change _ = (σ.map (fun _ => cε * Crow)).prod
    rw [rdn_lls_prod_const, mul_pow]
  rcases rdn_lls_cls_big hcls with hPbig | hBbig
  · -- prefix-heavy: `J'` moments
    set P1 := (σ₁.map (fun q => ((q.2 : ℝ) + 2))).prod
    set P2 := (σ₂.map (fun q => ((q.2 : ℝ) + 2))).prod
    have hM1 := rdn_lls_moment σ₁
    have hM2 := rdn_lls_moment σ₂
    have hS1 : 0 ≤ (σ₁.map (fun q => (1 : ℝ) + q.2)).sum :=
      List.sum_nonneg fun y hy => by obtain ⟨q', -, rfl⟩ := List.mem_map.mp hy; positivity
    have hS2 : 0 ≤ (σ₂.map (fun q => (1 : ℝ) + q.2)).sum :=
      List.sum_nonneg fun y hy => by obtain ⟨q', -, rfl⟩ := List.mem_map.mp hy; positivity
    have hPcast : ((1 + (σ₁.map (fun q => 1 + q.2)).sum + (σ₂.map (fun q => 1 + q.2)).sum : ℕ) : ℝ)
        = 1 + (σ₁.map (fun q => (1 : ℝ) + q.2)).sum + (σ₂.map (fun q => (1 : ℝ) + q.2)).sum := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, rdn_lls_cast_sum, rdn_lls_cast_sum]
    rw [hPcast] at hPbig
    have hPP : Q < P1 * P2 := by nlinarith
    have hmom : 1 ≤ ((P1 * P2) * Q⁻¹) ^ J' := by
      refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hQ0]; linarith
    have hP10 : 0 ≤ P1 := rdn_lls_prod_nonneg _ (fun q' => by positivity) σ₁
    have hP20 : 0 ≤ P2 := rdn_lls_prod_nonneg _ (fun q' => by positivity) σ₂
    have hWaσ : ∀ σ : List (ℕ × ℕ), cε ^ σ.length * Crow ^ σ.length *
        (σ.map (fun q => ((q.2 : ℝ) + 2))).prod ^ J' = Wa σ := by
      intro σ
      change _ = (σ.map (fun q' => cε * (Crow * ((q'.2 : ℝ) + 2) ^ J'))).prod
      rw [← rdn_lls_prod_mul3, ← rdn_lls_prod_pow]; ring
    have hsq1 : Real.sqrt (E₁ * E₂ * R₁) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hF1
    refine le_trans ?_ (le_add_of_nonneg_right (by
      have := hWb σ₁; have := hWb σ₂; positivity))
    calc cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂
        ≤ (cε ^ σ₁.length * Crow ^ σ₁.length) * (cε ^ σ₂.length * Crow ^ σ₂.length) *
            (Real.sqrt (2 * CI * CJ) * 1) :=
          hXF.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq1
            (Real.sqrt_nonneg _)) (by positivity))
      _ ≤ (cε ^ σ₁.length * Crow ^ σ₁.length) * (cε ^ σ₂.length * Crow ^ σ₂.length) *
            (Real.sqrt (2 * CI * CJ) * ((P1 * P2) * Q⁻¹) ^ J') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom (Real.sqrt_nonneg _))
            (by positivity)
      _ = (cε ^ σ₁.length * Crow ^ σ₁.length * P1 ^ J') *
            (cε ^ σ₂.length * Crow ^ σ₂.length * P2 ^ J') *
            (Real.sqrt (2 * CI * CJ) * (Q⁻¹) ^ J') := by
          rw [mul_pow, mul_pow]; ring
      _ = Wa σ₁ * (Wa σ₂) * (Real.sqrt (2 * CI * CJ) * (Q⁻¹) ^ J') := by
          rw [hWaσ, hWaσ]
  · -- main-heavy: the two-case decay
    set B : ℝ := ((max m₁ m₂ : ℕ) : ℝ) with hBdef
    have hB1 : (1 : ℝ) ≤ B := by
      rw [hBdef]; exact_mod_cast le_trans hm₁1 (le_max_left _ _)
    have hB0 : 0 < B := by linarith
    set s : ℝ := ((k : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ) with hsdef
    have hs0 : 0 < s := by positivity
    have hst : s ≤ 2 * τ := by
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have h1 : ((k : ℝ) + 1) * δ ≤ 2 * ((k : ℝ) * δ) := by
        have := mul_le_mul_of_nonneg_right hk hδ0.le
        linarith
      calc s = ((k : ℝ) + 1) * δ / ((j : ℝ) + 1) := by rw [hsdef]; push_cast; ring
        _ ≤ 2 * ((k : ℝ) * δ) / ((j : ℝ) + 1) := div_le_div_of_nonneg_right h1 hj1.le
        _ = 2 * τ := by rw [hτ]; ring
    have hdec := rdn_lls_decay (c₀ := min c cI) hα hJ (lt_min hc hcI) hs0 hst
      (rdn_lls_lt_of_cutL_lt j k m₁ hlong.1) (rdn_lls_lt_of_cutL_lt j k m₂ hlong.2)
    have hE12 : E₁ * E₂ ≤ Real.exp (-(min c cI * τ * ((2 : ℝ) ^ i + m₂))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : min c cI * τ * 2 ^ i ≤ c * τ * 2 ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ0)
          (by positivity)
      have h2 : min c cI * τ * m₂ ≤ cI * τ * m₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ0)
          (Nat.cast_nonneg _)
      have e : min c cI * τ * ((2 : ℝ) ^ i + m₂) = min c cI * τ * 2 ^ i + min c cI * τ * m₂ := by
        ring
      rw [e]
      linarith
    have hF : E₁ * E₂ * R₁ ≤ Kdec * (B⁻¹) ^ (2 * Nb) :=
      (mul_le_mul_of_nonneg_right hE12 hR₁).trans hdec
    have hsqF : Real.sqrt (E₁ * E₂ * R₁) ≤ Real.sqrt Kdec * (B⁻¹) ^ Nb := by
      refine (Real.sqrt_le_sqrt hF).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hKdec0, pow_mul', Real.sqrt_sq (by positivity)]
    have hBQ : B⁻¹ ≤ Q⁻¹ := inv_anti₀ hQ0 hBbig.le
    have hBm1 : B⁻¹ ≤ (m₁ : ℝ)⁻¹ := inv_anti₀ (by positivity)
      (by rw [hBdef]; exact_mod_cast le_max_left _ _)
    have hBm2 : B⁻¹ ≤ (m₂ : ℝ)⁻¹ := inv_anti₀ (by positivity)
      (by rw [hBdef]; exact_mod_cast le_max_right _ _)
    have hBinv0 : 0 ≤ B⁻¹ := by positivity
    have hpow : (B⁻¹) ^ Nb ≤ (Q⁻¹) ^ (Nb - 4) * (((m₁ : ℝ))⁻¹) ^ 2 * (((m₂ : ℝ))⁻¹) ^ 2 := by
      have e : (B⁻¹) ^ Nb = (B⁻¹) ^ (Nb - 4) * ((B⁻¹) ^ 2 * (B⁻¹) ^ 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e, mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ hBinv0 hBQ _)
        (mul_le_mul (pow_le_pow_left₀ hBinv0 hBm1 _) (pow_le_pow_left₀ hBinv0 hBm2 _)
          (by positivity) (by positivity)) (by positivity) (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_left (by
      have := hWa σ₁; have := hWa σ₂; positivity))
    calc cε ^ σ₁.length * cε ^ σ₂.length * rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂
        ≤ (cε ^ σ₁.length * Crow ^ σ₁.length) * (cε ^ σ₂.length * Crow ^ σ₂.length) *
            (Real.sqrt (2 * CI * CJ) * (Real.sqrt Kdec * (B⁻¹) ^ Nb)) :=
          hXF.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqF
            (Real.sqrt_nonneg _)) (by positivity))
      _ ≤ (cε ^ σ₁.length * Crow ^ σ₁.length) * (cε ^ σ₂.length * Crow ^ σ₂.length) *
            (Real.sqrt (2 * CI * CJ) * (Real.sqrt Kdec *
              ((Q⁻¹) ^ (Nb - 4) * (((m₁ : ℝ))⁻¹) ^ 2 * (((m₂ : ℝ))⁻¹) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by positivity)
      _ = Wb σ₁ * (((m₁ : ℝ))⁻¹) ^ 2 * (Wb σ₂ * (((m₂ : ℝ))⁻¹) ^ 2) *
            (Real.sqrt (2 * CI * CJ) * Real.sqrt Kdec * (Q⁻¹) ^ (Nb - 4)) := by
          rw [← hWbσ, ← hWbσ]; ring

end perTerm

section groups

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (A M' : ℝ) (j : ℕ) (v x : V)

/-- **The group `D_q`**: the part of the matched-chain majorant of `(rdLL − rdLLp)(v,x)` in the
dyadic class `q` (clocks.md §5 "the positive bound `D_r(v,x)` for that group"). -/
def rdnLD (q : ℕ) : ℝ :=
  ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ((rdM G T b δ j).ε * (rdCR d ^ 2 *
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₁ ∈ range (Fintype.card V + 1),
        ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₂ ∈ range (Fintype.card V + 1),
          (if rdnLCls (Fintype.card V) σ₁ m₁ σ₂ m₂ = q then
            ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length * ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length *
              rdnLX G T b α δ d A M' j v x r σ₁ m₁ σ₂ m₂ else 0)))

variable {G T b α δ d A M' j v x}

/-- The groups partition the majorant. -/
theorem rdn_lls_D_sum :
    ∑ q ∈ range (Fintype.card V + 1), rdnLD G T b α δ d A M' j v x q =
      ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ((rdM G T b δ j).ε * rdnLRec G T b α δ d A M' j v x r) := by
  unfold rdnLD rdnLRec
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum, ← mul_sum, ← mul_sum]
  refine congrArg (fun t : ℝ => (rdM G T b δ j).recordProb r * ((rdM G T b δ j).ε *
    (rdCR d ^ 2 * t))) ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun σ₁ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun m₁ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun σ₂ _ => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun m₂ _ => ?_
  rw [Finset.sum_ite_eq, if_pos (mem_range.mpr (rdn_lls_cls_lt _ _ _ _ _))]

/-- Averaging a uniform bound over the records and the steps. -/
theorem rdn_lls_avg_le (hb0 : ∀ v, 0 ≤ b v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (F : List (Finset V) → ℝ) {Y : ℝ} (hY : 0 ≤ Y)
    (hF : ∀ k ∈ range (j + 1), ∀ r ∈ (rdM G T b δ j).recs k, F r ≤ Y) :
    ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
      ((rdM G T b δ j).ε * F r) ≤ Y := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb0 hδ0.le j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ0.le j).2.1
  calc ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
        ((rdM G T b δ j).ε * F r)
      ≤ ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
          ((rdM G T b δ j).ε * Y) :=
        sum_le_sum fun k hk => sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hF k hk r hr) hε)
          (SCClock.ClockData.recordProb_nonneg hM r)
    _ = ∑ k ∈ range (j + 1), (rdM G T b δ j).ε * Y := by
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_mul, SCClock.ClockData.sum_recordProb hM k, one_mul]
    _ = (((j + 1 : ℕ) : ℝ) * (rdM G T b δ j).ε) * Y := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 1 * Y := mul_le_mul_of_nonneg_right ((rdM_Keps hδ0.le j).trans hδ1) hY
    _ = Y := one_mul Y

theorem rdn_lls_D_nonneg (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (q : ℕ) :
    0 ≤ rdnLD G T b α δ d A M' j v x q := by
  have hM : (rdM G T b δ j).Valid := rdM_valid (fun v => (hb v).1) hδ0.le j
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ0.le j).2.1
  have hc : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε (by linarith [one_le_rdCA d])
  unfold rdnLD
  refine sum_nonneg fun k _ => sum_nonneg fun r _ => mul_nonneg
    (SCClock.ClockData.recordProb_nonneg hM r) (mul_nonneg hε (mul_nonneg (sq_nonneg _)
      (sum_nonneg fun σ₁ _ => sum_nonneg fun m₁ _ => sum_nonneg fun σ₂ _ => sum_nonneg
        fun m₂ _ => ?_)))
  split_ifs
  · exact mul_nonneg (mul_nonneg (pow_nonneg hc _) (pow_nonneg hc _))
      (rdn_lls_X_nonneg hb hδ0.le r σ₁ m₁ σ₂ m₂)
  · exact le_rfl

/-- Number of lengths `m ≤ N` with `m ≤ 2^q`. -/
theorem rdn_lls_count_le (N q : ℕ) :
    ∑ m ∈ range (N + 1), (if m ≤ 2 ^ q then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ q + 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : (range (N + 1)).filter (fun m => m ≤ 2 ^ q) ⊆ range (2 ^ q + 1) := by
    intro m hm; rw [mem_filter] at hm; rw [mem_range]; omega
  have h := card_le_card this
  rw [card_range] at h
  exact_mod_cast h

theorem rdn_lls_inv_sq_sum (N : ℕ) :
    ∑ m ∈ range (N + 1), (((m : ℝ))⁻¹) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e : range (N + 1) = insert 0 (Ioo 0 (N + 1)) := by
    ext m; simp only [mem_range, mem_insert, mem_Ioo]; omega
  rw [e, sum_insert (by simp)]
  simp only [CharP.cast_eq_zero, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  refine le_trans (le_of_eq (sum_congr rfl fun m _ => by rw [inv_pow])) (h.trans ?_)
  norm_num

theorem rdn_lls_alg1 (q J : ℕ) :
    (((2 : ℝ) ^ q / 2)⁻¹) ^ (J + 2) * ((2 : ℝ) ^ q + 1) ^ 2 ≤
      4 * 2 ^ (J + 2) * (((2 : ℝ) ^ q)⁻¹) ^ J := by
  set y : ℝ := (2 : ℝ) ^ q with hy
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hy0 : 0 < y := by linarith
  have e1 : (y / 2)⁻¹ = 2 * y⁻¹ := by field_simp
  have h2 : (y + 1) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
  rw [e1, mul_pow]
  have e2 : (y⁻¹) ^ (J + 2) * y ^ 2 = (y⁻¹) ^ J := by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0.ne', one_pow, mul_one]
  calc 2 ^ (J + 2) * y⁻¹ ^ (J + 2) * (y + 1) ^ 2 ≤ 2 ^ (J + 2) * y⁻¹ ^ (J + 2) * (4 * y ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * 2 ^ (J + 2) * ((y⁻¹) ^ (J + 2) * y ^ 2) := by ring
    _ = 4 * 2 ^ (J + 2) * (y⁻¹) ^ J := by rw [e2]

theorem rdn_lls_alg2 (q a b : ℕ) (hab : b ≤ a) :
    (((2 : ℝ) ^ q / 2)⁻¹) ^ a ≤ 2 ^ a * (((2 : ℝ) ^ q)⁻¹) ^ b := by
  set y : ℝ := (2 : ℝ) ^ q with hy
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hy0 : 0 < y := by linarith
  have e1 : (y / 2)⁻¹ = 2 * y⁻¹ := by field_simp
  rw [e1, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hy1) hab

theorem rdn_lls_alg3 (q : ℕ) : ((2 : ℝ) ^ q + 1) ^ 6 ≤ 64 * ((2 : ℝ) ^ q) ^ 6 := by
  have hy1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  calc ((2 : ℝ) ^ q + 1) ^ 6 ≤ (2 * (2 : ℝ) ^ q) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
    _ = 64 * ((2 : ℝ) ^ q) ^ 6 := by ring

/-- The weighted prefix sums are bounded by the (C16) constant. -/
theorem rdn_lls_W_le (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {D : ℕ}
    (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) {Cω : ℝ} (hCω : 0 ≤ Cω) (f : ℕ → ℝ)
    (hf0 : ∀ l, 0 ≤ f l) (hf : ∀ l, f l ≤ Cω * ((l : ℝ) + 2) ^ D) (k : ℕ) (hk : k ≤ j + 1) :
    ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      (σ.map (fun q' => (rdM G T b δ j).ε * rdCA d * f q'.2)).prod ≤
        Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) := by
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ0.le j).2.1
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  refine le_trans (sum_le_sum fun σ _ => rdn_lls_prod_mono _
    (fun q' : ℕ × ℕ => epsJ δ (j + 1) * (rdCA d * Cω * ((q'.2 : ℝ) + 2) ^ D))
    (fun q' => mul_nonneg (mul_nonneg hε hCA) (hf0 _)) (fun q' => ?_) σ)
    (rdn_lls_prefix_le hα hδ0 hδ1 hαD (mul_nonneg hCA hCω) j k hk)
  change (rdM G T b δ j).ε * rdCA d * f q'.2 ≤ (rdM G T b δ j).ε * (rdCA d * Cω * _)
  calc (rdM G T b δ j).ε * rdCA d * f q'.2 ≤ (rdM G T b δ j).ε * rdCA d *
        (Cω * ((q'.2 : ℝ) + 2) ^ D) := mul_le_mul_of_nonneg_left (hf _) (mul_nonneg hε hCA)
    _ = _ := by ring

/-- **The second (C15) bound for a group**: `D_q ≤ K₂ (2^q)^6 (G^{G[T]}_{≤10·2^q}(v,x))^{1/p}`. -/
theorem rdn_lls_D_second (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 0 < α) {p Cch : ℝ} (hp : 1 < p) (hCch : 0 ≤ Cch)
    (hch : ∀ (L₁ L₂ : List (DescCfg V × ℕ)), (∀ q ∈ L₁ ++ L₂, RdPieceOK G d T q) → ∀ v x : V,
      (∑ z, rdChainK G d L₁ v z * rdChainK G d L₂ x z) ^ p ≤
        Cch ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          SCGreen.greenLe (restr G T) d ((L₁ ++ L₂).map Prod.snd).sum v x)
    {D : ℕ} (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) (hD2 : 2 ≤ D) {Cω : ℝ} (hCω : max Cch 1 ≤ Cω)
    (q : ℕ) :
    rdnLD G T b α δ d A M' j v x q ≤
      (rdCR d ^ 2 * max Cch 1 ^ 3 * 64 * Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) ^ 2) *
        ((2 : ℝ) ^ q) ^ 6 * SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x ^ p⁻¹ := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ0.le j).2.1
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have hcε : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε hCA
  set C' := max Cch 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hCω0 : 0 ≤ Cω := le_trans (by linarith) hCω
  set E₀ := Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) with hE₀
  set g' := SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x ^ p⁻¹ with hg'
  have hg'0 : 0 ≤ g' := Real.rpow_nonneg (rd_greenLe_nonneg _ _ _ _ _) _
  set Kq := C' ^ 3 * ((2 : ℝ) ^ q + 1) ^ 4 * g' with hKq
  have hKq0 : 0 ≤ Kq := by have : (0 : ℝ) ≤ C' := by linarith
                           positivity
  set ι : ℕ → ℝ := fun m => if m ≤ 2 ^ q then (1 : ℝ) else 0 with hι
  have hι0 : ∀ m, 0 ≤ ι m := fun m => by simp only [hι]; split_ifs <;> norm_num
  set W2 : List (ℕ × ℕ) → ℝ := fun σ =>
    (σ.map (fun q' => (rdM G T b δ j).ε * rdCA d * (C' * ((q'.2 : ℝ) + 1) ^ 2))).prod with hW2
  have hW20 : ∀ σ, 0 ≤ W2 σ := fun σ => rdn_lls_prod_nonneg _ (fun q' => by
    have : (0 : ℝ) ≤ C' := by linarith
    positivity) σ
  set Y := (rdCR d ^ 2 * C' ^ 3 * 64 * E₀ ^ 2) * ((2 : ℝ) ^ q) ^ 6 * g' with hY
  have hY0 : 0 ≤ Y := by have : (0 : ℝ) ≤ C' := by linarith
                         positivity
  unfold rdnLD
  refine le_trans (sum_le_sum fun k hk => sum_le_sum fun r hr => ?_)
    (rdn_lls_avg_le hb0 hδ0 hδ1 (fun r => rdCR d ^ 2 *
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₁ ∈ range (Fintype.card V + 1),
        ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₂ ∈ range (Fintype.card V + 1),
          W2 σ₁ * ι m₁ * (W2 σ₂ * ι m₂) * Kq) hY0 ?_)
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun σ₁ _ => sum_le_sum fun m₁ hm₁ => sum_le_sum fun σ₂ _ => sum_le_sum
        fun m₂ hm₂ => ?_) (sq_nonneg _)) hε) (SCClock.ClockData.recordProb_nonneg
          (rdM_valid hb0 hδ0.le j) r)
    exact rdn_lls_term_second hb hδ0.le hp hCch hch hcε r σ₁ m₁ σ₂ m₂
      (Nat.lt_succ_iff.mp (mem_range.mp hm₁)) (Nat.lt_succ_iff.mp (mem_range.mp hm₂)) q
  · intro k hk r hr
    have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hkj : r.length ≤ j + 1 := by
      rw [hlen]; have := mem_range.mp hk; omega
    rw [rdn_lls_fact4]
    have hWs : ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, W2 σ ≤ E₀ := by
      refine rdn_lls_W_le hα hδ0 hδ1 hαD hCω0 (fun l => C' * ((l : ℝ) + 1) ^ 2)
        (fun l => by have : (0 : ℝ) ≤ C' := by linarith
                     positivity) (fun l => ?_) r.length hkj
      have h1 : ((l : ℝ) + 1) ^ 2 ≤ ((l : ℝ) + 2) ^ D := by
        calc ((l : ℝ) + 1) ^ 2 ≤ ((l : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ ≤ ((l : ℝ) + 2) ^ D := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) l]) hD2
      exact mul_le_mul hCω h1 (by positivity) hCω0
    have hcnt := rdn_lls_count_le (Fintype.card V) q
    have hWs0 : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, W2 σ := sum_nonneg fun σ _ => hW20 σ
    have hcnt0 : 0 ≤ ∑ m ∈ range (Fintype.card V + 1), ι m := sum_nonneg fun m _ => hι0 m
    have hprod : ((∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, W2 σ) *
        (∑ m ∈ range (Fintype.card V + 1), ι m)) ^ 2 ≤ (E₀ * ((2 : ℝ) ^ q + 1)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hWs0 hcnt0) (mul_le_mul hWs hcnt hcnt0 (Real.exp_pos _).le) 2
    have hA3 := rdn_lls_alg3 q
    calc rdCR d ^ 2 * (Kq * ((∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, W2 σ) *
          (∑ m ∈ range (Fintype.card V + 1), ι m)) ^ 2)
        ≤ rdCR d ^ 2 * (Kq * (E₀ * ((2 : ℝ) ^ q + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hKq0) (sq_nonneg _)
      _ = (rdCR d ^ 2 * C' ^ 3 * E₀ ^ 2) * ((2 : ℝ) ^ q + 1) ^ 6 * g' := by rw [hKq]; ring
      _ ≤ (rdCR d ^ 2 * C' ^ 3 * E₀ ^ 2) * (64 * ((2 : ℝ) ^ q) ^ 6) * g' := by
          have : (0 : ℝ) ≤ C' := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA3 (by positivity)) hg'0
      _ = Y := by rw [hY]; ring

/-- **The first (C15) bound for a group**: `D_q ≤ C₁ 2^{-qJ₁₅}`. -/
theorem rdn_lls_D_first (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 0 < α)
    {cI CI : ℝ} (hcI : 0 < cI) (hCI : 0 ≤ CI)
    (hI : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c CJ J : ℝ} (hc : 0 < c) (hCJ : 0 ≤ CJ)
    (hblk : ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ, ¬ IsLargeRow G d A M' k x →
      blockInt G d κ x k ≤ CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)))
    {J₁₅ : ℕ} (hJ : α * J = 2 * ((J₁₅ + 6 : ℕ) : ℝ)) {D : ℕ}
    (hαD : α * ((D : ℝ) + 1) ≤ 1 / 2) (hDJ : J₁₅ + 2 ≤ D) {Cω : ℝ}
    (hCω : Real.sqrt (2 * CI) ≤ Cω) (hj0 : Fintype.card V ≤ cutL α δ (j + 1) 0) (q : ℕ) :
    rdnLD G T b α δ d A M' j v x q ≤
      (rdCR d ^ 2 * Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) ^ 2 *
        (Real.sqrt (2 * CI * CJ) * (4 * 2 ^ (J₁₅ + 2)) +
          Real.sqrt (2 * CI * CJ) * Real.sqrt (max ((Nat.factorial (4 * (J₁₅ + 6)) : ℝ) *
            (4 / min c cI) ^ (4 * (J₁₅ + 6))) ((2 : ℝ) ^ (2 * J))) * 2 ^ (J₁₅ + 2) * 4)) *
        (((2 : ℝ) ^ q)⁻¹) ^ J₁₅ := by
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hb v).1
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ0.le j).2.1
  have hCA : 0 ≤ rdCA d := by linarith [one_le_rdCA d]
  have hcε : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε hCA
  set Crow := Real.sqrt (2 * CI) with hCrow
  have hCr0 : 0 ≤ Crow := Real.sqrt_nonneg _
  have hCω0 : 0 ≤ Cω := hCr0.trans hCω
  set Nb := J₁₅ + 6 with hNbdef
  set J' := J₁₅ + 2 with hJ'def
  set Kdec := max ((Nat.factorial (4 * Nb) : ℝ) * (4 / min c cI) ^ (4 * Nb)) ((2 : ℝ) ^ (2 * J))
  have hKdec0 : 0 ≤ Kdec := le_trans (by positivity) (le_max_right _ _)
  set E₀ := Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) with hE₀
  have hE₀0 : 0 ≤ E₀ := (Real.exp_pos _).le
  set Q : ℝ := (2 : ℝ) ^ q / 2 with hQ
  set ι : ℕ → ℝ := fun m => if m ≤ 2 ^ q then (1 : ℝ) else 0 with hι
  have hι0 : ∀ m, 0 ≤ ι m := fun m => by simp only [hι]; split_ifs <;> norm_num
  set aa : ℕ → ℝ := fun m => (((m : ℝ))⁻¹) ^ 2 with haa
  have haa0 : ∀ m, 0 ≤ aa m := fun m => by simp only [haa]; positivity
  set Wa : List (ℕ × ℕ) → ℝ := fun σ =>
    (σ.map (fun q' => (rdM G T b δ j).ε * rdCA d * (Crow * ((q'.2 : ℝ) + 2) ^ J'))).prod
  set Wb : List (ℕ × ℕ) → ℝ := fun σ =>
    (σ.map (fun _ => (rdM G T b δ j).ε * rdCA d * Crow)).prod
  have hWa0 : ∀ σ, 0 ≤ Wa σ := fun σ => rdn_lls_prod_nonneg _ (fun q' => by positivity) σ
  have hWb0 : ∀ σ, 0 ≤ Wb σ := fun σ => rdn_lls_prod_nonneg _ (fun q' => by positivity) σ
  set Ka := Real.sqrt (2 * CI * CJ) * (Q⁻¹) ^ J' with hKa
  set Kb := Real.sqrt (2 * CI * CJ) * Real.sqrt Kdec * (Q⁻¹) ^ (Nb - 4) with hKb
  have hQ0 : 0 < Q := by positivity
  have hKa0 : 0 ≤ Ka := by positivity
  have hKb0 : 0 ≤ Kb := by positivity
  set Y := (rdCR d ^ 2 * E₀ ^ 2 *
        (Real.sqrt (2 * CI * CJ) * (4 * 2 ^ (J₁₅ + 2)) +
          Real.sqrt (2 * CI * CJ) * Real.sqrt Kdec * 2 ^ (J₁₅ + 2) * 4)) *
        (((2 : ℝ) ^ q)⁻¹) ^ J₁₅ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hJcast : α * J = 2 * (Nb : ℝ) := by rw [hJ]
  unfold rdnLD
  refine le_trans (sum_le_sum fun k hk => sum_le_sum fun r hr => ?_)
    (rdn_lls_avg_le hb0 hδ0 hδ1 (fun r => rdCR d ^ 2 *
      ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₁ ∈ range (Fintype.card V + 1),
        ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) r.length, ∑ m₂ ∈ range (Fintype.card V + 1),
          (Wa σ₁ * ι m₁ * (Wa σ₂ * ι m₂) * Ka + Wb σ₁ * aa m₁ * (Wb σ₂ * aa m₂) * Kb)) hY0 ?_)
  · have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hrj : r.length ≤ j := by rw [hlen]; have := mem_range.mp hk; omega
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun σ₁ _ => sum_le_sum fun m₁ hm₁ => sum_le_sum fun σ₂ _ => sum_le_sum
        fun m₂ hm₂ => ?_) (sq_nonneg _)) hε) (SCClock.ClockData.recordProb_nonneg
          (rdM_valid hb0 hδ0.le j) r)
    exact rdn_lls_term_first (J' := J') hd hdeg hb hδ0 hδ1 hα hcI hCI hI hc hCJ hblk
      (by omega : 4 ≤ Nb) hJcast hcε hj0 r hrj σ₁ m₁ σ₂ m₂
      (Nat.lt_succ_iff.mp (mem_range.mp hm₁)) (Nat.lt_succ_iff.mp (mem_range.mp hm₂)) q
  · intro k hk r hr
    have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
    have hkj : r.length ≤ j + 1 := by
      rw [hlen]; have := mem_range.mp hk; omega
    simp only [sum_add_distrib]
    rw [rdn_lls_fact4, rdn_lls_fact4]
    have hl1 : ∀ l : ℕ, (1 : ℝ) ≤ (l : ℝ) + 2 := fun l => by
      have := Nat.cast_nonneg (α := ℝ) l; linarith
    have hWa : ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wa σ ≤ E₀ := by
      refine rdn_lls_W_le hα hδ0 hδ1 hαD hCω0 (fun l => Crow * ((l : ℝ) + 2) ^ J')
        (fun l => by positivity) (fun l => ?_) r.length hkj
      exact mul_le_mul hCω (pow_le_pow_right₀ (hl1 l) hDJ) (by positivity) hCω0
    have hWb : ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wb σ ≤ E₀ := by
      refine rdn_lls_W_le hα hδ0 hδ1 hαD hCω0 (fun _ => Crow)
        (fun l => hCr0) (fun l => ?_) r.length hkj
      calc Crow ≤ Cω := hCω
        _ = Cω * 1 := (mul_one _).symm
        _ ≤ Cω * ((l : ℝ) + 2) ^ D := mul_le_mul_of_nonneg_left (one_le_pow₀ (hl1 l)) hCω0
    have hcnt := rdn_lls_count_le (Fintype.card V) q
    have haas := rdn_lls_inv_sq_sum (Fintype.card V)
    have hWa0' : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wa σ := sum_nonneg fun σ _ => hWa0 σ
    have hWb0' : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wb σ := sum_nonneg fun σ _ => hWb0 σ
    have hc0 : 0 ≤ ∑ m ∈ range (Fintype.card V + 1), ι m := sum_nonneg fun m _ => hι0 m
    have ha0 : 0 ≤ ∑ m ∈ range (Fintype.card V + 1), aa m := sum_nonneg fun m _ => haa0 m
    have h1 : ((∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wa σ) *
        (∑ m ∈ range (Fintype.card V + 1), ι m)) ^ 2 ≤ (E₀ * ((2 : ℝ) ^ q + 1)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hWa0' hc0) (mul_le_mul hWa hcnt hc0 hE₀0) 2
    have h2 : ((∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wb σ) *
        (∑ m ∈ range (Fintype.card V + 1), aa m)) ^ 2 ≤ (E₀ * 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hWb0' ha0) (mul_le_mul hWb haas ha0 hE₀0) 2
    have hA1 := rdn_lls_alg1 q J₁₅
    have hA2 := rdn_lls_alg2 q (Nb - 4) J₁₅ (by omega)
    have hNb4 : Nb - 4 = J₁₅ + 2 := by omega
    rw [hNb4] at hA2
    have hu0 : 0 ≤ (((2 : ℝ) ^ q)⁻¹) ^ J₁₅ := by positivity
    calc rdCR d ^ 2 * (Ka * ((∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wa σ) *
          (∑ m ∈ range (Fintype.card V + 1), ι m)) ^ 2 +
          Kb * ((∑ σ ∈ rdnLSel (rdnLF δ j α) r.length, Wb σ) *
          (∑ m ∈ range (Fintype.card V + 1), aa m)) ^ 2)
        ≤ rdCR d ^ 2 * (Ka * (E₀ * ((2 : ℝ) ^ q + 1)) ^ 2 + Kb * (E₀ * 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hKa0)
            (mul_le_mul_of_nonneg_left h2 hKb0)) (sq_nonneg _)
      _ = rdCR d ^ 2 * E₀ ^ 2 * (Real.sqrt (2 * CI * CJ) *
            ((Q⁻¹) ^ (J₁₅ + 2) * ((2 : ℝ) ^ q + 1) ^ 2) +
          Real.sqrt (2 * CI * CJ) * Real.sqrt Kdec * (Q⁻¹) ^ (J₁₅ + 2) * 4) := by
          rw [hKa, hKb, hNb4]; ring
      _ ≤ rdCR d ^ 2 * E₀ ^ 2 * (Real.sqrt (2 * CI * CJ) *
            (4 * 2 ^ (J₁₅ + 2) * (((2 : ℝ) ^ q)⁻¹) ^ J₁₅) +
          Real.sqrt (2 * CI * CJ) * Real.sqrt Kdec *
            (2 ^ (J₁₅ + 2) * (((2 : ℝ) ^ q)⁻¹) ^ J₁₅) * 4) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA1
            (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2
              (by positivity)) (by norm_num))) (by positivity)
      _ = Y := by rw [hY]; ring

end groups

/-! ## §7. The per-row bound via `dyadic_cs`, and the node -/

section core

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {b : V → ℝ} {α δ : ℝ} {d : ℕ} {A M' : ℝ} {j : ℕ} {v x : V}

/-- **The per-target bound** (clocks.md §5 "By Cauchy–Schwarz on the dyadic sum"): from the two
(C15) bounds of every group, `dyadic_cs` gives
`(rdLL − rdLLp)(v,x)² ≤ C' Σ_{q ≤ |V|} 2^{-8q} G^{G[T]}_{≤10·2^q}(v,x)`. -/
theorem rdn_lls_core (hd : 0 < d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hδ0 : 0 < δ) {Cdy C' J p D₀ : ℝ}
    (hdy : ∀ (n : ℕ) (D g : ℕ → ℝ), (∀ k, 0 ≤ D k) → (∀ k, 0 ≤ g k) →
      (∀ k, D k ≤ Cdy * ((2 : ℝ) ^ k) ^ (-J)) → (∀ k, D k ^ p ≤ Cdy * ((2 : ℝ) ^ k) ^ D₀ * g k) →
        (∑ k ∈ range n, D k) ^ 2 ≤ C' * ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 * g k)
    (h1 : ∀ q, rdnLD G T b α δ d A M' j v x q ≤ Cdy * ((2 : ℝ) ^ q) ^ (-J))
    (h2 : ∀ q, rdnLD G T b α δ d A M' j v x q ^ p ≤
      Cdy * ((2 : ℝ) ^ q) ^ D₀ * SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x) :
    (rdLL G T b α δ j v x - rdLLp G T b α δ d A M' j v x) ^ 2 ≤
      C' * ∑ q ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ q)⁻¹) ^ 8 *
        SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x := by
  have hE := (rdn_lls_E_le (A := A) (M' := M') (v := v) (x := x) hd hdeg hb hδ0.le).trans
    (le_of_eq (rdn_lls_D_sum (G := G) (T := T) (b := b) (α := α) (δ := δ) (d := d) (A := A)
      (M' := M') (j := j) (v := v) (x := x)).symm)
  have hdyq := hdy (Fintype.card V + 1) (fun q => rdnLD G T b α δ d A M' j v x q)
    (fun q => SCGreen.greenLe (restr G T) d (10 * 2 ^ q) v x)
    (fun q => rdn_lls_D_nonneg hb hδ0 q) (fun q => rd_greenLe_nonneg _ _ _ _ _) h1 h2
  calc (rdLL G T b α δ j v x - rdLLp G T b α δ d A M' j v x) ^ 2
      = |rdLL G T b α δ j v x - rdLLp G T b α δ d A M' j v x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ q ∈ range (Fintype.card V + 1), rdnLD G T b α δ d A M' j v x q) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hE 2
    _ ≤ _ := hdyq

theorem rdn_lls_rpow_inv_nat (q n : ℕ) :
    ((2 : ℝ) ^ q) ^ (-(n : ℝ)) = (((2 : ℝ) ^ q)⁻¹) ^ n := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

theorem rdn_lls_second_rpow {X K g p : ℝ} (q : ℕ) (hX : 0 ≤ X) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hp : 0 < p) (h : X ≤ K * ((2 : ℝ) ^ q) ^ 6 * g ^ p⁻¹) :
    X ^ p ≤ K ^ p * ((2 : ℝ) ^ q) ^ (6 * p) * g := by
  have h0 : 0 ≤ K * ((2 : ℝ) ^ q) ^ 6 := by positivity
  calc X ^ p ≤ (K * ((2 : ℝ) ^ q) ^ 6 * g ^ p⁻¹) ^ p := Real.rpow_le_rpow hX h hp.le
    _ = K ^ p * (((2 : ℝ) ^ q) ^ 6) ^ p * (g ^ p⁻¹) ^ p := by
        rw [Real.mul_rpow h0 (Real.rpow_nonneg hg _), Real.mul_rpow hK (by positivity)]
    _ = K ^ p * ((2 : ℝ) ^ q) ^ (6 * p) * g := by
        rw [Real.rpow_inv_rpow hg hp.ne', ← Real.rpow_natCast ((2 : ℝ) ^ q) 6,
          ← Real.rpow_mul (by positivity)]
        norm_num

/-- For `j ≥ |V|^{⌈1/α⌉}` the first cut is beyond every path length: `|V| ≤ cutL_0`
(clocks.md §5: early steps carry no long pieces). -/
theorem rdn_lls_j0 {α δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (N j : ℕ)
    (hj : N ^ ⌈1 / α⌉₊ ≤ j) : N ≤ cutL α δ (j + 1) 0 := by
  unfold cutL
  apply Nat.le_floor
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · rw [h0]; push_cast; exact Real.rpow_nonneg (by positivity) _
  set m := ⌈1 / α⌉₊ with hm
  have hmα : 1 ≤ (m : ℝ) * α := by
    have := Nat.le_ceil (1 / α)
    rw [← hm] at this
    rw [div_le_iff₀ hα] at this
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have e : ((((0 : ℕ) : ℝ) + 1) * δ / ((j + 1 : ℕ) : ℝ)) ^ (-α) =
      (((j + 1 : ℕ) : ℝ) / δ) ^ α := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    simp only [Nat.cast_zero, zero_add, one_mul, inv_div]
  rw [e]
  have hjd : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hNm : ((N ^ m : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ^ m ≤ j + 1)
  calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (N : ℝ) ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hN1 hmα
    _ = ((N : ℝ) ^ m) ^ α := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ = ((N ^ m : ℕ) : ℝ) ^ α := by push_cast; rfl
    _ ≤ (((j + 1 : ℕ) : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hNm hα.le
    _ ≤ (((j + 1 : ℕ) : ℝ) / δ) ^ α := Real.rpow_le_rpow (by positivity) hjd hα.le

end core

/-- **`RdLLsNode` from `intW_sq_le`, `dyadic_cs`, `rdn_chain`** [REST-LLS] (clocks.md §5: "For two long pieces, if the smaller dyadic scale
is `< b^{α/2}/2`, then `bt ≥ √b` and the larger piece gives exponential decay in `√b`. In the other
case the small source row in (C11) gains an arbitrarily large inverse power of `b^{α/2}`. Choose
that cutoff exponent last … the total squared norm of the remaining entries of row `v` on a target
set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"). Constants (P16 rule 1): `c_I, C_I` (`intW_sq_le`),
`p, C_ch` (`rdn_chain`) from `d`; for the rate `c`: `J₁₅ = ⌈(6p+11)/(2−p)⌉`, `D = J₁₅ + 4`,
`α₀ = 1/(2(D+1))`; for `α`: `J = 2(J₁₅+6)/α`; for the `c11` outputs and `δ ∈ (0,1]`: the
constant `C'` of `dyadic_cs` at `(J₁₅, 6p, p, max(C₁, K₂^p))`; per instance `C_n = 0` and
`j₀ = |V|^{⌈1/α⌉}`. Only `H_intW_sq_le`, `H_dyadic_cs`, `H_rdn_chain` are needed. -/
theorem rdn_lls_main {d : ℕ} (hd : 2 ≤ d) (H_intW_sq_le : IntWSqStmt d)
    (H_dyadic_cs : DyadicCSStmt) (H_rdn_chain : RdChainStmt d) : RdLLsNode d := by
  obtain ⟨cI, CI, hcI, hCI, hIall⟩ := H_intW_sq_le
  obtain ⟨p, Cch, hp1, hp2, hCch, hchall⟩ := H_rdn_chain
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  intro c hc
  set J₁₅ : ℕ := ⌈(6 * p + 11) / (2 - p)⌉₊ with hJ₁₅
  set D : ℕ := J₁₅ + 4 with hDdef
  refine ⟨1 / (2 * ((D : ℝ) + 1)), by positivity, fun α hα hαle => ?_⟩
  have hαD : α * ((D : ℝ) + 1) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hαle
    linarith
  set J : ℝ := 2 * ((J₁₅ + 6 : ℕ) : ℝ) / α with hJdef
  have hJ : α * J = 2 * ((J₁₅ + 6 : ℕ) : ℝ) := by rw [hJdef]; field_simp
  refine ⟨J, by positivity, fun A M' C11 CJ hOut => ?_⟩
  obtain ⟨hA, hM', hC11, hCJ, hV', hVcyc, hblock⟩ := hOut
  refine ⟨1, one_pos, le_rfl, fun δ hδ0 hδ1 => ?_⟩
  set Cω : ℝ := Real.sqrt (2 * CI) + max Cch 1 with hCω
  have hCω1 : Real.sqrt (2 * CI) ≤ Cω := by
    have : (0 : ℝ) ≤ max Cch 1 := le_trans zero_le_one (le_max_right Cch 1)
    linarith
  have hCω2 : max Cch 1 ≤ Cω := by linarith [Real.sqrt_nonneg (2 * CI)]
  set C₁ : ℝ := rdCR d ^ 2 * Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) ^ 2 *
        (Real.sqrt (2 * CI * CJ) * (4 * 2 ^ (J₁₅ + 2)) +
          Real.sqrt (2 * CI * CJ) * Real.sqrt (max ((Nat.factorial (4 * (J₁₅ + 6)) : ℝ) *
            (4 / min c cI) ^ (4 * (J₁₅ + 6))) ((2 : ℝ) ^ (2 * J))) * 2 ^ (J₁₅ + 2) * 4) with hC₁
  set K₂ : ℝ := rdCR d ^ 2 * max Cch 1 ^ 3 * 64 *
    Real.exp (2 * 3 ^ (D + 1) * (rdCA d * Cω)) ^ 2 with hK₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by
    have : (0 : ℝ) ≤ max Cch 1 := le_trans zero_le_one (le_max_right Cch 1)
    positivity
  set Cdy := max C₁ (K₂ ^ p) with hCdy_def
  have hCdy : 0 ≤ Cdy := le_trans hC₁0 (le_max_left _ _)
  have hJ15 : 6 * p + 10 < (J₁₅ : ℝ) * (2 - p) := by
    have h := Nat.le_ceil ((6 * p + 11) / (2 - p))
    rw [← hJ₁₅, div_le_iff₀ (by linarith)] at h
    linarith
  obtain ⟨C', hC', hdy⟩ := H_dyadic_cs (J := (J₁₅ : ℝ)) (D₀ := 6 * p) (p := p) (C := Cdy)
    (by linarith) hp2 hJ15 hCdy
  refine ⟨C', hC', ?_⟩
  intro V _ _ P t u hu T b hT hbT v hv hvT U hU
  have hdeg : ∀ w, P.GS.degree w ≤ d + 1 := fun w => P.GS_degree_le w
  have hb : ∀ w, 0 ≤ b w ∧ b w ≤ lamc d := hT.2
  have hI : ∀ (κ : DescCfg V) (x : V), κ.Valid P.GS d x → ∀ (l : ℕ) (f : V → ℝ),
      (∑ z, intRow P.GS d κ x l z * f z) ^ 2 ≤
        CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen P.GS d l x z * f z ^ 2 :=
    fun κ x hκ l f => hIall V P.GS hdeg κ x hκ l f
  have hch : ∀ (L₁ L₂ : List (DescCfg V × ℕ)), (∀ q ∈ L₁ ++ L₂, RdPieceOK P.GS d T q) →
      ∀ v x : V, (∑ z, rdChainK P.GS d L₁ v z * rdChainK P.GS d L₂ x z) ^ p ≤
        Cch ^ ((L₁ ++ L₂).length + 1) * ((L₁ ++ L₂).map (fun q => ((q.2 : ℝ) + 1) ^ 2)).prod *
          SCGreen.greenLe (restr P.GS T) d ((L₁ ++ L₂).map Prod.snd).sum v x :=
    fun L₁ L₂ hok v x => hchall V P.GS hdeg T L₁ L₂ hok v x
  have hblk : ∀ (κ : DescCfg V) (x : V), κ.Valid P.GS d x → ∀ k : ℕ,
      ¬ IsLargeRow P.GS d A M' k x →
        blockInt P.GS d κ x k ≤ CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) *
          ((2 : ℝ) ^ k) ^ (-(2 * J)) := by
    intro κ x hκ k hk
    have := hblock V P.GS hdeg κ x hκ k
    rwa [if_neg hk] at this
  refine ⟨0, (Fintype.card V) ^ ⌈1 / α⌉₊, fun j hj => ?_⟩
  have hj0 := rdn_lls_j0 hα hδ0 hδ1 (Fintype.card V) j hj
  have hHle : restr P.GS T ≤ SCForest.exH P (SCGreen.barePath P u) := by
    intro x y h
    exact ⟨h.1, (mem_sdiff.mp (hT.1 h.2.1)).2, (mem_sdiff.mp (hT.1 h.2.2)).2⟩
  have hx : ∀ x : V, (rdLL P.GS T b α δ j v x - rdLLp P.GS T b α δ d A M' j v x) ^ 2 ≤
      C' * ∑ q ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ q)⁻¹) ^ 8 *
        SCGreen.greenLe (restr P.GS T) d (10 * 2 ^ q) v x := by
    intro x
    refine rdn_lls_core hd0 hdeg hb hδ0 hdy (fun q => ?_) (fun q => ?_)
    · have h1 := rdn_lls_D_first (G := P.GS) (T := T) (b := b) (α := α) (δ := δ) (d := d)
        (A := A) (M' := M') (v := v) (x := x) (j := j) hd1 hdeg hb hδ0
        hδ1 hα hcI hCI hI hc hCJ hblk hJ hαD (by omega) hCω1 hj0 q
      rw [rdn_lls_rpow_inv_nat]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have h2 := rdn_lls_D_second (G := P.GS) (T := T) (b := b) (α := α) (δ := δ) (d := d)
        (A := A) (M' := M') (v := v) (x := x) (j := j) hb hδ0 hδ1 hα
        hp1 hCch hch hαD (by omega) hCω2 q
      have h3 := rdn_lls_second_rpow q (rdn_lls_D_nonneg (G := P.GS) (T := T) (α := α)
        (A := A) (M' := M') (j := j) (v := v) (x := x) hb hδ0 q) hK₂0
        (rd_greenLe_nonneg _ _ _ _ _) (by linarith) h2
      exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (by positivity) _)) (rd_greenLe_nonneg _ _ _ _ _))
  calc ∑ x ∈ U, (rdLL P.GS T b α δ j v x - rdLLp P.GS T b α δ d A M' j v x) ^ 2
      ≤ ∑ x ∈ U, C' * ∑ q ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ q)⁻¹) ^ 8 *
          SCGreen.greenLe (restr P.GS T) d (10 * 2 ^ q) v x := sum_le_sum fun x _ => hx x
    _ ≤ ∑ x ∈ U, C' * ∑ q ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ q)⁻¹) ^ 8 *
          SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ q) v x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (SCGreen.greenLe_mono_graph hHle _ v x) (by positivity)) hC'
    _ = C' * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x := by
        rw [← mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [mul_sum]
    _ = _ := by rw [zero_div, add_zero]

/-- **Node `rdn_lls`** with the signature of `frozen/scclkrows/plan2/PlanSigs2.lean:65`
(verbatim); only `H_intW_sq_le`, `H_dyadic_cs`, `H_rdn_chain` are used (`rdn_lls_main`). -/
theorem rdn_lls {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_dyadic_cs : DyadicCSStmt)
    (H_rdn_intwpow : RdIntWPowStmt d)
    (H_rdn_chain : RdChainStmt d) : RdLLsNode d :=
  rdn_lls_main hd H_intW_sq_le H_dyadic_cs H_rdn_chain

/-- The node under the prover-task name (same statement). -/
theorem rdn_lls_proof {d : ℕ} (hd : 2 ≤ d)
    (H_covpoint : CovPointStmt d)
    (H_mrow_sq_le : MrowSqStmt d)
    (H_mrow_allLen : MrowAllLenStmt d)
    (H_intW_sq_le : IntWSqStmt d)
    (H_firstHolder : FirstHolderStmt d)
    (H_dyadic_cs : DyadicCSStmt)
    (H_rdn_intwpow : RdIntWPowStmt d)
    (H_rdn_chain : RdChainStmt d) : RdLLsNode d :=
  rdn_lls hd H_covpoint H_mrow_sq_le H_mrow_allLen H_intW_sq_le H_firstHolder H_dyadic_cs
    H_rdn_intwpow H_rdn_chain

end NP
end SCClkRows
end CritFPTAS
