import CritFPTAS.klakitDefsLA
import CritFPTAS.klakitDefsEnum
import CritFPTAS.KEnum
import CritFPTAS.klakitN_aggQ_grid
import CritFPTAS.klakitN_contrCertOfLDLM_time_le
import CritFPTAS.klakitN_contrCertOfLDL_bits
import CritFPTAS.klakitN_dartsQM_time_le
import CritFPTAS.klakitN_effKeysAtLM_time_le
import CritFPTAS.klakitN_effKeysAtListM_time_le
import CritFPTAS.klakitN_effKeysListM_time_le
import CritFPTAS.klakitN_gramDefect_bits
import CritFPTAS.klakitN_invQM_time_le
import CritFPTAS.klakitN_invQ_bits
import CritFPTAS.klakitN_invQ_unitLower
import CritFPTAS.klakitN_invQ_unitUpper
import CritFPTAS.klakitN_ldlFac_bits
import CritFPTAS.klakitN_ldlInv_bits
import CritFPTAS.klakitN_ldlInv_of_lev
import CritFPTAS.klakitN_ldlLev_bits
import CritFPTAS.klakitN_ldlQM_time_inv
import CritFPTAS.klakitN_ldlWit_grid
import CritFPTAS.klakitN_length_effKeysAtList_le
import CritFPTAS.klakitN_length_effKeysList_le
import CritFPTAS.klakitN_length_pastTypesL_le
import CritFPTAS.klakitN_projRankOneM_time_le
import CritFPTAS.klakitN_projRankOne_bits
import CritFPTAS.klakitN_shrinkRoundM_time_le
import CritFPTAS.klakitN_shrinkRound_isContrQ
import CritFPTAS.klakitN_sqrtHiRelM_time_le
import CritFPTAS.klakitN_sqrtHiRel_bracket
import CritFPTAS.klakitN_sqrtM_time_le
import CritFPTAS.klakitN_valQM_time_le
import CritFPTAS.klakitN_valQ_grid
import CritFPTAS.klakitN_valRepQM_time_le

/-!
# klakit: the assembly (K-LA and K-ENUM kit, v1)

Obligation `klakit` (COMPUTABLE-SIMPLIFIED §3 Step 2); design log
`formalization/reports/KLA-design.md` §12.6a (assembly plan) and §12.11 (assembly log).  Written by
the round-1 assembler.

This file restates **verbatim** (docstrings included; only the line `sorry` of each frozen
statement is replaced by `exact <proof>`) the 24 frozen node statements of the K-LA skeleton
`KLANodes.lean` (sha256 `34908a94…5bcc`), the 7 of the K-ENUM skeleton `KEnumNodes.lean`
(sha256 `8c3f47da…ac8a`), and the 2 targets of the template `KLA.lean` (sha256 `9ca37d8b…89da`,
statements and proofs verbatim), with the skeletons' `open`s and section variable lines.  It never
imports the templates.  Each node is proved by its node theorem `CritFPTAS.KLA.N.<node>` /
`CritFPTAS.KEnum.N.<node>` (file `klakitN_<node>.lean`), applied to the already assembled nodes it
may assume, in topological order of the `may_assume` graph:
`ldlInv_of_lev ← ldlWit_grid, ldlFac_bits`; `ldlInv_bits ← ldlLev_bits, ldlInv_of_lev`;
`contrCertOfLDL_bits ← ldlInv_bits, gramDefect_bits`; `contrCertOfLDLM_time_le ← ldlQM_time_inv,
ldlInv_bits` (its prover proved the `gramDefect` entry bound inline, so it does not take
`gramDefect_bits`); `valQM_time_le ← aggQ_grid`; `valQ_grid ← aggQ_grid`; `valRepQM_time_le ←
valQM_time_le, valQ_grid`; `length_effKeysAtList_le ← length_pastTypesL_le`;
`length_effKeysList_le ← length_effKeysAtList_le`; `effKeysAtLM_time_le ← length_pastTypesL_le`;
`effKeysAtListM_time_le`, `effKeysListM_time_le ← dartsQM_time_le, effKeysAtLM_time_le`.  The
declaration order below is this topological order (it differs from the skeletons' order, where
four statements precede the nodes they assume); every statement block is unchanged.

**Status.** Every statement of this file is **[PROVED]**, without `sorry`: the `[STATED]` labels in
the docstrings below are copied verbatim from the templates and refer to them.  The obligation's
other targets are sorry-free where they are: the eight v0 targets in `klakitDefsLA.lean`, the three
(A3) list targets in `KEnum.lean`.
-/

namespace CritFPTAS.KLA

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-! ## K-LA nodes: Bareiss bits, time, inverse, K-PROJ, K-SQRT, K-CERT -/

/-- **[STATED] (v1, sub-node LEV of `ldlInv_bits`) Level entries** (source: "`ldlQ_bits`
(Bareiss)", COMPUTABLE-SIMPLIFIED §3 Step 2; old `Walks/SolveBits.lean`: "an entry of a level
with `q` earlier pivots is (minor of size `q+1`)/(minor of size `q`)"): every entry of every
recursion level of `ldlQ` (`LDLLev`) has polynomial size.  Plan (report §12.5): the levels of
`ldlQ` are levels of the old `solve` (the same `schur` on a nonzero pivot, the same `submatrix`
skip on a zero pivot), so `Walks.Solve.elimInv_size` at `y = 0` (with `scaled_denProd`,
`size_denProd_le`, `solveSize_le`) gives it by an induction that forgets the right-hand side. -/
theorem ldlLev_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLLev ((n + s + 2) ^ C) n S := by
  exact CritFPTAS.KLA.N.ldlLev_bits

/-- **[STATED] (v1, sub-node WIT of `ldlInv_bits`) The witness on one grid** (source: "**Main new
risk:** the Bareiss bit bounds of the elimination witness", COMPUTABLE-SIMPLIFIED §3 Step 2): if
every level entry has `sizeQ ≤ σ`, all entries of the negative direction returned by `ldlQ` lie on
one grid `1/D`, with `D` and the magnitudes at most `2^{(n+σ+2)^C}`.  Plan (report §12.5):
induction along `ldlQ`; base `e₀` (grid `1`) or `zeroWit` (grid `2·|num a|·den a·den c`); a skip
keeps the grid; a pivot lift `x₀ = −(Σ_l S0(l+1)·x'_l)/p` multiplies the grid by
`(∏_l den S0(l+1))·num p` and the magnitude bound by `n·2^{2σ}` (old `OnGrid.mul`,
`OnGrid.list_sum`, `OnGrid.of_dvd`, `OnGrid.mono`). -/
theorem ldlWit_grid :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ), LDLLev σ n S →
      ldlQ n S = .neg x →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((n + σ + 2) ^ C) ∧
        ∀ i, CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((n + σ + 2) ^ C)) (x i) := by
  exact CritFPTAS.KLA.N.ldlWit_grid

/-- **[STATED] (v1, sub-node FAC of `ldlInv_bits`) The factors** (source: "`ldlQ_bits`
(Bareiss)"): if every level entry has `sizeQ ≤ σ`, every entry of the returned factors has
`sizeQ ≤ 2σ + 2` (an entry of `L` is `1`, `0` or a multiplier `S(i+1)0/S00` of a level, an entry
of `D` is a pivot or `0`; `sizeQ_div_le`). -/
theorem ldlFac_bits : ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
    (D : Fin n → ℚ), LDLLev σ n S → ldlQ n S = .psd L D →
    (∀ i j, sizeQ (L i j) ≤ 2 * σ + 2) ∧ ∀ i, sizeQ (D i) ≤ 2 * σ + 2 := by
  exact CritFPTAS.KLA.N.ldlFac_bits

/-- **[STATED] (v1, sub-node INV of `ldlInv_bits`) From level entries to the full invariant**
(source: "`ldlQ_bits` (Bareiss)"; `LDLInv` is what the time node `ldlQM_time_inv` consumes): level
entries of size `≤ σ` give `LDLInv` with a polynomial bound.  Plan (report §12.5): induction along
`LDLLev`; outputs by `ldlFac_bits` and `ldlWit_grid` (`OnGrid.sizeQ_le`); the suffix sums
`Σ_{l ≥ j} S0(l+1)·x'_l`, `x'` the witness of `schur S` (`ldlWit_grid` there), lie on the grid
`(∏_l den S0(l+1))·D` (`OnGrid.mul`, `OnGrid.drop_sum`); `LDLInv.mono`. -/
theorem ldlInv_of_lev :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLLev σ n S →
      LDLInv ((n + σ + 2) ^ C) n S := by
  exact CritFPTAS.KLA.N.ldlInv_of_lev ldlWit_grid ldlFac_bits

/-- **[STATED] Bareiss bit bounds** (source: "`ldlQ_bits` (Bareiss)" and "**Main new risk:** the
Bareiss bit bounds of the elimination witness. Remote `H/LdlSize` bounds a different witness",
COMPUTABLE-SIMPLIFIED §3 Step 2; learner.md Lemma 10 "The bit lengths are polynomial by
Bareiss/Hadamard").  Plan (report §5): level entries, pivots and multipliers by the old
`LevelOf` machinery (`LevelOf.pivot`, `LevelOf.submatrix`, `LevelOf.den_entries`, `minor_scaled`,
`scaled_denProd`); the lifted witness satisfies `(S x)_r = 0` on the pivot rows and is supported on
the pivot rows and the one or two base coordinates, so by Cramer (`solve_cramer` pattern) its
entries are ratios of minors times the base entries; suffix sums by a common denominator. -/
theorem ldlInv_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLInv ((n + s + 2) ^ C) n S := by
  exact CritFPTAS.KLA.N.ldlInv_bits ldlLev_bits ldlInv_of_lev

/-- **[STATED] Time of the mirror under the size invariant** (the analogue of the old
`solveM_time_le`; source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2, and the
TimeM bit model "every rational operation is charged `(sizeQ a + sizeQ b + 1)²`").  Plan: induction
on `n` as in `solveM_time_le`, with the old piece bounds `multM_time`, `schurM_time`, `dotM_time`,
`subM_time`, `consM_time`, `findL_time_le`, `tabM_time_le`; per level `O(n³ + n² σ²)`. -/
theorem ldlQM_time_inv :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLInv σ n S →
      (ldlQM n S).time ≤ (n + σ + 2) ^ C := by
  exact CritFPTAS.KLA.N.ldlQM_time_inv

/-- **[STATED]** Time of the inverse: `n` solves and two table copies. -/
theorem invQM_time_le :
    ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (invQM n A).time ≤ (n + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.invQM_time_le

/-- **[STATED] (v1, statement review P4) Inverse of a unit lower-triangular matrix** (source:
contact.md §5.1 "core `Ĉ_{j,κ} ← round( D̂_j L_j^{-1} Γ̃_{j,κ} L_{j−1}^{-T} D̂_{j−1} )`"; learner.md
Lemma 13 "Put `B̃ := B L^{-T} diag(1/s)`"): `invQ` inverts the unit lower-triangular factor of
`ldlQ` (which is neither positive definite nor symmetric, so `invQ_mul` does not apply).  Plan:
every pivot is `1` and `schur L = L.submatrix Fin.succ Fin.succ`, so `solveQ` solves `L x = y` by
induction (`Walks.Solve.solve_succ_of_ne`, `pivot_row_zero`, `pivot_row_succ`); then as in
`invQ_mul`. -/
theorem invQ_unitLower {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (h1 : ∀ i, L i i = 1)
    (h0 : ∀ i j, i < j → L i j = 0) : L * invQ n L = 1 := by
  exact CritFPTAS.KLA.N.invQ_unitLower L h1 h0

/-- **[STATED] (v1, statement review P4) Inverse of a unit upper-triangular matrix** (the
transposed factor `Lᵀ` of the same sources).  Same plan: `schur U = U.submatrix Fin.succ Fin.succ`,
because the first column of `U` below the pivot is `0`. -/
theorem invQ_unitUpper {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (h1 : ∀ i, U i i = 1)
    (h0 : ∀ i j, j < i → U i j = 0) : U * invQ n U = 1 := by
  exact CritFPTAS.KLA.N.invQ_unitUpper U h1 h0

/-- **[STATED] (v1, statement review P6) Bits of the inverse** (source: K-LDL row "solve/inverse,
Bareiss bit bounds", COMPUTABLE-SIMPLIFIED §2): for every matrix (no definiteness), every entry of
`invQ n A` has polynomial size.  Plan: `solveQ_grid` (old `solve_grid`) on the unit vectors (entry
sizes `≤ 2`), `OnGrid.sizeQ_le`, and a polynomial bound on `solDen`. -/
theorem invQ_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.invQ_bits

/-- **[STATED]** Time of the projector update. -/
theorem projRankOneM_time_le :
    ∃ C : ℕ, ∀ (n s : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ s) → (∀ i, sizeQ (b i) ≤ s) →
      (projRankOneM Q b).time ≤ (n + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.projRankOneM_time_le

/-- **[STATED] (v1, statement review P6) Bits of one projector update** (source: K-PROJ row
"`Q − bbᵀ/‖b‖²`", COMPUTABLE-SIMPLIFIED §2).  **Iterating this one-step bound is exponential in the
number of updates** (compress.md §4.4: "naive bit bounds grow geometrically with `i`"); SEL-HS must
use the closed form `Q_k = Q₀ − Σ_i b_i b_iᵀ/‖b_i‖²` with exactly orthogonal rounded `b_i` (report
§12.1, P6 handoff). -/
theorem projRankOne_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ),
      (∀ i j, sizeQ (Q i j) ≤ s) → (∀ i, sizeQ (b i) ≤ s) →
      ∀ i j, sizeQ (projRankOne Q b i j) ≤ (n + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.projRankOne_bits

/-- **[STATED]** Time of the upper and relative brackets. -/
theorem sqrtM_time_le :
    ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C := by
  exact CritFPTAS.KLA.N.sqrtM_time_le

/-- **[STATED] (v1, statement review P6) Relative upper brackets** (source: learner.md Lemma 13
"`Δ_k ≤ s_k² ≤ Δ_k/(1−τ)` (upper brackets)"; T4 "rational brackets `s_-² ≤ q ≤ s_+²` within
relative `τ`"). -/
theorem sqrtHiRel_bracket {x τ : ℚ} (hx : 0 < x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    x ≤ sqrtHiRel x τ ^ 2 ∧ (1 - τ) * sqrtHiRel x τ ^ 2 ≤ x := by
  exact CritFPTAS.KLA.N.sqrtHiRel_bracket hx hτ hτ1

/-- **[STATED] (v1, statement review P6)** Time of the relative upper bracket. -/
theorem sqrtHiRelM_time_le :
    ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiRelM x τ).time ≤ (s + 2) ^ C := by
  exact CritFPTAS.KLA.N.sqrtHiRelM_time_le

/-- **[STATED] (v1 helper node, shared by `contrCertOfLDL_bits` and `contrCertOfLDLM_time_le`)
Entries of `1 − AᵀA`** (source: learner.md Lemma 10 "The bit lengths are polynomial by
Bareiss/Hadamard"): polynomial size, by clearing the denominators of the two columns (old
`OnGrid.mul`, `OnGrid.list_sum`). -/
theorem gramDefect_bits :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (gramDefect A i j) ≤ (r + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.gramDefect_bits

/-- **[STATED]** Bits of the certificate (learner.md Lemma 10: "[RIGOROUS algebra; SKETCH bits]
The bit lengths are polynomial by Bareiss/Hadamard"). Plan: entries of `gramDefect A` by clearing
denominators (old `sumSz`), then `ldlInv_bits`. -/
theorem contrCertOfLDL_bits :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.contrCertOfLDL_bits ldlInv_bits gramDefect_bits

/-- **[STATED]** Time of the certificate. -/
theorem contrCertOfLDLM_time_le :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (contrCertOfLDLM A).time ≤ (r + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.contrCertOfLDLM_time_le ldlQM_time_inv ldlInv_bits

/-- **[STATED] Shrink-and-round keeps a contraction** (compress.md §4.7: "`‖F_κ‖ ≤ (1−κ₀)(1 + 3ε_B)
+ D/N_o ≤ 1` when `3ε_B + D/N_o ≤ κ₀/2`"): if `‖A‖ ≤ 1 + β` and `(1 − γ)(1 + β) + r/N ≤ 1` then the
rounded matrix is a rational contraction (hence certified by `contrCertOfLDL_complete`). -/
theorem shrinkRound_isContrQ {r : ℕ} (γ β : ℚ) {N : ℕ} (hN : 1 ≤ N) (hγ : γ ≤ 1)
    (A : Matrix (Fin r) (Fin r) ℚ) (hA : ‖ratOp A‖ ≤ 1 + β)
    (hsum : (1 - γ) * (1 + β) + r / N ≤ 1) : IsContrQ (shrinkRound γ N A) := by
  exact CritFPTAS.KLA.N.shrinkRound_isContrQ γ β hN hγ A hA hsum

/-- **[STATED]** Time of shrink-and-round. -/
theorem shrinkRoundM_time_le :
    ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.shrinkRoundM_time_le

/-! ## K-EVAL nodes -/

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[STATED] (v1, sub-node of `valQM_time_le`, `valQ_grid`) The aggregates on one grid** (source:
the v0 plan of `valQM_time_le`, report §4: "aggregates of layer `j` share the denominator
`D_f D_u (D_C D_A)^j` (clearing, old `OnGrid`/`sumL_time_grid`)"): all aggregates of the layers
`j ≤ t` lie on one grid `1/D`, with `D` and the magnitudes at most `2^{X^C}`,
`X = o.size + t + w + s + 2`. -/
theorem aggQ_grid :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k) := by
  exact CritFPTAS.KLA.N.aggQ_grid

/-- **[STATED]** Time of the rational evaluator: polynomial in the objective size, the level, the
width and the entry sizes of the data (exact rationals: the aggregate sizes grow linearly in `t`,
by clearing denominators). -/
theorem valQM_time_le :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      (valQM o t A u v).time ≤ (o.size + t + w + s + 2) ^ C := by
  exact CritFPTAS.KLA.N.valQM_time_le aggQ_grid

/-- **[STATED] (v1; consumed by `valRepQM_time_le`) The value on one grid** (source: K-EVAL row
"`valQ`: exact rational `valT`/`agg`", COMPUTABLE-SIMPLIFIED §2): `valQ` lies on a grid `1/D` with
`D` and the magnitude at most `2^{X^C}` (from `aggQ_grid`: the grid of `v`, `e` and the aggregates). -/
theorem valQ_grid :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((o.size + t + w + s + 2) ^ C))
          (valQ o t A u v) := by
  exact CritFPTAS.KLA.N.valQ_grid aggQ_grid

/-- **[STATED] (v1, statement review P5) Time of the mixture evaluator** (source: "Mirrors for all
of them", COMPUTABLE-SIMPLIFIED §3 Step 2; v0 gave `valRepQM` a value theorem but no time bound):
polynomial in the objective size, the level and the mixture size, times the declared price `ce + 1`
of one key comparison (`matM`). -/
theorem valRepQM_time_le :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) (ce : ℕ),
      (valRepQM ce o t y).time ≤ (ce + 1) * (o.size + t + y.size + 2) ^ C := by
  exact CritFPTAS.KLA.N.valRepQM_time_le valQM_time_le valQ_grid

end Eval

end CritFPTAS.KLA

/-! ## The two K-LA targets (statements, docstrings and proofs verbatim from `KLA.lean`, under its
own `open`s) -/

namespace CritFPTAS.KLA

open Matrix
open CriticalCounting.Ising.Cost

/-- **Target `ldlQ_bits`** (source: "`ldlQ_bits` (Bareiss)"): every rational of the output has
bit size polynomial in the dimension and the input entry size. -/
theorem ldlQ_bits :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C) := by
  obtain ⟨C, hC⟩ := ldlInv_bits
  exact ⟨C, fun n s S hs => ldlInv_allQ (hC n s S hs)⟩

/-- **Target `ldlQM_time_le`** (source: "Mirrors for all of them"; each mirror with
`xM_time_le`): the mirror's time is polynomial in the dimension and the input entry size. -/
theorem ldlQM_time_le :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQM n S).time ≤ (n + s + 2) ^ C := by
  obtain ⟨C₁, h₁⟩ := ldlQM_time_inv
  obtain ⟨C₂, h₂⟩ := ldlInv_bits
  exact ⟨(C₂ + 2) * C₁, fun n s S hs =>
    (h₁ n _ S (h₂ n s S hs)).trans (pow_compose_le C₁ C₂ n s)⟩

end CritFPTAS.KLA

/-! ## K-ENUM nodes -/

namespace CritFPTAS.KEnum

open Finset

section Darts

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[STATED] (v1 helper node, shared by `length_effKeysAtList_le` and `effKeysAtLM_time_le`)
Past types per vertex** (cf. `qEff d = 1 + (d + 2)·|Letter d|`, AlgTSpec): the listed darts into
`a` are at most `d + 2` (`dartsQ_nodup`, `dartsQ_subset`, `LOT.mem_darts`, `GS_degree_le`), so at
most `qEff d` effective past types are listed. -/
theorem length_pastTypesL_le [Fintype V] (P : DirectedProblem V d) (n : ℕ) (a : V) :
    (pastTypesL (lettersQ d) (dartsQ P n) a).length ≤ qEff d := by
  exact CritFPTAS.KEnum.N.length_pastTypesL_le P n a

/-- **[STATED]** Time of the dart list: `n` rounds, each over at most `|S|(d+2)` darts, `d` slot
reads and membership queries per dart, and one deduplication of `≤ |S|(d+2)(d+1)` darts. -/
theorem dartsQM_time_le (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ),
      P.S.card ≤ n → (dartsQM P ce n).time ≤ (ce + 1) * (n + 2) ^ C := by
  exact CritFPTAS.KEnum.N.dartsQM_time_le d

/-- **[STATED] (v1, statement review P6) The number of keys of one layer** (the per-layer form of
`length_effKeysList_le`): at most `|S|(d+2)·d!d·N^k·q^{km}`, `q = qEff d`. -/
theorem length_effKeysAtList_le [Fintype V] (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (j N m : ℕ)
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m) :
    (effKeysAtList P n sE j).length ≤
      (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) := by
  exact CritFPTAS.KEnum.N.length_effKeysAtList_le length_pastTypesL_le P n sE j N m hN hm

/-- **[STATED]** The number of enumerated keys (cf. `LOT.card_effKeys_le`): with support lists of
length `≤ N` and tuples of length `≤ m`, at most `t·|S|(d+2)·d!d·N^k·q^{km}`, `q = qEff d`. -/
theorem length_effKeysList_le [Fintype V] (P : DirectedProblem V d) (n : ℕ)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t N m : ℕ)
    (hN : ∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) (hm : 𝔗.TupleLenLE m) :
    (effKeysList P n sE t).length ≤
      t * (P.S.card * (d + 2)) * (d.factorial * d) * (N ^ 𝔗.k * qEff d ^ (𝔗.k * m)) := by
  exact CritFPTAS.KEnum.N.length_effKeysList_le length_effKeysAtList_le P n sE t N m hN hm

/-- **[STATED] (v1, sub-node of `effKeysListM_time_le` and `effKeysAtListM_time_le`) Time of one
layer of keys**, on the canonical dart and letter lists: polynomial in
`n·N^k·q^{km} + n + m + k` and the price `ce` (with `n ≥ |S|`). -/
theorem effKeysAtLM_time_le (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtLM ce (lettersQ d) (dartsQ P n) sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C := by
  exact CritFPTAS.KEnum.N.effKeysAtLM_time_le d length_pastTypesL_le

/-- **[STATED] (v1, statement review P6) Time of the per-layer key list.** -/
theorem effKeysAtListM_time_le (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (j N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysAtListM P ce n sE j).time ≤
        (ce + 1) * (n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + m + 𝔗.k + 2) ^ C := by
  exact CritFPTAS.KEnum.N.effKeysAtListM_time_le d (dartsQM_time_le d) (effKeysAtLM_time_le d)

/-- **[STATED]** Time of the key list, polynomial in the enumeration bound
`E = t·n(d+2)·d!d·N^k·q^{km}` (with `n ≥ |S|`) and the price `ce`. -/
theorem effKeysListM_time_le (d : ℕ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ce n : ℕ)
      (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t N m : ℕ), P.S.card ≤ n →
      (∀ i j p c ℓ, (sE.L i j p c ℓ).length ≤ N) → 𝔗.TupleLenLE m →
      (effKeysListM P ce n sE t).time ≤
        (ce + 1) * (t * n * N ^ 𝔗.k * qEff d ^ (𝔗.k * m) + n + t + m + 𝔗.k + 2) ^ C := by
  exact CritFPTAS.KEnum.N.effKeysListM_time_le d (dartsQM_time_le d) (effKeysAtLM_time_le d)

end Darts

end CritFPTAS.KEnum
