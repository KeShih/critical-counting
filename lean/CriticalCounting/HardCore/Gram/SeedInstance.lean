import CriticalCounting.HardCore.Gram.Piece
import CriticalCounting.HardCore.Gram.SeedFactor
import CriticalCounting.HardCore.Seeds.Reset

/-!
# The finite record measures `ν_t` of §2 on seed records

Paper, §2, "Finite measures instead of a semidefinite program":

> "Let `µ_t` be the live subprobability at time `t`. Conditional on its path draw the current
> seeds, and for each live next slot draw one independent vector of next-time seeds given the
> extended path, shared by all pulls through that slot. Split by the live-slot pattern `b`. … On
> each piece list all current base tests, all next base tests pulled to live slots, and their
> formal pair products. For `S = 1 + (h+1) log(n+2) + L` and any prescribed `A > 0` we can produce
> finite positive subprobabilities `ν_{t,b}` on actual records, matching the Gram of this list
> under `µ_{t,b}` entrywise within `e^{−AS}`, in time `e^{O_{∆,A}(S)}`. … we can compute the mean
> of the vector `Φ` of all Gram entries on a single record, set to zero off the piece, also
> conditional on a prescribed nominal prefix … first fixing the path one slot at a time, then the
> conditionally independent seeds. … Retain each chosen record in the piece with mass `1/M`,
> dropping zeros outside it."

This file is deliverable (d): the instance of `Piece.lean` on the seed records of
`Seeds/Records.lean`, producing `ν_t` with the field `gram_list` of `Product.StepInputs` (hence
`gram_cur`, `gram_pull` of `RegressionRun`) and mass `≤ 1`.

## Definitions

* `gramFullLaw H t`: the full record law at time `t` (current seeds by the seed law, next-time
  vectors by `kap`, live or not) — a probability law (`sum_gramFullLaw`).
* `gramPiece b`: the indicator of the piece "live, with live-slot pattern `b`"; then
  `seedMu t = Σ_b gramFullLaw t · gramPiece b` (`seedMu_eq_sum_gramPiece`).
* `gramKey t i`: the decisions per record, in the paper's order: the nominal path positions
  `X_0, …, X_t` (one slot at a time), then the current seeds, then the next-time seeds of each
  slot; `gramKeyCount d t = (t + 1) + 2^{padExp t} + d 2^{padExp (t+1)}` (`O(n)` decisions).
  They determine a time-`t` record (`gramKey_sep`).
* `gramList φ φ'`: the list of §2 (`1`, current tests `φ`, next tests `φ'` pulled through each
  slot, and their formal pair products): `pairList (stepList seedPull φ φ')`.
* `GramOracle t φ φ' b orc η` (**the oracle hypothesis**, Appendix A): for every prefix of at
  most `gramKeyCount d t` decisions with positive probability under the full record law, and every
  Gram index `(A, A')`, `orc` is within `η` of the conditional mean of `1_{piece b} ψ_A ψ_{A'}`.
* `gramMeasure t φ φ' orc M η`: the greedy records of every piece retained with mass `1/M`,
  merged over the `2^d` patterns by `Product.guardedMerge`.

## Main result

`gramMeasure_spec`: for `t ≤ H`, tests bounded by one and `η`-accurate oracles, `ν_t` is
nonnegative, has mass `≤ 1`, and

`|gram µ_t (gramList φ φ') A A' − gram ν_t (gramList φ φ') A A'| ≤ gramTol d ι M t η`,
`gramTol = 2 · 2^d · √((4D + 2 innerErr)/M)`, `D = |idx|²` — exactly the field `gram_list` of
`Product.StepInputs (seedMu t) _ ν_t (seedPull) φ φ' …` with `εG = gramTol`, `m = 1`.
`gramMeasure_uniform`, `gramMeasures_spec` (**the interface for the end-to-end lane**): for all
`t < H` at once, with the uniform `εG = gramTol d ι M H η` (`gramTol_mono`), in the form of the
arguments `ν`, `hν`, `hm` (`m = 1`) and `StepInputs.gram_list` of `regressionOfSeedTargets`; `gramMeasure_cur_pull`: the fields
`gram_cur`, `gram_pull` of `RegressionRun`.
`gramTol_le`: with `η ≤ 1`, `2 M D (3n+1) η ≤ 1` (`n = gramKeyCount d t`) the tolerance is at
most `2^{d+1} √((4D + 2)/M)`.  `gramOracle_exact`, `gramTol_zero`: the exact conditional means
satisfy the oracle hypothesis with `η = 0`, tolerance `2^{d+1} √(4D/M)` (non-vacuity).

## Deviations

* No cost model: the oracle is a hypothesis about accuracy only.  Its existence is trivial (the
  exact conditional means are `0`-accurate); the content of Appendix A is that it is computable in
  time `e^{O(S)}`, and `SeedFactor.lean` proves the structural input (literal factors of arity
  `≤ 3` on the path) for base tests of one seed vector.  Live status and the inclusion–exclusion
  over failed slots are not formalized.
* Records carry next-time vectors for every slot (dead slots use the unconditional law and are
  never pulled), so all pieces live on one record space with one full law; `µ_{t,b} =
  gramFullLaw t · gramPiece b`.
* The merged measure is `guardedMerge` (normalized by `1 + 2^d ε`, mass `≤ 1`), not the bare
  sum `Σ_b ν_{t,b}`; the tolerance doubles.
* Tests `φ, φ'` are arbitrary functions bounded by one (the paper's base tests are indicators).
-/

noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting

namespace PortNumbering

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-! ### The full record law and the pieces -/

/-- The full record law at time `t`: current seeds by the seed law and next-time vectors by
`kap` (live or not). -/
def gramFullLaw (H t : ℕ) (ω : P.SRecAll s H) : ℝ :=
  if (ω.1 : ℕ) = t then P.wS s ω.1 ω.2.1 * ∏ k, P.kap s ω.1 ω.2.1 k (ω.2.2 k) else 0

lemma gramFullLaw_nonneg (H t : ℕ) (ω : P.SRecAll s H) : 0 ≤ P.gramFullLaw s H t ω := by
  unfold gramFullLaw
  split_ifs
  · exact mul_nonneg (Seeds.pmass_nonneg (fun j b => (Seeds.seedLaw_pos _ _ j b).le) _)
      (Finset.prod_nonneg fun k _ => P.kap_nonneg s _ _ _ _)
  · exact le_refl _

/-- The full record law is a probability law (`t ≤ H`, `d ≥ 1`). -/
lemma sum_gramFullLaw (hd : 1 ≤ d) {H t : ℕ} (ht : t ≤ H) :
    ∑ ω, P.gramFullLaw s H t ω = 1 := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (⟨t, by omega⟩ : Fin (H + 1)) (fun b _ hb => ?_)
    (fun h => absurd (mem_univ _) h)]
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ σ : P.Sd s t, ∑ ν : Fin d → P.Sd s (t + 1),
        P.gramFullLaw s H t ⟨⟨t, by omega⟩, (σ, ν)⟩ = P.wS s t σ := by
      intro σ
      simp only [gramFullLaw, if_true]
      rw [← Finset.mul_sum, P.sum_prod_kap s hd t σ, mul_one]
    exact (Finset.sum_congr rfl fun σ _ => h1 σ).trans (P.sum_wS s t)
  · refine Finset.sum_eq_zero fun x _ => ?_
    have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h)
    simp [gramFullLaw, this]

/-- The piece of the live-slot pattern `b`: live records whose live slots are exactly `b`. -/
def gramPiece {H : ℕ} (b : Fin d → Bool) (ω : P.SRecAll s H) : ℝ :=
  if P.liveS s ω.1 ω.2.1 = true ∧ (fun k => P.liveK s ω.1 ω.2.1 k) = b then 1 else 0

lemma gramPiece_mem {H : ℕ} (b : Fin d → Bool) (ω : P.SRecAll s H) :
    0 ≤ P.gramPiece s b ω ∧ P.gramPiece s b ω ≤ 1 := by
  unfold gramPiece; split_ifs <;> norm_num

lemma sum_gramPiece {H : ℕ} (ω : P.SRecAll s H) :
    ∑ b, P.gramPiece s b ω = if P.liveS s ω.1 ω.2.1 = true then 1 else 0 := by
  unfold gramPiece
  by_cases h : P.liveS s ω.1 ω.2.1 = true
  · simp only [h, true_and, if_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [h]

/-- `µ_t = Σ_b µ_{t,b}` with `µ_{t,b} = gramFullLaw t · gramPiece b`. -/
lemma seedMu_eq_sum_gramPiece {H t : ℕ} (ω : P.SRecAll s H) :
    P.seedMu s H t ω = ∑ b, P.gramFullLaw s H t ω * P.gramPiece s b ω := by
  rw [← Finset.mul_sum, sum_gramPiece]
  unfold seedMu gramFullLaw recLaw
  split_ifs <;> ring

lemma sum_seedMu_le_one (hd : 1 ≤ d) {H t : ℕ} (ht : t ≤ H) :
    ∑ ω, P.seedMu s H t ω ≤ 1 := by
  rw [← P.sum_gramFullLaw s hd ht]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [seedMu_eq_sum_gramPiece, ← Finset.mul_sum, sum_gramPiece]
  have := P.gramFullLaw_nonneg s H t ω
  split_ifs <;> simp [this]

/-! ### Decisions: the path one slot at a time, then the seeds -/

/-- Key values: a nominal state (a path position) or a seed value (an atom). -/
abbrev GKey (V : Type*) (d : ℕ) : Type _ := NState V d ⊕ ℝ

/-- The number of decisions per time-`t` record: the path positions `0, …, t`, the current
seeds, and the next-time seeds of every slot. -/
def gramKeyCount (d t : ℕ) : ℕ := (t + 1) + 2 ^ padExp t + d * 2 ^ padExp (t + 1)

/-- The `i`-th decision about a record, for time `t`: path position `i` for `i ≤ t`, then the
current seeds in index order, then the next-time seeds slot by slot. -/
def gramKey (t : ℕ) {H : ℕ} (i : ℕ) (ω : P.SRecAll s H) : GKey V d :=
  if i ≤ t then Sum.inl (P.Xs s ω.1 ω.2.1 i)
  else if i - (t + 1) < 2 ^ padExp t then
    Sum.inr (Seeds.seedVal (P.padQ ω.1) (rootDart s) (padExp ω.1) ω.2.1 (i - (t + 1) + 1))
  else if hk : (i - (t + 1) - 2 ^ padExp t) / 2 ^ padExp (t + 1) < d then
    Sum.inr (Seeds.seedVal (P.padQ (ω.1 + 1)) (rootDart s) (padExp (ω.1 + 1))
      (ω.2.2 ⟨_, hk⟩) ((i - (t + 1) - 2 ^ padExp t) % 2 ^ padExp (t + 1) + 1))
  else Sum.inr 0

/-- **The decisions determine the record** on the support of the full time-`t` law. -/
lemma gramKey_sep {H t : ℕ} (ω ω' : P.SRecAll s H) (h1 : 0 < P.gramFullLaw s H t ω)
    (h2 : 0 < P.gramFullLaw s H t ω')
    (h : ∀ i < gramKeyCount d t, P.gramKey s t i ω = P.gramKey s t i ω') : ω = ω' := by
  obtain ⟨T, σ, ν⟩ := ω
  obtain ⟨T', σ', ν'⟩ := ω'
  have hT : (T : ℕ) = t := by
    by_contra hne
    simp [gramFullLaw, hne] at h1
  have hT' : (T' : ℕ) = t := by
    by_contra hne
    simp [gramFullLaw, hne] at h2
  have hTT : T = T' := Fin.ext (hT.trans hT'.symm)
  subst hTT
  subst hT
  have hσ : σ = σ' := by
    funext j
    apply Subtype.ext
    have hj := j.isLt
    have := h ((T : ℕ) + 1 + j) (by unfold gramKeyCount; omega)
    have c1 : ¬ ((T : ℕ) + 1 + j ≤ (T : ℕ)) := by omega
    have c2 : (T : ℕ) + 1 + j - ((T : ℕ) + 1) < 2 ^ padExp (T : ℕ) := by omega
    have e : (T : ℕ) + 1 + j - ((T : ℕ) + 1) + 1 = j.val + 1 := by omega
    simp only [gramKey, c1, c2, ↓reduceIte, e] at this
    rw [Seeds.seedVal_eq _ _ _ σ j rfl, Seeds.seedVal_eq _ _ _ σ' j rfl] at this
    exact Sum.inr_injective this
  have hν : ν = ν' := by
    funext k
    funext j
    apply Subtype.ext
    have hj : j.val < 2 ^ padExp ((T : ℕ) + 1) := j.isLt
    have hk : k.val < d := k.isLt
    have hB : 0 < 2 ^ padExp ((T : ℕ) + 1) := by positivity
    have hP0 : 0 < 2 ^ padExp (T : ℕ) := by positivity
    have hkB : k.val * 2 ^ padExp ((T : ℕ) + 1) + 2 ^ padExp ((T : ℕ) + 1)
        ≤ d * 2 ^ padExp ((T : ℕ) + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    have hi : (T : ℕ) + 1 + 2 ^ padExp (T : ℕ) + (j.val + k.val * 2 ^ padExp ((T : ℕ) + 1))
        < gramKeyCount d T := by
      unfold gramKeyCount; omega
    have := h _ hi
    have e1 : (T : ℕ) + 1 + 2 ^ padExp (T : ℕ) + (j.val + k.val * 2 ^ padExp ((T : ℕ) + 1))
        - ((T : ℕ) + 1) - 2 ^ padExp (T : ℕ) = j.val + k.val * 2 ^ padExp ((T : ℕ) + 1) := by
      omega
    have hdiv : (j.val + k.val * 2 ^ padExp ((T : ℕ) + 1)) / 2 ^ padExp ((T : ℕ) + 1)
        = k.val := by
      rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj, zero_add]
    have hmod : (j.val + k.val * 2 ^ padExp ((T : ℕ) + 1)) % 2 ^ padExp ((T : ℕ) + 1)
        = j.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have c1 : ¬ ((T : ℕ) + 1 + 2 ^ padExp (T : ℕ) + (j.val + k.val * 2 ^ padExp ((T : ℕ) + 1))
        ≤ (T : ℕ)) := by omega
    have c2 : ¬ ((T : ℕ) + 1 + 2 ^ padExp (T : ℕ) + (j.val + k.val * 2 ^ padExp ((T : ℕ) + 1))
        - ((T : ℕ) + 1) < 2 ^ padExp (T : ℕ)) := by omega
    simp only [gramKey, c1, c2, ↓reduceIte, e1, hdiv, hmod, hk, ↓reduceDIte, Fin.eta] at this
    rw [Seeds.seedVal_eq _ _ _ (ν k) j rfl, Seeds.seedVal_eq _ _ _ (ν' k) j rfl] at this
    exact Sum.inr_injective this
  rw [hσ, hν]

/-! ### The list, the oracle hypothesis and the measure -/

/-- Index of the list of §2 (tests and formal pair products). -/
abbrev GIdx (d : ℕ) (ι : Type*) : Type _ := Product.StepIdx d ι ⊕ (Product.StepIdx d ι × Product.StepIdx d ι)

/-- The list of §2 at time `t`: `1`, current tests, next tests pulled through each slot, and their
formal pair products. -/
def gramList {H : ℕ} {ι : Type*} (φ φ' : ι → P.SRecAll s H → ℝ) :
    GIdx d ι → P.SRecAll s H → ℝ :=
  Product.pairList (Product.stepList (P.seedPull s H) φ φ')

lemma abs_gramList_le {H : ℕ} {ι : Type*} [Fintype ι] {φ φ' : ι → P.SRecAll s H → ℝ}
    (hφ : ∀ a ω, |φ a ω| ≤ 1) (hφ' : ∀ a ω, |φ' a ω| ≤ 1) (A : GIdx d ι)
    (ω : P.SRecAll s H) : |P.gramList s φ φ' A ω| ≤ 1 := by
  have hb := Product.abs_stepList_le (P.seedPull s H) φ φ' hφ hφ'
  rcases A with a | ⟨a, b⟩
  · exact hb a ω
  · simp only [gramList, Product.pairList, abs_mul]
    exact (mul_le_mul (hb a ω) (hb b ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma gramList_one {H : ℕ} {ι : Type*} (φ φ' : ι → P.SRecAll s H → ℝ) (ω : P.SRecAll s H) :
    P.gramList s φ φ' (Sum.inl none) ω = 1 := rfl

instance instNonemptyGKey : Nonempty (GKey V d) := ⟨Sum.inr 0⟩

instance instNonemptySRecAll {H : ℕ} : Nonempty (P.SRecAll s H) :=
  ⟨⟨0, (P.defaultSeed s _, fun _ => P.defaultSeed s _)⟩⟩

attribute [local instance] Classical.propDecidable

/-- **The oracle hypothesis of §2** (Appendix A, "the mean of the vector `Φ` of all Gram entries on
a single record, set to zero off the piece, also conditional on a prescribed nominal prefix"):
for every prefix of at most `gramKeyCount d t` decisions (path positions, then seeds) with
positive probability under the full time-`t` record law, and every Gram index `(A, A')`, `orc` is
within `η` of the conditional mean of `1_{piece b} ψ_A ψ_{A'}`, `ψ = gramList φ φ'`. -/
def GramOracle {H : ℕ} (t : ℕ) {ι : Type*} [Fintype ι] (φ φ' : ι → P.SRecAll s H → ℝ)
    (b : Fin d → Bool) (orc : List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) (η : ℝ) : Prop :=
  Gram.OracleAccurate (P.gramKey s t) (P.gramFullLaw s H t)
    (Gram.pieceVec (P.gramPiece s b) (P.gramList s φ φ')) (gramKeyCount d t) orc η

/-- **The finite measure `ν_t`**: on each piece `b` the greedy records (method of conditional
expectations with the oracle `orc b`) retained with mass `1/M`, merged over the patterns. -/
def gramMeasure {H : ℕ} (t : ℕ) {ι : Type*} [Fintype ι] (φ φ' : ι → P.SRecAll s H → ℝ)
    (orc : (Fin d → Bool) → List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) (M : ℕ) (η : ℝ) :
    P.SRecAll s H → ℝ :=
  Gram.mergedMeas (P.gramKey s t) (gramKeyCount d t) (P.gramFullLaw s H t)
    (fun b => P.gramPiece s b) (P.gramList s φ φ') orc M η

/-- The explicit Gram tolerance `εG`. -/
def gramTol (d : ℕ) (ι : Type*) [Fintype ι] (M t : ℕ) (η : ℝ) : ℝ :=
  2 * (2 ^ d * Gram.gramErr (Fintype.card (GIdx d ι × GIdx d ι)) M (gramKeyCount d t) η)

/-- **Deliverable (d).** For `t ≤ H`, tests bounded by one and `η`-accurate piece oracles, the
measure `ν_t = gramMeasure t φ φ' orc M η` is nonnegative, has mass `≤ 1`, and matches the Gram
matrix of the list (the field `gram_list` of `Product.StepInputs`) under `µ_t = seedMu t` within
`gramTol d ι M t η`. -/
theorem gramMeasure_spec (hd : 1 ≤ d) {H t : ℕ} (ht : t ≤ H) {ι : Type*} [Fintype ι]
    (φ φ' : ι → P.SRecAll s H → ℝ) (hφ : ∀ a ω, |φ a ω| ≤ 1) (hφ' : ∀ a ω, |φ' a ω| ≤ 1)
    (orc : (Fin d → Bool) → List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (horc : ∀ b, P.GramOracle s t φ φ' b (orc b) η) {M : ℕ} (hM : 1 ≤ M) :
    (∀ ω, 0 ≤ P.gramMeasure s t φ φ' orc M η ω) ∧
    (∑ ω, P.gramMeasure s t φ φ' orc M η ω ≤ 1) ∧
    ∀ A A', |gram (P.seedMu s H t) (Product.pairList (Product.stepList (P.seedPull s H) φ φ')) A A'
      - gram (P.gramMeasure s t φ φ' orc M η)
          (Product.pairList (Product.stepList (P.seedPull s H) φ φ')) A A'|
      ≤ gramTol d ι M t η := by
  have h := Gram.mergedMeas_spec (key := P.gramKey s t) (n := gramKeyCount d t)
    (P.gramFullLaw_nonneg s H t) (P.sum_gramFullLaw s hd ht)
    (fun b ω => P.gramPiece_mem s b ω) (P.seedMu_eq_sum_gramPiece s)
    (P.sum_seedMu_le_one s hd ht) (abs_gramList_le P s hφ hφ') (Sum.inl none)
    (gramList_one P s φ φ') (fun ω ω' h1 h2 hk => P.gramKey_sep s ω ω' h1 h2 hk) hη horc hM
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcard] at h
  exact h

/-- The fields `gram_cur` and `gram_pull` of `RegressionRun` for `ν_t`. -/
theorem gramMeasure_cur_pull (hd : 1 ≤ d) {H t : ℕ} (ht : t ≤ H) {ι : Type*} [Fintype ι]
    (φ φ' : ι → P.SRecAll s H → ℝ) (hφ : ∀ a ω, |φ a ω| ≤ 1) (hφ' : ∀ a ω, |φ' a ω| ≤ 1)
    (orc : (Fin d → Bool) → List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (horc : ∀ b, P.GramOracle s t φ φ' b (orc b) η) {M : ℕ} (hM : 1 ≤ M) :
    (∀ a b, |gram (P.seedMu s H t) φ a b - gram (P.gramMeasure s t φ φ' orc M η) φ a b|
      ≤ gramTol d ι M t η) ∧
    (∀ a b, |pullGram (P.gramMeasure s t φ φ' orc M η) (P.seedPull s H) φ' a b
      - pullGram (P.seedMu s H t) (P.seedPull s H) φ' a b| ≤ gramTol d ι M t η) := by
  have h := (P.gramMeasure_spec s hd ht φ φ' hφ hφ' orc hη horc hM).2.2
  exact ⟨fun a b => Product.gram_cur_of_list h a b,
    fun a b => Product.gram_pull_of_list (by omega) h a b⟩

/-- **The tolerance at the paper's parameters**: with `η ≤ 1` and `2 M D (3n + 1) η ≤ 1`
(`D = |GIdx|²`, `n = gramKeyCount d t`: inverse-polynomial accuracy in `M, D, n`),
`gramTol ≤ 2^{d+1} √((4D + 2)/M)`. -/
lemma gramTol_le {ι : Type*} [Fintype ι] {M t : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : 2 * M * (Fintype.card (GIdx d ι × GIdx d ι)) * (3 * gramKeyCount d t + 1) * η ≤ 1) :
    gramTol d ι M t η
      ≤ 2 * (2 ^ d * √((4 * Fintype.card (GIdx d ι × GIdx d ι) + 2) / M)) := by
  unfold gramTol
  have h := Gram.gramErr_le_of_innerErr_le_one (Gram.innerErr_le_one hη0 hη1 hη)
  have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h2]

lemma gramKeyCount_mono {t t' : ℕ} (h : t ≤ t') : gramKeyCount d t ≤ gramKeyCount d t' := by
  unfold gramKeyCount
  have h1 : 2 ^ padExp t ≤ 2 ^ padExp t' :=
    Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 h)
  have h2 : 2 ^ padExp (t + 1) ≤ 2 ^ padExp (t' + 1) :=
    Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 (by omega))
  have h3 := Nat.mul_le_mul_left d h2
  omega

/-- The tolerance is monotone in the time, so `gramTol d ι M H η` is a uniform `εG` for all
`t ≤ H`. -/
lemma gramTol_mono {ι : Type*} [Fintype ι] {M t t' : ℕ} {η : ℝ} (hη : 0 ≤ η) (h : t ≤ t') :
    gramTol d ι M t η ≤ gramTol d ι M t' η := by
  unfold gramTol
  have := Gram.gramErr_mono (D := Fintype.card (GIdx d ι × GIdx d ι)) (M := M) hη
    (gramKeyCount_mono (d := d) h)
  have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h2]

/-- **The interface used by the end-to-end lane**: at every time `t < H`, with the oracles
`orc t`, the measures `ν_t = gramMeasure t (φ t) (φ (t+1)) (orc t) M η` are nonnegative, have
mass `≤ 1`, and satisfy the field `gram_list` of `Product.StepInputs (seedMu t) _ ν_t seedPull
(φ t) (φ (t+1)) …` with the uniform `εG = gramTol d ι M H η`. -/
theorem gramMeasure_uniform (hd : 1 ≤ d) {H : ℕ} {ι : Type*} [Fintype ι]
    (φ : ℕ → ι → P.SRecAll s H → ℝ) (hφ : ∀ t a ω, |φ t a ω| ≤ 1)
    (orc : ℕ → (Fin d → Bool) → List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (horc : ∀ t < H, ∀ b, P.GramOracle s t (φ t) (φ (t + 1)) b (orc t b) η)
    {M : ℕ} (hM : 1 ≤ M) :
    (∀ t ω, 0 ≤ P.gramMeasure s t (φ t) (φ (t + 1)) (orc t) M η ω) ∧
    (∀ t < H, ∑ ω, P.gramMeasure s t (φ t) (φ (t + 1)) (orc t) M η ω ≤ 1) ∧
    ∀ t < H, ∀ A A',
      |gram (P.seedMu s H t) (Product.pairList (Product.stepList (P.seedPull s H) (φ t)
          (φ (t + 1)))) A A'
        - gram (P.gramMeasure s t (φ t) (φ (t + 1)) (orc t) M η)
          (Product.pairList (Product.stepList (P.seedPull s H) (φ t) (φ (t + 1)))) A A'|
        ≤ gramTol d ι M H η := by
  refine ⟨fun t ω => ?_, fun t ht => ?_, fun t ht A A' => ?_⟩
  · unfold gramMeasure Gram.mergedMeas Product.guardedMerge
    refine div_nonneg (Finset.sum_nonneg fun b _ => ?_) (by
      have := Gram.gramErr_nonneg (Fintype.card (GIdx d ι × GIdx d ι)) M (gramKeyCount d t) η
      positivity)
    exact mul_nonneg (Gram.empMeas_nonneg _ _ _) (P.gramPiece_mem s b ω).1
  · exact (P.gramMeasure_spec s hd ht.le (φ t) (φ (t + 1)) (hφ t) (hφ (t + 1)) (orc t) hη
      (horc t ht) hM).2.1
  · exact ((P.gramMeasure_spec s hd ht.le (φ t) (φ (t + 1)) (hφ t) (hφ (t + 1)) (orc t) hη
      (horc t ht) hM).2.2 A A').trans (gramTol_mono hη ht.le)

/-- The family `ν_t` (`t < H`) in the form of the field `ν` of `RegressionRun` (zero for
`t ≥ H`, where no regression step uses it). -/
def gramMeasures {H : ℕ} {ι : Type*} [Fintype ι] (φ : ℕ → ι → P.SRecAll s H → ℝ)
    (orc : ℕ → (Fin d → Bool) → List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) (M : ℕ) (η : ℝ)
    (t : ℕ) : P.SRecAll s H → ℝ :=
  if t < H then P.gramMeasure s t (φ t) (φ (t + 1)) (orc t) M η else fun _ => 0

/-- **The interface for `regressionOfSeedTargets`**: `ν = gramMeasures φ orc M η` satisfies
`hν : ∀ t ω, 0 ≤ ν t ω`, `hm : ∀ t, Σ_ω ν t ω ≤ 1` and, for every `t < H`, the field `gram_list`
of `Product.StepInputs (seedMu t) _ (ν t) seedPull (φ t) (φ (t+1)) …` with
`εG = gramTol d ι M H η`.

Review note: these three properties are also satisfied by `ν := seedMu s H` itself (with
`εG = 0`), so the interface does not distinguish the constructed measure from the true law. Its
content is the derandomization error bound for this particular construction. A finite-support
bound (at most `2^d·M` records, weights `count/(M(1 + 2^d ε))`) is not stated, and no cost model
is formalized. -/
theorem gramMeasures_spec (hd : 1 ≤ d) {H : ℕ} {ι : Type*} [Fintype ι]
    (φ : ℕ → ι → P.SRecAll s H → ℝ) (hφ : ∀ t a ω, |φ t a ω| ≤ 1)
    (orc : ℕ → (Fin d → Bool) → List (GKey V d) → GIdx d ι × GIdx d ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (horc : ∀ t < H, ∀ b, P.GramOracle s t (φ t) (φ (t + 1)) b (orc t b) η)
    {M : ℕ} (hM : 1 ≤ M) :
    (∀ t ω, 0 ≤ P.gramMeasures s φ orc M η t ω) ∧
    (∀ t, ∑ ω, P.gramMeasures s φ orc M η t ω ≤ 1) ∧
    ∀ t < H, ∀ A A',
      |gram (P.seedMu s H t) (Product.pairList (Product.stepList (P.seedPull s H) (φ t)
          (φ (t + 1)))) A A'
        - gram (P.gramMeasures s φ orc M η t)
          (Product.pairList (Product.stepList (P.seedPull s H) (φ t) (φ (t + 1)))) A A'|
        ≤ gramTol d ι M H η := by
  obtain ⟨h0, h1, h2⟩ := P.gramMeasure_uniform s hd φ hφ orc hη horc hM
  refine ⟨fun t ω => ?_, fun t => ?_, fun t ht A A' => ?_⟩
  · unfold gramMeasures
    split_ifs
    · exact h0 t ω
    · exact le_refl _
  · unfold gramMeasures
    split_ifs with ht
    · exact h1 t ht
    · simp
  · unfold gramMeasures
    rw [if_pos ht]
    exact h2 t ht A A'

/-- **Non-vacuity of the oracle hypothesis**: the exact conditional means are a `0`-accurate
oracle (no cost model; see the module docstring). -/
lemma gramOracle_exact {H : ℕ} (t : ℕ) {ι : Type*} [Fintype ι] (φ φ' : ι → P.SRecAll s H → ℝ)
    (b : Fin d → Bool) :
    P.GramOracle s t φ φ' b (Gram.exactOracle (P.gramKey s t) (P.gramFullLaw s H t)
      (Gram.pieceVec (P.gramPiece s b) (P.gramList s φ φ'))) 0 :=
  Gram.exactOracle_accurate _ _ _ _

/-- With exact conditional means the tolerance is `2^{d+1} √(4D/M)`. -/
lemma gramTol_zero (ι : Type*) [Fintype ι] (M t : ℕ) :
    gramTol d ι M t 0 = 2 * (2 ^ d * √(4 * Fintype.card (GIdx d ι × GIdx d ι) / M)) := by
  simp [gramTol, Gram.gramErr, Gram.innerErr]

end PortNumbering

end CriticalCounting
