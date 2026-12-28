import CritFPTAS.klakitDefsEnum

/-!
# K-ENUM: targets

Obligation `klakit`; design log `formalization/reports/KLA-design.md` §6, §12.  (v1: imports the
sorry-free `klakitDefsEnum` instead of the skeleton; no statement changed.)  The coverage and
subset facts are nodes of `klakitDefsEnum.lean` (proved) and `KEnumNodes.lean` (open) (`mem_dartsQ_of_run`, `dartsQ_nodup`, `dartsQ_subset`,
`length_dartsQ_le`, `mem_lettersQ`, `length_lettersQ`, `key_mem_effKeysList`,
`effKeysList_subset`, `length_effKeysList_le`, `dartsQM_time_le`, `effKeysListM_time_le`) and the
value theorems are in `KEnumMirror.lean`.  This file adds the form the consumers use: **(A3) on the
enumerated list** — key-space data agreeing on `effKeysList P n sE t` give the same draw-averaged
steps, aggregates and readings at every history of length `≤ t` (the list analogue of
`LOT.tableStep_congr`, `LOT.tableAgg_congr`, `LOT.readFn_congr`), so a computable procedure may
build its key-indexed data on the list only (contact review P6 "a computable `keysAt` mirror";
compression's effective-key cores).
-/

namespace CritFPTAS.KEnum

open Finset
open scoped RealInnerProductSpace

section Congr

variable {V : Type} [DecidableEq V] {d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Target (A3, one step, list form).** -/
theorem tableStep_congr_list (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {t : ℕ} {M M' : TKey V d → E →L[ℝ] E}
    (h : ∀ κ ∈ effKeysList P n sE t, M κ = M' κ) {j : ℕ} (hj : j < t) (w : Word d j)
    (ℓ : Letter d) :
    tableStep P 𝔗 (toTM M 𝔗.k) w ℓ = tableStep P 𝔗 (toTM M' 𝔗.k) w ℓ := by
  unfold tableStep
  split
  · rename_i st hr
    refine Finset.sum_congr rfl fun T hT => ?_
    have hk := key_mem_effKeysList P hn sE hj w hr ℓ (fun i => Fintype.mem_piFinset.1 hT i)
    show (∏ i, (𝔗.law i j st.pred st.cur ℓ (T i) : ℝ)) •
        M (j, st.pred, st.cur, ℓ, List.ofFn (P.report w T)) =
      (∏ i, (𝔗.law i j st.pred st.cur ℓ (T i) : ℝ)) •
        M' (j, st.pred, st.cur, ℓ, List.ofFn (P.report w T))
    rw [h _ hk]
  · rfl

/-- **Target (A3, aggregates, list form).** -/
theorem tableAgg_congr_list (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {t : ℕ} (u : E) {M M' : TKey V d → E →L[ℝ] E}
    (h : ∀ κ ∈ effKeysList P n sE t, M κ = M' κ) :
    ∀ (t' : ℕ), t' ≤ t → ∀ w : Word d t',
      tableAgg P 𝔗 u (toTM M 𝔗.k) t' w = tableAgg P 𝔗 u (toTM M' 𝔗.k) t' w
  | 0, _, _ => rfl
  | t' + 1, ht, w => by
    simp only [tableAgg]
    rw [tableAgg_congr_list P hn sE u h t' (by omega) (Fin.tail w),
      tableStep_congr_list P hn sE h (by omega) (Fin.tail w) (w 0)]

/-- **Target (A3, readings, list form).** -/
theorem readFn_congr_list (P : DirectedProblem V d) {n : ℕ} (hn : P.S.card ≤ n)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {t : ℕ} (u v : E) {M M' : TKey V d → E →L[ℝ] E}
    (h : ∀ κ ∈ effKeysList P n sE t, M κ = M' κ) {t' : ℕ} (ht : t' ≤ t) (w : Word d t') :
    readFn P 𝔗 u v M t' w = readFn P 𝔗 u v M' t' w := by
  unfold readFn
  rw [tableAgg_congr_list P hn sE u h t' ht w]

end Congr

end CritFPTAS.KEnum
