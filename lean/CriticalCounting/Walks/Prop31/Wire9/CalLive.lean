import CriticalCounting.Walks.Prop31.Wire9.CalSemi

/-!
# Walks Prop 3.1, lane L17 (Wire9): nonstopped tree nodes are live continuation words

Blueprint B4.2.8 ("Nodes `s < σ` are ordinary [...] before stopping the continuation is
vertex-simple"), B4.3.1 ("the continuation subtree below `ν` is a subtree of the (eq:trial) tree
from start `ν`"), O2-fact.

## Main statements
* `tS_le_words`: for `f ≥ 0`, L4's stopped row sum is at most the full-tree sum of `f` over the
  nonstopped nodes, `Σ_{k<n} Σ_r d^{-k} 1[¬stop] f`.
* `cDart_append`, `cR_append`: node data of `q ++ r` relative to `q` (nominal darts and erasures of
  the block `r` from the dart of `q`).
* **`live_below`**: below a node `q` with dart `bt`, every nonstopped node `q ++ r` (hereditary
  stop) is reached by a word `r` that is live from `⟨tR q, bt⟩`, and its dart's vertex is `endV`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue

/-- **Stopped row sums are dominated by full-tree sums over nonstopped nodes.** -/
lemma tS_le_words {d : ℕ} (stop : List (Fin d) → Bool) {f : List (Fin d) → ℝ}
    (hf : ∀ y, 0 ≤ f y) : ∀ (n : ℕ) (q : List (Fin d)),
    tS stop f q n ≤ ∑ k ∈ range n, ∑ r : Fin k → Fin d,
      ((d : ℝ)⁻¹) ^ k * (if stop (q ++ List.ofFn r) = true then 0 else f (q ++ List.ofFn r)) := by
  intro n q
  have hrow : ∀ y, 0 ≤ (if stop y = true then 0 else f y) := fun y => by split_ifs <;> simp [hf]
  have h : tS stop f q n ≤ tS (fun _ => false) (fun y => if stop y = true then 0 else f y) q n := by
    induction n generalizing q with
    | zero => simp
    | succ n ih =>
      rw [tS_succ (fun _ => false), if_neg (by simp)]
      by_cases hs : stop q = true
      · rw [tS_of_stop stop hs]
        have : 0 ≤ (∑ i : Fin d, tS (fun _ => false) (fun y => if stop y = true then 0 else f y)
            (q ++ [i]) n) / d :=
          div_nonneg (sum_nonneg fun i _ => tS_nonneg' _ hrow _ _) (Nat.cast_nonneg _)
        have h0 := hrow q
        linarith
      · rw [tS_succ_of_not stop _ (by simpa using hs), if_neg hs]
        gcongr with i
        exact ih _
  exact h.trans (le_of_eq (tS_false_eq _ n q))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

namespace Ctx'

variable (c : Ctx V d Ω) {L : ℕ} (χ : Word d L) (t : ℕ)

lemma wordOf_append_left (q : List (Fin d)) {k : ℕ} (r : Fin k → Fin d) :
    ∀ i (hi : i < (q ++ List.ofFn r).length) (hi' : i < q.length), i < q.length →
      wordOf (q ++ List.ofFn r) ⟨i, hi⟩ = wordOf q ⟨i, hi'⟩ := by
  intro i hi hi' _
  simp [wordOf, List.getElem_append_left hi']

lemma wordOf_append_right (q : List (Fin d)) {k : ℕ} (r : Fin k → Fin d) (i : ℕ) (hi : i < k) :
    r ⟨i, hi⟩ = wordOf (q ++ List.ofFn r) ⟨q.length + i, by simp; omega⟩ := by
  simp [wordOf, List.getElem_append_right (show q.length ≤ q.length + i by omega)]

/-- Nominal darts of `q ++ r` after `|q| + j` letters: darts of the block `r` from `q`'s dart. -/
lemma cDart_append (q : List (Fin d)) {k : ℕ} (r : Fin k → Fin d) {j : ℕ} (hj : j ≤ k) :
    c.cDart P χ t (wordOf (q ++ List.ofFn r)) (q.length + j) = drt P (tβ P c χ t q) r j := by
  simp only [Ctx.cDart, tβ]
  rw [drt_shift P _ (wordOf (q ++ List.ofFn r)) r (by simp)
    (fun i hi => wordOf_append_right q r i hi) j hj]
  congr 1
  exact drt_congr P _ q.length (by simp) le_rfl (wordOf_append_left q r)

lemma cR_append (q : List (Fin d)) {k : ℕ} (r : Fin k → Fin d) {j : ℕ} (hj : j ≤ k) :
    c.cR P χ t (wordOf (q ++ List.ofFn r)) (q.length + j) =
      tR P c χ t q \ erUp P (tβ P c χ t q) r j := by
  simp only [Ctx.cR, cRes, tR, tβ, Ctx.cDart]
  rw [erUp_shift P _ (wordOf (q ++ List.ofFn r)) r (by simp)
    (fun i hi => wordOf_append_right q r i hi) j hj,
    erUp_congr P _ (by simp) le_rfl (wordOf_append_left q r),
    drt_congr P _ q.length (by simp) le_rfl (wordOf_append_left q r)]
  ext z; simp only [mem_sdiff, mem_union]; tauto

/-- Hereditary nonstop at a node gives nonstop at every depth `≤` it. -/
lemma not_cStop_of_tstop {y : List (Fin d)} (h : tstop P c χ t y = false) {k : ℕ}
    (hk : k ≤ y.length) : ¬ c.cStop P χ t (wordOf y) k := by
  simp only [tstop, decide_eq_false_iff_not, not_exists, not_and] at h
  exact h k hk

/-- **Nonstopped nodes below `q` are live words from `⟨tR q, bt⟩`.** -/
lemma live_below (hτ1 : c.τ₀ ≤ 1) (q : List (Fin d)) {bt : Dart V d}
    (hbt : tβ P c χ t q = some bt) {k : ℕ} (r : Fin k → Fin d)
    (hns : tstop P c χ t (q ++ List.ofFn r) = false) :
    Live P (tR P c χ t q) (some bt) r := by
  intro i hi
  have hns' := not_cStop_of_tstop P c χ t hns (k := q.length + (i + 1)) (by simp; omega)
  obtain ⟨y, hy, hyR, -, -⟩ := nonstop_site P c χ t _ _ hτ1 hns'
  rw [cDart_append P c χ t q r (by omega), hbt] at hy
  rw [cR_append P c χ t q r (by omega), hbt] at hyR
  exact ⟨y, hy, (mem_sdiff.1 hyR).1, (mem_sdiff.1 hyR).2⟩

/-- The dart of a node below `q` is the endpoint dart of the block. -/
lemma tβ_append (q : List (Fin d)) {k : ℕ} (r : Fin k → Fin d) :
    tβ P c χ t (q ++ List.ofFn r) = drt P (tβ P c χ t q) r k := by
  have := cDart_append P c χ t q r (le_refl k)
  simp only [tβ] at this ⊢
  convert this using 2
  simp

/-- On a live block, the endpoint vertex is L14's `endV`. -/
lemma endV_of_live {S : Finset V} {bt : Dart V d} {k : ℕ} {r : Fin k → Fin d}
    (hL : Live P S (some bt) r) :
    ((drt P (some bt) r k).map Prod.fst) = some (Away.endV P ⟨S, bt.1, bt.2⟩ k r) := by
  have hrun := runF_of_live P hL
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hL k)
  simp only [Away.endV, hrun, hb, Option.map_some, Option.getD_some]

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
