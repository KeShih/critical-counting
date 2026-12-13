import CriticalCounting.Ising.SpineMicroLaw

/-!
# Active child launches have positive table entries

This relies on the support of the raw joint line alone. No accepted cycle
or terminal counter test is needed. A child-list probability row therefore
only needs to be normalized when the corresponding table entry is positive.

Integration notes (review). Scope (review 2026-12-13). SpineMicroActive proves that a nonzero tick at a nonterminal station forces every table entry in the drawn window to be strictly positive (`draw_positive`, `tick_positive`; only Valid.nn is used). A dead counter or a missing tag forces count 0. Hence, on any Base word of nonzero law, an active station has `0 < table b s label j` (`physical_active_table`; no acceptance gate or terminal test is used). `physical_child_live` adds the hypothesis hm (pool rows sum to 1 wherever the table entry is positive), which carries all the weight. Under hm, an active slot of a nonzero-law Aug word holds `some k` with C.prob j label k ≠ 0, so a `none` in an active window has zero law. This closes SpineMicro open item (iii) conditionally on hm, and the factorization/marginal part of item (i). Still open: deriving hm from generated child rows realizing ι and C from the actual retained child lists (item iv; the paper's normalized positive lists); a pool-support premise tying C.prob j v k ≠ 0 to `pick j v k ∈ candidates v (topAt s j)` and ρ, without which SpineAssemble's `Supported` is supplied only in its `some k` conjunct; bridge lemmas from Micro.mains/Micro.active to Bundle.mains/Bundle.active; Decoded.unique on support; a TapeBridge.Atom/denominator restatement for the augmented chain; and the factor-product identity with J_n/Q_n and the assembled estimator. `mains` duplicates Bundle.mains, as `active` and `physical_alphabet` already duplicate Bundle.active and Bundle.alphabet. No cost, size or running-time statement is made, and card ι is unconstrained.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-microlaw-active (sha256 40f45a9a...); rechecked here.
-/
noncomputable section
open Finset
open CriticalCounting.Integration.Tapes
set_option linter.unusedSectionVars false

namespace CriticalCounting.Ising.Spine.Micro

open Proposal Batch PortEvents Retain Station Moves
variable {V ι : Type*} {n m B : ℕ}

theorem draw_positive {w : ℕ → ℝ} {t : ℝ} (hw : Valid w t)
    (q : State m B) (a : Move m) (hd : draw w q a ≠ 0)
    (j : ℕ) (hl : Emit.index q ≤ j) (hr : j < Emit.index q + a.1.val) : 0 < w j := by
  obtain ⟨r,u⟩ := a
  rcases q with _ | ⟨i,h⟩
  · rw [draw] at hd
    have he : (r,u) = (0,false) := by
      by_contra hn
      exact hd (if_neg hn)
    have hz : r = 0 := congrArg Prod.fst he
    subst r
    exact (Nat.not_lt_of_le hl hr).elim
  · change i.val ≤ j at hl
    change j < i.val + r.val at hr
    rw [draw] at hd
    have ho : offer m w i.val r.val ≠ 0 := by
      by_cases hb : i.val + r.val ≤ m
      · rw [if_pos hb] at hd
        exact left_ne_zero_of_mul hd
      · exact (hd (if_neg hb)).elim
    have hw' : Batch.weight w i.val r.val ≠ 0 := by
      intro hz
      apply ho
      rw [offer, hz, zero_div]
    rw [Batch.weight] at hw'
    have hh := prod_ne_zero_iff.mp hw' (j-i.val) (mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hl] at hh
    exact lt_of_le_of_ne (hw.nn j) (Ne.symm hh)

theorem tick_positive (z : V → ℕ → ℝ) (t : V → ℝ) (hv : ∀ v, Valid (z v) (t v))
    (x : V) (v : Option V) (q : State m B) (a : Mark m B)
    (ht : PathMarks.tick z v q a ≠ 0) (j : ℕ)
    (hl : Emit.index a.1 ≤ j) (hr : j < Emit.index a.1 + a.2.1.val) :
    0 < z (v.getD x) j := by
  cases v with
  | none =>
    rw [PathMarks.tick] at ht
    have he : a = idle q := by
      by_contra hn
      exact ht (if_neg hn)
    subst a
    exact (Nat.not_lt_of_le hl hr).elim
  | some v =>
    rw [PathMarks.tick, kernel] at ht
    have he : a.1 = q := by
      by_contra hn
      exact ht (if_neg hn)
    rw [if_pos he] at ht
    rw [he] at hl hr
    exact draw_positive (hv v) q a.2 ht j hl hr

section Graph

variable {E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {Δ : ℕ} (G : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (G.endPort pf ps))
  (s : PlaneShape) (B : ℕ) (b : PlaneShape → (V × Fin Δ) → ℝ)
  (S : (V × Fin Δ) → ℝ) (hv : ∀ v, Batch.Valid (table b s v) (S v))
  (owner n : ℕ)

local notation "Letter" => Lift.Symbol (Option (XDart V E Δ)) (arity s) B
local notation "Base" => Physical.chain G pf ps U x hΔ hinj s B b S hv n
local notation "Gate" => Emit.readSite G pf ps x owner (owner+1) s

theorem physical_active_table (q : Fin (n+1) → Letter) (hq : (Base).law q ≠ 0)
    (i : Fin (n+1)) (j : Fin (arity s)) (ha : active i j (Gate (q i))) :
    0 < table b s (Gate (q i)).label j.val := by
  rw [MarkovForest.law] at hq
  have h := prod_ne_zero_iff.mp hq i (mem_univ _)
  let p := (Base).pst i q
  change (Raw.tape G pf ps U x hΔ hinj n).κ i (p.map Prod.fst) (q i).1 *
    PathMarks.tick (table b s) (if i.val = n then none else Physical.tag G pf ps (q i).1)
      (Lift.incoming p) (q i).2 ≠ 0 at h
  have ht := right_ne_zero_of_mul h
  rw [if_neg (Nat.ne_of_lt ha.1)] at ht
  exact tick_positive (table b s) S hv x (Physical.tag G pf ps (q i).1)
    (Lift.incoming p) (q i).2 ht j.val ha.2.1 ha.2.2

variable [Fintype ι] [DecidableEq ι] (C : Pool (arity s) (V × Fin Δ) ι)
local notation "Aug" => physical G pf ps U x hΔ hinj s B b S hv owner n C

theorem physical_child_live
    (hm : ∀ (j : Fin (arity s)) v, 0 < table b s v j.val → ∑ k, C.prob j v k = 1)
    (u : Pos n (arity s) → Cell Letter ι) (hu : (Aug).law u ≠ 0)
    (i : Fin (n+1)) (j : Fin (arity s))
    (ha : active i j (Gate (mains (arity s) u i))) :
    ∃ k, (u (atPos i j.succ)).2 = some k ∧
      C.prob j (Gate (mains (arity s) u i)).label k ≠ 0 := by
  obtain ⟨hb,_,hc⟩ := physical_support G pf ps U x hΔ hinj s B b S hv owner n C u hu
  have hp := physical_active_table G pf ps U x hΔ hinj s B b S hv owner n
    (mains (arity s) u) hb i j ha
  exact active_live C i j _ ha (hm j _ hp) _ (hc i j)

end Graph
end CriticalCounting.Ising.Spine.Micro
