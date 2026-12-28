import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [IM-BARE] `bareDisp_prefixDom` (obligation `sngreen`)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:436` (v2, sha256 `37140638…b7b939`);
hypothesis form `bareDisp_prefixDom_of`, `frozen-snapshots/sngreen/PlanCheck.lean:570` (sha256
`b36690f9…0a0e`). Proved here as `bareDisp_prefixDom_of` (signature copied verbatim from the
PlanCheck stub, `P` explicit) and `bareDisp_prefixDom_proof` (same type, alias). The three explicit
hypotheses are the frozen statements of the assumed nodes [REV-MASS] `bare_path_mass`,
[REV-PRE] `barePath_wpre` and [FC-MARG] `sum_mass_wpre` (plan §11.3); the assembler discharges them
with those theorems (PlanCheck:590). The hypothesis `hd : 2 ≤ d` of the frozen statement is not used
by this proof (it is used by the assumed nodes).

Source (docstring of the frozen statement; G1-clocks.md §10 item 1, "two independent stopped bare
walks"; forest.md §1, "The probability mass of a prescribed live prefix of length `t` is at most
`C d^{-t}`"): the display law of the stopped bare walk at any horizon has prefix-extension masses at
most `d^{-(|τ|-1)}`.

Proof.
* `bareLast P w` is the bare path of a bare-live prefix `wpre w m` of `w` (`bareDisp_prefixDom_bareLast`,
  induction on the length: at `t + 1` either `w` is bare-live and `m = t + 1`, or
  `bareLast P w = bareLast P (Fin.tail w)` and the prefixes of the tail are prefixes of `w`), and
  a bare-live word of length `m` has a bare path of length `m + 1` (`bareDisp_prefixDom_length`).
* Hence, for a live `τ ≠ []` with `τ <:+ bareLast P w`, `j := |τ| - 1 ≤ m ≤ n` and, by
  `List.suffix_iff_eq_drop` and `h_barePath_wpre` on `wpre w m`, `barePath P (wpre w j) = τ`; a
  nonempty bare path forces the word to be bare-live (`bareDisp_prefixDom_live_of_ne_nil`)
  (`bareDisp_prefixDom_suffix`).
* Swapping the sums (`Finset.sum_comm`, `Finset.sum_ite_eq`), the prefix-extension mass of `τ` is
  at most `Σ_w mass_n · [τ <:+ bareLast P w]`. If `j > n` this vanishes. Otherwise it is at most
  `Σ_w mass_n · f(wpre w j)` with `f u = [u bare-live] · [barePath P u = τ]`; `h_sum_mass_wpre`
  passes to length `j`, and `h_bare_path_mass` with `Φ = fun l => if l = τ then 1 else 0`
  (`Finset.sum_ite_eq'`) gives at most `d^{-j}`.

Reused (exact names): `SCGreen.PrefixDom`, `SCGreen.bareDisp`, `SCGreen.bareLast`,
`SCGreen.barePath`, `SCGreen.wpre` (SCGreenDefs); `DirectedProblem.bareRun` (ScaleLocal:1159, its
defining equation at `t + 1`); `Walks.liveSet`, `Walks.mem_liveSet`, `Walks.IsLive` (WalksModel);
`CritFPTAS.mass` (Histories:34); Lean core `List.suffix_iff_eq_drop`, `List.IsSuffix.length_le`,
`List.length_pos_iff`; Mathlib `Finset.sum_comm`, `Finset.sum_ite_eq`, `Finset.sum_ite_eq'`,
`Finset.sum_le_sum`, `Finset.sum_nonneg`, `Option.isSome_iff_exists`. The `wpre`/tail helpers follow
the pattern of `barePath_wpre_self`/`barePath_wpre_tail` (node file `sngreenN_barePath_wpre`), copied
under node-prefixed names (node files are imported together by `sngreenFinal`, so no node file
imports another). Nothing new is defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section bareaux

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The prefix of full length is the word itself. -/
lemma bareDisp_prefixDom_wpre_self {t : ℕ} (w : Word d t) (h : t ≤ t) : wpre w t h = w := by
  funext i
  simp only [wpre]
  congr 1
  apply Fin.ext
  simp

/-- For `m ≤ t`, the prefix of length `m` of the tail of a word of length `t + 1` is its prefix of
length `m`. -/
lemma bareDisp_prefixDom_wpre_tail {t : ℕ} (w : Word d (t + 1)) (m : ℕ) (hm : m ≤ t)
    (hm' : m ≤ t + 1) : wpre (Fin.tail w) m hm = wpre w m hm' := by
  funext i
  simp only [wpre, Fin.tail]
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

/-- Prefixes of prefixes are prefixes. -/
lemma bareDisp_prefixDom_wpre_wpre {N m j : ℕ} (w : Word d N) (hm : m ≤ N) (hj : j ≤ m)
    (hjN : j ≤ N) : wpre (wpre w m hm) j hj = wpre w j hjN := by
  funext i
  simp only [wpre]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- The tail of a bare-live word is bare-live (`bareRun` at `t + 1` binds the run of the tail). -/
lemma bareDisp_prefixDom_tail_live {t : ℕ} (w : Word d (t + 1))
    (hw : (P.bareRun w).isSome = true) : (P.bareRun (Fin.tail w)).isSome = true := by
  cases h : P.bareRun (Fin.tail w) with
  | none =>
    have e : P.bareRun w = (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) := rfl
    rw [e, h] at hw
    simp at hw
  | some _ => rfl

/-- On a bare-live word of length `t` the bare path has `t + 1` vertices. -/
lemma bareDisp_prefixDom_length {t : ℕ} (w : Word d t) (hw : (P.bareRun w).isSome = true) :
    (barePath P w).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hw
    have hbp : barePath P w = bs.cur :: barePath P (Fin.tail w) := by
      simp only [barePath, hbs]
    rw [hbp, List.length_cons, ih (Fin.tail w) (bareDisp_prefixDom_tail_live P w hw)]

/-- A word with a nonempty bare path is bare-live (`barePath` is `[]` on bare-dead words). -/
lemma bareDisp_prefixDom_live_of_ne_nil {t : ℕ} (w : Word d t) (h : barePath P w ≠ []) :
    (P.bareRun w).isSome = true := by
  cases t with
  | zero => rfl
  | succ t =>
    cases hb : P.bareRun w with
    | none =>
      exfalso
      apply h
      simp only [barePath, hb]
    | some _ => rfl

/-- The display of the stopped bare walk is the bare path of a bare-live prefix. -/
lemma bareDisp_prefixDom_bareLast {t : ℕ} (w : Word d t) :
    ∃ m, ∃ hm : m ≤ t, (P.bareRun (wpre w m hm)).isSome = true ∧
      bareLast P w = barePath P (wpre w m hm) := by
  induction t with
  | zero => exact ⟨0, le_rfl, rfl, rfl⟩
  | succ t ih =>
    cases hb : P.bareRun w with
    | some bs =>
      refine ⟨t + 1, le_rfl, ?_, ?_⟩
      · rw [bareDisp_prefixDom_wpre_self, hb]
        rfl
      · rw [bareDisp_prefixDom_wpre_self]
        simp only [bareLast, hb]
    | none =>
      obtain ⟨m, hm, hlive, heq⟩ := ih (Fin.tail w)
      have hm' : m ≤ t + 1 := hm.trans (Nat.le_succ t)
      refine ⟨m, hm', ?_, ?_⟩
      · rw [← bareDisp_prefixDom_wpre_tail w m hm hm']
        exact hlive
      · rw [← bareDisp_prefixDom_wpre_tail w m hm hm', ← heq]
        simp only [bareLast, hb]

/-- **Key step.** If a nonempty `τ` is a suffix (an initial segment in time) of the display of the
stopped bare walk on `w`, then `j = |τ| - 1 ≤ n`, the prefix `wpre w j` is bare-live and its bare
path is `τ`. -/
lemma bareDisp_prefixDom_suffix
    (h_barePath_wpre : ∀ (t : ℕ) (w : Word d t), (P.bareRun w).isSome = true → ∀ (m : ℕ)
      (hm : m ≤ t), barePath P (wpre w m hm) = (barePath P w).drop (t - m))
    {n : ℕ} (w : Word d n) {τ : List V} (hτ : τ ≠ []) (hsuf : τ <:+ bareLast P w) :
    ∃ hj : τ.length - 1 ≤ n, (P.bareRun (wpre w (τ.length - 1) hj)).isSome = true ∧
      barePath P (wpre w (τ.length - 1) hj) = τ := by
  obtain ⟨m, hm, hlive, heq⟩ := bareDisp_prefixDom_bareLast P w
  rw [heq] at hsuf
  have hlen := bareDisp_prefixDom_length P _ hlive
  have hle := hsuf.length_le
  have hpos : 0 < τ.length := List.length_pos_iff.mpr hτ
  have hjm : τ.length - 1 ≤ m := by omega
  have hjn : τ.length - 1 ≤ n := hjm.trans hm
  have hdrop := List.suffix_iff_eq_drop.mp hsuf
  have hpath : barePath P (wpre w (τ.length - 1) hjn) = τ := by
    rw [← bareDisp_prefixDom_wpre_wpre w hm hjm hjn, h_barePath_wpre m _ hlive _ hjm]
    calc (barePath P (wpre w m hm)).drop (m - (τ.length - 1))
        = (barePath P (wpre w m hm)).drop
            ((barePath P (wpre w m hm)).length - τ.length) := by
          rw [hlen]
          congr 1
          omega
      _ = τ := hdrop.symm
  refine ⟨hjn, bareDisp_prefixDom_live_of_ne_nil P _ ?_, hpath⟩
  rw [hpath]
  exact hτ

end bareaux

section rev

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

set_option linter.unusedVariables false in
/-- **[IM-BARE] The stopped bare walk is prefix dominated**, from the assumed nodes [REV-MASS]
`bare_path_mass`, [REV-PRE] `barePath_wpre` and [FC-MARG] `sum_mass_wpre` (signature verbatim from
`frozen-snapshots/sngreen/PlanCheck.lean:570`). Source (forest.md §1): "The probability mass of a
prescribed live prefix of length `t` is at most `C d^{-t}`"; here `C = 1`. -/
theorem bareDisp_prefixDom_of
    (h_bare_path_mass : ∀ (Φ : List V → ℝ) (t : ℕ),
      ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t * Φ (barePath P w) else 0) =
        ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
          ((d : ℝ)⁻¹) ^ t * Φ l)
    (h_barePath_wpre : ∀ (t : ℕ) (w : Word d t), (P.bareRun w).isSome = true → ∀ (m : ℕ)
      (hm : m ≤ t), barePath P (wpre w m hm) = (barePath P w).drop (t - m))
    (h_sum_mass_wpre : ∀ (N j : ℕ) (hj : j ≤ N) (f : Word d j → ℝ),
      ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u)
    (hd : 2 ≤ d) (n : ℕ) :
    PrefixDom P.GS d P.root (liveSet P.GS P.root) (bareDisp P n) 1 := by
  have hmass : ∀ t, 0 ≤ mass d t := fun t => by unfold mass; positivity
  refine ⟨zero_le_one, subset_rfl, fun l _ => ?_, fun τ hτ => ?_⟩
  · unfold bareDisp
    exact Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact hmass n
      · exact le_rfl
  · have hτne : τ ≠ [] := by
      intro h
      have hl := ((mem_liveSet P.GS).1 hτ).1
      rw [h] at hl
      simp at hl
    -- swap the sums: the prefix mass is at most the mass of `{τ <:+ bareLast P w}`
    have h1 : ∑ l ∈ (liveSet P.GS P.root).filter (fun l => τ <:+ l), bareDisp P n l ≤
        ∑ w : Word d n, (if τ <:+ bareLast P w then mass d n else 0) := by
      unfold bareDisp
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Finset.sum_ite_eq]
      by_cases hs : τ <:+ bareLast P w
      · rw [if_pos hs]
        split_ifs
        · exact le_rfl
        · exact hmass n
      · rw [if_neg hs, if_neg]
        intro hmem
        exact hs (Finset.mem_filter.1 hmem).2
    refine h1.trans ?_
    rw [one_mul]
    by_cases hjn : τ.length - 1 ≤ n
    · -- the prefix of length `j = |τ| - 1` carries the event
      let Φ : List V → ℝ := fun l => if l = τ then 1 else 0
      let f : Word d (τ.length - 1) → ℝ := fun u =>
        if (P.bareRun u).isSome then Φ (barePath P u) else 0
      have hf0 : ∀ u, 0 ≤ f u := fun u => by
        simp only [f, Φ]
        split_ifs <;> norm_num
      have h2 : ∑ w : Word d n, (if τ <:+ bareLast P w then mass d n else 0) ≤
          ∑ w : Word d n, mass d n * f (wpre w (τ.length - 1) hjn) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hs : τ <:+ bareLast P w
        · obtain ⟨hj', hlive, hpath⟩ := bareDisp_prefixDom_suffix P h_barePath_wpre w hτne hs
          rw [if_pos hs]
          have hf1 : f (wpre w (τ.length - 1) hjn) = 1 := by
            simp only [f, Φ]
            rw [if_pos hlive, if_pos hpath]
          rw [hf1, mul_one]
        · rw [if_neg hs]
          exact mul_nonneg (hmass n) (hf0 _)
      have h3 : ∑ u : Word d (τ.length - 1), mass d (τ.length - 1) * f u =
          ∑ u : Word d (τ.length - 1), (if (P.bareRun u).isSome then
            mass d (τ.length - 1) * Φ (barePath P u) else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [f]
        split_ifs
        · rfl
        · rw [mul_zero]
      have h4 : ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = τ.length - 1 + 1),
          ((d : ℝ)⁻¹) ^ (τ.length - 1) * Φ l ≤ ((d : ℝ)⁻¹) ^ (τ.length - 1) := by
        simp only [Φ, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity
      calc ∑ w : Word d n, (if τ <:+ bareLast P w then mass d n else 0)
          ≤ ∑ w : Word d n, mass d n * f (wpre w (τ.length - 1) hjn) := h2
        _ = ∑ u : Word d (τ.length - 1), mass d (τ.length - 1) * f u :=
          h_sum_mass_wpre n (τ.length - 1) hjn f
        _ = ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = τ.length - 1 + 1),
              ((d : ℝ)⁻¹) ^ (τ.length - 1) * Φ l := by
          rw [h3]
          exact h_bare_path_mass Φ (τ.length - 1)
        _ ≤ ((d : ℝ)⁻¹) ^ (τ.length - 1) := h4
    · -- `τ` is longer than any display at horizon `n`: the event is empty
      have h0 : ∑ w : Word d n, (if τ <:+ bareLast P w then mass d n else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => if_neg fun hs => ?_
        obtain ⟨hj', -, -⟩ := bareDisp_prefixDom_suffix P h_barePath_wpre w hτne hs
        exact hjn hj'
      rw [h0]
      positivity

set_option linter.unusedVariables false in
/-- **[IM-BARE]** under the name requested by the workflow task (same type as
`bareDisp_prefixDom_of`). -/
theorem bareDisp_prefixDom_proof
    (h_bare_path_mass : ∀ (Φ : List V → ℝ) (t : ℕ),
      ∑ w : Word d t, (if (P.bareRun w).isSome then mass d t * Φ (barePath P w) else 0) =
        ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 1),
          ((d : ℝ)⁻¹) ^ t * Φ l)
    (h_barePath_wpre : ∀ (t : ℕ) (w : Word d t), (P.bareRun w).isSome = true → ∀ (m : ℕ)
      (hm : m ≤ t), barePath P (wpre w m hm) = (barePath P w).drop (t - m))
    (h_sum_mass_wpre : ∀ (N j : ℕ) (hj : j ≤ N) (f : Word d j → ℝ),
      ∑ w : Word d N, mass d N * f (wpre w j hj) = ∑ u : Word d j, mass d j * f u)
    (hd : 2 ≤ d) (n : ℕ) :
    PrefixDom P.GS d P.root (liveSet P.GS P.root) (bareDisp P n) 1 :=
  bareDisp_prefixDom_of P h_bare_path_mass h_barePath_wpre h_sum_mass_wpre hd n

end rev

end SCGreen
end CritFPTAS
