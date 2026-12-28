import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [PREF-MAX] `pref_max` (obligation `scforest`, leaf helper)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:132` (v2), theorem `pref_max`, whose type is
the proposition `PrefMaxStmt` (`SCForestDefsNodes.lean:248`). Proved here as `N.pref_max` (the name
used by the assembly generator, report §11.2) and restated as `pref_max_proof` in
`CritFPTAS.SCForest`; both have the verbatim frozen type. No `may_assume` hypothesis is used.

Source (forest.md line 3: "We may maximize over polynomially many such charges by summing their
exponential moments"; §1: "Sum the exponential estimates over lengths `t ≤ n`"; report R-4).

## Proof

* `pref_max_exp_le` (pointwise, induction along `Fin.tail`, i.e. along prefixes, following the
  pattern of `sm_liveMax_le`, ScaleMain): for `c ≥ 0` and any `g ≥ 0` that dominates `exp(c F)` on
  live words, `exp(c · liveMax live F t w) ≤ 1 + Σ_{s ≤ t} g_s(P_s)`, the prefix values read with
  `SCGreen.preVal`. (`exp(c·max(a,b)) ≤ exp(ca) + exp(cb)`; the `0` of the running maximum gives
  the `1`.) The nonnegativity of `Φ` is not needed.
* Take `g_s(u) = 1_{bare-live}(u) · exp(c Φ(barePath u))`. Marginalize each prefix term with
  `SCGreen.sum_mass_wpre` (needs `2 ≤ d`); the total mass is `1` (`sum_mass_wpre` at `j = 0`).
* The level-`s` term is at most `K` (the hypothesis at `t = s`), and it vanishes for `s ≥ |S|`:
  on a bare-live word of length `s` the bare path is a `Nodup` list of length `s + 1` inside the
  visited set `⊆ S` (`SCGreen.bare_path_mass_spec`, `DirectedProblem.bdc_inv`,
  `List.toFinset_card_of_nodup`). So at most `|S|` lengths contribute.
* `K ≥ 0` follows from the hypothesis at `t = 0` (a sum of nonnegative terms).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

section prefmax

variable {d : ℕ}

/-- For `s ≤ t`, the value on the prefix of length `s` of a word of length `t + 1` equals the value
on the prefix of length `s` of its tail. -/
lemma pref_max_preVal_tail (g : Fn d) {t : ℕ} (w : Word d (t + 1)) {s : ℕ} (hs : s ≤ t) :
    preVal g w s = preVal g (Fin.tail w) s := by
  unfold preVal
  rw [dif_pos (show s ≤ t + 1 by omega), dif_pos hs, barePath_wpre_tail w s _ hs]

/-- The value on the prefix of full length is the value on the word. -/
lemma pref_max_preVal_self (g : Fn d) {t : ℕ} (w : Word d t) : preVal g w t = g t w := by
  unfold preVal
  rw [dif_pos le_rfl, barePath_wpre_self]

/-- `exp(max a b) ≤ exp a + exp b`. -/
lemma pref_max_exp_max_le (a b : ℝ) : Real.exp (max a b) ≤ Real.exp a + Real.exp b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [Real.exp_pos a]
  · rw [max_eq_left h]; linarith [Real.exp_pos b]

/-- **Pointwise prefix-maximum bound.** For `c ≥ 0` and any nonnegative `g` dominating `exp(c F)`
on live words, `exp(c · max(0, max{F(P_s) : s ≤ t, P_s live})) ≤ 1 + Σ_{s ≤ t} g(P_s)`. -/
lemma pref_max_exp_le (live : LiveP d) (F g : Fn d) {c : ℝ} (hc : 0 ≤ c)
    (hg0 : ∀ t (w : Word d t), 0 ≤ g t w)
    (hFg : ∀ t (w : Word d t), live t w → Real.exp (c * F t w) ≤ g t w) :
    ∀ (t : ℕ) (w : Word d t),
      Real.exp (c * liveMax live F t w) ≤ 1 + ∑ s ∈ range (t + 1), preVal g w s
  | 0, w => by
    rw [sum_range_one, pref_max_preVal_self]
    show Real.exp (c * liveMaxFrom live 0 F 0 w) ≤ _
    rw [liveMaxFrom]
    split_ifs with h
    · rw [mul_max_of_nonneg _ _ hc, mul_zero]
      have h1 := pref_max_exp_max_le 0 (c * F 0 w)
      rw [Real.exp_zero] at h1
      linarith [hFg 0 w h.2]
    · rw [mul_zero, Real.exp_zero]
      linarith [hg0 0 w]
  | t + 1, w => by
    have ih : Real.exp (c * liveMaxFrom live 0 F t (Fin.tail w)) ≤
        1 + ∑ s ∈ range (t + 1), preVal g (Fin.tail w) s :=
      pref_max_exp_le live F g hc hg0 hFg t (Fin.tail w)
    rw [sum_range_succ, pref_max_preVal_self,
      sum_congr rfl (fun s hs => pref_max_preVal_tail g w (Nat.lt_succ_iff.1 (mem_range.1 hs)))]
    show Real.exp (c * liveMaxFrom live 0 F (t + 1) w) ≤ _
    rw [liveMaxFrom]
    split_ifs with h
    · rw [mul_max_of_nonneg _ _ hc]
      have h1 := pref_max_exp_max_le (c * liveMaxFrom live 0 F t (Fin.tail w)) (c * F (t + 1) w)
      linarith [hFg (t + 1) w h.2]
    · linarith [hg0 (t + 1) w]

/-- **[PREF-MAX] Suprema over prefixes** (frozen statement `pref_max`, `SCForestNodes.lean:132`,
verbatim type; forest.md line 3: "We may maximize over polynomially many such charges by summing
their exponential moments"; §1: "Sum the exponential estimates over lengths `t ≤ n`"). -/
theorem pref_max {d : ℕ} (hd : 2 ≤ d) : PrefMaxStmt d := by
  unfold PrefMaxStmt
  intro V _ _ P Φ c K hc _hΦ hK N
  set g : Fn d := fun _ u =>
    if (P.bareRun u).isSome then Real.exp (c * Φ (barePath P u)) else 0 with hg
  have hg0 : ∀ t (w : Word d t), 0 ≤ g t w := fun t w => by
    simp only [hg]
    split_ifs <;> positivity
  have hFg : ∀ t (w : Word d t), P.bareLiveP t w →
      Real.exp (c * (fun _ w' => Φ (barePath P w')) t w) ≤ g t w := by
    intro t w h
    simp only [hg]
    rw [if_pos (show (P.bareRun w).isSome = true from h)]
  have hmass : ∀ t, 0 ≤ mass d t := fun t => by unfold mass; positivity
  -- the level-`s` term is the hypothesis at `t = s`
  have hT : ∀ s, ∑ u : Word d s, mass d s * g s u ≤ K := fun s => by
    refine le_trans (le_of_eq ?_) (hK s)
    refine sum_congr rfl fun u _ => ?_
    simp only [hg, mul_ite, mul_zero]
  -- no bare-live word has length `≥ |S|`
  have hT0 : ∀ s, P.S.card ≤ s → ∑ u : Word d s, mass d s * g s u = 0 := by
    intro s hs
    refine sum_eq_zero fun u _ => ?_
    have hgu : g s u = 0 := by
      simp only [hg]
      split_ifs with h
      · exfalso
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨hlive, hlen, -, hvis, -⟩ := bare_path_mass_spec P u bs hbs
        have hsub : (barePath P u).toFinset ⊆ P.S := fun x hx =>
          (P.bdc_inv u bs hbs).2 ((hvis x).2 (List.mem_toFinset.1 hx))
        have hc' := card_le_card hsub
        rw [List.toFinset_card_of_nodup hlive.2.1, hlen] at hc'
        omega
      · rfl
    rw [hgu, mul_zero]
  have hK0 : 0 ≤ K := le_trans (sum_nonneg fun u _ => mul_nonneg (hmass 0) (hg0 0 u)) (hT 0)
  have hpt := pref_max_exp_le P.bareLiveP (fun _ w' => Φ (barePath P w')) g hc hg0 hFg N
  calc ∑ w : Word d N, mass d N *
        Real.exp (c * liveMax P.bareLiveP (fun _ w' => Φ (barePath P w')) N w)
      ≤ ∑ w : Word d N, mass d N * (1 + ∑ s ∈ range (N + 1), preVal g w s) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hmass N)
    _ = ∑ w : Word d N, mass d N +
          ∑ s ∈ range (N + 1), ∑ w : Word d N, mass d N * preVal g w s := by
        rw [sum_comm (s := range (N + 1))]
        simp only [mul_add, mul_one, sum_add_distrib, mul_sum]
    _ = 1 + ∑ s ∈ range (N + 1), ∑ u : Word d s, mass d s * g s u := by
        congr 1
        · have h0 := sum_mass_wpre hd (Nat.zero_le N) (fun _ => (1 : ℝ))
          simp only [mul_one] at h0
          rw [h0]
          simp [mass]
        · refine sum_congr rfl fun s hs => ?_
          have hsN : s ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hs)
          rw [← sum_mass_wpre hd hsN (g s)]
          refine sum_congr rfl fun w _ => ?_
          simp only [preVal, dif_pos hsN]
    _ ≤ 1 + (P.S.card : ℝ) * K := by
        have h1 : ∑ s ∈ range (N + 1), ∑ u : Word d s, mass d s * g s u =
            ∑ s ∈ (range (N + 1)).filter (fun s => s < P.S.card),
              ∑ u : Word d s, mass d s * g s u := by
          refine (sum_filter_of_ne fun s _ hne => ?_).symm
          by_contra h
          exact hne (hT0 s (not_lt.1 h))
        have h2 : ((range (N + 1)).filter (fun s => s < P.S.card)).card ≤ P.S.card := by
          calc ((range (N + 1)).filter (fun s => s < P.S.card)).card
              ≤ (range P.S.card).card :=
                card_le_card fun s hs => mem_range.2 (mem_filter.1 hs).2
            _ = P.S.card := card_range _
        have h3 := sum_le_card_nsmul ((range (N + 1)).filter (fun s => s < P.S.card))
          (fun s => ∑ u : Word d s, mass d s * g s u) K fun s _ => hT s
        rw [nsmul_eq_mul] at h3
        have h4 : (((range (N + 1)).filter (fun s => s < P.S.card)).card : ℝ) * K ≤
            (P.S.card : ℝ) * K :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hK0
        rw [h1]
        linarith

end prefmax

end N

/-- **[PREF-MAX]** under the task name `pref_max_proof` (verbatim frozen type of `pref_max`,
`SCForestNodes.lean:132`), alongside `condE_path_proof` and `rev_charge_proof`. -/
theorem pref_max_proof {d : ℕ} (hd : 2 ≤ d) : PrefMaxStmt d :=
  N.pref_max hd

end SCForest
end CritFPTAS
