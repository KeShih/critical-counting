import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM node CA-TC: `tabConst_jointQ`

Design log `formalization/reports/CONTACTASM-design.md`. Node `ContactAsmNodes.lean:56`
(`tabConst_jointQ`, frozen statement `P_tabConst_jointQ` of `ContactAsmDefsNodes.lean:92`).
May assume node CA-B1 (`ballL_sub`, `ContactAsmNodes.lean:24`).

Source: `I4.tabConst_joint` (`IntegT4KDB.lean:152`), copied for the computable ball read
`ballReadQ` (`ContactAsmDefs.lean:62`) in place of the noncomputable `PublicTable.ballRead`
(`PublicTableBall.lean:184`). The only new fact needed beyond `tabConst_joint`'s own lemmas is
(A2) for `ballReadQ`, proved here as `ballReadQ_A2` from: `ballReadQ` has one trial with support
the singleton `{ballL P r p c}` (`ballReadQ`, `ContactAsmDefs.lean:62`); `ballL` has no duplicates
(`ballL_nodup`, `ContactAsmDefsNodes.lean:37`, reused); CA-B1 `ballL_sub` puts every member of
`ballL P r p c` in `P.gsBall r c`; and `P.gsBall_card_le` (`PublicTableBall.lean:151`) bounds
`(P.gsBall r c).card` by `(d+2)^r`. These three give `(ballL P r p c).length ≤ (d+2)^r`
(`List.toFinset_card_of_nodup` turns the nodup list into a finset of the same card, a subset of
`P.gsBall r c` by CA-B1, so bounded by `Finset.card_le_card` and `gsBall_card_le`). The row/column
bound itself is untouched: `ballReadQ`'s majorant is literally the same function
`PublicTable.ballReadJ P r a` as `PublicTable.ballRead`'s (it does not depend on which list reads
the ball, only on `P.gsBall`), so `PublicTable.ballReadJ_rowColBounded` (`PublicTableBall.lean:236`)
applies unchanged.

Reuse: `CritFPTAS.I4.tabConst_joint` (`IntegT4KDB.lean:152`, structure of the proof, `substTab_A2`,
`CBc`), `PublicTable.ballReadJ`, `PublicTable.ballReadJ_rowColBounded`, `PublicTable.A2_append`,
`RowColBounded_add` (`PublicTableBall.lean`, `PublicTableAppend.lean`), `ballL_nodup`
(`ContactAsmDefsNodes.lean:37`), `DirectedProblem.gsBall_card_le` (`PublicTableBall.lean:151`),
`List.toFinset_card_of_nodup` (Mathlib `Finset.Card`). Negative search: no existing (A2) lemma for
`ballReadQ`/`ballL` anywhere in the tree (`grep -rn "ballReadQ.*A2\|ballL.*A2"` — none besides this
file), so `ballReadQ_A2` is new.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum

variable {d : ℕ}

section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **(A2) for the computable ball read**, with the same majorant `PublicTable.ballReadJ` as the
noncomputable `PublicTable.ballRead` (`PublicTableBall.lean:224`), given CA-B1. -/
theorem ballReadQ_A2 (P : DirectedProblem V d) (r : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hB1 : ∀ (p : Option V) (c z : V), z ∈ ballL P r p c → z ∈ P.gsBall r c) :
    (ballReadQ P r).A2 a (PublicTable.ballReadJ P r a) := by
  intro t p u ℓ v
  show ∑ _i : Fin 1, ∑ T ∈ ({ballL P r p u} : Finset (List V)),
      (((if T = ballL P r p u then 1 else 0 : ℚ)) : ℝ) * Real.exp (a * T.length) *
        (if v ∈ T then 1 else 0) ≤ _
  simp only [Fin.sum_univ_one, Finset.sum_singleton, if_true, Rat.cast_one, one_mul]
  have hlen : (ballL P r p u).length ≤ (d + 2) ^ r := by
    have hsub : (ballL P r p u).toFinset ⊆ P.gsBall r u := by
      intro z hz
      rw [List.mem_toFinset] at hz
      exact hB1 p u z hz
    calc (ballL P r p u).length = (ballL P r p u).toFinset.card :=
          (List.toFinset_card_of_nodup (ballL_nodup P r p u)).symm
      _ ≤ (P.gsBall r u).card := Finset.card_le_card hsub
      _ ≤ (d + 2) ^ r := P.gsBall_card_le r u
  unfold PublicTable.ballReadJ
  by_cases hv : v ∈ ballL P r p u
  · have hvb : v ∈ P.gsBall r u := hB1 p u v hv
    rw [if_pos hv, if_pos hvb, mul_one, mul_one]
    have hle : a * ((ballL P r p u).length : ℝ) ≤ a * (((d + 2) ^ r : ℕ) : ℝ) := by
      gcongr
    exact Real.exp_le_exp.2 hle
  · rw [if_neg hv, mul_zero]
    positivity

end

/-- **CA-TC `tabConst_jointQ_proof`**: the implication from CA-B1 `ballL_sub`
(`ContactAsmNodes.lean:24`, verbatim) to the frozen CA-TC statement `tabConst_jointQ`
(`ContactAsmNodes.lean:56`, verbatim): the Q joint tables have the fixed joint constants.
Copied from `I4.tabConst_joint` (`IntegT4KDB.lean:152`), using `ballReadQ_A2` in place of
`PublicTable.ballRead_A2`. -/
theorem tabConst_jointQ_proof
    (hB1 : ∀ {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (r : ℕ)
      (p : Option V) (c z : V), z ∈ ballL P r p c → z ∈ P.gsBall r c)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Rb : ℕ) {a CJ : ℝ}
    {k₀ : ℕ} : 0 < a → ∀ {𝔗U 𝔗K : PublicTable V d}, TabConst a CJ k₀ 𝔗U →
    TabConst a CJ k₀ 𝔗K → ∀ (s : ℕ) (ℓs : Letter d),
      TabConst a (CJ + (CJ + CBc d a Rb)) (k₀ + (k₀ + 1))
        (𝔗U.append ((substTab 𝔗K s ℓs).append (ballReadQ P Rb))) := by
  intro ha 𝔗U 𝔗K hU hK s ℓs
  obtain ⟨hkU, J1, hJ1, hA1⟩ := hU
  obtain ⟨hkK, J2, hJ2, hA2⟩ := hK
  refine ⟨?_, _, RowColBounded_add hJ1 (RowColBounded_add hJ2
    (PublicTable.ballReadJ_rowColBounded P Rb a)), PublicTable.A2_append _ _ hA1
    (PublicTable.A2_append _ _ (substTab_A2 hA2 s ℓs)
      (ballReadQ_A2 P Rb ha.le (hB1 P Rb)))⟩
  show 𝔗U.k + (𝔗K.k + 1) ≤ k₀ + (k₀ + 1)
  omega
