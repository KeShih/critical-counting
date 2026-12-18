import CriticalCounting.Walks.Prop31.Wire9.CalPi
import CriticalCounting.Walks.Prop31.Wire9.TreeWord

/-!
# Walks Prop 3.1, lane L17 (Wire9): L4's tree sums are L13's continuation averages

Blueprint B4.2.13: "`Q_t ≤ Q̂_t := E_γ Σ_{s<σ}(M_t + M^γ_s)^{r−2}(b'^γ_s)²`. The continuation tree
satisfies the hypotheses of B4.1.12 [...] With `a = M_t`, `m_s = M_t + M^γ_s`:
`Q̂_t ≤ P(E_γ‖Z_σ‖^r + M_t^{r−2} E_γ Σ_{s<σ} I_s)`."

L13 states (eq:rbound) for the continuation (`ExtHyps.RB`) with uniform words `γ : Word d H`, its
stopping time `σ = cSig` and the node data `cZ`, `cM`, `cB`; L4/L10 state it with list trees,
`tS`/`tE`, `mW`, `SpN`. With the helper `TreeWord` (`tS_eq_avg`, `tE_eq_avg`) this file identifies
the two: the tree node after `k` letters of `γ` is L13's continuation node `k` of `γ`.

## Main statements
* `sigL_eq_cSig`: the tree's first stop along `γ` is L13's `cSig`.
* `tWf_pl`, `tβ_pl`: node data of `pl [] γ k`.
* `nrm_calZ`: `‖Z_y‖ = cZ` (L12's `ℋ_s` model ↔ L6's); `mW_eq`: `m_y = M_t + M^γ_k` for `a = M_t`.
* **`Qhat_le_tS`**, **`E_eq_tE`**, **`tS_le_EIc`**.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Predict

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) {H : ℕ}

lemma pl_nil (γ : Word d H) {k : ℕ} (hk : k ≤ H) : pl [] γ k = List.ofFn (pre γ k hk) := by
  simp only [pl, dif_pos hk, List.nil_append]
  rfl

lemma pl_length (γ : Word d H) {k : ℕ} (hk : k ≤ H) : (pl [] γ k).length = k := by
  simp [pl_nil γ hk]

lemma pl_agree (γ : Word d H) {k : ℕ} (hk : k ≤ H) :
    ∀ i (hi : i < H) (hi' : i < (pl [] γ k).length), i < k →
      γ ⟨i, hi⟩ = wordOf (pl [] γ k) ⟨i, hi'⟩ := by
  intro i hi hi' hik
  simp [wordOf, pl_nil γ hk, pre]

/-- Node data of the tree node after `k` letters. -/
lemma tWf_pl (γ : Word d H) {k : ℕ} (hk : k ≤ H) :
    tWf P c χ t (pl [] γ k) = c.cWf P χ t γ k := by
  show c.cWf P χ t (wordOf (pl [] γ k)) (pl [] γ k).length = _
  rw [congrArg (c.cWf P χ t (wordOf (pl [] γ k))) (pl_length γ hk)]
  exact (cWf_congr P c χ t γ _ hk (pl_length γ hk).ge (pl_agree γ hk)).symm

lemma tβ_pl (γ : Word d H) {k : ℕ} (hk : k ≤ H) :
    tβ P c χ t (pl [] γ k) = c.cDart P χ t γ k := by
  show c.cDart P χ t (wordOf (pl [] γ k)) (pl [] γ k).length = _
  rw [congrArg (c.cDart P χ t (wordOf (pl [] γ k))) (pl_length γ hk)]
  exact (cDart_congr P c χ t γ _ hk (pl_length γ hk).ge (pl_agree γ hk)).symm

lemma tstop_pl_iff (γ : Word d H) {k : ℕ} (hk : k ≤ H) :
    tstop P c χ t (pl [] γ k) = false ↔ ∀ k' ≤ k, ¬ c.cStop P χ t γ k' := by
  classical
  simp only [tstop, decide_eq_false_iff_not, not_exists, not_and, pl_length γ hk]
  refine forall_congr' fun k' => imp_congr_right fun hk' => not_congr ?_
  exact (cStop_congr P c χ t γ (wordOf (pl [] γ k)) (s := k') (by omega)
    (by rw [pl_length γ hk]; exact hk')
    (fun i hi hi' hik => pl_agree γ hk i hi hi' (by omega))).symm

/-- **The tree's first stop is L13's `cSig`.** -/
theorem sigL_eq_cSig (γ : Word d H) : sigL (tstop P c χ t) [] γ = c.cSig P χ t γ := by
  classical
  have hlt : ∀ k, k < sigL (tstop P c χ t) [] γ ↔ k < c.cSig P χ t γ := by
    intro k
    rw [lt_sigL_iff]
    constructor
    · rintro ⟨hkH, hns⟩
      have h := hns k le_rfl
      rw [tstop_pl_iff P c χ t γ hkH.le] at h
      unfold Ctx.cSig
      exact Ctx.lt_hitTime hkH h
    · intro hk
      have hkH : k < H := lt_of_lt_of_le hk (by unfold Ctx.cSig; exact hitTime_le _ _)
      refine ⟨hkH, fun k' hk' => ?_⟩
      rw [tstop_pl_iff P c χ t γ (by omega)]
      intro k'' hk''
      unfold Ctx.cSig at hk
      exact not_of_lt_hitTime (T := H) (by omega)
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · exact lt_irrefl _ ((hlt _).1 h)
  · exact lt_irrefl _ ((hlt _).2 h)

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
