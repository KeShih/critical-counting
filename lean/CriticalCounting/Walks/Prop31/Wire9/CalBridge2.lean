import CriticalCounting.Walks.Prop31.Wire9.CalBridge

/-!
# Walks Prop 3.1, lane L17 (Wire9): L13's `Q̂_t`, `E_γ‖Z_σ‖^r`, `E_γΣ I_s` as L4 tree sums

Blueprint B4.2.13 (see `CalBridge.lean`): the process of the calibrated continuation tree on L6's
`ℋ_s` (L12's `liftSysL6`) has `‖Z_y‖ = cZ` and `m_y = M_t + M^γ_k` (for `a = M_t`), so L13's
quantities are L4's tree sums.

## Main statements
* `nrm_calZ`, `nrm_calZ_child`: norms of the tree process are L13's `‖W̃ u‖` (L6's model).
* `max_sup'_eq`: `max(a+x₀, max_i(a+x_i)) = a + max(x₀, fold max 0 x)`.
* **`Qhat_le_tS`**: `Q̂_t ≤ C_b · tS(m^{r−2} S')` given `b'² ≤ C_b S'` before the stop.
* **`E_eq_tE`**: `E_γ cZ(σ)^r = tE(‖Z‖^r)`. **`tS_le_EIc`**: `tS(I) ≤ E_γ Σ_{s<σ} I_s` for `I ≤`
  L13's row functional before the stop.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Predict

lemma max_sup'_eq {d : ℕ} [NeZero d] (a x0 : ℝ) (x : Fin d → ℝ) (h0 : 0 ≤ x0)
    (hx : ∀ i, 0 ≤ x i) :
    max (a + x0) (univ.sup' univ_fin_nonempty fun i => a + x i) =
      a + max x0 (univ.fold max 0 x) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' (univ_fin_nonempty (d := d)) x
  have hF : univ.fold max 0 x = x i₀ := by
    refine le_antisymm ((fold_max_le _).2 ⟨hx i₀, fun i _ => ?_⟩)
      ((le_fold_max _).2 (Or.inr ⟨i₀, mem_univ _, le_rfl⟩))
    rw [← hi₀]; exact le_sup' x (mem_univ i)
  have hS : (univ.sup' univ_fin_nonempty fun i => a + x i) = a + x i₀ := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (le_sup' (fun i => a + x i) (mem_univ i₀))
    have : x i ≤ x i₀ := by rw [← hi₀]; exact le_sup' x (mem_univ i)
    linarith
  rw [hF, hS, max_add_add_left]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

namespace Ctx'

variable {m : ℕ} {ℓ : Fin m → ℕ} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) {H : ℕ}
  (hρw : c.ρw = rhoS ρ) (hα : 0 < c.α)

/-- The tree process on L6's `ℋ_s`. -/
abbrev Zt : List (Fin d) → AsgS (Supp ρ) c.s → ℂ :=
  calZ P c χ t (liftSysL6 (rhoS_pos ρ) c.s hα) (sgnB c.sg) (res c.s c.u)

include hρw in
/-- **`‖Z_y‖ = ‖W̃_y u‖`** (L6's norm). -/
lemma nrm_calZ (y : List (Fin d)) :
    Transport.nrm (piW (rhoS ρ) c.s) (Zt P c χ t hα y) =
      Word.nrm c.ρw c.s (lift c.ρw c.α c.s c.sg
        (nodeW G d c.κ₀ c.b (c.vT P) (tWf P c χ t y) ((tβ P c χ t y).map Prod.fst)) c.u) := by
  simp only [Zt, calZ, nW_eq_res]
  rw [liftSysL6_L, Sec8.nrm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  unfold Transport.nrm Word.nrm
  rw [← nrm2_eq (rhoS_pos ρ) c.s, hρw]

include hρw in
lemma nrm_calZ_child (y : List (Fin d)) (i : Fin d) :
    Transport.nrm (piW (rhoS ρ) c.s) (Zt P c χ t hα (y ++ [i])) =
      Word.nrm c.ρw c.s (lift c.ρw c.α c.s c.sg (nodeW G d c.κ₀ c.b (c.vT P)
        (fun a => chRes P (tWf P c χ t y a) (tβ P c χ t y) i) (slotNbO P (tβ P c χ t y) i)) c.u) := by
  simp only [Zt, calZ, nW_snoc, cW_eq_res]
  rw [liftSysL6_L, Sec8.nrm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  unfold Transport.nrm Word.nrm
  rw [← nrm2_eq (rhoS_pos ρ) c.s, hρw]

include hρw in
/-- `cZ` is the norm of the tree process at the node after `k` letters. -/
lemma cZ_eq (γ : Word d H) {k : ℕ} (hk : k ≤ H) :
    c.cZ P χ t γ k = Transport.nrm (piW (rhoS ρ) c.s) (Zt P c χ t hα (pl [] γ k)) := by
  rw [nrm_calZ P c χ t hρw hα, tWf_pl P c χ t γ hk, tβ_pl P c χ t γ hk]
  rfl

include hρw in
/-- **`m_y = M_t + M^γ_k`** for `a = M_t`. -/
lemma mW_eq [NeZero d] (γ : Word d H) {k : ℕ} (hk : k ≤ H) (a : ℝ) :
    mW (piW (rhoS ρ) c.s) (Zt P c χ t hα) a (pl [] γ k) = a + c.cM P χ t γ k := by
  unfold mW lW
  simp only [nrm_calZ_child P c χ t hρw hα, nrm_calZ P c χ t hρw hα]
  refine (max_sup'_eq _ _ _ (Real.sqrt_nonneg _) (fun i => Real.sqrt_nonneg _)).trans ?_
  simp only [Ctx.cM, Mnode, tWf_pl P c χ t γ hk, tβ_pl P c χ t γ hk]
  rfl

variable {r : ℝ}

include hρw in
/-- **`Q̂_t ≤ C_b · tS(m^{r−2} S')`**. -/
theorem Qhat_le_tS [NeZero d] (hd : 0 < d) (R : List (Fin d) → Row d (AsgS (Supp ρ) c.s)) {Cb : ℝ}
    (hCb : 0 ≤ Cb)
    (hbp : ∀ (γ : Word d H) k, k < c.cSig P χ t γ →
      c.cB P χ t γ k ^ 2 ≤ Cb * SpN (piW (rhoS ρ) c.s) R (Zt P c χ t hα) (pl [] γ k)) :
    c.Qhat P H r χ t ≤ Cb * tS (tstop P c χ t)
      (fun y => mW (piW (rhoS ρ) c.s) (Zt P c χ t hα) (c.μC P χ t) y ^ (r - 2) *
        SpN (piW (rhoS ρ) c.s) R (Zt P c χ t hα) y) [] H := by
  classical
  rw [tS_eq_avg hd, mul_left_comm, mul_sum]
  unfold Ctx.Qhat
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => ?_) (by positivity)
  rw [sigL_eq_cSig, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_range.1 hk
  have hkH : k ≤ H := (hk'.le.trans (by unfold Ctx.cSig; exact hitTime_le _ _))
  rw [mW_eq P c χ t hρw hα γ hkH]
  have hm : 0 ≤ (c.μC P χ t + c.cM P χ t γ k) ^ (r - 2) :=
    Real.rpow_nonneg (add_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _))
      ((Real.sqrt_nonneg _).trans (le_max_left _ _))) _
  calc (c.μC P χ t + c.cM P χ t γ k) ^ (r - 2) * c.cB P χ t γ k ^ 2
      ≤ (c.μC P χ t + c.cM P χ t γ k) ^ (r - 2) *
          (Cb * SpN (piW (rhoS ρ) c.s) R (Zt P c χ t hα) (pl [] γ k)) :=
        mul_le_mul_of_nonneg_left (hbp γ k hk') hm
    _ = _ := by ring

include hρw in
/-- **`E_γ cZ(σ)^r = tE(‖Z‖^r)`**. -/
theorem E_eq_tE (hd : 0 < d) :
    (wordFilt d H hd).E (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) =
      tE (tstop P c χ t) (fun y => Transport.nrm (piW (rhoS ρ) c.s) (Zt P c χ t hα y) ^ r) [] H := by
  classical
  rw [tE_eq_avg hd, FinFilt.E, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  simp only [wordFilt]
  rw [sigL_eq_cSig, cZ_eq P c χ t hρw hα γ (by unfold Ctx.cSig; exact hitTime_le _ _)]

/-- **`tS(I) ≤ E_γ Σ_{s<σ} I_s`** for a tree functional dominated by L13's row functional. -/
theorem tS_le_EIc (hd : 0 < d) (Itr : List (Fin d) → ℝ) (I : Word d H → ℕ → ℝ)
    (hI : ∀ (γ : Word d H) k, k < c.cSig P χ t γ → Itr (pl [] γ k) ≤ I γ k) :
    tS (tstop P c χ t) Itr [] H ≤ c.EIc P hd H I χ t := by
  rw [tS_eq_avg hd, Ctx.EIc, FinFilt.E, mul_sum]
  refine sum_le_sum fun γ _ => ?_
  simp only [wordFilt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sigL_eq_cSig]
  exact sum_le_sum fun k hk => hI γ k (mem_range.1 hk)

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
