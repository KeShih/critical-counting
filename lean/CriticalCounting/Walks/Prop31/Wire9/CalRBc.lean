import CriticalCounting.Walks.Prop31.Wire9.CalIdom3

/-!
# Walks Prop 3.1, lane L17 (Wire9): `ExtHyps.RB` for one context of the concrete system

Blueprint B4.2.13 assembled: `cal_THyp_sys` (Lemma 7.1's hypotheses on the continuation tree) +
`hIdom_cont` (the tree row functional is L13's `I = Icont`) + `rb_tree` ((eq:rbound) ⇒ RB).

## Main statements
* `root_nonstop`: an ordinary departure (L13 `oC`) has a nonstopped continuation root.
* **`rb_ctx`**: for the context `ctxOf σ ρ c0 p j`, an ordinary departure `t` with `M_t > 0`:
  `Q̂_t ≤ C_b·rbConst·(E_γ‖Z_σ‖^r + M_t^{r−2} EIc(Icont))` — L13's `ExtHyps.RB` with `I = Icont`
  (`T = S_*`), `r = 1 + 2/P₁`. Carried: `hAO` (B4.1.6, (eq:pert) at the rows — L16 `pertHyp_cal`),
  `hmark` (B4.3.2 markers), `hbp` (`b'² ≤ C_b S'` — L16 `bpN_sq_le`), and the smallness/range
  parameter conditions.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)

lemma root_nonstop (c : Ctx V d (Supp ρ)) {L : ℕ} (χ' : Word d L) (ho : c.oC P χ' t) :
    tstop P c χ' t [] = false := by
  classical
  obtain ⟨-, hne, hacc⟩ := ho
  simp only [tstop, decide_eq_false_iff_not, not_exists, not_and, List.length_nil]
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Ctx.cStop, not_or, not_not]
  refine ⟨?_, ?_⟩
  · have e1 : c.cR P χ' t (wordOf []) 0 = c.Rt P χ' t := by simp [Ctx.cR, cRes, erUp_zero]
    have e2 : c.cSite P χ' t (wordOf []) 0 = wPiv P c.σ₀ χ' t := rfl
    rw [e1, e2]; exact hne
  · have e : c.cList P χ' t (wordOf []) 0 = c.preL P χ' t := by
      funext z; simp [Ctx.cList]
    rw [e]; exact hacc

/-- **`ExtHyps.RB` for one context** (B4.2.13). -/
theorem rb_ctx (hd : 2 ≤ d) (hinj : PortInj P)
    (hρw : (ctxOf σ ρ c0 p j).ρw = rhoS ρ) (hα : 0 < (ctxOf σ ρ c0 p j).α)
    (hSst : c0.Sst = Sst) (hDw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw) (hqD : ∀ j, q j ∈ c0.D)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hτ1 : c0.τ₀ ≤ 1) (hκ0 : 0 < c0.κ₀) (hκ : c0.κ₀ ≤ kap d) (hb : 0 < c0.b) (hst : c0.st.S ⊆ Sst)
    (ho : (ctxOf σ ρ c0 p j).oC P χ t)
    {S Vb β : ℝ} (hT : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β)
    {cP cD cv : ℝ} (hP : AccLe G d Sst (indS (Sst \ pSet P c0.st p)) cP)
    (hD : AccLe G d Sst (indS c0.D) cD) (hv : AccLe G d Sst (indS {pEnd P c0.st p}) cv)
    (hcv : 0 ≤ cv) (hrange : cP + cD + c0.Scut + cv ≤ Vb + 100 * S)
    (R₀ W : ℕ) (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, c0.α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sb z ≤ B) {γJ : ℝ}
    (hγJ : 4 * c0.α ^ 2 * B ≤ γJ ^ 2) {Cp γ : ℝ} (hγ0 : 0 ≤ γ) (hCp : 1 ≤ Cp)
    (hγc : carConst (V := V) (d := d) (α := c0.α) β γJ R₀ B ≤ γ ^ 2)
    -- carried: (eq:pert) at the rows (B4.1.6)
    (hAO : ∀ y, tstop P (ctxOf σ ρ c0 p j) χ t y = false → PertHyp (piW (rhoS ρ) c0.s) Cp γ
      (Rt' P (ctxOf σ ρ c0 p j) χ t hα Sst R₀ y))
    -- L10 smallness
    {H K : ℕ} (hK : H ≤ 2 ^ K)
    (hsm : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * CcalR (d := d) c0.κ₀ c0.b Cp ^ 7) ≤ cR d ^ 3)
    {P1 : ℕ} (hP1 : 4 ≤ P1) (hγP : 24576 * CcalR (d := d) c0.κ₀ c0.b Cp ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d)
    (hbC : hmC0 d c0.κ₀ * P1 ≤ c0.b) {cc : ℝ} (hc : 0 ≤ cc)
    (hβ : rbD d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ)
      (max 1 (2 * cc)) * betaW d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) γ K ≤
        gainC d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 / 4)
    -- carried: the markers (B4.3.2)
    (hmark : ∀ y, tstop P (ctxOf σ ρ c0 p j) χ t y = false → y ≠ [] →
      ∀ a, piN P (ctxOf σ ρ c0 p j) χ t (s := c0.s) y a = 1 →
        1 ≤ cc * (M0c P Sst σ ρ c0 p j χ t R₀ W y + ∑ z ∈ Sst,
          kW P (ctxOf σ ρ c0 p j) χ t Sst R₀ y z * maskS c0.Dw ∅ z c0.s a))
    -- carried: `b'² ≤ C_b S'` before the stop
    {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hbp : ∀ (γ' : Word d H) k, k < (ctxOf σ ρ c0 p j).cSig P χ t γ' →
      (ctxOf σ ρ c0 p j).cB P χ t γ' k ^ 2 ≤ Cb * SpN (piW (rhoS ρ) c0.s)
        (Rt' P (ctxOf σ ρ c0 p j) χ t hα Sst R₀) (Zt P (ctxOf σ ρ c0 p j) χ t hα) (pl [] γ' k))
    (hμ : 0 < (ctxOf σ ρ c0 p j).μC P χ t) :
    (ctxOf σ ρ c0 p j).Qhat P H (rP P1) χ t ≤
      Cb * rbConst d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1
          (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ) (max 1 (2 * cc)) *
        ((wordFilt d H (by omega)).E (fun γ' =>
            (ctxOf σ ρ c0 p j).cZ P χ t γ' ((ctxOf σ ρ c0 p j).cSig P χ t γ') ^ rP P1) +
          (ctxOf σ ρ c0 p j).μC P χ t ^ (rP P1 - 2) *
            (ctxOf σ ρ c0 p j).EIc P (by omega) H
              (Icont P Sst σ ρ c0 cc R₀ W Sst H p j t χ) χ t) := by
  set c := ctxOf σ ρ c0 p j with hcdef
  have hC1 : 1 ≤ CcalR (d := d) c0.κ₀ c0.b Cp := hCp.trans (le_max_right _ _)
  have hTh := cal_THyp_sys P Sst σ q ρ hα c.s c χ t hd hinj hSst hDw hqD hτ1 hκ0 hκ hb hst
    (hq j) (hqD j) (root_nonstop P ρ t c χ ho) hT hP hD
    (by rw [← hSst]; exact ho.2.2) hv hcv hrange R₀ sb hsb hcov hsmall hB0 hB hγJ
    (sgnB c.sg) hγ0 hγc hAO (res c.s c.u) H
  exact rb_tree P c χ t hρw hα Sst R₀ hd hκ0 hκ hb hTh hγ0 hC1 hK hsm hP1 hγP hbC hc
    (M0c_nonneg P Sst σ ρ c0 p j χ t R₀ W) hmark hβ hCb hbp _
    (fun γ' k hk => hIdom_cont P Sst σ ρ c0 p j χ t hτ1 hst hρw hα R₀ W cc H γ' k hk) hμ

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
