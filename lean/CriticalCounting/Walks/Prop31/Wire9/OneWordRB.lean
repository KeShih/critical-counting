import CriticalCounting.Walks.Prop31.Wire9.CalRBc
import CriticalCounting.Walks.Prop31.Wire9.OneWord

/-!
# Walks Prop 3.1, lane L17 (Wire9): the input `hRB` of `oneWord_wired` from `rb_ctx`

Blueprint B4.2.13 for every retained outer prefix, word type, supported word and ordinary
departure with `M_t > 0` (L13's `ExtHyps.RB` in the form consumed by `oneWord_wired`, with
`I = Icont` (`T = S_*`), `r = 1 + 2/P₁`, `C_rb = C_b · rbConst`).

## Main statement
**`hRB_of`**: L13's `ExtHyps.RB` for all relevant departures, from L6's `Trial`, the word data,
the costs (`RetP` for the outer prefix, `b(D) ≤ c_D`, `{v_p}` by L16 `accLe_singleton`) with the
range `M_R + c_D + S_cut + c_loc ≤ V_b + 100S`, the mask coverage, L10's smallness, and the carried
per-departure inputs `hAO` (B4.1.6 — L16 `pertHyp_cal`), `hmark` (B4.3.2), `hbp`
(`b'² ≤ C_b S'` — L16 `bpN_sq_le`).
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

open Ctx' in
/-- **`hRB` of `oneWord_wired`** (B4.2.13 at every relevant departure). -/
theorem hRB_of (hd : 2 ≤ d) (hinj : PortInj P) (hρw : c0.ρw = rhoS ρ) (hα : 0 < c0.α)
    (hSst : c0.Sst = Sst) (hDw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw) (hqD : ∀ j, q j ∈ c0.D)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hτ1 : c0.τ₀ ≤ 1) (hκ0 : 0 < c0.κ₀) (hκ : c0.κ₀ ≤ kap d) (hb : 0 < c0.b) (hst : c0.st.S ⊆ Sst)
    {S Vb β : ℝ} (hT : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β)
    {MR cD : ℝ} (hD : AccLe G d Sst (indS c0.D) cD)
    (hrange : MR + cD + c0.Scut + WordA.cloc (Fintype.card V) d ≤ Vb + 100 * S)
    (R₀ W : ℕ) (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, c0.α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sb z ≤ B) {γJ : ℝ}
    (hγJ : 4 * c0.α ^ 2 * B ≤ γJ ^ 2) {Cp γ : ℝ} (hγ0 : 0 ≤ γ) (hCp : 1 ≤ Cp)
    (hγc : carConst (V := V) (d := d) (α := c0.α) β γJ R₀ B ≤ γ ^ 2)
    {H K : ℕ} (hK : H ≤ 2 ^ K)
    (hsm : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * CcalR (d := d) c0.κ₀ c0.b Cp ^ 7) ≤ cR d ^ 3)
    {P1 : ℕ} (hP1 : 4 ≤ P1)
    (hγP : 24576 * CcalR (d := d) c0.κ₀ c0.b Cp ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d)
    (hbC : hmC0 d c0.κ₀ * P1 ≤ c0.b) {cc : ℝ} (hc : 0 ≤ cc)
    (hβ : rbD d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ)
      (max 1 (2 * cc)) * betaW d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) γ K ≤
        gainC d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 / 4)
    {Cb : ℝ} (hCb : 0 ≤ Cb)
    -- carried, per relevant departure
    (hAO : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ y, tstop P (ctxOf σ ρ c0 p j) χ t y = false → PertHyp (piW (rhoS ρ) c0.s) Cp γ
        (Rt' P (ctxOf σ ρ c0 p j) χ t hα Sst R₀ y))
    (hmark : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ y, tstop P (ctxOf σ ρ c0 p j) χ t y = false → y ≠ [] →
      ∀ a, piN P (ctxOf σ ρ c0 p j) χ t (s := c0.s) y a = 1 →
        1 ≤ cc * (M0c P Sst σ ρ c0 p j χ t R₀ W y + ∑ z ∈ Sst,
          kW P (ctxOf σ ρ c0 p j) χ t Sst R₀ y z * maskS c0.Dw ∅ z c0.s a))
    (hbp : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ (γ' : Word d H) k, k < (ctxOf σ ρ c0 p j).cSig P χ t γ' →
      (ctxOf σ ρ c0 p j).cB P χ t γ' k ^ 2 ≤ Cb * SpN (piW (rhoS ρ) c0.s)
        (Rt' P (ctxOf σ ρ c0 p j) χ t hα Sst R₀) (Zt P (ctxOf σ ρ c0 p j) χ t hα) (pl [] γ' k)) :
    ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → 0 < (ctxOf σ ρ c0 p j).μC P χ t →
        (ctxOf σ ρ c0 p j).Qhat P H (rP P1) χ t ≤
          (Cb * rbConst d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1
            (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ) (max 1 (2 * cc))) *
          ((wordFilt d H (by omega)).E
            (fun γ' => (ctxOf σ ρ c0 p j).cZ P χ t γ' ((ctxOf σ ρ c0 p j).cSig P χ t γ') ^ rP P1) +
            (ctxOf σ ρ c0 p j).μC P χ t ^ (rP P1 - 2) *
              (ctxOf σ ρ c0 p j).EIc P (by omega) H (Icont P Sst σ ρ c0 cc R₀ W Sst H p j t χ) χ t) := by
  intro p hp hRet j χ hχ t ht ho hμ
  have hv := WordA.accLe_singleton P hd Sst (pEnd P c0.st p)
  have hcloc : 0 ≤ WordA.cloc (Fintype.card V) d := WordA.cloc_nonneg _ _
  exact rb_ctx P Sst σ q ρ c0 p j χ t hd hinj hρw hα hSst hDw hqD hq hτ1 hκ0 hκ hb hst ho hT
    hRet hD hv hcloc (by linarith) R₀ W sb hsb hcov hsmall hB0 hB hγJ hγ0 hCp hγc
    (hAO p hp hRet j χ hχ t ht ho) hK hsm hP1 hγP hbC hc hβ (hmark p hp hRet j χ hχ t ht ho) hCb
    (hbp p hp hRet j χ hχ t ht ho) hμ

end CriticalCounting.Walks.Prop31.Wire9
