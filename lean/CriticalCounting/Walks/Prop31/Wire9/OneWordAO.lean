import CriticalCounting.Walks.Prop31.Wire9.CalAO2

/-!
# Walks Prop 3.1, lane L17 (Wire9): the input `hAO` of `oneWord_final` / `hRB_of'` from L16

Blueprint B4.1.6 for every relevant departure: L16's `pertHyp_cal` (via `hAO_cont`) with the
constant `C_p = max(Ccal d b, 1)`.

## Main statement
**`hAO_of`**: exactly the hypothesis `hAO` of `oneWord_final` (and `hRB_of'`) with
`Cp := max (Ccal d hd c0.b) 1`, from L6's `Trial` (`β ≤ γ`), the outer `Adm` data, the costs
(`RetP` = prefix cost `≤ M_R`, `b(D) ≤ c_D`) with `M_R + c_D + S_cut + 2 c_loc ≤ V_b + 100 S`, a uniform
mask coverage `P_m` with `e^{α√P_m} − 1 ≤ γ`, `γ ≤ rcal d b / 4` and `1 ≤ b`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

open Ctx' in
/-- **`hAO` (B4.1.6) for every relevant departure**, from L16's `pertHyp_cal`. -/
theorem hAO_of (hd : 2 ≤ d) (hα : 0 < c0.α) (hSst : c0.Sst = Sst)
    (hDw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw) (hqD : ∀ j, q j ∈ c0.D)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hstS : c0.st.S ⊆ Sst)
    (hτ1 : c0.τ₀ ≤ 1) (hκ0 : 0 < c0.κ₀) (hκ : c0.κ₀ ≤ kap d) (hb1 : 1 ≤ c0.b)
    {S Vb β : ℝ} (hT : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β) (hβ0 : 0 ≤ β)
    {MR cD : ℝ} (hDc : AccLe G d Sst (indS c0.D) cD)
    (hrange2 : MR + cD + c0.Scut + 2 * cloc (Fintype.card V) d ≤ Vb + 100 * S)
    {Pm : ℝ} (hcov : ∀ z, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c0.Dw j ω then 1 else 0) ≤ Pm)
    {γ : ℝ} (hγβ : β ≤ γ) (hγm : Real.exp (c0.α * √Pm) - 1 ≤ γ) (hγr : γ ≤ rcal d c0.b / 4) :
    ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ y, tstop P (ctxOf σ ρ c0 p j) χ t y = false →
        PertHyp (piW (rhoS ρ) c0.s) (max (Ccal d hd c0.b) 1) γ
          (Rt' P (ctxOf σ ρ c0 p j) χ t hα Sst c0.R₀ y) := by
  intro p _ hRet j χ _ t _ ho y hns
  have B : Base P (ctxOf σ ρ c0 p j) Sst q := ⟨hstS, hqD, ⟨q j, hqD j, hq j⟩⟩
  have h := hAO_cont P ρ (ctxOf σ ρ c0 p j) χ t hd Sst σ q hα B hSst hDw hτ1 hκ0 hκ hb1 hT hβ0
    hRet hDc hrange2 hcov hγβ hγm hγr ho c0.R₀ y hns
  exact h.mono (fun a => (piW_pos (rhoS_pos ρ) c0.s a).le) (le_max_left _ _) (hβ0.trans hγβ)

end CriticalCounting.Walks.Prop31.Wire9
