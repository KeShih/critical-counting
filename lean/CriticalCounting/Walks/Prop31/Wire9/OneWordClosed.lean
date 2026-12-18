import CriticalCounting.Walks.Prop31.Wire9.OneWordFinal
import CriticalCounting.Walks.Prop31.Wire9.OneWordAO
import CriticalCounting.Walks.Prop31.Wire9.CalBp

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:one) with `hAO` and `hbp` discharged

`oneWord_final` (`OneWordFinal.lean`) with its two remaining row inputs supplied:
`hAO` (B4.1.6) by `hAO_of` (L16 `pertHyp_cal`, `C_p = max(Ccal d b, 1)`), and `hbp`
(`b'² ≤ C_b S'`) by `hbp_of` (L16 `bpN_sq_le` through `hbp_cont`, `C_b = max(1,(d+1)C_X²)`),
under L16's `BpIs` (`c0.bp = bpN …`).

## Main statements
* `hbp_of`: exactly the hypothesis `hbp` of `oneWord_final` with `Cb := CbC d`.
* **`oneWord_closed`**: L6's (eq:one) on `Lift.sysOf` is at most the right side of `oneWord_final`
  with `Cb := CbC d`, `Cp := CpC d hd b`. Carried (provider): `hA` (`AnaT`: L16 `typeHyps_*`, I3,
  I8), `hZ` (L16 `cont_Z_le`), `hcut` (I9(d)/I11), `hcrude` (I3), `hnr` (I11), `hJoin`, `hJ`,
  `hJz`, `hJW` (L15); parameter conditions.

## Deviations
`oneWord_final`'s `hb : 0 < b`, `hrange` (one `c_loc`), `hγ0`, `hCp`, `hCb` are replaced by the
stronger/derived `1 ≤ b`, `hrange2` (two `c_loc`, needed by `pertHyp_cal`), `0 ≤ β ≤ γ`; the uniform
mask coverage `P_m` with `e^{α√P_m} − 1 ≤ γ` and `γ ≤ rcal d b / 4` are `pertHyp_cal`'s.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.HardCore.Walk CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Sec8
  CriticalCounting.Walks.Prop31.Moment
open CriticalCounting.Walks.Prop31.Wire9.Ctx'

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

/-- The cancellation constant `C_b = max(1, (d+1) C_X²)`. -/
def CbC (d : ℕ) : ℝ := max 1 ((d + 1) * CXc d ^ 2)

/-- The perturbation constant `C_p = max(Ccal d b, 1)`. -/
def CpC (d : ℕ) (hd : 2 ≤ d) (b : ℝ) : ℝ := max (WordA.Ccal d hd b) 1

/-- **`hbp` for every relevant departure** (`b'² ≤ C_b S'` before the stop). -/
theorem hbp_of (hd : 2 ≤ d) (hρw : c0.ρw = rhoS ρ) (hα : 0 < c0.α) (hbpI : WordA.BpIs P c0)
    (hτ1 : c0.τ₀ ≤ 1) (hqD : ∀ j, q j ∈ c0.D) (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (MR : ℝ) (H : ℕ) :
    ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ (γ' : Word d H) k, k < (ctxOf σ ρ c0 p j).cSig P χ t γ' →
      (ctxOf σ ρ c0 p j).cB P χ t γ' k ^ 2 ≤ CbC d * SpN (piW (rhoS ρ) c0.s)
        (Ctx'.Rt' P (ctxOf σ ρ c0 p j) χ t (by exact hα) Sst c0.R₀)
        (Ctx'.Zt P (ctxOf σ ρ c0 p j) χ t (by exact hα)) (pl [] γ' k) := by
  intro p _ _ j χ _ t _ _ γ' k hk
  exact Ctx'.hbp_cont P (ctxOf σ ρ c0 p j) χ t hα hρw (WordA.bpIs_ctxOf σ hbpI p j) hd hτ1
    (hq j) (hqD j) Sst c0.R₀ γ' k hk

/-- **(eq:one) with `ExtHyps.RB`, `hAO`, `hbp` discharged** (L16 `pertHyp_cal`, `bpN_sq_le`). -/
theorem oneWord_closed (hd2 : 2 ≤ d) (hinj : PortInj P) (hρw : c0.ρw = rhoS ρ)
    (hSst : c0.Sst = Sst) (hstS : c0.st.S ⊆ Sst) (hstG : P.Good c0.st)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hqD : ∀ j, q j ∈ c0.D)
    -- word data (Prop 6.1's hypotheses)
    (hW3 : W3live P Sst σ q ρ) {Dens S : ℝ} (hDens : 0 ≤ Dens) (hS0 : 0 ≤ S)
    (hdens : ∀ j v, ρ.p j v ≤ Dens * ((d : ℝ)⁻¹) ^ (ℓ j))
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S)
    -- stopping parameters
    (hτ0 : 0 < c0.τ₀) (hτ1 : c0.τ₀ ≤ 1) (hScut : S ≤ c0.Scut)
    {MR cD : ℝ} (hDc : AccLe G d Sst (indS c0.D) cD) (hMpos : 0 < cD + MR) {kx N : ℕ} (hkx : 1 ≤ kx)
    (hN : 2 * kx * (cD + MR) + c0.τ₀⁻¹ * S ≤ N)
    {H : ℕ} (hHn : Fintype.card V < H) (hLH : ∀ j, ℓ j ≤ H)
    -- constants
    {Ccv Ccr Cβ CM C η Pc εP CMr εcut : ℝ} {k jc : ℕ}
    (hCcv : 0 ≤ Ccv) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η)
    (hk : 1 ≤ k) (hCcr : 0 ≤ Ccr) (hCMr : 0 ≤ CMr) (hεcut : 0 ≤ εcut)
    -- carried: analytic facts (L16 / I3 / I8)
    (hA : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j,
      AnaT P ρ (ctxOf σ ρ c0 p j) (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Cβ CM C Pc)
    (hZ : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → ∀ γ : Word d H,
        (ctxOf σ ρ c0 p j).cZ P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ) ≤ CMr)
    -- (eq:rbound) on the continuation trees (phase 2: `hRB_of'`)
    (hα : 0 < c0.α) (hDw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw) (hκ0 : 0 < c0.κ₀) (hκ : c0.κ₀ ≤ kap d)
    (hb1 : 1 ≤ c0.b) {u₀ : V} (hSu : c0.st.S = Sst.erase u₀) (hu₀ : u₀ ∈ c0.D)
    (hR : 4 * AngularLoss.decayDen d * c0.b ^ 2 + 1 ≤ c0.R₀) (hτl : c0.τ₀ ≤ lam0 d c0.b / 4)
    {Vb β : ℝ} (hT : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β) (hβ0 : 0 ≤ β)
    (hrange2 : MR + cD + c0.Scut + 2 * WordA.cloc (Fintype.card V) d ≤ Vb + 100 * S)
    (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, c0.α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sb z ≤ B) {γJ : ℝ}
    (hγJ : 4 * c0.α ^ 2 * B ≤ γJ ^ 2) {γ : ℝ}
    -- (eq:pert) data (B4.1.6, L16 `pertHyp_cal`)
    {Pm : ℝ} (hcovP : ∀ z, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c0.Dw j ω then 1 else 0) ≤ Pm)
    (hγβ : β ≤ γ) (hγm : Real.exp (c0.α * √Pm) - 1 ≤ γ) (hγr : γ ≤ WordA.rcal d c0.b / 4)
    (hγc : carConst (V := V) (d := d) (α := c0.α) β γJ c0.R₀ B ≤ γ ^ 2)
    {K : ℕ} (hK : H ≤ 2 ^ K)
    (hsm : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b) ^ 7) ≤ cR d ^ 3)
    {P1 : ℕ} (hP1 : 4 ≤ P1)
    (hγP : 24576 * CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b) ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d)
    (hbC : hmC0 d c0.κ₀ * P1 ≤ c0.b)
    (hβ : rbD d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) γ)
      (max 1 (2 * cM0 d c0.b)) * betaW d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) (cR d) γ K ≤
        gainC d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) (cR d) P1 / 4)
    -- `b'` is L16's node functional (`bp = bpN`)
    (hbpI : WordA.BpIs P c0)
    -- carried: cutoff mass, crude bound, non-retained mass (assembly, I3/I9(d)/I11)
    (hcut : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → (wordFilt d H (by omega)).prob (fun γ =>
        ¬ AccLe G d c0.Sst ((ctxOf σ ρ c0 p j).cList P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ))
          c0.Scut) ≤ εcut)
    (hcrude : ∀ p j χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ Ccr)
    (hnr : ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ RetP P Sst ρ c0 MR p),
      Hist.mu P c0.st p.1 p.2 ≤ εP)
    -- carried: (eq:join) for (eq:M) (L15)
    {Pj δJ : ℝ} (hPj : 0 ≤ Pj)
    (hJoin : ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j →
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          ((ctxOf σ ρ c0 p j).Wf P χ t) (wPiv P (σ j) χ t)) c0.u) ≤
        Pj * (gO (G := G) (d := d) Sst c0.st.x (wPiv P (σ j) χ t) + δJ)) ∧
      ∀ i : Fin d, ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a) (wDart P (σ j) χ t) i)
          (slotNbO P (wDart P (σ j) χ t) i)) c0.u) ≤
        Pj * (gO (G := G) (d := d) Sst c0.st.x (slotNbO P (wDart P (σ j) χ t) i) + δJ))
    -- second term (B4.2.16)
    {A : ℝ} (hA2 : (2 * (Fintype.card V : ℝ)) ^ (2 - 2 / rP P1) ≤ A)
    -- carried: (eq:join) at continuation nodes and the weighted join (L15)
    {M ε₀ nu L c₀ Eb : ℝ} (nuJ : V → ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu)
    (hnuJ : ∀ z, 0 ≤ nuJ z) (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (hJ : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zN P Sst σ ρ c0 p j χ t s γ ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) * nu)
    (hJz : ∀ z ∈ Sst, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zJ P Sst σ ρ c0 p j χ t s γ z ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) *
          nuJ z)
    (hJW : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * retN P Sst σ ρ c0 (c0.R₀ + 1) p j χ t s γ ≤
        M * ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d (c0.R₀ + 1)
            (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω + Eb) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * (CbC d * rbConst d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) γ) (max 1 (2 * cM0 d c0.b))) * CMr ^ rP P1 * c0.τ₀⁻¹ * (c0.R₀ + 1) *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + B2 (V := V) (d := d) A S) +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * (CbC d * rbConst d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) γ) (max 1 (2 * cM0 d c0.b))) *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + cM0 d c0.b * thirdRHS P Sst σ ρ c0 c0.st.x M nu S ε₀ c₀ L Eb c0.R₀ (c0.R₀ + 1) H Sst nuJ
            (sbW P σ ρ)) +
      6 * (N + 1) * Ccv * coefM (d := d) C jc * B1 (d := d) (ℓ := ℓ) Pj δJ S +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * (CbC d * rbConst d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b (CpC d hd2 c0.b)) γ) (max 1 (2 * cM0 d c0.b))) * CMr ^ rP P1 * εcut *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ)) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * (N + 1) * (N + 1) * Ccv * errW (d := d) Pc C η jc (ℓ j) +
            errT Ccr Dens Cβ CM η ((1 / 2 : ℝ) ^ kx) k jc (ℓ j)) + Ccr * m * εP)  := by
  have hb : 0 < c0.b := by linarith
  have hγ0 : 0 ≤ γ := hβ0.trans hγβ
  have hCp : 1 ≤ CpC d hd2 c0.b := le_max_right _ _
  have hCb : 0 ≤ CbC d := zero_le_one.trans (le_max_left _ _)
  have hrange : MR + cD + c0.Scut + WordA.cloc (Fintype.card V) d ≤ Vb + 100 * S := by
    have := WordA.cloc_nonneg (Fintype.card V) d
    linarith
  exact oneWord_final P Sst σ q ρ c0 hd2 hinj hρw hSst hstS hstG hq hqD hW3 hDens hS0 hdens hW1 hW2
    hτ0 hτ1 hScut hDc hMpos hkx hN hHn hLH hCcv hC hCβ hη hk hCcr hCMr hεcut hA hZ hα hDw hκ0 hκ hb
    hSu hu₀ hR hτl hT hrange sb hsb hcov hsmall hB0 hB hγJ hγ0 hCp hγc hK hsm hP1 hγP hbC hβ hCb
    (hAO_of P Sst σ q ρ c0 hd2 hα hSst hDw hqD hq hstS hτ1 hκ0 hκ hb1 hT hβ0 hDc hrange2 hcovP
      hγβ hγm hγr)
    (hbp_of P Sst σ q ρ c0 hd2 hρw hα hbpI hτ1 hqD hq MR H)
    hcut hcrude hnr hPj hJoin hA2 nuJ hM hε hnu hnuJ hL hc₀ hJ hJz hJW

end CriticalCounting.Walks.Prop31.Wire9
