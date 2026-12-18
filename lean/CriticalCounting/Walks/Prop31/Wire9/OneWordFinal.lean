import CriticalCounting.Walks.Prop31.Wire9.OneWordRB2

/-!
# Walks Prop 3.1, lane L17 (Wire9): (eq:one) with `ExtHyps.RB` discharged

`oneWord_wired` (`OneWord.lean`) with its input `hRB` supplied by `hRB_of'` (`OneWordRB2.lean`):
the row functional `I = Icont` with marker constant `c = cM0 d b`, probe depth `R₀ = c0.R₀`,
window `W = R₀ + 1`, `T = S_*`; `r = rP P1 = 1 + 2/P1`; `C_rb = C_b·rbConst`.

## Main statement
**`oneWord_final`**: L6's (eq:one) on `Lift.sysOf` is at most the explicit right side of
`oneWord_wired`. Carried (provider): `hA` (`AnaT`: L16 `typeHyps_*`, I3, I8), `hZ` (L16 `cont_Z_le`),
`hAO` (L16 `pertHyp_cal` + `NodeIn.opLe`), `hbp` (L16 `bpN_sq_le`, needs `bp = bpN`), `hcut`
(I9(d)/I11), `hcrude` (I3), `hnr` (I11), `hJoin`, `hJ`, `hJz`, `hJW` (L15); parameter conditions.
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

/-- **(eq:one) with `ExtHyps.RB` discharged by (eq:rbound) on the continuation trees.** -/
theorem oneWord_final (hd2 : 2 ≤ d) (hinj : PortInj P) (hρw : c0.ρw = rhoS ρ)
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
    (hb : 0 < c0.b) {u₀ : V} (hSu : c0.st.S = Sst.erase u₀) (hu₀ : u₀ ∈ c0.D)
    (hR : 4 * AngularLoss.decayDen d * c0.b ^ 2 + 1 ≤ c0.R₀) (hτl : c0.τ₀ ≤ lam0 d c0.b / 4)
    {Vb β : ℝ} (hT : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β)
    (hrange : MR + cD + c0.Scut + WordA.cloc (Fintype.card V) d ≤ Vb + 100 * S)
    (sb : V → ℝ) (hsb : ∀ z, 0 ≤ sb z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sb z)
    (hsmall : ∀ z ∈ Sst, c0.α * √(sb z) ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sb z ≤ B) {γJ : ℝ}
    (hγJ : 4 * c0.α ^ 2 * B ≤ γJ ^ 2) {Cp γ : ℝ} (hγ0 : 0 ≤ γ) (hCp : 1 ≤ Cp)
    (hγc : carConst (V := V) (d := d) (α := c0.α) β γJ c0.R₀ B ≤ γ ^ 2)
    {K : ℕ} (hK : H ≤ 2 ^ K)
    (hsm : ((K : ℝ) + 1) ^ 2 * γ ^ 2 * (3 * 10 ^ 7 * CcalR (d := d) c0.κ₀ c0.b Cp ^ 7) ≤ cR d ^ 3)
    {P1 : ℕ} (hP1 : 4 ≤ P1)
    (hγP : 24576 * CcalR (d := d) c0.κ₀ c0.b Cp ^ 2 * (d : ℝ) ^ 3 * P1 * γ ≤ cR d)
    (hbC : hmC0 d c0.κ₀ * P1 ≤ c0.b)
    (hβ : rbD d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ)
      (max 1 (2 * cM0 d c0.b)) * betaW d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) γ K ≤
        gainC d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 / 4)
    {Cb : ℝ} (hCb : 0 ≤ Cb)
    -- carried: (eq:pert) at the continuation rows (B4.1.6; L16 `pertHyp_cal`)
    (hAO : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ y, Ctx'.tstop P (ctxOf σ ρ c0 p j) χ t y = false → PertHyp (piW (rhoS ρ) c0.s) Cp γ
        (Ctx'.Rt' P (ctxOf σ ρ c0 p j) χ t (by exact hα) Sst c0.R₀ y))
    -- carried: `b'² ≤ C_b S'` before the stop (L16 `bpN_sq_le`)
    (hbp : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ (γ' : Word d H) k, k < (ctxOf σ ρ c0 p j).cSig P χ t γ' →
      (ctxOf σ ρ c0 p j).cB P χ t γ' k ^ 2 ≤ Cb * SpN (piW (rhoS ρ) c0.s)
        (Ctx'.Rt' P (ctxOf σ ρ c0 p j) χ t (by exact hα) Sst c0.R₀)
        (Ctx'.Zt P (ctxOf σ ρ c0 p j) χ t (by exact hα)) (pl [] γ' k))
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
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * (Cb * rbConst d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ) (max 1 (2 * cM0 d c0.b))) * CMr ^ rP P1 * c0.τ₀⁻¹ * (c0.R₀ + 1) *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + B2 (V := V) (d := d) A S) +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * (Cb * rbConst d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ) (max 1 (2 * cM0 d c0.b))) *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + cM0 d c0.b * thirdRHS P Sst σ ρ c0 c0.st.x M nu S ε₀ c₀ L Eb c0.R₀ (c0.R₀ + 1) H Sst nuJ
            (sbW P σ ρ)) +
      6 * (N + 1) * Ccv * coefM (d := d) C jc * B1 (d := d) (ℓ := ℓ) Pj δJ S +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * (Cb * rbConst d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1 (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ) (max 1 (2 * cM0 d c0.b))) * CMr ^ rP P1 * εcut *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ)) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * (N + 1) * (N + 1) * Ccv * errW (d := d) Pc C η jc (ℓ j) +
            errT Ccr Dens Cβ CM η ((1 / 2 : ℝ) ^ kx) k jc (ℓ j)) + Ccr * m * εP)  := by
  have hd : 0 < d := by omega
  have hP0 : (0 : ℝ) < P1 := by exact_mod_cast (by omega : 0 < P1)
  have hr1 : 1 ≤ rP P1 := by
    unfold rP; linarith [(by positivity : (0 : ℝ) ≤ 2 / (P1 : ℝ))]
  have hr2 : rP P1 < 2 := by
    unfold rP
    have : 2 / (P1 : ℝ) < 1 := by
      rw [div_lt_one hP0]; exact_mod_cast (by omega : 2 < P1)
    linarith
  have hcR : 0 < cR d := lt_min (by have := Sec8.cP_pos hd2; positivity) (by norm_num)
  have hCrb : 0 ≤ Cb * rbConst d (CcalR (d := d) c0.κ₀ c0.b Cp) (cR d) P1
      (CKc d (CcalR (d := d) c0.κ₀ c0.b Cp) γ) (max 1 (2 * cM0 d c0.b)) := by
    refine mul_nonneg hCb ?_
    have hC1 : 1 ≤ CcalR (d := d) c0.κ₀ c0.b Cp := hCp.trans (le_max_right _ _)
    have hm : 0 ≤ max 1 (2 * cM0 d c0.b) := le_trans zero_le_one (le_max_left _ _)
    unfold rbConst gainC
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : 0 < CcalR (d := d) c0.κ₀ c0.b Cp := by linarith
    positivity
  exact oneWord_wired P Sst σ q ρ c0 hd2 hinj hρw hSst hstS hstG hq hqD hW3 hDens hS0 hdens hW1 hW2
    hτ0 hτ1 hScut hDc hMpos hkx hN hHn hLH (cM0_nonneg hd2 hb) c0.R₀ (c0.R₀ + 1) (by omega) Sst
    hCcv hC hCβ hη hr1 hr2 hk hCcr hCrb hCMr hεcut hA hZ
    (hRB_of' P Sst σ q ρ c0 hd2 hinj hρw hα hSst hDw hqD hq hτ1 hκ0 hκ hb hstS hstG hSu hu₀ hR hτl
      hT hDc hrange sb hsb hcov hsmall hB0 hB hγJ hγ0 hCp hγc hK hsm hP1 hγP hbC hβ hCb hAO hbp)
    hcut hcrude hnr hPj hJoin hA2 nuJ hM hε hnu hnuJ hL hc₀ hJ hJz hJW

end CriticalCounting.Walks.Prop31.Wire9
