import CriticalCounting.Walks.Prop31.Final.ThirdC

/-!
# Walks Prop 3.1, lane L18 (Final): (eq:one) with all three terms of (eq:remaining) bounded

Paper (§9.2–§9.3, tex 816–853): "[...] reduce (eq:one) to bounding `𝒮 M_t² + 𝒮(M_t^{2−r} H_{pt}) +
𝒮(E_γ Σ_{s<σ} I_s)` (eq:remaining)." Blueprint B4.4.

Lane L17's `Wire9.oneWord_wired` (retention `RetP MR p := b(S_* ∖ S_p) ≤ M_R`, = `Final.RetS`)
with one change (no change of the paper's claims):
* the third term is bounded by `third_wiredC`, so the joins `hJ`, `hJz` are needed only for the
  cut-off functionals `zNc`, `zJc` (in-range continuation nodes).

## Main statement
**`oneWord_wiredC`**: the explicit bound of `oneWord_wired`, same right-hand side.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

/-- **(eq:one) with the three terms of (eq:remaining) bounded** (B4.4 up to the carried inputs). -/
theorem oneWord_wiredC (hd2 : 2 ≤ d) (hinj : PortInj P) (hρw : c0.ρw = rhoS ρ)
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
    -- the row functional of B4.3.3
    {c : ℝ} (hc : 0 ≤ c) (R₀ W : ℕ) (hW : 1 ≤ W) (T : Finset V)
    -- constants
    {Ccv Ccr Cβ CM C η r Pc εP Crb CMr εcut : ℝ} {k jc : ℕ}
    (hCcv : 0 ≤ Ccv) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hk : 1 ≤ k) (hCcr : 0 ≤ Ccr) (hCrb : 0 ≤ Crb) (hCMr : 0 ≤ CMr) (hεcut : 0 ≤ εcut)
    -- carried: analytic facts (L16 / I3 / I8)
    (hA : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j,
      AnaT P ρ (ctxOf σ ρ c0 p j) (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Cβ CM C Pc)
    (hZ : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → ∀ γ : Word d H,
        (ctxOf σ ρ c0 p j).cZ P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ) ≤ CMr)
    -- carried: (eq:rbound) on the continuation tree (phase 2)
    (hRB : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → 0 < (ctxOf σ ρ c0 p j).μC P χ t →
        (ctxOf σ ρ c0 p j).Qhat P H r χ t ≤ Crb * ((wordFilt d H (by omega)).E
          (fun γ => (ctxOf σ ρ c0 p j).cZ P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ) ^ r) +
          (ctxOf σ ρ c0 p j).μC P χ t ^ (r - 2) *
            (ctxOf σ ρ c0 p j).EIc P (by omega) H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) χ t))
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
    {A : ℝ} (hA2 : (2 * (Fintype.card V : ℝ)) ^ (2 - 2 / r) ≤ A)
    -- carried: (eq:join) at continuation nodes and the weighted join (L15)
    {M ε₀ nu L c₀ Eb : ℝ} (nuJ : V → ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu)
    (hnuJ : ∀ z, 0 ≤ nuJ z) (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (hJ : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zNc P Sst σ ρ c0 p j χ t s γ ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) * nu)
    (hJz : ∀ z ∈ T, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zJc P Sst σ ρ c0 p j χ t s γ z ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) *
          nuJ z)
    (hJW : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * retN P Sst σ ρ c0 W p j χ t s γ ≤
        M * ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W
            (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω + Eb) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb * CMr ^ r * c0.τ₀⁻¹ * (c0.R₀ + 1) *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + B2 (V := V) (d := d) A S) +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + c * thirdRHS P Sst σ ρ c0 c0.st.x M nu S ε₀ c₀ L Eb R₀ W H T nuJ
            (sbW P σ ρ)) +
      6 * (N + 1) * Ccv * coefM (d := d) C jc * B1 (d := d) (ℓ := ℓ) Pj δJ S +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb * CMr ^ r * εcut *
          (B1 (d := d) (ℓ := ℓ) Pj δJ S + ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ)) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * (N + 1) * (N + 1) * Ccv * errW (d := d) Pc C η jc (ℓ j) +
            errT Ccr Dens Cβ CM η ((1 / 2 : ℝ) ^ kx) k jc (ℓ j)) + Ccr * m * εP) := by
  have hd : 0 < d := by omega
  have hρpos : ∀ j ω, 0 < c0.ρw j ω := by rw [hρw]; exact rhoS_pos ρ
  have hI : ∀ p j t χ γ s, 0 ≤ Icont P Sst σ ρ c0 c R₀ W T H p j t χ γ s := by
    intro p j t χ γ s
    unfold Icont
    split_ifs
    · exact Jn_nonneg P Sst σ ρ c0 hρpos hc R₀ W T p j χ t s _
    · exact le_rfl
  -- the per-type hypotheses
  have hT : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 MR p → ∀ j, TypeHyps P ρ (ctxOf σ ρ c0 p j) hd
      (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Dens Cβ CM C r Pc ((1 / 2 : ℝ) ^ kx) N
      (fun t χ => (ctxOf σ ρ c0 p j).Rrem P hd H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ)
        Crb CMr εcut r χ t) := by
    intro p hp hRet j
    have hpS : pEnd P c0.st p ∈ Sst := by
      have hlive : (P.runF c0.st p.1 p.2).isSome := by
        simp only [prefTree, mem_sigma, mem_filter] at hp; exact hp.2.2
      exact hstS (pSet_subset P c0.st p (pEnd_mem_pSet P c0.st hstG hlive))
    refine typeHyps_of P ρ (ctxOf σ ρ c0 p j) hd hinj hHn (hLH j) (ρ.p j) (ρ.nonneg j) _
      (hdens j) (hA p hp hRet j) (hq j) ?_ ?_ hScut ?_ ?_ hMpos ?_ hτ0 hτ1 hkx hN
      (fun t χ => Icont P Sst σ ρ c0 c R₀ W T H p j t χ) hr1 hr2 hCrb hCMr hεcut
      (fun t χ γ s => hI p j t χ γ s) (hRB p hp hRet j) (hZ p hp hRet j) (hcut p hp hRet j)
    · intro χ hχ
      have := hW3 j χ hχ
      simp only [ctxOf]
      rw [hSst]; exact this
    · intro χ hχ
      simp only [ctxOf]
      rw [hSst]; exact hW1 j χ hχ
    · simp only [ctxOf]; rw [hSst]; exact hstS
    · simp only [ctxOf, Ctx.vT]; rw [hSst]; exact hpS
    · simp only [ctxOf]; rw [hSst]
      exact (hDc.add hRet).mono (fun z => indS_union_le _ _ z) le_rfl
  -- the three terms
  have hsb : ∀ z, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j),
      nbO G (wPiv P (σ j) χ t) z ≤ sbW P σ ρ z := fun z => le_rfl
  have hSx := hS_W2 P Sst σ q ρ c0 hstS hstG hq hW3 hW2
  have hT1 : sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) ≤
      B1 (d := d) (ℓ := ℓ) Pj δJ S :=
    eqM P σ ρ c0 hρpos Sst c0.st.x (sbW P σ ρ) hJoin hsb hSx hPj
  have hr0 : 0 < r := by linarith
  have hq1 : 1 ≤ 2 / r := by rw [le_div_iff₀ hr0]; linarith
  have hq2 : 2 / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
  have hT2 : sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).Hpt P χ t ^ (2 / r)) ≤
      B2 (V := V) (d := d) A S :=
    secondTerm_Hq P σ ρ hd2 hinj (degree_le_of_portNumbering P) c0 hstG Sst hstS hq1 hq2 hA2
      (sbW P σ ρ) hsb hSx
  have h3 := third_wiredC P Sst σ ρ c0 hd2 hinj hρpos hstS q hq hqD hc R₀ W H hW T hM hε hnu hS0
    hL hc₀ (hpivS_of_W2 P Sst σ q ρ c0.D hq hW3 hS0 hW2)
    (hpivA_of_W1 P Sst σ q ρ c0.D hq hW3 hS0 hW1) (sbW P σ ρ) (fun z => le_rfl) nuJ hnuJ
    hJ hJz hJW
  have hmain := oneWord_le_third P Sst σ q ρ hd2 c0 hρw (RetP P Sst ρ c0 MR) H
    (Icont P Sst σ ρ c0 c R₀ W T H) hT hcrude hI (by positivity) hnr hT1 hT2 hCcv hC hCβ hη
    hr1 hr2.le hk hCcr hDens hCrb hCMr hεcut hτ0.le (jc := jc)
  refine hmain.trans ?_
  have hcR : 0 ≤ coefR (d := d) Cβ CM η Pc k := by unfold coefR; positivity
  have hN0 : (0 : ℝ) ≤ 6 * (N + 1) * Ccv := by positivity
  gcongr
  exact h3.trans (add_le_add hT1 le_rfl)

end CriticalCounting.Walks.Prop31.Final
