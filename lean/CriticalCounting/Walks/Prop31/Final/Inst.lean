import CriticalCounting.Walks.Prop31.Final.RB
import CriticalCounting.Walks.Prop31.Final.Ctx0
import CriticalCounting.Walks.Prop31.Final.MNr
import CriticalCounting.Walks.Prop31.Final.MCrude
import CriticalCounting.Walks.Prop31.Final.MConv
import CriticalCounting.Walks.Prop31.Final.MCut
import CriticalCounting.Walks.Prop31.Final.JWord
import CriticalCounting.Walks.Prop31.Final.JCont
import CriticalCounting.Walks.Prop31.Final.JAll
import CriticalCounting.Walks.Prop31.Final.Count
import CriticalCounting.Walks.Prop31.Final.Coef
import CriticalCounting.Walks.Prop31.Wire9.OneWordClosed

/-!
# Walks Prop 3.1, lane L18 (Final): (eq:one) for one call of `Prop61At`, all inputs discharged

Paper (§9, Proposition 6.1 = B4.4): "B4.2.14 reduces to (eq:remaining) [...]". This file applies
`oneWord_wiredC` on a context `c0` with the parameters of B4 §0 (`Final.Params`, `Final.RB`) and
discharges its inputs:
* `hA` — `anaT_ctx` (lane L16's row facts) with `conv_ctx` (I8, L18-M) and `hcrude_of` (I3);
* `hZ` — `hZ_ctx` (L16 `cont_Z_le`);
* `hRB` — `hRB_final` (L17 `hRB_of'` + `hAO_of`) with L17's `hbp_of` (`C_b = CbC d`);
* `hcut` — `hcut_of` (L18-M, `ε_cut = (n+1)e^{-L⁴}`); `hcrude` — `hcrude_of`; `hnr` — `nr_mass_retP`
  (`ε_P = n e^{-L⁴}`);
* `hJoin`, `hJ`, `hJz` — L18-J's `hJoin_of_core`, `hJ_of_core`, `hJz_of_core` (L15's (eq:join) with
  the lifted calibration multiplier removed), `M = calK(b) C₈ L^{K₈}`, `ε₀ = 2(n+2)e^{-L²}`;
* `hJW` (weighted join, I7(b)) — L18-J's `hJW_of_wcore` (unit input `nrm2 u = 1`).

## Main statement
**`oneWord_le_rhs`**: `oneWord ≤` the explicit right-hand side of `oneWord_wiredC` with these values.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Sec8
  CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Wire9.Ctx'
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk
  CriticalCounting.Walks.Prop31.FC

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **(eq:one) on one call of `Prop61At`**, every input of `oneWord_wiredC` discharged
(`hbp` is L17's `hbp_of`, `C_b = CbC d`; the joins are L18-J's, for a unit input). -/
theorem oneWord_le_rhs (hd : 2 ≤ d) (hinj : PortInj P) {c0 : Ctx V d (Supp ρ)} {S Vb β L : ℝ}
    (h : Inst0 P Sst σ q ρ c0 S Vb β) (hκ : c0.κ₀ = κf d) (hb : c0.b = bf d L)
    (hR : c0.R₀ = R0f d (bf d L)) (hτ : c0.τ₀ = τf d (bf d L))
    {u₀ : V} (hdir : DirStart P Sst c0.st u₀) (hu₀ : u₀ ∈ c0.D)
    -- word data
    (hW3 : W3live P Sst σ q ρ)
    (hdens : ∀ j v, ρ.p j v ≤ Real.exp (2 * L ^ 2) * ((d : ℝ)⁻¹) ^ (ℓ j))
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S)
    (hm : m ≤ 2 * (Fintype.card V + 2))
    -- size of `S`, `L`, `s`, `V_b`
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hthr : Geom.pathConst d * 3 * L ^ 5 + 2 * Geom.cmax d ≤ S)
    (hloc : 2 * cloc (Fintype.card V) d ≤ 97 * S)
    (hlocN : ∀ z, AccLe G d Sst (Geom.nbW G [z]) S) (hsL : (c0.s : ℝ) ≤ L) (hSVb : S ≤ Vb)
    -- smallness of `β`, `α`
    (hα1 : c0.α ≤ 1) (hβpos : 0 < β) {Cm γm : ℝ} (hCm : 0 ≤ Cm)
    (hmd : ∀ (Ψ : EuclideanSpace ℂ (AsgS (Supp ρ) c0.s) ≃L[ℂ] EuclideanSpace ℂ (AsgS (Supp ρ) c0.s))
      (Y0 Y1 : AsgS (Supp ρ) c0.s → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
      ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β)
    (hβm : β ≤ γm) (hβc : β ≤ convG d)
    (hβγ : β ≤ γf d hd L (Fintype.card V))
    (hcar : carConst (V := V) (d := d) (α := c0.α) β (2 * c0.α * √S) c0.R₀ S ≤
      γf d hd L (Fintype.card V) ^ 2)
    (hαm : Real.exp (c0.α * √(((d : ℝ) + 2) * S)) - 1 ≤ γf d hd L (Fintype.card V))
    (hαS : c0.α * √S ≤ 1) (hmask : 2 * c0.α * √S ≤ β)
    -- the joins (L15 through L18-J)
    {L₈ C₈ : ℝ} {Cβ₈ K₈ : ℕ} (hL₈ : 1 ≤ L₈) (hC₈ : 1 ≤ C₈) (hcore : JCoreProp d L₈ C₈ Cβ₈ K₈)
    (hw : JWProp d L₈ C₈ Cβ₈ K₈)
    (hL8 : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβ8 : β ≤ (L ^ Cβ₈)⁻¹)
    -- unit input
    (hu1 : nrm2 c0.ρw c0.s c0.u = 1) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      6 * ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) + 1) * convR d ^ 2 *
          coefR (d := d) (√(22 + 18 * d)) (cM c0.b * nrm c0.ρw c0.s c0.u) (ηf L)
            (Pcan d c0.b (2 + 2 * Cm * β)) (kf L) *
          (CbC d * rbConst d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1)) (cR d) (P1f L)
            (Ctx'.CKc d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1))
              (γf d hd L (Fintype.card V))) (max 1 (2 * cM0 d c0.b))) *
          (cM c0.b * nrm c0.ρw c0.s c0.u) ^ rP (P1f L) * c0.τ₀⁻¹ * (c0.R₀ + 1) *
          (B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * nrm2 c0.ρw c0.s c0.u)
              (2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) S +
            B2 (V := V) (d := d) (Real.exp 4) S) +
      6 * ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) + 1) * convR d ^ 2 *
          coefR (d := d) (√(22 + 18 * d)) (cM c0.b * nrm c0.ρw c0.s c0.u) (ηf L)
            (Pcan d c0.b (2 + 2 * Cm * β)) (kf L) *
          (CbC d * rbConst d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1)) (cR d) (P1f L)
            (Ctx'.CKc d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1))
              (γf d hd L (Fintype.card V))) (max 1 (2 * cM0 d c0.b))) *
          (B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * nrm2 c0.ρw c0.s c0.u)
              (2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) S +
            cM0 d c0.b * thirdRHS P Sst σ ρ c0 c0.st.x (calK c0.b * C₈ * L ^ K₈)
              (nrm2 c0.ρw c0.s c0.u) S (2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) 1 L
              (calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((Fintype.card V : ℝ) + 2) ^ 2 *
                Real.exp (-(L ^ 2)) * nrm2 c0.ρw c0.s c0.u)
              c0.R₀ (c0.R₀ + 1) (Fintype.card V + 1) Sst
              (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u))
              (sbW P σ ρ)) +
      6 * ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) + 1) * convR d ^ 2 *
          coefM (d := d) (cD Cm β c0.b) (kf L) *
          B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * nrm2 c0.ρw c0.s c0.u)
            (2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) S +
      6 * ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) + 1) * convR d ^ 2 *
          coefR (d := d) (√(22 + 18 * d)) (cM c0.b * nrm c0.ρw c0.s c0.u) (ηf L)
            (Pcan d c0.b (2 + 2 * Cm * β)) (kf L) *
          (CbC d * rbConst d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1)) (cR d) (P1f L)
            (Ctx'.CKc d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1))
              (γf d hd L (Fintype.card V))) (max 1 (2 * cM0 d c0.b))) *
          (cM c0.b * nrm c0.ρw c0.s c0.u) ^ rP (P1f L) *
          (((Fintype.card V + 1 : ℕ) : ℝ) * Real.exp (-(L ^ 4))) *
          (B1 (d := d) (ℓ := ℓ) (calK c0.b * C₈ * L ^ K₈ * nrm2 c0.ρw c0.s c0.u)
              (2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) S +
            ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, (ℓ j : ℝ)) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) + 1) *
              ((⌈2 * (kf L : ℝ) * (Vb + S) + c0.τ₀⁻¹ * S⌉₊ : ℕ) + 1) * convR d ^ 2 *
              errW (d := d) (Pcan d c0.b (2 + 2 * Cm * β)) (cD Cm β c0.b) (ηf L) (kf L) (ℓ j) +
            errT (4 * (8 * ((m : ℝ) + 1)) ^ c0.s * nrm2 c0.ρw c0.s c0.u) (Real.exp (2 * L ^ 2))
              (√(22 + 18 * d)) (cM c0.b * nrm c0.ρw c0.s c0.u) (ηf L) ((1 / 2 : ℝ) ^ kf L)
              (kf L) (kf L) (ℓ j)) +
        4 * (8 * ((m : ℝ) + 1)) ^ c0.s * nrm2 c0.ρw c0.s c0.u * m *
          ((Fintype.card V : ℝ) * Real.exp (-(L ^ 4)))) := by
  classical
  have hd0 : 0 < d := by omega
  have hS0 : 0 ≤ S := by
    have := Geom.pathConst_pos d; have := Geom.cmax_nonneg d; have := Geom.two_le_L hL
    have : 0 ≤ Geom.pathConst d * 3 * L ^ 5 + 2 * Geom.cmax d := by positivity
    linarith
  have hSpos : 0 < S := by
    have := Geom.pathConst_pos d; have := Geom.cmax_nonneg d; have := Geom.two_le_L hL
    have : 0 < Geom.pathConst d * 3 * L ^ 5 + 2 * Geom.cmax d := by positivity
    linarith
  have hstS : c0.st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hb1 : 1 ≤ c0.b := hb ▸ one_le_bf L
  have hκ0 : 0 < c0.κ₀ := hκ ▸ κf_pos hd
  have hcm : 0 ≤ Geom.cmax d := Geom.cmax_nonneg d
  have hthr1 : Geom.pathConst d * 3 * L ^ 5 + Geom.cmax d ≤ S := by linarith
  have hthr2 : Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ S := by
    rw [show (1 : ℝ) + 2 = 3 by norm_num]; exact hthr1
  have hlive : ∀ j v, ρ.p j v ≠ 0 →
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome := fun j v hv => (hW3 j v hv).2.2
  have hcl := cloc_nonneg (Fintype.card V) d
  -- L18-J standing data
  have hJS : JStd P Sst σ q ρ c0 S Vb β L (sbarW P σ q ρ) S :=
    { hd := hd, inj := hinj, hρw := h.ρw, hDw := h.Dw, hSst := h.sst, hScut := h.scut,
      α0 := h.α, α1 := hα1, trial := h.trial, S0 := hS0, dir := ⟨u₀, hdir, hu₀⟩,
      qD := h.adm.2, Dcost := h.costD, hq := h.hq, W3 := hW3, W1 := hW1,
      sb0 := sbarW_nonneg P σ q ρ,
      cov := fun z _ => cov_le_sbarW P σ q ρ Sst h.hq hlive z,
      small := fun z hz => le_trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (sbarW_le P σ q ρ hW2 hz)) h.α.le) hαS,
      hB := green_sbarW_le P σ q ρ hW2, mask := hmask, thr := hthr2, loc := hlocN,
      β0 := hβpos, sl := hsL, hm := hm, κ0 := h.κ0, κ1 := h.κ5.trans (by norm_num), b1 := h.b1,
      βb := h.βb }
  have hJW : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
          retN P Sst σ ρ c0 (c0.R₀ + 1) p j χ t s γ ≤
        calK c0.b * C₈ * L ^ K₈ * ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x
            (endV P (cstF P Sst σ c0.D j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d (c0.R₀ + 1)
            (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω +
        calK c0.b * C₈ * (4 * ((c0.R₀ + 1 : ℕ) : ℝ) + 15) * ((Fintype.card V : ℝ) + 2) ^ 2 *
          Real.exp (-(L ^ 2)) * nrm2 c0.ρw c0.s c0.u := by
    intro j χ t ht s γ
    have := hJW_of_wcore hL₈ hC₈ hw hJS hL8 hβ8 (c0.R₀ + 1) j χ t ht s γ
    rw [hu1, mul_one] at this
    rw [hu1]
    exact this
  have hJoin := hJoin_of_core (by linarith) hC₈ hcore hJS hL8 hβ8
  have hJ := hJ_of_core (by linarith) hC₈ hcore hJS hL8 hβ8
  have hJz := hJz_of_core (by linarith) hC₈ hcore hJS hL8 hβ8
  -- the reduction
  have hτ1' : c0.τ₀ ≤ 1 := by
    rw [hτ]
    unfold τf lam0
    have hb2 : (1 : ℝ) ≤ bf d L ^ 2 := one_le_pow₀ (one_le_bf L)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_div, div_le_one (by positivity)]
    nlinarith
  have hbp := hbp_of P Sst σ q ρ c0 hd h.ρw h.α h.bp hτ1' h.adm.2 h.hq S (Fintype.card V + 1)
  have hCb : 0 ≤ CbC d := le_trans zero_le_one (le_max_left _ _)
  have hRB := hRB_final hd hinj h hκ hb hR hτ hdir hu₀ hW3 hS0 hW2 hloc hβγ hcar hαm hαS hCb hbp
  have hA : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 S p → ∀ j,
      AnaT P ρ (ctxOf σ ρ c0 p j) (ρ.p j) (termOf P Sst σ q ρ c0 p j) (convR d ^ 2)
        (4 * (8 * ((m : ℝ) + 1)) ^ c0.s * nrm2 c0.ρw c0.s c0.u) (√(22 + 18 * d))
        (cM c0.b * nrm c0.ρw c0.s c0.u) (cD Cm β c0.b) (Pcan d c0.b (2 + 2 * Cm * β)) :=
    fun p _ hp j => anaT_ctx hd h hW3 hW1 hloc hCm hmd hβm hp j
      (conv_ctx P Sst σ q ρ hd c0 h.ρw h.Dw h.trial h.α h.β0 hβc hS0 hdir h.adm.2 h.costD h.hq
        hW3 hW1 p hp j)
      (fun χ hχ => hcrude_of P Sst σ q ρ c0 hd h.ρw h.α hα1 p j χ hχ)
  have hZ : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 S p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → ∀ γ : Word d (Fintype.card V + 1),
        (ctxOf σ ρ c0 p j).cZ P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ) ≤
          cM c0.b * nrm c0.ρw c0.s c0.u :=
    fun p _ hp j => hZ_ctx hd h hloc hCm hmd hβm hp j
  have hcut := hcut_of P Sst σ q ρ hd hinj c0 h.sst hstS h.adm.2 h.hq hW3 hW1 hthr hL h.scut
    (Fintype.card V + 1) hd0
  have hnr := nr_mass_retP P Sst hd hinj ρ c0 hdir hthr1 hL
  have hτpos : 0 < c0.τ₀ := by
    rw [hτ]; unfold τf; have := lam0_pos hd (show 0 < bf d L by linarith [one_le_bf (d := d) L])
    positivity
  have hτ1 : c0.τ₀ ≤ 1 := by
    rw [hτ]
    unfold τf lam0
    have hb2 : (1 : ℝ) ≤ bf d L ^ 2 := one_le_pow₀ (one_le_bf L)
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_div, div_le_one (by positivity)]
    nlinarith
  have hLH : ∀ j, ℓ j ≤ Fintype.card V + 1 := fun j =>
    ((len_lt_card P h.hq hW3 j).le.trans (card_le_univ Sst)).trans (Nat.le_succ _)
  have hn : (Fintype.card V : ℝ) + 2 ≤ Real.exp L :=
    card_add_two_le_exp (by linarith [Geom.two_le_L hL])
  have hL1 : 1 ≤ L := by linarith [Geom.two_le_L hL]
  have hcalK := calK_nonneg c0.b
  have hnu := nrm2_nonneg (rhoS_pos ρ) c0.s c0.u
  have hρu : nrm2 c0.ρw c0.s c0.u = nrm2 (rhoS ρ) c0.s c0.u := by rw [h.ρw]
  have hnu' : 0 ≤ nrm2 c0.ρw c0.s c0.u := by rw [hρu]; exact hnu
  have hCpos : 0 < cD Cm β c0.b := by
    unfold cD
    have : 0 < 2 + 2 * Cm * β := by nlinarith
    have : 0 < 64 * Real.exp 5 * c0.b ^ 2 := by positivity
    positivity
  have hMnn : 0 ≤ calK c0.b * C₈ * L ^ K₈ :=
    mul_nonneg (mul_nonneg hcalK (by linarith)) (pow_nonneg (by linarith) _)
  have hmain := oneWord_wiredC P Sst σ q ρ c0 (η := ηf L) (jc := kf L) hd hinj h.ρw h.sst hstS hdir.1 h.hq h.adm.2 hW3
    (Real.exp_pos _).le hS0 hdens hW1 hW2 hτpos hτ1 (by rw [h.scut]; linarith) h.costD
    (show 0 < Vb + S by linarith [hSVb]) (one_le_kf hL1) (Nat.le_ceil _)
    (Nat.lt_succ_self _) hLH (cM0_nonneg hd (by linarith)) c0.R₀ (c0.R₀ + 1) (by omega) Sst
    (sq_nonneg _) hCpos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _) (rf_one_le L)
    (rf_lt_two L) (one_le_kf hL1) (mul_nonneg (by positivity) hnu')
    (mul_nonneg hCb (rbConst_nonneg' hd (le_trans (le_max_right _ _) (le_max_right _ _))
      (four_le_P1f L)))
    (mul_nonneg (by unfold cM; positivity) (Real.sqrt_nonneg (nrm2 c0.ρw c0.s c0.u)))
    (by positivity) hA hZ hRB (fun p _ _ => hcut p) (hcrude_of P Sst σ q ρ c0 hd h.ρw h.α hα1) hnr
    (mul_nonneg hMnn hnu') hJoin (A_le hL1 hn)
    (fun z => nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u))
    hMnn (by positivity) hnu'
    (fun z => by rw [h.ρw]; exact nrm2_nonneg (rhoS_pos ρ) _ _) hL zero_le_one hJ
    (fun z _ => hJz z) hJW
  exact hmain

end CriticalCounting.Walks.Prop31.Final
