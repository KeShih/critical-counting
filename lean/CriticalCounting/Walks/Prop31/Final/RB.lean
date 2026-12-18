import CriticalCounting.Walks.Prop31.Wire9.OneWordRB2
import CriticalCounting.Walks.Prop31.Wire9.OneWordAO
import CriticalCounting.Walks.Prop31.Final.PPoly
import CriticalCounting.Walks.Prop31.Final.PSmall
import CriticalCounting.Walks.Prop31.Final.CovU
import CriticalCounting.Walks.Prop31.Final.Ana
import CriticalCounting.Walks.Prop31.Final.Params

/-!
# Walks Prop 3.1, lane L18 (Final): the input `hRB` of the reduction, with the parameters of B4 §0

Paper (§9.1–§9.2, (eq:rbound) used with `a = M_t`): lane L17's `hRB_of'` (markers discharged) and
`hAO_of` ((eq:pert) at the calibrated rows, from L16's `pertHyp_cal`), with
* `κ₀ = κf d`, `b = bf d L`, `P₁ = P1f L`, `r = rP P₁`, `R₀ = ⌈4·decayDen·b² + 1⌉`, `τ₀ = λ₀/4`
  (`λ₀ = lam0 d b`), markers `c = cM0 d b`, window `W = R₀ + 1`, `T = S_*`;
* horizon `H = n + 1`, depth bound `K = log₂(n+1) + 1` (`H ≤ 2^K`);
* row constant `C_p = max(Ccal d b, 1)`, perturbation size `γ = gamSel d C P₁ K c b` (lane L18-P),
  with `C = CcalR κ₀ b C_p`; mask coverage `s̄ = sbarW` (`B = S`, `γ_J = 2α√S`), uniform coverage
  `P_m = (d+2)S` (`covZ_le_uniform`).

## Main statement
**`hRB_final`**: exactly the hypothesis `hRB` of `oneWord_wiredC` (`M_R = S`), carrying only
lane L17's `hbp` (`b'² ≤ C_b S'`, not yet supplied by L17) and the four smallness conditions
`β ≤ γ`, `carConst ≤ γ²`, `e^{α√P_m} − 1 ≤ γ`, `α√S ≤ 1` (inverse polynomials, chosen in `Main`).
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

/-- The probe depth `R₀ = ⌈4·decayDen·b² + 1⌉`. -/
def R0f (d : ℕ) (b : ℝ) : ℕ := ⌈4 * AngularLoss.decayDen d * b ^ 2 + 1⌉₊

/-- The source threshold `τ₀ = λ₀/4`. -/
def τf (d : ℕ) (b : ℝ) : ℝ := lam0 d b / 4

/-- `K = log₂(n+1) + 1`. -/
def Kf (n : ℕ) : ℕ := Nat.log 2 (n + 1) + 1

lemma H_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ Kf n := by
  unfold Kf
  exact (Nat.lt_pow_succ_log_self (by norm_num) (n + 1)).le

/-- The row constant `C_p = max(Ccal d b, 1)`. -/
def Cpf (d : ℕ) (hd : 2 ≤ d) (b : ℝ) : ℝ := max (Ccal d hd b) 1

/-- The row constant `C = CcalR κ₀ b C_p` of Lemma 7.1. -/
def CRf (d : ℕ) (hd : 2 ≤ d) (b : ℝ) : ℝ := Ctx'.CcalR (d := d) (κf d) b (Cpf d hd b)

/-- The perturbation size `γ`. -/
def γf (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (n : ℕ) : ℝ :=
  gamSel d (CRf d hd (bf d L)) (P1f L) (Kf n) (cM0 d (bf d L)) (bf d L)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

lemma rbConst_nonneg' {d : ℕ} (hd : 2 ≤ d) {C γ cc : ℝ} {P1 : ℕ} (hC : 1 ≤ C) (hP : 4 ≤ P1) :
    0 ≤ rbConst d C (cR d) P1 (Ctx'.CKc d C γ) (max 1 (2 * cc)) := by
  have : NeZero d := ⟨by omega⟩
  unfold rbConst
  have hg := gainC_pos (d := d) hC (cR_pos' hd) hP
  have hm : 0 ≤ max 1 (2 * cc) := le_trans zero_le_one (le_max_left _ _)
  have : 0 ≤ 1 + 4 * (Ctx'.CKc d C γ * d) ^ 2 * max 1 (2 * cc) := by positivity
  exact mul_nonneg (div_nonneg (by norm_num) hg.le) this

lemma one_le_CRf (hd : 2 ≤ d) (b : ℝ) : 1 ≤ CRf d hd b :=
  le_trans (le_max_right _ _) (le_max_right _ _)

lemma γf_spec (hd : 2 ≤ d) (L : ℝ) (n : ℕ) :
    0 < γf d hd L n ∧ γf d hd L n ≤ gamStar d (CRf d hd (bf d L)) (P1f L) (Kf n) (cM0 d (bf d L)) ∧
      γf d hd L n ≤ rcal d (bf d L) / 4 ∧ γf d hd L n ≤ 1 :=
  gamSel_spec hd (one_le_CRf hd _) (by have := four_le_P1f L; omega)
    (cM0_nonneg hd (by linarith [one_le_bf (d := d) L])) (one_le_bf L)

/-- **`hRB` of `oneWord_wiredC` with the parameters of B4 §0.** -/
theorem hRB_final (hd : 2 ≤ d) (hinj : PortInj P) {c0 : Ctx V d (Supp ρ)} {S Vb β L : ℝ}
    (h : Inst0 P Sst σ q ρ c0 S Vb β) (hκ : c0.κ₀ = κf d) (hb : c0.b = bf d L)
    (hR : c0.R₀ = R0f d (bf d L)) (hτ : c0.τ₀ = τf d (bf d L))
    {u₀ : V} (hdir : DirStart P Sst c0.st u₀) (hu₀ : u₀ ∈ c0.D)
    (hW3 : W3live P Sst σ q ρ) (hS : 0 ≤ S)
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S)
    (hloc : 2 * cloc (Fintype.card V) d ≤ 97 * S)
    -- smallness (inverse polynomials, chosen in `Main`)
    (hβγ : β ≤ γf d hd L (Fintype.card V))
    (hcar : carConst (V := V) (d := d) (α := c0.α) β (2 * c0.α * √S) c0.R₀ S ≤
      γf d hd L (Fintype.card V) ^ 2)
    (hαm : Real.exp (c0.α * √(((d : ℝ) + 2) * S)) - 1 ≤ γf d hd L (Fintype.card V))
    (hαS : c0.α * √S ≤ 1)
    -- carried (lane L17): `b'² ≤ C_b S'` on the continuation rows
    {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hbp : ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 S p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ (γ' : Word d (Fintype.card V + 1)) k, k < (ctxOf σ ρ c0 p j).cSig P χ t γ' →
      (ctxOf σ ρ c0 p j).cB P χ t γ' k ^ 2 ≤ Cb * SpN (piW (rhoS ρ) c0.s)
        (Rt' P (ctxOf σ ρ c0 p j) χ t h.α Sst c0.R₀) (Zt P (ctxOf σ ρ c0 p j) χ t h.α)
        (pl [] γ' k)) :
    ∀ p ∈ prefTree P c0.st, RetP P Sst ρ c0 S p → ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t → 0 < (ctxOf σ ρ c0 p j).μC P χ t →
        (ctxOf σ ρ c0 p j).Qhat P (Fintype.card V + 1) (rP (P1f L)) χ t ≤
          (Cb * rbConst d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1)) (cR d) (P1f L)
            (Ctx'.CKc d (Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1))
              (γf d hd L (Fintype.card V)))
            (max 1 (2 * cM0 d c0.b))) *
          ((wordFilt d (Fintype.card V + 1) (by omega)).E
            (fun γ' => (ctxOf σ ρ c0 p j).cZ P χ t γ' ((ctxOf σ ρ c0 p j).cSig P χ t γ') ^
              rP (P1f L)) +
            (ctxOf σ ρ c0 p j).μC P χ t ^ (rP (P1f L) - 2) *
              (ctxOf σ ρ c0 p j).EIc P (by omega) (Fintype.card V + 1)
                (Icont P Sst σ ρ c0 (cM0 d c0.b) c0.R₀ (c0.R₀ + 1) Sst (Fintype.card V + 1) p j t χ)
                χ t) := by
  obtain ⟨hγ0, hγs, hγr, hγ1⟩ := γf_spec hd L (Fintype.card V)
  have hb1 : 1 ≤ c0.b := hb ▸ one_le_bf L
  have hb0 : 0 < c0.b := by linarith
  have hκ0 : 0 < c0.κ₀ := hκ ▸ κf_pos hd
  have hκk : c0.κ₀ ≤ kap d := hκ ▸ κf_le_kap
  have hstS : c0.st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hlam : 0 < lam0 d c0.b := lam0_pos hd hb0
  have hτ1 : c0.τ₀ ≤ 1 := by
    rw [hτ, ← hb]
    unfold τf lam0
    have : (1 : ℝ) ≤ 64 * d * c0.b ^ 2 := by
      have : (1 : ℝ) ≤ c0.b ^ 2 := one_le_pow₀ hb1
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [div_div, div_le_one (by positivity)]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 64 * d * c0.b ^ 2 * 4 := by nlinarith
  have hR' : 4 * AngularLoss.decayDen d * c0.b ^ 2 + 1 ≤ c0.R₀ := by
    rw [hR, hb]; unfold R0f; exact Nat.le_ceil _
  have hτl : c0.τ₀ ≤ lam0 d c0.b / 4 := by rw [hτ, hb]; rfl
  have hsc := h.scut
  have hcl := cloc_nonneg (Fintype.card V) d
  have hrange : S + Vb + c0.Scut + cloc (Fintype.card V) d ≤ Vb + 100 * S := by
    rw [hsc]; linarith
  have hrange2 : S + Vb + c0.Scut + 2 * cloc (Fintype.card V) d ≤ Vb + 100 * S := by
    rw [hsc]; linarith
  have hlive : ∀ j v, ρ.p j v ≠ 0 →
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome := fun j v hv => (hW3 j v hv).2.2
  -- mask coverage
  have hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤ sbarW P σ q ρ z :=
    fun z _ => cov_le_sbarW P σ q ρ Sst h.hq hlive z
  have hsmall : ∀ z ∈ Sst, c0.α * √(sbarW P σ q ρ z) ≤ 1 := fun z hz =>
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sbarW_le P σ q ρ hW2 hz)) h.α.le) hαS
  have hγJ : 4 * c0.α ^ 2 * S ≤ (2 * c0.α * √S) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hS]; nlinarith
  have hC1 : 1 ≤ CRf d hd (bf d L) := one_le_CRf hd _
  have hsm3 := hRB_small hd hC1 (four_le_P1f L) (cM0_nonneg hd (by linarith [one_le_bf (d := d) L]))
    hγ0.le hγs
  -- (eq:pert) at the rows (L17 `hAO_of`)
  have hcovU : ∀ z, ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ c0.Dw j ω then 1 else 0) ≤
      ((d : ℝ) + 2) * S := by
    intro z
    rw [h.Dw]
    exact covZ_le_uniform P Sst σ q ρ h.hq hW3 hS hW2 z
  have hAO := hAO_of P Sst σ q ρ c0 hd h.α h.sst h.Dw h.adm.2 h.hq hstS hτ1 hκ0 hκk hb1 h.trial
    h.β0 h.costD hrange2 hcovU hβγ hαm (hb ▸ hγr)
  have e2 : Ctx'.CcalR (d := d) c0.κ₀ c0.b (max (Ccal d hd c0.b) 1) = CRf d hd (bf d L) := by
    rw [hκ, hb]; rfl
  rw [← e2] at hsm3
  rw [← hb] at hsm3
  exact hRB_of' P Sst σ q ρ c0 hd hinj h.ρw h.α h.sst h.Dw h.adm.2 h.hq hτ1 hκ0 hκk hb0 hstS
    hdir.1 hdir.2.2 hu₀ hR' hτl h.trial h.costD hrange (sbarW P σ q ρ) (sbarW_nonneg P σ q ρ)
    hcov hsmall hS (green_sbarW_le P σ q ρ hW2) hγJ hγ0.le (le_max_right _ _) hcar
    (H_le_two_pow (Fintype.card V)) hsm3.1 (four_le_P1f L) hsm3.2.1
    (by rw [hκ, hb]; exact hmC0_le_bf L) hsm3.2.2 hCb hAO hbp

end CriticalCounting.Walks.Prop31.Final
