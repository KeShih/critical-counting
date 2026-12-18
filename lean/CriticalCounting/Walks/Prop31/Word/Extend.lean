import CriticalCounting.Walks.Prop31.Word.Cont
import CriticalCounting.Walks.Prop31.Word.Global

/-!
# Walks Prop 3.1, lane L13: extending the prediction (B4.2.13) and (eq:remaining)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 813–823):

> Put `H_{pt} = G_{V_0}(a_t, v)`. The probability of the stop (eq:source) is at most
> `τ_0^{−1}(R_0+1)H_{pt}` (eq:short). [...] At fixed failure the response vanishes, and at a source
> or the path cutoff it is bounded. Use (eq:rbound) with `a = M_t` when positive. The weight on the
> left is precisely the one in `Q_t`. [...] The factor `M_t^{2−r}` cancels `a^{r−2}` on the right.
> Consequently (eq:tel)–(eq:predict) and the bounded conversion back to angles reduce (eq:one) to
> bounding `𝒮 M_t² + 𝒮(M_t^{2−r} H_{pt}) + 𝒮(E_γ Σ_{s<σ} I_s)` (eq:remaining).

Blueprint B4.2.13 (with R-B4b MINOR 4: applied only on supported words, whose prefixes cost `≤ S`)
and B4.2.14.

## Main statements
* `Hpt` (`H_{pt} = G_{V_0}(a_t, v)` in the graph induced on the `ω`-independent residual `V_0`),
  `EIc` (`E_γ Σ_{s<σ} I_s`), `Rrem` (the row bound `C_rb(C_M^r M_t^{2−r}(τ₀⁻¹(R₀+1)H_{pt} + ε_cut) + E_γΣI)`).
* `EZ_le`: `E_γ ‖Z_σ‖^r ≤ C_M^r (P(source stop) + P(cutoff stop))` (responses vanish at (a), (b)).
* **`extend`** (B4.2.13): from (eq:rbound) on the continuation tree [`hRB`], (eq:short) [`hshort`],
  the cutoff mass [`hcut`], `σ < H` [`hσ`] and `‖Z_σ‖ ≤ C_M` [`hZ`]:
  `M_t^{2−r} Q_t ≤ Rrem` on every run — exactly `TypeHyps.Rb` with `R = Rrem`.
* **`reduction_remaining`** (B4.2.14 = the reduction to (eq:remaining)):
  `oneWord ≤ Cᴹ·𝒮(M²) + Cᴴ·𝒮(1_{ord} M^{2−r} H_{pt}) + Cᴵ·𝒮(1_{ord} E_γΣ_{s<σ}I_s) + Cᶜ·𝒮(1_{ord}M^{2−r}) + Err`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

namespace Ctx

variable (c : Ctx V d Ω) (P : PortNumbering G d) {L H : ℕ}

/-- `H_{pt} = G_{V_0}(a_t, v)` (Green function of the graph induced on `V_0 = R_t`). -/
def Hpt (χ : Word d L) (t : ℕ) : ℝ :=
  match wPiv P c.σ₀ χ t with
  | none => 0
  | some a => HardCore.Walk.green (Geom.onSet G (c.Rt P χ t)) d a (c.vT P)

lemma Hpt_nonneg (χ : Word d L) (t : ℕ) : 0 ≤ c.Hpt P χ t := by
  unfold Hpt
  split
  · exact le_rfl
  · exact HardCore.Walk.green_nonneg _ _

/-- `E_γ Σ_{s<σ} I_s` for a nonnegative row functional `I` of the continuation. -/
def EIc (hd : 0 < d) (H : ℕ) (I : Word d H → ℕ → ℝ) (χ : Word d L) (t : ℕ) : ℝ :=
  (wordFilt d H hd).E (fun γ => ∑ s ∈ range (c.cSig P χ t γ), I γ s)

/-- The row bound of B4.2.13. -/
def Rrem (hd : 0 < d) (H : ℕ) (I : Word d H → ℕ → ℝ) (Crb CM εcut r : ℝ) (χ : Word d L)
    (t : ℕ) : ℝ :=
  Crb * (CM ^ r * c.μC P χ t ^ (2 - r) * (c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t + εcut) +
    c.EIc P hd H I χ t)

lemma cZ_eq_zero_of_A (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ)
    (h : stopA (c.cR P χ t γ s) (c.cSite P χ t γ s)) : c.cZ P χ t γ s = 0 := by
  have hW : ∀ a, c.cWf P χ t γ s a ⊆ c.cR P χ t γ s := fun a =>
    sdiff_subset_sdiff (wRes_subset P c.st c.p c.D _ c.σ₀ χ t) le_rfl
  unfold cZ
  rw [nodeW_eq_zero_of_stopA hW h, lift_zero]
  simp [nrm, nrm2]

lemma cZ_eq_zero_of_B (χ : Word d L) (t : ℕ) (γ : Word d H) (s : ℕ)
    (h : stopB (c.cR P χ t γ s) (c.vT P)) : c.cZ P χ t γ s = 0 := by
  have hW : ∀ a, c.cWf P χ t γ s a ⊆ c.cR P χ t γ s := fun a =>
    sdiff_subset_sdiff (wRes_subset P c.st c.p c.D _ c.σ₀ χ t) le_rfl
  unfold cZ
  rw [nodeW_eq_zero_of_stopB hW h, lift_zero]
  simp [nrm, nrm2]

/-- `E_γ ‖Z_σ‖^r ≤ C_M^r (P(source stop) + P(cutoff stop))`. -/
theorem EZ_le (hd : 0 < d) (χ : Word d L) (t : ℕ) {r CM : ℝ} (hr : 0 < r) (hCM : 0 ≤ CM)
    (hσ : ∀ γ : Word d H, c.cSig P χ t γ < H) (hZ : ∀ γ : Word d H, c.cZ P χ t γ (c.cSig P χ t γ) ≤ CM) :
    (wordFilt d H hd).E (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) ≤
      CM ^ r * ((wordFilt d H hd).prob (fun γ => stopC G d (c.cR P χ t γ (c.cSig P χ t γ)) c.R₀ c.τ₀
          (c.cSite P χ t γ (c.cSig P χ t γ)) (c.vT P)) +
        (wordFilt d H hd).prob (fun γ =>
          ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut)) := by
  classical
  rw [prob_eq_E, prob_eq_E, ← E_add, ← E_const_mul]
  refine E_mono fun γ => ?_
  set σ := c.cSig P χ t γ
  have hZ0 : 0 ≤ c.cZ P χ t γ σ := Real.sqrt_nonneg _
  have hpow : c.cZ P χ t γ σ ^ r ≤ CM ^ r := Real.rpow_le_rpow hZ0 (hZ γ) hr.le
  have hstop : c.cStop P χ t γ σ := by
    have := hitTime_spec (Q := c.cStop P χ t γ) (hσ γ)
    unfold σ cSig
    convert this
  have hCMr : 0 ≤ CM ^ r := Real.rpow_nonneg hCM r
  rcases hstop with (hA | hB | hC) | hcut
  · rw [c.cZ_eq_zero_of_A P χ t γ σ hA, Real.zero_rpow hr.ne']
    positivity
  · rw [c.cZ_eq_zero_of_B P χ t γ σ hB, Real.zero_rpow hr.ne']
    positivity
  · rw [if_pos hC]
    split_ifs <;> linarith
  · rw [if_pos hcut]
    split_ifs <;> linarith

/-- **B4.2.13 (extending the prediction).** On every run of a word, `M_t^{2−r} Q_t ≤ Rrem`, given
(eq:rbound) for the continuation tree (`hRB`, with `a = M_t`), (eq:short) (`hshort`), the cutoff mass
(`hcut`), `σ < H` (`hσ`) and `‖Z_σ‖ ≤ C_M` (`hZ`). -/
theorem extend (hd : 0 < d) (I : Word d H → ℕ → ℝ) {Crb CM εcut r : ℝ} (χ : Word d L) {k₀ t : ℕ}
    (hk : k₀ ≤ t) (htτ : t < tauR (fun t χ => c.oC P χ t) k₀ χ) (hH : L - t ≤ H)
    (hr1 : 1 ≤ r) (hr2 : r < 2) (hCrb : 0 ≤ Crb) (hCM : 0 ≤ CM) (hεcut : 0 ≤ εcut)
    (hτ₀ : 0 ≤ c.τ₀) (hI : ∀ γ s, 0 ≤ I γ s)
    (hRB : c.Qhat P H r χ t ≤ Crb * ((wordFilt d H hd).E
      (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) + c.μC P χ t ^ (r - 2) * c.EIc P hd H I χ t))
    (hσ : ∀ γ : Word d H, c.cSig P χ t γ < H)
    (hZ : ∀ γ : Word d H, c.cZ P χ t γ (c.cSig P χ t γ) ≤ CM)
    (hshort : (wordFilt d H hd).prob (fun γ => stopC G d (c.cR P χ t γ (c.cSig P χ t γ)) c.R₀ c.τ₀
      (c.cSite P χ t γ (c.cSig P χ t γ)) (c.vT P)) ≤ c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t)
    (hcut : (wordFilt d H hd).prob (fun γ =>
      ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut) ≤ εcut) :
    c.μC P χ t ^ (2 - r) * (wordFilt d L hd).predQ (tauR (fun t χ => c.oC P χ t) k₀)
      (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) r t χ ≤
        c.Rrem P hd H I Crb CM εcut r χ t := by
  set μ := c.μC P χ t
  have hμ0 : 0 ≤ μ := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hEI : 0 ≤ c.EIc P hd H I χ t := E_nonneg fun γ => sum_nonneg fun s _ => hI γ s
  have hR0 : 0 ≤ c.Rrem P hd H I Crb CM εcut r χ t := by
    unfold Rrem
    have := c.Hpt_nonneg P χ t
    have := Real.rpow_nonneg hCM r
    have := Real.rpow_nonneg hμ0 (2 - r)
    positivity
  have hQ := c.predQ_le_Qhat P hd χ hk htτ hH (r := r)
  rcases hμ0.eq_or_lt with hμ | hμ
  · rw [← hμ, Real.zero_rpow (by linarith), zero_mul]
    exact hR0
  have hμr : μ ^ (2 - r) * μ ^ (r - 2) = 1 := by
    rw [← Real.rpow_add hμ]; simp
  have hEZ := c.EZ_le P hd χ t (by linarith) hCM hσ hZ (r := r)
  have hpos : 0 ≤ μ ^ (2 - r) := Real.rpow_nonneg hμ0 _
  calc μ ^ (2 - r) * _ ≤ μ ^ (2 - r) * c.Qhat P H r χ t := mul_le_mul_of_nonneg_left hQ hpos
    _ ≤ μ ^ (2 - r) * (Crb * ((wordFilt d H hd).E
          (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) + μ ^ (r - 2) * c.EIc P hd H I χ t)) :=
        mul_le_mul_of_nonneg_left hRB hpos
    _ = Crb * (μ ^ (2 - r) * (wordFilt d H hd).E
          (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) + c.EIc P hd H I χ t) := by
        have e : ∀ A B : ℝ, μ ^ (2 - r) * (Crb * (A + μ ^ (r - 2) * B)) =
            Crb * (μ ^ (2 - r) * A + (μ ^ (2 - r) * μ ^ (r - 2)) * B) := fun A B => by ring
        rw [e, hμr, one_mul]
    _ ≤ c.Rrem P hd H I Crb CM εcut r χ t := by
        unfold Rrem
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hCrb
        calc μ ^ (2 - r) * _ ≤ μ ^ (2 - r) * (CM ^ r * (c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t + εcut)) :=
              mul_le_mul_of_nonneg_left (hEZ.trans (mul_le_mul_of_nonneg_left
                (add_le_add hshort hcut) (Real.rpow_nonneg hCM r))) hpos
          _ = CM ^ r * μ ^ (2 - r) * (c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t + εcut) := by ring

/-- The hypotheses of `extend` at one ordinary departure. -/
structure ExtHyps (hd : 0 < d) (H : ℕ) (I : Word d H → ℕ → ℝ) (Crb CM εcut r : ℝ)
    (χ : Word d L) (t : ℕ) : Prop where
  RB : c.Qhat P H r χ t ≤ Crb * ((wordFilt d H hd).E
    (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) + c.μC P χ t ^ (r - 2) * c.EIc P hd H I χ t)
  sig : ∀ γ : Word d H, c.cSig P χ t γ < H
  Z : ∀ γ : Word d H, c.cZ P χ t γ (c.cSig P χ t γ) ≤ CM
  short : (wordFilt d H hd).prob (fun γ => stopC G d (c.cR P χ t γ (c.cSig P χ t γ)) c.R₀ c.τ₀
    (c.cSite P χ t γ (c.cSig P χ t γ)) (c.vT P)) ≤ c.τ₀⁻¹ * (c.R₀ + 1) * c.Hpt P χ t
  cut : (wordFilt d H hd).prob (fun γ =>
    ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut) ≤ εcut

/-- `TypeHyps.Rb` with `R = Rrem`, from `extend` at every ordinary departure of supported words. -/
theorem rb_of_extend (hd : 0 < d) (ρj : Word d L → ℝ) (I : ℕ → Word d L → Word d H → ℕ → ℝ)
    {Crb CM εcut r : ℝ} (hLH : L ≤ H) (hr1 : 1 ≤ r) (hr2 : r < 2) (hCrb : 0 ≤ Crb) (hCM : 0 ≤ CM)
    (hεcut : 0 ≤ εcut) (hτ₀ : 0 ≤ c.τ₀) (hI : ∀ t χ γ s, 0 ≤ I t χ γ s)
    (hE : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t → c.ExtHyps P hd H (I t χ) Crb CM εcut r χ t) :
    ∀ χ, ρj χ ≠ 0 → ∀ k₀ ∈ starts L (fun t => c.oC P χ t),
      ∀ t ∈ Ico k₀ (tauR (fun t χ => c.oC P χ t) k₀ χ),
        c.μC P χ t ^ (2 - r) * (wordFilt d L hd).predQ (tauR (fun t χ => c.oC P χ t) k₀)
          (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) r t χ ≤
            c.Rrem P hd H (I t χ) Crb CM εcut r χ t := by
  intro χ hχ k₀ _ t ht
  have h1 := (mem_Ico.1 ht).1
  have h2 := (mem_Ico.1 ht).2
  have htL : t < L := lt_of_mem_tauR h2
  have ho : c.oC P χ t := ord_of_mem_tauR (o := fun t χ => c.oC P χ t) h1 h2
  have E := hE χ hχ t htL ho
  exact c.extend P hd (I t χ) χ h1 h2 (by omega) hr1 hr2 hCrb hCM hεcut hτ₀ (hI t χ) E.RB E.sig
    E.Z E.short E.cut

end Ctx

section Remaining

variable {V' : Type} [Fintype V'] [DecidableEq V'] {G' : SimpleGraph V'} [DecidableRel G'.Adj]
  (P : PortNumbering G' d) (Sst : Finset V') {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V' d) (q : Fin m → V') (ρ : Anova.PW (fun j => Word d (ℓ j)))

lemma sumS_lin (st : HState V' d) (a b e : ℝ)
    (f g h : Pref d → (j : Fin m) → Word d (ℓ j) → ℕ → ℝ) :
    sumS P st ρ (fun p j χ t => a * f p j χ t + b * g p j χ t + e * h p j χ t) =
      a * sumS P st ρ f + b * sumS P st ρ g + e * sumS P st ρ h := by
  simp only [sumS, mul_add, sum_add_distrib, mul_sum]
  congr 1
  · congr 1 <;> exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => sum_congr rfl fun χ _ =>
      sum_congr rfl fun t _ => by ring
  · exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => sum_congr rfl fun χ _ =>
      sum_congr rfl fun t _ => by ring

/-- **B4.2.14: reduction of (eq:one) to (eq:remaining).** With the row bound of B4.2.13
(`R = Rrem`), `oneWord ≤ Cᴴ·𝒮(1_{ord} M^{2−r}H_{pt}) + Cᴵ·𝒮(1_{ord} E_γΣ_{s<σ}I_s) + Cᴹ·𝒮(M²)
+ Cᶜ·𝒮(1_{ord} M^{2−r}) + Err`, where `Cᴿ = 6(N+1)C_cv·coefR`, `Cᴴ = Cᴿ C_rb C_M^r τ₀⁻¹(R₀+1)`,
`Cᴵ = Cᴿ C_rb`, `Cᶜ = Cᴿ C_rb C_M^r ε_cut`, `Cᴹ = 6(N+1)C_cv·coefM` and `Err` as in `reduction`. -/
theorem reduction_remaining (hd2 : 2 ≤ d) (c0 : Ctx V' d (Supp ρ)) (hρw : c0.ρw = rhoS ρ)
    (Ret : Pref d → Prop) [DecidablePred Ret] (H : ℕ)
    (I : Pref d → (j : Fin m) → ℕ → Word d (ℓ j) → Word d H → ℕ → ℝ)
    {Ccv Ccr Dens Cβ CM C η r Pc ε₁ εP Crb CMr εcut : ℝ} {k jc N : ℕ}
    (hT : ∀ p ∈ prefTree P c0.st, Ret p → ∀ j, TypeHyps P ρ (ctxOf σ ρ c0 p j) (by omega)
      (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Dens Cβ CM C r Pc ε₁ N
      (fun t χ => (ctxOf σ ρ c0 p j).Rrem P (by omega) H (I p j t χ) Crb CMr εcut r χ t))
    (hcrude : ∀ p j χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ Ccr)
    (hI : ∀ p j t χ γ s, 0 ≤ I p j t χ γ s) (hε₁ : 0 ≤ ε₁)
    (hnr : ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ Ret p), Hist.mu P c0.st p.1 p.2 ≤ εP)
    (hCcv : 0 ≤ Ccv) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hk : 1 ≤ k) (hCcr : 0 ≤ Ccr) (hDens : 0 ≤ Dens) (hCrb : 0 ≤ Crb) (hCMr : 0 ≤ CMr)
    (hεcut : 0 ≤ εcut) (hτ₀ : 0 ≤ c0.τ₀) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb * CMr ^ r * c0.τ₀⁻¹ * (c0.R₀ + 1) *
          sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
            (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) * (ctxOf σ ρ c0 p j).Hpt P χ t else 0) +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb *
          sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
            (ctxOf σ ρ c0 p j).EIc P (by omega) H (I p j t χ) χ t else 0) +
      6 * (N + 1) * Ccv * coefM (d := d) C jc *
          sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) +
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * Crb * CMr ^ r * εcut *
          sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
            (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) else 0) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * (N + 1) * (N + 1) * Ccv * errW (d := d) Pc C η jc (ℓ j) +
            errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j)) + Ccr * m * εP) := by
  have hd : 0 < d := by omega
  have hR0 : ∀ p j t χ, 0 ≤ (ctxOf σ ρ c0 p j).Rrem P hd H (I p j t χ) Crb CMr εcut r χ t := by
    intro p j t χ
    unfold Ctx.Rrem
    have h1 := (ctxOf σ ρ c0 p j).Hpt_nonneg P χ t
    have h2 := Real.rpow_nonneg hCMr r
    have h3 := Real.rpow_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _) :
      0 ≤ (ctxOf σ ρ c0 p j).μC P χ t) (2 - r)
    have h4 : 0 ≤ (ctxOf σ ρ c0 p j).EIc P hd H (I p j t χ) χ t :=
      E_nonneg fun γ => sum_nonneg fun s _ => hI p j t χ γ s
    have h5 : 0 ≤ (ctxOf σ ρ c0 p j).τ₀⁻¹ := inv_nonneg.2 hτ₀
    positivity
  have h := reduction P Sst σ q ρ hd2 c0 hρw Ret
    (fun p j t χ => (ctxOf σ ρ c0 p j).Rrem P hd H (I p j t χ) Crb CMr εcut r χ t) hT hcrude hR0
    hε₁ hnr hCcv hC hCβ hη hr1 hr2 hk hCcr hDens (jc := jc)
  refine h.trans (le_of_eq ?_)
  have hsplit : sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
      (ctxOf σ ρ c0 p j).Rrem P hd H (I p j t χ) Crb CMr εcut r χ t else 0) =
      (Crb * CMr ^ r * c0.τ₀⁻¹ * (c0.R₀ + 1)) * sumS P c0.st ρ (fun p j χ t =>
          if (ctxOf σ ρ c0 p j).oC P χ t then
            (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) * (ctxOf σ ρ c0 p j).Hpt P χ t else 0) +
        Crb * sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
            (ctxOf σ ρ c0 p j).EIc P hd H (I p j t χ) χ t else 0) +
        (Crb * CMr ^ r * εcut) * sumS P c0.st ρ (fun p j χ t =>
          if (ctxOf σ ρ c0 p j).oC P χ t then (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) else 0) := by
    rw [← sumS_lin]
    congr 1
    funext p j χ t
    split_ifs
    · simp only [Ctx.Rrem]
      have e1 : (ctxOf σ ρ c0 p j).τ₀ = c0.τ₀ := rfl
      have e2 : (ctxOf σ ρ c0 p j).R₀ = c0.R₀ := rfl
      rw [e1, e2]
      ring
    · ring
  rw [hsplit]
  ring

end Remaining

end CriticalCounting.Walks.Prop31.Word
