import CriticalCounting.Walks.Prop31.Wire9.Pivots

/-!
# Walks Prop 3.1, lane L17 (Wire9): L13's per-type hypotheses from their providers

Blueprint B4.2.14 (the hypotheses of the reduction for one retained outer prefix and one word
type), B4.2.8 (counts), B4.2.12 (eq:short), B4.2.13 (extending the prediction).

L13's `TypeHyps` bundles, for one context `ctxOf p j`: the density (W3), the analytic row facts
(`conv`, `crude`, `Ds`, `es`, `Do`, `eo`, `M`, `β0`, `βμ`, `cancel` — lane L16 / I3, I8), the
exceptional counts (`exc`, B4.2.8) and the row bound `Rb` (B4.2.13). Here
* `exc` is discharged by L13's `Ctx.exc_of` (from (W1), (W3), the cost of `D_p` for retained `p`);
* `Rb` is discharged by L13's `Ctx.extend` with `ExtHyps.sig` = `Ctx.cSig_lt` (`H > |V|`) and
  `ExtHyps.short` = `Ctx.eq_short`; the remaining inputs `ExtHyps.RB` (only needed where
  `M_t > 0`; lane L17 phase 2), `ExtHyps.Z` (lane L16) and `ExtHyps.cut` (I9(d)/I11, assembly)
  are explicit hypotheses;
* the analytic facts are the structure `AnaT` (fields verbatim from `TypeHyps`).

## Main statements
* `AnaT` (analytic fields of `TypeHyps`, provider L16 / assembly).
* `Rrem_nonneg`; **`rb_of_parts`**: `TypeHyps.Rb` from `RB` on `M_t > 0`, `Z`, `cut`.
* **`typeHyps_of`**: `TypeHyps` for `ctxOf p j` with `ε₁ = 2^{-k}` and `R = Rrem`.

## Deviations
`RB` is required only at departures with `M_t > 0` (at `M_t = 0` the left side of B4.2.13 is `0`);
this is weaker than L13's `ExtHyps.RB`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **The analytic fields of L13's `TypeHyps`** (provider: lane L16 for `Ds … cancel`, I8 for
`conv`, I3 for `crude`). Field statements are verbatim those of `TypeHyps`. -/
structure AnaT (c : Ctx V d (Supp ρ)) {L : ℕ} (ρj : Word d L → ℝ) (term : Word d L → ℝ)
    (Ccv Ccr Cβ CM C Pc : ℝ) : Prop where
  conv : ∀ χ, ρj χ ≠ 0 → term χ ≤
    Ccv * ‖toE c.ρw c.s (lift c.ρw c.α c.s c.sg (LamF P c.st c.p c.D c.Dw c.σ₀ χ) c.u)‖ ^ 2
  crude : ∀ χ, ρj χ ≠ 0 → term χ ≤ Ccr
  Ds : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → ‖c.DvC P χ t‖ ≤ C * c.μC P χ t
  es : ∀ χ, ρj χ ≠ 0 → ∀ t i, t < L → ‖c.evC P χ t i‖ ≤ C * c.μC P χ t
  Do : ∀ (χ : Word d L) t, t < L → c.oC P χ t → ‖c.DvC P χ t‖ ≤ C * c.μC P χ t
  eo : ∀ (χ : Word d L) t i, t < L → c.oC P χ t → ‖c.evC P χ t i‖ ≤ C * c.μC P χ t
  M : ∀ (χ : Word d L) t, t < L → c.oC P χ t → c.μC P χ t ≤ CM
  β0 : ∀ (χ : Word d L) t, t < L → c.oC P χ t → 0 ≤ c.βC P χ t
  βμ : ∀ (χ : Word d L) t, t < L → c.oC P χ t → c.βC P χ t ≤ Cβ * c.μC P χ t
  cancel : ∀ (χ : Word d L) t i, t < L → c.oC P χ t →
    ‖c.DvC P χ t + c.evC P χ t i‖ ≤ Pc * c.βC P χ t

lemma Rrem_nonneg (c : Ctx V d (Supp ρ)) (hd : 0 < d) {L H : ℕ} (I : Word d H → ℕ → ℝ)
    (hI : ∀ γ s, 0 ≤ I γ s) {Crb CM εcut r : ℝ} (hCrb : 0 ≤ Crb) (hCM : 0 ≤ CM)
    (hεcut : 0 ≤ εcut) (hτ₀ : 0 ≤ c.τ₀) (χ : Word d L) (t : ℕ) :
    0 ≤ c.Rrem P hd H I Crb CM εcut r χ t := by
  unfold Ctx.Rrem
  have h1 := c.Hpt_nonneg P χ t
  have h2 := Real.rpow_nonneg hCM r
  have h3 := Real.rpow_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _) :
    0 ≤ c.μC P χ t) (2 - r)
  have h4 : 0 ≤ c.EIc P hd H I χ t := E_nonneg fun γ => sum_nonneg fun s _ => hI γ s
  have h5 : 0 ≤ c.τ₀⁻¹ := inv_nonneg.2 hτ₀
  positivity

/-- **`TypeHyps.Rb` from its parts** (B4.2.13): `RB` where `M_t > 0`, `‖Z_σ‖ ≤ C_M`, the cutoff
mass; `σ < H` and (eq:short) are L13's `cSig_lt` and `eq_short`. -/
theorem rb_of_parts (c : Ctx V d (Supp ρ)) (hd : 0 < d) (hinj : PortInj P) {L H : ℕ}
    (hHn : Fintype.card V < H) (hLH : L ≤ H) (ρj : Word d L → ℝ)
    (I : ℕ → Word d L → Word d H → ℕ → ℝ) {Crb CM εcut r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hCrb : 0 ≤ Crb) (hCM : 0 ≤ CM) (hεcut : 0 ≤ εcut) (hτ0 : 0 < c.τ₀) (hτ1 : c.τ₀ ≤ 1)
    (hI : ∀ t χ γ s, 0 ≤ I t χ γ s)
    (hRB : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t → 0 < c.μC P χ t →
      c.Qhat P H r χ t ≤ Crb * ((wordFilt d H hd).E
        (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) + c.μC P χ t ^ (r - 2) * c.EIc P hd H (I t χ) χ t))
    (hZ : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t →
      ∀ γ : Word d H, c.cZ P χ t γ (c.cSig P χ t γ) ≤ CM)
    (hcut : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t → (wordFilt d H hd).prob (fun γ =>
      ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut) ≤ εcut) :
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
  have hμ0 : 0 ≤ c.μC P χ t := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  rcases hμ0.eq_or_lt with hμ | hμ
  · rw [← hμ, Real.zero_rpow (by linarith), zero_mul]
    exact Rrem_nonneg P ρ c hd (I t χ) (hI t χ) hCrb hCM hεcut hτ0.le χ t
  · exact c.extend P hd (I t χ) χ h1 h2 (by omega) hr1 hr2 hCrb hCM hεcut hτ0.le (hI t χ)
      (hRB χ hχ t htL ho hμ) (fun γ => c.cSig_lt P χ t γ hHn) (hZ χ hχ t htL ho)
      (c.eq_short P hd hinj hτ0 hτ1 χ t) (hcut χ hχ t htL ho)

/-- **L13's `TypeHyps` for one context from its providers.** -/
theorem typeHyps_of (c : Ctx V d (Supp ρ)) (hd : 0 < d) (hinj : PortInj P) {L H : ℕ}
    (hHn : Fintype.card V < H) (hLH : L ≤ H) (ρj : Word d L → ℝ) (hρj : ∀ χ, 0 ≤ ρj χ)
    (term : Word d L → ℝ) {Ccv Ccr Dens Cβ CM C Pc : ℝ}
    (hdens : ∀ χ, ρj χ ≤ Dens * ((d : ℝ)⁻¹) ^ L)
    (hA : AnaT P ρ c ρj term Ccv Ccr Cβ CM C Pc)
    -- (eq:B4.2.8) inputs of `exc_of`
    {q₀ : V} (hq : P.nbr c.σ₀.1 c.σ₀.2 = some q₀)
    (hlive : ∀ χ, ρj χ ≠ 0 → c.σ₀.1 ∈ c.Sst ∧ c.σ₀.1 ≠ q₀ ∧
      (P.runF ⟨c.Sst.erase q₀, c.σ₀.1, c.σ₀.2⟩ L χ).isSome)
    {S MR : ℝ} (hW1 : ∀ χ, ρj χ ≠ 0 → AccLe G d c.Sst
      (Geom.nbW G (Geom.nomPath P c.σ₀.1 c.σ₀.2 q₀ L χ)) S)
    (hScut : S ≤ c.Scut) (hstS : c.st.S ⊆ c.Sst) (hv : c.vT P ∈ c.Sst) (hMpos : 0 < MR)
    (hMR : AccLe G d c.Sst (indS (c.D ∪ (c.Sst \ pSet P c.st c.p))) MR)
    (hτ0 : 0 < c.τ₀) (hτ1 : c.τ₀ ≤ 1) {k N : ℕ} (hk : 1 ≤ k)
    (hN : 2 * k * MR + c.τ₀⁻¹ * S ≤ N)
    -- (B4.2.13) inputs
    (I : ℕ → Word d L → Word d H → ℕ → ℝ) {Crb CMr εcut r : ℝ} (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hCrb : 0 ≤ Crb) (hCMr : 0 ≤ CMr) (hεcut : 0 ≤ εcut) (hI : ∀ t χ γ s, 0 ≤ I t χ γ s)
    (hRB : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t → 0 < c.μC P χ t →
      c.Qhat P H r χ t ≤ Crb * ((wordFilt d H hd).E
        (fun γ => c.cZ P χ t γ (c.cSig P χ t γ) ^ r) + c.μC P χ t ^ (r - 2) * c.EIc P hd H (I t χ) χ t))
    (hZ : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t →
      ∀ γ : Word d H, c.cZ P χ t γ (c.cSig P χ t γ) ≤ CMr)
    (hcut : ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → c.oC P χ t → (wordFilt d H hd).prob (fun γ =>
      ¬ AccLe G d c.Sst (c.cList P χ t γ (c.cSig P χ t γ)) c.Scut) ≤ εcut) :
    TypeHyps P ρ c hd ρj term Ccv Ccr Dens Cβ CM C r Pc ((1 / 2 : ℝ) ^ k) N
      (fun t χ => c.Rrem P hd H (I t χ) Crb CMr εcut r χ t) where
  ρ0 := hρj
  dens := hdens
  conv := hA.conv
  crude := hA.crude
  Ds := hA.Ds
  es := hA.es
  Do := hA.Do
  eo := hA.eo
  M := hA.M
  β0 := hA.β0
  βμ := hA.βμ
  cancel := hA.cancel
  exc := c.exc_of P hinj hd hq ρj hlive hW1 hScut hstS hv hMpos hMR hτ0 hk hN
  Rb := rb_of_parts P ρ c hd hinj hHn hLH ρj I hr1 hr2 hCrb hCMr hεcut hτ0 hτ1 hI hRB hZ hcut

end CriticalCounting.Walks.Prop31.Wire9
