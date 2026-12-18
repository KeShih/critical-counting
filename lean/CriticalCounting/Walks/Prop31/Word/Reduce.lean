import CriticalCounting.Walks.Prop31.Word.Concrete

/-!
# Walks Prop 3.1, lane L13: one outer prefix and one word type (B4.2.11, B4.2.14 (2)–(4))

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 816–823):

> Consequently (eq:tel)–(eq:predict) and the bounded conversion back to angles reduce (eq:one) to
> bounding `𝒮 M_t² + 𝒮(M_t^{2−r} H_{pt}) + 𝒮(E_γ Σ_{s<σ} I_s)` (eq:remaining), where the last two
> terms use ordinary indices only. Exceptional words may use the crude bound on the whole change.

Blueprint B4.2.14 steps (2)–(4) for one retained outer prefix `p` and one word type with law `ρ_j`:
retained words off the raw-exceptional events (prediction, crossing, too many exceptional
departures) are bounded by B4.2.11 (`word_good_bound` + (eq:tel) `sum_depV_eq` + the conversion
hypothesis); the exceptional words by the crude bound, paying the density `e^{2L²}` only on raw
events (`density_transfer`).

## Main statement
`type_bound`: `Σ_χ ρ_j(χ)·term(χ) ≤ C_cv·Σ_χ ρ_j(χ)·WB(χ) + C_cr·Dens·(bad raw mass + ε₁)`, where
`WB(χ) = 6(N+1)[c_m²A_p Σ_{t ord} R_t(χ) + K Σ_t M_t(χ)² + (N+1)(c_m²B_p + A_cη)]`.

## Hypotheses (B4 §7 interfaces and row facts; owners in STATUS.md)
* `hconv` (I8, conversion back to angles): `term ≤ C_cv ‖Λ̃u‖²` on the support.
* `hcrude` (I3 crude bound): `term ≤ C_cr` on the support.
* `hdens` (O4(ii)): `ρ_j ≤ Dens·d^{−ℓ}`.
* node bounds (B4.0.2/B4.2.1/B4.2.4): `‖d̃u‖ ≤ C M` (all departures of supported words, and ordinary
  departures of raw words), `M ≤ C_M`, `b' ≥ 0`, `b' ≤ C_β M`, (eq:cancel) `‖(d̃_t + d̃_{t,i})u‖ ≤ P_c b'`
  at ordinary departures.
* `hexc` (B4.2.8 counts): outside a raw event `EX` of mass `≤ ε₁`, a supported word has at most `N`
  exceptional departures before its first (b)-time.
* `hR` (B4.2.13): `M_t^{2−r} Q_t ≤ R_t` on the runs of supported words.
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

variable (c : Ctx V d Ω) (P : PortNumbering G d) {ℓ : ℕ}

lemma μC_nonneg (χ : Word d ℓ) (t : ℕ) : 0 ≤ c.μC P χ t :=
  (Real.sqrt_nonneg _).trans (le_max_left _ _)

/-- The word bound of B4.2.11 with its explicit constants. -/
def WB (_hd : 0 < d) (Cβ CM C η _r Pc : ℝ) (k jc N : ℕ) (R : ℕ → ℝ) (χ : Word d ℓ) : ℝ :=
  6 * (N + 1) * (((d : ℝ) * Pc) ^ 2 * (384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2) *
      ∑ t ∈ (range ℓ).filter (fun t => c.oC P χ t), R t +
    ((1 + d) ^ 2 * C ^ 2 + 18 * cXi d C ^ 2 * jc ^ 2 + 4 * kappa d ^ 2 * C ^ 2) *
      ∑ t ∈ range ℓ, c.μC P χ t ^ 2 +
    (N + 1) * (((d : ℝ) * Pc) ^ 2 * (2 * (ℓ : ℝ) ^ 2 * η ^ 2) + 18 * cXi d C ^ 2 * jc ^ 2 * η))

lemma WB_nonneg (hd : 0 < d) {Cβ CM C η r Pc : ℝ} {k jc N : ℕ} {R : ℕ → ℝ} (χ : Word d ℓ)
    (hR : ∀ t, 0 ≤ R t) (hη : 0 ≤ η) : 0 ≤ c.WB P hd Cβ CM C η r Pc k jc N R χ := by
  unfold WB
  have h1 : 0 ≤ ∑ t ∈ (range ℓ).filter (fun t => c.oC P χ t), R t := sum_nonneg fun t _ => hR t
  have h2 : 0 ≤ ∑ t ∈ range ℓ, c.μC P χ t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  positivity

/-- The raw-exceptional event of one word type: prediction or crossing fails for some start. -/
def badPC (hd : 0 < d) (Cβ CM C η r : ℝ) (k jc : ℕ) (χ : Word d ℓ) : Prop :=
  predBad hd (fun t χ => c.oC P χ t) (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) Cβ CM η r k χ ∨
    crossBad hd (fun t χ => c.oC P χ t) (fun t χ => c.μC P χ t) (fun t χ => c.DvC P χ t) (fun t χ => c.evC P χ t) C η jc χ

/-- **B4.2.11 + B4.2.14 (2)–(4) for one outer prefix and one word type.** -/
theorem type_bound (hd2 : 2 ≤ d) (ρj : Word d ℓ → ℝ) (term : Word d ℓ → ℝ)
    {Ccv Ccr Dens Cβ CM C η r Pc ε₁ : ℝ} {k jc N : ℕ} (R : ℕ → Word d ℓ → ℝ)
    (EX : Word d ℓ → Prop)
    (hρ0 : ∀ χ, 0 ≤ ρj χ)
    (hdens : ∀ χ, ρj χ ≤ Dens * ((d : ℝ)⁻¹) ^ ℓ)
    (hconv : ∀ χ, ρj χ ≠ 0 → term χ ≤
      Ccv * ‖toE c.ρw c.s (lift c.ρw c.α c.s c.sg (LamF P c.st c.p c.D c.Dw c.σ₀ χ) c.u)‖ ^ 2)
    (hCcv : 0 ≤ Ccv) (hcrude : ∀ χ, ρj χ ≠ 0 → term χ ≤ Ccr)
    (hDs : ∀ χ, ρj χ ≠ 0 → ∀ t, t < ℓ → ‖c.DvC P χ t‖ ≤ C * c.μC P χ t)
    (hes : ∀ χ, ρj χ ≠ 0 → ∀ t i, t < ℓ → ‖c.evC P χ t i‖ ≤ C * c.μC P χ t)
    (hDo : ∀ (χ : Word d ℓ) t, t < ℓ → c.oC P χ t → ‖c.DvC P χ t‖ ≤ C * c.μC P χ t)
    (heo : ∀ (χ : Word d ℓ) t i, t < ℓ → c.oC P χ t → ‖c.evC P χ t i‖ ≤ C * c.μC P χ t)
    (hM : ∀ (χ : Word d ℓ) t, t < ℓ → c.oC P χ t → c.μC P χ t ≤ CM)
    (hβ0 : ∀ (χ : Word d ℓ) t, t < ℓ → c.oC P χ t → 0 ≤ c.βC P χ t)
    (hβμ : ∀ (χ : Word d ℓ) t, t < ℓ → c.oC P χ t → c.βC P χ t ≤ Cβ * c.μC P χ t)
    (hcancel : ∀ (χ : Word d ℓ) t i, t < ℓ → c.oC P χ t → ‖c.DvC P χ t + c.evC P χ t i‖ ≤ Pc * c.βC P χ t)
    (hexc : ∀ χ, ρj χ ≠ 0 → ¬ EX χ →
      ((range ℓ).filter (fun t => ¬ c.oC P χ t ∧ t < c.TbC P χ)).card ≤ N)
    (hEX : (wordFilt d ℓ (by omega)).prob EX ≤ ε₁)
    (hR : ∀ χ, ρj χ ≠ 0 → ∀ k₀ ∈ starts ℓ (fun t => c.oC P χ t), ∀ t ∈ Ico k₀ (tauR (fun t χ => c.oC P χ t) k₀ χ),
      c.μC P χ t ^ (2 - r) * (wordFilt d ℓ (by omega)).predQ (tauR (fun t χ => c.oC P χ t) k₀)
        (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) r t χ ≤ R t χ)
    (hR0 : ∀ t χ, 0 ≤ R t χ) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hk : 1 ≤ k)
    (hCcr : 0 ≤ Ccr) (hDens : 0 ≤ Dens) :
    ∑ χ, ρj χ * term χ ≤
      Ccv * ∑ χ, ρj χ * c.WB P (by omega) Cβ CM C η r Pc k jc N (fun t => R t χ) χ +
      Ccr * Dens * (ℓ * (((binCount η Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 ℓ + 1) * (1 / 2 : ℝ) ^ k) +
        ℓ * ((crossLevels η CM ℓ + 1) * (2 * (1 / 2 : ℝ) ^ jc)) + ε₁) := by
  classical
  have hd : 0 < d := by omega
  set F := wordFilt d ℓ hd
  set bad : Word d ℓ → Prop := fun χ => c.badPC P hd Cβ CM C η r k jc χ ∨ EX χ
  -- the good words
  have hgood : ∀ χ, ρj χ ≠ 0 → ¬ bad χ →
      term χ ≤ Ccv * c.WB P hd Cβ CM C η r Pc k jc N (fun t => R t χ) χ := by
    intro χ hχ hb
    refine (hconv χ hχ).trans (mul_le_mul_of_nonneg_left ?_ hCcv)
    rw [← c.sum_depV_eq P hd2 χ]
    have hmean : ∀ t, t < ℓ → c.oC P χ t →
        ‖meanV (c.DvC P χ) (c.evC P χ) t‖ ≤ (d * Pc) * c.βC P χ t := by
      intro t ht ho
      refine (norm_slot_mean_le hd _ _).trans ?_
      calc ∑ i : Fin d, ‖c.evC P χ t i + c.DvC P χ t‖ ≤ ∑ _i : Fin d, Pc * c.βC P χ t :=
            sum_le_sum fun i _ => by rw [add_comm]; exact hcancel χ t i ht ho
        _ = d * Pc * c.βC P χ t := by simp [mul_assoc]
    exact word_good_bound hd (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) (fun t χ => c.DvC P χ t) (fun t χ => c.evC P χ t)
      (o := fun t χ => c.oC P χ t) (fun t => R t χ) χ (fun h => hb (Or.inl h))
      (fun t ht => c.tele_C P hd χ t ht) (fun t => c.μC_nonneg P χ t) hC.le hη.le hmean
      (hDs χ hχ) (hes χ hχ) (hR χ hχ) (c.TbC P χ) (fun t h1 h2 => c.hTb_C P hd χ t h1 h2)
      (hexc χ hχ fun h => hb (Or.inr h))
  -- split the sum
  have hsplit : ∀ χ, ρj χ * term χ ≤ ρj χ * (Ccv * c.WB P hd Cβ CM C η r Pc k jc N
      (fun t => R t χ) χ) + (if bad χ then ρj χ else 0) * Ccr := by
    intro χ
    by_cases hχ : ρj χ = 0
    · simp only [hχ, zero_mul, ite_self, add_zero]; exact le_rfl
    by_cases hb : bad χ
    · simp only [hb, if_true]
      have h1 : ρj χ * term χ ≤ ρj χ * Ccr := mul_le_mul_of_nonneg_left (hcrude χ hχ) (hρ0 χ)
      have h2 : 0 ≤ ρj χ * (Ccv * c.WB P hd Cβ CM C η r Pc k jc N (fun t => R t χ) χ) :=
        mul_nonneg (hρ0 χ) (mul_nonneg hCcv (c.WB_nonneg P hd χ (fun t => hR0 t χ) hη.le))
      linarith
    · simp only [hb, if_false, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hgood χ hχ hb) (hρ0 χ)
  have hbadmass : ∑ χ, (if bad χ then ρj χ else 0) ≤
      Dens * (ℓ * (((binCount η Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 ℓ + 1) * (1 / 2 : ℝ) ^ k) +
        ℓ * ((crossLevels η CM ℓ + 1) * (2 * (1 / 2 : ℝ) ^ jc)) + ε₁) := by
    have hdt := density_transfer hd ρj hdens bad
    refine (le_of_eq (sum_congr rfl fun χ _ => ?_)).trans (hdt.trans (mul_le_mul_of_nonneg_left ?_ hDens))
    · by_cases h : bad χ <;> simp [h]
    refine (prob_or_le hd).trans (add_le_add ?_ hEX)
    exact bad_prob_le hd (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) (fun t χ => c.DvC P χ t) (fun t χ => c.evC P χ t) (o := fun t χ => c.oC P χ t)
      (fun t => c.meas_oC P hd t) (fun t => c.meas_βC P hd t) (fun t => c.meas_μC P hd t)
      (fun t => c.meas_DvC P hd t) (fun t => c.meas_evC P hd t)
      (fun t χ ht ho => hβ0 χ t ht ho) (fun t χ => c.μC_nonneg P χ t)
      (fun t χ ht ho => hβμ χ t ht ho) (fun t χ ht ho => hM χ t ht ho) hCβ hC
      (fun t χ ht ho => hDo χ t ht ho) (fun t χ i ht ho => heo χ t i ht ho) hη hr1 hr2 hk jc
  calc ∑ χ, ρj χ * term χ ≤ ∑ χ, (ρj χ * (Ccv * c.WB P hd Cβ CM C η r Pc k jc N
        (fun t => R t χ) χ) + (if bad χ then ρj χ else 0) * Ccr) := sum_le_sum fun χ _ => hsplit χ
    _ = Ccv * ∑ χ, ρj χ * c.WB P hd Cβ CM C η r Pc k jc N (fun t => R t χ) χ +
        Ccr * ∑ χ, (if bad χ then ρj χ else 0) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1
        · exact sum_congr rfl fun χ _ => by ring
        · exact sum_congr rfl fun χ _ => by ring
    _ ≤ _ := by
        rw [mul_assoc Ccr Dens]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbadmass hCcr)

end Ctx

end CriticalCounting.Walks.Prop31.Word
