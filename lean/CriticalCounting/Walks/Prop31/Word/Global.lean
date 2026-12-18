import CriticalCounting.Walks.Prop31.Word.Reduce

/-!
# Walks Prop 3.1, lane L13: reduction of (eq:one) to (eq:remaining) (B4.2.14)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 816–823):

> Consequently (eq:tel)–(eq:predict) and the bounded conversion back to angles reduce (eq:one) to
> bounding `𝒮 M_t² + 𝒮(M_t^{2−r} H_{pt}) + 𝒮(E_γ Σ_{s<σ} I_s)` (eq:remaining), where the last two
> terms use ordinary indices only. Exceptional words may use the crude bound on the whole change.
> Terms `δ` summed over lengths, indices and word types cost `e^{O(L)} δ`.

Blueprint B4.2.14: (1) non-retained outer prefixes by the crude bound (mass `ε_P`, I11);
(2)–(4) retained prefixes by `type_bound`. The target `A.oneWord` is L6's left side of (eq:one) on
`Lift.sysOf`.

## Main statements
* `TypeHyps`: the hypotheses of `type_bound` for one (retained) outer prefix and word type.
* `oneWord_le`: `oneWord ≤ C_cv Σ_p P(p) Σ_j Σ_χ ρ_j(χ) WB_{p,j}(χ) + Σ_p P(p) Σ_j err_j + C_cr·m·ε_P`.
* `sum_WB_eq`: `Σ_p P(p) Σ_j Σ_χ ρ_j WB = 6(N+1)[c_m²A_p·𝒮(1_{ord} R) + K·𝒮(M²) + (N+1)Σ_p P(p)Σ_j E_j]`.
* **`reduction`** (B4.2.14): `oneWord ≤ Cᴿ·𝒮(1_{ord} R) + Cᴹ·𝒮(M²) + Err` with explicit `Cᴿ, Cᴹ, Err`.
  With L13's B4.2.13 bound `R = C_rb(M^{2−r}H + E_γΣI + ε)` this is (eq:remaining).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- The hypotheses of `type_bound` for one context (one outer prefix, one word type). -/
structure TypeHyps (c : Ctx V d (Supp ρ)) {L : ℕ} (hd : 0 < d) (ρj : Word d L → ℝ)
    (term : Word d L → ℝ) (Ccv Ccr Dens Cβ CM C r Pc ε₁ : ℝ) (N : ℕ)
    (R : ℕ → Word d L → ℝ) : Prop where
  ρ0 : ∀ χ, 0 ≤ ρj χ
  dens : ∀ χ, ρj χ ≤ Dens * ((d : ℝ)⁻¹) ^ L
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
  exc : ∃ EX : Word d L → Prop, (wordFilt d L hd).prob EX ≤ ε₁ ∧
    ∀ χ, ρj χ ≠ 0 → ¬ EX χ → ((range L).filter (fun t => ¬ c.oC P χ t ∧ t < c.TbC P χ)).card ≤ N
  Rb : ∀ χ, ρj χ ≠ 0 → ∀ k₀ ∈ starts L (fun t => c.oC P χ t),
    ∀ t ∈ Ico k₀ (tauR (fun t χ => c.oC P χ t) k₀ χ),
      c.μC P χ t ^ (2 - r) * (wordFilt d L hd).predQ (tauR (fun t χ => c.oC P χ t) k₀)
        (fun t χ => c.βC P χ t) (fun t χ => c.μC P χ t) r t χ ≤ R t χ

/-- The context of the outer prefix `p` and the word type `j`. -/
def ctxOf (c0 : Ctx V d (Supp ρ)) (p : Pref d) (j : Fin m) : Ctx V d (Supp ρ) :=
  { c0 with p := p, σ₀ := σ j }

/-- The integrand of (eq:one) for the prefix `p` and the word `χ` of type `j`. -/
def termOf (c0 : Ctx V d (Supp ρ)) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) : ℝ :=
  nrm2 c0.ρw c0.s (fun a =>
    lift c0.ρw c0.α c0.s c0.sg ((sysOf P Sst ℓ σ q ρ).Y c0.st p (c0.D ∪ wErase P (some (σ j)) χ))
        c0.u a -
      lift c0.ρw c0.α c0.s c0.sg ((sysOf P Sst ℓ σ q ρ).Y c0.st p c0.D) c0.u a)

/-- The per-type error term of `type_bound`. -/
def errT (Ccr Dens Cβ CM η ε₁ : ℝ) (k jc L : ℕ) : ℝ :=
  Ccr * Dens * (L * (((binCount η Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 L + 1) * (1 / 2 : ℝ) ^ k) +
    L * ((crossLevels η CM L + 1) * (2 * (1 / 2 : ℝ) ^ jc)) + ε₁)

lemma sum_supp_eq {X : Type*} [Fintype X] (f g : X → ℝ) :
    ∑ x : {x // f x ≠ 0}, f x * g x = ∑ x, f x * g x := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => f x ≠ 0) (fun x => f x * g x)]
  have : ∑ x : {x // ¬ f x ≠ 0}, f x * g x = 0 :=
    sum_eq_zero fun x _ => by rw [show f x = 0 from not_not.1 x.2, zero_mul]
  rw [this, add_zero]

/-- **B4.2.14 (1)–(4)**: (eq:one) for the concrete system, before expanding `WB`. -/
theorem oneWord_le (hd2 : 2 ≤ d) (c0 : Ctx V d (Supp ρ)) (hρw : c0.ρw = rhoS ρ)
    (Ret : Pref d → Prop) [DecidablePred Ret]
    {Ccv Ccr Dens Cβ CM C η r Pc ε₁ εP : ℝ} {k jc N : ℕ}
    (R : Pref d → (j : Fin m) → ℕ → Word d (ℓ j) → ℝ)
    (hT : ∀ p ∈ prefTree P c0.st, Ret p → ∀ j, TypeHyps P ρ (ctxOf σ ρ c0 p j) (by omega)
      (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Dens Cβ CM C r Pc ε₁ N (R p j))
    (hcrude : ∀ p j χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ Ccr)
    (hR0 : ∀ p j t χ, 0 ≤ R p j t χ) (hε₁ : 0 ≤ ε₁)
    (hnr : ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ Ret p), Hist.mu P c0.st p.1 p.2 ≤ εP)
    (hCcv : 0 ≤ Ccv) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hk : 1 ≤ k) (hCcr : 0 ≤ Ccr) (hDens : 0 ≤ Dens) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      Ccv * ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, ∑ χ, ρ.p j χ *
        (ctxOf σ ρ c0 p j).WB P (by omega) Cβ CM C η r Pc k jc N (fun t => R p j t χ) χ +
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j) +
      Ccr * m * εP := by
  classical
  have hd : 0 < d := by omega
  -- rewrite (eq:one) as a sum over all words
  have hone : (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u =
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        ∑ j, ∑ χ, ρ.p j χ * termOf P Sst σ q ρ c0 p j χ := by
    unfold Sys.oneWord
    refine sum_congr rfl fun p _ => ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_supp_eq (ρ.p j) (termOf P Sst σ q ρ c0 p j)]
    refine sum_congr rfl fun ω _ => ?_
    simp only [sysOf, rhoS, WS, termOf, hρw]
  rw [hone]
  have hmu : ∀ p ∈ prefTree P c0.st, 0 ≤ Hist.mu P c0.st p.1 p.2 :=
    fun p _ => Hist.mu_nonneg P c0.st p.1 p.2
  -- the per-prefix bound
  have hper : ∀ p ∈ prefTree P c0.st, ∑ j, ∑ χ, ρ.p j χ * termOf P Sst σ q ρ c0 p j χ ≤
      (if Ret p then Ccv * ∑ j, ∑ χ, ρ.p j χ *
        (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N (fun t => R p j t χ) χ +
        ∑ j, errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j) else Ccr * m) := by
    intro p hp
    by_cases hRet : Ret p
    · rw [if_pos hRet, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have H := hT p hp hRet j
      obtain ⟨EX, hEX, hexc⟩ := H.exc
      exact (ctxOf σ ρ c0 p j).type_bound P hd2 (ρ.p j) (termOf P Sst σ q ρ c0 p j)
        (k := k) (jc := jc) (η := η) (R p j) EX H.ρ0 H.dens H.conv hCcv H.crude H.Ds H.es H.Do H.eo
        H.M H.β0 H.βμ H.cancel hexc hEX H.Rb (hR0 p j) hC hCβ hη hr1 hr2 hk hCcr hDens
    · rw [if_neg hRet]
      calc ∑ j, ∑ χ, ρ.p j χ * termOf P Sst σ q ρ c0 p j χ ≤ ∑ _j : Fin m, Ccr := by
            refine sum_le_sum fun j _ => ?_
            calc ∑ χ, ρ.p j χ * termOf P Sst σ q ρ c0 p j χ ≤ ∑ χ, ρ.p j χ * Ccr :=
                  sum_le_sum fun χ _ => by
                    by_cases h0 : ρ.p j χ = 0
                    · simp [h0]
                    · exact mul_le_mul_of_nonneg_left (hcrude p j χ h0) (ρ.nonneg j χ)
              _ = Ccr := by rw [← sum_mul, ρ.sum_one, one_mul]
        _ = Ccr * m := by simp [mul_comm]
  have hA0 : ∀ p, 0 ≤ Ccv * ∑ j, ∑ χ, ρ.p j χ *
      (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N (fun t => R p j t χ) χ := fun p =>
    mul_nonneg hCcv (sum_nonneg fun j _ => sum_nonneg fun χ _ => mul_nonneg (ρ.nonneg j χ)
      ((ctxOf σ ρ c0 p j).WB_nonneg P hd χ (fun t => hR0 p j t χ) hη.le))
  have herr0 : ∀ L, 0 ≤ errT Ccr Dens Cβ CM η ε₁ k jc L := fun L => by
    unfold errT; positivity
  have hB0 : 0 ≤ ∑ j, errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j) := sum_nonneg fun j _ => herr0 _
  set A : Pref d → ℝ := fun p => Ccv * ∑ j, ∑ χ, ρ.p j χ *
      (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N (fun t => R p j t χ) χ with hAdef
  set B := ∑ j, errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j)
  calc ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        ∑ j, ∑ χ, ρ.p j χ * termOf P Sst σ q ρ c0 p j χ
      ≤ ∑ p ∈ prefTree P c0.st, (Hist.mu P c0.st p.1 p.2 * (A p + B) +
          (if Ret p then 0 else Hist.mu P c0.st p.1 p.2 * (Ccr * m))) := by
        refine sum_le_sum fun p hp => (mul_le_mul_of_nonneg_left (hper p hp) (hmu p hp)).trans ?_
        by_cases hRet : Ret p
        · simp only [hRet, if_true, add_zero]; exact le_rfl
        · simp only [hRet, if_false]
          have := mul_nonneg (hmu p hp) (add_nonneg (hA0 p) hB0)
          linarith
    _ = Ccv * ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, ∑ χ, ρ.p j χ *
          (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N (fun t => R p j t χ) χ +
        ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * B +
        Ccr * m * ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ Ret p), Hist.mu P c0.st p.1 p.2 := by
        rw [sum_add_distrib, sum_ite, sum_const_zero, zero_add, mul_sum, mul_sum]
        simp only [mul_add, sum_add_distrib, hAdef]
        congr 1
        · congr 1
          exact sum_congr rfl fun p _ => by ring
        · exact sum_congr rfl fun p _ => by ring
    _ ≤ _ := by
        gcongr

/-- The `δ`-type constant of `WB` for words of length `L`. -/
def errW (Pc C η : ℝ) (jc : ℕ) (L : ℕ) : ℝ :=
  ((d : ℝ) * Pc) ^ 2 * (2 * (L : ℝ) ^ 2 * η ^ 2) + 18 * cXi d C ^ 2 * jc ^ 2 * η

/-- The coefficient of `𝒮(1_{ord} R)`. -/
def coefR (Cβ CM η Pc : ℝ) (k : ℕ) : ℝ :=
  ((d : ℝ) * Pc) ^ 2 * (384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2)

/-- The coefficient of `𝒮 M²`. -/
def coefM (C : ℝ) (jc : ℕ) : ℝ :=
  (1 + d) ^ 2 * C ^ 2 + 18 * cXi d C ^ 2 * jc ^ 2 + 4 * kappa d ^ 2 * C ^ 2

lemma lin3 {X : Type*} (s : Finset X) (w : X → ℝ) (c a K M : ℝ) (f g e : X → ℝ) :
    ∑ x ∈ s, w x * (c * (a * f x + K * g x + M * e x)) =
      c * (a * ∑ x ∈ s, w x * f x + K * ∑ x ∈ s, w x * g x + M * ∑ x ∈ s, w x * e x) := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma lin3' {X : Type*} (s : Finset X) (c a K M : ℝ) (f g e : X → ℝ) :
    ∑ x ∈ s, c * (a * f x + K * g x + M * e x) =
      c * (a * ∑ x ∈ s, f x + K * ∑ x ∈ s, g x + M * ∑ x ∈ s, e x) := by
  simp only [mul_sum, ← sum_add_distrib]

/-- Expanding `WB` into the `𝒮` sums of (eq:remaining). -/
theorem sum_WB_eq (hd : 0 < d) (c0 : Ctx V d (Supp ρ)) {Cβ CM C η r Pc : ℝ} {k jc N : ℕ}
    (R : Pref d → (j : Fin m) → ℕ → Word d (ℓ j) → ℝ) :
    ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j, ∑ χ, ρ.p j χ *
        (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N (fun t => R p j t χ) χ =
      6 * (N + 1) * (coefR (d := d) Cβ CM η Pc k * sumS P c0.st ρ (fun p j χ t =>
          if (ctxOf σ ρ c0 p j).oC P χ t then R p j t χ else 0) +
        coefM (d := d) C jc * sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) +
        (N + 1) * ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
          ∑ j, errW (d := d) Pc C η jc (ℓ j)) := by
  classical
  have hj : ∀ p j, ∑ χ, ρ.p j χ * (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N
      (fun t => R p j t χ) χ =
      6 * (N + 1) * (coefR (d := d) Cβ CM η Pc k * ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j),
          (if (ctxOf σ ρ c0 p j).oC P χ t then R p j t χ else 0) +
        coefM (d := d) C jc * ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j), (ctxOf σ ρ c0 p j).μC P χ t ^ 2 +
        (N + 1) * errW (d := d) Pc C η jc (ℓ j)) := by
    intro p j
    have h1 : ∑ χ, ρ.p j χ * errW (d := d) Pc C η jc (ℓ j) = errW (d := d) Pc C η jc (ℓ j) := by
      rw [← sum_mul, ρ.sum_one, one_mul]
    rw [← h1, ← lin3]
    refine sum_congr rfl fun χ _ => ?_
    simp only [Ctx.WB, sum_filter, coefR, coefM, errW]
  have hp : ∀ p, ∑ j, ∑ χ, ρ.p j χ * (ctxOf σ ρ c0 p j).WB P hd Cβ CM C η r Pc k jc N
      (fun t => R p j t χ) χ =
      6 * (N + 1) * (coefR (d := d) Cβ CM η Pc k * ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j),
          (if (ctxOf σ ρ c0 p j).oC P χ t then R p j t χ else 0) +
        coefM (d := d) C jc * ∑ j, ∑ χ, ρ.p j χ * ∑ t ∈ range (ℓ j),
          (ctxOf σ ρ c0 p j).μC P χ t ^ 2 +
        (N + 1) * ∑ j, errW (d := d) Pc C η jc (ℓ j)) := by
    intro p
    simp only [hj]
    exact lin3' _ _ _ _ _ _ _ _
  simp only [hp, sumS]
  exact lin3 _ _ _ _ _ _ _ _ _

/-- **B4.2.14 (reduction of (eq:one))**: under `TypeHyps` for every retained outer prefix and word
type (row functional `R` from B4.2.13), the crude bound and the non-retained mass `ε_P`,
`oneWord ≤ Cᴿ·𝒮(1_{ord} R) + Cᴹ·𝒮(M²) + Err` with
`Cᴿ = 6(N+1)C_cv·coefR`, `Cᴹ = 6(N+1)C_cv·coefM`,
`Err = Σ_p P(p) Σ_j (6(N+1)²C_cv·errW(ℓ_j) + errT(ℓ_j)) + C_cr·m·ε_P`. -/
theorem reduction (hd2 : 2 ≤ d) (c0 : Ctx V d (Supp ρ)) (hρw : c0.ρw = rhoS ρ)
    (Ret : Pref d → Prop) [DecidablePred Ret]
    {Ccv Ccr Dens Cβ CM C η r Pc ε₁ εP : ℝ} {k jc N : ℕ}
    (R : Pref d → (j : Fin m) → ℕ → Word d (ℓ j) → ℝ)
    (hT : ∀ p ∈ prefTree P c0.st, Ret p → ∀ j, TypeHyps P ρ (ctxOf σ ρ c0 p j) (by omega)
      (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr Dens Cβ CM C r Pc ε₁ N (R p j))
    (hcrude : ∀ p j χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ Ccr)
    (hR0 : ∀ p j t χ, 0 ≤ R p j t χ) (hε₁ : 0 ≤ ε₁)
    (hnr : ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ Ret p), Hist.mu P c0.st p.1 p.2 ≤ εP)
    (hCcv : 0 ≤ Ccv) (hC : 0 < C) (hCβ : 0 < Cβ) (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hk : 1 ≤ k) (hCcr : 0 ≤ Ccr) (hDens : 0 ≤ Dens) :
    (sysOf P Sst ℓ σ q ρ).oneWord c0.α c0.s c0.sg c0.st c0.D c0.u ≤
      6 * (N + 1) * Ccv * coefR (d := d) Cβ CM η Pc k * sumS P c0.st ρ (fun p j χ t =>
          if (ctxOf σ ρ c0 p j).oC P χ t then R p j t χ else 0) +
      6 * (N + 1) * Ccv * coefM (d := d) C jc *
          sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) +
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * ∑ j,
          (6 * (N + 1) * (N + 1) * Ccv * errW (d := d) Pc C η jc (ℓ j) +
            errT Ccr Dens Cβ CM η ε₁ k jc (ℓ j)) + Ccr * m * εP) := by
  have h := oneWord_le P Sst σ q ρ hd2 c0 hρw Ret R hT hcrude hR0 hε₁ hnr hCcv hC hCβ hη hr1 hr2
    hk hCcr hDens (jc := jc) (Pc := Pc)
  rw [sum_WB_eq P σ ρ (by omega) c0 R] at h
  refine h.trans (le_of_eq ?_)
  simp only [mul_add, sum_add_distrib, mul_sum]
  ring_nf

end CriticalCounting.Walks.Prop31.Word
