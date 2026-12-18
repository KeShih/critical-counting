import CriticalCounting.Walks.Prop31.Final.NuJ
import CriticalCounting.Walks.Prop31.Final.Count
import CriticalCounting.Walks.Prop31.Wire9.OneWord

/-!
# Walks Prop 3.1, lane L18 (Final): the explicit third term is polynomial

Paper (§9.3, B4.3.4, B4.3.6): "the initial term and the permanent term cost `⪯ 1` [...] the same
applies to the varying term [...] the two return terms". Lane L17's `thirdRHS` (lane L14's
`third_term_le`) is bounded here by its main part
`M ν S (R₀+1) K ℓ (V_b + S) + 24 M L⁴ (R₀+1) S + 2 M S (R₀+1) K ℓ · N_J`
(`K ℓ = K_bub ℓ(n)`, `N_J ≥ Σ_{z∈S_*} ν_z G(x,z)`) plus explicit small terms carrying `ε₀`,
`e^{-L⁴}` or `E_b`.

## Main statements
* `Kle_le_sqrt`, `sbW_le_mn`, `sum_rho_card_Tt_le`, `contSum_one_le`.
* **`thirdRHS_le`**.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j)))

include P in
lemma Kle_le_sqrt (hd : 2 ≤ d) (R : ℕ) (y z : V) :
    Kle (Geom.onSet G Sst) d R y z ≤ √(bubbleConst d * Geom.ell (Fintype.card V)) :=
  (shortG_le_green (G := G) (d := d) Sst R y z).trans (gr_le_sqrt hd P Sst y z)

/-- `s̄(z) ≤ Σ_j ℓ_j` (every pivot list has at most `ℓ_j` entries). -/
lemma sbW_le_sum (z : V) : sbW P σ ρ z ≤ ∑ j, (ℓ j : ℝ) := by
  unfold sbW Aχ
  refine sum_le_sum fun j _ => ?_
  calc ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z
      ≤ ∑ χ : Word d (ℓ j), ρ.p j χ * (ℓ j : ℝ) := by
        refine sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
        calc ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z ≤ ∑ _t ∈ range (ℓ j), (1 : ℝ) :=
              sum_le_sum fun t _ => by
                unfold nbO
                rcases wPiv P (σ j) χ t with _ | y
                · norm_num
                · simp only [indS]; split_ifs <;> norm_num
          _ = ℓ j := by simp
    _ = ℓ j := by rw [← sum_mul, ρ.sum_one, one_mul]

lemma sum_rho_card_Tt_le (D : Finset V) :
    ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ((Tt P Sst σ ρ D j χ).card : ℝ) ≤ ∑ j, (ℓ j : ℝ) := by
  refine sum_le_sum fun j _ => ?_
  calc ∑ χ : Word d (ℓ j), ρ.p j χ * ((Tt P Sst σ ρ D j χ).card : ℝ)
      ≤ ∑ χ : Word d (ℓ j), ρ.p j χ * (ℓ j : ℝ) := by
        refine sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
        have := card_le_card (Tt_subset P Sst σ ρ D j χ)
        rw [card_range] at this
        exact_mod_cast this
    _ = ℓ j := by rw [← sum_mul, ρ.sum_one, one_mul]

lemma contSum_one_le (hd : 0 < d) (D : Finset V) (N : ℕ) :
    contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ D) (cstF P Sst σ D) N (fun _ _ _ _ _ => 1) ≤
      (∑ j, (ℓ j : ℝ)) * N := by
  unfold contSum
  rw [sum_mul]
  refine (sum_le_sum fun j _ => ?_).trans (le_of_eq (sum_congr rfl fun j _ => rfl))
  calc ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ Tt P Sst σ ρ D j χ, ∑ s ∈ range N, ∑ γ : Word d s,
        Hist.mu P (cstF P Sst σ D j χ t) s γ * 1
      ≤ ∑ χ : Word d (ℓ j), ρ.p j χ * (((Tt P Sst σ ρ D j χ).card : ℝ) * N) := by
        refine sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
        calc ∑ t ∈ Tt P Sst σ ρ D j χ, ∑ s ∈ range N, ∑ γ : Word d s,
              Hist.mu P (cstF P Sst σ D j χ t) s γ * 1
            ≤ ∑ _t ∈ Tt P Sst σ ρ D j χ, ∑ _s ∈ range N, (1 : ℝ) :=
              sum_le_sum fun t _ => sum_le_sum fun s _ => by
                simp only [mul_one]; exact Hist.sum_mu_le_one P _ hd s
          _ = ((Tt P Sst σ ρ D j χ).card : ℝ) * N := by simp
    _ ≤ ∑ χ : Word d (ℓ j), ρ.p j χ * ((ℓ j : ℝ) * N) := by
        refine sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have := card_le_card (Tt_subset P Sst σ ρ D j χ)
        rw [card_range] at this
        exact_mod_cast this
    _ = (ℓ j : ℝ) * N := by rw [← sum_mul, ρ.sum_one, one_mul]

/-- **The explicit third term is its main part plus small terms.** -/
theorem thirdRHS_le (hd : 2 ≤ d) (c0 : Ctx V d (Supp ρ)) {x : V}
    {M nu S ε₀ L Eb Vb NJ NJ' Kmx : ℝ} (hM : 0 ≤ M) (hnu : 0 ≤ nu) (hS : 0 ≤ S) (hε : 0 ≤ ε₀)
    (R₀ H : ℕ) (nuJ : V → ℝ) (hnuJ : ∀ z, 0 ≤ nuJ z)
    (hD : ∑ z ∈ c0.D, green (Geom.onSet G Sst) d x z ≤ Vb)
    (hsb : ∑ z, green (Geom.onSet G Sst) d x z * sbW P σ ρ z ≤ S)
    (hJ1 : ∑ z ∈ Sst, nuJ z * green (Geom.onSet G Sst) d x z ≤ NJ)
    (hJ2 : ∑ z ∈ Sst, nuJ z ≤ NJ')
    (hKmx : √(bubbleConst d * Geom.ell (Fintype.card V)) ≤ Kmx) :
    thirdRHS P Sst σ ρ c0 x M nu S ε₀ 1 L Eb R₀ (R₀ + 1) H Sst nuJ (sbW P σ ρ) ≤
      M * nu * S * ((R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V)) * (Vb + S)) +
      M * (3 * ((1 + 7) * L ^ 4 * (R₀ + 1 : ℕ)) * S) +
      2 * (M * S * ((R₀ + 1) * (bubbleConst d * Geom.ell (Fintype.card V)) * NJ)) +
      (M * nu * S * ε₀ * (Fintype.card V * Fintype.card V * Kmx +
          Fintype.card V * Fintype.card V * Kmx * ∑ j, (ℓ j : ℝ)) +
        M * (12 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(1 * L ^ 4)) * ∑ j, (ℓ j : ℝ)) +
        |Eb| * ((∑ j, (ℓ j : ℝ)) * H) +
        2 * (M * S * (ε₀ * Fintype.card V * Kmx * NJ'))) := by
  set n := Fintype.card V
  set Kb := bubbleConst d * Geom.ell n
  have hKb : 0 ≤ Kb := mul_nonneg (Geom.bubbleConst_pos d).le (Geom.ell_pos _).le
  have hKmx0 : 0 ≤ Kmx := (Real.sqrt_nonneg _).trans hKmx
  have hKle : ∀ y z, Kle (Geom.onSet G Sst) d R₀ y z ≤ Kmx := fun y z =>
    (Kle_le_sqrt P Sst hd R₀ y z).trans hKmx
  have hKle0 : ∀ y z, 0 ≤ Kle (Geom.onSet G Sst) d R₀ y z := fun y z => Kle_nonneg _ _ _ _
  have hSl : 0 ≤ ∑ j, (ℓ j : ℝ) := sum_nonneg fun j _ => Nat.cast_nonneg _
  have hsb0 : ∀ z, 0 ≤ sbW P σ ρ z := fun z => sum_nonneg fun j _ => sum_nonneg fun χ _ =>
    mul_nonneg (ρ.nonneg j χ) (Aχ_nonneg P σ j χ z)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the four pieces
  have hD1 : ∑ y, ∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ y z ≤ n * n * Kmx := by
    calc ∑ y, ∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ y z ≤ ∑ _y : V, ∑ _z : V, Kmx :=
          sum_le_sum fun y _ => (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun z _ _ => hKle0 y z).trans (sum_le_sum fun z _ => hKle y z)
      _ = n * n * Kmx := by simp [n, mul_assoc]
  have hD2 : ∑ y, ∑ z, Kle (Geom.onSet G Sst) d R₀ y z * sbW P σ ρ z ≤
      n * n * Kmx * ∑ j, (ℓ j : ℝ) := by
    calc ∑ y, ∑ z, Kle (Geom.onSet G Sst) d R₀ y z * sbW P σ ρ z
        ≤ ∑ _y : V, ∑ _z : V, Kmx * ∑ j, (ℓ j : ℝ) :=
          sum_le_sum fun y _ => sum_le_sum fun z _ =>
            mul_le_mul (hKle y z) (sbW_le_sum P σ ρ z) (hsb0 z) hKmx0
      _ = n * n * Kmx * ∑ j, (ℓ j : ℝ) := by simp [n, mul_assoc]
  have hD3 : ∑ z ∈ Sst, nuJ z * ((R₀ + 1) * Kb * green (Geom.onSet G Sst) d x z +
      ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z) ≤ (R₀ + 1) * Kb * NJ + ε₀ * n * Kmx * NJ' := by
    have e : ∑ z ∈ Sst, nuJ z * ((R₀ + 1) * Kb * green (Geom.onSet G Sst) d x z +
        ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z) =
        (R₀ + 1) * Kb * ∑ z ∈ Sst, nuJ z * green (Geom.onSet G Sst) d x z +
          ε₀ * ∑ z ∈ Sst, nuJ z * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => by ring
    rw [e]
    have hK2 : ∑ z ∈ Sst, nuJ z * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z ≤ n * Kmx * NJ' := by
      calc ∑ z ∈ Sst, nuJ z * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z
          ≤ ∑ z ∈ Sst, nuJ z * (n * Kmx) := by
            refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hnuJ z)
            calc ∑ y, Kle (Geom.onSet G Sst) d R₀ y z ≤ ∑ _y : V, Kmx :=
                  sum_le_sum fun y _ => hKle y z
              _ = n * Kmx := by simp [n]
        _ = (n * Kmx) * ∑ z ∈ Sst, nuJ z := by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
        _ ≤ (n * Kmx) * NJ' := mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hn0 hKmx0)
        _ = n * Kmx * NJ' := by ring
    have hR0 : (0 : ℝ) ≤ (R₀ + 1) * Kb := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1 hR0, mul_le_mul_of_nonneg_left hK2 hε]
  have hT : ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ((Tt P Sst σ ρ c0.D j χ).card : ℝ) ≤
      ∑ j, (ℓ j : ℝ) := sum_rho_card_Tt_le P Sst σ ρ c0.D
  have hC1 := contSum_one_le P Sst σ ρ (by omega) c0.D H
  have hC0 : 0 ≤ contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ c0.D) (cstF P Sst σ c0.D) H
      (fun _ _ _ _ _ => 1) := by
    unfold contSum
    exact sum_nonneg fun j _ => sum_nonneg fun χ _ => mul_nonneg (ρ.nonneg j χ) <|
      sum_nonneg fun t _ => sum_nonneg fun s _ => sum_nonneg fun γ _ =>
        mul_nonneg (Hist.mu_nonneg _ _ _ _) zero_le_one
  have hEb : Eb * contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ c0.D) (cstF P Sst σ c0.D) H
      (fun _ _ _ _ _ => 1) ≤ |Eb| * ((∑ j, (ℓ j : ℝ)) * H) :=
    (mul_le_mul_of_nonneg_right (le_abs_self Eb) hC0).trans
      (mul_le_mul_of_nonneg_left hC1 (abs_nonneg _))
  have hMS : 0 ≤ M * nu * S := by positivity
  have hMS2 : 0 ≤ M * S := by positivity
  have hR0' : (0 : ℝ) ≤ (R₀ + 1) * Kb := by positivity
  have h1 : M * nu * S * ((R₀ + 1) * (bubbleConst d * Geom.ell n) *
      ∑ z ∈ c0.D, green (Geom.onSet G Sst) d x z +
      ε₀ * ∑ y, ∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ y z) ≤
      M * nu * S * ((R₀ + 1) * Kb * Vb + ε₀ * (n * n * Kmx)) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hD hR0')
      (mul_le_mul_of_nonneg_left hD1 hε)) hMS
  have h2 : M * nu * S * ((R₀ + 1) * (bubbleConst d * Geom.ell n) *
      ∑ z, green (Geom.onSet G Sst) d x z * sbW P σ ρ z +
      ε₀ * ∑ y, ∑ z, Kle (Geom.onSet G Sst) d R₀ y z * sbW P σ ρ z) ≤
      M * nu * S * ((R₀ + 1) * Kb * S + ε₀ * (n * n * Kmx * ∑ j, (ℓ j : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsb hR0')
      (mul_le_mul_of_nonneg_left hD2 hε)) hMS
  have h3 : M * (12 * (n : ℝ) ^ 2 * Real.exp (-(1 * L ^ 4)) *
      ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ((Tt P Sst σ ρ c0.D j χ).card : ℝ)) ≤
      M * (12 * (n : ℝ) ^ 2 * Real.exp (-(1 * L ^ 4)) * ∑ j, (ℓ j : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by positivity)) hM
  have h4 : 2 * (M * S * ∑ z ∈ Sst, nuJ z * ((R₀ + 1) * (bubbleConst d * Geom.ell n) *
      green (Geom.onSet G Sst) d x z + ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z)) ≤
      2 * (M * S * ((R₀ + 1) * Kb * NJ + ε₀ * n * Kmx * NJ')) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD3 hMS2) (by norm_num)
  unfold thirdRHS
  have e3 : M * (3 * ((1 + 7) * L ^ 4 * ((R₀ + 1 : ℕ) : ℝ)) * S +
      12 * (n : ℝ) ^ 2 * Real.exp (-(1 * L ^ 4)) *
        ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ((Tt P Sst σ ρ c0.D j χ).card : ℝ)) =
      M * (3 * ((1 + 7) * L ^ 4 * ((R₀ + 1 : ℕ) : ℝ)) * S) +
      M * (12 * (n : ℝ) ^ 2 * Real.exp (-(1 * L ^ 4)) *
        ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ((Tt P Sst σ ρ c0.D j χ).card : ℝ)) := by ring
  rw [e3]
  linarith [h1, h2, h3, h4, hEb]

end CriticalCounting.Walks.Prop31.Final
