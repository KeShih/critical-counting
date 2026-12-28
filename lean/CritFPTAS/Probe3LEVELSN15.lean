import CritFPTAS.Probe3LEVELSCore

/-!
# Probe round 3, track LEVELS: (N15) per level, summed over rows, with `m`-free constants

Written 2026-12-23 (AI work, not a human check). Outside the root.

Source: `proof/levels.md` §5 (`levels.md:218–255`, sha256 prefix dc57d575); derivations
`reports/simplify/probe3/LEVELS-derivation-A.md` §6 and `-B.md` §10.

## Model
* One window `(m, o)` (or one directional family) is the finite row type `ι`; rows sit at pivots
  `piv : ι → P`, at most `mult` rows per pivot (prescriptions included).
* A fixed level `r`; each row has `R_i`, caps `H_i = C₋(1 + a⁻_{v(i)})`, `F_i = C₊(1 + a⁺_{v(i)})`
  (`capH`, in `ℕ∞`, `∞` allowed), a first retained level `ℓ_i(σ)`, and three nested changes
  `S_{(i,k)}`, `k : Fin 3`, with `D_i(r) = Σ_k S_{(i,k)}` (`Dlev`).
* `Aval`, `Eval` are `A_i(r)`, `E_i(r)` of `levels.md:223–224`.
* The gates `J_r`: `gH1` (`r < H`), `gE` (`F ≤ r < H`), `gA2` (`H ≤ r ≤ M₀H`), `gA3` (`M₀H < r`),
  `gRec` (record-selected, `r < H`); `gateSet g` is the set of row-changes of a gate.

## Theorems (all proved)
* `aval_sq_split` — the complete case split `A² = 1[A1]D² + 1[A2]D² + 1[A3]D²`.
* `gate_tilt`, `gate_tilt_rec` — (N9) on a deterministic / record-selected gate, from
  `SCProb.tilt_core` / `SCProb.tilt_core_rec` (row-dependent `ε`).
* `n15_raw` — the five gate bounds summed (per level, over rows, `K` once).
* `n15_level` — (N15) at one level: `E_ν Σ_i(A² + |E|) ≤ Cn15 · e^{−kappa0·r}(Z + K)`;
  `kappa0_pos` — `κ₀ > 0` under the order of constants.
* `n15_low` — low levels by the counts alone; `low_level_const`.
* `n15_windows` — U-m: the `e^{−b₀m}`-weighted window sum.
* `n17_from_n15` — the (N17) level part through Lemma BK.

## Named hypotheses of `n15_level` (each one step of the source; none implies the conclusion —
see `n15_level_nonvacuous` in `Probe3LEVELSToy`)
| hypothesis | source step |
|---|---|
| `hN5m`, `hN5p` | (N5), `levels.md:55`, exponential form (`n5_exp_of_poly`) |
| `hmult` | bounded rows per pivot at fixed `(m, o)`, `levels.md:104, 253` |
| `hrep`, `homit`, `hc`, `hξ`, `hflip` | (N7), `levels.md:71–77` |
| `hind` | individual rows, (N8)+(N3) at `r ≥ A₀(1+g)`, `levels.md:69, 82, 115` |
| `hnorm1`, `hκ1C` | (N6)+(N8) norm input at `β = 1` on `{H_i > r}`, `levels.md:99–104` |
| `hnorm2`, `hκ2C` | the same at `β = 1/M₀` on `{H_i ≤ r ≤ M₀H_i}`, `levels.md:237` |
| `hsel`, `hsz` | the A1 gate is determined by the record; candidates ≤ record size, `levels.md:236` |
| `hN13` | (N13) for `ν`, `levels.md:203–205` (derived from (N11) in `Probe3LEVELSRecord.n13_hyp`) |
| `hS1` | forecasts are probabilities |
| `hA3pt`, `ha` | `levels.md:238` "a tested change at r ≥ N_g is at most a … except for an unretained mark", `a = e^{−δr}` (`levels.md:148`) |
| `hN14` | (N14) consequence, `levels.md:215` (derived from the (N14) probability in `Probe3LEVELSRecord.n14_hyp`) |
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real CritFPTAS.SCProb
open Classical

namespace CritFPTAS.Probe3LEVELS

section Gates

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level value `D_i(r) = t_i(r) − t_i(r+1)` as the sum of its (at most) three nested changes
(`levels.md:69`, "Consecutive depths can be compared in at most three nested changes"). -/
def Dlev (S : ι × Fin 3 → (Z → Bool) → ℝ) (i : ι) (σ : Z → Bool) : ℝ := ∑ k : Fin 3, S (i, k) σ

/-- The rows-times-changes of a gate `g` (a predicate on rows). -/
def gateSet (g : ι → Prop) : Finset (ι × Fin 3) := univ.filter (fun x => g x.1)

theorem dlev_sq_le (S : ι × Fin 3 → (Z → Bool) → ℝ) (i : ι) (σ : Z → Bool) :
    Dlev S i σ ^ 2 ≤ 3 * ∑ k : Fin 3, S (i, k) σ ^ 2 := by
  simp only [Dlev, Fin.sum_univ_three]
  nlinarith [sq_nonneg (S (i, 0) σ - S (i, 1) σ), sq_nonneg (S (i, 1) σ - S (i, 2) σ),
    sq_nonneg (S (i, 0) σ - S (i, 2) σ)]

/-- A sum over a gate set, as a weighted row sum. -/
theorem gateSet_sum (g : ι → Prop) (f : ι × Fin 3 → ℝ) :
    ∑ x ∈ gateSet g, f x = ∑ i, ind (g i) * ∑ k : Fin 3, f (i, k) := by
  rw [gateSet, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i
  · simp [h, ind]
  · simp [h, ind]

/-- `Σ_i 1[g i] D_i² ≤ 3 Σ_{gate set} S²`. -/
theorem gate_sq_le (g : ι → Prop) (S : ι × Fin 3 → (Z → Bool) → ℝ) (σ : Z → Bool) :
    ∑ i, ind (g i) * Dlev S i σ ^ 2 ≤ 3 * sqSum (gateSet g) S σ := by
  rw [sqSum, gateSet_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have := dlev_sq_le S i σ
  have h0 := ind_nonneg (g i)
  nlinarith

/-- The individual sum over a gate set: `Σ_{gate} (Σ_z L B + ε²) ≤ 3 e₁ N_g`. -/
theorem gate_ind_le (g : ι → Prop) (L B : ι × Fin 3 → Z → ℝ) (ε : ι × Fin 3 → ℝ) {e1 : ℝ}
    (hind : ∀ x ∈ gateSet g, ∑ z, L x z * B x z + ε x ^ 2 ≤ e1) :
    (∑ x ∈ gateSet g, ∑ z, L x z * B x z) + ∑ x ∈ gateSet g, ε x ^ 2 ≤
      3 * e1 * ∑ i, ind (g i) := by
  rw [← sum_add_distrib]
  calc ∑ x ∈ gateSet g, (∑ z, L x z * B x z + ε x ^ 2) ≤ ∑ x ∈ gateSet g, e1 := sum_le_sum hind
    _ = 3 * e1 * ∑ i, ind (g i) := by
        rw [gateSet_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **Gate tilt** — (N9) on a deterministic gate: `SCProb.tilt_core` on the gate set, then
`D² ≤ 3ΣS²`: `E_ν Σ_i 1[g i] D_i² ≤ 3(2·3 e₁ N_g + 8κ KL(ν‖μ))`. -/
theorem gate_tilt (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (g : ι → Prop)
    (S ξ : ι × Fin 3 → (Z → Bool) → ℝ) (c : ι × Fin 3 → Z → (Z → Bool) → ℝ)
    (L B : ι × Fin 3 → Z → ℝ) (hL : ∀ x z, 0 ≤ L x z) (hB : ∀ x z, 0 ≤ B x z)
    (ε : ι × Fin 3 → ℝ) {κ e1 : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ x ∈ gateSet g, ∀ σ, 0 < μ σ → S x σ = ∑ z, c x z σ * hbRes μ z σ + ξ x σ)
    (homit : ∀ x ∈ gateSet g, ∀ z σ, c x z (flipAt σ z) = c x z σ)
    (hc : ∀ x ∈ gateSet g, ∀ z σ, 0 < μ σ → |c x z σ| ≤ L x z)
    (hξ : ∀ x ∈ gateSet g, ∀ σ, 0 < μ σ → |ξ x σ| ≤ ε x)
    (hflip : ∀ x ∈ gateSet g, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S x σ - S x (flipAt σ z)| ≤ B x z)
    (hnorm : ∀ y : ι × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ gateSet g, ∑ x' ∈ gateSet g, y x * (∑ z, L x z * B x' z) * y x' ≤
        κ * ∑ x ∈ gateSet g, y x ^ 2)
    (hind : ∀ x ∈ gateSet g, ∑ z, L x z * B x z + ε x ^ 2 ≤ e1) :
    ∑ σ, ν σ * ∑ i, ind (g i) * Dlev S i σ ^ 2 ≤
      3 * (2 * (3 * e1 * ∑ i, ind (g i)) + 8 * κ * kl ν μ) := by
  have ht := tilt_core μ hμ hμ1 ν hν hν1 hac (gateSet g) S ξ c L B hL hB ε hκ hrep homit hc hξ
    hflip hnorm
  have hi := gate_ind_le g L B ε hind
  calc ∑ σ, ν σ * ∑ i, ind (g i) * Dlev S i σ ^ 2
      ≤ ∑ σ, ν σ * (3 * sqSum (gateSet g) S σ) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (gate_sq_le g S σ) (hν σ)
    _ = 3 * ∑ σ, ν σ * sqSum (gateSet g) S σ := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ 3 * (2 * ((∑ x ∈ gateSet g, ∑ z, L x z * B x z) + ∑ x ∈ gateSet g, ε x ^ 2) +
          8 * κ * kl ν μ) := by linarith
    _ ≤ 3 * (2 * (3 * e1 * ∑ i, ind (g i)) + 8 * κ * kl ν μ) := by linarith

/-- **Gate tilt, record version** — (N9) on a record-selected gate (`levels.md:236`, "condition on the
record (N13). The number of candidates is at most the record size and the set is determined by it
and the fixed path"), from `SCProb.tilt_core_rec`. -/
theorem gate_tilt_rec {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (Rec : (Z → Bool) → ρ) (gq : ρ → ι → Prop)
    (S ξ : ι × Fin 3 → (Z → Bool) → ℝ) (c : ι × Fin 3 → Z → (Z → Bool) → ℝ)
    (L B : ι × Fin 3 → Z → ℝ) (hL : ∀ x z, 0 ≤ L x z) (hB : ∀ x z, 0 ≤ B x z)
    (ε : ι × Fin 3 → ℝ) {κ e1 : ℝ} (hκ : 0 ≤ κ)
    (hrep : ∀ q, ∀ x ∈ gateSet (gq q), ∀ σ, 0 < μ σ → S x σ = ∑ z, c x z σ * hbRes μ z σ + ξ x σ)
    (homit : ∀ q, ∀ x ∈ gateSet (gq q), ∀ z σ, c x z (flipAt σ z) = c x z σ)
    (hc : ∀ q, ∀ x ∈ gateSet (gq q), ∀ z σ, 0 < μ σ → |c x z σ| ≤ L x z)
    (hξ : ∀ q, ∀ x ∈ gateSet (gq q), ∀ σ, 0 < μ σ → |ξ x σ| ≤ ε x)
    (hflip : ∀ q, ∀ x ∈ gateSet (gq q), ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S x σ - S x (flipAt σ z)| ≤ B x z)
    (hnorm : ∀ q, ∀ y : ι × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ gateSet (gq q), ∑ x' ∈ gateSet (gq q), y x * (∑ z, L x z * B x' z) * y x' ≤
        κ * ∑ x ∈ gateSet (gq q), y x ^ 2)
    (hind : ∀ q, ∀ x ∈ gateSet (gq q), ∑ z, L x z * B x z + ε x ^ 2 ≤ e1) :
    ∑ σ, ν σ * ∑ i, ind (gq (Rec σ) i) * Dlev S i σ ^ 2 ≤
      3 * (2 * (3 * e1 * ∑ σ, ν σ * ∑ i, ind (gq (Rec σ) i)) + 8 * κ * (kl ν μ + entR ν Rec)) := by
  have ht := tilt_core_rec μ hμ hμ1 ν hν hν1 hac Rec (fun q => gateSet (gq q)) S ξ c L B hL hB ε hκ
    hrep homit hc hξ hflip hnorm
  have hi : ∀ σ, ν σ * ((∑ x ∈ gateSet (gq (Rec σ)), ∑ z, L x z * B x z) +
      ∑ x ∈ gateSet (gq (Rec σ)), ε x ^ 2) ≤ ν σ * (3 * e1 * ∑ i, ind (gq (Rec σ) i)) :=
    fun σ => mul_le_mul_of_nonneg_left (gate_ind_le (gq (Rec σ)) L B ε (hind (Rec σ))) (hν σ)
  have hi' := sum_le_sum fun σ (_ : σ ∈ univ) => hi σ
  have e : ∑ σ, ν σ * (3 * e1 * ∑ i, ind (gq (Rec σ) i)) =
      3 * e1 * ∑ σ, ν σ * ∑ i, ind (gq (Rec σ) i) := by
    rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
  calc ∑ σ, ν σ * ∑ i, ind (gq (Rec σ) i) * Dlev S i σ ^ 2
      ≤ ∑ σ, ν σ * (3 * sqSum (gateSet (gq (Rec σ))) S σ) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (gate_sq_le _ S σ) (hν σ)
    _ = 3 * ∑ σ, ν σ * sqSum (gateSet (gq (Rec σ))) S σ := by
        rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
    _ ≤ 3 * (2 * ∑ σ, ν σ * ((∑ x ∈ gateSet (gq (Rec σ)), ∑ z, L x z * B x z) +
          ∑ x ∈ gateSet (gq (Rec σ)), ε x ^ 2) + 8 * κ * (kl ν μ + entR ν Rec)) := by linarith
    _ ≤ 3 * (2 * (3 * e1 * ∑ σ, ν σ * ∑ i, ind (gq (Rec σ) i)) +
          8 * κ * (kl ν μ + entR ν Rec)) := by linarith

theorem gateSet_mono {g g' : ι → Prop} (h : ∀ i, g i → g' i) : gateSet g ⊆ gateSet g' := by
  intro x hx
  simp only [gateSet, mem_filter, mem_univ, true_and] at hx ⊢
  exact h _ hx

/-! ### The level quantities and the complete case split -/

/-- `A_i(r) = (1[ℓ ≤ r] − 1[H_i ≤ r]) D_i(r)` for `r < R_i` (`levels.md:223`), zero for `r ≥ R_i`. -/
def Aval (r : ℕ) (R : ι → ℕ) (Hc : ι → ℕ∞) (ell : ι → (Z → Bool) → ℕ)
    (S : ι × Fin 3 → (Z → Bool) → ℝ) (i : ι) (σ : Z → Bool) : ℝ :=
  ind (r < R i) * (ind (ell i σ ≤ r) - ind (Hc i ≤ (r : ℕ∞))) * Dlev S i σ

/-- `E_i(r) = −1[F_i ≤ r < H_i] D_i(r)` for `r < R_i` (`levels.md:224`), zero for `r ≥ R_i`. -/
def Eval (r : ℕ) (R : ι → ℕ) (Hc Fc : ι → ℕ∞) (S : ι × Fin 3 → (Z → Bool) → ℝ) (i : ι)
    (σ : Z → Bool) : ℝ :=
  -(ind (r < R i) * ind (Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i)) * Dlev S i σ

/-- **The complete case split** (`levels.md:236–238`; derivation A §6.5 "This case split is
complete", derivation B §10 "Exhaustive case split"): for `M₀ ≥ 1`,
`A_i(r)² = 1[A1] D² + 1[A2] D² + 1[A3] D²` with
(A1) `ℓ ≤ r < H_i`, (A2) `H_i ≤ r < ℓ` and `r ≤ M₀H_i`, (A3) `M₀H_i < r < ℓ` (all with `r < R_i`). -/
theorem aval_sq_split (r : ℕ) (R : ι → ℕ) (Hc : ι → ℕ∞) (ell : ι → (Z → Bool) → ℕ)
    (S : ι × Fin 3 → (Z → Bool) → ℝ) {M0 : ℕ} (hM0 : 1 ≤ M0) (i : ι) (σ : Z → Bool) :
    Aval r R Hc ell S i σ ^ 2 =
      ind (r < R i ∧ ell i σ ≤ r ∧ (r : ℕ∞) < Hc i) * Dlev S i σ ^ 2 +
      ind (r < R i ∧ Hc i ≤ (r : ℕ∞) ∧ r < ell i σ ∧ (r : ℕ∞) ≤ (M0 : ℕ∞) * Hc i) *
        Dlev S i σ ^ 2 +
      ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2 := by
  have hHM : Hc i ≤ (M0 : ℕ∞) * Hc i :=
    le_mul_of_one_le_left (zero_le) (by exact_mod_cast hM0)
  unfold Aval
  by_cases h1 : r < R i
  · by_cases h2 : ell i σ ≤ r
    · have h2' : ¬ r < ell i σ := not_lt.2 h2
      by_cases h3 : Hc i ≤ (r : ℕ∞)
      · rw [ind_true h1, ind_true h2, ind_true h3, ind_false (fun h => (not_lt.2 h3) h.2.2),
          ind_false (fun h => h2' h.2.2.1), ind_false (fun h => h2' h.2.2)]; ring
      · rw [ind_true h1, ind_true h2, ind_false h3, ind_true ⟨h1, h2, not_le.1 h3⟩,
          ind_false (fun h => h3 h.2.1), ind_false (fun h => h2' h.2.2)]; ring
    · have h2' : r < ell i σ := not_le.1 h2
      by_cases h3 : Hc i ≤ (r : ℕ∞)
      · by_cases h4 : (M0 : ℕ∞) * Hc i < (r : ℕ∞)
        · rw [ind_true h1, ind_false h2, ind_true h3, ind_false (fun h => h2 h.2.1),
            ind_false (fun h => (not_le.2 h4) h.2.2.2), ind_true ⟨h1, h4, h2'⟩]; ring
        · rw [ind_true h1, ind_false h2, ind_true h3, ind_false (fun h => h2 h.2.1),
            ind_true ⟨h1, h3, h2', not_lt.1 h4⟩, ind_false (fun h => h4 h.2.1)]; ring
      · have h4 : ¬ (M0 : ℕ∞) * Hc i < (r : ℕ∞) := fun h => h3 (le_trans hHM h.le)
        rw [ind_true h1, ind_false h2, ind_false h3, ind_false (fun h => h2 h.2.1),
          ind_false (fun h => h3 h.2.1), ind_false (fun h => h4 h.2.1)]; ring
  · simp [ind, h1]

/-- AM–GM: `|D| ≤ θ/2 + θ⁻¹D²/2` (the source's "Cauchy–Schwarz over the list", `levels.md:235`). -/
theorem abs_le_amgm {D θ θi : ℝ} (hθ : 0 < θ) (hθi : θ * θi = 1) :
    |D| ≤ θ / 2 + θi * D ^ 2 / 2 := by
  have hθi0 : θi = 1 / θ := eq_one_div_of_mul_eq_one_right hθi
  rw [hθi0]
  rw [show θ / 2 + 1 / θ * D ^ 2 / 2 = (θ ^ 2 + D ^ 2) / (2 * θ) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|D| - θ), sq_abs D]

/-! ### The gates `J_r` -/

/-- Rows with `r < R_i` and `H_i > r` — the class on which (N9) is used at `β = 1`. -/
def gH1 (r : ℕ) (R : ι → ℕ) (Hc : ι → ℕ∞) (i : ι) : Prop := r < R i ∧ (r : ℕ∞) < Hc i
/-- The E-gate `F_i ≤ r < H_i` (deterministic). -/
def gE (r : ℕ) (R : ι → ℕ) (Hc Fc : ι → ℕ∞) (i : ι) : Prop :=
  r < R i ∧ Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i
/-- The deterministic superset of (A2): `H_i ≤ r ≤ M₀H_i`. -/
def gA2 (r : ℕ) (R : ι → ℕ) (Hc : ι → ℕ∞) (M0 : ℕ) (i : ι) : Prop :=
  r < R i ∧ Hc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) ≤ (M0 : ℕ∞) * Hc i
/-- The deterministic candidate set of (A3): `M₀H_i < r`. -/
def gA3 (r : ℕ) (R : ι → ℕ) (Hc : ι → ℕ∞) (M0 : ℕ) (i : ι) : Prop :=
  r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞)
/-- The record-selected superset of (A1): `sel(Rec) ∧ H_i > r`. -/
def gRec {ρ : Type*} (r : ℕ) (R : ι → ℕ) (Hc : ι → ℕ∞) (sel : ρ → ι → Prop) (q : ρ) (i : ι) :
    Prop := sel q i ∧ r < R i ∧ (r : ℕ∞) < Hc i

theorem gateSet_R {g : ι → Prop} {r : ℕ} {R : ι → ℕ} (hg : ∀ i, g i → r < R i)
    {x : ι × Fin 3} (hx : x ∈ gateSet g) : r < R x.1 := by
  simp only [gateSet, mem_filter, mem_univ, true_and] at hx
  exact hg _ hx

/-- **(N15), raw per-level form.** Fixed level `r`, fixed window (row type `ι`), any law `ν ≪ μ`:
`E_ν Σ_i (A_i(r)² + |E_i(r)|)` is at most the sum of the five gate bounds
E-part `θN_E/2 + 9θ⁻¹e₁N_E + 12θ⁻¹κ₁K`; (A1) `3(2·3e₁E_ν#J(Rec) + 8κ₁(K + H_ν(Rec)))`;
(A2) `3(2·3e₁N₂ + 8κ₂K)`; (A3) `9a²N₃ + 3E_ν#(unretained marks in J₃)`.

Hypotheses (named steps): `hrep … hflip` (N7) for every changed row at `r < R_i`
(`levels.md:71–75`); `hind` the individual bound of (N8)+(N3) (`levels.md:82, 115`: "The first sum is
O(e^{-cr}|J|) by the individual bounds"); `hnorm1`, `hnorm2` the norm inputs (N6)+(N8) on
`{H_i > r}` and `{H_i ≤ r ≤ M₀H_i}` (`levels.md:104`, (N9) at `β = 1` and `β = 1/M₀`); `hsel` the
record determines the A1 gate (`levels.md:236`); `hS1` forecasts are probabilities; `hA3pt` "a tested
change at r ≥ N_g is at most a in magnitude except for an unretained mark" (`levels.md:238`). -/
theorem n15_raw {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0)
    (r : ℕ) (R : ι → ℕ) (Hc Fc : ι → ℕ∞) (ell : ι → (Z → Bool) → ℕ) {M0 : ℕ} (hM0 : 1 ≤ M0)
    (S ξ : ι × Fin 3 → (Z → Bool) → ℝ) (c : ι × Fin 3 → Z → (Z → Bool) → ℝ)
    (L B : ι × Fin 3 → Z → ℝ) (hL : ∀ x z, 0 ≤ L x z) (hB : ∀ x z, 0 ≤ B x z)
    (ε : ι × Fin 3 → ℝ) (Rec : (Z → Bool) → ρ) (sel : ρ → ι → Prop)
    (U : ι × Fin 3 → (Z → Bool) → Prop)
    {e1 κ1 κ2 a θ θi : ℝ} (hκ1 : 0 ≤ κ1) (hκ2 : 0 ≤ κ2) (ha : 0 ≤ a) (hθ : 0 < θ)
    (hθi : θ * θi = 1)
    (hrep : ∀ x : ι × Fin 3, r < R x.1 → ∀ σ, 0 < μ σ →
      S x σ = ∑ z, c x z σ * hbRes μ z σ + ξ x σ)
    (homit : ∀ x : ι × Fin 3, r < R x.1 → ∀ z σ, c x z (flipAt σ z) = c x z σ)
    (hc : ∀ x : ι × Fin 3, r < R x.1 → ∀ z σ, 0 < μ σ → |c x z σ| ≤ L x z)
    (hξ : ∀ x : ι × Fin 3, r < R x.1 → ∀ σ, 0 < μ σ → |ξ x σ| ≤ ε x)
    (hflip : ∀ x : ι × Fin 3, r < R x.1 → ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S x σ - S x (flipAt σ z)| ≤ B x z)
    (hind : ∀ x : ι × Fin 3, r < R x.1 → ∑ z, L x z * B x z + ε x ^ 2 ≤ e1)
    (hnorm1 : ∀ y : ι × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ gateSet (gH1 r R Hc), ∑ x' ∈ gateSet (gH1 r R Hc), y x * (∑ z, L x z * B x' z) * y x'
        ≤ κ1 * ∑ x ∈ gateSet (gH1 r R Hc), y x ^ 2)
    (hnorm2 : ∀ y : ι × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ gateSet (gA2 r R Hc M0), ∑ x' ∈ gateSet (gA2 r R Hc M0),
        y x * (∑ z, L x z * B x' z) * y x' ≤ κ2 * ∑ x ∈ gateSet (gA2 r R Hc M0), y x ^ 2)
    (hsel : ∀ σ i, r < R i → ell i σ ≤ r → (r : ℕ∞) < Hc i → sel (Rec σ) i)
    (hS1 : ∀ x σ, |S x σ| ≤ 1)
    (hA3pt : ∀ x : ι × Fin 3, ∀ σ, r < R x.1 → r < ell x.1 σ → |S x σ| ≤ a ∨ U x σ) :
    ∑ σ, ν σ * ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|) ≤
      (θ / 2 * ∑ i, ind (gE r R Hc Fc i) + 9 * θi * e1 * ∑ i, ind (gE r R Hc Fc i) +
        12 * θi * κ1 * kl ν μ) +
      3 * (2 * (3 * e1 * ∑ σ, ν σ * ∑ i, ind (gRec r R Hc sel (Rec σ) i)) +
        8 * κ1 * (kl ν μ + entR ν Rec)) +
      3 * (2 * (3 * e1 * ∑ i, ind (gA2 r R Hc M0 i)) + 8 * κ2 * kl ν μ) +
      (9 * a ^ 2 * ∑ i, ind (gA3 r R Hc M0 i) +
        3 * ∑ σ, ν σ * ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ)) := by
  -- membership gives `r < R`
  have hRH1 : ∀ i, gH1 r R Hc i → r < R i := fun i h => h.1
  have hRE : ∀ i, gE r R Hc Fc i → r < R i := fun i h => h.1
  have hR2 : ∀ i, gA2 r R Hc M0 i → r < R i := fun i h => h.1
  have hRq : ∀ q i, gRec r R Hc sel q i → r < R i := fun q i h => h.2.1
  have hsubE : gateSet (gE r R Hc Fc) ⊆ gateSet (gH1 r R Hc) :=
    gateSet_mono fun i h => ⟨h.1, h.2.2⟩
  have hsubq : ∀ q, gateSet (gRec r R Hc sel q) ⊆ gateSet (gH1 r R Hc) :=
    fun q => gateSet_mono fun i h => h.2
  -- the four gate bounds
  have tE := gate_tilt μ hμ hμ1 ν hν hν1 hac (gE r R Hc Fc) S ξ c L B hL hB ε hκ1
    (fun x hx => hrep x (gateSet_R hRE hx)) (fun x hx => homit x (gateSet_R hRE hx))
    (fun x hx => hc x (gateSet_R hRE hx)) (fun x hx => hξ x (gateSet_R hRE hx))
    (fun x hx => hflip x (gateSet_R hRE hx)) (hnorm_mono L B hL hB hsubE hnorm1)
    (fun x hx => hind x (gateSet_R hRE hx))
  have t2 := gate_tilt μ hμ hμ1 ν hν hν1 hac (gA2 r R Hc M0) S ξ c L B hL hB ε hκ2
    (fun x hx => hrep x (gateSet_R hR2 hx)) (fun x hx => homit x (gateSet_R hR2 hx))
    (fun x hx => hc x (gateSet_R hR2 hx)) (fun x hx => hξ x (gateSet_R hR2 hx))
    (fun x hx => hflip x (gateSet_R hR2 hx)) hnorm2
    (fun x hx => hind x (gateSet_R hR2 hx))
  have t1 := gate_tilt_rec μ hμ hμ1 ν hν hν1 hac Rec (gRec r R Hc sel) S ξ c L B hL hB ε hκ1
    (fun q x hx => hrep x (gateSet_R (hRq q) hx)) (fun q x hx => homit x (gateSet_R (hRq q) hx))
    (fun q x hx => hc x (gateSet_R (hRq q) hx)) (fun q x hx => hξ x (gateSet_R (hRq q) hx))
    (fun q x hx => hflip x (gateSet_R (hRq q) hx)) (fun q => hnorm_mono L B hL hB (hsubq q) hnorm1)
    (fun q x hx => hind x (gateSet_R (hRq q) hx))
  -- (A3) pointwise
  have p3 : ∀ σ, ∑ i, ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2 ≤
      9 * a ^ 2 * ∑ i, ind (gA3 r R Hc M0 i) +
        3 * ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ) := by
    intro σ
    have hrow : ∀ i, ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2 ≤
        3 * (ind (gA3 r R Hc M0 i) * ∑ k : Fin 3, (a ^ 2 + ind (U (i, k) σ))) := by
      intro i
      by_cases h : r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ
      · rw [ind_true h, ind_true (p := gA3 r R Hc M0 i) ⟨h.1, h.2.1⟩, one_mul, one_mul]
        refine (dlev_sq_le S i σ).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_)
          (by norm_num))
        rcases hA3pt (i, k) σ h.1 h.2.2 with hs | hu
        · have : S (i, k) σ ^ 2 ≤ a ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
          linarith [ind_nonneg (U (i, k) σ)]
        · rw [ind_true hu]
          have : S (i, k) σ ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [hS1 (i, k) σ, abs_nonneg (S (i, k) σ)]
          nlinarith [sq_nonneg a]
      · rw [ind_false h, zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (ind_nonneg _) (sum_nonneg fun k _ =>
          add_nonneg (sq_nonneg a) (ind_nonneg _)))
    calc ∑ i, ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2
        ≤ ∑ i, 3 * (ind (gA3 r R Hc M0 i) * ∑ k : Fin 3, (a ^ 2 + ind (U (i, k) σ))) :=
          sum_le_sum fun i _ => hrow i
      _ = 3 * ∑ x ∈ gateSet (gA3 r R Hc M0), (a ^ 2 + ind (U x σ)) := by
          rw [gateSet_sum, mul_sum]
      _ = 9 * a ^ 2 * ∑ i, ind (gA3 r R Hc M0 i) +
            3 * ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ) := by
          rw [sum_add_distrib, gateSet_sum (gA3 r R Hc M0) (fun _ => a ^ 2), mul_add]
          congr 1
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
          refine sum_congr rfl fun i _ => by push_cast; ring
  -- pointwise split of the summand
  have hpt : ∀ σ, ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|) ≤
      ∑ i, ind (gRec r R Hc sel (Rec σ) i) * Dlev S i σ ^ 2 +
      ∑ i, ind (gA2 r R Hc M0 i) * Dlev S i σ ^ 2 +
      ∑ i, ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2 +
      θ / 2 * ∑ i, ind (gE r R Hc Fc i) +
      θi / 2 * ∑ i, ind (gE r R Hc Fc i) * Dlev S i σ ^ 2 := by
    intro σ
    have hrow : ∀ i, Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ| ≤
        ind (gRec r R Hc sel (Rec σ) i) * Dlev S i σ ^ 2 +
        ind (gA2 r R Hc M0 i) * Dlev S i σ ^ 2 +
        ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2 +
        θ / 2 * ind (gE r R Hc Fc i) +
        θi / 2 * (ind (gE r R Hc Fc i) * Dlev S i σ ^ 2) := by
      intro i
      rw [aval_sq_split r R Hc ell S hM0 i σ]
      have hD2 := sq_nonneg (Dlev S i σ)
      have h1 : ind (r < R i ∧ ell i σ ≤ r ∧ (r : ℕ∞) < Hc i) ≤ ind (gRec r R Hc sel (Rec σ) i) :=
        ind_mono fun h => ⟨hsel σ i h.1 h.2.1 h.2.2, h.1, h.2.2⟩
      have h2 : ind (r < R i ∧ Hc i ≤ (r : ℕ∞) ∧ r < ell i σ ∧ (r : ℕ∞) ≤ (M0 : ℕ∞) * Hc i) ≤
          ind (gA2 r R Hc M0 i) := ind_mono fun h => ⟨h.1, h.2.1, h.2.2.2⟩
      have hE : |Eval r R Hc Fc S i σ| ≤
          θ / 2 * ind (gE r R Hc Fc i) + θi / 2 * (ind (gE r R Hc Fc i) * Dlev S i σ ^ 2) := by
        unfold Eval
        rw [← ind_and]
        by_cases h : r < R i ∧ Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i
        · rw [ind_true h, ind_true (p := gE r R Hc Fc i) h]
          have := abs_le_amgm (D := Dlev S i σ) hθ hθi
          rw [neg_mul, one_mul, abs_neg]; linarith
        · rw [ind_false h, ind_false (p := gE r R Hc Fc i) h]; simp
      nlinarith [mul_le_mul_of_nonneg_right h1 hD2, mul_le_mul_of_nonneg_right h2 hD2]
    calc ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|)
        ≤ ∑ i, (ind (gRec r R Hc sel (Rec σ) i) * Dlev S i σ ^ 2 +
            ind (gA2 r R Hc M0 i) * Dlev S i σ ^ 2 +
            ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2 +
            θ / 2 * ind (gE r R Hc Fc i) +
            θi / 2 * (ind (gE r R Hc Fc i) * Dlev S i σ ^ 2)) := sum_le_sum fun i _ => hrow i
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
            ← mul_sum]
  -- integrate
  set P1 : (Z → Bool) → ℝ := fun σ => ∑ i, ind (gRec r R Hc sel (Rec σ) i) * Dlev S i σ ^ 2
  set P2 : (Z → Bool) → ℝ := fun σ => ∑ i, ind (gA2 r R Hc M0 i) * Dlev S i σ ^ 2
  set P3 : (Z → Bool) → ℝ := fun σ =>
    ∑ i, ind (r < R i ∧ (M0 : ℕ∞) * Hc i < (r : ℕ∞) ∧ r < ell i σ) * Dlev S i σ ^ 2
  set P5 : (Z → Bool) → ℝ := fun σ => ∑ i, ind (gE r R Hc Fc i) * Dlev S i σ ^ 2
  set NE := ∑ i, ind (gE r R Hc Fc i)
  have hlin : ∑ σ, ν σ * (P1 σ + P2 σ + P3 σ + θ / 2 * NE + θi / 2 * P5 σ) =
      ∑ σ, ν σ * P1 σ + ∑ σ, ν σ * P2 σ + ∑ σ, ν σ * P3 σ + θ / 2 * NE +
        θi / 2 * ∑ σ, ν σ * P5 σ := by
    calc ∑ σ, ν σ * (P1 σ + P2 σ + P3 σ + θ / 2 * NE + θi / 2 * P5 σ)
        = ∑ σ, (ν σ * P1 σ + ν σ * P2 σ + ν σ * P3 σ + θ / 2 * NE * ν σ +
            θi / 2 * (ν σ * P5 σ)) := sum_congr rfl fun σ _ => by ring
      _ = ∑ σ, ν σ * P1 σ + ∑ σ, ν σ * P2 σ + ∑ σ, ν σ * P3 σ + θ / 2 * NE * ∑ σ, ν σ +
            θi / 2 * ∑ σ, ν σ * P5 σ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
            ← mul_sum]
      _ = _ := by rw [hν1, mul_one]
  have hP3 : ∑ σ, ν σ * P3 σ ≤ 9 * a ^ 2 * ∑ i, ind (gA3 r R Hc M0 i) +
      3 * ∑ σ, ν σ * ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ) := by
    set A3c := 9 * a ^ 2 * ∑ i, ind (gA3 r R Hc M0 i) with hA3c
    set X3 : (Z → Bool) → ℝ := fun σ => ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ) with hX3
    have e : ∀ σ, ν σ * (A3c + 3 * X3 σ) = A3c * ν σ + 3 * (ν σ * X3 σ) := fun σ => by ring
    calc ∑ σ, ν σ * P3 σ ≤ ∑ σ, ν σ * (A3c + 3 * X3 σ) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (p3 σ) (hν σ)
      _ = A3c + 3 * ∑ σ, ν σ * X3 σ := by
          rw [sum_congr rfl fun σ _ => e σ, sum_add_distrib, ← mul_sum, ← mul_sum, hν1, mul_one]
  have hθi0 : 0 ≤ θi := by
    have : θi = 1 / θ := eq_one_div_of_mul_eq_one_right hθi
    rw [this]; positivity
  have hP5 : θi / 2 * ∑ σ, ν σ * P5 σ ≤
      θi / 2 * (3 * (2 * (3 * e1 * NE) + 8 * κ1 * kl ν μ)) :=
    mul_le_mul_of_nonneg_left tE (by positivity)
  have e5 : θi / 2 * (3 * (2 * (3 * e1 * NE) + 8 * κ1 * kl ν μ)) =
      9 * θi * e1 * NE + 12 * θi * κ1 * kl ν μ := by ring
  calc ∑ σ, ν σ * ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|)
      ≤ ∑ σ, ν σ * (P1 σ + P2 σ + P3 σ + θ / 2 * NE + θi / 2 * P5 σ) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν σ)
    _ = _ := hlin
    _ ≤ _ := by linarith

/-! ### Constants, the entropy sign, and the counts -/

/-- Shannon entropy of a record is nonnegative. -/
theorem entR_nonneg {Ω ρ : Type*} [Fintype Ω] [Fintype ρ] [DecidableEq ρ] (ν : Ω → ℝ)
    (hν : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (Rec : Ω → ρ) : 0 ≤ entR ν Rec := by
  unfold entR
  rw [neg_nonneg]
  refine sum_nonpos fun q _ => ?_
  set pq := ∑ ω ∈ univ.filter (fun ω => Rec ω = q), ν ω
  have h0 : 0 ≤ pq := sum_nonneg fun ω _ => hν ω
  have h1 : pq ≤ 1 := by
    rw [← hν1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hν ω
  have hl : Real.log pq ≤ 0 := Real.log_nonpos h0 h1
  nlinarith

/-- The (N15) rate `κ₀` (derivations A §6.6, B §11 L13): the minimum of the E-part rate
`min(c₁,c₂)/2 − b₊`, the (A1) rate `min(c₁,c₂) − B₂δ`, the (A2) rates `c₁ − b₋`, `c₂(1/M₀)`, and the (A3)
rates `2δ − b₋/M₀`, `c₁₄`; here `b₊ = b₅/C₊`, `b₋ = b₅/C₋`. -/
def kappa0 (c1 c2 c3 g13 b5 δ c14 : ℝ) (Cm Cp M0 : ℕ) : ℝ :=
  min (min c1 c2 / 2 - b5 / Cp)
    (min (min c1 c2 - g13) (min (c1 - b5 / Cm) (min c3 (min (2 * δ - b5 / (M0 * Cm)) c14))))

/-- The (N15) prefactor: E-part, (A1), (A2), (A3) in that order. -/
def Cn15 (mult C5 C1 C2 C3 Csel C13 C14 : ℝ) : ℝ :=
  (mult * C5 / 2 + 9 * C1 * mult * C5 + 12 * C2) +
  (18 * C1 * Csel * C13 + 24 * C2 + 24 * C2 * C13) +
  (18 * C1 * mult * C5 + 24 * C3) + (9 * mult * C5 + 3 * C14)

/-- **κ₀ > 0 under the order of constants** (`levels.md:235–238`; derivation A §6.6, B §11): `b₊ <
min(c₁,c₂)/2` (choice of `C₊`), `B₂δ < min(c₁,c₂)` (choice of `δ`), `b₋ < c₁` (choice of `C₋`; note
`c₁` is free of `C₋`), `c₂(1/M₀) > 0`, `b₋/M₀ < 2δ` (choice of `M₀`), `c₁₄ > 0`. -/
theorem kappa0_pos {c1 c2 c3 g13 b5 δ c14 : ℝ} {Cm Cp M0 : ℕ}
    (hE : b5 / Cp < min c1 c2 / 2) (hA1 : g13 < min c1 c2) (hA2 : b5 / Cm < c1) (hc3 : 0 < c3)
    (hA3 : b5 / (M0 * Cm) < 2 * δ) (hc14 : 0 < c14) :
    0 < kappa0 c1 c2 c3 g13 b5 δ c14 Cm Cp M0 := by
  unfold kappa0
  refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min hc3
    (lt_min (by linarith) hc14))))

theorem exp_r_mono {x y : ℝ} (r : ℕ) (h : x ≤ y) : Real.exp (x * r) ≤ Real.exp (y * r) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r))

theorem exp_mul_exp (x y : ℝ) (r : ℕ) :
    Real.exp (x * r) * Real.exp (y * r) = Real.exp ((x + y) * r) := by
  rw [← Real.exp_add]; ring_nf

/-- A term `X e^{x r} V` with `x ≤ −κ₀`, `0 ≤ V ≤ W` is at most `X e^{−κ₀ r} W`. -/
theorem bnd_exp {X x κ0 V W : ℝ} (r : ℕ) (hX : 0 ≤ X) (hx : x ≤ -κ0) (hV0 : 0 ≤ V)
    (hVW : V ≤ W) : X * Real.exp (x * r) * V ≤ X * Real.exp (-κ0 * r) * W := by
  have h1 := exp_r_mono r hx
  have h2 : 0 ≤ Real.exp (-κ0 * r) := (Real.exp_pos _).le
  calc X * Real.exp (x * r) * V ≤ X * Real.exp (-κ0 * r) * V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hX) hV0
    _ ≤ X * Real.exp (-κ0 * r) * W := mul_le_mul_of_nonneg_left hVW (mul_nonneg hX h2)

theorem card_gateSet (g : ι → Prop) :
    ((gateSet g).card : ℝ) = 3 * ∑ i, ind (g i) := by
  have : ((gateSet g).card : ℝ) = ∑ x ∈ gateSet g, (1 : ℝ) := by simp
  rw [this, gateSet_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **(N15) at one level, summed over the rows of one window** (`levels.md:227–240`), in the explicit
form `E_ν Σ_i (|A_i(r)|² + |E_i(r)|) ≤ C_{15} e^{−κ₀ r}(Z + KL(ν‖μ))`.

*Constants first.* `C_{15} = Cn15 mult C₅ C₁ C₂ C₃ C_sel C₁₃ C₁₄` and
`κ₀ = kappa0 c₁ c₂ c₃ g₁₃ b₅ δ c₁₄ C₋ C₊ M₀` are explicit functions of the constants of the named
inputs only. They do not involve the row type `ι` (the window `(m, o)`), the pivot set, `R`, `ℓ`, the
record, `μ`, `ν`, `n`, `t`, `G` or `τ`: this is U-m in the form of derivations A §7.2 and B §12.3, with
`mult` the (window-independent) number of rows per pivot at fixed `(m, o)`, including the
`≤ e^{C(1+g)}` prescriptions (`levels.md:69, 104`).

*Hypotheses* (each one named step of the source; the caps are `H_i = C₋(1 + a⁻_{v(i)})`,
`F_i = C₊(1 + a⁺_{v(i)})`, common to the slots of a pivot, `levels.md:48–53`):
* `hN5m`, `hN5p` — (N5) at pivot level, exponential form (`levels.md:55`; `n5_exp_of_poly`
  derives it from the source form); `hmult` — bounded rows per pivot;
* `hrep … hflip` — (N7) at every changed row with `r < R_i` (`levels.md:71–77`);
* `hind` — the individual row bound of (N8)+(N3) at `r ≥ A₀(1+g)` (`levels.md:69, 82, 115`;
  derivation B LV-2: this hypothesis is load-bearing);
* `hnorm1`, `hκ1C` — the norm input (N6)+(N8) at `β = 1` on `{H_i > r}`, `κ₁ ≤ C₂e^{−c₂r}`;
  `hnorm2`, `hκ2C` — the same at `β = 1/M₀` on `{H_i ≤ r ≤ M₀H_i}`, `κ₂ ≤ C₃e^{−c₃r}`
  (`levels.md:99–104, 236–237`);
* `hsel`, `hsz`, `hN13` — the A1 gate is determined by the record, its size is at most the record
  size, and (N13) for `ν` (`levels.md:203–207, 236`);
* `hS1`, `hA3pt`, `ha` — forecasts are probabilities; "a tested change at r ≥ N_g is at most a in
  magnitude except for an unretained mark", `a = e^{−δr}` (`levels.md:148, 238`);
* `hN14` — the (N14) consequence on deterministic candidate sets of size `≤ C e^{Cr}Z`
  (`levels.md:215`), for `ν`.

Side conditions `hCcand`, `hbcand` say that the (A3) candidate set fits the (N14) size class;
`hrN`, `hA0M`: `r ≥ N_g = M(1+g) + N_*` with `M ≥ A₀`. -/
theorem n15_level {P ρ : Type*} [Fintype P] [Fintype ρ] [DecidableEq ρ]
    {Cm Cp M0 : ℕ} (hCm : 0 < Cm) (hCp : 0 < Cp) (hM0 : 1 ≤ M0)
    {C5 b5 mult C1 c1 C2 c2 C3 c3 Csel C13 g13 C14 c14 Ccand bcand δ : ℝ}
    (hC5 : 0 ≤ C5) (hb5 : 0 ≤ b5) (hmult0 : 0 ≤ mult) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hC3 : 0 ≤ C3) (hCsel : 0 ≤ Csel) (hC13 : 0 ≤ C13) (hg13 : 0 ≤ g13) (hC14 : 0 ≤ C14)
    (hCcand : 3 * mult * C5 ≤ Ccand) (hbcand : b5 / (M0 * Cm) ≤ bcand)
    {g A0 M Nstar : ℕ} (hA0M : A0 ≤ M)
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0)
    (r : ℕ) (hrN : M * (1 + g) + Nstar ≤ r) {Zc : ℝ} (hZ : 0 ≤ Zc)
    (piv : ι → P) (am ap : P → ℕ∞) (R : ι → ℕ) (ell : ι → (Z → Bool) → ℕ)
    (S ξ : ι × Fin 3 → (Z → Bool) → ℝ) (c : ι × Fin 3 → Z → (Z → Bool) → ℝ)
    (L B : ι × Fin 3 → Z → ℝ) (hL : ∀ x z, 0 ≤ L x z) (hB : ∀ x z, 0 ≤ B x z)
    (ε : ι × Fin 3 → ℝ) (Rec : (Z → Bool) → ρ) (sel : ρ → ι → Prop) (sz : ρ → ℝ)
    (U : ι × Fin 3 → (Z → Bool) → Prop) {κ1 κ2 a : ℝ}
    -- (N5) and multiplicity
    (hN5m : ∀ h : ℕ, ∑ p, ind (am p ≤ (h : ℕ∞)) ≤ C5 * Real.exp (b5 * h) * Zc)
    (hN5p : ∀ h : ℕ, ∑ p, ind (ap p ≤ (h : ℕ∞)) ≤ C5 * Real.exp (b5 * h) * Zc)
    (hmult : ∀ p, ∑ i, ind (piv i = p) ≤ mult)
    -- (N7)
    (hrep : ∀ x : ι × Fin 3, r < R x.1 → ∀ σ, 0 < μ σ →
      S x σ = ∑ z, c x z σ * hbRes μ z σ + ξ x σ)
    (homit : ∀ x : ι × Fin 3, r < R x.1 → ∀ z σ, c x z (flipAt σ z) = c x z σ)
    (hc : ∀ x : ι × Fin 3, r < R x.1 → ∀ z σ, 0 < μ σ → |c x z σ| ≤ L x z)
    (hξ : ∀ x : ι × Fin 3, r < R x.1 → ∀ σ, 0 < μ σ → |ξ x σ| ≤ ε x)
    (hflip : ∀ x : ι × Fin 3, r < R x.1 → ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) →
      |S x σ - S x (flipAt σ z)| ≤ B x z)
    -- (N8)+(N3): individual rows
    (hind : ∀ x : ι × Fin 3, r < R x.1 → A0 * (1 + g) ≤ r →
      ∑ z, L x z * B x z + ε x ^ 2 ≤ C1 * Real.exp (-c1 * r))
    -- (N6)+(N8): norms at β = 1 and β = 1/M₀
    (hκ1 : 0 ≤ κ1) (hκ1C : κ1 ≤ C2 * Real.exp (-c2 * r))
    (hnorm1 : ∀ y : ι × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ gateSet (gH1 r R (fun i => capH Cm (am (piv i)))),
        ∑ x' ∈ gateSet (gH1 r R (fun i => capH Cm (am (piv i)))),
          y x * (∑ z, L x z * B x' z) * y x' ≤
        κ1 * ∑ x ∈ gateSet (gH1 r R (fun i => capH Cm (am (piv i)))), y x ^ 2)
    (hκ2 : 0 ≤ κ2) (hκ2C : κ2 ≤ C3 * Real.exp (-c3 * r))
    (hnorm2 : ∀ y : ι × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ gateSet (gA2 r R (fun i => capH Cm (am (piv i))) M0),
        ∑ x' ∈ gateSet (gA2 r R (fun i => capH Cm (am (piv i))) M0),
          y x * (∑ z, L x z * B x' z) * y x' ≤
        κ2 * ∑ x ∈ gateSet (gA2 r R (fun i => capH Cm (am (piv i))) M0), y x ^ 2)
    -- the record and (N13)
    (hsel : ∀ σ i, r < R i → ell i σ ≤ r → (r : ℕ∞) < capH Cm (am (piv i)) → sel (Rec σ) i)
    (hsz : ∀ q, ∑ i, ind (gRec r R (fun i => capH Cm (am (piv i))) sel q i) ≤ Csel * sz q)
    (hsz0 : ∀ q, 0 ≤ sz q)
    (hN13 : ∑ σ, ν σ * sz (Rec σ) + entR ν Rec ≤ C13 * Real.exp (g13 * r) * (Zc + kl ν μ))
    -- marks and (N14)
    (hS1 : ∀ x σ, |S x σ| ≤ 1) (ha0 : 0 ≤ a) (ha : a ≤ Real.exp (-δ * r))
    (hA3pt : ∀ x : ι × Fin 3, ∀ σ, r < R x.1 → M * (1 + g) + Nstar ≤ r → r < ell x.1 σ →
      |S x σ| ≤ a ∨ U x σ)
    (hN14 : ∀ I : Finset (ι × Fin 3), (I.card : ℝ) ≤ Ccand * Real.exp (bcand * r) * Zc →
      ∑ σ, ν σ * ∑ x ∈ I, ind (U x σ) ≤ C14 * Real.exp (-c14 * r) * (Zc + kl ν μ)) :
    ∑ σ, ν σ * ∑ i, (Aval r R (fun i => capH Cm (am (piv i))) ell S i σ ^ 2 +
        |Eval r R (fun i => capH Cm (am (piv i))) (fun i => capH Cp (ap (piv i))) S i σ|) ≤
      Cn15 mult C5 C1 C2 C3 Csel C13 C14 *
        Real.exp (-(kappa0 c1 c2 c3 g13 b5 δ c14 Cm Cp M0) * r) * (Zc + kl ν μ) := by
  set Hc : ι → ℕ∞ := fun i => capH Cm (am (piv i)) with hHc
  set Fc : ι → ℕ∞ := fun i => capH Cp (ap (piv i)) with hFc
  set K := kl ν μ with hKdef
  have hK0 : 0 ≤ K := kl_nonneg_of_le ν μ hν hμ hac (by rw [hμ1, hν1])
  set W := Zc + K with hW
  have hW0 : 0 ≤ W := add_nonneg hZ hK0
  set κ0 := kappa0 c1 c2 c3 g13 b5 δ c14 Cm Cp M0 with hκ0
  set γ := min c1 c2 / 2 with hγ
  set θ := Real.exp (-γ * r) with hθ
  set θi := Real.exp (γ * r) with hθi
  have hθθ : θ * θi = 1 := by rw [hθ, hθi, ← Real.exp_add]; simp
  set e1 := C1 * Real.exp (-c1 * r) with he1
  have hrA : A0 * (1 + g) ≤ r := le_trans (Nat.mul_le_mul_right _ hA0M) (le_trans
    (Nat.le_add_right _ _) hrN)
  -- the raw bound
  have raw := n15_raw μ hμ hμ1 ν hν hν1 hac r R Hc Fc ell hM0 S ξ c L B hL hB ε Rec sel U
    (e1 := e1) hκ1 hκ2 ha0 (Real.exp_pos _) hθθ hrep homit hc hξ hflip
    (fun x hx => hind x hx hrA) hnorm1 hnorm2 hsel hS1
    (fun x σ h1 h2 => hA3pt x σ h1 hrN h2)
  -- counts from (N5)
  have hCmR : (0 : ℝ) < Cm := by exact_mod_cast hCm
  have cntE : ∑ i, ind (gE r R Hc Fc i) ≤ mult * (C5 * Real.exp (b5 / Cp * r) * Zc) := by
    calc ∑ i, ind (gE r R Hc Fc i) ≤ ∑ i, ind (capH Cp (ap (piv i)) ≤ (r : ℕ∞)) :=
          sum_le_sum fun i _ => ind_mono fun h => h.2.1
      _ ≤ mult * ∑ p, ind (capH Cp (ap p) ≤ (r : ℕ∞)) :=
          rows_le_mult piv hmult (fun p => ind (capH Cp (ap p) ≤ (r : ℕ∞))) fun p => ind_nonneg _
      _ ≤ mult * (C5 * Real.exp (b5 / Cp * r) * Zc) :=
          mul_le_mul_of_nonneg_left (cap_count ap hCp hC5 hb5 hZ hN5p r) hmult0
  have cnt2 : ∑ i, ind (gA2 r R Hc M0 i) ≤ mult * (C5 * Real.exp (b5 / Cm * r) * Zc) := by
    calc ∑ i, ind (gA2 r R Hc M0 i) ≤ ∑ i, ind (capH Cm (am (piv i)) ≤ (r : ℕ∞)) :=
          sum_le_sum fun i _ => ind_mono fun h => h.2.1
      _ ≤ mult * ∑ p, ind (capH Cm (am p) ≤ (r : ℕ∞)) :=
          rows_le_mult piv hmult (fun p => ind (capH Cm (am p) ≤ (r : ℕ∞))) fun p => ind_nonneg _
      _ ≤ mult * (C5 * Real.exp (b5 / Cm * r) * Zc) :=
          mul_le_mul_of_nonneg_left (cap_count am hCm hC5 hb5 hZ hN5m r) hmult0
  have cnt3 : ∑ i, ind (gA3 r R Hc M0 i) ≤
      mult * (C5 * Real.exp (b5 / (M0 * Cm) * r) * Zc) := by
    calc ∑ i, ind (gA3 r R Hc M0 i) ≤ ∑ i, ind ((M0 : ℕ∞) * capH Cm (am (piv i)) < (r : ℕ∞)) :=
          sum_le_sum fun i _ => ind_mono fun h => h.2
      _ ≤ mult * ∑ p, ind ((M0 : ℕ∞) * capH Cm (am p) < (r : ℕ∞)) :=
          rows_le_mult piv hmult (fun p => ind ((M0 : ℕ∞) * capH Cm (am p) < (r : ℕ∞)))
            fun p => ind_nonneg _
      _ ≤ mult * (C5 * Real.exp (b5 / (M0 * Cm) * r) * Zc) :=
          mul_le_mul_of_nonneg_left (cap_count_scaled am hCm hM0 hC5 hb5 hZ hN5m r) hmult0
  -- (N14) on the (A3) candidates
  have hU : ∑ σ, ν σ * ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ) ≤
      C14 * Real.exp (-c14 * r) * W := by
    refine hN14 _ ?_
    rw [card_gateSet]
    calc 3 * ∑ i, ind (gA3 r R Hc M0 i) ≤ 3 * (mult * (C5 * Real.exp (b5 / (M0 * Cm) * r) * Zc)) :=
          by linarith
      _ = (3 * mult * C5) * Real.exp (b5 / (M0 * Cm) * r) * Zc := by ring
      _ ≤ Ccand * Real.exp (bcand * r) * Zc := by
          have h1 := exp_r_mono r hbcand
          have h2 : 0 ≤ Real.exp (b5 / (M0 * Cm) * r) := (Real.exp_pos _).le
          have h3 : 0 ≤ 3 * mult * C5 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul hCcand h1 h2 (h3.trans hCcand)) hZ
  -- the record terms
  have hEsz0 : 0 ≤ ∑ σ, ν σ * sz (Rec σ) := sum_nonneg fun σ _ => mul_nonneg (hν σ) (hsz0 _)
  have hent0 := entR_nonneg ν hν hν1 Rec
  have hEsz : ∑ σ, ν σ * sz (Rec σ) ≤ C13 * Real.exp (g13 * r) * W := by linarith
  have hEnt : entR ν Rec ≤ C13 * Real.exp (g13 * r) * W := by linarith
  have hEsel : ∑ σ, ν σ * ∑ i, ind (gRec r R Hc sel (Rec σ) i) ≤
      Csel * (C13 * Real.exp (g13 * r) * W) := by
    calc ∑ σ, ν σ * ∑ i, ind (gRec r R Hc sel (Rec σ) i) ≤ ∑ σ, ν σ * (Csel * sz (Rec σ)) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hsz _) (hν σ)
      _ = Csel * ∑ σ, ν σ * sz (Rec σ) := by
          rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
      _ ≤ Csel * (C13 * Real.exp (g13 * r) * W) := mul_le_mul_of_nonneg_left hEsz hCsel
  -- the rate inequalities
  have hk1 : κ0 ≤ min c1 c2 / 2 - b5 / Cp := by rw [hκ0, kappa0]; exact min_le_left _ _
  have hk2 : κ0 ≤ min c1 c2 - g13 := by
    rw [hκ0, kappa0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hk3 : κ0 ≤ c1 - b5 / Cm := by
    rw [hκ0, kappa0]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk4 : κ0 ≤ c3 := by
    rw [hκ0, kappa0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hk5 : κ0 ≤ 2 * δ - b5 / (M0 * Cm) := by
    rw [hκ0, kappa0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hk6 : κ0 ≤ c14 := by
    rw [hκ0, kappa0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hm1 : min c1 c2 ≤ c1 := min_le_left _ _
  have hm2 : min c1 c2 ≤ c2 := min_le_right _ _
  have hbp : 0 ≤ b5 / Cp := div_nonneg hb5 (Nat.cast_nonneg _)
  set NE := ∑ i, ind (gE r R Hc Fc i) with hNE
  set N2 := ∑ i, ind (gA2 r R Hc M0 i) with hN2
  set N3 := ∑ i, ind (gA3 r R Hc M0 i) with hN3
  set Esel := ∑ σ, ν σ * ∑ i, ind (gRec r R Hc sel (Rec σ) i) with hEseldef
  set EU := ∑ σ, ν σ * ∑ x ∈ gateSet (gA3 r R Hc M0), ind (U x σ) with hEU
  set ek := Real.exp (-κ0 * r) with hek
  have hNE0 : 0 ≤ NE := sum_nonneg fun i _ => ind_nonneg _
  have hN20 : 0 ≤ N2 := sum_nonneg fun i _ => ind_nonneg _
  have hN30 : 0 ≤ N3 := sum_nonneg fun i _ => ind_nonneg _
  have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
  have hθi0 : 0 ≤ θi := (Real.exp_pos _).le
  have he10 : 0 ≤ e1 := mul_nonneg hC1 (Real.exp_pos _).le
  have hZW : Zc ≤ W := by linarith
  have hKW : K ≤ W := by linarith
  -- the eleven terms
  have tA : θ / 2 * NE ≤ (mult * C5 / 2) * ek * W := by
    calc θ / 2 * NE ≤ θ / 2 * (mult * (C5 * Real.exp (b5 / Cp * r) * Zc)) :=
          mul_le_mul_of_nonneg_left cntE (by positivity)
      _ = (mult * C5 / 2) * (Real.exp (-γ * r) * Real.exp (b5 / Cp * r)) * Zc := by ring
      _ = (mult * C5 / 2) * Real.exp ((-γ + b5 / Cp) * r) * Zc := by rw [exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hZ hZW
  have tB : 9 * θi * e1 * NE ≤ (9 * C1 * mult * C5) * ek * W := by
    calc 9 * θi * e1 * NE ≤ 9 * θi * e1 * (mult * (C5 * Real.exp (b5 / Cp * r) * Zc)) :=
          mul_le_mul_of_nonneg_left cntE (by positivity)
      _ = (9 * C1 * mult * C5) * (Real.exp (γ * r) * Real.exp (-c1 * r) *
            Real.exp (b5 / Cp * r)) * Zc := by rw [he1]; ring
      _ = (9 * C1 * mult * C5) * Real.exp ((γ + -c1 + b5 / Cp) * r) * Zc := by
          rw [exp_mul_exp, exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hZ hZW
  have tC : 12 * θi * κ1 * K ≤ (12 * C2) * ek * W := by
    calc 12 * θi * κ1 * K ≤ 12 * θi * (C2 * Real.exp (-c2 * r)) * K := by
          have := mul_le_mul_of_nonneg_left hκ1C (by positivity : (0 : ℝ) ≤ 12 * θi)
          exact mul_le_mul_of_nonneg_right this hK0
      _ = (12 * C2) * (Real.exp (γ * r) * Real.exp (-c2 * r)) * K := by ring
      _ = (12 * C2) * Real.exp ((γ + -c2) * r) * K := by rw [exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hK0 hKW
  have tD1 : 18 * e1 * Esel ≤ (18 * C1 * Csel * C13) * ek * W := by
    calc 18 * e1 * Esel ≤ 18 * e1 * (Csel * (C13 * Real.exp (g13 * r) * W)) :=
          mul_le_mul_of_nonneg_left hEsel (by positivity)
      _ = (18 * C1 * Csel * C13) * (Real.exp (-c1 * r) * Real.exp (g13 * r)) * W := by
          rw [he1]; ring
      _ = (18 * C1 * Csel * C13) * Real.exp ((-c1 + g13) * r) * W := by rw [exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hW0 le_rfl
  have tD2 : 24 * κ1 * K ≤ (24 * C2) * ek * W := by
    calc 24 * κ1 * K ≤ 24 * (C2 * Real.exp (-c2 * r)) * K := by
          have := mul_le_mul_of_nonneg_left hκ1C (by norm_num : (0 : ℝ) ≤ 24)
          exact mul_le_mul_of_nonneg_right this hK0
      _ = (24 * C2) * Real.exp (-c2 * r) * K := by ring
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hK0 hKW
  have tD3 : 24 * κ1 * entR ν Rec ≤ (24 * C2 * C13) * ek * W := by
    calc 24 * κ1 * entR ν Rec ≤ 24 * (C2 * Real.exp (-c2 * r)) *
          (C13 * Real.exp (g13 * r) * W) := by
          have h1 := mul_le_mul_of_nonneg_left hκ1C (by norm_num : (0 : ℝ) ≤ 24)
          exact mul_le_mul h1 hEnt hent0 (by positivity)
      _ = (24 * C2 * C13) * (Real.exp (-c2 * r) * Real.exp (g13 * r)) * W := by ring
      _ = (24 * C2 * C13) * Real.exp ((-c2 + g13) * r) * W := by rw [exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hW0 le_rfl
  have tE1 : 18 * e1 * N2 ≤ (18 * C1 * mult * C5) * ek * W := by
    calc 18 * e1 * N2 ≤ 18 * e1 * (mult * (C5 * Real.exp (b5 / Cm * r) * Zc)) :=
          mul_le_mul_of_nonneg_left cnt2 (by positivity)
      _ = (18 * C1 * mult * C5) * (Real.exp (-c1 * r) * Real.exp (b5 / Cm * r)) * Zc := by
          rw [he1]; ring
      _ = (18 * C1 * mult * C5) * Real.exp ((-c1 + b5 / Cm) * r) * Zc := by rw [exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hZ hZW
  have tE2 : 24 * κ2 * K ≤ (24 * C3) * ek * W := by
    calc 24 * κ2 * K ≤ 24 * (C3 * Real.exp (-c3 * r)) * K := by
          have := mul_le_mul_of_nonneg_left hκ2C (by norm_num : (0 : ℝ) ≤ 24)
          exact mul_le_mul_of_nonneg_right this hK0
      _ = (24 * C3) * Real.exp (-c3 * r) * K := by ring
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hK0 hKW
  have tF1 : 9 * a ^ 2 * N3 ≤ (9 * mult * C5) * ek * W := by
    have ha2 : a ^ 2 ≤ Real.exp (-δ * r) * Real.exp (-δ * r) := by
      rw [← sq]; exact pow_le_pow_left₀ ha0 ha 2
    calc 9 * a ^ 2 * N3 ≤ 9 * (Real.exp (-δ * r) * Real.exp (-δ * r)) *
          (mult * (C5 * Real.exp (b5 / (M0 * Cm) * r) * Zc)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num)) cnt3 hN30 (by positivity)
      _ = (9 * mult * C5) * (Real.exp (-δ * r) * Real.exp (-δ * r) *
            Real.exp (b5 / (M0 * Cm) * r)) * Zc := by ring
      _ = (9 * mult * C5) * Real.exp ((-δ + -δ + b5 / (M0 * Cm)) * r) * Zc := by
          rw [exp_mul_exp, exp_mul_exp]
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hZ hZW
  have tF2 : 3 * EU ≤ (3 * C14) * ek * W := by
    calc 3 * EU ≤ 3 * (C14 * Real.exp (-c14 * r) * W) :=
          mul_le_mul_of_nonneg_left hU (by norm_num)
      _ = (3 * C14) * Real.exp (-c14 * r) * W := by ring
      _ ≤ _ := bnd_exp r (by positivity) (by linarith) hW0 le_rfl
  have hfin : Cn15 mult C5 C1 C2 C3 Csel C13 C14 * ek * W =
      (mult * C5 / 2) * ek * W + (9 * C1 * mult * C5) * ek * W + (12 * C2) * ek * W +
      (18 * C1 * Csel * C13) * ek * W + (24 * C2) * ek * W + (24 * C2 * C13) * ek * W +
      (18 * C1 * mult * C5) * ek * W + (24 * C3) * ek * W + (9 * mult * C5) * ek * W +
      (3 * C14) * ek * W := by unfold Cn15; ring
  rw [hfin]
  have raw' : ∑ σ, ν σ * ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|) ≤
      θ / 2 * NE + 9 * θi * e1 * NE + 12 * θi * κ1 * K + 18 * e1 * Esel + 24 * κ1 * K +
      24 * κ1 * entR ν Rec + 18 * e1 * N2 + 24 * κ2 * K + 9 * a ^ 2 * N3 + 3 * EU := by
    have := raw
    linarith
  linarith

/-! ### Low levels, windows, and the (N17) level part -/

theorem dlev_abs_le (S : ι × Fin 3 → (Z → Bool) → ℝ) (hS1 : ∀ x σ, |S x σ| ≤ 1) (i : ι)
    (σ : Z → Bool) : |Dlev S i σ| ≤ 3 := by
  unfold Dlev
  calc |∑ k : Fin 3, S (i, k) σ| ≤ ∑ k : Fin 3, |S (i, k) σ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (1 : ℝ) := sum_le_sum fun k _ => hS1 (i, k) σ
    _ = 3 := by simp

/-- **(N15) at low levels by the counts alone** (`levels.md:233, 240`: "For the unshifted forecast use
g = 1, when (N15) holds at all levels by increasing C"; "For g = 1, r < N₁ the static event ℓ ≤ r < R_i
is impossible and the counts (N5) alone suffice"). Hypothesis `hlow`: no retained level through `r`
(`r < ℓ`), as for `r < N₁ ≤ ℓ`. Then, for every law `ν`,
`E_ν Σ_i (A_i(r)² + |E_i(r)|) ≤ mult C₅(9e^{b₋r} + 3e^{b₊r}) Z`. -/
theorem n15_low {P : Type*} [Fintype P] {Cm Cp : ℕ} (hCm : 0 < Cm) (hCp : 0 < Cp)
    {C5 b5 mult Zc : ℝ} (hC5 : 0 ≤ C5) (hb5 : 0 ≤ b5) (hmult0 : 0 ≤ mult) (hZ : 0 ≤ Zc)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (r : ℕ) (piv : ι → P) (am ap : P → ℕ∞) (R : ι → ℕ) (ell : ι → (Z → Bool) → ℕ)
    (S : ι × Fin 3 → (Z → Bool) → ℝ)
    (hN5m : ∀ h : ℕ, ∑ p, ind (am p ≤ (h : ℕ∞)) ≤ C5 * Real.exp (b5 * h) * Zc)
    (hN5p : ∀ h : ℕ, ∑ p, ind (ap p ≤ (h : ℕ∞)) ≤ C5 * Real.exp (b5 * h) * Zc)
    (hmult : ∀ p, ∑ i, ind (piv i = p) ≤ mult)
    (hS1 : ∀ x σ, |S x σ| ≤ 1) (hlow : ∀ i σ, r < R i → r < ell i σ) :
    ∑ σ, ν σ * ∑ i, (Aval r R (fun i => capH Cm (am (piv i))) ell S i σ ^ 2 +
        |Eval r R (fun i => capH Cm (am (piv i))) (fun i => capH Cp (ap (piv i))) S i σ|) ≤
      mult * C5 * (9 * Real.exp (b5 / Cm * r) + 3 * Real.exp (b5 / Cp * r)) * Zc := by
  set Hc : ι → ℕ∞ := fun i => capH Cm (am (piv i))
  set Fc : ι → ℕ∞ := fun i => capH Cp (ap (piv i))
  have hpt : ∀ σ, ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|) ≤
      ∑ i, (9 * ind (Hc i ≤ (r : ℕ∞)) + 3 * ind (Fc i ≤ (r : ℕ∞))) := by
    intro σ
    refine sum_le_sum fun i _ => ?_
    have hD := dlev_abs_le S hS1 i σ
    have hD2 : Dlev S i σ ^ 2 ≤ 9 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Dlev S i σ)]
    unfold Aval Eval
    by_cases h1 : r < R i
    · have hl : ¬ ell i σ ≤ r := not_le.2 (hlow i σ h1)
      rw [ind_true h1, ind_false hl]
      have hA : (1 * (0 - ind (Hc i ≤ (r : ℕ∞))) * Dlev S i σ) ^ 2 ≤ 9 * ind (Hc i ≤ (r : ℕ∞)) := by
        by_cases hH : Hc i ≤ (r : ℕ∞)
        · rw [ind_true hH]; nlinarith
        · rw [ind_false hH]; simp
      have hE : |-(1 * ind (Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i)) * Dlev S i σ| ≤
          3 * ind (Fc i ≤ (r : ℕ∞)) := by
        rw [abs_mul, abs_neg, one_mul, abs_of_nonneg (ind_nonneg _)]
        have := ind_mono (p := Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i) (q := Fc i ≤ (r : ℕ∞))
          (fun h => h.1)
        nlinarith [ind_nonneg (Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i), abs_nonneg (Dlev S i σ)]
      linarith
    · rw [ind_false h1]; simp only [zero_mul, neg_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      nlinarith [ind_nonneg (Hc i ≤ (r : ℕ∞)), ind_nonneg (Fc i ≤ (r : ℕ∞))]
  have cH : ∑ i, ind (Hc i ≤ (r : ℕ∞)) ≤ mult * (C5 * Real.exp (b5 / Cm * r) * Zc) :=
    (rows_le_mult piv hmult (fun p => ind (capH Cm (am p) ≤ (r : ℕ∞))) fun p => ind_nonneg _).trans
      (mul_le_mul_of_nonneg_left (cap_count am hCm hC5 hb5 hZ hN5m r) hmult0)
  have cF : ∑ i, ind (Fc i ≤ (r : ℕ∞)) ≤ mult * (C5 * Real.exp (b5 / Cp * r) * Zc) :=
    (rows_le_mult piv hmult (fun p => ind (capH Cp (ap p) ≤ (r : ℕ∞))) fun p => ind_nonneg _).trans
      (mul_le_mul_of_nonneg_left (cap_count ap hCp hC5 hb5 hZ hN5p r) hmult0)
  have hdet : ∑ i, (9 * ind (Hc i ≤ (r : ℕ∞)) + 3 * ind (Fc i ≤ (r : ℕ∞))) ≤
      mult * C5 * (9 * Real.exp (b5 / Cm * r) + 3 * Real.exp (b5 / Cp * r)) * Zc := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]; nlinarith
  calc ∑ σ, ν σ * ∑ i, (Aval r R Hc ell S i σ ^ 2 + |Eval r R Hc Fc S i σ|)
      ≤ ∑ σ, ν σ * (mult * C5 * (9 * Real.exp (b5 / Cm * r) + 3 * Real.exp (b5 / Cp * r)) * Zc) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ((hpt σ).trans hdet) (hν σ)
    _ = _ := by rw [← sum_mul, hν1, one_mul]

/-- Low levels in the `e^{−κr}` form: for `r ≤ N`, `e^{br} ≤ e^{(b+κ)N} e^{−κr}` (`levels.md:233`,
"by increasing C"; derivation B §10 "Level-uniform C"). -/
theorem low_level_const {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) {r N : ℕ} (hrN : r ≤ N) :
    Real.exp (b * r) ≤ Real.exp ((b + κ) * N) * Real.exp (-κ * r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : (r : ℝ) ≤ N := by exact_mod_cast hrN
  nlinarith

/-- **U-m, the window sum of (N15)** (`levels.md:253–255`; derivation A R-L2, derivation B LV-4): if
every window `(m, o)` (with `m + c₀` offsets at length `m`) satisfies the per-window (N15) bound with
**the same** `C₁₅` and `κ₀` — as `n15_level` provides, its constants being window-free — then the
`e^{−b₀m}`-weighted sum over all windows is bounded by `C₁₅(q/(1−q)² + c₀/(1−q))e^{−κ₀r}(Z + K)`,
`q = e^{−b₀}`, with `K` counted once and no dependence on the number `N` of window lengths. The weight
is necessary: see `windows_unweighted` in `Probe3LEVELSToy`. -/
theorem n15_windows (X : ℕ → ℕ → ℝ) (N c0 r : ℕ) {b0 C15 κ0 Zc K : ℝ} (hb0 : 0 < b0)
    (hC15 : 0 ≤ C15) (hW : 0 ≤ Zc + K)
    (hX : ∀ m o, X m o ≤ C15 * Real.exp (-κ0 * r) * (Zc + K)) :
    ∑ m ∈ range N, ∑ o ∈ range (m + c0), Real.exp (-b0 * m) * X m o ≤
      C15 * (Real.exp (-b0) / (1 - Real.exp (-b0)) ^ 2 + c0 / (1 - Real.exp (-b0))) *
        Real.exp (-κ0 * r) * (Zc + K) := by
  have h := window_weight_sum X N c0 hb0
    (mul_nonneg (mul_nonneg hC15 (Real.exp_pos _).le) hW) hX
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **The (N17) level part from (N15)** (`levels.md:255`): the per-level bound of `n15_level` (and
`n15_low` at low levels), required for **every** law `ν` and every level `r < R`, gives through
Lemma BK (`bk_level_sum`) `log E_μ exp(c Σ_i Σ_{r<R} e^{κ′r}(A_i(r)² + |E_i(r)|)) ≤ Z` with
`c = (1 − e^{−(κ−κ′)})/C`, uniformly in the number of rows and levels. The nested changes `S r` may
depend on the level. -/
theorem n17_from_n15 (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (R : ι → ℕ) (Hc Fc : ι → ℕ∞) (ell : ι → (Z → Bool) → ℕ)
    (S : ℕ → ι × Fin 3 → (Z → Bool) → ℝ) (Rmax : ℕ) {C κ κ' Zc : ℝ} (hC : 0 < C)
    (hκκ : κ' < κ) (hZ : 0 ≤ Zc)
    (hlev : ∀ ν : (Z → Bool) → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 → (∀ σ, μ σ = 0 → ν σ = 0) →
      ∀ r < Rmax, ∑ σ, ν σ * ∑ i, (Aval r R Hc ell (S r) i σ ^ 2 + |Eval r R Hc Fc (S r) i σ|) ≤
        C * Real.exp (-κ * r) * (Zc + kl ν μ)) :
    Real.log (∑ σ, μ σ * Real.exp ((1 - Real.exp (-(κ - κ'))) / C *
      ∑ i, ∑ r ∈ range Rmax, Real.exp (κ' * r) *
        (Aval r R Hc ell (S r) i σ ^ 2 + |Eval r R Hc Fc (S r) i σ|))) ≤ Zc :=
  bk_level_sum μ hμ hμ1
    (fun i r σ => Aval r R Hc ell (S r) i σ ^ 2 + |Eval r R Hc Fc (S r) i σ|) Rmax hC hκκ hZ hlev

end Gates

end CritFPTAS.Probe3LEVELS
