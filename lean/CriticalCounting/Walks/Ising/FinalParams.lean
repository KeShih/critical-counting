import CriticalCounting.Walks.Ising.FinalDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Walks/Ising/FinalParams: the parameter choice, rational answers, clipping and the product

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.2, last
two paragraphs (TeX lines ~181–185):

> Put `m = |E(G)|`. For each insertion take
>   `ξ = (ε / (16 d² N A (m+1)))^{d+1},   M ≥ 4 d² D / ξ,   (1 − 1/d)^{2J} ≤ ξ/4`.
> Then `η ≤ √ξ` and the insertion error is at most `ε/(8(m+1))`. The least such `M` is polynomial
> and the least `J` logarithmic in `(n+2)/ε`. Clip each ratio to the original interval and
> multiply. Its lower endpoint is at least `1/2`, so the absolute log error is at most `ε/4`,
> sufficient for relative error `ε`.

## Main results

* `card_dart`, `card_port`, `turnCount_le`: `D = dartCount n m Δ`, `N = portCount n Δ` and
  `A ≤ turnBound n m Δ = D²` for the port expansion.
* `cast_ansQ`, `cast_mansQ`: the rational answers of `FinalDefs.lean` cast to the real answers
  `Lists.ans`, `Lists.mans` of the table.
* The paper's two inequalities for the closed forms `Mpar`, `Jpar` of `FinalDefs.lean`:
  `Mpar_ge` (`M ≥ 4 d² D / ξ`) and `Jpar_pow_le` (`(1 − 1/d)^{2J} ≤ ξ/4`), with
  `ξ = (ε / errDen)^{d+1}`.
* **`eta_pow_le`**: `η = (1 − 1/d)^J + d √(D/M)` satisfies `η ≤ √ξ`, hence
  `η^{2/(d+1)} ≤ ε / errDen = ε / (16 d² N A (m+1))`.
* **`insertion_budget`**: `2 d² N' A' η^{2/(d+1)} ≤ ε / (8 (m+1))` whenever `N' ≤ N`, `A' ≤ A`.
* `abs_clip_sub_le`: clipping to an interval containing the exact ratio does not increase the
  error.
* **`abs_prod_sub_one_le`** and `prod_rel_err`: if every factor is within `u` of `1` and
  `m u ≤ 1/4`, the product is within `(1 + u)^m − 1 ≤ (4/3) m u` of `1`.

## Deviations

* The paper bounds the product through logarithms ("the absolute log error is at most `ε/4`").
  We bound `|∏ c_k − 1| ≤ (1 + u)^m − 1 ≤ m u / (1 − m u)` directly (Bernoulli), with
  `u = 2 · ε/(8(m+1))`; the result `≤ ε/3` is the same order and implies the paper's `≤ ε`.
* `(1 − 1/d)^d ≤ e^{−1} ≤ 1/2` is used to turn the closed form `J = d · L` into `4^{−L}`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Final

open Lists Table

/-! ### Counting ports, darts and turns -/

theorem card_dart (n m Δ : ℕ) : Fintype.card (XDart (Fin n) (Fin m) Δ) = dartCount n m Δ := by
  simp only [XDart, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool,
    dartCount]
  ring

theorem card_port (n Δ : ℕ) : Fintype.card (Fin n × Fin Δ) = portCount n Δ := by
  simp [portCount]

theorem turnCount_le {V D : Type*} [Fintype D] [DecidableEq D] (N : TurnNet V D ℝ) :
    N.turnCount ≤ Fintype.card D ^ 2 := by
  unfold TurnNet.turnCount
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_prod, sq]

/-! ### Rational answers -/

section Answers

variable {V D : Type*} [DecidableEq V] [Fintype D] [DecidableEq D]

theorem cast_ansQ (N : TurnNet V D ℚ) (L : SList D) (S : Finset V) (e : D) :
    ((ansQ N L S e : ℚ) : ℝ) = ans N L S e := by
  induction L with
  | nil => simp [ansQ]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [ansQ, ans_cons]
    split_ifs with h1 h2
    · subst h2; cases σ <;> simp [sgnK, sgn]
    · simp [h2]
    · exact ih

theorem cast_mansQ (N : TurnNet V D ℚ) (m : Mix D) (S : Finset V) (e : D) :
    ((mansQ N m S e : ℚ) : ℝ) = mans N m S e := by
  unfold mansQ mans
  rw [list_sum_apply, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [cast_ansQ]

end Answers

/-! ### The parameters -/

variable {n m Δ : ℕ} {ε : ℚ}

theorem errDen_pos (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) : 0 < errDen n m Δ := by
  have h1 : 0 < Δ - 1 := by omega
  have h2 : 0 < portCount n Δ := Nat.mul_pos (by omega) (by omega)
  have h3 : 0 < dartCount n m Δ := by
    unfold dartCount
    have : 0 < n * (Δ - 1) := Nat.mul_pos (by omega) h1
    omega
  unfold errDen turnBound
  positivity

theorem le_kPar : ((errDen n m Δ : ℝ) / ε) ≤ kPar n m Δ ε := by
  have h := Nat.le_ceil ((errDen n m Δ : ℚ) / ε)
  have h' : (((errDen n m Δ : ℚ) / ε : ℚ) : ℝ) ≤ ((⌈(errDen n m Δ : ℚ) / ε⌉₊ : ℕ) : ℚ) := by
    exact_mod_cast h
  simpa [kPar] using h'

theorem kPar_pos (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) : 0 < kPar n m Δ ε := by
  have h1 : (0 : ℝ) < (errDen n m Δ : ℝ) / ε := by
    have := errDen_pos (m := m) hn hΔ
    positivity
  have h2 := (le_kPar (n := n) (m := m) (Δ := Δ) (ε := ε))
  exact_mod_cast h1.trans_le h2

theorem Mpar_pos (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) : 1 ≤ Mpar n m Δ ε := by
  have h1 : 0 < Δ - 1 := by omega
  have h3 : 0 < dartCount n m Δ := by
    unfold dartCount
    have : 0 < n * (Δ - 1) := Nat.mul_pos (by omega) h1
    omega
  have := kPar_pos (m := m) hn hΔ hε
  unfold Mpar
  have : 0 < 4 * (Δ - 1) ^ 2 * dartCount n m Δ * kPar n m Δ ε ^ Δ := by positivity
  omega

/-- `4 kPar^Δ ≤ 4^L` with `L = Lpar`. -/
theorem four_kPar_pow_le : 4 * kPar n m Δ ε ^ Δ ≤ 4 ^ Lpar n m Δ ε := by
  have hK : kPar n m Δ ε < 2 ^ (Nat.log 2 (kPar n m Δ ε) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h1 : kPar n m Δ ε ^ Δ ≤ (2 ^ (Nat.log 2 (kPar n m Δ ε) + 1)) ^ Δ :=
    Nat.pow_le_pow_left hK.le Δ
  have h2 : (2 ^ (Nat.log 2 (kPar n m Δ ε) + 1)) ^ Δ ≤
      4 ^ (Δ * (Nat.log 2 (kPar n m Δ ε) + 1)) := by
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_left (by norm_num) _
  calc 4 * kPar n m Δ ε ^ Δ ≤ 4 * 4 ^ (Δ * (Nat.log 2 (kPar n m Δ ε) + 1)) :=
        Nat.mul_le_mul_left 4 (h1.trans h2)
    _ = 4 ^ Lpar n m Δ ε := by rw [Lpar, pow_add, pow_one]

/-- `(1 − 1/d)^d ≤ 1/2` for `d ≥ 1` (via `1 − x ≤ e^{−x}` and `e ≥ 2`). -/
theorem one_sub_inv_pow_le_half {d : ℕ} (hd : 1 ≤ d) : (1 - 1 / (d : ℝ)) ^ d ≤ 1 / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd0]; exact_mod_cast hd
  have h1 : 1 - 1 / (d : ℝ) ≤ Real.exp (-(1 / (d : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (d : ℝ)))
    linarith
  have h2 : (1 - 1 / (d : ℝ)) ^ d ≤ Real.exp (-(1 / (d : ℝ))) ^ d := pow_le_pow_left₀ h0 h1 d
  rw [← Real.exp_nat_mul] at h2
  have h3 : (d : ℝ) * -(1 / (d : ℝ)) = -1 := by field_simp
  rw [h3, Real.exp_neg] at h2
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  refine h2.trans ?_
  rw [one_div]
  exact inv_anti₀ (by norm_num) h4

/-- The real number `θ = ε / errDen`, so that `ξ = θ^{d+1} = θ^Δ`. -/
noncomputable def theta (n m Δ : ℕ) (ε : ℚ) : ℝ := (ε : ℝ) / errDen n m Δ

theorem theta_pos (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) : 0 < theta n m Δ ε := by
  have := errDen_pos (m := m) hn hΔ
  unfold theta
  have : (0 : ℝ) < ε := by exact_mod_cast hε
  positivity

/-- `1 / kPar ≤ θ`. -/
theorem inv_kPar_le (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) :
    1 / (kPar n m Δ ε : ℝ) ≤ theta n m Δ ε := by
  have hden : (0 : ℝ) < errDen n m Δ := by exact_mod_cast errDen_pos (m := m) hn hΔ
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hK := le_kPar (n := n) (m := m) (Δ := Δ) (ε := ε)
  have hq : (0 : ℝ) < (errDen n m Δ : ℝ) / ε := by positivity
  calc 1 / (kPar n m Δ ε : ℝ) ≤ 1 / ((errDen n m Δ : ℝ) / ε) :=
        one_div_le_one_div_of_le hq hK
    _ = theta n m Δ ε := by unfold theta; field_simp

/-- `1 / (4 kPar^Δ) ≤ ξ/4` with `ξ = θ^Δ`. -/
theorem inv_four_kPar_pow_le (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) :
    1 / (4 * (kPar n m Δ ε : ℝ) ^ Δ) ≤ theta n m Δ ε ^ Δ / 4 := by
  have hK : (0 : ℝ) < kPar n m Δ ε := by exact_mod_cast kPar_pos (m := m) hn hΔ hε
  have h := pow_le_pow_left₀ (by positivity) (inv_kPar_le (m := m) hn hΔ hε) Δ
  rw [one_div_pow] at h
  calc 1 / (4 * (kPar n m Δ ε : ℝ) ^ Δ) = (1 / (kPar n m Δ ε : ℝ) ^ Δ) / 4 := by
        field_simp
    _ ≤ theta n m Δ ε ^ Δ / 4 := by gcongr

/-- **The paper's `M ≥ 4 d² D / ξ`** for `M = Mpar`. -/
theorem Mpar_ge (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) :
    4 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * dartCount n m Δ / theta n m Δ ε ^ Δ ≤ Mpar n m Δ ε := by
  have hK : (0 : ℝ) < kPar n m Δ ε := by exact_mod_cast kPar_pos (m := m) hn hΔ hε
  have hθ := theta_pos (m := m) hn hΔ hε
  have h := inv_four_kPar_pow_le (m := m) hn hΔ hε
  have hc : (0 : ℝ) ≤ 4 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * dartCount n m Δ := by positivity
  have hθΔ : 0 < theta n m Δ ε ^ Δ := pow_pos hθ Δ
  have hKΔ : (0 : ℝ) < (kPar n m Δ ε : ℝ) ^ Δ := pow_pos hK Δ
  have h' : 1 / theta n m Δ ε ^ Δ ≤ (kPar n m Δ ε : ℝ) ^ Δ := by
    rw [div_le_iff₀ hθΔ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h
    linarith
  calc 4 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * dartCount n m Δ / theta n m Δ ε ^ Δ
      = 4 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * dartCount n m Δ * (1 / theta n m Δ ε ^ Δ) := by ring
    _ ≤ 4 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * dartCount n m Δ * (kPar n m Δ ε : ℝ) ^ Δ :=
        mul_le_mul_of_nonneg_left h' hc
    _ = Mpar n m Δ ε := by unfold Mpar; push_cast; ring

/-- **The paper's `(1 − 1/d)^{2J} ≤ ξ/4`** for `J = Jpar`. -/
theorem Jpar_pow_le (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) :
    (1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ (2 * Jpar n m Δ ε) ≤ theta n m Δ ε ^ Δ / 4 := by
  have hd : 1 ≤ Δ - 1 := by omega
  have hd0 : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Δ - 1 by omega)
  have h0 : 0 ≤ 1 - 1 / ((Δ - 1 : ℕ) : ℝ) := by
    rw [sub_nonneg, div_le_one hd0]; exact_mod_cast hd
  have hhalf := one_sub_inv_pow_le_half hd
  have e1 : (1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ (2 * Jpar n m Δ ε) =
      ((1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ (Δ - 1)) ^ (2 * Lpar n m Δ ε) := by
    rw [← pow_mul, Jpar]
    congr 1
    ring
  have e2 : ((1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ (Δ - 1)) ^ (2 * Lpar n m Δ ε) ≤
      (1 / 2 : ℝ) ^ (2 * Lpar n m Δ ε) :=
    pow_le_pow_left₀ (pow_nonneg h0 _) hhalf _
  have e3 : (1 / 2 : ℝ) ^ (2 * Lpar n m Δ ε) = 1 / (4 : ℝ) ^ Lpar n m Δ ε := by
    have : (1 / 2 : ℝ) ^ (2 * Lpar n m Δ ε) = (1 / 4) ^ Lpar n m Δ ε := by
      rw [pow_mul]; norm_num
    rw [this, one_div_pow]
  have hK : (0 : ℝ) < kPar n m Δ ε := by exact_mod_cast kPar_pos (m := m) hn hΔ hε
  have e4 : 1 / (4 : ℝ) ^ Lpar n m Δ ε ≤ 1 / (4 * (kPar n m Δ ε : ℝ) ^ Δ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast four_kPar_pow_le (n := n) (m := m) (Δ := Δ) (ε := ε)
  rw [e1]
  exact e2.trans (e3.le.trans (e4.trans (inv_four_kPar_pow_le (m := m) hn hΔ hε)))

/-- **`η ≤ √ξ`, hence `η^{2/(d+1)} ≤ ε / errDen`.** Here
`η = (1 − 1/d)^J + d √(D/M)` with the closed forms `J = Jpar`, `M = Mpar`, `D = dartCount`. -/
theorem eta_pow_le (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) :
    ((1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ Jpar n m Δ ε +
        ((Δ - 1 : ℕ) : ℝ) * √((dartCount n m Δ : ℝ) / Mpar n m Δ ε)) ^
      ((2 : ℝ) / (((Δ - 1 : ℕ) : ℝ) + 1)) ≤ (ε : ℝ) / errDen n m Δ := by
  set d : ℝ := ((Δ - 1 : ℕ) : ℝ) with hddef
  set θ := theta n m Δ ε with hθdef
  have hθ : 0 < θ := theta_pos (m := m) hn hΔ hε
  have hd0 : (0 : ℝ) < d := by rw [hddef]; exact_mod_cast (show 0 < Δ - 1 by omega)
  have h0 : 0 ≤ 1 - 1 / d := by
    rw [sub_nonneg, div_le_one hd0, hddef]; exact_mod_cast (show 1 ≤ Δ - 1 by omega)
  have hM : (0 : ℝ) < Mpar n m Δ ε := by exact_mod_cast Mpar_pos (m := m) hn hΔ hε
  have hD : (0 : ℝ) ≤ dartCount n m Δ := Nat.cast_nonneg _
  have hξ : 0 ≤ θ ^ Δ / 4 := by positivity
  -- the compression part: `d √(D/M) ≤ √(ξ/4)`
  have hA : d * √((dartCount n m Δ : ℝ) / Mpar n m Δ ε) ≤ √(θ ^ Δ / 4) := by
    have hMge := Mpar_ge (m := m) hn hΔ hε
    have hsq : d ^ 2 * ((dartCount n m Δ : ℝ) / Mpar n m Δ ε) ≤ θ ^ Δ / 4 := by
      have hθΔ : 0 < θ ^ Δ := pow_pos hθ Δ
      rw [div_le_iff₀ hθΔ] at hMge
      rw [mul_div_assoc', div_le_iff₀ hM]
      nlinarith
    calc d * √((dartCount n m Δ : ℝ) / Mpar n m Δ ε)
        = √(d ^ 2 * ((dartCount n m Δ : ℝ) / Mpar n m Δ ε)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd0.le]
      _ ≤ √(θ ^ Δ / 4) := Real.sqrt_le_sqrt hsq
  -- the iteration part: `(1 − 1/d)^J ≤ √(ξ/4)`
  have hB : (1 - 1 / d) ^ Jpar n m Δ ε ≤ √(θ ^ Δ / 4) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, mul_comm]
    exact Jpar_pow_le (m := m) hn hΔ hε
  have hsplit : √(θ ^ Δ / 4) = √(θ ^ Δ) / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set η := (1 - 1 / d) ^ Jpar n m Δ ε + d * √((dartCount n m Δ : ℝ) / Mpar n m Δ ε)
  have hη0 : 0 ≤ η := by positivity
  have hηξ : η ≤ √(θ ^ Δ) := by
    have := add_le_add hB hA
    rw [hsplit] at this
    linarith
  have hd1 : d + 1 = (Δ : ℝ) := by
    rw [hddef, Nat.cast_sub (by omega : 1 ≤ Δ)]; push_cast; ring
  rw [hd1]
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  calc η ^ ((2 : ℝ) / Δ) ≤ (√(θ ^ Δ)) ^ ((2 : ℝ) / Δ) :=
        Real.rpow_le_rpow hη0 hηξ (by positivity)
    _ = θ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        have : 1 / (2 : ℝ) * (2 / Δ) = ((Δ : ℕ) : ℝ)⁻¹ := by field_simp
        rw [this, Real.pow_rpow_inv_natCast hθ.le (by omega)]
    _ = (ε : ℝ) / errDen n m Δ := rfl

/-- **The insertion budget**: `2 d² N' A' η^{2/(d+1)} ≤ ε / (8 (m+1))` whenever the number of
ports is `N' ≤ N = portCount` and the number of turns is `A' ≤ A = turnBound`. -/
theorem insertion_budget (hn : 1 ≤ n) (hΔ : 3 ≤ Δ) (hε : 0 < ε) {N' A' : ℕ}
    (hN' : N' ≤ portCount n Δ) (hA' : A' ≤ turnBound n m Δ) :
    2 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * N' * A' *
        ((1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ Jpar n m Δ ε +
          ((Δ - 1 : ℕ) : ℝ) * √((dartCount n m Δ : ℝ) / Mpar n m Δ ε)) ^
        ((2 : ℝ) / (((Δ - 1 : ℕ) : ℝ) + 1)) ≤ (ε : ℝ) / (8 * (m + 1)) := by
  have h := eta_pow_le (m := m) hn hΔ hε
  set y := ((1 - 1 / ((Δ - 1 : ℕ) : ℝ)) ^ Jpar n m Δ ε +
          ((Δ - 1 : ℕ) : ℝ) * √((dartCount n m Δ : ℝ) / Mpar n m Δ ε)) ^
        ((2 : ℝ) / (((Δ - 1 : ℕ) : ℝ) + 1))
  have hd0 : (0 : ℝ) < ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Δ - 1 by omega)
  have hden : (0 : ℝ) < errDen n m Δ := by exact_mod_cast errDen_pos (m := m) hn hΔ
  have hy0 : 0 ≤ y := by
    have : 0 ≤ (1 - 1 / ((Δ - 1 : ℕ) : ℝ)) := by
      rw [sub_nonneg, div_le_one hd0]; exact_mod_cast (show 1 ≤ Δ - 1 by omega)
    positivity
  have hN'r : (N' : ℝ) ≤ portCount n Δ := by exact_mod_cast hN'
  have hA'r : (A' : ℝ) ≤ turnBound n m Δ := by exact_mod_cast hA'
  have hNA : (N' : ℝ) * A' ≤ (portCount n Δ : ℝ) * turnBound n m Δ :=
    mul_le_mul hN'r hA'r (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < (portCount n Δ : ℝ) * turnBound n m Δ := by
    have : 0 < errDen n m Δ := errDen_pos (m := m) hn hΔ
    unfold errDen at this
    have h1 : 0 < portCount n Δ * turnBound n m Δ := by
      rcases Nat.eq_zero_or_pos (portCount n Δ * turnBound n m Δ) with h0 | h0
      · exfalso
        have : 16 * (Δ - 1) ^ 2 * portCount n Δ * turnBound n m Δ * (m + 1) = 0 := by
          rw [show 16 * (Δ - 1) ^ 2 * portCount n Δ * turnBound n m Δ * (m + 1) =
            16 * (Δ - 1) ^ 2 * (portCount n Δ * turnBound n m Δ) * (m + 1) by ring, h0]
          simp
        omega
      · exact h0
    exact_mod_cast h1
  have hP : (portCount n Δ : ℝ) ≠ 0 := fun h => by
    rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hT : (turnBound n m Δ : ℝ) ≠ 0 := fun h => by
    rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hcast : (errDen n m Δ : ℝ) =
      16 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * ((portCount n Δ : ℝ) * turnBound n m Δ) * (m + 1) := by
    unfold errDen; push_cast; ring
  calc 2 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * N' * A' * y
      = 2 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * ((N' : ℝ) * A') * y := by ring
    _ ≤ 2 * ((Δ - 1 : ℕ) : ℝ) ^ 2 * ((portCount n Δ : ℝ) * turnBound n m Δ) *
          ((ε : ℝ) / errDen n m Δ) := by
        gcongr
    _ = (ε : ℝ) / (8 * (m + 1)) := by
        rw [hcast]
        field_simp
        ring

/-! ### Clipping -/

theorem cast_clip (d : ℕ) (r : ℚ) :
    ((clip d r : ℚ) : ℝ) = max (1 - 1 / (d : ℝ)) (min (1 + 1 / (d : ℝ)) (r : ℝ)) := by
  simp [clip, Rat.cast_max, Rat.cast_min]

/-- Clipping to an interval containing `R` does not increase the distance to `R`. -/
theorem abs_clip_sub_le {lo hi R r : ℝ} (hlo : lo ≤ R) (hhi : R ≤ hi) :
    |max lo (min hi r) - R| ≤ |r - R| := by
  rcases le_total r hi with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total lo r with h2 | h2
    · exact le_of_eq (by rw [max_eq_right h2])
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left h1, max_eq_right (hlo.trans hhi)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem le_clip (lo hi r : ℝ) : lo ≤ max lo (min hi r) := le_max_left _ _

/-! ### The product -/

/-- If every factor is within `u` of `1`, the product is within `(1 + u)^{|s|} − 1` of `1`. -/
theorem abs_prod_sub_one_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i ∈ s, |c i - 1| ≤ u) : |∏ i ∈ s, c i - 1| ≤ (1 + u) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have h1 := hc a (mem_insert_self a s)
    have h2 := ih fun i hi => hc i (mem_insert_of_mem hi)
    have hca : |c a| ≤ 1 + u := by
      have := abs_sub_abs_le_abs_sub (c a) 1
      rw [abs_one] at this
      linarith
    have key : c a * ∏ i ∈ s, c i - 1 = c a * (∏ i ∈ s, c i - 1) + (c a - 1) := by ring
    rw [key]
    calc |c a * (∏ i ∈ s, c i - 1) + (c a - 1)|
        ≤ |c a| * |∏ i ∈ s, c i - 1| + |c a - 1| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
      _ ≤ (1 + u) * ((1 + u) ^ s.card - 1) + u := by
          gcongr
      _ = (1 + u) ^ (s.card + 1) - 1 := by ring

/-- `(1 + u)^m − 1 ≤ m u / (1 − m u)` for `0 ≤ u` and `m u < 1` (Bernoulli). -/
theorem one_add_pow_sub_one_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) :
    (1 + u) ^ m - 1 ≤ (m : ℝ) * u / (1 - m * u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hpos : 0 < 1 - (m : ℝ) * u := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu1 : u ≤ 1 := by nlinarith
  have hb : 1 + (m : ℝ) * (-u) ≤ (1 + -u) ^ m := one_add_mul_le_pow (by linarith) m
  have hprod : (1 + u) ^ m * (1 - u) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h1 : (1 + u) ^ m * (1 - (m : ℝ) * u) ≤ 1 := by
    have h' : 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
      have e : (1 : ℝ) + -u = 1 - u := by ring
      rw [e] at hb
      linarith
    calc (1 + u) ^ m * (1 - (m : ℝ) * u) ≤ (1 + u) ^ m * (1 - u) ^ m :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ 1 := hprod
  rw [le_div_iff₀ hpos]
  nlinarith [h1]

/-- **The product of `m` factors each within `u` of `1`, with `m u ≤ 1/4`, is within `(4/3) m u`
of `1`.** -/
theorem prod_rel_err {ι : Type*} (s : Finset ι) (c : ι → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i ∈ s, |c i - 1| ≤ u) (hsu : (s.card : ℝ) * u ≤ 1 / 4) :
    |∏ i ∈ s, c i - 1| ≤ 4 / 3 * ((s.card : ℝ) * u) := by
  refine (abs_prod_sub_one_le s c hu hc).trans ?_
  refine (one_add_pow_sub_one_le s.card hu (by linarith)).trans ?_
  have hpos : (3 : ℝ) / 4 ≤ 1 - (s.card : ℝ) * u := by linarith
  have h0 : 0 ≤ (s.card : ℝ) * u := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Final

end CriticalCounting.Walks.Ising
