import CriticalCounting.Walks.HardCore.CheckAux

/-!
# Walks/HardCore/Check: the four-moment check (3.9)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2
"Checking a nonlinear update with four moments":

> For either `ω = µ_t, ν_t` let `m_ω` be the maximum of `‖E_{i,j}‖_{2,ω}`. Then
>   `‖p − F(q)‖_{2,ω} ≤ 2(d+1)τ + 10(d+1)J² m_ω`.                                      (3.9)
>
> To prove this, multiply (3.8) by `x_i^j/j!` and sum in `j`. ... Accumulating the errors gives
>   `‖(S(p) − b₀ ∏_i C(q_i)^{-1})/C(p)‖_{2,ω} ≤ 2(d+1)J m_ω`.
> For `|p| ≤ 2`, use `C(p) < 4`, both polynomial estimates and the 1-Lipschitz property of
> `asinh`. For `|p| > 2`, `|S(p)| ≥ 10/3` and `|S(p)|/C(p) ≥ |p|/J` term by term. Since `b₀ ≤ 2`,
> the absolute fraction on the left is then at least `2|p|/(5J)`, while `|p − F(q)| ≤ 2|p|`.
> These pointwise bounds prove (3.9).

## Main results

* `Check.abs_sub_angF_le` — the pointwise final step:
  `|p − F(q)| ≤ 2(d+1)τ + 5J · |S(p) − b₀ ∏ C(q_i)^{-1}|/C(p)`.
* `Check.pointwise_check` — pointwise (3.9): `|p − F(q)| ≤ 2(d+1)τ + 10J ∑_{i,j} |E_{i,j}|`.
* `checkBound_mass` : `CheckBoundMass d m τ` — (3.9) for an **arbitrary** finite nonnegative
  weight, with the `τ`-term multiplied by `√(ω(Ω))`:
  `‖p − F(q)‖_{2,ω} ≤ 2(d+1)τ √(∑_o ω_o) + 10(d+1)J² M`.
* `checkBound_sub` : `CheckBoundSub d m τ` — exactly the shared statement `CheckBound` of
  `Rows.lean` with the additional hypothesis `∑_o ω_o ≤ 1` (the paper's `µ_t`, `ν_t` are
  subprobabilities: "finite positive samples `ν_t` of live histories of total mass at most one",
  "`µ_t` the live subprobability").

## Deviations / issues

* **The shared statement `CheckBound` (Rows.lean) is false as stated**: it quantifies over all
  nonnegative weights `ω` without the mass bound `∑ ω ≤ 1`, while the term `2(d+1)τ` does not
  scale with `ω`.  `CheckCounter.lean` proves `¬ CheckBound d m τ` for **every** `d ≥ 2`, `m` and
  `τ ≥ 0` (`not_checkBound_general`: all residuals vanish, `p − F(q)` is a nonzero constant, and
  the weight is a large point mass), and the concrete `¬ CheckBound 2 10 (1/10)`.  So any
  theorem assuming `CheckBound d m τ` (with `τ ≥ 0`) is vacuous.  The paper is fine (its `ω` are
  subprobabilities); the corrected statement is `CheckBoundSub` (proved here, `checkBound_sub`).
* The hypothesis `τ < 1/2` of the brief is not needed.
* For `|p| ≤ 2` we use `C(p) ≤ cosh 2 < 8 ≤ 5J` instead of the paper's `C(p) < 4`; the final
  constant `10(d+1)J²` is the paper's.
* Zero-based rows as in `Rows.lean`.
-/

open Finset Real
open scoped Nat

namespace CriticalCounting.Walks.HardCore

open CriticalCounting

/-- **(3.9) for subprobabilities** (the corrected form of `CheckBound`): identical to
`CheckBound d m τ` of `Rows.lean` except for the extra hypothesis `∑ o, ω o ≤ 1`. -/
def CheckBoundSub (d m : ℕ) (τ : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (ω : Ω → ℝ), (∀ o, 0 ≤ ω o) → ∑ o, ω o ≤ 1 →
  ∀ (b₀ M : ℝ), 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ τ →
  ∀ (x : Fin (d + 1) → Ω → ℝ) (u : Fin (d + 1) → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ),
    (∀ o, b 0 o = b₀) →
    (∀ i o, u i 0 o = b i o) →
    (∀ i o, u i (2 * m + 1) o = if i = Fin.last d then 1 else 0) →
    (∀ i, ∀ j < 2 * m + 1,
      l2 ω (fun o => rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j) ≤ M) →
    l2 ω (fun o => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o)) ≤
      2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * M

/-- **(3.9) for an arbitrary finite weight**: the `τ`-term carries the factor `√(ω(Ω))`. -/
def CheckBoundMass (d m : ℕ) (τ : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (ω : Ω → ℝ), (∀ o, 0 ≤ ω o) →
  ∀ (b₀ M : ℝ), 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ τ →
  ∀ (x : Fin (d + 1) → Ω → ℝ) (u : Fin (d + 1) → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ),
    (∀ o, b 0 o = b₀) →
    (∀ i o, u i 0 o = b i o) →
    (∀ i o, u i (2 * m + 1) o = if i = Fin.last d then 1 else 0) →
    (∀ i, ∀ j < 2 * m + 1,
      l2 ω (fun o => rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j) ≤ M) →
    l2 ω (fun o => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o)) ≤
      2 * (d + 1) * τ * √(∑ o, ω o) + 10 * (d + 1) * (2 * m + 1) ^ 2 * M

namespace Check

/-- `sinh` is expanding: `|a − b| ≤ |sinh a − sinh b|` (i.e. `arsinh` is 1-Lipschitz). -/
lemma abs_sub_le_abs_sinh_sub (a b : ℝ) : |a - b| ≤ |sinh a - sinh b| := by
  rcases le_total a b with h | h
  · have h1 : sinh a - a ≤ sinh b - b := sinh_sub_id_strictMono.monotone h
    have h2 := sinh_le_sinh.mpr h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 : sinh b - b ≤ sinh a - a := sinh_sub_id_strictMono.monotone h
    have h2 := sinh_le_sinh.mpr h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma cosh_two_lt_eight : cosh 2 < 8 := by
  rw [cosh_eq]
  have h1 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  have he : exp 1 < 2.7182818286 := exp_one_lt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  have h2 : exp (-2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have h3 : exp 1 ^ 2 < 2.7182818286 ^ 2 := by gcongr
  rw [h1]
  nlinarith

/-- **The pointwise final step of (3.9).** With `G = |S(p) − b₀ ∏ C(q_i)^{-1}|/C(p)`,
`|p − F(q)| ≤ 2(d+1)τ + 5J G`, `J = 2m + 1`. -/
theorem abs_sub_angF_le {d m : ℕ} {τ : ℝ} (hd : 2 ≤ d) (hm : OrderOK m τ) {b₀ : ℝ}
    (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ √(lamC d)) (hb2 : √(lamC d) - b₀ ≤ τ) (p : ℝ) (q : Fin d → ℝ) :
    |p - angF (lamC d) q| ≤ 2 * (d + 1) * τ +
      5 * (2 * m + 1) * (|Spoly m p - b₀ * ∏ i, (Cpoly m (q i))⁻¹| / Cpoly m p) := by
  set P := ∏ i, (cosh (q i))⁻¹ with hP
  set Ph := ∏ i, (Cpoly m (q i))⁻¹ with hPh
  set G := |Spoly m p - b₀ * Ph| / Cpoly m p with hG
  have hτ := hm.tau_pos
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm.1
  have hP0 : 0 < P := prod_sech_pos q
  have hP1 : P ≤ 1 := prod_sech_le_one q
  have hPh0 : 0 < Ph := prod_pos fun i _ => inv_pos.mpr (Cpoly_pos m _)
  have hPh1 : Ph ≤ 1 :=
    prod_le_one₀ (fun i _ => (inv_pos.mpr (Cpoly_pos m _)).le)
      (fun i _ => inv_le_one_of_one_le₀ (one_le_Cpoly m _))
  have hsl : √(lamC d) ≤ 2 := sqrt_lamC_le_two hd
  have hF := angF_mem_Ico hd q
  have hCp : 1 ≤ Cpoly m p := one_le_Cpoly m p
  have hCp0 : 0 < Cpoly m p := by linarith
  have hG0 : 0 ≤ G := div_nonneg (abs_nonneg _) hCp0.le
  have hGC : |Spoly m p - b₀ * Ph| = Cpoly m p * G := by
    rw [hG]; field_simp
  rcases le_or_gt |p| 2 with hp | hp
  · -- `|p| ≤ 2`
    have hsF : sinh (angF (lamC d) q) = √(lamC d) * P := by
      unfold angF; rw [sinh_arsinh]
    have h1 := abs_sub_le_abs_sinh_sub p (angF (lamC d) q)
    rw [hsF] at h1
    have h2 : |sinh p - Spoly m p| ≤ τ := by
      rw [abs_sub_comm]; exact abs_Spoly_sub_sinh_le hm hp
    have hdiff : |Ph - P| ≤ d * τ := by
      have h := abs_prod_sub_prod_le univ (fun i => (Cpoly m (q i))⁻¹)
        (fun i => (cosh (q i))⁻¹)
        (fun i _ => by
          rw [abs_of_pos (inv_pos.mpr (Cpoly_pos m _))]
          exact inv_le_one_of_one_le₀ (one_le_Cpoly m _))
        (fun i _ => by
          rw [abs_of_pos (inv_pos.mpr (cosh_pos _))]
          exact inv_le_one_of_one_le₀ (one_le_cosh _))
      refine le_trans h ?_
      have : ∑ i : Fin d, |(Cpoly m (q i))⁻¹ - (cosh (q i))⁻¹| ≤ ∑ _i : Fin d, τ :=
        sum_le_sum fun i _ => abs_inv_Cpoly_sub_sech_le hm (q i)
      simpa using this
    have h5 : |b₀ * Ph - b₀ * P| ≤ 2 * (d * τ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hb0]
      apply mul_le_mul (by linarith) hdiff (abs_nonneg _) (by norm_num)
    have h6 : |b₀ * P - √(lamC d) * P| ≤ τ := by
      rw [← sub_mul, abs_mul, abs_of_pos hP0, abs_of_nonpos (by linarith)]
      nlinarith
    have hC8 : Cpoly m p ≤ 8 := by
      have := Cpoly_le_cosh m p
      have h' : cosh p ≤ cosh 2 := by
        rw [cosh_le_cosh, abs_two]; exact hp
      linarith [cosh_two_lt_eight]
    have htri : |sinh p - √(lamC d) * P| ≤ |sinh p - Spoly m p| + |Spoly m p - b₀ * Ph| +
        |b₀ * Ph - b₀ * P| + |b₀ * P - √(lamC d) * P| := by
      have e : sinh p - √(lamC d) * P = (sinh p - Spoly m p) + (Spoly m p - b₀ * Ph) +
          (b₀ * Ph - b₀ * P) + (b₀ * P - √(lamC d) * P) := by ring
      rw [e]
      have t1 := abs_add_le ((sinh p - Spoly m p) + (Spoly m p - b₀ * Ph) + (b₀ * Ph - b₀ * P))
        (b₀ * P - √(lamC d) * P)
      have t2 := abs_add_le ((sinh p - Spoly m p) + (Spoly m p - b₀ * Ph)) (b₀ * Ph - b₀ * P)
      have t3 := abs_add_le (sinh p - Spoly m p) (Spoly m p - b₀ * Ph)
      linarith
    rw [hGC] at htri
    have hCG : Cpoly m p * G ≤ 5 * (2 * m + 1) * G := by
      apply mul_le_mul_of_nonneg_right _ hG0; linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  · -- `|p| > 2`
    have hS := ten_thirds_le_abs_Spoly (m := m) (by have := hm.1; omega) hp
    have hSC := abs_mul_Cpoly_le m p
    have hbPh0 : 0 ≤ b₀ * Ph := mul_nonneg hb0 hPh0.le
    have hbPh2 : b₀ * Ph ≤ 2 := by
      calc b₀ * Ph ≤ 2 * 1 := mul_le_mul (by linarith) hPh1 hPh0.le (by norm_num)
        _ = 2 := by norm_num
    have hlow : (2 / 5) * |Spoly m p| ≤ |Spoly m p - b₀ * Ph| := by
      have := abs_sub_abs_le_abs_sub (Spoly m p) (b₀ * Ph)
      rw [abs_of_nonneg hbPh0] at this
      linarith
    -- `5 J G ≥ 2|p|`
    have hJG : 2 * |p| ≤ 5 * (2 * m + 1) * G := by
      rw [hG, mul_div_assoc', le_div_iff₀ hCp0]
      have hp0 : 0 ≤ |p| := abs_nonneg p
      nlinarith
    have hpF : |p - angF (lamC d) q| ≤ 2 * |p| := by
      have := abs_sub (p) (angF (lamC d) q)
      rw [abs_of_nonneg hF.1] at this
      linarith
    have : 0 ≤ 2 * ((d : ℝ) + 1) * τ := by positivity
    linarith

/-- **Pointwise (3.9).** `|p − F(q)| ≤ 2(d+1)τ + 10 J ∑_{i ≤ d} ∑_{j < J} |E_{i,j}|`. -/
theorem pointwise_check {d m : ℕ} {τ : ℝ} (hd : 2 ≤ d) (hm : OrderOK m τ) {b₀ : ℝ}
    (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ √(lamC d)) (hb2 : √(lamC d) - b₀ ≤ τ)
    (x : Fin (d + 1) → ℝ) (u : Fin (d + 1) → ℕ → ℝ) (b : ℕ → ℝ) (hb : b 0 = b₀)
    (hu0 : ∀ i, u i 0 = b i) (huJ : ∀ i, u i (2 * m + 1) = if i = Fin.last d then 1 else 0) :
    |x (Fin.last d) - angF (lamC d) (fun i : Fin d => x i.castSucc)| ≤
      2 * (d + 1) * τ +
        10 * (2 * m + 1) * ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1), |rowRes d x u b i j| := by
  have h1 := abs_sub_angF_le hd hm hb0 hb1 hb2 (x (Fin.last d)) (fun i : Fin d => x i.castSucc)
  have h2 := pointwise_G x u b hu0 huJ
  rw [hb] at h2
  have hJ : (0 : ℝ) ≤ 5 * (2 * m + 1) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hJ
  linarith

end Check

/-- **(3.9) for an arbitrary finite nonnegative weight.** -/
theorem checkBound_mass {d m : ℕ} {τ : ℝ} (hd : 2 ≤ d) (hm : OrderOK m τ) :
    CheckBoundMass d m τ := by
  intro Ω _ ω hω b₀ M hb0 hb1 hb2 x u b hb hu0 huJ hres
  set A : ℝ := 2 * (d + 1) * τ with hA
  set B : ℝ := 10 * (2 * m + 1) with hB
  have hτ := hm.tau_pos
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set E : Fin (d + 1) → ℕ → Ω → ℝ := fun i j o =>
    rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j with hE
  have hpt : ∀ o, |x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o)| ≤
      abs (A + B * ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1), |E i j o|) := by
    intro o
    have h := Check.pointwise_check hd hm hb0 hb1 hb2 (fun k => x k o) (fun k l => u k l o)
      (fun k => b k o) (hb o) (fun i => hu0 i o) (fun i => huJ i o)
    exact le_trans h (le_abs_self _)
  have hrow : ∀ i : Fin (d + 1),
      l2 ω (fun o => ∑ j ∈ range (2 * m + 1), |E i j o|) ≤ (2 * m + 1) * M := by
    intro i
    refine le_trans (Check.l2_sum_le hω _ _) ?_
    have : ∑ j ∈ range (2 * m + 1), l2 ω (fun o => |E i j o|) ≤ ∑ _j ∈ range (2 * m + 1), M :=
      sum_le_sum fun j hj => by
        rw [Check.l2_abs]; exact hres i j (mem_range.mp hj)
    refine le_trans this (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  calc l2 ω (fun o => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o))
      ≤ l2 ω (fun o => A + B * ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1), |E i j o|) :=
        Check.l2_mono hω hpt
    _ ≤ l2 ω (fun _ => A) +
          l2 ω (fun o => B * ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1), |E i j o|) :=
        Check.l2_add_le hω _ _
    _ = A * √(∑ o, ω o) +
          B * l2 ω (fun o => ∑ i : Fin (d + 1), ∑ j ∈ range (2 * m + 1), |E i j o|) := by
        rw [Check.l2_const, Check.l2_const_mul, abs_of_nonneg hA0, abs_of_nonneg hB0]
    _ ≤ A * √(∑ o, ω o) + B * ∑ i : Fin (d + 1),
          l2 ω (fun o => ∑ j ∈ range (2 * m + 1), |E i j o|) := by
        gcongr
        exact Check.l2_sum_le hω _ _
    _ ≤ A * √(∑ o, ω o) + B * ∑ _i : Fin (d + 1), (2 * m + 1) * M := by
        gcongr with i
        exact hrow i
    _ = 2 * (d + 1) * τ * √(∑ o, ω o) + 10 * (d + 1) * (2 * m + 1) ^ 2 * M := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **(3.9)** (paper's form, for subprobability weights `ω` such as `µ_t`, `ν_t`). -/
theorem checkBound_sub {d m : ℕ} {τ : ℝ} (hd : 2 ≤ d) (hm : OrderOK m τ) :
    CheckBoundSub d m τ := by
  intro Ω _ ω hω hmass b₀ M hb0 hb1 hb2 x u b hb hu0 huJ hres
  have h := checkBound_mass hd hm ω hω b₀ M hb0 hb1 hb2 x u b hb hu0 huJ hres
  have hτ := hm.tau_pos
  have hs : √(∑ o, ω o) ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hmass
  have hA0 : 0 ≤ 2 * ((d : ℝ) + 1) * τ := by positivity
  have : 2 * ((d : ℝ) + 1) * τ * √(∑ o, ω o) ≤ 2 * (d + 1) * τ :=
    mul_le_of_le_one_right hA0 hs
  linarith

/-- Uncurried form of `CheckBoundSub` (= `checkBound_sub` with all arguments explicit); its
conclusion has the shape of the conclusion of `CheckBound`, but it needs the extra hypothesis
`hmass : ∑ o, ω o ≤ 1`.  It does **not** produce an instance of the shared `CheckBound d m τ`
(which is false for `τ ≥ 0`, see `CheckCounter.not_checkBound_general`), so it cannot discharge
a hypothesis `hCB : CheckBound d m τ`; a consumer must be restated with `CheckBoundSub` (or
`CheckBound` corrected in `Rows.lean`) and supply the mass bound. -/
theorem checkBound_of_mass_le_one {d m : ℕ} {τ : ℝ} (hd : 2 ≤ d) (hm : OrderOK m τ)
    {Ω : Type} [Fintype Ω] (ω : Ω → ℝ) (hω : ∀ o, 0 ≤ ω o) (hmass : ∑ o, ω o ≤ 1)
    (b₀ M : ℝ) (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ √(lamC d)) (hb2 : √(lamC d) - b₀ ≤ τ)
    (x : Fin (d + 1) → Ω → ℝ) (u : Fin (d + 1) → ℕ → Ω → ℝ) (b : ℕ → Ω → ℝ)
    (hb : ∀ o, b 0 o = b₀) (hu0 : ∀ i o, u i 0 o = b i o)
    (huJ : ∀ i o, u i (2 * m + 1) o = if i = Fin.last d then 1 else 0)
    (hres : ∀ i, ∀ j < 2 * m + 1,
      l2 ω (fun o => rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j) ≤ M) :
    l2 ω (fun o => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o)) ≤
      2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * M :=
  checkBound_sub hd hm ω hω hmass b₀ M hb0 hb1 hb2 x u b hb hu0 huJ hres

end CriticalCounting.Walks.HardCore
