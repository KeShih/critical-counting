import CriticalCounting.Walks.HardCore.Check

/-!
# Walks/HardCore/CheckCounter: the shared statement `CheckBound` needs `ω(Ω) ≤ 1`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.2:

> For either `ω = µ_t, ν_t` let `m_ω` be the maximum of `‖E_{i,j}‖_{2,ω}`. Then
>   `‖p − F(q)‖_{2,ω} ≤ 2(d+1)τ + 10(d+1)J² m_ω`.                                      (3.9)

In the paper `ω` is a subprobability (`µ_t` is "the live subprobability", `ν_t` has "total mass
at most one").  The shared Lean statement `CheckBound` (`Rows.lean`) quantifies over **all**
nonnegative weights.  It is false: the term `2(d+1)τ` does not scale with the weight.

`not_checkBound_general : 2 ≤ d → 0 ≤ τ → ¬ CheckBound d m τ` (every `m`), and the concrete
`not_checkBound : ¬ CheckBound 2 10 (1/10)` (with `OrderOK 10 (1/10)` and `1/10 < 1/2`, so all
hypotheses of the requested `checkBound` hold: `checkBound_counterexample`).

Concrete witness for `not_checkBound`:  Witness: `Ω = Unit`, `d = 2` (`λ = 4`), `m = 10`,
`τ = 1/10`, `q = (0, 0)`, `p = 7/5`, `b_i ≡ b₀ = S(7/5) ∈ [1.9, 2]`, and `u` given by Horner's
rule, so that **every residual `E_{i,j}` vanishes** (`M = 0`).  Then `p − F(q) = 7/5 − arsinh 2`
is a nonzero constant `−c`, and the point mass `ω = 1/c²` gives `‖p − F(q)‖_{2,ω} = 1 > 3/5 =`
right-hand side.  The corrected statement `CheckBoundSub` is proved in `Check.lean`.
-/

open Finset Real
open scoped Nat

namespace CriticalCounting.Walks.HardCore.CheckCounter

open CriticalCounting

/-- Horner's rule for the last row at `p = 7/5`, `J = 21`: `hv k = u_{last, 21 − k}`. -/
noncomputable def hv : ℕ → ℝ
  | 0 => 1
  | k + 1 => (7 / 5) / (((21 - (k + 1) : ℕ) : ℝ) + 1) * hv k +
      (if Even (21 - (k + 1)) then 0 else 1)

/-- The constant `b₀` of the counterexample (it equals `S(7/5)`, see `b0_eq`). -/
noncomputable def b0 : ℝ := hv 21

/-- The angles `x = (q₁, q₂, p) = (0, 0, 7/5)`. -/
noncomputable def xc : Fin 3 → ℝ := fun i => if i = Fin.last 2 then 7 / 5 else 0

/-- The intermediate Horner values. -/
noncomputable def uc : Fin 3 → ℕ → ℝ := fun i j =>
  if i = Fin.last 2 then hv (21 - j) else if Even j ∧ j < 21 then b0 else 0

/-- `b_k ≡ b₀`. -/
noncomputable def bc : ℕ → ℝ := fun _ => b0

lemma rowRes_zero (i : Fin 3) (j : ℕ) (hj : j < 21) : rowRes 2 xc uc bc i j = 0 := by
  fin_cases i
  · simp [rowRes, xc, uc, bc, Fin.ext_iff, hj]
  · simp [rowRes, xc, uc, bc, Fin.ext_iff, hj]
  · obtain ⟨k, hk⟩ : ∃ k, 21 - j = k + 1 := ⟨20 - j, by omega⟩
    have h1 : 21 - (j + 1) = k := by omega
    have h2 : 21 - (k + 1) = j := by omega
    simp only [rowRes, xc, uc, bc]
    simp only [Fin.reduceFinMk, show (2 : Fin 3) = Fin.last 2 from rfl, if_true, lt_irrefl,
      if_false]
    rw [hk, h1, hv, h2]
    split_ifs <;> ring

lemma b0_eq : b0 = Spoly 10 (7 / 5) := by
  have h := Check.row_sum_last (m := 10) xc uc bc (by simp [uc, bc, b0]) (by simp [uc, hv])
  have h0 : ∑ j ∈ range (2 * 10 + 1), xc (Fin.last 2) ^ j / (j ! : ℝ) *
      rowRes 2 xc uc bc (Fin.last 2) j = 0 :=
    sum_eq_zero fun j hj => by rw [rowRes_zero _ j (by simpa using hj), mul_zero]
  rw [h0] at h
  have hx : xc (Fin.last 2) = 7 / 5 := by simp [xc]
  rw [hx] at h
  simp only [bc] at h
  linarith

lemma Spoly_bounds : 19 / 10 ≤ Spoly 10 (7 / 5) ∧ Spoly 10 (7 / 5) ≤ 191 / 100 := by
  simp only [Spoly, sum_range_succ, sum_range_zero]
  norm_num [Nat.factorial]

lemma lamC_two : lamC 2 = 4 := by norm_num [lamC]

lemma sqrt_lamC_two : √(lamC 2) = 2 := by
  rw [lamC_two, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

lemma sinh_lt_two : sinh (7 / 5 : ℝ) < 2 := by
  have h := abs_sinh_sub_Spoly_le 10 (x := 7 / 5) (by norm_num [abs_of_pos])
  have hb := Spoly_bounds
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 5)] at h
  have ht : 2 * (7 / 5 : ℝ) ^ (2 * 10 + 2) / ((2 * 10 + 2)! : ℝ) ≤ 1 / 100 := by
    norm_num [Nat.factorial]
  have := (abs_le.mp h).2
  linarith

lemma angF_xc : angF (lamC 2) (fun i : Fin 2 => xc i.castSucc) = arsinh 2 := by
  have hx : ∀ i : Fin 2, xc i.castSucc = 0 := by
    intro i; fin_cases i <;> simp [xc, Fin.ext_iff]
  unfold angF
  simp only [hx, cosh_zero, inv_one, prod_const_one, mul_one, sqrt_lamC_two]

/-- **The shared statement `CheckBound` is false** (it lacks the hypothesis `∑ ω ≤ 1`). -/
theorem not_checkBound : ¬ CheckBound 2 10 (1 / 10) := by
  intro H
  have hS := Spoly_bounds
  have hb0 : b0 = Spoly 10 (7 / 5) := b0_eq
  -- `c = arsinh 2 − 7/5 > 0`
  have hc : 7 / 5 < arsinh 2 := by
    rw [← arsinh_sinh (7 / 5 : ℝ)]
    exact arsinh_lt_arsinh.mpr sinh_lt_two
  set c := arsinh 2 - 7 / 5 with hcdef
  have hc0 : 0 < c := by linarith
  have h := H (Ω := Unit) (fun _ => (c ^ 2)⁻¹) (fun _ => by positivity) b0 0
    (by linarith) (by rw [sqrt_lamC_two]; linarith) (by rw [sqrt_lamC_two]; linarith)
    (fun k _ => xc k) (fun k l _ => uc k l) (fun k _ => bc k) (fun _ => rfl)
    (by
      intro i _
      fin_cases i <;> simp [uc, bc, b0])
    (by
      intro i _
      fin_cases i <;> simp [uc, hv, Fin.ext_iff])
    (by
      intro i j hj
      have : (fun _ : Unit => rowRes 2 (fun k => xc k) (fun k l => uc k l) (fun k => bc k) i j) =
          fun _ => 0 := funext fun _ => rowRes_zero i j hj
      rw [this, Check.l2_zero])
  have hl : l2 (fun _ : Unit => (c ^ 2)⁻¹)
      (fun _ => xc (Fin.last 2) - angF (lamC 2) (fun i : Fin 2 => xc i.castSucc)) = 1 := by
    rw [Check.l2_const, angF_xc]
    have hx : xc (Fin.last 2) = 7 / 5 := by simp [xc]
    rw [hx, show (7 / 5 : ℝ) - arsinh 2 = -c by rw [hcdef]; ring, abs_neg, abs_of_pos hc0]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [sqrt_inv, sqrt_sq hc0.le, mul_inv_cancel₀ hc0.ne']
  rw [hl] at h
  norm_num at h

lemma orderOK_ten : OrderOK 10 (1 / 10 : ℝ) := ⟨by norm_num, by norm_num⟩

/-- The hypotheses of the requested `checkBound (hd : 2 ≤ d) (hm : OrderOK m τ) (hτ : τ < 1/2) :
CheckBound d m τ` hold at `d = 2`, `m = 10`, `τ = 1/10`, while the conclusion fails. -/
theorem checkBound_counterexample :
    2 ≤ 2 ∧ OrderOK 10 (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 / 2 ∧ ¬ CheckBound 2 10 (1 / 10) :=
  ⟨le_rfl, orderOK_ten, by norm_num, not_checkBound⟩

/-! ### The general failure: `CheckBound d m τ` is false for every `d ≥ 2`, `m` and `τ ≥ 0` -/

/-- `S(x) < sinh x` for `x > 0` (a strictly positive tail). -/
lemma Spoly_lt_sinh (m : ℕ) {x : ℝ} (hx : 0 < x) : Spoly m x < sinh x := by
  have h1 : Spoly (m + 1) x ≤ sinh x :=
    sum_le_hasSum (range (m + 1 + 1)) (fun r _ => by positivity) (Real.hasSum_sinh x)
  have h2 : Spoly m x < Spoly (m + 1) x := by
    rw [Spoly_succ]
    have : 0 < x ^ (2 * m + 3) / ((2 * m + 3)! : ℝ) := by positivity
    linarith
  linarith

lemma continuous_Spoly (m : ℕ) : Continuous (Spoly m) := by
  unfold Spoly
  exact continuous_finsetSum _ fun r _ => (continuous_pow _).div_const _

/-- Horner's rule for the last row at the point `p`, `J` terms: `hvG p J k = u_{last, J − k}`. -/
noncomputable def hvG (p : ℝ) (J : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => p / (((J - (k + 1) : ℕ) : ℝ) + 1) * hvG p J k +
      (if Even (J - (k + 1)) then 0 else 1)

lemma hvG_res (p : ℝ) (J j : ℕ) (hj : j < J) :
    hvG p J (J - j) - p / ((j : ℝ) + 1) * hvG p J (J - (j + 1)) - (if Even j then 0 else 1) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, J - j = k + 1 := ⟨J - j - 1, by omega⟩
  have h1 : J - (j + 1) = k := by omega
  have h2 : J - (k + 1) = j := by omega
  rw [hk, h1, hvG, h2]
  ring

/-- Horner's rule computes `S`: `hvG p (2m+1) (2m+1) = S(p)`. -/
lemma hvG_eq_Spoly (p : ℝ) (m : ℕ) : hvG p (2 * m + 1) (2 * m + 1) = Spoly m p := by
  have h := Check.sum_tele p (fun j => hvG p (2 * m + 1) (2 * m + 1 - j))
    (fun j => if Even j then 0 else 1) (2 * m + 1)
  have h0 : ∑ j ∈ range (2 * m + 1), p ^ j / (j ! : ℝ) *
      (hvG p (2 * m + 1) (2 * m + 1 - j) - p / ((j : ℝ) + 1) * hvG p (2 * m + 1) (2 * m + 1 - (j + 1))
        - (if Even j then 0 else 1)) = 0 :=
    sum_eq_zero fun j hj => by rw [hvG_res p _ j (mem_range.mp hj), mul_zero]
  rw [h0] at h
  have hodd := Check.sum_odd m p
  have e1 : hvG p (2 * m + 1) 0 = 1 := rfl
  simp only [Nat.sub_zero, Nat.sub_self, e1, mul_one] at h
  linarith

/-- **`CheckBound d m τ` (Rows.lean) is false for every `d ≥ 2`, every `m` and every `τ ≥ 0`.**
Witness: `q = 0`, `b_i ≡ b₀ = √λ`, `p` the root of `S(p) = √λ`, Horner's `u`, so that every
residual vanishes, while `p ≠ arsinh √λ = F(0)` because `S(p) < sinh p`; a point mass of size
`((2(d+1)τ + 1)/|p − F(0)|)²` then breaks the bound.  (For `τ < 0` the statement is vacuous.)
Hence every theorem taking `CheckBound d m τ` as a hypothesis is vacuous for `τ ≥ 0`. -/
theorem not_checkBound_general {d m : ℕ} (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ¬ CheckBound d m τ := by
  intro H
  set s := √(lamC d) with hs
  have hs0 : 0 < s := sqrt_pos.mpr (lamC_pos hd)
  -- the root `p` of `S(p) = √λ` in `[0, √λ]`
  have hivt := intermediate_value_Icc (a := (0 : ℝ)) (b := s) hs0.le
    (continuous_Spoly m).continuousOn
  have hmem : s ∈ Set.Icc (Spoly m 0) (Spoly m s) := by
    rw [Spoly_zero_arg]; exact ⟨hs0.le, self_le_Spoly m hs0.le⟩
  obtain ⟨p, ⟨hp0, -⟩, hSp⟩ := hivt hmem
  have hp : 0 < p := by
    rcases eq_or_lt_of_le hp0 with h | h
    · rw [← h, Spoly_zero_arg] at hSp; linarith
    · exact h
  -- `p ≠ arsinh s`
  have hpF : arsinh s < p := by
    have h1 := Spoly_lt_sinh m hp
    rw [hSp] at h1
    rw [← arsinh_sinh p]
    exact arsinh_lt_arsinh.mpr h1
  set c := p - arsinh s with hc
  have hc0 : 0 < c := by linarith
  set J := 2 * m + 1 with hJ
  -- the data
  let x : Fin (d + 1) → Unit → ℝ := fun i _ => if i = Fin.last d then p else 0
  let u : Fin (d + 1) → ℕ → Unit → ℝ := fun i j _ =>
    if i = Fin.last d then hvG p J (J - j) else if Even j ∧ j < J then s else 0
  let b : ℕ → Unit → ℝ := fun _ _ => s
  have hlast : hvG p J J = s := by rw [hJ, hvG_eq_Spoly, hSp]
  have hres : ∀ i, ∀ j < J,
      l2 (fun _ : Unit => ((2 * (d + 1) * τ + 1) / c) ^ 2)
        (fun o => rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j) ≤ 0 := by
    intro i j hj
    have hz : ∀ o, rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j = 0 := by
      intro o
      by_cases hi : i = Fin.last d
      · subst hi
        simp only [rowRes, x, u, b, if_true, Fin.val_last, lt_irrefl, if_false]
        exact hvG_res p J j hj
      · have hi' : (i : ℕ) < d := by
          have := i.isLt
          have : (i : ℕ) ≠ d := fun h => hi (Fin.ext (by simp [h]))
          omega
        simp only [rowRes, x, u, b, if_neg hi, if_pos hi', hj, and_true]
        split_ifs <;> ring
    rw [show (fun o => rowRes d (fun k => x k o) (fun k l => u k l o) (fun k => b k o) i j) =
      fun _ => 0 from funext hz, Check.l2_zero]
  have h := H (Ω := Unit) (fun _ => ((2 * (d + 1) * τ + 1) / c) ^ 2) (fun _ => sq_nonneg _) s 0
    hs0.le le_rfl (by rw [hs, sub_self]; exact hτ) x u b (fun _ => rfl)
    (by
      intro i o
      by_cases hi : i = Fin.last d
      · subst hi; simp only [u, b, if_true, Nat.sub_zero]; exact hlast
      · simp only [u, b, if_neg hi]
        rw [if_pos ⟨⟨0, rfl⟩, by omega⟩])
    (by
      intro i o
      by_cases hi : i = Fin.last d
      · subst hi
        simp only [u, if_true]
        rw [show J - (2 * m + 1) = 0 by omega]
        rfl
      · simp [u, hi])
    hres
  -- evaluate the left side
  have hF : angF (lamC d) (fun i : Fin d => x i.castSucc ()) = arsinh s := by
    have hx : ∀ i : Fin d, x i.castSucc () = 0 := by
      intro i
      simp only [x]
      rw [if_neg (Fin.castSucc_ne_last i)]
    unfold angF
    simp only [hx, cosh_zero, inv_one, prod_const_one, mul_one]
    rw [hs]
  have hl : l2 (fun _ : Unit => ((2 * (d + 1) * τ + 1) / c) ^ 2)
      (fun o => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o)) =
      2 * (d + 1) * τ + 1 := by
    have e : (fun o : Unit => x (Fin.last d) o - angF (lamC d) (fun i : Fin d => x i.castSucc o))
        = fun _ => c := by
      funext o
      cases o
      rw [hF]
      show (if Fin.last d = Fin.last d then p else 0) - arsinh s = c
      rw [if_pos rfl]
    rw [e, Check.l2_const, abs_of_pos hc0]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hA : 0 < 2 * ((d : ℝ) + 1) * τ + 1 := by positivity
    rw [sqrt_sq (by positivity)]
    field_simp
  rw [hl] at h
  linarith

end CriticalCounting.Walks.HardCore.CheckCounter
