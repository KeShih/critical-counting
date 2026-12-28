import CritFPTAS.SCStopsLib
import Mathlib.Algebra.Order.Chebyshev

/-!
# scstops node `u3_high` (proved)

Frozen statement: `SCStopsNodes.lean`, `CritFPTAS.SCStops.Sys.u3_high`; proved here as
`CritFPTAS.SCStops.N.u3_high` with the verbatim type. Source `stops.md:42` ("By (N15) and the
triangle inequality through `H_i` … Indeed the `e^{Cg}` factors were allowed in that proof and
`|E_i(r)|` also bounds its square up to a constant"). Proof:
* through `H_i`: for `r < R_i`, `gate·Δt_y = −(A_y + E_y)` (`ind_rho_le`), so
  `L² ≤ 2|obs| Σ_y (A_y² + |E_y|)` (`|E| ≤ 1`);
* per level: (N15) at each gap `g = 1+m+C_B ≤ r/M`; `e^{2C_g g} ≤ e^{κ_N r/2}` (`4C_g ≤ Mκ_N`); at
  most `r+1` gaps; `(r+1)e^{-κ_N r/4} ≤ 1 + 4/κ_N`;
* root Lemma BK (`Probe3LEVELS.bk_level_sum`) at `κ = κ_N/4 > κ₁`, rows `↥I`.

Repair 2026-12-25: `N15Iface` is stated for `g ≥ 1` only (P3); every gap used here is
`g = 1+m+C_B ≥ 1` (`hg1`). Statement text unchanged.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCStops.N

open Finset Real
open CritFPTAS.Probe3LEVELS (ind ind_nonneg ind_le_one ind_true ind_false ind_and)

variable {Ω ι Λ Y Ex P K : Type} [Fintype Ω]

/-- For `r < R_i`: `L_{ig,r}² ≤ 2|obs| Σ_y (A_y² + |E_y|)`. -/
theorem Lsc_sq_le (X : Sys Ω ι Λ Y Ex P K) (hT : X.TUnit) (i : ι) (g r : ℕ) (σ : Ω)
    (hr : r < X.R i) :
    X.Lsc i g r σ ^ 2 ≤ 2 * (X.obs i g).card *
      ∑ y ∈ X.obs i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
  have hgate : ∀ y, X.gate i g r σ * X.dt y r σ = -(X.Ay i g y r σ + X.Ey i y r σ) := by
    intro y
    unfold Sys.gate Sys.Ay Sys.Ey
    rw [X.ind_rho_le i hr, ind_true hr]; ring
  have hdt : ∀ y, |X.dt y r σ| ≤ 1 := by
    intro y; unfold Sys.dt
    have h1 := hT y r σ; have h2 := hT y (r + 1) σ
    rw [abs_le]; constructor <;> linarith
  have hE1 : ∀ y, |X.Ey i y r σ| ≤ 1 := by
    intro y; unfold Sys.Ey
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (ind_nonneg _), abs_of_nonneg (ind_nonneg _)]
    have h1 := ind_le_one (r < X.R i)
    have h2 := ind_le_one (X.F i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < X.H i)
    calc ind (r < X.R i) * ind (X.F i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < X.H i) * |X.dt y r σ|
        ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (ind_nonneg _) (by norm_num)) (hdt y) (abs_nonneg _)
            (by norm_num)
      _ = 1 := by norm_num
  have hL : X.Lsc i g r σ = ∑ y ∈ X.obs i g, |X.Ay i g y r σ + X.Ey i y r σ| := by
    unfold Sys.Lsc
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← abs_mul, mul_comm, hgate y, abs_neg]
  rw [hL]
  have hcs := sq_sum_le_card_mul_sum_sq (s := X.obs i g)
    (f := fun y => |X.Ay i g y r σ + X.Ey i y r σ|)
  refine hcs.trans ?_
  have hpt : ∀ y, |X.Ay i g y r σ + X.Ey i y r σ| ^ 2 ≤ 2 * (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
    intro y
    rw [sq_abs]
    have h1 : X.Ey i y r σ ^ 2 ≤ |X.Ey i y r σ| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (X.Ey i y r σ), hE1 y]
    nlinarith [sq_nonneg (X.Ay i g y r σ - X.Ey i y r σ)]
  have hc0 : (0 : ℝ) ≤ (X.obs i g).card := Nat.cast_nonneg _
  calc ((X.obs i g).card : ℝ) * ∑ y ∈ X.obs i g, |X.Ay i g y r σ + X.Ey i y r σ| ^ 2
      ≤ (X.obs i g).card * ∑ y ∈ X.obs i g, 2 * (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hpt y) hc0
    _ = 2 * (X.obs i g).card * ∑ y ∈ X.obs i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
        rw [← mul_sum]; ring

theorem u3_high (CB M Nst : ℕ) (κ₁ κN C15 Cg Cobs : ℝ) (hM : 1 ≤ M) (hκ₁ : 0 ≤ κ₁)
    (hκ₁N : κ₁ < κN / 4) (hCg : 0 ≤ Cg) (hMCg : 4 * Cg ≤ M * κN) (hC15 : 0 ≤ C15)
    (hCobs : 0 ≤ Cobs) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Λ] (μ : Ω → ℝ) (X : Sys Ω ι Λ Y Ex P K)
        (I : Finset ι) (Z : ℝ),
        IsProb μ → 0 ≤ Z → X.TUnit → X.ObsCard Cobs Cg →
        X.N15Iface M Nst I X.obs μ C15 Cg κN Z →
        ∑ σ, μ σ * Real.exp (c * ∑ i ∈ I, X.hiSq CB M Nst κ₁ i σ) ≤ Real.exp (C * Z) := by
  have hκN : 0 < κN := by linarith
  set κq := κN / 4 with hκq
  have hκq0 : 0 < κq := by positivity
  set Cp := 1 + 1 / κq with hCp
  have hCp0 : 0 < Cp := by positivity
  have hpoly : ∀ r : ℕ, ((r : ℝ) + 1) ≤ Cp * Real.exp (κq * r) := by
    intro r
    have h1 : 1 + κq * r ≤ Real.exp (κq * r) := by linarith [Real.add_one_le_exp (κq * r)]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have : (r : ℝ) + 1 ≤ Cp * (1 + κq * r) := by
      rw [hCp]; field_simp; nlinarith [mul_nonneg hκq0.le hr0]
    exact this.trans (mul_le_mul_of_nonneg_left h1 hCp0.le)
  set CX := 2 * Cobs * C15 * Cp + 1 with hCX
  have hCX0 : 0 < CX := by positivity
  refine ⟨(1 - Real.exp (-(κq - κ₁))) / CX, 1, ?_, by norm_num, ?_⟩
  · have : Real.exp (-(κq - κ₁)) < 1 := by
      have : Real.exp (-(κq - κ₁)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      rwa [Real.exp_zero] at this
    have : 0 < 1 - Real.exp (-(κq - κ₁)) := by linarith
    positivity
  intro Ω ι Λ Y Ex P K _ _ μ X I Z hμ hZ hT hO hN15
  classical
  -- rows `↥I`, level quantities
  set Rmax := I.sup X.R + 1 with hRmax
  set Xr : I → ℕ → Ω → ℝ := fun i r σ => ∑ m ∈ X.sizes,
    ind (Ng M Nst (gOf CB m) ≤ r ∧ r < X.R i) * X.Lsc i (gOf CB m) r σ ^ 2 with hXr
  -- the per-level bound
  have hlev : ∀ ν : Ω → ℝ, (∀ σ, 0 ≤ ν σ) → ∑ σ, ν σ = 1 → (∀ σ, μ σ = 0 → ν σ = 0) →
      ∀ r < Rmax, ∑ σ, ν σ * ∑ i, Xr i r σ ≤ CX * Real.exp (-κq * r) * (Z + SCProb.kl ν μ) := by
    intro ν hν0 hν1 hac r _
    have hlaw : IsLaw ν μ := ⟨hν0, hν1, hac⟩
    have hK0 : 0 ≤ SCProb.kl ν μ :=
      SCProb.kl_nonneg_of_le ν μ hν0 hμ.1 hac (by rw [hμ.2, hν1])
    have hZK : 0 ≤ Z + SCProb.kl ν μ := add_nonneg hZ hK0
    -- one gap
    have hgap : ∀ m ∈ X.sizes, Ng M Nst (gOf CB m) ≤ r →
        ∑ σ, ν σ * ∑ i ∈ I, ind (r < X.R i) * X.Lsc i (gOf CB m) r σ ^ 2 ≤
          2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ) := by
      intro m _ hNr
      have hg1 : 1 ≤ gOf CB m := by unfold gOf; omega
      set g := gOf CB m
      have hpt : ∀ σ, ∑ i ∈ I, ind (r < X.R i) * X.Lsc i g r σ ^ 2 ≤
          2 * (Cobs * Real.exp (Cg * g)) *
            ∑ i ∈ I, ∑ y ∈ X.obs i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
        intro σ
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have hS0 : 0 ≤ ∑ y ∈ X.obs i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) :=
          sum_nonneg fun y _ => add_nonneg (sq_nonneg _) (abs_nonneg _)
        by_cases hr : r < X.R i
        · rw [ind_true hr, one_mul]
          refine (Lsc_sq_le X hT i g r σ hr).trans ?_
          have := hO i g
          have : 2 * ((X.obs i g).card : ℝ) ≤ 2 * (Cobs * Real.exp (Cg * g)) := by linarith
          exact mul_le_mul_of_nonneg_right this hS0
        · rw [ind_false hr, zero_mul]
          exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hCobs (Real.exp_pos _).le)) hS0
      have hN := hN15 g r hg1 hNr ν hlaw
      have hgr : 4 * Cg * g ≤ κN * r := by
        have h1 : (M : ℝ) * g ≤ r := by
          have : M * g ≤ r := by
            have : M * g ≤ M * (1 + g) := Nat.mul_le_mul_left M (by omega)
            unfold Ng at hNr; omega
          exact_mod_cast this
        have h2 : 4 * Cg * g ≤ M * κN * g := mul_le_mul_of_nonneg_right hMCg (Nat.cast_nonneg g)
        nlinarith
      calc ∑ σ, ν σ * ∑ i ∈ I, ind (r < X.R i) * X.Lsc i g r σ ^ 2
          ≤ ∑ σ, ν σ * (2 * (Cobs * Real.exp (Cg * g)) *
              ∑ i ∈ I, ∑ y ∈ X.obs i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|)) :=
            sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hν0 σ)
        _ = 2 * (Cobs * Real.exp (Cg * g)) * ∑ σ, ν σ *
              ∑ i ∈ I, ∑ y ∈ X.obs i g, (X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|) := by
            rw [mul_sum]; exact sum_congr rfl fun σ _ => by ring
        _ ≤ 2 * (Cobs * Real.exp (Cg * g)) * (C15 * Real.exp (Cg * g) * Real.exp (-(κN * r)) *
              (Z + SCProb.kl ν μ)) :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = 2 * Cobs * C15 * Real.exp (2 * Cg * g - κN * r) * (Z + SCProb.kl ν μ) := by
            rw [show 2 * Cg * (g : ℝ) - κN * r = Cg * g + Cg * g + -(κN * r) by ring,
              Real.exp_add, Real.exp_add]; ring
        _ ≤ 2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (by nlinarith)) (by positivity)) hZK
    -- sum over the gaps
    have hcount : ((X.sizes.filter (fun m => Ng M Nst (gOf CB m) ≤ r)).card : ℝ) ≤ r + 1 := by
      have hsub : X.sizes.filter (fun m => Ng M Nst (gOf CB m) ≤ r) ⊆ range (r + 1) := by
        intro m hm
        have h := (mem_filter.1 hm).2
        rw [mem_range]
        have : m ≤ Ng M Nst (gOf CB m) := by
          unfold Ng gOf
          have : 1 + m + CB ≤ M * (1 + (1 + m + CB)) := by
            calc 1 + m + CB ≤ 1 * (1 + (1 + m + CB)) := by omega
              _ ≤ M * (1 + (1 + m + CB)) := Nat.mul_le_mul_right _ hM
          omega
        omega
      have := card_le_card hsub
      rw [card_range] at this
      exact_mod_cast this
    have e1 : ∑ σ, ν σ * ∑ i, Xr i r σ = ∑ m ∈ X.sizes, ind (Ng M Nst (gOf CB m) ≤ r) *
        ∑ σ, ν σ * ∑ i ∈ I, ind (r < X.R i) * X.Lsc i (gOf CB m) r σ ^ 2 := by
      rw [hXr]; simp only
      have : ∀ σ, ∑ i : I, ∑ m ∈ X.sizes, ind (Ng M Nst (gOf CB m) ≤ r ∧ r < X.R i) *
          X.Lsc i (gOf CB m) r σ ^ 2 = ∑ m ∈ X.sizes, ind (Ng M Nst (gOf CB m) ≤ r) *
            ∑ i ∈ I, ind (r < X.R i) * X.Lsc i (gOf CB m) r σ ^ 2 := by
        intro σ
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum, ← Finset.sum_coe_sort I]
        exact sum_congr rfl fun i _ => by rw [ind_and]; ring
      simp only [this, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun σ _ => sum_congr rfl fun i _ => by ring
    rw [e1]
    calc ∑ m ∈ X.sizes, ind (Ng M Nst (gOf CB m) ≤ r) *
          ∑ σ, ν σ * ∑ i ∈ I, ind (r < X.R i) * X.Lsc i (gOf CB m) r σ ^ 2
        ≤ ∑ m ∈ X.sizes, ind (Ng M Nst (gOf CB m) ≤ r) *
            (2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ)) := by
          refine sum_le_sum fun m hm => ?_
          by_cases hNr : Ng M Nst (gOf CB m) ≤ r
          · rw [ind_true hNr, one_mul, one_mul]; exact hgap m hm hNr
          · rw [ind_false hNr, zero_mul, zero_mul]
      _ = ((X.sizes.filter (fun m => Ng M Nst (gOf CB m) ≤ r)).card : ℝ) *
            (2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ)) := by
          rw [← sum_mul]
          congr 1
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine sum_congr rfl fun m _ => ?_
          by_cases h : Ng M Nst (gOf CB m) ≤ r <;> simp [ind, h]
      _ ≤ ((r : ℝ) + 1) * (2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ ≤ (Cp * Real.exp (κq * r)) *
            (2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ)) :=
          mul_le_mul_of_nonneg_right (hpoly r) (by positivity)
      _ = 2 * Cobs * C15 * Cp * Real.exp (-κq * r) * (Z + SCProb.kl ν μ) := by
          have : Real.exp (κq * r) * Real.exp (-(κN / 2) * r) = Real.exp (-κq * r) := by
            rw [← Real.exp_add, hκq]; ring_nf
          calc (Cp * Real.exp (κq * r)) *
                (2 * Cobs * C15 * Real.exp (-(κN / 2) * r) * (Z + SCProb.kl ν μ))
              = 2 * Cobs * C15 * Cp * (Real.exp (κq * r) * Real.exp (-(κN / 2) * r)) *
                  (Z + SCProb.kl ν μ) := by ring
            _ = _ := by rw [this]
      _ ≤ CX * Real.exp (-κq * r) * (Z + SCProb.kl ν μ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hZK
          rw [hCX]; linarith
  have hbk := Probe3LEVELS.bk_level_sum μ hμ.1 hμ.2 Xr Rmax hCX0 hκ₁N hZ hlev
  -- identify the score
  have hid : ∀ σ, ∑ i, ∑ r ∈ range Rmax, Real.exp (κ₁ * r) * Xr i r σ =
      ∑ i ∈ I, X.hiSq CB M Nst κ₁ i σ := by
    intro σ
    rw [← Finset.sum_coe_sort I]
    refine sum_congr rfl fun i _ => ?_
    have hRi : X.R i ≤ Rmax := by
      have := le_sup (f := X.R) i.2; rw [hRmax]; omega
    unfold Sys.hiSq
    rw [hXr]; simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    have e : ∀ r : ℕ, Real.exp (κ₁ * r) * (ind (Ng M Nst (gOf CB m) ≤ r ∧ r < X.R i) *
        X.Lsc i (gOf CB m) r σ ^ 2) = if Ng M Nst (gOf CB m) ≤ r ∧ r < X.R i then
          Real.exp (κ₁ * r) * X.Lsc i (gOf CB m) r σ ^ 2 else 0 := by
      intro r; by_cases h : Ng M Nst (gOf CB m) ≤ r ∧ r < X.R i <;> simp [ind, h]
    simp only [e]
    rw [← Finset.sum_filter]
    congr 1
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hpos : 0 < ∑ σ, μ σ * Real.exp ((1 - Real.exp (-(κq - κ₁))) / CX *
      ∑ i, ∑ r ∈ range Rmax, Real.exp (κ₁ * r) * Xr i r σ) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon; push Not at hcon
      have : ∑ σ, μ σ = 0 := sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ.1 σ)
      rw [hμ.2] at this; norm_num at this
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (single_le_sum (fun σ _ => mul_nonneg (hμ.1 σ) (Real.exp_pos _).le) (mem_univ σ))
  have := (Real.log_le_iff_le_exp hpos).1 hbk
  simp only [hid] at this
  rw [one_mul]; exact this

end CritFPTAS.SCStops.N
