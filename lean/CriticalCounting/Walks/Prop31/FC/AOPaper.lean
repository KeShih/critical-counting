import CriticalCounting.Walks.Prop31.FC.AOThm
import CriticalCounting.Walks.Prop31.FC.Taylor

/-!
# FC/AOPaper: the analytic observation, paper form (S7.4 = S7.3 + S7.2)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §6, S7.4. Paper (`critical-counting-walks.tex`),
§7, "Checking the perturbation bounds":

> Here is the local analytic observation used throughout. Suppose each entry of a row is analytic
> on a tube of width `r` about the real box of its inputs and of the Taylor segments used below,
> bounded there by a polynomial, and that `B² ≥ c(|X|² + l²)` … each entry is constant in `Y` at
> `X = 0`, and the derivative of its slot mean there is `O(Cl)` in `X`, uniformly also in the
> complex parameters. Replace the inputs by commuting operators differing by at most `γ ≤ r/4`
> in norm, and let `D(u)²` contain each offset error on `u` and its adjoint. Then the new row
> minus the original satisfies (eq:pert) with a constant polynomial in `(M, 1/r, C, c^{-1/2})`.

`analytic_observation`: a row of `d ≥ 1` slot functions `κ_i`, analytic on an open `U ⊇ R_r`,
`|κ_i| ≤ M` on `R_r`, constant (`κ_i⁰`) on `p(R_{r/2})` (H0), with the mean `κ̄ = d⁻¹ Σ_i κ_i`
satisfying `|Dκ̄(p(ζ))[v_j]| ≤ C l` on the contours (H1); same-sign lifted inputs (`LiftSetting`
with `ρ = r/2`, so `γ ≤ r/4`); `c_B |ξ_j(z(a))| ≤ b(a)`, `c_B l ≤ b(a)` (from `B² ≥ c(|X|² + l²)`
with `c_B = √(c/2)`, or directly); offset errors inside `D`. Then with
`A_i = κ_i(Z̃) − κ_i(Z)` and `Ā = d⁻¹ Σ_i A_i`:

* `‖A_i u‖ + ‖A_i† u‖ ≤ C_* (D(u) + γ ‖B u‖)`,
* `|⟪v, Ā u⟫| ≤ C_* (D(v)D(u) + ‖Bv‖D(u) + D(v)‖Bu‖ + γ ‖Bv‖‖Bu‖)`,

i.e. (eq:pert), with `C_* = aoConst = 2 (n+1)² (K₀ + K₁) (2VM/r + C + 16V²M/r²) (1 + c_B⁻¹)²`
(`K₀, K₁` of FC.8 at `ρ = r/2`, `V ≥ ‖v_j‖₁`, `n` offsets): polynomial in `(M, 1/r, C, c_B⁻¹)`
for fixed `N, n, V` and box widths, and fixed when all of these are fixed.

## Deviations

* "commuting operators" = same-sign lifts by one similarity (B2 C2; review R-B2).
* The lower bound on `B` is assumed in the per-offset form `c_B |ξ_j| ≤ b`, `c_B l ≤ b`.
* `V ≥ 0`, `C ≥ 0`, `l ≥ 0` explicit.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The constant of the analytic observation. -/
def aoConst (n : ℕ) (K0 K1 V M r C cB : ℝ) : ℝ :=
  2 * (n + 1) ^ 2 * (K0 + K1) * (V * (2 * M / r) + C + V ^ 2 * (16 * M / r ^ 2)) *
    (1 + cB⁻¹) ^ 2

/-- **S7.4 (analytic observation, paper form)** ⇒ (eq:pert). -/
theorem analytic_observation (S : LiftSetting ι N) {r : ℝ} (hρr : S.ρ = r / 2) {n d : ℕ}
    (hd : 0 < d) (T : TaylorData S.lo S.hi r n) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect S.lo S.hi r ⊆ U) (κ : Fin d → (Fin N → ℂ) → ℂ)
    (hκ : ∀ i, AnalyticOnNhd ℂ (κ i) U) {M : ℝ}
    (hM : ∀ i, ∀ ζ ∈ polyRect S.lo S.hi r, ‖κ i ζ‖ ≤ M) (κ0 : Fin d → ℂ)
    (h0 : ∀ i, ∀ ζ ∈ polyRect S.lo S.hi (r / 2), κ i (T.p ζ) = κ0 i)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ j, l1n (T.v j) ≤ V) {C l : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hH1 : ∀ j, ∀ ζ ∈ polyBdry S.lo S.hi (r / 2),
      ‖T.c (fun y => (d : ℂ)⁻¹ * ∑ i, κ i y) j ζ‖ ≤ C * l)
    (bB : ι → ℝ) {cB : ℝ} (hcB : 0 < cB)
    (hB : ∀ a j, cB * ‖T.ξ j (fun l => (S.z l a : ℂ))‖ ≤ bB a) (hBl : ∀ a, cB * l ≤ bB a)
    (D : EuclideanSpace ℂ ι → ℝ) (hD0 : ∀ u, 0 ≤ D u)
    (hD : ∀ j u, ‖(S.lift (T.ξ j) - S.diag (T.ξ j)) u‖ ≤ D u ∧
      ‖ContinuousLinearMap.adjoint (S.lift (T.ξ j) - S.diag (T.ξ j)) u‖ ≤ D u) :
    (∀ i u, ‖(S.lift (κ i) - S.diag (κ i)) u‖ +
        ‖ContinuousLinearMap.adjoint (S.lift (κ i) - S.diag (κ i)) u‖ ≤
        aoConst n (K0 S.lo S.hi S.ρ) (K1 S.lo S.hi S.ρ) V M r C cB *
          (D u + S.γ * ‖diagCLM (fun a => (bB a : ℂ)) u‖)) ∧
    (∀ u v, ‖inner ℂ v (((d : ℂ)⁻¹ • ∑ i, (S.lift (κ i) - S.diag (κ i))) u)‖ ≤
        aoConst n (K0 S.lo S.hi S.ρ) (K1 S.lo S.hi S.ρ) V M r C cB *
          (D v * D u + ‖diagCLM (fun a => (bB a : ℂ)) v‖ * D u +
            D v * ‖diagCLM (fun a => (bB a : ℂ)) u‖ +
            S.γ * ‖diagCLM (fun a => (bB a : ℂ)) v‖ * ‖diagCLM (fun a => (bB a : ℂ)) u‖)) := by
  have hr : 0 < r := by have := S.hρ; rw [hρr] at this; linarith
  have hM0 : 0 ≤ M := TaylorData.M_nonneg hr S.hlh (hM ⟨0, hd⟩)
  have hK0 := K0_nonneg S.hρ.le S.hlh
  have hK1 := K1_nonneg S.hρ.le S.hlh
  have hβ : 0 ≤ cB⁻¹ := inv_nonneg.mpr hcB.le
  set M1 := V * (2 * M / r) with hM1
  set M2 := V ^ 2 * (16 * M / r ^ 2) with hM2
  have hM10 : 0 ≤ M1 := by positivity
  have hM20 : 0 ≤ M2 := by positivity
  set Cst := aoConst n (K0 S.lo S.hi S.ρ) (K1 S.lo S.hi S.ρ) V M r C cB with hCst
  have hKK : 0 ≤ K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ := by positivity
  constructor
  · -- the rows
    intro i u
    obtain ⟨hid, hfam⟩ := T.taylor_row hr S.hlh hU hRU (hκ i) (hM i) (h0 i) hV
    rw [← hρr] at hid hfam
    have key := S.ao_row T.ξ (κ i) (κ0 i) (T.G (κ i)) hM10 hid hfam bB hcB hB D hD0 hD u
    refine key.trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (hD0 u) (mul_nonneg S.hγ0 (norm_nonneg _))))
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
    have h2 : M1 ≤ M1 + C + M2 := by linarith
    have h3 : 1 + cB⁻¹ ≤ (1 + cB⁻¹) ^ 2 := by nlinarith
    rw [hCst, aoConst]
    calc 2 * (n : ℝ) * (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * M1 * (1 + cB⁻¹)
        ≤ 2 * ((n : ℝ) + 1) ^ 2 * (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * (M1 + C + M2) *
            (1 + cB⁻¹) ^ 2 := by gcongr
      _ = _ := rfl
  · -- the mean
    intro u v
    set κb : (Fin N → ℂ) → ℂ := fun y => (d : ℂ)⁻¹ * ∑ i, κ i y with hκb
    have hκbA : AnalyticOnNhd ℂ κb U := fun y hy =>
      analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => hκ i y hy)
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hκbM : ∀ ζ ∈ polyRect S.lo S.hi r, ‖κb ζ‖ ≤ M := by
      intro ζ hζ
      simp only [hκb, norm_mul, norm_inv, Complex.norm_natCast]
      rw [inv_mul_le_iff₀ hdpos]
      calc ‖∑ i, κ i ζ‖ ≤ ∑ i, ‖κ i ζ‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => hM i ζ hζ
        _ = d * M := by simp
    have hκb0 : ∀ ζ ∈ polyRect S.lo S.hi (r / 2), κb (T.p ζ) = (d : ℂ)⁻¹ * ∑ i, κ0 i := by
      intro ζ hζ
      simp only [hκb]
      congr 1
      exact Finset.sum_congr rfl fun i _ => h0 i ζ hζ
    obtain ⟨hid, hcd, hfam⟩ := T.taylor_mean hr S.hlh hU hRU hκbA hκbM hκb0 hV
    rw [← hρr] at hid hcd hfam
    have hc : ∀ j, IsCoeffFun S.lo S.hi S.ρ (T.c κb j) (C * l) := fun j =>
      ⟨hcd j, by rw [hρr]; exact hH1 j⟩
    have key := S.ao_mean T.ξ κb _ (T.c κb) (T.H κb) hC hM20 hl hid hc hfam bB hcB hB hBl D hD0
      hD u v
    -- the mean of the rows is the row of the mean
    have hmean : (d : ℂ)⁻¹ • ∑ i, (S.lift (κ i) - S.diag (κ i)) = S.lift κb - S.diag κb := by
      rw [hκb, LiftSetting.lift, LiftSetting.diag, liftCLM_smul, diagCLM_smul]
      have e1 : liftCLM S.Ψ (fun a => ∑ i, κ i (fun l => S.w l a)) =
          ∑ i, S.lift (κ i) := liftCLM_sum S.Ψ Finset.univ (fun i a => κ i (fun l => S.w l a))
      have e2 : diagCLM (fun a => ∑ i, κ i (fun l => (S.z l a : ℂ))) =
          ∑ i, S.diag (κ i) := diagCLM_sum Finset.univ (fun i a => κ i (fun l => (S.z l a : ℂ)))
      rw [e1, e2, Finset.sum_sub_distrib, smul_sub]
    rw [hmean]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (by
      have := hD0 u; have := hD0 v; have := S.hγ0; positivity))
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hCst, aoConst]
    have h2 : C + M2 ≤ 2 * (M1 + C + M2) := by linarith
    calc ((n : ℝ) + 1) ^ 2 * (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * (C + M2) * (1 + cB⁻¹) ^ 2
        ≤ ((n : ℝ) + 1) ^ 2 * (K0 S.lo S.hi S.ρ + K1 S.lo S.hi S.ρ) * (2 * (M1 + C + M2)) *
            (1 + cB⁻¹) ^ 2 := by gcongr
      _ = _ := by ring

end CriticalCounting.Walks.Prop31.FC
