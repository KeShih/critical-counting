import CriticalCounting.Walks.Prop31.Glue.SimLift
import CriticalCounting.Walks.Prop31.FC.AOPaper
import CriticalCounting.Walks.Prop31.FC.MLifted
import CriticalCounting.Walks.Prop31.Sec8.Iface

/-!
# Glue/AOW: L7's analytic observation and FC.8 in the weighted model (L8's `PertHyp`)

Lane L12 (glue). Paper (§7, "Checking the perturbation bounds"):

> Replace the inputs by commuting operators differing by at most `γ ≤ r/4` in norm, and let `D(u)²`
> contain each offset error on `u` and its adjoint. Then the new row minus the original satisfies
> (eq:pert) with a constant polynomial in `(M, 1/r, C, c^{-1/2})`.

L7 proves this (`FC.analytic_observation`) on `EuclideanSpace ℂ ι` for lifts `liftCLM Ψ`; L8 consumes
it as `Sec8.PertHyp w C γ R` on the weighted space, for rows `R` whose errors are lift errors
`A_i = Λ.err s K_i`, `A_i^* = Λ.err (¬s) K_i` of a `LiftSys` `Λ`. This file transports L7's theorem
through `Glue/Unitary` and `Glue/SimLift`.

## Main statements
* `pertHyp_of_ao` — **L7 S7.4 ⇒ L8 `PertHyp`**: for a `LiftSetting S` whose similarity is the
  sign-`s` similarity of `Λ` and whose lifted inputs are the lifts of the inputs, a row `R` with
  `K_i = κ_i ∘ z` (real), `A_i = Λ.err s K_i`, `A_i^* = Λ.err (¬s) K_i`, `B ≥ c_B|ξ_j ∘ z|`,
  `B ≥ c_B l`, and `D` dominating the offset errors and their adjoints (weighted norms), satisfies
  `PertHyp w (aoConst …) S.γ R` — exactly L8's hypothesis `hAO` of `chord_THyp`/`lemma81`.
* `pertHyp_of_ao_w` — the same with the setting built from weighted data (`mkSetting`, `ρ = r/2`),
  closeness of the inputs in L8's form `OpLe w (Λ.err s (z l)) γ`, `γ ≤ r/4`.
* FC.8 (iii)/(iv) and FC.8′ (iii)/(iv) in the weighted model: `lifted_fun_bounds_w`,
  `lifted_fun_bound_iv_w`, `mlifted_fun_bounds_w`, `mlifted_fun_bound_iv_w` (operator bounds as
  L8's `OpLe`).

## Deviations
None: the hypotheses are L7's, read through the unitary dictionary.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}

local notation "E" => EuclideanSpace ℂ ι

/-- The weighted average `vavg` of operator images is the image of the averaged operator. -/
lemma vavg_pullOp {d : ℕ} (A : Fin d → E →L[ℂ] E) (u : ι → ℂ) :
    vavg (fun i => pullOp w (A i) u) = pullOp w ((d : ℂ)⁻¹ • ∑ i, A i) u := by
  rw [pullOp_smul, pullOp_sum, vavg, LinearMap.smul_apply, LinearMap.sum_apply]

/-- **The analytic observation (L7 S7.4) gives L8's `PertHyp`.** -/
theorem pertHyp_of_ao (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {N n d : ℕ} (hd : 0 < d) (S : LiftSetting ι N) (hΨ : IsSimLift Λ s S.Ψ)
    (hSw : ∀ l a, S.w l a = (S.z l a : ℂ)) {r : ℝ} (hρr : S.ρ = r / 2)
    (T : TaylorData S.lo S.hi r n) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect S.lo S.hi r ⊆ U) (κ : Fin d → (Fin N → ℂ) → ℂ)
    (hκ : ∀ i, AnalyticOnNhd ℂ (κ i) U) {M : ℝ}
    (hM : ∀ i, ∀ ζ ∈ polyRect S.lo S.hi r, ‖κ i ζ‖ ≤ M) (κ0 : Fin d → ℂ)
    (h0 : ∀ i, ∀ ζ ∈ polyRect S.lo S.hi (r / 2), κ i (T.p ζ) = κ0 i)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ j, l1n (T.v j) ≤ V) {C l : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hH1 : ∀ j, ∀ ζ ∈ polyBdry S.lo S.hi (r / 2),
      ‖T.c (fun y => (d : ℂ)⁻¹ * ∑ i, κ i y) j ζ‖ ≤ C * l)
    (R : Row d ι) (hK : ∀ i a, symOf S.z (κ i) a = (R.K i a : ℂ))
    (hA : ∀ i, R.A i = Λ.err s (R.K i)) (hAs : ∀ i, R.As i = Λ.err (!s) (R.K i))
    {cB : ℝ} (hcB : 0 < cB) (hB : ∀ a j, cB * ‖symOf S.z (T.ξ j) a‖ ≤ R.B a)
    (hBl : ∀ a, cB * l ≤ R.B a)
    (hD : ∀ j u, nrm w (errC Λ s (symOf S.z (T.ξ j)) u) ≤ R.D u ∧
      nrm w (errC Λ (!s) (star (symOf S.z (T.ξ j))) u) ≤ R.D u) :
    PertHyp w (aoConst n (K0 S.lo S.hi S.ρ) (K1 S.lo S.hi S.ρ) V M r C cB) S.γ R := by
  set D : E → ℝ := fun x => R.D (ofW w x) with hDdef
  have hD0 : ∀ x, 0 ≤ D x := fun x => apply_nonneg _ _
  have hDE : ∀ j x, ‖(S.lift (T.ξ j) - S.diag (T.ξ j)) x‖ ≤ D x ∧
      ‖ContinuousLinearMap.adjoint (S.lift (T.ξ j) - S.diag (T.ξ j)) x‖ ≤ D x := by
    intro j x
    have h1 := hD j (ofW w x)
    rw [← pullOp_setting_err S hw hΨ hSw, ← pullOp_setting_err_adj S hw hΨ hSw,
      nrm_pullOp hw, nrm_pullOp hw, toW_ofW hw] at h1
    exact h1
  obtain ⟨ao1, ao2⟩ := analytic_observation S hρr hd T hU hRU κ hκ hM κ0 h0 hV0 hV hC hl hH1
    R.B hcB hB hBl D hD0 hDE
  have hsym : ∀ i, symOf S.z (κ i) = cx (R.K i) := fun i => funext fun a => hK i a
  have hAi : ∀ i, R.A i = pullOp w (S.lift (κ i) - S.diag (κ i)) := by
    intro i; rw [hA, pullOp_setting_err S hw hΨ hSw, hsym, err_eq_errC]
  have hAsi : ∀ i, R.As i = pullOp w (ContinuousLinearMap.adjoint (S.lift (κ i) - S.diag (κ i))) := by
    intro i; rw [hAs, pullOp_setting_err_adj S hw hΨ hSw, hsym, LiftSys.star_cx, err_eq_errC]
  have hDu : ∀ u, D (toW w u) = R.D u := fun u => by rw [hDdef]; simp only [ofW_toW hw]
  have hBu : ∀ u, ‖diagCLM (fun a => (R.B a : ℂ)) (toW w u)‖ = nrm w (dg R.B u) :=
    fun u => (nrm_dg_eq hw R.B u).symm
  refine ⟨fun i u => ?_, fun z u => ?_⟩
  · have h := ao1 i (toW w u)
    rw [hDu, hBu, ← nrm_pullOp hw, ← nrm_pullOp hw, ← hAi, ← hAsi] at h
    exact h
  · have h := ao2 (toW w u) (toW w z)
    rw [hDu, hDu, hBu, hBu, ← ip_pullOp_right hw] at h
    have hbar : R.Abar u = pullOp w ((d : ℂ)⁻¹ • ∑ i, (S.lift (κ i) - S.diag (κ i))) u := by
      rw [Row.Abar, ← vavg_pullOp]
      congr 1; funext i; rw [hAi]
    rw [hbar]
    exact h

/-- **`pertHyp_of_ao` with the setting built from weighted data** (`ρ = r/2`, `γ ≤ r/4`, input
closeness `OpLe w (Λ.err s (z l)) γ`). -/
theorem pertHyp_of_ao_w (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (hΨ : IsSimLift Λ s Ψ) {N n d : ℕ} (hd : 0 < d) (lo hi : Fin N → ℝ) {r γ : ℝ} (hr : 0 < r)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ r / 4) (hlh : ∀ l, lo l ≤ hi l) (z : Fin N → ι → ℝ)
    (hz : ∀ l a, z l a ∈ Set.Icc (lo l) (hi l)) (hzw : ∀ l, OpLe w (Λ.err s (z l)) γ)
    (T : TaylorData lo hi r n) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect lo hi r ⊆ U) (κ : Fin d → (Fin N → ℂ) → ℂ)
    (hκ : ∀ i, AnalyticOnNhd ℂ (κ i) U) {M : ℝ}
    (hM : ∀ i, ∀ ζ ∈ polyRect lo hi r, ‖κ i ζ‖ ≤ M) (κ0 : Fin d → ℂ)
    (h0 : ∀ i, ∀ ζ ∈ polyRect lo hi (r / 2), κ i (T.p ζ) = κ0 i)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ j, l1n (T.v j) ≤ V) {C l : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ l)
    (hH1 : ∀ j, ∀ ζ ∈ polyBdry lo hi (r / 2),
      ‖T.c (fun y => (d : ℂ)⁻¹ * ∑ i, κ i y) j ζ‖ ≤ C * l)
    (R : Row d ι) (hK : ∀ i a, symOf z (κ i) a = (R.K i a : ℂ))
    (hA : ∀ i, R.A i = Λ.err s (R.K i)) (hAs : ∀ i, R.As i = Λ.err (!s) (R.K i))
    {cB : ℝ} (hcB : 0 < cB) (hB : ∀ a j, cB * ‖symOf z (T.ξ j) a‖ ≤ R.B a)
    (hBl : ∀ a, cB * l ≤ R.B a)
    (hD : ∀ j u, nrm w (errC Λ s (symOf z (T.ξ j)) u) ≤ R.D u ∧
      nrm w (errC Λ (!s) (star (symOf z (T.ξ j))) u) ≤ R.D u) :
    PertHyp w (aoConst n (K0 lo hi (r / 2)) (K1 lo hi (r / 2)) V M r C cB) γ R :=
  pertHyp_of_ao hw hd (mkSetting hw hΨ lo hi (r / 2) γ z (by positivity) hγ0 (by linarith) hlh hz hzw)
    hΨ (fun _ _ => rfl) rfl T hU hRU κ hκ hM κ0 h0 hV0 hV hC hl hH1 R hK hA hAs hcB hB hBl hD

/-! ### FC.8 and FC.8′ in the weighted model -/

/-- **FC.8(iii)**, weighted: `‖κ(z̃)‖ ≤ K₀M`, `‖κ(z̃) − κ(z)‖ ≤ K₁Mγ` as `OpLe`. -/
theorem lifted_fun_bounds_w (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {N : ℕ}
    (S : LiftSetting ι N) (hΨ : IsSimLift Λ s S.Ψ) (hSw : ∀ l a, S.w l a = (S.z l a : ℂ))
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect S.lo S.hi S.ρ ⊆ U) (hκ : DifferentiableOn ℂ κ U) {M : ℝ}
    (hM : ∀ ζ ∈ polyBdry S.lo S.hi S.ρ, ‖κ ζ‖ ≤ M) :
    OpLe w (Λ.L s (symOf S.z κ)) (K0 S.lo S.hi S.ρ * M) ∧
      OpLe w (errC Λ s (symOf S.z κ)) (K1 S.lo S.hi S.ρ * M * S.γ) := by
  obtain ⟨h1, h2⟩ := S.fun_bounds hU hRU hκ hM
  refine ⟨?_, ?_⟩
  · rw [← pullOp_setting_lift S hΨ hSw]; exact opLe_pullOp_of_norm_le hw h1
  · rw [← pullOp_setting_err S hw hΨ hSw]; exact opLe_pullOp_of_norm_le hw h2

/-- **FC.8(iv)**, weighted: `‖κ(z̃)‖ ≤ max_a |κ(z(a))| + K₁Mγ`. -/
theorem lifted_fun_bound_iv_w (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {N : ℕ}
    (S : LiftSetting ι N) (hΨ : IsSimLift Λ s S.Ψ) (hSw : ∀ l a, S.w l a = (S.z l a : ℂ))
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect S.lo S.hi S.ρ ⊆ U) (hκ : DifferentiableOn ℂ κ U) {M : ℝ}
    (hM : ∀ ζ ∈ polyBdry S.lo S.hi S.ρ, ‖κ ζ‖ ≤ M) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hκz : ∀ a, ‖symOf S.z κ a‖ ≤ m₀) :
    OpLe w (Λ.L s (symOf S.z κ)) (m₀ + K1 S.lo S.hi S.ρ * M * S.γ) := by
  have h := lifted_fun_bound_iv S.Ψ S.hρ S.hγ S.hlh S.z S.w S.hz S.hzw hU hRU hκ hM hm₀ hκz
  rw [← pullOp_setting_lift S hΨ hSw]
  exact opLe_pullOp_of_norm_le hw h

/-- **FC.8′(iii)** (disjoint ranges), weighted. -/
theorem mlifted_fun_bounds_w (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool} {Ψ : E ≃L[ℂ] E}
    (hΨ : IsSimLift Λ s Ψ) {N : ℕ} {m : Fin N → ℕ} {lo hi : (l : Fin N) → Fin (m l) → ℝ}
    {ρ γ M : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ ρ / 2) (hM0 : 0 ≤ M)
    (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ) (z : Fin N → ι → ℝ)
    (hz : ∀ l a, ∃ k, z l a ∈ Set.Icc (lo l k) (hi l k)) (hzw : ∀ l, OpLe w (Λ.err s (z l)) γ)
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : mRect lo hi ρ ⊆ U)
    (hκ : DifferentiableOn ℂ κ U) (hM : ∀ ζ ∈ mBdry lo hi ρ, ‖κ ζ‖ ≤ M) :
    OpLe w (Λ.L s (symOf z κ)) (mK0 lo hi ρ * M) ∧
      OpLe w (errC Λ s (symOf z κ)) (mK1 lo hi ρ * M * γ) := by
  obtain ⟨h1, h2⟩ := mlifted_fun_bounds Ψ hρ hγ hM0 hlh hsep z (fun l a => (z l a : ℂ)) hz
    (fun l => (opLe_err_iff hw hΨ hγ0 (z l)).1 (hzw l)) hU hRU hκ hM
  refine ⟨?_, ?_⟩
  · rw [hΨ]; exact opLe_pullOp_of_norm_le hw h1
  · rw [errC_eq hw hΨ]; exact opLe_pullOp_of_norm_le hw h2

/-- **FC.8′(iv)** (disjoint ranges), weighted. -/
theorem mlifted_fun_bound_iv_w (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : E ≃L[ℂ] E} (hΨ : IsSimLift Λ s Ψ) {N : ℕ} {m : Fin N → ℕ}
    {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ ρ / 2) (hM0 : 0 ≤ M) (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ)
    (z : Fin N → ι → ℝ) (hz : ∀ l a, ∃ k, z l a ∈ Set.Icc (lo l k) (hi l k))
    (hzw : ∀ l, OpLe w (Λ.err s (z l)) γ) {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hRU : mRect lo hi ρ ⊆ U) (hκ : DifferentiableOn ℂ κ U)
    (hM : ∀ ζ ∈ mBdry lo hi ρ, ‖κ ζ‖ ≤ M) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hκz : ∀ a, ‖symOf z κ a‖ ≤ m₀) :
    OpLe w (Λ.L s (symOf z κ)) (m₀ + mK1 lo hi ρ * M * γ) := by
  have h := mlifted_fun_bound_iv Ψ hρ hγ hM0 hlh hsep z (fun l a => (z l a : ℂ)) hz
    (fun l => (opLe_err_iff hw hΨ hγ0 (z l)).1 (hzw l)) hU hRU hκ hM hm₀ hκz
  rw [hΨ]; exact opLe_pullOp_of_norm_le hw h

end CriticalCounting.Walks.Prop31.Glue
