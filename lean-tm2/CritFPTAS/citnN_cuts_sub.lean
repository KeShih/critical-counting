import CritFPTAS.citnDefsNodes

/-!
# citn node `cuts_sub` (Node CN-G2: SUB at every interior cut of CIT-N)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:416`, theorem `CritFPTAS.CITN.cuts_sub` (v1); its
type is `P_cuts_sub` (`citnDefsNodes.lean:413`).  Proved here as `N.cuts_sub : P_… → P_cuts_sub`
and `N.cuts_sub_proof` (the frozen type written out verbatim after the hypotheses), from the ten
nodes it assumes (`may_assume` of design report §12.5; `cuts_nc` is not used):
`centre_hs` (CN-B2), `clip_tail` (CN-C1), `nys_resid` (CN-C2), `nys_contr` (CN-C2a),
`ldl_whiten` (CN-C3), `sub_nys` (CN-D), `engA_err_c` (CN-A), `ghat_target` (CN-F1),
`gEnt_target` (CN-F2), `centres_mass` (CN-H3).  The universe-polymorphic `P_nys_resid`,
`P_nys_contr`, `P_ldl_whiten` are taken at universe `0` (walk words and features live in `Type`).

Source (contact.md §5.9 items 1–5, corrected by contact.check.md P1–P2): "`kθ` (fixing `θ` and
the clipping coefficient) first, then the table constants, then `kp ≥ C_θ`."

## Proof

* `kθ₀ = ⌈4/c⌉ + 2⌈C⌉ + 1` from `clip_tail`'s `(c, C)`: then `θ = 1/(kθ+1) < 1`,
  `4 log(1+θ) ≤ 4θ ≤ c`, `e^{−cJ₀/2} ≤ X^{−(4kp+kθ+9)}` (`cuts_sub_exp_le`, via
  `Nat.lt_pow_succ_log_self`) and `N_D·C·(n+1)^C ≤ X^{kθ+1}` (`cuts_sub_const_le`).
  `kp₀ = C_θ`, the exponent of `sub_nys` at `θ = 1/(kθ+1)`.
* **Cut data.**  An interior cut is `cutS` (`cuts_sub_cutAt`); its padded columns give the same
  `UU*` as the `m` whitened columns `u'_k = Σ_i W[k,i] y_i` (`cuts_sub_colProj_pad`).
  `cuts_sub_cutS_close`: the masses are in `(0,1]` (`centres_mass`), the symmetrized `G̃` is
  entrywise within `B² s/√M_A2` of the Gram (`engA_err_c` + `gEnt_target` on the grid
  `(kθ+2)^{−2J}`, `cuts_sub_ygFin_grid`), so its quadratic form is within `ζ_G`
  (`cuts_sub_gram_quad`); `G̃ + δ²C⁻¹` is positive definite, so `ldlQ` returns `psd` with `D > 0`
  (`KLA.ldlQ_posDef`, `KLA.ldlQ_sound`), `L·invQ L = 1` (`InvQUnitLowerStmt`), the pivots satisfy
  `|D̂²D − 1| ≤ ρ` (`KLA.sqrtLoRel_bracket`), and `ldl_whiten` (2) gives
  `‖(UU* − Π)f‖ ≤ τ‖f‖`, `τ = 2ζ_G/δ² + ρ(1 + 2ζ_G/δ²) ≤ 1/(3X^{kθ+kp+2})` (`cuts_sub_tau_le`).
* **(b)** `‖1 − UU*‖ ≤ 1 + τ`: `nys_contr` and the triangle inequality (`cuts_sub_hb_gen`).
* **(a)** `‖(1 − UU*)V‖ ≤ 2X^{−(kp+2)}`: `nys_resid` (`cuts_sub_resid`) with `δ₁ = δ`
  (`clip_tail` (1)) and `δ₂ = s(J+1)B⁴(1/√M_c + √(48ζ_A)) ≤ δ²/4` (`centre_hs`, with `hA` from
  `engA_err_c` + `ghat_target` at `M_A1`: `cuts_sub_ghat_err`, `cuts_sub_MA1_le`,
  `cuts_sub_delta2_le`), so `‖(1 − Π)V‖² ≤ 2δ`; and `‖(Π − UU*)V‖² ≤ τ²‖V‖² ≤ τ²‖K‖_HS`
  (`cuts_sub_feat_bound`, `cuts_sub_vD_kernel` from `I4.kernel_eq`; `clip_tail` (2)), which is
  `≤ (X^{−(kp+2)}/2)²` (`cuts_sub_beta2_le`) (`cuts_sub_ha_gen`).
* **CN-D** at `ε₁ = 1/X`, `β = 2X^{−(kp+2)}`, `ρ' = τ`; the accuracy is
  `≤ 4(n+1)/X ≤ min(η,1)/(8(h+1))` (`cuts_sub_final_le`, `cuts_sub_Xb_facts`).

## Reuse

`I4.kernel_eq` (IntegT4Sub); `KLA.ldlQ_posDef`, `KLA.ldlQ_sound`, `KLA.sqrtLoRel_bracket`
(klakitDefsLA); `CITN.length_le_widthOf` (CITNSem); `Walks.Cost.OnGrid.zero`, `.mono`;
the weighted Cauchy–Schwarz pattern of `citnN_nys_resid.lean` (`nysResid_wip_sq_le`,
`nysResid_qf_sq_le`, re-proved here under the `cuts_sub_` prefix since node files may not import
each other); Mathlib `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `Finset.sum_mul_sq_le_sq_mul_sq`,
`sq_sum_le_card_mul_sum_sq`, `Fintype.sum_of_injective`, `Fin.castLE_injective`,
`Fin.sum_univ_fun_getElem`, `List.single_le_sum`, `Nat.lt_pow_succ_log_self`,
`Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_natCast`, `Real.log_le_sub_one_of_pos`,
`Real.add_one_le_exp`, `Real.exp_nat_mul`, `Real.le_sqrt`, `Real.sqrt_le_left`, `Nat.le_ceil`,
`Nat.lt_two_pow_self`, `Array.getElem?_ofFn`, `Array.getD_eq_getD_getElem?`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)
open scoped Matrix RealInnerProductSpace

universe u

/-! ## 1. Weighted `L²(μ)` on a finite set -/

section Weighted

variable {ι : Type*} [Fintype ι]

theorem cuts_sub_wsq_nonneg {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (f : ι → ℝ) : 0 ≤ wsq μ f :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)

/-- Weighted Cauchy–Schwarz. -/
theorem cuts_sub_wip_sq_le {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (f g : ι → ℝ) :
    wip μ f g ^ 2 ≤ wsq μ f * wsq μ g := by
  unfold wip wsq
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => mul_nonneg (hμ p) (sq_nonneg _))
    (fun p _ => mul_nonneg (hμ p) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))

/-- Minkowski in `L²(μ)`, squared form. -/
theorem cuts_sub_wsq_add_le {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (f g k : ι → ℝ)
    (hk : ∀ p, k p = f p + g p) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : wsq μ f ≤ A ^ 2) (hg : wsq μ g ≤ B ^ 2) : wsq μ k ≤ (A + B) ^ 2 := by
  have e : wsq μ k = wsq μ f + 2 * wip μ f g + wsq μ g := by
    unfold wsq wip
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hk p]; ring
  have h1 : |wip μ f g| ≤ A * B := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hA hB)
    calc wip μ f g ^ 2 ≤ wsq μ f * wsq μ g := cuts_sub_wip_sq_le hμ f g
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hf hg (cuts_sub_wsq_nonneg hμ g) (sq_nonneg _)
      _ = (A * B) ^ 2 := by ring
  have h2 := (abs_le.1 h1).2
  rw [e]
  nlinarith

theorem cuts_sub_wsq_sub_comm (μ : ι → ℝ) (f g : ι → ℝ) :
    wsq μ (fun p => f p - g p) = wsq μ (fun p => g p - f p) := by
  unfold wsq
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The feature bound** `‖V x‖²_μ ≤ ‖K‖_HS ‖x‖²` when `Σ_S v_S(p) v_S(q) = K(p,q)` on the
support of `μ` (`‖Vx‖⁴ = ⟨x, V*Vx⟩² ≤ ‖x‖²‖V*Vx‖²` and `‖V*Vx‖² = ⟨Vx, K Vx⟩ ≤ ‖K‖_HS ‖Vx‖²`). -/
theorem cuts_sub_feat_bound {σ : Type*} [Fintype σ] {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p)
    (v : σ → ι → ℝ) (K : ι → ι → ℝ)
    (hK : ∀ p q, 0 < μ p → 0 < μ q → ∑ S, v S p * v S q = K p q) (x : σ → ℝ) :
    wsq μ (fun p => ∑ S, x S * v S p) ≤ Real.sqrt (hsSq μ K) * ∑ S, x S ^ 2 := by
  set f : ι → ℝ := fun p => ∑ S, x S * v S p with hf
  set N := wsq μ f with hNdef
  set g : σ → ℝ := fun S => ∑ p, μ p * f p * v S p with hg
  have hN : N = ∑ S, x S * g S := by
    calc N = ∑ p, ∑ S, μ p * f p * (x S * v S p) := by
          simp only [hNdef, wsq]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]
          show μ p * f p ^ 2 = μ p * f p * f p
          ring
      _ = ∑ S, x S * g S := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [hg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
  have hN0 : 0 ≤ N := cuts_sub_wsq_nonneg hμ f
  have hCS : N ^ 2 ≤ (∑ S, x S ^ 2) * ∑ S, g S ^ 2 := by
    rw [hN]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- `Σ g² = ⟨f, K f⟩`
  have hG : ∑ S, g S ^ 2 = ∑ p, ∑ q, μ p * μ q * f p * f q * K p q := by
    calc ∑ S, g S ^ 2 = ∑ S, ∑ p, ∑ q, μ p * μ q * f p * f q * (v S p * v S q) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          simp only [hg, sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ p, ∑ q, μ p * μ q * f p * f q * ∑ S, v S p * v S q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          exact (Finset.mul_sum _ _ _).symm
      _ = ∑ p, ∑ q, μ p * μ q * f p * f q * K p q := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rcases (hμ p).eq_or_lt with hp | hp
          · rw [← hp]; ring
          rcases (hμ q).eq_or_lt with hq | hq
          · rw [← hq]; ring
          rw [hK p q hp hq]
  -- `⟨f, K f⟩² ≤ ‖K‖²_HS ‖f‖⁴`
  have hQ : (∑ p, ∑ q, μ p * μ q * f p * f q * K p q) ^ 2 ≤ hsSq μ K * N ^ 2 := by
    have e1 : ∑ p, ∑ q, μ p * μ q * f p * f q * K p q =
        ∑ z : ι × ι, μ z.1 * μ z.2 * f z.1 * f z.2 * K z.1 z.2 := by
      simp only [Fintype.sum_prod_type]
    have e2 : hsSq μ K = ∑ z : ι × ι, μ z.1 * μ z.2 * K z.1 z.2 ^ 2 := by
      simp only [hsSq, Fintype.sum_prod_type]
    have e3 : N ^ 2 = ∑ z : ι × ι, μ z.1 * μ z.2 * (f z.1 ^ 2 * f z.2 ^ 2) := by
      rw [hNdef, wsq, sq, Finset.sum_mul_sum]
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2, e3, mul_comm]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => ?_) (fun z _ => ?_)
      (fun z _ => le_of_eq (by ring))
    · exact mul_nonneg (mul_nonneg (hμ _) (hμ _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · exact mul_nonneg (mul_nonneg (hμ _) (hμ _)) (sq_nonneg _)
  have hH0 : 0 ≤ hsSq μ K :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (mul_nonneg (hμ p) (hμ q)) (sq_nonneg _)
  have hg2 : ∑ S, g S ^ 2 ≤ Real.sqrt (hsSq μ K) * N := by
    rw [hG]
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hN0))
    rw [mul_pow, Real.sq_sqrt hH0]
    exact hQ
  have hx0 : 0 ≤ ∑ S, x S ^ 2 := Finset.sum_nonneg fun S _ => sq_nonneg _
  have key : N ^ 2 ≤ N * (Real.sqrt (hsSq μ K) * ∑ S, x S ^ 2) := by
    calc N ^ 2 ≤ (∑ S, x S ^ 2) * ∑ S, g S ^ 2 := hCS
      _ ≤ (∑ S, x S ^ 2) * (Real.sqrt (hsSq μ K) * N) := mul_le_mul_of_nonneg_left hg2 hx0
      _ = N * (Real.sqrt (hsSq μ K) * ∑ S, x S ^ 2) := by ring
  have hR : 0 ≤ Real.sqrt (hsSq μ K) * ∑ S, x S ^ 2 := mul_nonneg (Real.sqrt_nonneg _) hx0
  show N ≤ _
  nlinarith

/-- Zero-padded columns do not change `UU*`. -/
theorem cuts_sub_colProj_pad (μ : ι → ℝ) {m r : ℕ} (hmr : m ≤ r) (u : Fin r → ι → ℝ)
    (u' : Fin m → ι → ℝ)
    (hu : ∀ (k : Fin r) p, u k p = if hk : k.val < m then u' ⟨k.val, hk⟩ p else 0)
    (f : ι → ℝ) : colProj μ u f = colProj μ u' f := by
  funext p
  unfold colProj
  symm
  refine Fintype.sum_of_injective (Fin.castLE hmr) (Fin.castLE_injective hmr) _ _ ?_ ?_
  · intro k hk
    have hk' : ¬ k.val < m := fun h => hk ⟨⟨k.val, h⟩, Fin.ext rfl⟩
    have hz : u k = fun _ => 0 := funext fun p => by rw [hu, dif_neg hk']
    simp [hz, wip]
  · intro i
    have hz : u (Fin.castLE hmr i) = u' i := funext fun p => by rw [hu]; simp
    rw [hz]

/-- A quadratic form with entrywise-small coefficients. -/
theorem cuts_sub_quad_le {m : ℕ} (E : Fin m → Fin m → ℝ) (e : ℝ) (he : ∀ i k, |E i k| ≤ e)
    (x : Fin m → ℝ) : |∑ i, ∑ k, x i * x k * E i k| ≤ e * m * ∑ i, x i ^ 2 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he ⟨0, hm⟩ ⟨0, hm⟩)
  have h1 : |∑ i, ∑ k, x i * x k * E i k| ≤ ∑ i, ∑ k, |x i| * |x k| * e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (he i k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : ∑ i, ∑ k, |x i| * |x k| * e = e * (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  have h3 : (∑ i, |x i|) ^ 2 ≤ (m : ℝ) * ∑ i, x i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := fun i => |x i|)
    simpa [sq_abs] using this
  calc |∑ i, ∑ k, x i * x k * E i k| ≤ e * (∑ i, |x i|) ^ 2 := h2 ▸ h1
    _ ≤ e * ((m : ℝ) * ∑ i, x i ^ 2) := mul_le_mul_of_nonneg_left h3 he0
    _ = e * m * ∑ i, x i ^ 2 := by ring

/-- **`‖1 − UU*‖ ≤ 1 + τ`** from `‖(1 − Π)f‖ ≤ ‖f‖` (Lemma 7 (1)) and `‖(UU* − Π)f‖ ≤ τ‖f‖`
(Lemma 8), `UU*` read on zero-padded columns. -/
theorem cuts_sub_hb_gen {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) {r m : ℕ} (u : Fin r → ι → ℝ)
    (u' : Fin m → ι → ℝ) (Pi : (ι → ℝ) → ι → ℝ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hpad : ∀ f, colProj μ u f = colProj μ u' f)
    (hW : ∀ f, wsq μ (fun p => colProj μ u' f p - Pi f p) ≤ τ ^ 2 * wsq μ f)
    (hCo : ∀ f, wsq μ (fun p => f p - Pi f p) ≤ wsq μ f) (f : ι → ℝ) :
    wsq μ (fun p => f p - colProj μ u f p) ≤ (1 + τ) ^ 2 * wsq μ f := by
  rw [hpad]
  have hf0 := cuts_sub_wsq_nonneg hμ f
  have h1 := cuts_sub_wsq_add_le hμ (fun p => f p - Pi f p) (fun p => Pi f p - colProj μ u' f p)
    (fun p => f p - colProj μ u' f p) (fun p => by ring)
    (Real.sqrt_nonneg (wsq μ f)) (mul_nonneg hτ0 (Real.sqrt_nonneg (wsq μ f)))
    (by rw [Real.sq_sqrt hf0]; exact hCo f)
    (by rw [mul_pow, Real.sq_sqrt hf0, cuts_sub_wsq_sub_comm]; exact hW f)
  calc _ ≤ (Real.sqrt (wsq μ f) + τ * Real.sqrt (wsq μ f)) ^ 2 := h1
    _ = (1 + τ) ^ 2 * wsq μ f := by
        rw [show Real.sqrt (wsq μ f) + τ * Real.sqrt (wsq μ f) =
          (1 + τ) * Real.sqrt (wsq μ f) by ring, mul_pow, Real.sq_sqrt hf0]

/-- **`‖(1 − UU*)V‖ ≤ 2ρ`** from `‖(1 − Π)V x‖² ≤ A‖x‖²` (Lemma 7 (4)), `‖V x‖² ≤ S‖x‖²` and
`‖(UU* − Π)f‖ ≤ τ‖f‖` (Lemma 8), once `A ≤ (3ρ/2)²` and `τ²S ≤ (ρ/2)²`. -/
theorem cuts_sub_ha_gen {σ : Type*} [Fintype σ] {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) {r m : ℕ}
    (u : Fin r → ι → ℝ) (u' : Fin m → ι → ℝ) (Pi : (ι → ℝ) → ι → ℝ) (v : σ → ι → ℝ)
    (τ A S ρ : ℝ) (hρ : 0 ≤ ρ)
    (hpad : ∀ f, colProj μ u f = colProj μ u' f)
    (hW : ∀ f, wsq μ (fun p => colProj μ u' f p - Pi f p) ≤ τ ^ 2 * wsq μ f)
    (hres : ∀ x : σ → ℝ, wsq μ (fun p => (∑ k, x k * v k p) - Pi (fun p' => ∑ k, x k * v k p') p) ≤
      A * ∑ k, x k ^ 2)
    (hA : A ≤ ((3 / 2) * ρ) ^ 2)
    (hV : ∀ x : σ → ℝ, wsq μ (fun p => ∑ k, x k * v k p) ≤ S * ∑ k, x k ^ 2)
    (hτS : τ ^ 2 * S ≤ ((1 / 2) * ρ) ^ 2) (x : σ → ℝ) :
    wsq μ (fun p => ∑ k, x k * v k p - colProj μ u (fun p' => ∑ k, x k * v k p') p) ≤
      (2 * ρ) ^ 2 * ∑ k, x k ^ 2 := by
  rw [hpad]
  set g : ι → ℝ := fun p' => ∑ k, x k * v k p' with hg
  set T : ℝ := ∑ k, x k ^ 2 with hT
  show wsq μ (fun p => g p - colProj μ u' g p) ≤ (2 * ρ) ^ 2 * T
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsT := Real.sq_sqrt hT0
  have h1 : wsq μ (fun p => g p - Pi g p) ≤ ((3 / 2) * ρ * Real.sqrt T) ^ 2 := by
    have hr' : wsq μ (fun p => g p - Pi g p) ≤ A * T := hres x
    refine hr'.trans ?_
    rw [mul_pow, hsT]
    exact mul_le_mul_of_nonneg_right hA hT0
  have h2 : wsq μ (fun p => Pi g p - colProj μ u' g p) ≤ ((1 / 2) * ρ * Real.sqrt T) ^ 2 := by
    rw [cuts_sub_wsq_sub_comm]
    have hV' : wsq μ g ≤ S * T := hV x
    calc wsq μ (fun p => colProj μ u' g p - Pi g p) ≤ τ ^ 2 * wsq μ g := hW g
      _ ≤ τ ^ 2 * (S * T) := mul_le_mul_of_nonneg_left hV' (sq_nonneg _)
      _ = (τ ^ 2 * S) * T := by ring
      _ ≤ ((1 / 2) * ρ) ^ 2 * T := mul_le_mul_of_nonneg_right hτS hT0
      _ = ((1 / 2) * ρ * Real.sqrt T) ^ 2 := by rw [mul_pow (1 / 2 * ρ), hsT]
  have h3 := cuts_sub_wsq_add_le hμ (fun p => g p - Pi g p) (fun p => Pi g p - colProj μ u' g p)
    (fun p => g p - colProj μ u' g p) (fun p => by ring)
    (mul_nonneg (mul_nonneg (by norm_num) hρ) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hρ) (Real.sqrt_nonneg _)) h1 h2
  calc _ ≤ ((3 / 2) * ρ * Real.sqrt T + (1 / 2) * ρ * Real.sqrt T) ^ 2 := h3
    _ = (2 * ρ) ^ 2 * T := by
        rw [show (3 / 2) * ρ * Real.sqrt T + (1 / 2) * ρ * Real.sqrt T = (2 * ρ) * Real.sqrt T by
          ring, mul_pow, hsT]

end Weighted

/-! ## 2. Arrays, cut data, grids -/

section Data

theorem cuts_sub_aget_mkArr {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (k : Fin n) :
    aget (mkArr f) i.val k.val = f i k := by
  simp [aget, mkArr, Array.getD_eq_getD_getElem?]

theorem cuts_sub_arrMat_mkArr {m : ℕ} (f : Fin m → Fin m → ℚ) : arrMat m (mkArr f) = f := by
  funext i k
  exact cuts_sub_aget_mkArr f i k

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- An interior cut of CIT-N is the Nyström cut `cutS`. -/
theorem cuts_sub_cutAt (P : DirectedProblem V d) (q : Par) {h j : ℕ} (hj : j < h) (hj0 : j ≠ 0) :
    cutAt P (citCuts P q h) j = cutS P q j := by
  unfold cutAt citCuts
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hj, cutD, hj0]

/-- `(1+θ)^e / B²` with `θ = 1/(k+1)`, `B = (1+θ)^J`, `e ≤ 2J` lies on the grid `(k+2)^{-2J}`
with modulus `1`. -/
theorem cuts_sub_grid (k J e : ℕ) (he : e ≤ 2 * J) :
    OnGrid ((k + 2) ^ (2 * J)) 1
      ((1 + 1 / ((k : ℚ) + 1)) ^ e / ((1 + 1 / ((k : ℚ) + 1)) ^ J) ^ 2) := by
  have hk : (0 : ℚ) < k + 1 := by positivity
  have h1 : 1 + 1 / ((k : ℚ) + 1) = ((k : ℚ) + 2) / ((k : ℚ) + 1) := by field_simp; ring
  obtain ⟨t, ht⟩ : ∃ t, 2 * J = e + t := ⟨2 * J - e, by omega⟩
  have hB : ((1 + 1 / ((k : ℚ) + 1)) ^ J) ^ 2 = (1 + 1 / ((k : ℚ) + 1)) ^ (e + t) := by
    rw [← pow_mul, mul_comm J 2, ht]
  rw [hB, h1]
  have hk2 : (0 : ℚ) < k + 2 := by positivity
  have hval : (((k : ℚ) + 2) / ((k : ℚ) + 1)) ^ e / (((k : ℚ) + 2) / ((k : ℚ) + 1)) ^ (e + t) =
      ((k : ℚ) + 1) ^ t / ((k : ℚ) + 2) ^ t := by
    rw [pow_add, div_pow, div_pow]
    field_simp
  rw [hval]
  refine ⟨((k : ℤ) + 1) ^ t * ((k : ℤ) + 2) ^ e, ?_, ?_⟩
  · push_cast
    rw [ht, pow_add]
    field_simp
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    push_cast
    rw [one_mul]
    exact pow_le_pow_left₀ hk.le (by linarith) t

theorem cuts_sub_grid_zero (D : ℕ) : OnGrid D 1 0 :=
  CriticalCounting.Walks.Cost.OnGrid.zero.mono zero_le_one

/-- The final weight of the centre Gram (`ghat`) is on the grid. -/
theorem cuts_sub_cgFin_grid (k J : ℕ) (u : CSt V J 0) :
    OnGrid ((k + 2) ^ (2 * J)) 1
      (cgFin (1 / ((k : ℚ) + 1)) ((1 + 1 / ((k : ℚ) + 1)) ^ J) J u) := by
  rcases u with ⟨_ | ⟨p, c⟩, a, b, t⟩
  · exact cuts_sub_grid_zero _
  · simp only [cgFin]
    split_ifs with hab
    · exact cuts_sub_grid k J (2 * a.val) (by omega)
    · exact cuts_sub_grid_zero _

/-- The final weight of the Gram of the centres (`gEnt`) is on the grid. -/
theorem cuts_sub_ygFin_grid (k J : ℕ) (δi δk : Option (Option V × V)) (u : CSt V J 0) :
    OnGrid ((k + 2) ^ (2 * J)) 1
      (ygFin (1 / ((k : ℚ) + 1)) ((1 + 1 / ((k : ℚ) + 1)) ^ J) J δi δk u) := by
  rcases u with ⟨w, a, b, t⟩
  simp only [ygFin]
  split_ifs with hab
  · exact cuts_sub_grid k J (a.val + b.val) (by omega)
  · exact cuts_sub_grid_zero _

end Data

/-- `SubAt` is monotone in the accuracy. -/
theorem cuts_sub_subAt_mono {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h j : ℕ) {r : ℕ}
    (u : Fin r → Word d j → ℝ) {ε ε' : ℝ} (hle : ε ≤ ε') (hS : SubAt P 𝔗 h j u ε) :
    SubAt P 𝔗 h j u ε' := by
  intro E _ _ _ M v hM hv Z
  exact (hS E M v hM hv Z).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

/-! ## 3. The whitened columns are close to the Nyström projection (Lemma 8 at CIT-N's data) -/

section Whiten

variable {ι : Type u} [Fintype ι]

/-- `‖Σ x_i y_i‖²_μ = Σ_{i,k} x_i x_k G_{ik}`. -/
theorem cuts_sub_wsq_comb (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (x : Fin m → ℝ) :
    wsq μ (fun p => ∑ i, x i * y i p) = ∑ i, ∑ k, x i * x k * gramM μ y i k := by
  calc wsq μ (fun p => ∑ i, x i * y i p)
        = ∑ p, ∑ i, ∑ k, x i * x k * (μ p * y i p * y k p) := by
          unfold wsq
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, x i * x k * gramM μ y i k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [gramM, wip, Finset.mul_sum]

/-- **The whitened columns of a cut** (`whitenArr` of `G̃ + δ²C⁻¹`): `‖(UU* − Π)f‖ ≤
(2ζ_G/δ² + ρ(1 + 2ζ_G/δ²))‖f‖` — Lemma 8 (CN-C3) after `ldlQ` (positive definite input, so the
`psd` branch with `D > 0`: `KLA.ldlQ_posDef`, `KLA.ldlQ_sound`), `L·invQ L = 1` (`hInv`) and the
pivot brackets `KLA.sqrtLoRel_bracket`. -/
theorem cuts_sub_whiten (H_ldl_whiten : P_ldl_whiten.{u}) (hInv : InvQUnitLowerStmt)
    (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (hδ : 0 < δ)
    (Gt : Matrix (Fin m) (Fin m) ℚ) (hGs : ∀ i k, Gt i k = Gt k i) (ζG : ℝ) (hζ0 : 0 ≤ ζG)
    (hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2)
    (ρ : ℚ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) (f : ι → ℝ) :
    wsq μ (fun p => colProj μ (fun (k : Fin m) p' => ∑ i,
        (aget (whitenArr m (Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) ρ) k.val i.val : ℝ) *
          y i p') f p -
        nysProj μ y (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) f p) ≤
      (2 * ζG / (δ : ℝ) ^ 2 + (ρ : ℝ) * (1 + 2 * ζG / (δ : ℝ) ^ 2)) ^ 2 * wsq μ f := by
  set S : Matrix (Fin m) (Fin m) ℚ := Gt + Matrix.diagonal (fun i => δ ^ 2 / c i) with hSdef
  have hS : ∀ i k, S i k = S k i := by
    intro i k
    simp only [hSdef, Matrix.add_apply, Matrix.diagonal_apply, hGs i k]
    by_cases hik : i = k
    · subst hik; rfl
    · rw [if_neg hik, if_neg (Ne.symm hik)]
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hpd : ∀ x : Fin m → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x) := by
    intro x hx
    have hq : x ⬝ᵥ (S *ᵥ x) = ∑ i, ∑ k, x i * x k * Gt i k + ∑ i, δ ^ 2 / c i * x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, hSdef, Matrix.add_apply, Matrix.diagonal_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      have e : ∀ k, x i * ((Gt i k + if i = k then δ ^ 2 / c i else 0) * x k) =
          x i * x k * Gt i k + if i = k then δ ^ 2 / c i * x i ^ 2 else 0 := by
        intro k
        split_ifs with h
        · subst h; ring
        · ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    set xr : Fin m → ℝ := fun i => (x i : ℝ) with hxr
    have hqR : ((x ⬝ᵥ (S *ᵥ x) : ℚ) : ℝ) = ∑ i, ∑ k, xr i * xr k * (Gt i k : ℝ) +
        ∑ i, (δ : ℝ) ^ 2 / (c i : ℝ) * xr i ^ 2 := by
      rw [hq]; push_cast; rfl
    have hgram : 0 ≤ ∑ i, ∑ k, xr i * xr k * gramM μ y i k := by
      rw [← cuts_sub_wsq_comb]
      exact cuts_sub_wsq_nonneg hμ _
    have hsplit : ∑ i, ∑ k, xr i * xr k * (Gt i k : ℝ) =
        ∑ i, ∑ k, xr i * xr k * ((Gt i k : ℝ) - gramM μ y i k) +
          ∑ i, ∑ k, xr i * xr k * gramM μ y i k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    have hGx := (abs_le.1 (hG xr)).1
    have hdiag : (δ : ℝ) ^ 2 * ∑ i, xr i ^ 2 ≤ ∑ i, (δ : ℝ) ^ 2 / (c i : ℝ) * xr i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hc0 : (0 : ℝ) < c i := by exact_mod_cast (hc i).1
      have hc1 : (c i : ℝ) ≤ 1 := by exact_mod_cast (hc i).2
      rw [le_div_iff₀ hc0]
      nlinarith [sq_nonneg (δ : ℝ)]
    have hT : 0 < ∑ i, xr i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      have hi' : 0 < xr i ^ 2 := by
        have hi' : x i ≠ 0 := hi
        have : xr i ≠ 0 := by simp [hxr, hi']
        positivity
      exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun i => xr i ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have hpos : (0 : ℝ) < ((x ⬝ᵥ (S *ᵥ x) : ℚ) : ℝ) := by
      rw [hqR, hsplit]
      have hδ2 : 0 < (δ : ℝ) ^ 2 := by positivity
      nlinarith
    exact_mod_cast hpos
  obtain ⟨L, D, hldl, hDpos⟩ := ldlQ_posDef hS hpd
  obtain ⟨hLDL, -, hL1, hL0⟩ := ldlQ_sound hS hldl
  have hLi : L * invQ m L = 1 := hInv L hL1 hL0
  set dh : Fin m → ℚ := fun k => sqrtLoRel (1 / D k) ρ with hdhdef
  have hdh : ∀ i, |(dh i : ℝ) ^ 2 * (D i : ℝ) - 1| ≤ (ρ : ℝ) := by
    intro i
    have hD := hDpos i
    obtain ⟨h1, h2⟩ := sqrtLoRel_bracket (one_div_pos.2 hD) hρ0 (by linarith)
    have hq : |dh i ^ 2 * D i - 1| ≤ ρ := by
      have e1 := mul_le_mul_of_nonneg_right h1 hD.le
      have e2 := mul_le_mul_of_nonneg_right h2 hD.le
      rw [mul_assoc, one_div_mul_cancel hD.ne', mul_one] at e1
      rw [one_div_mul_cancel hD.ne'] at e2
      rw [abs_le]
      exact ⟨by simp only [hdhdef]; linarith, by simp only [hdhdef]; linarith⟩
    exact_mod_cast hq
  have hW : whitenArr m S ρ = mkArr (fun k i => dh k * invQ m L k i) := by
    unfold whitenArr
    rw [hldl]
    dsimp only
    congr 1
    funext k i
    rw [if_pos (hDpos k)]
  have hw := (H_ldl_whiten μ hμ y c hc δ hδ Gt hGs ζG hζ0 hζ hG L D hLDL (invQ m L) hLi dh
    (ρ : ℝ) (by positivity)
    (by rw [show (1 : ℝ) / 2 = ((1 / 2 : ℚ) : ℝ) by norm_num]; exact_mod_cast hρ) hdh).2 f
  rw [hW]
  simp only [cuts_sub_aget_mkArr]
  exact hw

end Whiten

/-! ## 4. Walk-level glue: kernels, Gram accuracy, the Nyström residual of the features -/

section WalkGlue

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem cuts_sub_lm_nonneg (P : DirectedProblem V d) {s : ℕ} (w : Word d s) : 0 ≤ lm P w := by
  unfold lm
  split_ifs
  · unfold mass; positivity
  · exact le_rfl

theorem cuts_sub_live_of_lm_pos (P : DirectedProblem V d) {s : ℕ} {w : Word d s}
    (h : 0 < lm P w) : P.live w := by
  unfold lm at h
  split_ifs at h with hl
  · exact hl
  · exact absurd h (lt_irrefl 0)

theorem cuts_sub_endDart_of_live (P : DirectedProblem V d) {s : ℕ} {w : Word d s}
    (h : P.live w) : ∃ δ, I14.endDart P w = some δ := by
  unfold DirectedProblem.live at h
  unfold I14.endDart
  cases hr : P.run w with
  | none => rw [hr] at h; cases h
  | some st => exact ⟨(st.pred, st.cur), rfl⟩

/-- The features reproduce the kernel at a live word (`I4.kernel_eq`, block-diagonal over end
darts). -/
theorem cuts_sub_vD_kernel (P : DirectedProblem V d) {θ : ℝ} (hθ : 0 ≤ θ) {s : ℕ}
    (p q : Word d s) (hp : P.live p) :
    ∑ x : (Option V × V) × Finset (V × MoveType V d), vD P θ x p * vD P θ x q = Kf P θ p q := by
  obtain ⟨δp, hδp⟩ := cuts_sub_endDart_of_live P hp
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single δp]
  · by_cases hq : I14.endDart P q = some δp
    · simp only [vD, hδp, hq, if_true]
      rw [I4.kernel_eq P hθ]
      unfold Kf
      rw [hδp, hq, if_pos rfl]
    · simp only [vD, hδp, hq, if_true, if_false, mul_zero, Finset.sum_const_zero]
      unfold Kf
      rw [if_neg]
      rw [hδp]
      exact fun h => hq h.symm
  · intro δ _ hne
    have : I14.endDart P p ≠ some δ := by
      rw [hδp]; exact fun h => hne (Option.some_injective _ h).symm
    simp [vD, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cuts_sub_K0_symm (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) {s : ℕ} (q q' : Word d s) :
    K0 P θ J q q' = K0 P θ J q' q := by
  unfold K0 Kf
  rw [Finset.inter_comm]
  by_cases h : I14.endDart P q = I14.endDart P q'
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem cuts_sub_hsSq_congr {ι : Type*} [Fintype ι] {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p)
    (A A' : ι → ι → ℝ) (h : ∀ p q, 0 < μ p → 0 < μ q → A p q = A' p q) :
    hsSq μ A = hsSq μ A' := by
  unfold hsSq
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rcases (hμ p).eq_or_lt with hp | hp
  · rw [← hp]; ring
  rcases (hμ q).eq_or_lt with hq | hq
  · rw [← hq]; ring
  rw [h p q hp hq]

/-- **The feature norm** `‖V x‖²_μ ≤ ‖K‖_HS ‖x‖²` on live words. -/
theorem cuts_sub_vD_bound (P : DirectedProblem V d) {θ : ℝ} (hθ : 0 ≤ θ) (s : ℕ)
    (x : (Option V × V) × Finset (V × MoveType V d) → ℝ) :
    wsq (lm P) (fun w : Word d s => ∑ y, x y * vD P θ y w) ≤
      Real.sqrt (hsSq (lm P) (fun q q' : Word d s => Kf P θ q q')) * ∑ y, x y ^ 2 :=
  cuts_sub_feat_bound (fun w => cuts_sub_lm_nonneg P w) (fun y w => vD P θ y w) _
    (fun p q hp _ => cuts_sub_vD_kernel P hθ p q (cuts_sub_live_of_lm_pos P hp)) x

/-- **Gram entries of the centres** (CN-A at the instance of `gEnt`, CN-F2). -/
theorem cuts_sub_gEnt_err (hEA : EngASpecStmt) (H_engA_err_c : P_engA_err_c)
    (H_gEnt_target : P_gEnt_target) (hd : 1 ≤ d) (P : DirectedProblem V d) (k J s MA : ℕ)
    (hMA : 1 ≤ MA) (θ B : ℚ) (hθ : θ = 1 / ((k : ℚ) + 1)) (hB : B = (1 + θ) ^ J)
    (c c' : HRec V d) :
    |(gEnt P θ B J s MA c c' : ℝ) - ∑ q : Word d s, lm P q * yC P θ J c q * yC P θ J c' q| ≤
      (B : ℝ) ^ 2 * s / Real.sqrt MA := by
  subst hθ hB
  have hB0 : ((1 + 1 / ((k : ℚ) + 1)) ^ J) ≠ 0 := by positivity
  rw [← H_gEnt_target hd P _ _ hB0 J s c c']
  have he := H_engA_err_c hEA hd P ⟨J, c.D, c'.D, [], none⟩ 0 s
    (ygFin (1 / ((k : ℚ) + 1)) ((1 + 1 / ((k : ℚ) + 1)) ^ J) J c.u.toDart c'.u.toDart)
    ((k + 2) ^ (2 * J)) (by positivity) (fun u => cuts_sub_ygFin_grid k J _ _ u) MA hMA
  unfold gEnt
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- **Centre-Gram estimates** (CN-A at the instance of `ghat`, CN-F1), in the form of
`centre_hs`'s hypothesis. -/
theorem cuts_sub_ghat_err (hEA : EngASpecStmt) (H_engA_err_c : P_engA_err_c)
    (H_ghat_target : P_ghat_target) (hd : 1 ≤ d) (P : DirectedProblem V d) (k J s MA : ℕ)
    (hMA : 1 ≤ MA) (θ : ℚ) (hθ : θ = 1 / ((k : ℚ) + 1)) (D D' : List (V × MoveType V d)) :
    |(ghat P θ ((1 + θ) ^ J) J s MA D D' : ℝ) - gExact P θ ((1 + θ) ^ J) J s D D'| ≤
      (s : ℝ) / Real.sqrt MA := by
  have e : gExact P θ ((1 + θ) ^ J) J s D D' =
      gExact P (θ : ℝ) (((1 + θ) ^ J : ℚ) : ℝ) J s D D' := by
    push_cast; rfl
  rw [e, ← H_ghat_target hd P θ ((1 + θ) ^ J) J s D D']
  subst hθ
  exact H_engA_err_c hEA hd P ⟨J, D, D', [], none⟩ 0 s
    (cgFin (1 / ((k : ℚ) + 1)) ((1 + 1 / ((k : ℚ) + 1)) ^ J) J)
    ((k + 2) ^ (2 * J)) (by positivity) (fun u => cuts_sub_cgFin_grid k J u) MA hMA

/-- **The Nyström residual of the features** (Lemma 7 = CN-C2 at CIT-N's centres, with `K₀` the
clipped kernel): from the centre Gram accuracy `δ₂` (Theorem 5) and the clipping tail `δ₁`
(Lemma 6), `‖(1 − Π)V x‖² ≤ (√(δ₂ + δ²/4) + δ₁)‖x‖²`. -/
theorem cuts_sub_resid (H_nys_resid : P_nys_resid.{0, 0}) (P : DirectedProblem V d)
    (θ : ℝ) (hθ : 0 ≤ θ) (J s : ℕ) (cs : List (HRec V d))
    (hc : ∀ i : Fin cs.length, 0 < ((cs.get i).m : ℝ) ∧ ((cs.get i).m : ℝ) ≤ 1)
    (δ δ₁ δ₂ : ℝ) (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hclip : hsSq (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q') ≤ δ₁ ^ 2)
    (hcen : hsSq (lm P) (fun q q' : Word d s =>
        (cs.map fun c => (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W) ≤ δ₂ ^ 2)
    (x : (Option V × V) × Finset (V × MoveType V d) → ℝ) :
    wsq (lm P) (fun w : Word d s => (∑ y, x y * vD P θ y w) -
        nysProj (lm P) (fun i : Fin cs.length => yC P θ J (cs.get i))
          (fun i => δ ^ 2 / ((cs.get i).m : ℝ)) (fun w' => ∑ y, x y * vD P θ y w') w) ≤
      (Real.sqrt (δ₂ + δ ^ 2 / 4) + δ₁) * ∑ y, x y ^ 2 := by
  have hμ : ∀ w : Word d s, 0 ≤ lm P w := fun w => cuts_sub_lm_nonneg P w
  refine H_nys_resid (lm P) hμ (fun y w => vD P θ y w) (K0 P θ J)
    (fun p q => cuts_sub_K0_symm P θ J p q) (fun i => yC P θ J (cs.get i))
    (fun i => ((cs.get i).m : ℝ)) hc δ δ₁ δ₂ hδ hδ₁ hδ₂ ?_ ?_ x
  · rw [cuts_sub_hsSq_congr hμ _ (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q')
      (fun p q hp _ => by rw [cuts_sub_vD_kernel P hθ p q (cuts_sub_live_of_lm_pos P hp)])]
    exact hclip
  · have key : ∀ q q' : Word d s,
        (∑ i : Fin cs.length, ((cs.get i).m : ℝ) * yC P θ J (cs.get i) q * yC P θ J (cs.get i) q' -
          ∑ r, lm P r * K0 P θ J q r * K0 P θ J r q') =
        ((cs.map fun c => (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
          ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W) := by
      intro q q'
      congr 1
      · rw [← Fin.sum_univ_fun_getElem cs (fun c => (c.m : ℝ) * yC P θ J c q * yC P θ J c q')]
        rfl
      · exact Finset.sum_congr rfl fun W _ => by rw [cuts_sub_K0_symm P θ J W q']
    simp only [key]
    exact hcen

end WalkGlue

/-! ## 5. The Nyström cut data of CIT-N (Lemmas 7–8 at `cutS`) -/

section CutData

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem cuts_sub_le_sqrt_ceil (A : ℚ) (hA : 0 ≤ A) :
    (A : ℝ) ≤ Real.sqrt ((⌈A ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
  have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA
  rw [Real.le_sqrt hA' (by positivity)]
  have h1 : A ^ 2 ≤ (⌈A ^ 2⌉₊ : ℚ) := Nat.le_ceil _
  have h2 : ((A ^ 2 : ℚ) : ℝ) ≤ ((⌈A ^ 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 ⊢
  linarith

/-- **The Gram accuracy of a cut** (`gArr`, symmetrized): entrywise within `B² s/√M_A2`, and
`M_A2 = ⌈(B²(h+1)m/ζ_G)²⌉ + 1` makes the quadratic-form error `≤ ζ_G`. -/
theorem cuts_sub_gram_quad (hEA : EngASpecStmt) (H_engA_err_c : P_engA_err_c)
    (H_gEnt_target : P_gEnt_target) (hd : 1 ≤ d) (P : DirectedProblem V d) (q : Par) (k : ℕ)
    (hθ : q.θ = 1 / ((k : ℚ) + 1)) (hB : q.B = (1 + q.θ) ^ q.J) (hζ0 : 0 < q.ζG)
    (hhh : 0 < q.hh) (s : ℕ) (hs : (s : ℚ) ≤ q.hh) (cs : List (HRec V d))
    (x : Fin cs.length → ℝ) :
    |∑ i, ∑ l, x i * x l *
        ((arrMat cs.length (gArr P q.θ q.B q.J s (q.MA2 cs.length) cs) i l : ℝ) -
          gramM (lm P) (fun (i : Fin cs.length) (w : Word d s) => yC P q.θ q.J (cs.get i) w) i l)| ≤
      (q.ζG : ℝ) * ∑ i, x i ^ 2 := by
  set MA := q.MA2 cs.length with hMA
  have hMA1 : 1 ≤ MA := Nat.le_add_left 1 _
  set e : ℝ := (q.B : ℝ) ^ 2 * s / Real.sqrt MA with he
  have hGt : ∀ i l : Fin cs.length, arrMat cs.length (gArr P q.θ q.B q.J s MA cs) i l =
      if i ≤ l then gEnt P q.θ q.B q.J s MA (cs.get i) (cs.get l)
      else gEnt P q.θ q.B q.J s MA (cs.get l) (cs.get i) := by
    intro i l
    unfold gArr
    rw [cuts_sub_arrMat_mkArr]
  have hE : ∀ i l : Fin cs.length, |(arrMat cs.length (gArr P q.θ q.B q.J s MA cs) i l : ℝ) -
      gramM (lm P) (fun (i : Fin cs.length) (w : Word d s) => yC P q.θ q.J (cs.get i) w) i l| ≤ e := by
    intro i l
    rw [hGt]
    split_ifs with hil
    · exact cuts_sub_gEnt_err hEA H_engA_err_c H_gEnt_target hd P k q.J s MA hMA1 q.θ q.B hθ hB
        (cs.get i) (cs.get l)
    · have hsym : gramM (lm P) (fun (i : Fin cs.length) (w : Word d s) => yC P q.θ q.J (cs.get i) w) i l =
          gramM (lm P) (fun (i : Fin cs.length) (w : Word d s) => yC P q.θ q.J (cs.get i) w) l i := by
        unfold gramM wip
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [hsym]
      exact cuts_sub_gEnt_err hEA H_engA_err_c H_gEnt_target hd P k q.J s MA hMA1 q.θ q.B hθ hB
        (cs.get l) (cs.get i)
  have hem : e * cs.length ≤ q.ζG := by
    rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero]; exact_mod_cast hζ0.le
    have hR0 : 0 < q.B ^ 2 * q.hh * (cs.length : ℚ) / q.ζG := by
      have hB0 : q.B ≠ 0 := by
        rw [hB, hθ]; positivity
      have : (0 : ℚ) < cs.length := by exact_mod_cast hpos
      positivity
    have hsq := cuts_sub_le_sqrt_ceil _ hR0.le
    have hsqMA : ((q.B ^ 2 * q.hh * (cs.length : ℚ) / q.ζG : ℚ) : ℝ) ≤ Real.sqrt MA := by
      simpa [hMA, Par.MA2] using hsq
    have hR0' : (0 : ℝ) < ((q.B ^ 2 * q.hh * (cs.length : ℚ) / q.ζG : ℚ) : ℝ) := by exact_mod_cast hR0
    have hBR : (0 : ℝ) < (q.B : ℝ) ^ 2 := by
      have hB0 : q.B ≠ 0 := by
        rw [hB, hθ]; positivity
      have : (q.B : ℝ) ≠ 0 := by exact_mod_cast hB0
      positivity
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hmR : (0 : ℝ) < cs.length := by exact_mod_cast hpos
    have hhR : (0 : ℝ) < q.hh := by exact_mod_cast hhh
    have hζR : (0 : ℝ) < q.ζG := by exact_mod_cast hζ0
    have hsR : (s : ℝ) ≤ q.hh := by exact_mod_cast hs
    calc e * cs.length = (q.B : ℝ) ^ 2 * s * cs.length / Real.sqrt MA := by rw [he]; ring
      _ ≤ (q.B : ℝ) ^ 2 * s * cs.length / ((q.B ^ 2 * q.hh * (cs.length : ℚ) / q.ζG : ℚ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hR0' hsqMA
      _ = s * q.ζG / q.hh := by
          have hBne : (q.B : ℝ) ≠ 0 := by
            intro h0; rw [h0] at hBR; simp at hBR
          push_cast
          field_simp
      _ ≤ q.ζG := by
          rw [div_le_iff₀ hhR]
          nlinarith
  calc _ ≤ e * cs.length * ∑ i, x i ^ 2 := cuts_sub_quad_le _ e hE x
    _ ≤ q.ζG * ∑ i, x i ^ 2 :=
        mul_le_mul_of_nonneg_right hem (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- **The whitened columns of an interior cut of CIT-N are close to its Nyström projection.** -/
theorem cuts_sub_cutS_close (H_ldl_whiten : P_ldl_whiten.{0}) (hInv : InvQUnitLowerStmt)
    (hEA : EngASpecStmt) (H_engA_err_c : P_engA_err_c) (H_gEnt_target : P_gEnt_target)
    (H_centres_mass : P_centres_mass) (hd : 1 ≤ d) (P : DirectedProblem V d) (q : Par) (k : ℕ)
    (hθ : q.θ = 1 / ((k : ℚ) + 1)) (hB : q.B = (1 + q.θ) ^ q.J) (hMc : 1 ≤ q.Mc)
    (hδ : 0 < q.δ) (hζ0 : 0 < q.ζG) (hζ : (q.ζG : ℝ) ≤ (q.δ : ℝ) ^ 2 / 2)
    (hρ0 : 0 < q.ρ) (hρ : q.ρ ≤ 1 / 2) (hhh : 0 < q.hh) (s : ℕ) (hs : (s : ℚ) ≤ q.hh)
    (f : Word d s → ℝ) :
    wsq (lm P) (fun w => colProj (lm P)
        (fun (k : Fin (centres P q.θ q.B q.J q.MA1 q.Mc s).length) w' =>
          ∑ i, (aget (cutS P q s).Wa k.val i.val : ℝ) *
            yC P q.θ q.J ((centres P q.θ q.B q.J q.MA1 q.Mc s).get i) w') f w -
      nysProj (lm P) (fun i => yC P q.θ q.J ((centres P q.θ q.B q.J q.MA1 q.Mc s).get i))
        (fun i => (q.δ : ℝ) ^ 2 / (((centres P q.θ q.B q.J q.MA1 q.Mc s).get i).m : ℝ)) f w) ≤
      (2 * (q.ζG : ℝ) / (q.δ : ℝ) ^ 2 + (q.ρ : ℝ) * (1 + 2 * (q.ζG : ℝ) / (q.δ : ℝ) ^ 2)) ^ 2 *
        wsq (lm P) f := by
  set cs := centres P q.θ q.B q.J q.MA1 q.Mc s with hcs
  set Ga := gArr P q.θ q.B q.J s (q.MA2 cs.length) cs with hGa
  have hWa : (cutS P q s).Wa = whitenArr cs.length
      (arrMat cs.length Ga + Matrix.diagonal (fun i => q.δ ^ 2 / (cs.get i).m)) q.ρ := by
    show whitenArr cs.length (arrMat cs.length (mkArr fun (i k : Fin cs.length) =>
      aget Ga i.val k.val + if i = k then q.δ ^ 2 / (cs.get i).m else 0)) q.ρ = _
    congr 1
    rw [cuts_sub_arrMat_mkArr]
    funext i k
    simp only [Matrix.add_apply, Matrix.diagonal_apply]
    rfl
  rw [hWa]
  obtain ⟨hpos, hsum⟩ := H_centres_mass hd P q.θ q.B q.J q.MA1 q.Mc s hMc
  have hc : ∀ i : Fin cs.length, 0 < (cs.get i).m ∧ (cs.get i).m ≤ 1 := by
    intro i
    have hmem : cs.get i ∈ cs := List.get_mem cs i
    refine ⟨hpos _ hmem, le_trans ?_ hsum⟩
    exact List.single_le_sum (fun x hx => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
      exact (hpos c' hc').le) _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
  have hGs : ∀ i l, arrMat cs.length Ga i l = arrMat cs.length Ga l i := by
    intro i l
    simp only [hGa, gArr, cuts_sub_arrMat_mkArr]
    by_cases h1 : i ≤ l
    · by_cases h2 : l ≤ i
      · have := le_antisymm h1 h2; subst this; rfl
      · rw [if_pos h1, if_neg h2]
    · have h2 : l ≤ i := le_of_lt (lt_of_not_ge h1)
      rw [if_neg h1, if_pos h2]
  exact cuts_sub_whiten H_ldl_whiten hInv (lm P) (fun w => cuts_sub_lm_nonneg P w)
    (fun (i : Fin cs.length) (w : Word d s) => yC P q.θ q.J (cs.get i) w) (fun i => (cs.get i).m)
    hc q.δ hδ (arrMat cs.length Ga)
    hGs (q.ζG : ℝ) (by exact_mod_cast hζ0.le) hζ
    (cuts_sub_gram_quad hEA H_engA_err_c H_gEnt_target hd P q k hθ hB hζ0 hhh s hs cs)
    q.ρ hρ0 hρ f

end CutData

/-! ## 6. Arithmetic of the parameters (contact.md §5.9 items 1–5) -/

section Arith

/-- Facts about `X = 64 (n+2)² (h+1) (⌈1/η⌉+1)`. -/
theorem cuts_sub_Xb_facts (n h : ℕ) (η : ℚ) (hη : 0 < η) :
    (2 : ℝ) ≤ (Xb n h η : ℝ) ∧ (n : ℝ) + 2 ≤ (Xb n h η : ℝ) ∧
      ((n : ℝ) + 1) * n ≤ (Xb n h η : ℝ) ∧
      32 * ((n : ℝ) + 1) * ((h : ℝ) + 1) ≤ min (η : ℝ) 1 * (Xb n h η : ℝ) := by
  have hX : (Xb n h η : ℝ) = 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) * ((⌈η⁻¹⌉₊ : ℝ) + 1) := by
    simp [Xb]
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hc : (η⁻¹ : ℚ) ≤ ⌈η⁻¹⌉₊ := Nat.le_ceil _
  have hcR : ((η : ℝ))⁻¹ ≤ (⌈η⁻¹⌉₊ : ℝ) := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ (⌈η⁻¹⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hm : 1 ≤ min (η : ℝ) 1 * ((⌈η⁻¹⌉₊ : ℝ) + 1) := by
    rcases le_total (η : ℝ) 1 with h1 | h1
    · rw [min_eq_left h1]
      have : (η : ℝ) * (η : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hηR.ne'
      nlinarith
    · rw [min_eq_right h1]; linarith
  have hbase : 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) ≤ (Xb n h η : ℝ) := by
    rw [hX]
    have : (0 : ℝ) ≤ 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) := by positivity
    nlinarith
  have hsq : (n : ℝ) + 2 ≤ 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) := by nlinarith
  refine ⟨by nlinarith, hsq.trans hbase, by nlinarith, ?_⟩
  rw [hX]
  have hm0 : 0 ≤ min (η : ℝ) 1 := le_min hηR.le zero_le_one
  have e : min (η : ℝ) 1 * (64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) * ((⌈η⁻¹⌉₊ : ℝ) + 1)) =
      64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) * (min (η : ℝ) 1 * ((⌈η⁻¹⌉₊ : ℝ) + 1)) := by ring
  rw [e]
  have h64 : 32 * ((n : ℝ) + 1) * ((h : ℝ) + 1) ≤ 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) := by
    have : 32 * ((n : ℝ) + 1) ≤ 64 * ((n : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have : 0 ≤ 64 * ((n : ℝ) + 2) ^ 2 * ((h : ℝ) + 1) := by positivity
  nlinarith

/-- The whitening defect `τ = 2ζ_G/δ² + ρ(1 + 2ζ_G/δ²)` at `ζ_G = δ²/(24y)`, `ρ = 1/(6y)`:
`τ ≤ 1/(3y)` for `y ≥ 1`. -/
theorem cuts_sub_tau_le (δ y : ℝ) (hδ : 0 < δ) (hy : 1 ≤ y) :
    2 * (δ ^ 2 / (24 * y)) / δ ^ 2 + 1 / (6 * y) * (1 + 2 * (δ ^ 2 / (24 * y)) / δ ^ 2) ≤
      1 / (3 * y) := by
  have hy0 : 0 < y := by linarith
  have e : 2 * (δ ^ 2 / (24 * y)) / δ ^ 2 + 1 / (6 * y) * (1 + 2 * (δ ^ 2 / (24 * y)) / δ ^ 2) =
      (18 * y + 1) / (72 * y ^ 2) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The Engine-A size of the centre Gram: `s/√M_A1 ≤ ζ_A` for `s ≤ h`. -/
theorem cuts_sub_MA1_le (s h : ℕ) (hs : s ≤ h) (ζA : ℚ) (hζ : 0 < ζA) :
    (s : ℝ) / Real.sqrt ((⌈(((h : ℚ) + 1) / ζA) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (ζA : ℝ) := by
  have hA0 : (0 : ℚ) ≤ ((h : ℚ) + 1) / ζA := by positivity
  have hsq := cuts_sub_le_sqrt_ceil _ hA0
  have hζR : (0 : ℝ) < ζA := by exact_mod_cast hζ
  have hpos : (0 : ℝ) < (((h : ℚ) + 1) / ζA : ℚ) := by
    have : (0 : ℚ) < ((h : ℚ) + 1) / ζA := by positivity
    exact_mod_cast this
  have hsR : (s : ℝ) ≤ h := by exact_mod_cast hs
  calc (s : ℝ) / Real.sqrt ((⌈(((h : ℚ) + 1) / ζA) ^ 2⌉₊ + 1 : ℕ) : ℝ)
      ≤ (s : ℝ) / ((((h : ℚ) + 1) / ζA : ℚ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hsq
    _ = (s : ℝ) * ζA / ((h : ℝ) + 1) := by push_cast; field_simp
    _ ≤ ζA := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- The centre-herding error (Theorem 5 at `M_c`, `ζ_A`): `≤ δ²/4`. -/
theorem cuts_sub_delta2_le (s h J : ℕ) (hs : s ≤ h) (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ)
    (Mc : ℝ) (hMc : 8 * ((h : ℝ) + 1) * ((J : ℝ) + 1) * B ^ 4 / δ ^ 2 ≤ Real.sqrt Mc)
    (ζA : ℝ) (hζA : 48 * ζA = (δ ^ 2 / (8 * ((h : ℝ) + 1) * ((J : ℝ) + 1) * B ^ 4)) ^ 2) :
    (s : ℝ) * ((J : ℝ) + 1) * B ^ 4 * (1 / Real.sqrt Mc + Real.sqrt (48 * ζA)) ≤ δ ^ 2 / 4 := by
  set A := 8 * ((h : ℝ) + 1) * ((J : ℝ) + 1) * B ^ 4 / δ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have h1 : 1 / Real.sqrt Mc ≤ 1 / A := one_div_le_one_div_of_le hA0 hMc
  have h2 : Real.sqrt (48 * ζA) = 1 / A := by
    rw [hζA, Real.sqrt_sq (by positivity), hA]
    field_simp
  have hsR : (s : ℝ) ≤ h := by exact_mod_cast hs
  have hpre : 0 ≤ (s : ℝ) * ((J : ℝ) + 1) * B ^ 4 := by positivity
  calc (s : ℝ) * ((J : ℝ) + 1) * B ^ 4 * (1 / Real.sqrt Mc + Real.sqrt (48 * ζA))
      ≤ (s : ℝ) * ((J : ℝ) + 1) * B ^ 4 * (2 / A) := by
        rw [h2]
        refine mul_le_mul_of_nonneg_left ?_ hpre
        have : 2 / A = 1 / A + 1 / A := by ring
        linarith
    _ = (s : ℝ) * δ ^ 2 / (4 * ((h : ℝ) + 1)) := by
        rw [hA]
        field_simp
        ring
    _ ≤ δ ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ δ ^ 2 := sq_nonneg _
        nlinarith

/-- The clipping exponential: `e^{−cJ₀/2} ≤ X^{−E}` at `J₀ = (kθ+1)·E·(log₂X + 1)` once
`c(kθ+1) ≥ 4`. -/
theorem cuts_sub_exp_le (c : ℝ) (kθ E X : ℕ) (hX1 : 1 ≤ X) (hkc : 4 ≤ c * ((kθ : ℝ) + 1)) :
    Real.exp (-(c * (((kθ + 1) * E * (Nat.log 2 X + 1) : ℕ) : ℝ) / 2)) ≤
      1 / (X : ℝ) ^ E := by
  set L := Nat.log 2 X
  have hX : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hXR : (X : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hX.le
  have hN : (0 : ℝ) ≤ ((E * (L + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : -(c * (((kθ + 1) * E * (L + 1) : ℕ) : ℝ) / 2) ≤
      ((E * (L + 1) : ℕ) : ℝ) * (-2) := by
    have e : (((kθ + 1) * E * (L + 1) : ℕ) : ℝ) = ((kθ : ℝ) + 1) * ((E * (L + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]
    nlinarith
  have h2 : Real.exp (-2) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 2
    rw [Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc Real.exp (-(c * (((kθ + 1) * E * (L + 1) : ℕ) : ℝ) / 2))
      ≤ Real.exp (((E * (L + 1) : ℕ) : ℝ) * (-2)) := Real.exp_le_exp.2 h1
    _ = Real.exp (-2) ^ (E * (L + 1)) := Real.exp_nat_mul _ _
    _ ≤ (1 / 2) ^ (E * (L + 1)) := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
    _ = 1 / ((2 : ℝ) ^ (L + 1)) ^ E := by
        rw [← pow_mul, one_div_pow, mul_comm]
    _ ≤ 1 / (X : ℝ) ^ E := by
        have : (0 : ℝ) < X := by exact_mod_cast hX1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ this.le hXR E)

/-- The clipping constant: `N_D·C·(n+1)^C ≤ X^{kθ+1}` once `kθ ≥ 2⌈C⌉`. -/
theorem cuts_sub_const_le (ND n : ℝ) (C : ℝ) (hC : 0 < C) (kθ : ℕ) (hk : 2 * ⌈C⌉₊ ≤ kθ)
    (x : ℝ) (hx : 2 ≤ x) (hND : ND ≤ x) (hn0 : 0 ≤ n) (hn : n + 1 ≤ x) :
    ND * C * (n + 1) ^ C ≤ x ^ (kθ + 1) := by
  set C' := ⌈C⌉₊
  have hCC : C ≤ (C' : ℝ) := Nat.le_ceil _
  have hx1 : 1 ≤ x := by linarith
  have h1 : (n + 1) ^ C ≤ x ^ C' := by
    calc (n + 1) ^ C ≤ (n + 1) ^ (C' : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hCC
      _ = (n + 1) ^ C' := Real.rpow_natCast _ _
      _ ≤ x ^ C' := pow_le_pow_left₀ (by linarith) hn _
  have h2 : C ≤ x ^ C' := by
    have hlt : C' < 2 ^ C' := Nat.lt_two_pow_self
    have : (C' : ℝ) ≤ (2 : ℝ) ^ C' := by exact_mod_cast hlt.le
    exact hCC.trans (this.trans (pow_le_pow_left₀ (by norm_num) hx _))
  have hrp : 0 ≤ (n + 1) ^ C := Real.rpow_nonneg (by linarith) _
  calc ND * C * (n + 1) ^ C ≤ x * x ^ C' * x ^ C' := by
        apply mul_le_mul (mul_le_mul hND h2 hC.le (by linarith)) h1 hrp (by positivity)
    _ = x ^ (2 * C' + 1) := by ring
    _ ≤ x ^ (kθ + 1) := pow_le_pow_right₀ hx1 (by omega)

/-- The whitening defect against the feature norm: `τ²·X^{kθ+1} ≤ (X^{−(kp+2)}/2)²`. -/
theorem cuts_sub_beta2_le (x : ℝ) (hx : 1 ≤ x) (kθ kp : ℕ) (hk : 1 ≤ kθ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 1 / (3 * x ^ (kθ + kp + 2))) (S : ℝ) (hS0 : 0 ≤ S) (hS : S ≤ x ^ (kθ + 1)) :
    τ ^ 2 * S ≤ (1 / (2 * x ^ (kp + 2))) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hτ2 : τ ^ 2 ≤ (1 / (3 * x ^ (kθ + kp + 2))) ^ 2 := pow_le_pow_left₀ hτ0 hτ 2
  have e1 : (x ^ (kθ + kp + 2)) ^ 2 = x ^ (kθ + 1) * x ^ (kθ + 2 * kp + 3) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have e2 : (x ^ (kp + 2)) ^ 2 = x ^ (2 * kp + 4) := by rw [← pow_mul]; congr 1; ring
  have hmono : x ^ (2 * kp + 4) ≤ x ^ (kθ + 2 * kp + 3) := pow_le_pow_right₀ hx (by omega)
  have hp1 : 0 < x ^ (kθ + 1) := by positivity
  have hp2 : 0 < x ^ (2 * kp + 4) := by positivity
  calc τ ^ 2 * S ≤ (1 / (3 * x ^ (kθ + kp + 2))) ^ 2 * x ^ (kθ + 1) :=
        mul_le_mul hτ2 hS hS0 (by positivity)
    _ = 1 / (9 * x ^ (kθ + 2 * kp + 3)) := by
        rw [div_pow, mul_pow, e1]
        field_simp
        ring
    _ ≤ 1 / (4 * x ^ (2 * kp + 4)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
    _ = (1 / (2 * x ^ (kp + 2))) ^ 2 := by
        rw [div_pow, mul_pow, e2]
        norm_num

/-- **The final arithmetic of CN-G2**: at `ε₁ = 1/X`, `β = 2X^{−(kp+2)}`, `ρ' ≤ 1`, `kp ≥ C_θ`, the
accuracy of CN-D is `≤ min(η,1)/(8(h+1))`. -/
theorem cuts_sub_final_le (n h kp Cθ : ℕ) (hkp : Cθ ≤ kp) (x m : ℝ) (hx : 2 ≤ x)
    (hn : (n : ℝ) + 2 ≤ x) (hfin : 32 * ((n : ℝ) + 1) * ((h : ℝ) + 1) ≤ m * x)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (ND : ℝ)
    (hND : ND ≤ ((n : ℝ) + 1) ^ 2) :
    (1 + τ) * Real.sqrt ND * (1 / x) +
        2 / x ^ (kp + 2) * Real.sqrt ND * Real.sqrt ((((n : ℝ) + 2) / (1 / x)) ^ Cθ) ≤
      m / (8 * ((h : ℝ) + 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hsND : Real.sqrt ND ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; exact hND
  have hsND0 : 0 ≤ Real.sqrt ND := Real.sqrt_nonneg _
  have hW : Real.sqrt ((((n : ℝ) + 2) / (1 / x)) ^ Cθ) ≤ x ^ Cθ := by
    rw [Real.sqrt_le_left (by positivity)]
    have e : ((n : ℝ) + 2) / (1 / x) = ((n : ℝ) + 2) * x := by field_simp
    rw [e, ← pow_mul, mul_comm Cθ 2, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  have hβ : 2 / x ^ (kp + 2) * x ^ Cθ ≤ 2 / x ^ 2 := by
    have hp : x ^ Cθ * x ^ 2 ≤ x ^ (kp + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hx1 (by omega)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hx0 Cθ, pow_pos hx0 2]
  have t1 : (1 + τ) * Real.sqrt ND * (1 / x) ≤ 2 * ((n : ℝ) + 1) / x := by
    rw [mul_one_div, div_le_div_iff₀ hx0 hx0]
    have : (1 + τ) * Real.sqrt ND ≤ 2 * ((n : ℝ) + 1) := by nlinarith
    nlinarith
  have t2 : 2 / x ^ (kp + 2) * Real.sqrt ND * Real.sqrt ((((n : ℝ) + 2) / (1 / x)) ^ Cθ) ≤
      2 * ((n : ℝ) + 1) / x := by
    have hb0 : 0 ≤ 2 / x ^ (kp + 2) := by positivity
    calc 2 / x ^ (kp + 2) * Real.sqrt ND * Real.sqrt ((((n : ℝ) + 2) / (1 / x)) ^ Cθ)
        ≤ 2 / x ^ (kp + 2) * ((n : ℝ) + 1) * x ^ Cθ := by
          gcongr
      _ = (2 / x ^ (kp + 2) * x ^ Cθ) * ((n : ℝ) + 1) := by ring
      _ ≤ 2 / x ^ 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hβ (by positivity)
      _ ≤ 2 * ((n : ℝ) + 1) / x := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx0]
          nlinarith
  have t3 : 2 * ((n : ℝ) + 1) / x + 2 * ((n : ℝ) + 1) / x ≤ m / (8 * ((h : ℝ) + 1)) := by
    rw [← add_div, div_le_div_iff₀ hx0 (by positivity)]
    nlinarith
  linarith

/-- `X^{kθ+1}·X^{−(4kp+kθ+9)} = (X^{−(2kp+4)})²`. -/
theorem cuts_sub_pow_id (x : ℝ) (hx : 0 < x) (kθ kp : ℕ) :
    x ^ (kθ + 1) * (1 / x ^ (4 * kp + kθ + 9)) = (1 / x ^ (2 * kp + 4)) ^ 2 := by
  have e1 : x ^ (4 * kp + kθ + 9) = x ^ (kθ + 1) * (x ^ (2 * kp + 4) * x ^ (2 * kp + 4)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [e1]
  field_simp

end Arith

/-! ## 7. The parameters of `mkPar` (definitional unfolding, done once) -/

/-- The fields of `mkPar` (contact.md §5.9 as simplified in `CITNDefs`). -/
theorem cuts_sub_mkPar_fields (kθ kp kc n h : ℕ) (η : ℚ) :
    (mkPar ⟨kθ, kp, kc⟩ n h η).θ = 1 / ((kθ : ℚ) + 1) ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).B =
      (1 + (mkPar ⟨kθ, kp, kc⟩ n h η).θ) ^ (mkPar ⟨kθ, kp, kc⟩ n h η).J ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).J = (kθ + 1) * (4 * kp + kθ + 9) * (Nat.log 2 (Xb n h η) + 1) ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).δ = 1 / ((Xb n h η : ℕ) : ℚ) ^ (2 * kp + 4) ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).ρ = 1 / (6 * ((Xb n h η : ℕ) : ℚ) ^ (kθ + kp + 2)) ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).ζG =
      (mkPar ⟨kθ, kp, kc⟩ n h η).δ ^ 2 / (24 * ((Xb n h η : ℕ) : ℚ) ^ (kθ + kp + 2)) ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).Mc =
      ⌈(8 * ((h : ℚ) + 1) * (((mkPar ⟨kθ, kp, kc⟩ n h η).J : ℚ) + 1) *
        (mkPar ⟨kθ, kp, kc⟩ n h η).B ^ 4 / (mkPar ⟨kθ, kp, kc⟩ n h η).δ ^ 2) ^ 2⌉₊ + 1 ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).MA1 =
      ⌈(((h : ℚ) + 1) / (((mkPar ⟨kθ, kp, kc⟩ n h η).δ ^ 2 /
        (8 * ((h : ℚ) + 1) * (((mkPar ⟨kθ, kp, kc⟩ n h η).J : ℚ) + 1) *
          (mkPar ⟨kθ, kp, kc⟩ n h η).B ^ 4)) ^ 2 / 48)) ^ 2⌉₊ + 1 ∧
    (mkPar ⟨kθ, kp, kc⟩ n h η).hh = (h : ℚ) + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. The node -/

/-- **Node CN-G2 (SUB at every interior cut of CIT-N).**  Source: §5.9 items 1–5 ("`ε₁ =
η/(32h√N_D)` and `W₁ = ((n+2)/ε₁)^{C_θ}` … `J₀ = ⌈(2/c)(log C + C log(n+1) + 2 log(1/δ₁))⌉` …
`M_c` and `ζ_A` with `s(J₀+1)B⁴(1/√M_c + √(24ζ_A)) ≤ δ₂`"), corrected by contact.check.md P1–P2:
`kθ` (fixing `θ` and the clipping coefficient) first, then the table constants, then `kp ≥ C_θ`.
Plan: `kθ₀` from CN-C1's `(c, C)`; `kp₀` = CN-D's `Cθ` at `θ = 1/(kθ+1)`; then CN-B2 (with CN-A,
CN-F1) gives `δ₂ = δ²/4`, CN-C1 gives `δ₁ ≤ δ`, CN-C2 gives `‖RV‖² ≤ 2δ`, CN-C3 gives `ρ'`, and
CN-D gives `ε ≤ min(η,1)/(8(h+1))` at `ε₁ = 1/X`. -/
theorem cuts_sub (H_centre_hs : P_centre_hs) (H_clip_tail : P_clip_tail)
    (H_nys_resid : P_nys_resid.{0, 0}) (H_nys_contr : P_nys_contr.{0})
    (H_ldl_whiten : P_ldl_whiten.{0}) (H_sub_nys : P_sub_nys) (H_engA_err_c : P_engA_err_c)
    (H_ghat_target : P_ghat_target) (H_gEnt_target : P_gEnt_target)
    (H_centres_mass : P_centres_mass) : P_cuts_sub := by
  intro d hEA hInv hd
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c, C, hc, hC, hclip⟩ := H_clip_tail hd
  refine ⟨⌈4 / c⌉₊ + 2 * ⌈C⌉₊ + 1, fun kθ hkθ a CJ k₀ ha hCJ => ?_⟩
  have hkθ1 : 1 ≤ kθ := by omega
  have hkθC : 2 * ⌈C⌉₊ ≤ kθ := by omega
  have hkθc : 4 ≤ c * ((kθ : ℝ) + 1) := by
    have h1 : 4 / c ≤ (⌈4 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 / c⌉₊ : ℝ) ≤ kθ := by exact_mod_cast (show ⌈4 / c⌉₊ ≤ kθ by omega)
    have h3 : 4 / c ≤ (kθ : ℝ) + 1 := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at h3
  have hθq0 : (0 : ℚ) < 1 / ((kθ : ℚ) + 1) := by positivity
  have hθR : (((1 / ((kθ : ℚ) + 1) : ℚ)) : ℝ) = 1 / ((kθ : ℝ) + 1) := by push_cast; ring
  have hθ0 : (0 : ℝ) < ((1 / ((kθ : ℚ) + 1) : ℚ) : ℝ) := by exact_mod_cast hθq0
  have hθ1 : ((1 / ((kθ : ℚ) + 1) : ℚ) : ℝ) < 1 := by
    rw [hθR, div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ kθ := by exact_mod_cast hkθ1
    linarith
  obtain ⟨Cθ, hsub⟩ := H_sub_nys hd a CJ k₀ ha hCJ _ hθ0 hθ1
  refine ⟨Cθ, fun kp kc hkp V _ _ P 𝔗 hT h η hη j hj1 hjh => ?_⟩
  -- the parameters: read off the fields of `mkPar` once, then generalize them away
  obtain ⟨hx2, hxn, hxND, hxfin⟩ := cuts_sub_Xb_facts (Fintype.card V) h η hη
  have hF := cuts_sub_mkPar_fields kθ kp kc (Fintype.card V) h η
  generalize mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η = q at hF ⊢
  generalize Xb (Fintype.card V) h η = X at hx2 hxn hxND hxfin hF
  obtain ⟨hqθ, hqB, hqJ, hqδq, hqρq, hqζq, hqMc', hqMA1', hqhh⟩ := hF
  set n := Fintype.card V with hn
  have hX1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ (X : ℝ) by linarith)
  generalize hxdef : (X : ℝ) = x at hx2 hxn hxND hxfin
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxne : x ≠ 0 := hx0.ne'
  have hXq : (0 : ℚ) < X := by exact_mod_cast hX1
  have hjh' : j ≤ h := hjh.le
  have hj0 : j ≠ 0 := by omega
  have hμ : ∀ w : Word d j, 0 ≤ lm P w := fun w => cuts_sub_lm_nonneg P w
  -- the fields of `q`
  have hqMc : 1 ≤ q.Mc := by rw [hqMc']; exact Nat.le_add_left 1 _
  have hqMA1 : 1 ≤ q.MA1 := by rw [hqMA1']; exact Nat.le_add_left 1 _
  have hqδ0 : 0 < q.δ := by rw [hqδq]; positivity
  have hqδ : (q.δ : ℝ) = 1 / x ^ (2 * kp + 4) := by rw [hqδq, ← hxdef]; push_cast; rfl
  have hδpos : (0 : ℝ) < q.δ := by exact_mod_cast hqδ0
  have hqρ0 : 0 < q.ρ := by rw [hqρq]; positivity
  have hqρ : q.ρ ≤ 1 / 2 := by
    rw [hqρq]
    have : (1 : ℚ) ≤ (X : ℚ) ^ (kθ + kp + 2) := one_le_pow₀ (by exact_mod_cast hX1)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hqρR : (q.ρ : ℝ) = 1 / (6 * x ^ (kθ + kp + 2)) := by rw [hqρq, ← hxdef]; push_cast; rfl
  have hqζ0 : 0 < q.ζG := by rw [hqζq]; positivity
  have hqζR : (q.ζG : ℝ) = (q.δ : ℝ) ^ 2 / (24 * x ^ (kθ + kp + 2)) := by
    rw [hqζq, ← hxdef]; push_cast; rfl
  have hxe : (1 : ℝ) ≤ x ^ (kθ + kp + 2) := one_le_pow₀ hx1
  have hqζ2 : (q.ζG : ℝ) ≤ (q.δ : ℝ) ^ 2 / 2 := by
    rw [hqζR]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    linarith
  have hhh : (0 : ℚ) < q.hh := by rw [hqhh]; positivity
  have hjs : (j : ℚ) ≤ q.hh := by
    rw [hqhh]
    have : (j : ℚ) ≤ h := by exact_mod_cast hjh'
    linarith
  have hθnn : (0 : ℝ) ≤ (q.θ : ℝ) := by rw [hqθ]; exact hθ0.le
  -- the whitening defect
  set τ : ℝ := 2 * (q.ζG : ℝ) / (q.δ : ℝ) ^ 2 + (q.ρ : ℝ) * (1 + 2 * (q.ζG : ℝ) / (q.δ : ℝ) ^ 2)
    with hτdef
  have hτ : τ ≤ 1 / (3 * x ^ (kθ + kp + 2)) := by
    rw [hτdef, hqζR, hqρR]
    exact cuts_sub_tau_le _ _ hδpos hxe
  have hτ0 : 0 ≤ τ := by
    have h1 : (0 : ℝ) ≤ q.ζG := by exact_mod_cast hqζ0.le
    have h2 : (0 : ℝ) ≤ q.ρ := by exact_mod_cast hqρ0.le
    have h3 : (0 : ℝ) ≤ 2 * (q.ζG : ℝ) / (q.δ : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    exact add_nonneg h3 (mul_nonneg h2 (by linarith))
  have hτ1 : τ ≤ 1 := by
    refine hτ.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  clear_value τ
  -- the centres and the columns
  set cs := centres P q.θ q.B q.J q.MA1 q.Mc j with hcs
  obtain ⟨hmpos, hmsum⟩ := H_centres_mass hd1 P q.θ q.B q.J q.MA1 q.Mc j hqMc
  have hcq : ∀ i : Fin cs.length, 0 < (cs.get i).m ∧ (cs.get i).m ≤ 1 := by
    intro i
    have hmem : cs.get i ∈ cs := List.get_mem cs i
    refine ⟨hmpos _ hmem, le_trans ?_ hmsum⟩
    exact List.single_le_sum (fun x hx => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
      exact (hmpos c' hc').le) _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
  have hcR : ∀ i : Fin cs.length, 0 < ((cs.get i).m : ℝ) ∧ ((cs.get i).m : ℝ) ≤ 1 := fun i =>
    ⟨by exact_mod_cast (hcq i).1, by exact_mod_cast (hcq i).2⟩
  set y : Fin cs.length → Word d j → ℝ := fun i w => yC P q.θ q.J (cs.get i) w with hy
  set Λ : Fin cs.length → ℝ := fun i => (q.δ : ℝ) ^ 2 / ((cs.get i).m : ℝ) with hΛ
  have hΛ0 : ∀ i, 0 < Λ i := fun i => div_pos (by positivity) (hcR i).1
  set u' : Fin cs.length → Word d j → ℝ :=
    fun k w => ∑ i, (aget (cutS P q j).Wa k.val i.val : ℝ) * y i w with hu'
  have hpad : ∀ f : Word d j → ℝ, colProj (lm P) (citU P q h j) f = colProj (lm P) u' f := by
    intro f
    refine cuts_sub_colProj_pad (lm P) ?_ _ u' ?_ f
    · have := length_le_widthOf P (citCuts P q h) hjh
      rwa [cuts_sub_cutAt P q hjh hj0] at this
    · intro k w
      show uCol P (q.θ : ℝ) q.J (cutAt P (citCuts P q h) j) _ k w = _
      rw [cuts_sub_cutAt P q hjh hj0]
      rfl
  -- Lemma 8: `‖(UU* − Π) f‖ ≤ τ ‖f‖`
  have hW : ∀ f : Word d j → ℝ,
      wsq (lm P) (fun w => colProj (lm P) u' f w - nysProj (lm P) y Λ f w) ≤
        τ ^ 2 * wsq (lm P) f := by
    intro f
    rw [hτdef]
    exact cuts_sub_cutS_close H_ldl_whiten hInv hEA H_engA_err_c H_gEnt_target H_centres_mass hd1
      P q kθ hqθ hqB hqMc hqδ0 hqζ0 hqζ2 hqρ0 hqρ hhh j hjs f
  -- Lemma 7 (1): `‖(1 − Π) f‖ ≤ ‖f‖`
  have hCo : ∀ f : Word d j → ℝ, wsq (lm P) (fun w => f w - nysProj (lm P) y Λ f w) ≤
      wsq (lm P) f := fun f => H_nys_contr (lm P) hμ y Λ hΛ0 f
  -- (b): `‖1 − UU*‖ ≤ 1 + τ`
  have hb : ∀ f : Word d j → ℝ,
      wsq (lm P) (fun w => f w - colProj (lm P) (citU P q h j) f w) ≤
        (1 + τ) ^ 2 * wsq (lm P) f :=
    cuts_sub_hb_gen hμ (citU P q h j) u' (nysProj (lm P) y Λ) τ hτ0 hpad hW hCo
  -- Lemma 6: the clipping tail (`δ₁ = δ`) and the kernel norm
  have hlog : 4 * Real.log (1 + (q.θ : ℝ)) ≤ c := by
    have h1 : Real.log (1 + (q.θ : ℝ)) ≤ (q.θ : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (q.θ : ℝ) by linarith)
      linarith
    have h2 : 4 * (q.θ : ℝ) ≤ c := by
      rw [hqθ, hθR, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨hclip1, hclip2⟩ := hclip V P (q.θ : ℝ) hθnn hlog j q.J
  have hND : (Fintype.card (Option V × V) : ℝ) = ((n : ℝ) + 1) * n := by
    rw [Fintype.card_prod, Fintype.card_option]; push_cast; ring
  have hconst : (Fintype.card (Option V × V) : ℝ) * C * ((n : ℝ) + 1) ^ C ≤ x ^ (kθ + 1) :=
    cuts_sub_const_le _ n C hC kθ hkθC x hx2 (by rw [hND]; exact hxND) (Nat.cast_nonneg _)
      (by linarith)
  have hexp : Real.exp (-(c * (q.J : ℝ) / 2)) ≤ 1 / x ^ (4 * kp + kθ + 9) := by
    rw [hqJ, ← hxdef]; exact cuts_sub_exp_le c kθ (4 * kp + kθ + 9) X hX1 hkθc
  have hδ1 : hsSq (lm P) (fun w w' : Word d j => Kf P (q.θ : ℝ) w w' - K0 P (q.θ : ℝ) q.J w w') ≤
      (q.δ : ℝ) ^ 2 := by
    refine hclip1.trans ?_
    calc (Fintype.card (Option V × V) : ℝ) * C * ((n : ℝ) + 1) ^ C *
          Real.exp (-(c * (q.J : ℝ) / 2)) ≤ x ^ (kθ + 1) * (1 / x ^ (4 * kp + kθ + 9)) :=
          mul_le_mul hconst hexp (Real.exp_pos _).le (pow_pos hx0 _).le
      _ = (q.δ : ℝ) ^ 2 := by
          rw [hqδ]
          exact cuts_sub_pow_id x hx0 kθ kp
  have hH : Real.sqrt (hsSq (lm P) (fun w w' : Word d j => Kf P (q.θ : ℝ) w w')) ≤ x ^ (kθ + 1) := by
    have h1 := hclip2.trans hconst
    have hge : 1 ≤ x ^ (kθ + 1) := one_le_pow₀ hx1
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_le_left (pow_pos hx0 _).le, sq]
    exact le_mul_of_one_le_left (pow_pos hx0 _).le hge
  -- Theorem 5 (`δ₂ ≤ δ²/4`), with the Engine-A centre Gram (CN-A, CN-F1) at `M_A1`
  have hBq : (1 : ℚ) ≤ q.B := by
    rw [hqB]
    exact one_le_pow₀ (by rw [hqθ]; linarith)
  have hB0 : (0 : ℚ) < q.B := by linarith
  set ζAq : ℚ := (q.δ ^ 2 / (8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4)) ^ 2 / 48
    with hζAdef
  have hden : (0 : ℚ) < 8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4 := by positivity
  have hζAq : 0 < ζAq := div_pos (pow_pos (div_pos (pow_pos hqδ0 2) hden) 2) (by norm_num)
  have hζAR0 : (0 : ℝ) ≤ (ζAq : ℝ) := by exact_mod_cast hζAq.le
  have hδ1q : q.δ ≤ 1 := by
    rw [hqδq, div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast hX1)
  have hζA1 : (ζAq : ℝ) ≤ 1 := by
    have hq1 : ζAq ≤ 1 := by
      rw [hζAdef]
      have hden1 : (1 : ℚ) ≤ 8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4 := by
        have h4 : (1 : ℚ) ≤ q.B ^ 4 := one_le_pow₀ hBq
        have h0 : (0 : ℚ) ≤ h := Nat.cast_nonneg _
        have h1 : (0 : ℚ) ≤ q.J := Nat.cast_nonneg _
        have a1 : (1 : ℚ) ≤ 8 * ((h : ℚ) + 1) := by linarith
        have a2 : (1 : ℚ) ≤ (q.J : ℚ) + 1 := by linarith
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) h4
      have hnum : q.δ ^ 2 ≤ 1 := pow_le_one₀ hqδ0.le hδ1q
      have hfr : q.δ ^ 2 / (8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have hfr0 : 0 ≤ q.δ ^ 2 / (8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4) :=
        (div_pos (pow_pos hqδ0 2) hden).le
      have : (q.δ ^ 2 / (8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4)) ^ 2 ≤ 1 :=
        pow_le_one₀ hfr0 hfr
      linarith
    exact_mod_cast hq1
  have hA : ∀ D D' : List (V × MoveType V d),
      |(ghat P q.θ ((1 + q.θ) ^ q.J) q.J j q.MA1 D D' : ℝ) -
          gExact P q.θ ((1 + q.θ) ^ q.J) q.J j D D'| ≤ (ζAq : ℝ) := by
    intro D D'
    refine (cuts_sub_ghat_err hEA H_engA_err_c H_ghat_target hd1 P kθ q.J j q.MA1 hqMA1
      q.θ hqθ D D').trans ?_
    rw [hqMA1']
    exact cuts_sub_MA1_le j h hjh' ζAq hζAq
  have hcen := H_centre_hs hd1 P q.θ (by rw [hqθ]; exact hθq0) q.J q.MA1 q.Mc j hqMc
    (ζAq : ℝ) hζAR0 hζA1 hA
  rw [← hqB] at hcen
  set δ₂ : ℝ := (j : ℝ) * ((q.J : ℝ) + 1) * (1 + (q.θ : ℝ)) ^ (4 * q.J) *
    (1 / Real.sqrt (q.Mc : ℝ) + Real.sqrt (48 * (ζAq : ℝ))) with hδ₂def
  have hBR : (0 : ℝ) < (q.B : ℝ) := by exact_mod_cast hB0
  have hδ₂0 : 0 ≤ δ₂ := by
    have h1 : (0 : ℝ) ≤ (1 + (q.θ : ℝ)) ^ (4 * q.J) := pow_nonneg (by linarith) _
    have h2 : (0 : ℝ) ≤ 1 / Real.sqrt (q.Mc : ℝ) + Real.sqrt (48 * (ζAq : ℝ)) :=
      add_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have h3 : (0 : ℝ) ≤ (j : ℝ) * ((q.J : ℝ) + 1) := by positivity
    exact mul_nonneg (mul_nonneg h3 h1) h2
  have hδ₂ : δ₂ ≤ (q.δ : ℝ) ^ 2 / 4 := by
    have hB4 : (1 + (q.θ : ℝ)) ^ (4 * q.J) = (q.B : ℝ) ^ 4 := by
      rw [hqB]; push_cast; rw [← pow_mul, mul_comm]
    rw [hδ₂def, hB4]
    refine cuts_sub_delta2_le j h q.J hjh' (q.B : ℝ) (q.δ : ℝ) hBR hδpos (q.Mc : ℝ) ?_ _ ?_
    · have hA0 : (0 : ℚ) ≤ 8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4 / q.δ ^ 2 :=
        div_nonneg hden.le (sq_nonneg _)
      have h1 := cuts_sub_le_sqrt_ceil _ hA0
      have e : (((8 * ((h : ℚ) + 1) * ((q.J : ℚ) + 1) * q.B ^ 4 / q.δ ^ 2 : ℚ)) : ℝ) =
          8 * ((h : ℝ) + 1) * ((q.J : ℝ) + 1) * (q.B : ℝ) ^ 4 / (q.δ : ℝ) ^ 2 := by push_cast; rfl
      rw [e, ← hqMc'] at h1
      exact h1
    · rw [hζAdef]
      push_cast
      ring
  -- Lemma 7 (4) at CIT-N's centres: `‖(1 − Π)V x‖² ≤ 2δ‖x‖²`
  have hres := cuts_sub_resid H_nys_resid P (q.θ : ℝ) hθnn q.J j cs hcR (q.δ : ℝ) (q.δ : ℝ) δ₂
    hδpos hδpos.le hδ₂0 hδ1 hcen
  -- (a): `‖(1 − UU*)V‖ ≤ β = 2X^{−(kp+2)}`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / x ^ (kp + 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact one_div_pos.2 (pow_pos hx0 _)
  have hδr : (q.δ : ℝ) = r ^ 2 := by
    rw [hqδ, hr, div_pow, one_pow, ← pow_mul]; congr 2; ring
  have hA2 : (Real.sqrt (δ₂ + (q.δ : ℝ) ^ 2 / 4) + (q.δ : ℝ)) ≤ ((3 / 2) * r) ^ 2 := by
    have hs : Real.sqrt (δ₂ + (q.δ : ℝ) ^ 2 / 4) ≤ (q.δ : ℝ) := by
      rw [Real.sqrt_le_left hδpos.le]
      have := sq_nonneg (q.δ : ℝ)
      linarith
    have e : ((3 / 2) * r) ^ 2 = (9 / 4) * r ^ 2 := by ring
    rw [e, ← hδr]
    linarith
  have hτS : τ ^ 2 * Real.sqrt (hsSq (lm P) (fun w w' : Word d j => Kf P (q.θ : ℝ) w w')) ≤
      ((1 / 2) * r) ^ 2 := by
    have := cuts_sub_beta2_le x hx1 kθ kp hkθ1 τ hτ0 hτ _ (Real.sqrt_nonneg _) hH
    rw [hr]
    convert this using 2
    ring
  have ha := cuts_sub_ha_gen hμ (citU P q h j) u' (nysProj (lm P) y Λ)
    (fun yy w => vD P (q.θ : ℝ) yy w) τ _ _ r hr0.le hpad hW hres hA2
    (cuts_sub_vD_bound P hθnn j) hτS
  have h2r : 2 * r = 2 / x ^ (kp + 2) := by rw [hr]; ring
  rw [h2r] at ha
  rw [hqθ] at ha
  -- CN-D (Lemma 9) at `ε₁ = 1/X`, `β = 2X^{−(kp+2)}`, `ρ' = τ`
  have hS := hsub V P 𝔗 hT h j _ (citU P q h j) (2 / x ^ (kp + 2)) τ (1 / x)
    (div_nonneg (by norm_num) (pow_pos hx0 _).le) hτ0
    (one_div_pos.2 hx0) (by rw [div_le_one hx0]; exact hx1) ha hb
  refine cuts_sub_subAt_mono P 𝔗 h j _ ?_ hS
  have hND2 : (Fintype.card (Option V × V) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [hND, sq]
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  exact cuts_sub_final_le n h kp Cθ hkp x (min (η : ℝ) 1) hx2 hxn hxfin τ hτ0 hτ1 _ hND2

/-- **Node CN-G2 with the frozen type written out verbatim** (binders as in
`CITNNodes.lean:416`), from the nodes it assumes. -/
theorem cuts_sub_proof (H_centre_hs : P_centre_hs) (H_clip_tail : P_clip_tail)
    (H_nys_resid : P_nys_resid.{0, 0}) (H_nys_contr : P_nys_contr.{0})
    (H_ldl_whiten : P_ldl_whiten.{0}) (H_sub_nys : P_sub_nys) (H_engA_err_c : P_engA_err_c)
    (H_ghat_target : P_ghat_target) (H_gEnt_target : P_gEnt_target)
    (H_centres_mass : P_centres_mass) {d : ℕ}
    (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
          (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 → ∀ (h : ℕ) (η : ℚ), 0 < η →
          ∀ j, 1 ≤ j → j < h →
            SubAt P 𝔗 h j (citU P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h j)
              (min (η : ℝ) 1 / (8 * ((h : ℝ) + 1))) :=
  cuts_sub H_centre_hs H_clip_tail H_nys_resid H_nys_contr H_ldl_whiten H_sub_nys H_engA_err_c
    H_ghat_target H_gEnt_target H_centres_mass hEA hInv hd

end CritFPTAS.CITN.N
