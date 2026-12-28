import CritFPTAS.citnFinal

/-!
# CN-M2 helper: the analytic bound on the whitening matrices (`wNorm ≤ poly(X)`)

`coreM` (`CITNMDefs.lean`) feeds `MA3 = ⌈(4 n_K w_a w_b B²(h+1)/ζ)²⌉ + 1` into Engine A by value,
with `w = wNorm = Σ|W| + 1`; so the time of the cores needs a *value* bound on `wNorm`, not a bit
bound. Proof: if `xᵀ S x ≥ a ‖x‖²` and `W = D̂ L⁻¹` with `S = L D Lᵀ` (`ldlQ_sound`),
`L L⁻¹ = 1` (`KLA.invQ_unitLower`), `D̂_k² D_k ≤ 1` (`sqrtLoRel_bracket`), then row `k` of `W`
satisfies `a ‖W_k‖² ≤ W_kᵀ S W_k = D̂_k² D_k ≤ 1`, hence `Σ|W| ≤ m² + m/a`. At CIT-N's cut data
(`cutS` at `mkPar`) `a = δ²/2` (`G̃ ≈ G ⪰ 0` within `ζ_G ≤ δ²/2`, diagonal `δ²/c_i ≥ δ²`), with
the Gram accuracy obtained exactly as in `citnN_cuts_nc.lean:443` (`cuts_nc_cutS`).

Reuse: `KLA.ldlQ_sound`, `KLA.invQ_unitLower`, `KLA.sqrtLoRel_bracket`, `CITN.N.cuts_nc_aget_whiten`,
`cuts_nc_aget_mkArr`, `cuts_nc_quad_err`, `cuts_nc_gram_quad`, `cuts_nc_entry`, `cuts_nc_MA2_le`,
`cuts_nc_aget_gArr`, `cuts_nc_gramM_symm`, `cuts_nc_gArr_symm`, `cuts_nc_lm_nonneg`,
`cuts_nc_one_le_Xb`, `CITN.engA_err_c`, `CITN.gEnt_target`, `CITN.centres_mass`, `EngA.engA_spec`
(root). Searches (grep `CritFPTAS`, `CriticalCounting`): no `wNorm_le`, `whiten_row`, `whitenArr`
row-norm or absolute-sum bound exists (only `cuts_core_wNorm_pos`, `citnN_cuts_core.lean:606`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.WB

open Finset Matrix
open CritFPTAS CritFPTAS.CITN CritFPTAS.CITN.N CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum

/-- `x ⬝ᵥ (S *ᵥ x)` for a row `e` of `Li` is the diagonal entry of `Li S Liᵀ`. -/
theorem quad_row {m : ℕ} (S Li : Matrix (Fin m) (Fin m) ℚ) (k : Fin m) :
    (fun i => Li k i) ⬝ᵥ (S *ᵥ fun i => Li k i) = (Li * S * Liᵀ) k k := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Row bound of the whitening table**: `xᵀ S x ≥ a ‖x‖²` gives `a ‖W_k‖² ≤ 1`. -/
theorem whiten_row_sq_le {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) (hSs : ∀ i j, S i j = S j i)
    (a : ℚ) (hS : ∀ x : Fin m → ℚ, a * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (S *ᵥ x))
    (ρ : ℚ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (k : Fin m) :
    a * ∑ i : Fin m, (aget (whitenArr m S ρ) k.val i.val) ^ 2 ≤ 1 := by
  cases hL : ldlQ m S with
  | neg x =>
    have h0 : ∀ i : Fin m, aget (whitenArr m S ρ) k.val i.val = 0 := by
      intro i
      unfold whitenArr
      rw [hL]
      exact cuts_nc_aget_mkArr (fun (_ _ : Fin m) => (0 : ℚ)) k i
    simp [h0]
  | psd L D =>
    obtain ⟨hLDL, -, hL1, hLlow⟩ := ldlQ_sound hSs hL
    have hLi : L * invQ m L = 1 := KLA.invQ_unitLower L hL1 hLlow
    have hLiL : invQ m L * L = 1 := mul_eq_one_comm.mp hLi
    set t : ℚ := if 0 < D k then sqrtLoRel (1 / D k) ρ else 0 with ht
    have hW : ∀ i : Fin m, aget (whitenArr m S ρ) k.val i.val = t * invQ m L k i :=
      fun i => cuts_nc_aget_whiten S ρ hL k i
    have hdiag : invQ m L * S * (invQ m L)ᵀ = Matrix.diagonal D := by
      rw [hLDL]
      have : invQ m L * (L * Matrix.diagonal D * Lᵀ) * (invQ m L)ᵀ =
          (invQ m L * L) * Matrix.diagonal D * (invQ m L * L)ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [this, hLiL]; simp
    have hq := hS (fun i => invQ m L k i)
    rw [quad_row, hdiag, Matrix.diagonal_apply_eq] at hq
    have htD : t ^ 2 * D k ≤ 1 := by
      by_cases hDk : 0 < D k
      · have hb := (sqrtLoRel_bracket (x := 1 / D k) (τ := ρ) (by positivity) hρ0 hρ1).2
        have ht' : t = sqrtLoRel (1 / D k) ρ := by simp only [ht, if_pos hDk]
        rw [ht']
        calc sqrtLoRel (1 / D k) ρ ^ 2 * D k ≤ 1 / D k * D k :=
              mul_le_mul_of_nonneg_right hb hDk.le
          _ = 1 := by field_simp
      · have ht' : t = 0 := by simp only [ht, if_neg hDk]
        simp [ht']
    simp only [hW]
    calc a * ∑ i : Fin m, (t * invQ m L k i) ^ 2 = t ^ 2 * (a * ∑ i, invQ m L k i ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ t ^ 2 * D k := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ ≤ 1 := htD

/-- `|w| ≤ 1 + w²`. -/
theorem abs_le_one_add_sq (w : ℚ) : |w| ≤ 1 + w ^ 2 := by
  have : |w| ^ 2 = w ^ 2 := sq_abs w
  nlinarith [abs_nonneg w, sq_nonneg (|w| - 1)]

/-- **Absolute sum of the whitening table**: `Σ_k Σ_i |W_ki| ≤ m² + m/a`. -/
theorem whiten_absSum_le {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) (hSs : ∀ i j, S i j = S j i)
    (a : ℚ) (ha : 0 < a) (hS : ∀ x : Fin m → ℚ, a * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (S *ᵥ x))
    (ρ : ℚ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∑ k : Fin m, ∑ i : Fin m, |aget (whitenArr m S ρ) k.val i.val| ≤
      (m : ℚ) ^ 2 + (m : ℚ) / a := by
  have hrow : ∀ k : Fin m, ∑ i : Fin m, |aget (whitenArr m S ρ) k.val i.val| ≤ m + 1 / a := by
    intro k
    have h1 := whiten_row_sq_le S hSs a hS ρ hρ0 hρ1 k
    have h2 : ∑ i : Fin m, (aget (whitenArr m S ρ) k.val i.val) ^ 2 ≤ 1 / a := by
      rw [le_div_iff₀ ha, mul_comm]; exact h1
    calc ∑ i : Fin m, |aget (whitenArr m S ρ) k.val i.val|
        ≤ ∑ i : Fin m, (1 + (aget (whitenArr m S ρ) k.val i.val) ^ 2) :=
          Finset.sum_le_sum fun i _ => abs_le_one_add_sq _
      _ = m + ∑ i : Fin m, (aget (whitenArr m S ρ) k.val i.val) ^ 2 := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ m + 1 / a := by linarith
  calc ∑ k : Fin m, ∑ i : Fin m, |aget (whitenArr m S ρ) k.val i.val|
      ≤ ∑ _k : Fin m, ((m : ℚ) + 1 / a) := Finset.sum_le_sum fun k _ => hrow k
    _ = (m : ℚ) ^ 2 + (m : ℚ) / a := by simp; ring

/-- **Quantitative positive definiteness** of `G̃ + δ²C⁻¹` (`cuts_nc_posDef`, with the margin):
`xᵀ S x ≥ (δ² − ζ_G) ‖x‖²`. -/
theorem quad_lower {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ)
    (Gt : Matrix (Fin m) (Fin m) ℚ) (ζG : ℝ)
    (hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2)
    (x : Fin m → ℚ) :
    ((δ : ℝ) ^ 2 - ζG) * ∑ i, ((x i : ℚ) : ℝ) ^ 2 ≤
      ((x ⬝ᵥ ((Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) *ᵥ x) : ℚ) : ℝ) := by
  have hq : x ⬝ᵥ ((Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) *ᵥ x) =
      ∑ i, ∑ k, x i * x k * Gt i k + ∑ i, δ ^ 2 / c i * x i ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  set xr : Fin m → ℝ := fun i => (x i : ℝ) with hxr
  have hqR : ((x ⬝ᵥ ((Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) *ᵥ x) : ℚ) : ℝ) =
      ∑ i, ∑ k, xr i * xr k * (Gt i k : ℝ) + ∑ i, (δ : ℝ) ^ 2 / (c i : ℝ) * xr i ^ 2 := by
    rw [hq]
    push_cast
    rfl
  have hsplit : ∑ i, ∑ k, xr i * xr k * (Gt i k : ℝ) =
      ∑ i, ∑ k, xr i * xr k * ((Gt i k : ℝ) - gramM μ y i k) +
        ∑ i, ∑ k, xr i * xr k * gramM μ y i k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hgram : 0 ≤ ∑ i, ∑ k, xr i * xr k * gramM μ y i k := by
    rw [cuts_nc_gram_quad]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)
  have herr := neg_abs_le (∑ i, ∑ k, xr i * xr k * ((Gt i k : ℝ) - gramM μ y i k))
  have hGx := hG xr
  have hdiag : (δ : ℝ) ^ 2 * ∑ i, xr i ^ 2 ≤ ∑ i, (δ : ℝ) ^ 2 / (c i : ℝ) * xr i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hc0 : (0 : ℝ) < c i := by exact_mod_cast (hc i).1
    have hc1 : (c i : ℝ) ≤ 1 := by exact_mod_cast (hc i).2
    have : (δ : ℝ) ^ 2 ≤ (δ : ℝ) ^ 2 / (c i : ℝ) := by
      rw [le_div_iff₀ hc0]
      have : (0 : ℝ) ≤ (δ : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  rw [hqR, hsplit]
  show ((δ : ℝ) ^ 2 - ζG) * ∑ i, xr i ^ 2 ≤ _
  nlinarith

/-- **The whitening table of a tabulated `G̃ + δ²C⁻¹`** (the shape of `cutS`,
`citnN_cuts_nc.lean:377` `cuts_nc_tab`): `Σ|W| ≤ m² + 2m/δ²`. -/
theorem tab_absSum_le {ι : Type} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (hδ : 0 < δ)
    (Ga : Array (Array ℚ)) (hGs : ∀ i k : Fin m, aget Ga i.val k.val = aget Ga k.val i.val)
    (ζG : ℝ) (hζ0 : 0 ≤ ζG) (hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (hent : ∀ i k : Fin m, |(aget Ga i.val k.val : ℝ) - gramM μ y i k| ≤ ζG / m)
    (ρ : ℚ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∑ k : Fin m, ∑ i : Fin m, |aget (whitenArr m (arrMat m (mkArr fun (i k : Fin m) =>
        aget Ga i.val k.val + if i = k then δ ^ 2 / c i else 0)) ρ) k.val i.val| ≤
      (m : ℚ) ^ 2 + (m : ℚ) / (δ ^ 2 / 2) := by
  have hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * (((arrMat m Ga i k : ℚ) : ℝ) - gramM μ y i k)| ≤
        ζG * ∑ i, x i ^ 2 := by
    intro x
    have hm : (m : ℝ) * (ζG / m) ≤ ζG := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · simp [h0, hζ0]
      · rw [mul_div_cancel₀ _ (by positivity)]
    refine (cuts_nc_quad_err _ (ζG / m) (by positivity) (fun i k => hent i k) x).trans ?_
    exact mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hS : arrMat m (mkArr fun (i k : Fin m) =>
      aget Ga i.val k.val + if i = k then δ ^ 2 / c i else 0) =
      arrMat m Ga + Matrix.diagonal (fun i => δ ^ 2 / c i) := by
    ext i k
    simp only [arrMat, Matrix.add_apply, Matrix.diagonal_apply]
    exact cuts_nc_aget_mkArr _ i k
  rw [hS]
  refine whiten_absSum_le _ ?_ _ (by positivity) ?_ ρ hρ0 hρ1
  · intro i k
    simp only [Matrix.add_apply, Matrix.diagonal_apply, arrMat, hGs i k]
    by_cases hik : i = k
    · subst hik; rfl
    · rw [if_neg hik, if_neg (Ne.symm hik)]
  · intro x
    have hl := quad_lower μ hμ y c hc δ (arrMat m Ga) ζG hG x
    have hR : ((δ ^ 2 / 2 : ℚ) : ℝ) * ∑ i, ((x i : ℚ) : ℝ) ^ 2 ≤
        ((x ⬝ᵥ ((arrMat m Ga + Matrix.diagonal (fun i => δ ^ 2 / c i)) *ᵥ x) : ℚ) : ℝ) := by
      refine le_trans ?_ hl
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      push_cast
      linarith
    exact_mod_cast hR

/-- `Σ|W| + 1` of CIT-N's cut data at an interior cut, at `mkPar` (`d ≥ 1`, `j < h`):
`wNorm ≤ m² + 2 m X^{2(2kp+4)} + 1`. The Gram accuracy is that of `cuts_nc_cutS`
(`citnN_cuts_nc.lean:443`). -/
theorem wNorm_cutS_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (p : Prec) (n h : ℕ) (η : ℚ) (j : ℕ) (hj : j < h) :
    wNorm (cutS P (mkPar p n h η) j) ≤
      ((cutS P (mkPar p n h η) j).cs.length : ℚ) ^ 2 +
        2 * ((cutS P (mkPar p n h η) j).cs.length : ℚ) *
          ((Xb n h η : ℕ) : ℚ) ^ (2 * (2 * p.kp + 4)) + 1 := by
  have hX1 := cuts_nc_one_le_Xb n h η
  have hX0 : (0 : ℚ) < ((Xb n h η : ℕ) : ℚ) := by exact_mod_cast (show 0 < Xb n h η by omega)
  have hX1Q : (1 : ℚ) ≤ ((Xb n h η : ℕ) : ℚ) := by exact_mod_cast hX1
  have hB : 0 < Bc p (Xb n h η) := by unfold Bc thQ; positivity
  have hδ : 0 < dlt p (Xb n h η) := by unfold dlt; exact div_pos one_pos (pow_pos hX0 _)
  have hpowe : (1 : ℚ) ≤ ((Xb n h η : ℕ) : ℚ) ^ (p.kθ + p.kp + 2) := one_le_pow₀ hX1Q
  have hζ : 0 < zetaG p (Xb n h η) := by
    unfold zetaG
    exact div_pos (pow_pos hδ 2) (by positivity)
  have hρ0 : 0 < rho p (Xb n h η) := by unfold rho; exact div_pos one_pos (by positivity)
  have hρ1 : rho p (Xb n h η) ≤ 1 := by
    unfold rho
    rw [div_le_one (by positivity)]
    linarith
  have hζδ : (zetaG p (Xb n h η) : ℝ) ≤ (dlt p (Xb n h η) : ℝ) ^ 2 / 2 := by
    have hq : zetaG p (Xb n h η) ≤ dlt p (Xb n h η) ^ 2 / 2 := by
      unfold zetaG
      exact div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith)
    have h' := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at h'
    exact h'
  have hMc : 1 ≤ Mcen p (Xb n h η) h := Nat.le_add_left 1 _
  obtain ⟨hmpos, hmsum⟩ := CritFPTAS.CITN.centres_mass hd P (thQ p) (Bc p (Xb n h η))
    (Jc p (Xb n h η)) (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j hMc
  have hc : ∀ i : Fin (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
      (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length,
      0 < ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i).m ∧
      ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i).m ≤ 1 := by
    intro i
    have hmem : ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i) ∈
        centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
          (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j := by simp
    refine ⟨hmpos _ hmem, ?_⟩
    refine le_trans (List.single_le_sum (fun a ha => ?_) _ (List.mem_map_of_mem hmem)) hmsum
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (hmpos b hb).le
  have hent : ∀ i k : Fin (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
      (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length,
      |(aget (gArr P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η)) j
          ((mkPar p n h η).MA2 (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
            (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length)
          (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
            (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j)) i.val k.val : ℝ) -
        gramM (lm P) (fun i (w : Word d j) => yC P (thQ p : ℝ) (Jc p (Xb n h η))
          ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
            (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i) w) i k| ≤
        (zetaG p (Xb n h η) : ℝ) /
          (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
            (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length := by
    intro i k
    have hm : 1 ≤ (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length := by
      have := i.isLt; omega
    have hbd := cuts_nc_MA2_le (Bc p (Xb n h η)) ((h : ℚ) + 1) (zetaG p (Xb n h η)) hB hζ _ j hm
      (by have : (j : ℚ) ≤ h := by exact_mod_cast hj.le
          linarith)
    have hMA : 1 ≤ (mkPar p n h η).MA2 (centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length := Nat.le_add_left 1 _
    rw [cuts_nc_aget_gArr]
    split_ifs with hik
    · exact (cuts_nc_entry @CritFPTAS.CITN.engA_err_c @CritFPTAS.CITN.gEnt_target
        EngA.engA_spec hd P p (Xb n h η) j _ hMA _ _).trans hbd
    · rw [cuts_nc_gramM_symm]
      exact (cuts_nc_entry @CritFPTAS.CITN.engA_err_c @CritFPTAS.CITN.gEnt_target
        EngA.engA_spec hd P p (Xb n h η) j _ hMA _ _).trans hbd
  have key := tab_absSum_le (lm P) (fun w => cuts_nc_lm_nonneg P w)
    (fun i (w : Word d j) => yC P (thQ p : ℝ) (Jc p (Xb n h η))
      ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i) w)
    (fun i => ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i).m) hc (dlt p (Xb n h η)) hδ
    _ (cuts_nc_gArr_symm _ _ _ _ _ _ _) (zetaG p (Xb n h η) : ℝ) (by positivity) hζδ hent
    (rho p (Xb n h η)) hρ0 hρ1
  have harith : ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length : ℚ) / (dlt p (Xb n h η) ^ 2 / 2) =
      2 * ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).length : ℚ) *
          ((Xb n h η : ℕ) : ℚ) ^ (2 * (2 * p.kp + 4)) := by
    unfold dlt
    field_simp
    ring
  rw [harith] at key
  unfold wNorm
  exact add_le_add key le_rfl

/-- With `d = 0` there are no letters: one herding step empties every record list. -/
theorem hStep_d0 {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V 0) (θ B : ℚ)
    (J s MA Mc j : ℕ) (recs : List (HRec V 0)) : hStep P θ B J s MA Mc j recs = [] := by
  have hL : lettersQ 0 = [] := List.eq_nil_of_length_eq_zero (by simp [length_lettersQ])
  have hE : ∀ c : HRec V 0, hExtend P c = [] := fun c => by simp [hExtend, hL]
  simp [hStep, hE, CriticalCounting.Walks.HardCore.Sample.groupK]

/-- With `d = 0` the centres of an interior cut are empty. -/
theorem centres_d0 {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V 0) (θ B : ℚ)
    (J MA Mc s : ℕ) (hs : 1 ≤ s) : centres P θ B J MA Mc s = [] := by
  have hnil : ∀ r j, hRun P θ B J s MA Mc j r [] = [] := by
    intro r
    induction r with
    | zero => intro j; rfl
    | succ r ih => intro j; simp only [hRun, hStep_d0, ih]
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  simp only [centres, hRun, hStep_d0, hnil]

/-- Arithmetic of `wNorm_cutAt_le_of`. -/
theorem arith_aux (w l M Z : ℚ) (hl0 : 0 ≤ l) (hlM : l ≤ M) (hZ : 0 ≤ Z)
    (hw : w ≤ l ^ 2 + 2 * l * Z + 1) : w ≤ M ^ 2 + 2 * M * Z + 2 := by
  nlinarith

/-- Cut data without centres has `wNorm = 1`. -/
theorem wNorm_of_nil {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (cd : CutD V d)
    (h : cd.cs = []) : wNorm cd = 1 := by
  obtain ⟨cs, Wa⟩ := cd
  simp only at h
  subst h
  simp [wNorm]

/-- `wNorm` of every cut read from `citCuts` at `mkPar`, given a bound `M` on the centre counts. -/
theorem wNorm_cutAt_le_of {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Prec) (n h : ℕ) (η : ℚ) (t M : ℕ)
    (hM : (cutAt P (citCuts P (mkPar p n h η) h) t).cs.length ≤ M) :
    wNorm (cutAt P (citCuts P (mkPar p n h η) h) t) ≤
      (M : ℚ) ^ 2 + 2 * (M : ℚ) * ((Xb n h η : ℕ) : ℚ) ^ (2 * (2 * p.kp + 4)) + 2 := by
  have hX0 : (0 : ℚ) ≤ ((Xb n h η : ℕ) : ℚ) := Nat.cast_nonneg _
  have hY0 : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
  have hP0 : 0 ≤ 2 * (M : ℚ) * ((Xb n h η : ℕ) : ℚ) ^ (2 * (2 * p.kp + 4)) := by positivity
  have hcut0 : wNorm (cut0 P) = 2 := by
    unfold wNorm CutD.W arrMat cut0
    norm_num [aget]
  have hlen : ((cutAt P (citCuts P (mkPar p n h η) h) t).cs.length : ℚ) ≤ (M : ℚ) := by
    exact_mod_cast hM
  by_cases ht : t < h
  · rw [cuts_nc_cutAt P _ ht] at hlen ⊢
    unfold cutD at hlen ⊢
    by_cases ht0 : t = 0
    · rw [if_pos ht0, hcut0]; nlinarith
    · rw [if_neg ht0] at hlen ⊢
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        rw [wNorm_of_nil _ (centres_d0 P _ _ _ _ _ t (by omega))]
        nlinarith
      · exact arith_aux _ _ _ _ (Nat.cast_nonneg _) hlen (by positivity)
          (wNorm_cutS_le hd P p n h η t ht)
  · have hc : cutAt P (citCuts P (mkPar p n h η) h) t = cut0 P := by
      unfold cutAt citCuts
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      simp [ht]
    rw [hc, hcut0]; nlinarith

/-- **`wNorm` of every cut read from `citCuts` at `mkPar`** (any `d`, any `t`), with
`M = |WSt| M_c` (`citN_size_cutAt_le`). -/
theorem wNorm_cutAt_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (p : Prec) (n h : ℕ) (η : ℚ) (t : ℕ) :
    wNorm (cutAt P (citCuts P (mkPar p n h η) h) t) ≤
      ((Fintype.card (WSt V) * Mcen p (Xb n h η) h : ℕ) : ℚ) ^ 2 +
        2 * ((Fintype.card (WSt V) * Mcen p (Xb n h η) h : ℕ) : ℚ) *
          ((Xb n h η : ℕ) : ℚ) ^ (2 * (2 * p.kp + 4)) + 2 :=
  wNorm_cutAt_le_of P p n h η t _ (citN_size_cutAt_le P (mkPar p n h η) (Nat.le_add_left 1 _) h t)

end CritFPTAS.CITNM.WB
