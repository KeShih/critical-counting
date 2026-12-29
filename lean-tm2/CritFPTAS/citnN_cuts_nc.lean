import CritFPTAS.citnDefsNodes

/-!
# citn node `cuts_nc` (Node CN-G1: near-contraction of CIT-N's columns)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:402`, theorem `CritFPTAS.CITN.cuts_nc` (v1); its
type is `P_cuts_nc` (`citnDefsNodes.lean:405`).  Proved here as
`N.cuts_nc : P_ldl_whiten → P_engA_err_c → P_gEnt_target → P_centres_mass → P_cuts_nc`, assuming
the frozen nodes `ldl_whiten` (CN-C3), `engA_err_c` (CN-A), `gEnt_target` (CN-F2) and
`centres_mass` (CN-H3) as explicit hypotheses (design report §12.5.3, `may_assume`).

Source: Lemma 8 (2) "`‖U‖² ≤ 1 + ρ + 4ζ_G/δ²`" with §5.9 item 4 "`ζ_G, ρ ≤ …` … Also
`κ ≤ 1/(4h)`": at `mkPar`, `ρ + 4ζ_G/δ² ≤ 1/(3X)`, so `‖U_j‖ ≤ 1 + 1/X`; `U_0 = [1]`.

## Proof

* `j = 0`: `citU_zero` (`U₀ = [1]`), and `lm ≤ mass 0 = 1` on the single empty word.
* `1 ≤ j < h`: the cut is `cutS` (`cuts_nc_cutAt`).  Its centres `c_i` have masses in `(0, 1]`
  (`centres_mass`); the Gram table `gArr` is symmetric; every entry is within
  `B² j/√M_A2 ≤ ζ_G/m` of the exact Gram `⟨y_i, y_k⟩_{lm}` (`engA_err_c` on the grid
  `(kθ+2)^{2J}` of `ygFin`, `gEnt_target`, `cuts_nc_MA2_le`), so the quadratic error is
  `≤ m · ζ_G/m · ‖x‖²` (`cuts_nc_quad_err`, Cauchy–Schwarz).  Hence
  `S = G̃ + δ²C⁻¹` is positive definite (`δ²/c_i ≥ δ² > ζ_G`; `cuts_nc_posDef`), `ldlQ` takes the
  `psd` branch with `D > 0` (`KLA.ldlQ_posDef`), `S = L D Lᵀ` with `L` unit lower
  (`KLA.ldlQ_sound`), `L · invQ L = 1` (interface `InvQUnitLowerStmt`), and
  `D̂_k = sqrtLoRel (1/D_k) ρ` satisfies `|D̂_k² D_k − 1| ≤ ρ` (`KLA.sqrtLoRel_bracket`).  Then
  `ldl_whiten` (1) gives `‖U x‖² ≤ (1 + ρ + 4ζ_G/δ²)‖x‖²` (`cuts_nc_whiten`), and
  `1 + ρ + 4ζ_G/δ² = 1 + 1/(3X^{kθ+kp+2}) ≤ (1 + 1/X)²` (`cuts_nc_arith`).  The padding columns of
  `uCol` (indices `≥ m`) are zero (`cuts_nc_reindex`).

## Reuse

`citU_zero`, `cutAt`/`citCuts`/`cutD`/`cutS` (citnDefsNodes/CITNDefs), `length_le_widthOf`,
`one_le_widthOf` (CITNSem); K-LA `KLA.ldlQ_posDef`, `KLA.ldlQ_sound`, `KLA.sqrtLoRel_bracket`
(klakitDefsLA); `CriticalCounting.Walks.Cost.OnGrid.zero`, `.mono` (HCBase); Mathlib
`sq_sum_le_card_mul_sum_sq`, `Finset.sum_map`, `Fin.castLEEmb`, `Finset.sum_subset`,
`Finset.abs_sum_le_sum_abs`, `Finset.sum_mul_sum`, `Matrix.add_mulVec`, `Matrix.mulVec_diagonal`,
`Real.abs_le_sqrt`, `Nat.le_ceil`, `List.single_le_sum`, `Array.getElem?_ofFn`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)
open scoped Matrix

/-! ## 1. Reading materialized tables -/

/-- Reading a materialized table. -/
theorem cuts_nc_aget_mkArr {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (k : Fin n) :
    aget (mkArr f) i.val k.val = f i k := by
  simp [aget, mkArr]

/-- The cut data of CIT-N at a cut `j < h`. -/
theorem cuts_nc_cutAt {V : Type} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (q : Par)
    {h j : ℕ} (hj : j < h) : cutAt P (citCuts P q h) j = cutD P q j := by
  unfold cutAt citCuts
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hj]

/-- The whitening table when `ldlQ` succeeds. -/
theorem cuts_nc_aget_whiten {m : ℕ} (S : Matrix (Fin m) (Fin m) ℚ) (ρ : ℚ)
    {L : Matrix (Fin m) (Fin m) ℚ} {D : Fin m → ℚ} (hL : ldlQ m S = .psd L D) (k i : Fin m) :
    aget (whitenArr m S ρ) k.val i.val =
      (if 0 < D k then sqrtLoRel (1 / D k) ρ else 0) * invQ m L k i := by
  unfold whitenArr
  rw [hL]
  exact cuts_nc_aget_mkArr _ k i

/-! ## 2. Quadratic forms -/

/-- `Σ_i Σ_k x_i x_k ⟨y_i, y_k⟩_μ = ‖Σ_i x_i y_i‖²_μ`. -/
theorem cuts_nc_gram_quad {ι : Type*} [Fintype ι] (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ)
    (x : Fin m → ℝ) :
    ∑ i, ∑ k, x i * x k * gramM μ y i k = wsq μ (fun p => ∑ i, x i * y i p) := by
  unfold gramM wip wsq
  have hR : ∀ p, μ p * (∑ i, x i * y i p) ^ 2 =
      ∑ i, ∑ k, x i * x k * (μ p * y i p * y k p) := by
    intro p
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl fun p _ => hR p]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- Entrywise error `≤ e` gives quadratic error `≤ m e ‖x‖²` (Cauchy–Schwarz). -/
theorem cuts_nc_quad_err {m : ℕ} (E : Fin m → Fin m → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hE : ∀ i k, |E i k| ≤ e) (x : Fin m → ℝ) :
    |∑ i, ∑ k, x i * x k * E i k| ≤ ((m : ℝ) * e) * ∑ i, x i ^ 2 := by
  calc |∑ i, ∑ k, x i * x k * E i k| ≤ ∑ i, ∑ k, |x i| * |x k| * e := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hE i k) (by positivity)
    _ = e * (∑ i, |x i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ e * (((Finset.univ : Finset (Fin m)).card : ℝ) * ∑ i, |x i| ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq he
    _ = ((m : ℝ) * e) * ∑ i, x i ^ 2 := by
        simp only [Finset.card_univ, Fintype.card_fin, sq_abs]
        ring

/-- **Positive definiteness of `G̃ + δ²C⁻¹`** (Lemma 8: `G̃ + Λ ⪰ (δ² − ζ_G)`). -/
theorem cuts_nc_posDef {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ)
    (Gt : Matrix (Fin m) (Fin m) ℚ) (ζG : ℝ) (hζ : ζG < (δ : ℝ) ^ 2)
    (hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2) :
    ∀ x : Fin m → ℚ, x ≠ 0 →
      0 < x ⬝ᵥ ((Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) *ᵥ x) := by
  intro x hx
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
  have hpos : 0 < ∑ i, xr i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx (funext hcon)
    have hi' : (0 : ℝ) < xr i ^ 2 := by
      have : xr i ≠ 0 := by simp [hxr, hi]
      positivity
    exact lt_of_lt_of_le hi' (Finset.single_le_sum (fun k _ => sq_nonneg (xr k))
      (Finset.mem_univ i))
  have hfinal : (0 : ℝ) <
      ((x ⬝ᵥ ((Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) *ᵥ x) : ℚ) : ℝ) := by
    rw [hqR, hsplit]
    have : 0 < ((δ : ℝ) ^ 2 - ζG) * ∑ i, xr i ^ 2 := mul_pos (by linarith) hpos
    nlinarith
  exact_mod_cast hfinal

/-- **The whitening bound at the `ldlQ` output** (CN-C3 (1), with the `psd` branch of `ldlQ`
forced by positive definiteness). -/
theorem cuts_nc_whiten (H_ldl : P_ldl_whiten.{0}) (hInv : InvQUnitLowerStmt) {ι : Type}
    [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ} (y : Fin m → ι → ℝ) (c : Fin m → ℚ)
    (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (hδ : 0 < δ) (Gt : Matrix (Fin m) (Fin m) ℚ)
    (hGs : ∀ i k, Gt i k = Gt k i) (ζG : ℝ) (hζ0 : 0 ≤ ζG) (hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2)
    (ρ : ℚ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) (S : Matrix (Fin m) (Fin m) ℚ)
    (hS : S = Gt + Matrix.diagonal (fun i => δ ^ 2 / c i)) (x : Fin m → ℝ) :
    wsq μ (fun p => ∑ k, x k * ∑ i, (aget (whitenArr m S ρ) k.val i.val : ℝ) * y i p) ≤
      (1 + (ρ : ℝ) + 4 * ζG / (δ : ℝ) ^ 2) * ∑ k, x k ^ 2 := by
  have hSs : ∀ i k, S i k = S k i := by
    intro i k
    subst hS
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hGs i k]
    by_cases hik : i = k
    · subst hik; rfl
    · rw [if_neg hik, if_neg (Ne.symm hik)]
  have hδ2 : ζG < (δ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (δ : ℝ) ^ 2 := by positivity
    linarith
  have hpd : ∀ x : Fin m → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x) := by
    subst hS
    exact cuts_nc_posDef μ hμ y c hc δ Gt ζG hδ2 hG
  obtain ⟨L, D, hL, hD⟩ := ldlQ_posDef hSs hpd
  obtain ⟨hLDL, -, hL1, hLlow⟩ := ldlQ_sound hSs hL
  have hLi : L * invQ m L = 1 := hInv L hL1 hLlow
  set dh : Fin m → ℚ := fun k => if 0 < D k then sqrtLoRel (1 / D k) ρ else 0 with hdh_def
  have hdh : ∀ i, |((dh i : ℚ) : ℝ) ^ 2 * (D i : ℝ) - 1| ≤ (ρ : ℝ) := by
    intro i
    have hDi := hD i
    obtain ⟨h1, h2⟩ := sqrtLoRel_bracket (x := 1 / D i) (τ := ρ) (by positivity) hρ0
      (by linarith)
    have hq : |dh i ^ 2 * D i - 1| ≤ ρ := by
      have hdi : dh i = sqrtLoRel (1 / D i) ρ := by simp only [hdh_def, if_pos hDi]
      rw [hdi]
      have e1 : (1 - ρ) * (1 / D i) * D i = 1 - ρ := by field_simp
      have e2 : 1 / D i * D i = 1 := by field_simp
      have k1 := mul_le_mul_of_nonneg_right h1 hDi.le
      have k2 := mul_le_mul_of_nonneg_right h2 hDi.le
      rw [e1] at k1
      rw [e2] at k2
      rw [abs_le]
      constructor <;> linarith
    exact_mod_cast hq
  have hW : ∀ k i : Fin m, aget (whitenArr m S ρ) k.val i.val = dh k * invQ m L k i :=
    fun k i => cuts_nc_aget_whiten S ρ hL k i
  have hLDL' : Gt + Matrix.diagonal (fun i => δ ^ 2 / c i) = L * Matrix.diagonal D * Lᵀ := by
    rw [← hS]; exact hLDL
  have hρR : (ρ : ℝ) ≤ 1 / 2 := by
    have h' := (Rat.cast_le (K := ℝ)).2 hρ
    push_cast at h'
    exact h'
  have H1 := (H_ldl μ hμ y c hc δ hδ Gt hGs ζG hζ0 hζ hG L D hLDL' (invQ m L) hLi dh (ρ : ℝ)
    (by positivity) hρR hdh).1 x
  simp only [hW]
  exact H1

/-! ## 3. The grid of the Gram integrand -/

/-- `(b/a)^k / (b/a)^{k+e} · b^{k+e} = a^e b^k`. -/
theorem cuts_nc_pow_identity (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (k e : ℕ) :
    (b / a) ^ k / (b / a) ^ (k + e) * b ^ (k + e) = a ^ e * b ^ k := by
  rw [div_pow, div_pow, pow_add, pow_add]
  field_simp

/-- `(1+θ)^{a+b}/B²` with `θ = 1/(t+1)`, `B = (1+θ)^J`, `a, b ≤ J` lies on the grid
`(t+2)^{2J}` with modulus `1`. -/
theorem cuts_nc_grid_pow (t J a b : ℕ) (ha : a ≤ J) (hb : b ≤ J) :
    OnGrid ((t + 2) ^ (2 * J)) 1
      ((1 + 1 / ((t : ℚ) + 1)) ^ (a + b) / ((1 + 1 / ((t : ℚ) + 1)) ^ J) ^ 2) := by
  set e := 2 * J - (a + b) with he
  have h2J : 2 * J = (a + b) + e := by omega
  have ht1 : (0 : ℚ) < (t : ℚ) + 1 := by positivity
  have ht2 : (0 : ℚ) < (t : ℚ) + 2 := by positivity
  have hr : (1 + 1 / ((t : ℚ) + 1)) = ((t : ℚ) + 2) / ((t : ℚ) + 1) := by
    field_simp; ring
  refine ⟨(((t + 1) ^ e * (t + 2) ^ (a + b) : ℕ) : ℤ), ?_, ?_⟩
  · rw [hr, ← pow_mul, mul_comm J 2, h2J]
    have key := cuts_nc_pow_identity ((t : ℚ) + 1) ((t : ℚ) + 2) ht1.ne' ht2.ne' (a + b) e
    rw [Int.cast_natCast]
    push_cast
    exact key
  · rw [abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity), Nat.cast_one, one_mul, ← pow_mul, mul_comm J 2]
    have h1 : (1 : ℚ) ≤ 1 + 1 / ((t : ℚ) + 1) := by
      have : (0 : ℚ) ≤ 1 / ((t : ℚ) + 1) := by positivity
      linarith
    exact pow_le_pow_right₀ h1 (by omega : a + b ≤ 2 * J)

/-- The final weight `ygFin` of CIT-N's Gram integrand lies on the grid `(kθ+2)^{2J}`. -/
theorem cuts_nc_ygFin_grid {V : Type} [DecidableEq V] (p : Prec) (X : ℕ) (δi δk : Option (Option V × V))
    (u : CSt V (Jc p X) 0) :
    OnGrid ((p.kθ + 2) ^ (2 * Jc p X)) 1 (ygFin (thQ p) (Bc p X) (Jc p X) δi δk u) := by
  rcases u with ⟨w, a, b, t⟩
  simp only [ygFin]
  split_ifs with hc
  · exact cuts_nc_grid_pow p.kθ (Jc p X) a.val b.val hc.2.2.2.1 hc.2.2.2.2
  · exact CriticalCounting.Walks.Cost.OnGrid.zero.mono zero_le_one

/-! ## 4. The Gram entries -/

/-- **One Gram entry**: `|G̃(c,c') − ⟨y_c, y_c'⟩_{lm}| ≤ B² s/√M` (CN-A at the grid of `ygFin`,
CN-F2). -/
theorem cuts_nc_entry (H_engA : P_engA_err_c) (H_gEnt : P_gEnt_target) (hEA : EngASpecStmt)
    {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d) (P : DirectedProblem V d)
    (p : Prec) (X s M : ℕ) (hM : 1 ≤ M) (c c' : HRec V d) :
    |(gEnt P (thQ p) (Bc p X) (Jc p X) s M c c' : ℝ) -
        ∑ w : Word d s, lm P w * yC P (thQ p : ℝ) (Jc p X) c w * yC P (thQ p : ℝ) (Jc p X) c' w| ≤
      (Bc p X : ℝ) ^ 2 * ((s : ℝ) / Real.sqrt (M : ℝ)) := by
  have hB : Bc p X ≠ 0 := by unfold Bc thQ; positivity
  rw [← H_gEnt hd P (thQ p) (Bc p X) hB (Jc p X) s c c']
  have hA := H_engA hEA hd P ⟨Jc p X, c.D, c'.D, [], none⟩ 0 s
    (ygFin (thQ p) (Bc p X) (Jc p X) c.u.toDart c'.u.toDart) ((p.kθ + 2) ^ (2 * Jc p X))
    (by positivity) (cuts_nc_ygFin_grid p X _ _) M hM
  unfold gEnt
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hA (by positivity)

/-- `B² s/√M_A2 ≤ ζ_G/m` for `M_A2 = ⌈(B²(h+1)m/ζ_G)²⌉ + 1` and `s ≤ h + 1`. -/
theorem cuts_nc_MA2_le (B hh ζ : ℚ) (hB : 0 < B) (hζ : 0 < ζ) (m s : ℕ) (hm : 1 ≤ m)
    (hs : (s : ℚ) ≤ hh) :
    (B : ℝ) ^ 2 * ((s : ℝ) / Real.sqrt ((⌈(B ^ 2 * hh * (m : ℚ) / ζ) ^ 2⌉₊ + 1 : ℕ) : ℝ)) ≤
      (ζ : ℝ) / m := by
  set A : ℚ := B ^ 2 * hh * (m : ℚ) / ζ with hA
  have hhh : (0 : ℚ) ≤ hh := le_trans (Nat.cast_nonneg s) hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hζR : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hMA : ((A : ℚ) : ℝ) ^ 2 ≤ ((⌈A ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (A ^ 2)
    have h' : ((A ^ 2 : ℚ) : ℝ) ≤ ((⌈A ^ 2⌉₊ : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h' ⊢
    linarith
  have hsq : ((A : ℚ) : ℝ) ≤ Real.sqrt ((⌈A ^ 2⌉₊ + 1 : ℕ) : ℝ) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hMA)
  have hsqpos : 0 < Real.sqrt ((⌈A ^ 2⌉₊ + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hAR : ((A : ℚ) : ℝ) = (B : ℝ) ^ 2 * (hh : ℝ) * (m : ℝ) / (ζ : ℝ) := by
    rw [hA]; push_cast; ring
  have hsR : (s : ℝ) ≤ (hh : ℝ) := by exact_mod_cast hs
  rw [mul_div_assoc', div_le_div_iff₀ hsqpos hm0]
  have k1 : (ζ : ℝ) * ((A : ℚ) : ℝ) = (B : ℝ) ^ 2 * (hh : ℝ) * (m : ℝ) := by
    rw [hAR]; field_simp
  have k2 : (ζ : ℝ) * ((A : ℚ) : ℝ) ≤ (ζ : ℝ) * Real.sqrt ((⌈A ^ 2⌉₊ + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsq hζR.le
  have k3 : (B : ℝ) ^ 2 * (s : ℝ) * (m : ℝ) ≤ (B : ℝ) ^ 2 * (hh : ℝ) * (m : ℝ) := by
    have : (0 : ℝ) ≤ (B : ℝ) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hsR this
    exact mul_le_mul_of_nonneg_right this hm0.le
  linarith

/-! ## 5. Parameter arithmetic -/

/-- `X ≥ 1`. -/
theorem cuts_nc_one_le_Xb (n h : ℕ) (η : ℚ) : 1 ≤ Xb n h η := by
  unfold Xb
  have : 0 < 64 * (n + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1) := by positivity
  omega

/-- `1 + ρ + 4ζ_G/δ² = 1 + 1/(3X^{kθ+kp+2}) ≤ (1 + 1/X)²` (§5.9 item 4). -/
theorem cuts_nc_arith (p : Prec) (X : ℕ) (hX : 1 ≤ X) :
    1 + (rho p X : ℝ) + 4 * (zetaG p X : ℝ) / (dlt p X : ℝ) ^ 2 ≤ (1 + 1 / (X : ℝ)) ^ 2 := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set e := p.kθ + p.kp + 2 with he
  have hY : (X : ℝ) ≤ (X : ℝ) ^ e := by
    calc (X : ℝ) = (X : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (X : ℝ) ^ e := pow_le_pow_right₀ hXr (by omega)
  have hY0 : (0 : ℝ) < (X : ℝ) ^ e := by positivity
  have hδ : (0 : ℝ) < (dlt p X : ℝ) := by
    unfold dlt; push_cast; positivity
  have e1 : 4 * (zetaG p X : ℝ) / (dlt p X : ℝ) ^ 2 = 1 / (6 * (X : ℝ) ^ e) := by
    have hδ2 : (dlt p X : ℝ) ^ 2 ≠ 0 := by positivity
    unfold zetaG
    push_cast
    rw [he]
    field_simp
    ring
  have e2 : (rho p X : ℝ) = 1 / (6 * (X : ℝ) ^ e) := by
    unfold rho; push_cast; rw [he]
  rw [e1, e2]
  have h3 : 1 / (6 * (X : ℝ) ^ e) ≤ 1 / (X : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hX0]
    nlinarith
  have h4 : (1 + 1 / (X : ℝ)) ^ 2 = 1 + 2 * (1 / (X : ℝ)) + (1 / (X : ℝ)) ^ 2 := by ring
  rw [h4]
  have h5 : (0 : ℝ) ≤ (1 / (X : ℝ)) ^ 2 := sq_nonneg _
  linarith

/-! ## 6. The cut-level bound (abstract table, then CIT-N's `cutS`) -/

/-- **The near-contraction of the whitened columns for an abstract Gram table** `Ga` (symmetric,
entries within `ζ_G/m` of the exact Gram): `‖Σ_k x_k Σ_i W_{ki} y_i‖² ≤ (1+ρ+4ζ_G/δ²)‖x‖²` for the
`whitenArr` of `S = Ga + δ²C⁻¹` (the table `Sa` of `cutS`). -/
theorem cuts_nc_tab (H_ldl : P_ldl_whiten.{0}) (hInv : InvQUnitLowerStmt) {ι : Type}
    [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ} (y : Fin m → ι → ℝ) (c : Fin m → ℚ)
    (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (hδ : 0 < δ) (Ga : Array (Array ℚ))
    (hGs : ∀ i k : Fin m, aget Ga i.val k.val = aget Ga k.val i.val) (ζG : ℝ) (hζ0 : 0 ≤ ζG)
    (hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (hent : ∀ i k : Fin m, |(aget Ga i.val k.val : ℝ) - gramM μ y i k| ≤ ζG / m)
    (ρ : ℚ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) (x : Fin m → ℝ) :
    wsq μ (fun p => ∑ k, x k * ∑ i,
        (aget (whitenArr m (arrMat m (mkArr fun (i k : Fin m) =>
          aget Ga i.val k.val + if i = k then δ ^ 2 / c i else 0)) ρ) k.val i.val : ℝ) * y i p) ≤
      (1 + (ρ : ℝ) + 4 * ζG / (δ : ℝ) ^ 2) * ∑ k, x k ^ 2 := by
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
  exact cuts_nc_whiten H_ldl hInv μ hμ y c hc δ hδ (arrMat m Ga) (fun i k => hGs i k) ζG hζ0 hζ
    hG ρ hρ0 hρ _ hS x

/-- Reading CIT-N's Gram table. -/
theorem cuts_nc_aget_gArr {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (cs : List (HRec V d))
    (i k : Fin cs.length) :
    aget (gArr P θ B J s MA cs) i.val k.val =
      if i ≤ k then gEnt P θ B J s MA (cs.get i) (cs.get k)
      else gEnt P θ B J s MA (cs.get k) (cs.get i) :=
  cuts_nc_aget_mkArr _ i k

/-- CIT-N's Gram table is symmetric. -/
theorem cuts_nc_gArr_symm {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (cs : List (HRec V d))
    (i k : Fin cs.length) :
    aget (gArr P θ B J s MA cs) i.val k.val = aget (gArr P θ B J s MA cs) k.val i.val := by
  rw [cuts_nc_aget_gArr, cuts_nc_aget_gArr]
  rcases lt_trichotomy i k with hik | rfl | hik
  · rw [if_pos hik.le, if_neg (not_le.2 hik)]
  · rfl
  · rw [if_neg (not_le.2 hik), if_pos hik.le]

/-- The Gram matrix is symmetric. -/
theorem cuts_nc_gramM_symm {ι : Type*} [Fintype ι] (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ)
    (i k : Fin m) : gramM μ y i k = gramM μ y k i := by
  unfold gramM wip
  exact Finset.sum_congr rfl fun p _ => by ring

/-- `lm ≥ 0`. -/
theorem cuts_nc_lm_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) {s : ℕ} (w : Word d s) : 0 ≤ lm P w := by
  unfold lm
  split_ifs
  · unfold mass; positivity
  · exact le_rfl

/-- **The near-contraction at an interior cut** (`1 ≤ j < h`): CIT-N's cut data `cutS` at
`mkPar` gives `‖Σ_k x_k u_k‖² ≤ (1 + 1/X)²‖x‖²`. -/
theorem cuts_nc_cutS (H_ldl : P_ldl_whiten.{0}) (H_engA : P_engA_err_c)
    (H_gEnt : P_gEnt_target) (H_cm : P_centres_mass) (hEA : EngASpecStmt)
    (hInv : InvQUnitLowerStmt) {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (p : Prec) (n h : ℕ) (η : ℚ) (j : ℕ) (hj : j < h)
    (x : Fin (cutS P (mkPar p n h η) j).cs.length → ℝ) :
    wsq (lm P) (fun w : Word d j => ∑ k, x k * ∑ i,
        (aget (cutS P (mkPar p n h η) j).Wa k.val i.val : ℝ) *
          yC P ((mkPar p n h η).θ : ℝ) (mkPar p n h η).J ((cutS P (mkPar p n h η) j).cs.get i) w) ≤
      (1 + 1 / (Xb n h η : ℝ)) ^ 2 * ∑ k, x k ^ 2 := by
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
  have hρ : rho p (Xb n h η) ≤ 1 / 2 := by
    unfold rho
    exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
  have hζδ : (zetaG p (Xb n h η) : ℝ) ≤ (dlt p (Xb n h η) : ℝ) ^ 2 / 2 := by
    have hq : zetaG p (Xb n h η) ≤ dlt p (Xb n h η) ^ 2 / 2 := by
      unfold zetaG
      exact div_le_div_of_nonneg_left (sq_nonneg _) two_pos (by linarith)
    have h' := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at h'
    exact h'
  have hMc : 1 ≤ Mcen p (Xb n h η) h := Nat.le_add_left 1 _
  obtain ⟨hmpos, hmsum⟩ := H_cm hd P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
    (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j hMc
  -- the centres and the Engine-A sample size of their Gram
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
    · exact (cuts_nc_entry H_engA H_gEnt hEA hd P p (Xb n h η) j _ hMA _ _).trans hbd
    · rw [cuts_nc_gramM_symm]
      exact (cuts_nc_entry H_engA H_gEnt hEA hd P p (Xb n h η) j _ hMA _ _).trans hbd
  have key := cuts_nc_tab H_ldl hInv (lm P) (fun w => cuts_nc_lm_nonneg P w)
    (fun i (w : Word d j) => yC P (thQ p : ℝ) (Jc p (Xb n h η))
      ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i) w)
    (fun i => ((centres P (thQ p) (Bc p (Xb n h η)) (Jc p (Xb n h η))
        (MA1 p (Xb n h η) h) (Mcen p (Xb n h η) h) j).get i).m) hc (dlt p (Xb n h η)) hδ
    _ (cuts_nc_gArr_symm _ _ _ _ _ _ _) (zetaG p (Xb n h η) : ℝ) (by positivity) hζδ hent
    (rho p (Xb n h η)) hρ0 hρ x
  exact key.trans (mul_le_mul_of_nonneg_right (cuts_nc_arith p (Xb n h η) hX1)
    (Finset.sum_nonneg fun k _ => sq_nonneg _))

/-! ## 7. Padding and the root cut -/

/-- The padding columns of `uCol` are zero: the sum over the width is the sum over the centres. -/
theorem cuts_nc_reindex {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (θ : ℝ) (J : ℕ) (cd : CutD V d) {r : ℕ} (hmr : cd.cs.length ≤ r)
    (x : Fin r → ℝ) {s : ℕ} (w : Word d s) :
    ∑ k : Fin r, x k * uCol P θ J cd r k w =
      ∑ k : Fin cd.cs.length, x (Fin.castLE hmr k) *
        ∑ i, (aget cd.Wa k.val i.val : ℝ) * yC P θ J (cd.cs.get i) w := by
  have hF : ∀ k : Fin cd.cs.length,
      x (Fin.castLE hmr k) * uCol P θ J cd r (Fin.castLE hmr k) w =
        x (Fin.castLE hmr k) * ∑ i, (aget cd.Wa k.val i.val : ℝ) * yC P θ J (cd.cs.get i) w := by
    intro k
    unfold uCol
    rw [dif_pos (by simp)]
    rfl
  rw [← Finset.sum_congr rfl fun k _ => hF k]
  have hmap : ∑ k : Fin cd.cs.length, x (Fin.castLE hmr k) * uCol P θ J cd r (Fin.castLE hmr k) w =
      ∑ k ∈ Finset.univ.map (Fin.castLEEmb hmr), x k * uCol P θ J cd r k w := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have hk' : ¬ k.val < cd.cs.length := by
    intro hlt
    apply hk
    exact Finset.mem_map.2 ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [uCol, hk']

/-- `‖x|_m‖² ≤ ‖x‖²`. -/
theorem cuts_nc_sum_castLE_le {m r : ℕ} (hmr : m ≤ r) (x : Fin r → ℝ) :
    ∑ k : Fin m, x (Fin.castLE hmr k) ^ 2 ≤ ∑ k, x k ^ 2 := by
  have hmap : ∑ k : Fin m, x (Fin.castLE hmr k) ^ 2 =
      ∑ k ∈ Finset.univ.map (Fin.castLEEmb hmr), x k ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)

/-- **The root cut** `U₀ = [1]` is a near-contraction for every `κ ≥ 0`. -/
theorem cuts_nc_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (q : Par) (h : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) : NCAt P (citU P q h 0) κ := by
  intro x
  have hr : 0 < widthOf P (citCuts P q h) h := one_le_widthOf _ _ _
  have hsum : ∀ w : Word d 0, ∑ k, x k * citU P q h 0 k w = x ⟨0, hr⟩ := by
    intro w
    simp_rw [citU_zero P q h _ w]
    rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin (widthOf P (citCuts P q h) h))]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [this]
    · simp
  unfold wsq
  simp_rw [hsum]
  rw [Fintype.sum_unique]
  have hlm : lm P (default : Word d 0) ≤ 1 := by
    unfold lm
    split_ifs
    · simp [mass]
    · exact zero_le_one
  have h1 : x ⟨0, hr⟩ ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ _)
  have h2 : 1 ≤ (1 + κ) ^ 2 := by nlinarith
  have h3 : 0 ≤ ∑ k, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  calc lm P (default : Word d 0) * x ⟨0, hr⟩ ^ 2 ≤ 1 * x ⟨0, hr⟩ ^ 2 :=
        mul_le_mul_of_nonneg_right hlm (sq_nonneg _)
    _ ≤ ∑ k, x k ^ 2 := by linarith
    _ ≤ (1 + κ) ^ 2 * ∑ k, x k ^ 2 := le_mul_of_one_le_left h3 h2

/-! ## 8. The node -/

/-- **Node CN-G1 (near-contraction of CIT-N's columns).**  Source: Lemma 8 (2) "`‖U‖² ≤ 1 + ρ +
4ζ_G/δ²`" with §5.9 item 4 "`ζ_G, ρ ≤ …` … Also `κ ≤ 1/(4h)`": at `mkPar`, `ρ + 4ζ_G/δ² ≤ 1/(3X)`,
so `‖U_j‖ ≤ 1 + 1/X`; `U_0 = [1]`.  From the frozen nodes CN-C3 `ldl_whiten`, CN-A `engA_err_c`,
CN-F2 `gEnt_target` and CN-H3 `centres_mass`. -/
theorem cuts_nc (H_ldl_whiten : P_ldl_whiten.{0}) (H_engA_err_c : P_engA_err_c)
    (H_gEnt_target : P_gEnt_target) (H_centres_mass : P_centres_mass) : P_cuts_nc := by
  intro d hEA hInv hd p V _ _ P h η _hη j hj
  have hd1 : 1 ≤ d := by omega
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact cuts_nc_zero P _ h _ (by positivity)
  · intro x
    have hcut : cutAt P (citCuts P (mkPar p (Fintype.card V) h η) h) j =
        cutS P (mkPar p (Fintype.card V) h η) j := by
      rw [cuts_nc_cutAt P _ hj]
      unfold cutD
      rw [if_neg (by omega)]
    have hmr : (cutS P (mkPar p (Fintype.card V) h η) j).cs.length ≤
        widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h := by
      have := length_le_widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) hj
      rwa [hcut] at this
    show wsq (lm P) (fun w => ∑ k, x k * uCol P ((mkPar p (Fintype.card V) h η).θ : ℝ)
      (mkPar p (Fintype.card V) h η).J (cutAt P (citCuts P (mkPar p (Fintype.card V) h η) h) j)
        _ k w) ≤ _
    rw [hcut]
    have e : (fun w : Word d j => ∑ k, x k * uCol P ((mkPar p (Fintype.card V) h η).θ : ℝ)
        (mkPar p (Fintype.card V) h η).J (cutS P (mkPar p (Fintype.card V) h η) j)
          (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h) k w) =
        fun w => ∑ k : Fin (cutS P (mkPar p (Fintype.card V) h η) j).cs.length,
          x (Fin.castLE hmr k) * ∑ i,
            (aget (cutS P (mkPar p (Fintype.card V) h η) j).Wa k.val i.val : ℝ) *
              yC P ((mkPar p (Fintype.card V) h η).θ : ℝ) (mkPar p (Fintype.card V) h η).J
                ((cutS P (mkPar p (Fintype.card V) h η) j).cs.get i) w :=
      funext fun w => cuts_nc_reindex P _ _ _ hmr x w
    rw [e]
    calc _ ≤ (1 + 1 / (Xb (Fintype.card V) h η : ℝ)) ^ 2 *
          ∑ k : Fin (cutS P (mkPar p (Fintype.card V) h η) j).cs.length,
            x (Fin.castLE hmr k) ^ 2 :=
          cuts_nc_cutS H_ldl_whiten H_engA_err_c H_gEnt_target H_centres_mass hEA hInv hd1 P p
            (Fintype.card V) h η j hj (fun k => x (Fin.castLE hmr k))
      _ ≤ _ := mul_le_mul_of_nonneg_left (cuts_nc_sum_castLE_le hmr x) (sq_nonneg _)

/-- **Node CN-G1 with the frozen statement written out verbatim** (binders as in
`CITNNodes.lean:402`, the section variable `d` an explicit `{d : ℕ}` binder), from the four assumed
frozen nodes. -/
theorem cuts_nc_proof (H_ldl_whiten : P_ldl_whiten.{0}) (H_engA_err_c : P_engA_err_c)
    (H_gEnt_target : P_gEnt_target) (H_centres_mass : P_centres_mass) {d : ℕ}
    (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) (p : Prec)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (h : ℕ) (η : ℚ)
    (hη : 0 < η) :
    ∀ j < h, NCAt P (citU P (mkPar p (Fintype.card V) h η) h j)
      (1 / (Xb (Fintype.card V) h η : ℝ)) :=
  cuts_nc H_ldl_whiten H_engA_err_c H_gEnt_target H_centres_mass hEA hInv hd p V P h η hη

end CritFPTAS.CITN.N
