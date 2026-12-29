import CritFPTAS.AHM2v2Defs
import CritFPTAS.AHRDv2N_fold_Db

/-!
# ahm2v2 node `fold_hyps` (FOLD): the fold of a v2 instance is a v1 instance

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.fold_hyps`); design report
`formalization/reports/AHM2V2-design.md` §5–§6.  `may_assume`: none (the proved node file
`AHRDv2N_fold_Db` is imported for `N2.fold_Db`).

Proof.  The loss is `ε₁ := ε + log Λ`, `Λ := max(1, W_max², W_max, B_max) · 4^{t+1}`.  Every non-forecast
field is the `RDHyps2` field (the fold has the same Φ, placement data, records, laws and realization as
`base`; `fold.Db = Db2` by FOLD-D).  The forecast fields hold by construction (`foldFore`, `foldW`,
`foldB`); `xsplit` because the folded ratio times the folded forecast is the true forecast; `r18` because
every folded coefficient is `C λ · coef` with `‖λ‖ ≤ Λ` (`fold_ratio`) and `Λ ≤ e^{(ε₁−ε)(m+l+G)}`
(`m ≥ 1`); `locl` and `pcent` from the v2 clauses at the same `η`; (R19), (B26) from the geometric sums of
the decaying folded forecasts (`∑ 4^{-(s+m)} ≤ 4/9`, `∑ d 4^{-(j+1)} ≤ d/3`).
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory

theorem fold_support_C_mul (a : ℂ) (p : RPol) : (MvPolynomial.C a * p).support ⊆ p.support := by
  rw [MvPolynomial.C_mul']; exact MvPolynomial.support_smul

theorem fold_l1Norm_nonneg (p : RPol) : 0 ≤ l1Norm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem fold_l1Norm_C_mul_le (a : ℂ) (p : RPol) :
    l1Norm (MvPolynomial.C a * p) ≤ ‖a‖ * l1Norm p := by
  unfold l1Norm
  rw [Finset.mul_sum]
  calc ∑ μ ∈ (MvPolynomial.C a * p).support, ‖AddMonoidAlgebra.coeff (MvPolynomial.C a * p) μ‖
      = ∑ μ ∈ (MvPolynomial.C a * p).support, ‖a‖ * ‖AddMonoidAlgebra.coeff p μ‖ := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [MvPolynomial.coeff_C_mul, norm_mul]
    _ ≤ ∑ μ ∈ p.support, ‖a‖ * ‖AddMonoidAlgebra.coeff p μ‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fold_support_C_mul a p)
          (fun _ _ _ => by positivity)

theorem fold_norm_div_real_le {z : ℂ} {r L : ℝ} (hr : 0 < r) (h : ‖z‖ ≤ L * r) :
    ‖z / (r : ℂ)‖ ≤ L := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
  exact h

/-- `M ≤ Λ · (1/4)^k` for `k ≤ t + 1`, where `Λ = M · 4^{t+1}`, `M ≥ 0`. -/
theorem fold_key {M : ℝ} (hM : 0 ≤ M) {t k : ℕ} (hk : k ≤ t + 1) :
    M ≤ M * 4 ^ (t + 1) * (1 / 4 : ℝ) ^ k := by
  have h1 : (1 : ℝ) ≤ 4 ^ (t + 1) * (1 / 4 : ℝ) ^ k := by
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hk
  calc M = M * 1 := (mul_one M).symm
    _ ≤ M * (4 ^ (t + 1) * (1 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left h1 hM
    _ = M * 4 ^ (t + 1) * (1 / 4 : ℝ) ^ k := by ring

theorem fold_quarter_le_half (k : ℕ) : (1 / 4 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- The geometric bound `∑_{s<t+1} ∑_{1≤m≤t+1} e^{−b₀m} 4^{−(s+m)} ≤ 1`. -/
theorem fold_winSum_le (t : ℕ) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∑ s' ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) * foldW s' m' ^ 2 ≤ 1 := by
  have hq0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hterm : ∀ s' m' : ℕ, Real.exp (-(b₀ * m')) * foldW s' m' ^ 2 ≤
      (1 / 4 : ℝ) ^ s' * (1 / 4 : ℝ) ^ m' := by
    intro s' m'
    have he : Real.exp (-(b₀ * m')) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ b₀ * m' := by positivity
      linarith)
    have hw : foldW s' m' ^ 2 = (1 / 4 : ℝ) ^ s' * (1 / 4 : ℝ) ^ m' := by
      unfold foldW
      rw [← pow_add, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hw]
    have : 0 ≤ (1 / 4 : ℝ) ^ s' * (1 / 4 : ℝ) ^ m' := by positivity
    nlinarith
  have hs : ∑ s' ∈ range (t + 1), (1 / 4 : ℝ) ^ s' ≤ 4 / 3 := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := t + 1) hq0 hq1
    rw [← Finset.range_eq_Ico] at this
    norm_num at this ⊢; linarith
  have hm : ∑ m' ∈ Icc 1 (t + 1), (1 / 4 : ℝ) ^ m' ≤ 1 / 3 := by
    have := geom_sum_Ico_le_of_lt_one (m := 1) (n := t + 2) hq0 hq1
    have e : Icc 1 (t + 1) = Ico 1 (t + 2) := by ext i; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e]; norm_num at this ⊢; linarith
  calc ∑ s' ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) * foldW s' m' ^ 2
      ≤ ∑ s' ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1), (1 / 4 : ℝ) ^ s' * (1 / 4 : ℝ) ^ m' :=
        Finset.sum_le_sum fun s' _ => Finset.sum_le_sum fun m' _ => hterm s' m'
    _ = (∑ s' ∈ range (t + 1), (1 / 4 : ℝ) ^ s') * ∑ m' ∈ Icc 1 (t + 1), (1 / 4 : ℝ) ^ m' := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
    _ ≤ 4 / 3 * (1 / 3) := mul_le_mul hs hm (Finset.sum_nonneg fun _ _ => by positivity)
        (by norm_num)
    _ ≤ 1 := by norm_num

/-- The geometric bound `(1/(d+1)) ∑_{j<t+1} ∑_x |foldB j|² ≤ 1`. -/
theorem fold_bslSum_le (d t : ℕ) :
    1 / ((d : ℝ) + 1) * ∑ j ∈ range (t + 1), ∑ _x : Fin d, ‖foldB j‖ ^ 2 ≤ 1 := by
  have hq0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hb : ∀ j : ℕ, ‖foldB j‖ ^ 2 ≤ (1 / 4 : ℝ) ^ j := by
    intro j
    unfold foldB
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul]
    calc (1 / 2 : ℝ) ^ ((j + 1) * 2) ≤ (1 / 2 : ℝ) ^ (j * 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 4 : ℝ) ^ j := by rw [mul_comm, pow_mul]; norm_num
  have hs : ∑ j ∈ range (t + 1), (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := t + 1) hq0 hq1
    rw [← Finset.range_eq_Ico] at this
    norm_num at this ⊢; linarith
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsum : ∑ j ∈ range (t + 1), ∑ _x : Fin d, ‖foldB j‖ ^ 2 ≤ (d : ℝ) * (4 / 3) := by
    calc ∑ j ∈ range (t + 1), ∑ _x : Fin d, ‖foldB j‖ ^ 2
        ≤ ∑ j ∈ range (t + 1), (d : ℝ) * (1 / 4 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)
      _ = (d : ℝ) * ∑ j ∈ range (t + 1), (1 / 4 : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ (d : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  -- the crude bound `∑ ≤ d · 4/3` loses a factor `4`; use `|foldB j|² ≤ (1/4)^{j+1}` instead
  have hb' : ∀ j : ℕ, ‖foldB j‖ ^ 2 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
    intro j
    unfold foldB
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
      show (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j = (1 / 4 : ℝ) ^ (j + 1) by ring,
      show (j + 1) * 2 = 2 * (j + 1) by ring, pow_mul]
    norm_num
  have hsum' : ∑ j ∈ range (t + 1), ∑ _x : Fin d, ‖foldB j‖ ^ 2 ≤ (d : ℝ) * (1 / 3) := by
    calc ∑ j ∈ range (t + 1), ∑ _x : Fin d, ‖foldB j‖ ^ 2
        ≤ ∑ j ∈ range (t + 1), (d : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hb' j) (Nat.cast_nonneg _)
      _ = (d : ℝ) * (1 / 4) * ∑ j ∈ range (t + 1), (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (d : ℝ) * (1 / 4) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (d : ℝ) * (1 / 3) := by ring
  have _ := hsum
  calc 1 / ((d : ℝ) + 1) * ∑ j ∈ range (t + 1), ∑ _x : Fin d, ‖foldB j‖ ^ 2
      ≤ 1 / ((d : ℝ) + 1) * ((d : ℝ) * (1 / 3)) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hd0]
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- A finite double sum of `f • (C λ_i · g)` with `λ_i = c` wherever `f ≠ 0` is `C c` times the sum of
`f • g`. -/
theorem fold_sum_smul_C {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℂ) (g : ι → κ → RPol)
    (lam : ι → ℂ) (c : ℂ) (h : ∀ i k, f i k ≠ 0 → lam i = c)
    (h0 : ∑ i, ∑ k, f i k • g i k = 0) :
    ∑ i, ∑ k, f i k • (MvPolynomial.C (lam i) * g i k) = 0 := by
  have e : ∀ i k, f i k • (MvPolynomial.C (lam i) * g i k) =
      MvPolynomial.C c * (f i k • g i k) := by
    intro i k
    by_cases hf : f i k = 0
    · simp [hf]
    · rw [h i k hf, mul_smul_comm]
  simp only [e, ← Finset.mul_sum, h0, mul_zero]

section Fold

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
  {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- **The folded ratio is bounded**: on a name attached to an interval, the folded coefficient is
`C λ · coef` with `‖λ‖ ≤ max(1, W_max², W_max, B_max) · 4^{t+1}`. -/
theorem fold_ratio (hd : 2 ≤ d) (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) {K : RDConst}
    {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
    (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (w : Word d t) (ρ : Fin t → Fin m)
    (η : 𝓜.base.ΦHid) (nm : 𝓜.base.Name) (a : SchedInterval (t + 1) H) (ha : 𝓜.base.nIv nm = some a) :
    ∃ lam : ℂ, ‖lam‖ ≤ max 1 (max (K.Wmax ^ 2) (max K.Wmax K.Bmax)) * 4 ^ (t + 1) ∧
      𝓜.foldCoef w ρ η nm = MvPolynomial.C lam * 𝓜.base.coef w ρ η nm := by
  set M : ℝ := max 1 (max (K.Wmax ^ 2) (max K.Wmax K.Bmax)) with hMdef
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hWM : K.Wmax ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hW2M : K.Wmax ^ 2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBM : K.Bmax ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hfit : (a.start : ℕ) + a.len ≤ t + 1 := a.fits
  have hfore := hH.fore w η nm a ha
  have henv := hH.envBd w η a.start a.len
  rcases hk : 𝓜.base.nKind nm with _ | _ | x
  · -- O
    refine ⟨𝓜.fore w η nm / (((foldW a.start a.len ^ 2 : ℝ)) : ℂ), ?_, ?_⟩
    · refine fold_norm_div_real_le (by have := foldW_pos a.start a.len; positivity) ?_
      have h1 : ‖𝓜.fore w η nm‖ ≤ K.Wmax ^ 2 := (hfore.2 hk).trans
        (pow_le_pow_left₀ henv.1 henv.2 2)
      have h2 : foldW a.start a.len ^ 2 = (1 / 4 : ℝ) ^ ((a.start : ℕ) + a.len) := by
        unfold foldW; rw [← pow_mul, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul,
          mul_comm]
      rw [h2]
      exact h1.trans (hW2M.trans (fold_key hM0 hfit))
    · simp only [RDModel2.foldCoef, RDModel2.foldFore, ha, hk]
      push_cast; rfl
  · -- P
    refine ⟨𝓜.fore w η nm / ((foldW a.start a.len : ℝ) : ℂ), ?_, ?_⟩
    · refine fold_norm_div_real_le (foldW_pos a.start a.len) ?_
      have h1 : ‖𝓜.fore w η nm‖ ≤ K.Wmax := (hfore.1 hk).trans henv.2
      have h2 : (1 / 4 : ℝ) ^ ((a.start : ℕ) + a.len) ≤ foldW a.start a.len :=
        fold_quarter_le_half _
      have h3 := fold_key hM0 hfit
      have h4 : M * 4 ^ (t + 1) * (1 / 4 : ℝ) ^ ((a.start : ℕ) + a.len) ≤
          M * 4 ^ (t + 1) * foldW a.start a.len :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · simp only [RDModel2.foldCoef, RDModel2.foldFore, ha, hk]
  · -- D x
    refine ⟨𝓜.Bsl w η (procTime a) x / foldB (procTime a), ?_, ?_⟩
    · unfold foldB
      refine fold_norm_div_real_le (by positivity) ?_
      have h1 : ‖𝓜.Bsl w η (procTime a) x‖ ≤ K.Bmax := hH.bslBd w η _ x
      have hj : ((procTime a : Fin (t + 1)) : ℕ) + 1 ≤ t + 1 := by
        have := (procTime a).isLt; omega
      have h2 : (1 / 4 : ℝ) ^ (((procTime a : Fin (t + 1)) : ℕ) + 1) ≤
          (1 / 2 : ℝ) ^ (((procTime a : Fin (t + 1)) : ℕ) + 1) := fold_quarter_le_half _
      have h3 := fold_key hM0 hj
      have h4 : M * 4 ^ (t + 1) * (1 / 4 : ℝ) ^ (((procTime a : Fin (t + 1)) : ℕ) + 1) ≤
          M * 4 ^ (t + 1) * (1 / 2 : ℝ) ^ (((procTime a : Fin (t + 1)) : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · simp only [RDModel2.foldCoef, ha, hk]

end Fold

theorem fold_hyps {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) (hH : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) :
    ∃ ε₁ : ℝ, RDHyps hd 𝓜.fold (foldK d K) ε₁ ξ Ccap Dp rb bexp n s T R := by
  classical
  set Λ : ℝ := max 1 (max (K.Wmax ^ 2) (max K.Wmax K.Bmax)) * 4 ^ (t + 1) with hΛdef
  have hΛ1 : 1 ≤ Λ := by
    have h1 : (1 : ℝ) ≤ max 1 (max (K.Wmax ^ 2) (max K.Wmax K.Bmax)) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ 4 ^ (t + 1) := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
  have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine ⟨ε + Real.log Λ, ?_⟩
  exact
  { kid := hH.kid
    kbd := hH.kbd
    hol := hH.hol
    deg := hH.deg
    phidef := hH.phidef
    rd4 := hH.rd4
    names := hH.names
    xsplit := by
      intro w ρ η nm
      obtain ⟨hD, hOP⟩ := hH.xsplit w ρ η nm
      refine ⟨fun x hk0 a ha0 => ?_, fun hk0 => ?_⟩
      · have hk : 𝓜.base.nKind nm = NKind.D x := hk0
        have ha : 𝓜.base.nIv nm = some a := ha0
        change 𝓜.base.xImp w ρ η nm = MvPolynomial.C ((1 - (d : ℂ) *
          (if slotChron w (procTime a) = some x then 1 else 0)) * foldB (procTime a)) *
            𝓜.foldCoef w ρ η nm
        have hc : 𝓜.foldCoef w ρ η nm = MvPolynomial.C (𝓜.Bsl w η (procTime a) x /
            foldB (procTime a)) * 𝓜.base.coef w ρ η nm := by
          simp only [RDModel2.foldCoef, ha, hk]
        have hB := foldB_ne (procTime a : ℕ)
        have e : (1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
            foldB (procTime a) * (𝓜.Bsl w η (procTime a) x / foldB (procTime a)) =
            (1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
              𝓜.Bsl w η (procTime a) x := by
          field_simp
        rw [hD x hk a ha, hc, ← mul_assoc, ← map_mul, e]
      · have hk : 𝓜.base.nKind nm = NKind.O ∨ 𝓜.base.nKind nm = NKind.P := hk0
        change 𝓜.base.xImp w ρ η nm = MvPolynomial.C (𝓜.foldFore nm) * 𝓜.foldCoef w ρ η nm
        rw [hOP hk]
        rcases hIv : 𝓜.base.nIv nm with _ | a
        · rcases hk with hk | hk <;>
          · simp only [RDModel2.foldCoef, RDModel2.foldFore, hIv, hk, div_one, map_one, one_mul]
        · have hpos := foldW_pos a.start a.len
          rcases hk with hk | hk
          · simp only [RDModel2.foldCoef, RDModel2.foldFore, hIv, hk]
            rw [← mul_assoc, ← map_mul]
            congr 2
            have : ((foldW a.start a.len : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
            field_simp
          · simp only [RDModel2.foldCoef, RDModel2.foldFore, hIv, hk]
            rw [← mul_assoc, ← map_mul]
            congr 2
            have : ((foldW a.start a.len : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
            field_simp
    reqexp := hH.reqexp
    cert := hH.cert
    aux := hH.aux
    r18 := by
      intro w ρ η a k l G kd
      have hbase := hH.r18 w ρ η a k l G kd
      have hX : (1 : ℝ) ≤ (a.len : ℝ) + l + G := by
        have := a.len_pos
        have h1 : (1 : ℝ) ≤ (a.len : ℝ) := by exact_mod_cast this
        have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
        linarith
      have hR0 : 0 ≤ K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l *
          ((d : ℝ) ^ G)⁻¹ :=
        le_trans (Finset.sum_nonneg fun _ _ => fold_l1Norm_nonneg _) hbase
      have hterm : ∀ nm ∈ (𝓜.base.namesOf a).filter (fun nm => 𝓜.base.nShape nm = (k, l, G) ∧
          (match kd with
            | none => 𝓜.base.nKind nm = NKind.O ∨ 𝓜.base.nKind nm = NKind.P
            | some x => 𝓜.base.nKind nm = NKind.D x)),
          l1Norm (𝓜.foldCoef w ρ η nm) ≤ Λ * l1Norm (𝓜.base.coef w ρ η nm) := by
        intro nm hnm
        have ha : 𝓜.base.nIv nm = some a :=
          (Finset.mem_filter.1 (Finset.mem_filter.1 hnm).1).2
        obtain ⟨lam, hlam, heq⟩ := fold_ratio hd 𝓜 hH w ρ η nm a ha
        rw [heq]
        exact (fold_l1Norm_C_mul_le lam _).trans
          (mul_le_mul_of_nonneg_right hlam (fold_l1Norm_nonneg _))
      have hexp : Λ * Real.exp (ε * ((a.len : ℝ) + l + G)) ≤
          Real.exp ((ε + Real.log Λ) * ((a.len : ℝ) + l + G)) := by
        have hlog : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
        rw [add_mul, Real.exp_add, mul_comm Λ]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc Λ = Real.exp (Real.log Λ) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (Real.log Λ * ((a.len : ℝ) + l + G)) :=
              Real.exp_le_exp.2 (le_mul_of_one_le_right hlog hX)
      refine le_trans (Finset.sum_le_sum
        (g := fun nm => Λ * l1Norm (𝓜.base.coef w ρ η nm)) fun nm hnm => hterm nm hnm) ?_
      refine le_trans (le_of_eq (Finset.mul_sum _ _ Λ).symm) ?_
      refine le_trans (mul_le_mul_of_nonneg_left hbase (by linarith)) ?_
      show Λ * (K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹) ≤
        K.Cε ^ k * Real.exp ((ε + Real.log Λ) * ((a.len : ℝ) + l + G)) * thetaW d ^ l *
          ((d : ℝ) ^ G)⁻¹
      by_cases h0 : K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ = 0
      · have : K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l *
            ((d : ℝ) ^ G)⁻¹ = K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ *
              Real.exp (ε * ((a.len : ℝ) + l + G)) := by ring
        have h2 : K.Cε ^ k * Real.exp ((ε + Real.log Λ) * ((a.len : ℝ) + l + G)) *
            thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ = K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ *
              Real.exp ((ε + Real.log Λ) * ((a.len : ℝ) + l + G)) := by ring
        rw [this, h2, h0]; simp
      · have hpos : 0 < K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ := by
          have h1 : 0 ≤ K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ := by
            have e1 : K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l *
                ((d : ℝ) ^ G)⁻¹ = K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ *
                  Real.exp (ε * ((a.len : ℝ) + l + G)) := by ring
            rw [e1] at hR0
            exact nonneg_of_mul_nonneg_left hR0 (Real.exp_pos _)
          exact lt_of_le_of_ne h1 (Ne.symm h0)
        calc Λ * (K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l *
              ((d : ℝ) ^ G)⁻¹)
            = K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ *
                (Λ * Real.exp (ε * ((a.len : ℝ) + l + G))) := by ring
          _ ≤ K.Cε ^ k * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹ *
                Real.exp ((ε + Real.log Λ) * ((a.len : ℝ) + l + G)) :=
              mul_le_mul_of_nonneg_left hexp hpos.le
          _ = _ := by ring
    r18hom := by
      intro w ρ η nm μ hμ
      refine hH.r18hom w ρ η nm μ ?_
      change μ ∈ (𝓜.foldCoef w ρ η nm).support at hμ
      unfold RDModel2.foldCoef at hμ
      split at hμ
      · exact fold_support_C_mul _ _ hμ
      · exact hμ
      · exact fold_support_C_mul _ _ hμ
    length := hH.length
    fore := by
      intro w nm a ha0
      have ha : 𝓜.base.nIv nm = some a := ha0
      refine ⟨fun hk0 => ?_, fun hk0 => ?_⟩
      · have hk : 𝓜.base.nKind nm = NKind.P := hk0
        change ‖𝓜.foldFore nm‖ ≤ foldW a.start a.len
        simp only [RDModel2.foldFore, ha, hk]
        rw [Complex.norm_real, Real.norm_of_nonneg (foldW_pos _ _).le]
      · have hk : 𝓜.base.nKind nm = NKind.O := hk0
        change ‖𝓜.foldFore nm‖ ≤ foldW a.start a.len ^ 2
        simp only [RDModel2.foldFore, ha, hk]
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (foldW_pos _ _).le]
    envBd := by
      intro w s' m'
      change 0 ≤ foldW s' m' ∧ foldW s' m' ≤ max 1 K.Wmax
      refine ⟨(foldW_pos s' m').le, le_trans ?_ (le_max_left _ _)⟩
      unfold foldW; exact pow_le_one₀ (by norm_num) (by norm_num)
    bslBd := by
      intro w j x
      change ‖foldB j‖ ≤ max 1 K.Bmax
      refine le_trans ?_ (le_max_left _ _)
      unfold foldB
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    locl := by
      intro w w' ρ ρ' η
      obtain ⟨hl1, -, hl3, hl4, hl5⟩ := hH.locl w w' ρ ρ' η
      refine ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
      · intro nm a ha0 hcls hsl hlet
        have ha : 𝓜.base.nIv nm = some a := ha0
        change 𝓜.foldCoef w ρ η nm = 𝓜.foldCoef w' ρ' η nm
        have hnD : ∀ x, 𝓜.base.nKind nm ≠ NKind.D x := fun x hx => by
          have := ((hH.names nm).1 a ha).2.2.1
          rw [hcls] at this
          exact absurd (this.2 ⟨x, hx⟩) (by simp)
        have hf := hl1 hsl nm
        have hc := hl4 nm a ha hcls hsl hlet
        rcases hk : 𝓜.base.nKind nm with _ | _ | x
        · simp only [RDModel2.foldCoef, RDModel2.foldFore, ha, hk, hf, hc]
        · simp only [RDModel2.foldCoef, RDModel2.foldFore, ha, hk, hf, hc]
        · exact absurd hk (hnD x)
      · intro nm a ha0 hcls hlet
        have ha : 𝓜.base.nIv nm = some a := ha0
        change 𝓜.foldCoef w ρ η nm = 𝓜.foldCoef w' ρ' η nm
        obtain ⟨x, hx⟩ := (((hH.names nm).1 a ha).2.2.1).1 hcls
        have hc := hl5 nm a ha hcls hlet
        have hsl : ∀ τ : ℕ, τ < (procTime a : ℕ) → slotChron w τ = slotChron w' τ := by
          intro τ hτ
          unfold slotChron
          by_cases hτt : τ < t
          · rw [dif_pos hτt, dif_pos hτt, (hlet ⟨τ, hτt⟩ hτ).1]
          · rw [dif_neg hτt, dif_neg hτt]
        have hb := hl3 (procTime a : ℕ) hsl x
        simp only [RDModel2.foldCoef, ha, hx, hb, hc]
    pcent := by
      intro nm a ha0 hk0 w ρ η
      have ha : 𝓜.base.nIv nm = some a := ha0
      have hk : 𝓜.base.nKind nm = NKind.P := hk0
      have key := hH.pcent nm a ha hk w ρ η
      have hcoef : ∀ (w' : Word d t) (ρ' : Fin t → Fin m), 𝓜.foldCoef w' ρ' η nm =
          MvPolynomial.C (𝓜.fore w' η nm / 𝓜.foldFore nm) * 𝓜.base.coef w' ρ' η nm := by
        intro w' ρ'
        simp only [RDModel2.foldCoef, ha, hk]
      change ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m, _ • 𝓜.foldCoef w' ρ' η nm = 0
      simp only [hcoef]
      refine fold_sum_smul_C _ _ (fun w' => 𝓜.fore w' η nm / 𝓜.foldFore nm)
        (𝓜.fore w η nm / 𝓜.foldFore nm) (fun w' ρ' hf => ?_) key
      beta_reduce at hf
      split_ifs at hf with hc
      · show 𝓜.fore w' η nm / 𝓜.foldFore nm = 𝓜.fore w η nm / 𝓜.foldFore nm
        rw [((hH.locl w w' ρ ρ' η).1 hc.1 nm)]
      · exact absurd rfl hf
    r19 := by
      intro b₀ hb₀
      change bareE P Qd n T t (fun w _ => Real.exp (1 * ∑ s' ∈ range (t + 1),
          ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) * foldW s' m' ^ 2)) ≤
        3 * (2 * (n : ℝ) + 2) ^ (3 : ℝ) * Real.exp (3 * T)
      rcases lt_or_ge T 0 with hT | hT
      · rw [bareE_eq_zero_of_neg' P Qd n hT t]; positivity
      · have hS := fold_winSum_le t hb₀
        calc bareE P Qd n T t (fun w _ => Real.exp (1 * ∑ s' ∈ range (t + 1),
              ∑ m' ∈ Icc 1 (t + 1), Real.exp (-(b₀ * m')) * foldW s' m' ^ 2))
            ≤ Real.exp 1 := bareE_le_const hd P Qd n T t _ (Real.exp_pos 1).le
                (fun _ _ => (Real.exp_pos _).le)
                (fun _ _ => Real.exp_le_exp.2 (by rw [one_mul]; exact hS))
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
          _ ≤ 3 * (2 * (n : ℝ) + 2) ^ (3 : ℝ) * Real.exp (3 * T) := by
              have h1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) :=
                Real.one_le_rpow (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
                  (by norm_num)
              have h2 : (1 : ℝ) ≤ Real.exp (3 * T) := Real.one_le_exp (by linarith)
              have h3 := one_le_mul_of_one_le_of_one_le h1 h2
              rw [mul_assoc]; linarith
    b26 := by
      change bareE P Qd n T t (fun w _ => Real.exp (1 / ((d : ℝ) + 1) *
          ∑ j ∈ range (t + 1), ∑ x : Fin d, ‖foldB j‖ ^ 2)) ≤
        3 * (2 * (n : ℝ) + 2) ^ (3 : ℝ) * Real.exp (3 * T)
      rcases lt_or_ge T 0 with hT | hT
      · rw [bareE_eq_zero_of_neg' P Qd n hT t]; positivity
      · have hS := fold_bslSum_le d t
        calc bareE P Qd n T t (fun w _ => Real.exp (1 / ((d : ℝ) + 1) *
              ∑ j ∈ range (t + 1), ∑ x : Fin d, ‖foldB j‖ ^ 2))
            ≤ Real.exp 1 := bareE_le_const hd P Qd n T t _ (Real.exp_pos 1).le
                (fun _ _ => (Real.exp_pos _).le) (fun _ _ => Real.exp_le_exp.2 hS)
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
          _ ≤ 3 * (2 * (n : ℝ) + 2) ^ (3 : ℝ) * Real.exp (3 * T) := by
              have h1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) :=
                Real.one_le_rpow (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
                  (by norm_num)
              have h2 : (1 : ℝ) ≤ Real.exp (3 * T) := Real.one_le_exp (by linarith)
              have h3 := one_le_mul_of_one_le_of_one_le h1 h2
              rw [mul_assoc]; linarith
    r10 := hH.r10
    hitsucc := hH.hitsucc
    realSD := by
      intro η Hh h y hy w hw D hD
      obtain ⟨h1, h2⟩ := hH.realSD η Hh h y hy w hw D hD
      exact ⟨h1, h2.trans (congrArg (MvPolynomial.aeval y) (N2.fold_Db 𝓜 ξ w
        (fun j => Hh (depKey P w j)) η h (revHits P H κ c B Qlen r₁ w D)).symm)⟩
    realQ := hH.realQ
    oth := hH.oth
    qdeg := hH.qdeg
    normQ := hH.normQ
    meas := ⟨fun w ρ h hits y => ⟨(hH.meas.1 w ρ h hits y).1, by
        show Measurable (fun η : 𝓜.base.ΦHid => MvPolynomial.aeval y (𝓜.fold.Db ξ w ρ η h hits))
        rw [show (fun η : 𝓜.base.ΦHid => MvPolynomial.aeval y (𝓜.fold.Db ξ w ρ η h hits)) =
            (fun η => MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits)) from
          funext fun η => congrArg _ (N2.fold_Db 𝓜 ξ w ρ η h hits)]
        exact (hH.meas.1 w ρ h hits y).2⟩,
      hH.meas.2.1, hH.meas.2.2.1, hH.meas.2.2.2.1, hH.meas.2.2.2.2.1, hH.meas.2.2.2.2.2.1⟩ }

end CritFPTAS.AH.N2
