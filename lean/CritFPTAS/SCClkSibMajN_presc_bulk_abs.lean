import CritFPTAS.SCAngSSM

/-!
# SIB-MAJ `presc_bulk`, part ABS: angle trees with perturbed activities (sorry-free helper)

Two angle trees (`SCAng.IsAngTree`) of depth `m` whose activities differ by at most `τ` in square
root at every node of depth `< m` have root angles within `C/√(m+1) + m τ`
(`pb_abs_angle`). Proof: the mixed tree `pbMix` (activities of the second tree, depth-`m` values of
the first) is within `m τ` of the first (one step per row: `pb_angF_act_lip` plus `SCAng.rms_le`)
and within `C/√(m+1)` of the second (`SCAng.critSSMGen_agree`). This is the "continuity in `s`"
step of SIBMAJ-design.md §4 PRESC-BULK.

Reused: `SCAng.critSSMGen_agree`, `SCAng.rms_le`, `SCAng.IsAngTree`, `SCAng.angF_le_A0`,
`CriticalCounting.angF`, `CriticalCounting.angF_nonneg`, `CriticalCounting.prod_sech_le_one`;
Mathlib `Convex.norm_image_sub_le_of_norm_deriv_le`, `Real.hasDerivAt_arsinh`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCClkSib.SM.PB

/-- `arsinh` is `1`-Lipschitz. -/
theorem pb_arsinh_lip (a b : ℝ) : |Real.arsinh a - Real.arsinh b| ≤ |a - b| := by
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv Real.arsinh x‖ ≤ 1 := by
    intro x _
    rw [(Real.hasDerivAt_arsinh x).deriv, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arsinh) (C := 1)
    (fun x _ => Real.differentiable_arsinh x) hb convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- Activity change in one angular step: `|F_a(y) - F_{a'}(y)| ≤ |√a - √a'|`. -/
theorem pb_angF_act_lip {k : ℕ} (a a' : ℝ) (y : Fin k → ℝ) :
    |CriticalCounting.angF a y - CriticalCounting.angF a' y| ≤ |Real.sqrt a - Real.sqrt a'| := by
  unfold CriticalCounting.angF
  refine (pb_arsinh_lip _ _).trans ?_
  have hP0 : 0 ≤ ∏ i, (Real.cosh (y i))⁻¹ := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
  have hP1 := CriticalCounting.prod_sech_le_one y
  rw [← sub_mul, abs_mul, abs_of_nonneg hP0]
  exact mul_le_of_le_one_right (abs_nonneg _) hP1

/-- The mixed tree: activities `act`, values `leaf` after `n` more rows. -/
def pbMix {d : ℕ} (act leaf : List (Fin d) → ℝ) : ℕ → List (Fin d) → ℝ
  | 0, γ => leaf γ
  | n + 1, γ => CriticalCounting.angF (act γ) (fun i => pbMix act leaf n (γ ++ [i]))

theorem pbMix_isAngTree {d m : ℕ} {act act' y : List (Fin d) → ℝ}
    (hy : SCAng.IsAngTree d m act y) (h0 : ∀ γ : List (Fin d), γ.length < m → 0 ≤ act' γ)
    (h1 : ∀ γ : List (Fin d), γ.length < m → act' γ ≤ lamc d) :
    SCAng.IsAngTree d m act' (fun γ => pbMix act' y (m - γ.length) γ) where
  act_nonneg := h0
  act_le := h1
  recur γ hγ := by
    have e : m - γ.length = (m - (γ.length + 1)) + 1 := by omega
    show pbMix act' y (m - γ.length) γ = _
    rw [e]
    simp only [pbMix, List.length_append, List.length_singleton]
  leaf_nonneg γ hγ := by
    show 0 ≤ pbMix act' y (m - γ.length) γ
    rw [hγ, Nat.sub_self]; exact hy.leaf_nonneg γ hγ
  leaf_le γ hγ := by
    show pbMix act' y (m - γ.length) γ ≤ _
    rw [hγ, Nat.sub_self]; exact hy.leaf_le γ hγ

/-- The mixed tree is within `n τ` of the first tree after `n` rows. -/
theorem pbMix_close {d m : ℕ} (hd : 2 ≤ d) {act act' y : List (Fin d) → ℝ} {τ : ℝ}
    (hy : SCAng.IsAngTree d m act y) (h0 : ∀ γ : List (Fin d), γ.length < m → 0 ≤ act' γ)
    (h1 : ∀ γ : List (Fin d), γ.length < m → act' γ ≤ lamc d)
    (hτ : ∀ γ : List (Fin d), γ.length < m → |Real.sqrt (act γ) - Real.sqrt (act' γ)| ≤ τ)
    (hτ0 : 0 ≤ τ) :
    ∀ n : ℕ, ∀ γ : List (Fin d), γ.length + n = m → |y γ - pbMix act' y n γ| ≤ n * τ := by
  intro n
  induction n with
  | zero => intro γ _; simp [pbMix]
  | succ n ih =>
    intro γ hγ
    have hlt : γ.length < m := by omega
    rw [hy.recur γ hlt]
    simp only [pbMix]
    set Y : Fin d → ℝ := fun i => y (γ ++ [i])
    set Y' : Fin d → ℝ := fun i => pbMix act' y n (γ ++ [i])
    have hc : ∀ i, |Y i - Y' i| ≤ n * τ := fun i => ih _ (by simp; omega)
    have hA := pb_angF_act_lip (act γ) (act' γ) Y
    have hB : |CriticalCounting.angF (act' γ) Y - CriticalCounting.angF (act' γ) Y'| ≤ n * τ := by
      have hr := SCAng.rms_le hd (h0 γ hlt) (h1 γ hlt) Y Y'
      have hsum : (∑ i, (Y i - Y' i) ^ 2) / d ≤ (n * τ) ^ 2 := by
        have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        rw [div_le_iff₀ hdpos]
        calc ∑ i, (Y i - Y' i) ^ 2 ≤ ∑ _i : Fin d, (n * τ) ^ 2 := sum_le_sum fun i _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
          _ = (n * τ) ^ 2 * d := by simp [mul_comm]
      have hnt : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ0
      have := hr.trans hsum
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnt]
      exact Real.sqrt_le_sqrt this
    calc |CriticalCounting.angF (act γ) Y - CriticalCounting.angF (act' γ) Y'|
        ≤ |CriticalCounting.angF (act γ) Y - CriticalCounting.angF (act' γ) Y| +
          |CriticalCounting.angF (act' γ) Y - CriticalCounting.angF (act' γ) Y'| :=
          abs_sub_le _ _ _
      _ ≤ τ + n * τ := add_le_add (hA.trans (hτ γ hlt)) hB
      _ = ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring

/-- **ABS.** Two angle trees of depth `m` with activities within `τ` in square root through depth
`m` have root angles within `C/√(m+1) + m τ`. -/
theorem pb_abs_angle {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (act act' y y' : List (Fin d) → ℝ) (τ : ℝ), 0 ≤ τ →
      SCAng.IsAngTree d m act y → SCAng.IsAngTree d m act' y' →
      (∀ γ : List (Fin d), γ.length < m → |Real.sqrt (act γ) - Real.sqrt (act' γ)| ≤ τ) →
      |y [] - y' []| ≤ C / Real.sqrt (m + 1) + m * τ := by
  obtain ⟨C, hC, hag⟩ := SCAng.critSSMGen_agree hd
  refine ⟨C, hC, fun m act act' y y' τ hτ0 hy hy' hτ => ?_⟩
  have h0 := hy'.act_nonneg
  have h1 := hy'.act_le
  have hmix := pbMix_isAngTree hy h0 h1
  have hc := pbMix_close hd hy h0 h1 hτ hτ0 m [] (by simp)
  have ha := hag m act' _ _ hmix hy'
  simp only [List.length_nil, Nat.sub_zero] at ha
  calc |y [] - y' []| ≤ |y [] - pbMix act' y m []| + |pbMix act' y m [] - y' []| :=
        abs_sub_le _ _ _
    _ ≤ m * τ + C / Real.sqrt (m + 1) := add_le_add hc ha
    _ = C / Real.sqrt (m + 1) + m * τ := add_comm _ _

end CritFPTAS.SCClkSib.SM.PB
