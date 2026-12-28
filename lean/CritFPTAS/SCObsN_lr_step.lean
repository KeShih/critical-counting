import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCClockEst

/-!
# SC-OBS node `lr_step` (prover `scobs-lr_step`)

One step of the discrete optimized likelihood ratio (observations.md §3, jump and drift;
report `SCOBS-design.md` §4.4 item 7). The proof assumes the five sub-nodes
`lr_conj`, `lr_taylor`, `lr_foc`, `lr_jump`, `lr_means` (explicit hypotheses
`H_<name> : <Name>Stmt`, statements in `SCObsDefsPlan.lean`); `lr_taylor` is carried for the
frozen signature but not used (it enters through `lr_jump`).

Constants: `A = 80`, `Cs = 20 + 80 C₁`, `θ₀ = min(h₀/(2(1+80Q̄)), τ³, 1/(320 C₁ Q̄ + 1),
1/(10(12+160Q̄)C₁ + 1))` with `τ = 1/(1 + 12 C₁ h₀^{2/3})`; `C'` (`lr_step_C`) and `ε₀` from the
data (`|V|`, `Σ w`, `q̄`) and `θ`.

Proof (one state `(S, k)` with `S = annSet r`):
1. maximizer `h` at `(S, k)` with `h_i = φ'_{i,k}(x_i)` (`lr_foc`);
2. roots `y_i` of `φ'_{i,k+1}(y) = h_i` (`lr_conj` (1)); `|y−x|³ ≤ 4c|x|`,
   `(y²+B')(y−x)² ≤ 4c²` with `c = 80 ε q_i(t_k)` (`lr_step_cube_cmp`);
3. for every outcome `N`, `lr_jump` at `(S ∪ N, k+1)` and the quartic bound `lr_conj` (6);
4. gain `φ^*_{k+1}(h) − φ^*_k(h) ≥ ½θw c x²` (`lr_conj` (2),(3));
5. `lr_means`: martingale (4), `N = ∅` (1), `N = {z}` (2),(3), `|N| ≥ 2` (5);
6. `O4Bounds` (i),(iii),(iv) at `T = availU H S`, `t = t_k`; `e^Q − 1 ≤ 2Q` for `Q ∈ [0,1]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-! ### Real-variable helpers -/

theorem lr_step_sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem lr_step_pow4_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 := lr_step_sq_add_le a b
  have h0 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have h2 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
  have h3 : ((a + b) ^ 2) ^ 2 ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

theorem lr_step_sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem lr_step_pow4_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 4 ≤ b ^ 4 := by
  have : a ^ 4 = |a| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) h 4

/-- `e^E − 1 ≤ 2Q` for `E ≤ Q ∈ [0,1]` (`Real.abs_exp_sub_one_le`). -/
theorem lr_step_exp_sub_one_le {E Q : ℝ} (hEQ : E ≤ Q) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    Real.exp E - 1 ≤ 2 * Q := by
  have h1 : Real.exp E ≤ Real.exp Q := Real.exp_le_exp.mpr hEQ
  have h2 := Real.abs_exp_sub_one_le (x := Q) (by rw [abs_of_nonneg hQ0]; exact hQ1)
  rw [abs_of_nonneg hQ0] at h2
  have h3 := le_abs_self (Real.exp Q - 1)
  linarith

/-- **Comparison of the two roots** (report §4.4 item 6): if `x³ + (B'+c)x = y³ + B'y` with
`B', c ≥ 0` and `|x| ≤ 1`, then `|y−x|³ ≤ 4c|x|`, `(y²+B')(y−x)² ≤ 4c²`, and
`y² , |y| ≤ 1 + B' + c`. -/
theorem lr_step_cube_cmp {x y B1 c : ℝ} (hB1 : 0 ≤ B1) (hc : 0 ≤ c) (hx : |x| ≤ 1)
    (hxy : x ^ 3 + (B1 + c) * x = y ^ 3 + B1 * y) :
    |y - x| ^ 3 ≤ 4 * c * |x| ∧ (y ^ 2 + B1) * (y - x) ^ 2 ≤ 4 * c ^ 2 ∧
      y ^ 2 ≤ 1 + (B1 + c) ∧ |y| ≤ 1 + (B1 + c) := by
  have hkey : (y - x) * (y ^ 2 + x * y + x ^ 2 + B1) = c * x := by
    linear_combination (-1 : ℝ) * hxy
  have hP0 : 0 ≤ y ^ 2 + x * y + x ^ 2 + B1 := by nlinarith [sq_nonneg (x + y)]
  have hP4 : (y - x) ^ 2 ≤ 4 * (y ^ 2 + x * y + x ^ 2 + B1) := by nlinarith [sq_nonneg (x + y)]
  have habs : |y - x| * (y ^ 2 + x * y + x ^ 2 + B1) = c * |x| := by
    rw [← abs_of_nonneg hP0, ← abs_mul, hkey, abs_mul, abs_of_nonneg hc]
  refine ⟨?_, ?_, ?_⟩
  · -- `|δ|³ = |δ| δ² ≤ |δ| · 4P = 4c|x|`
    have h1 : |y - x| ^ 3 = |y - x| * (y - x) ^ 2 := by
      rw [← sq_abs (y - x)]; ring
    rw [h1]
    calc |y - x| * (y - x) ^ 2 ≤ |y - x| * (4 * (y ^ 2 + x * y + x ^ 2 + B1)) :=
          mul_le_mul_of_nonneg_left hP4 (abs_nonneg _)
      _ = 4 * (|y - x| * (y ^ 2 + x * y + x ^ 2 + B1)) := by ring
      _ = 4 * c * |x| := by rw [habs]; ring
  · -- `(y²+B')δ² P² = (y²+B') c² x² ≤ 4 c² P²`
    set P := y ^ 2 + x * y + x ^ 2 + B1 with hPdef
    rcases hP0.lt_or_eq with hPpos | hPz
    · have hx2 : x ^ 2 ≤ 2 * P := by rw [hPdef]; nlinarith [sq_nonneg (x + y)]
      have hy2 : y ^ 2 + B1 ≤ 2 * P := by rw [hPdef]; nlinarith [sq_nonneg (x + y)]
      have hprod : x ^ 2 * (y ^ 2 + B1) ≤ 4 * P ^ 2 := by
        have := mul_le_mul hx2 hy2 (by positivity) (by positivity)
        nlinarith
      have hmul : ((y ^ 2 + B1) * (y - x) ^ 2) * P ^ 2 ≤ (4 * c ^ 2) * P ^ 2 := by
        have e : ((y ^ 2 + B1) * (y - x) ^ 2) * P ^ 2 = (y ^ 2 + B1) * ((y - x) * P) ^ 2 := by ring
        rw [e, hkey]
        have : (y ^ 2 + B1) * (c * x) ^ 2 = c ^ 2 * (x ^ 2 * (y ^ 2 + B1)) := by ring
        rw [this]
        have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
        nlinarith [mul_le_mul_of_nonneg_left hprod hc2]
      exact le_of_mul_le_mul_right hmul (by positivity)
    · have hxy0 : x = 0 ∧ y = 0 := by
        have h' : y ^ 2 + x * y + x ^ 2 + B1 = 0 := by rw [← hPdef]; exact hPz.symm
        have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
        have hy0 : y ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
        exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx0,
          pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy0⟩
      rw [hxy0.1, hxy0.2]
      nlinarith [sq_nonneg c]
  · -- `|y|³ ≤ |y³ + B'y| = |x³ + (B'+c)x| ≤ 1 + B' + c`
    have hy3 : |y| ^ 3 ≤ 1 + (B1 + c) := by
      have e1 : |y ^ 3 + B1 * y| = |y| * (y ^ 2 + B1) := by
        rw [show y ^ 3 + B1 * y = y * (y ^ 2 + B1) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ y ^ 2 + B1)]
      have e2 : |y| ^ 3 ≤ |y ^ 3 + B1 * y| := by
        rw [e1, show |y| ^ 3 = |y| * |y| ^ 2 by ring, sq_abs]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have e3 : |x ^ 3 + (B1 + c) * x| ≤ 1 + (B1 + c) := by
        calc |x ^ 3 + (B1 + c) * x| ≤ |x ^ 3| + |(B1 + c) * x| := abs_add_le _ _
          _ = |x| ^ 3 + (B1 + c) * |x| := by
              rw [abs_pow, abs_mul, abs_of_nonneg (by linarith : 0 ≤ B1 + c)]
          _ ≤ 1 + (B1 + c) * 1 := by
              have : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
              nlinarith [abs_nonneg x]
          _ = 1 + (B1 + c) := by ring
      rw [← hxy] at e2
      linarith
    have hBc : 0 ≤ B1 + c := by linarith
    rcases le_or_gt |y| 1 with hy1 | hy1
    · refine ⟨?_, by linarith⟩
      rw [← sq_abs]
      nlinarith [abs_nonneg y]
    · have hy0 : 0 ≤ |y| := abs_nonneg y
      have hy2 : 1 ≤ |y| ^ 2 := by nlinarith
      have hyy : |y| ≤ |y| ^ 3 := by
        calc |y| = |y| * 1 := by ring
          _ ≤ |y| * |y| ^ 2 := mul_le_mul_of_nonneg_left hy2 hy0
          _ = |y| ^ 3 := by ring
      have hyy2 : |y| ^ 2 ≤ |y| ^ 3 := by
        calc |y| ^ 2 = |y| ^ 2 * 1 := by ring
          _ ≤ |y| ^ 2 * |y| := mul_le_mul_of_nonneg_left hy1.le (by positivity)
          _ = |y| ^ 3 := by ring
      refine ⟨?_, by linarith⟩
      rw [← sq_abs]; linarith

/-! ### Bounds on the quartic jump terms -/

/-- `N = {z}`: `a = u + ρ` with `|ρ| ≤ c_ρ s`, `|y−x| ≤ c_q s`. -/
theorem lr_step_Fz {x y u ρ B1 s cq cY cρ : ℝ} (hu : |u| ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : |y - x| ≤ cq * s) (hρ : |ρ| ≤ cρ * s) (hY : y ^ 2 + B1 ≤ cY) (hB1 : 0 ≤ B1) :
    (y ^ 2 + B1) * (u + ρ) ^ 2 + (u + ρ) ^ 4 ≤
      2 * (2 * x ^ 2 + B1) * u ^ 2 + 8 * u ^ 4 + (4 * cq ^ 2 + 2 * cY * cρ ^ 2 + 8 * cρ ^ 4) * s ^ 2 := by
  have hρ2 := lr_step_sq_le_of_abs_le hρ
  have hρ4 := lr_step_pow4_le_of_abs_le hρ
  have hδ2 := lr_step_sq_le_of_abs_le hδ
  have hu2 : u ^ 2 ≤ 1 := by
    have := lr_step_sq_le_of_abs_le hu; simpa using this
  have hy2 : y ^ 2 ≤ 2 * x ^ 2 + 2 * (y - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - y)]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs42 : s ^ 4 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have hYnn : 0 ≤ y ^ 2 + B1 := by positivity
  have hcY : 0 ≤ cY := le_trans hYnn hY
  have e1 := lr_step_sq_add_le u ρ
  have e2 := lr_step_pow4_add_le u ρ
  have hu2nn : 0 ≤ u ^ 2 := sq_nonneg u
  have a1 : (y ^ 2 + B1) * u ^ 2 ≤ (2 * x ^ 2 + 2 * (cq * s) ^ 2 + B1) * u ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hu2nn
  have a2 : (y ^ 2 + B1) * ρ ^ 2 ≤ cY * (cρ * s) ^ 2 :=
    mul_le_mul hY hρ2 (sq_nonneg _) hcY
  have a3 : (cq * s) ^ 2 * u ^ 2 ≤ (cq * s) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hu2
  have a4 : cρ ^ 4 * s ^ 4 ≤ cρ ^ 4 * s ^ 2 := mul_le_mul_of_nonneg_left hs42 (by positivity)
  have a5 : (y ^ 2 + B1) * (u + ρ) ^ 2 ≤ (y ^ 2 + B1) * (2 * u ^ 2 + 2 * ρ ^ 2) :=
    mul_le_mul_of_nonneg_left e1 hYnn
  calc (y ^ 2 + B1) * (u + ρ) ^ 2 + (u + ρ) ^ 4
      ≤ (y ^ 2 + B1) * (2 * u ^ 2 + 2 * ρ ^ 2) + (8 * u ^ 4 + 8 * ρ ^ 4) := add_le_add a5 e2
    _ = 2 * ((y ^ 2 + B1) * u ^ 2) + 2 * ((y ^ 2 + B1) * ρ ^ 2) + 8 * u ^ 4 + 8 * ρ ^ 4 := by ring
    _ ≤ 2 * ((2 * x ^ 2 + 2 * (cq * s) ^ 2 + B1) * u ^ 2) + 2 * (cY * (cρ * s) ^ 2) +
          8 * u ^ 4 + 8 * (cρ * s) ^ 4 := by linarith
    _ = 2 * (2 * x ^ 2 + B1) * u ^ 2 + 8 * u ^ 4 + 4 * ((cq * s) ^ 2 * u ^ 2) +
          2 * cY * cρ ^ 2 * s ^ 2 + 8 * (cρ ^ 4 * s ^ 4) := by ring
    _ ≤ 2 * (2 * x ^ 2 + B1) * u ^ 2 + 8 * u ^ 4 + 4 * (cq * s) ^ 2 +
          2 * cY * cρ ^ 2 * s ^ 2 + 8 * (cρ ^ 4 * s ^ 2) := by linarith
    _ = _ := by ring

/-- `N = ∅`: `a = e − δ` with `|e| ≤ ν`, `(y²+B')δ² ≤ D₂`, `|a| ≤ c_ρ s`. -/
theorem lr_step_F0 {y δ e B1 s cY cρ D2 ν : ℝ} (he : |e| ≤ ν) (hD2 : (y ^ 2 + B1) * δ ^ 2 ≤ D2)
    (hY : y ^ 2 + B1 ≤ cY) (hYnn : 0 ≤ y ^ 2 + B1) (ha : |e - δ| ≤ cρ * s) :
    (y ^ 2 + B1) * (e - δ) ^ 2 + (e - δ) ^ 4 ≤ 2 * cY * ν ^ 2 + 2 * D2 + cρ ^ 4 * s ^ 4 := by
  have e1 : (e - δ) ^ 2 ≤ 2 * e ^ 2 + 2 * δ ^ 2 := by
    have := lr_step_sq_add_le e (-δ); simpa [sub_eq_add_neg] using this
  have he2 := lr_step_sq_le_of_abs_le he
  have ha4 := lr_step_pow4_le_of_abs_le ha
  have hcY : 0 ≤ cY := le_trans hYnn hY
  have a1 : (y ^ 2 + B1) * (e - δ) ^ 2 ≤ (y ^ 2 + B1) * (2 * e ^ 2 + 2 * δ ^ 2) :=
    mul_le_mul_of_nonneg_left e1 hYnn
  have a2 : (y ^ 2 + B1) * e ^ 2 ≤ cY * ν ^ 2 := mul_le_mul hY he2 (sq_nonneg _) hcY
  have a3 : (cρ * s) ^ 4 = cρ ^ 4 * s ^ 4 := by ring
  nlinarith

/-- Any `N`: `|a| ≤ c_a`. -/
theorem lr_step_Fgen {y a B1 cY ca : ℝ} (ha : |a| ≤ ca) (hY : y ^ 2 + B1 ≤ cY)
    (hYnn : 0 ≤ y ^ 2 + B1) :
    (y ^ 2 + B1) * a ^ 2 + a ^ 4 ≤ cY * ca ^ 2 + ca ^ 4 := by
  have h2 := lr_step_sq_le_of_abs_le ha
  have h4 := lr_step_pow4_le_of_abs_le ha
  have hcY : 0 ≤ cY := le_trans hYnn hY
  have := mul_le_mul hY h2 (sq_nonneg _) hcY
  linarith

/-! ### Splitting the outcome sum and combining the bounds -/

/-- `Σ_{N ⊆ D} f N = f ∅ + Σ_{z ∈ D} f {z} + Σ_{|N| ≥ 2} f N`. -/
theorem lr_step_powerset_split {V : Type} [DecidableEq V] (D : Finset V) (f : Finset V → ℝ) :
    ∑ N ∈ D.powerset, f N = f ∅ + ∑ z ∈ D, f {z} +
      ∑ N ∈ D.powerset, (if 2 ≤ N.card then f N else 0) := by
  have h : ∀ N ∈ D.powerset, f N = ((if N.card = 0 then f N else 0) +
      (if N.card = 1 then f N else 0)) + (if 2 ≤ N.card then f N else 0) := by
    intro N _
    by_cases h0 : N.card = 0
    · simp [h0]
    · by_cases h1 : N.card = 1
      · simp [h1]
      · have h2 : 2 ≤ N.card := by omega
        simp [h0, h1, h2]
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib]
  congr 2
  · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_zero, sum_singleton]
  · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
    rfl

/-- **Combination** (report §4.4 item 7): with `T_N ≥ 0`, `Σ_N T_N = T₀` and the three kinds of
bounds on `T_N (e^{E_N} − 1)`, `Σ_N T_N e^{E_N} ≤ T₀ exp(Q₀ + Σ_z Q_z + e^{Q_max} R₂)`. -/
theorem lr_step_combine {V : Type} [DecidableEq V] (D : Finset V) (T E : Finset V → ℝ)
    (T₀ Q0 Qmax R2 : ℝ) (Qz : V → ℝ) (hT : ∀ N, 0 ≤ T N)
    (hsum : ∑ N ∈ D.powerset, T N = T₀)
    (h0 : T ∅ * (Real.exp (E ∅) - 1) ≤ Q0 * T₀)
    (h1 : ∀ z ∈ D, T {z} * (Real.exp (E {z}) - 1) ≤ Qz z * T₀)
    (h2 : ∀ N, E N ≤ Qmax)
    (h3 : ∑ N ∈ D.powerset, (if 2 ≤ N.card then T N else 0) ≤ R2 * T₀) (hT₀ : 0 ≤ T₀) :
    ∑ N ∈ D.powerset, T N * Real.exp (E N) ≤
      T₀ * Real.exp (Q0 + ∑ z ∈ D, Qz z + Real.exp Qmax * R2) := by
  have hsplit := lr_step_powerset_split D (fun N => T N * (Real.exp (E N) - 1))
  have e1 : ∑ N ∈ D.powerset, T N * Real.exp (E N) =
      T₀ + ∑ N ∈ D.powerset, T N * (Real.exp (E N) - 1) := by
    rw [← hsum, ← sum_add_distrib]; exact sum_congr rfl fun N _ => by ring
  have hz : ∑ z ∈ D, T {z} * (Real.exp (E {z}) - 1) ≤ (∑ z ∈ D, Qz z) * T₀ := by
    rw [sum_mul]; exact sum_le_sum h1
  have h2' : ∑ N ∈ D.powerset, (if 2 ≤ N.card then T N * (Real.exp (E N) - 1) else 0) ≤
      Real.exp Qmax * (R2 * T₀) := by
    calc ∑ N ∈ D.powerset, (if 2 ≤ N.card then T N * (Real.exp (E N) - 1) else 0)
        ≤ ∑ N ∈ D.powerset, Real.exp Qmax * (if 2 ≤ N.card then T N else 0) := by
          refine sum_le_sum fun N _ => ?_
          split_ifs
          · have h4 := Real.exp_le_exp.mpr (h2 N)
            have h5 := hT N
            nlinarith
          · simp
      _ = Real.exp Qmax * ∑ N ∈ D.powerset, (if 2 ≤ N.card then T N else 0) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  rw [e1, hsplit]
  have hX := Real.add_one_le_exp (Q0 + ∑ z ∈ D, Qz z + Real.exp Qmax * R2)
  have hX' := mul_le_mul_of_nonneg_left hX hT₀
  nlinarith

/-! ### Hard-core and tilt helpers -/

/-- Occupancies lie in `[0,1]` (pattern of `N.lr_terminal`). -/
theorem lr_step_hcOcc_mem {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (i : V) :
    0 ≤ hcOcc H b T i ∧ hcOcc H b T i ≤ 1 := by
  unfold hcOcc hcE
  have hZ := Zw_pos (G := H) hb T
  have hn0 : 0 ≤ ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J :=
    sum_nonneg fun J _ => mul_nonneg (prod_nonneg fun v _ => hb v)
      (by unfold SCClock.occ; split_ifs <;> norm_num)
  have hn1 : ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * SCClock.occ i J ≤ Zw H b T := by
    unfold Zw
    refine sum_le_sum fun J _ => ?_
    have h0 := prod_nonneg (s := J) fun v _ => hb v
    unfold SCClock.occ; split_ifs <;> nlinarith
  exact ⟨div_nonneg hn0 hZ.le, (div_le_one hZ).mpr hn1⟩

theorem lr_step_actObs_nonneg {V : Type} [DecidableEq V] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (D : Finset V) (t : ℝ) (h : V → ℝ) : ∀ v, 0 ≤ actObs lam D t h v :=
  fun v => mul_nonneg (hlam v) (Real.exp_pos _).le

/-- `|u_i^z| ≤ 1`. -/
theorem lr_step_inflObs_abs_le {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z i : V) :
    |inflObs H b T z i| ≤ 1 := by
  unfold inflObs
  have h2 := lr_step_hcOcc_mem H hb T i
  have h1 := lr_step_hcOcc_mem H hb (delN H T z) i
  split_ifs with hz hiz
  · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  · rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp

/-- `|x_i| ≤ 1` for the tilted posterior mean of `σ_i − p_i`, `p_i ∈ [0,1]`. -/
theorem lr_step_tiltMean_abs_le {V : Type} [Fintype V] [DecidableEq V] {M : ClockData V}
    (hM : M.Valid) {p : V → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (h : V → ℝ) (A : Finset V)
    (k : ℕ) (i : V) : |tiltMean M p h A k i| ≤ 1 := by
  unfold tiltMean tiltMom ClockData.postE
  have hden : 0 ≤ ∑ I ∈ indepSets M.G M.S,
      M.postLaw A k I * Real.exp (∑ j, h j * (SCClock.occ j I - p j)) :=
    sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM A k I) (Real.exp_pos _).le
  have hnum : |∑ I ∈ indepSets M.G M.S, M.postLaw A k I *
      ((SCClock.occ i I - p i) * Real.exp (∑ j, h j * (SCClock.occ j I - p j)))| ≤
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I *
        Real.exp (∑ j, h j * (SCClock.occ j I - p j)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
    have hL := ClockData.postLaw_nonneg hM A k I
    have hE := Real.exp_pos (∑ j, h j * (SCClock.occ j I - p j))
    have ho : |SCClock.occ i I - p i| ≤ 1 := by
      have := hp i
      unfold SCClock.occ; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_pos hE]
    have := mul_le_mul_of_nonneg_right ho hE.le
    have := mul_le_mul_of_nonneg_left this hL
    linarith
  rw [abs_div, abs_of_nonneg hden]
  exact div_le_one_of_le₀ hnum hden

/-! ### Consequences of `lr_conj` -/

/-- **Gain** (report §4.4 item 6, from `lr_conj` (2),(3)): at `h = φ'_{B'+c}(x)`,
`φ^*_{B'}(h) − φ^*_{B'+c}(h) ≥ ½θw c x²`. -/
theorem lr_step_gain (H_lr_conj : LrConjStmt) {θ wi B1 c x : ℝ} (hθ : 0 < θ) (hwi : 0 < wi)
    (hB1 : 0 ≤ B1) (hc : 0 ≤ c) :
    phiStarO θ wi (B1 + c) (θ * wi * (x ^ 3 + (B1 + c) * x)) + θ * wi * c * x ^ 2 / 2 ≤
      phiStarO θ wi B1 (θ * wi * (x ^ 3 + (B1 + c) * x)) := by
  obtain ⟨-, h2, -, -⟩ := H_lr_conj θ wi B1 hθ hwi hB1
  obtain ⟨-, -, h3, -⟩ := H_lr_conj θ wi (B1 + c) hθ hwi (by linarith)
  have e3 := h3 x
  have e2 := h2 (θ * wi * (x ^ 3 + (B1 + c) * x)) x
  have ephi : phiO θ wi (B1 + c) x = phiO θ wi B1 x + θ * wi * c * x ^ 2 / 2 := by
    unfold phiO; ring
  rw [e3]
  have : x * (θ * wi * (x ^ 3 + (B1 + c) * x)) = θ * wi * (x ^ 3 + (B1 + c) * x) * x := by ring
  linarith

/-- **Quartic expansion** (`lr_conj` (6), halved). -/
theorem lr_step_quartic (H_lr_conj : LrConjStmt) {θ wi B y a : ℝ} (hθ : 0 < θ) (hwi : 0 < wi)
    (hB : 0 ≤ B) :
    (phiO θ wi B (y + 2 * a) - phiO θ wi B y - 2 * a * (θ * wi * (y ^ 3 + B * y))) / 2 ≤
      5 * θ * wi * ((y ^ 2 + B) * a ^ 2 + a ^ 4) := by
  obtain ⟨-, -, -, -, -, h6⟩ := H_lr_conj θ wi B hθ hwi hB
  have := h6 y a
  linarith

/-! ### The exponent arithmetic (the `x²` terms cancel against the gain, `A = 80`) -/

theorem lr_step_exponent {V : Type} (P D : Finset V) (w x B1 Jv qv pz : V → ℝ)
    (u : V → V → ℝ) (ε θ C₁ K1 s n W : ℝ) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hC₁ : 0 ≤ C₁)
    (hK1 : 0 ≤ K1) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ qv i) (hB1 : ∀ i, 0 ≤ B1 i)
    (hJ : ∀ i, 0 ≤ Jv i) (hpz : ∀ z, 0 ≤ pz z) (hpzs : ∑ z ∈ D, pz z ≤ n)
    (hW : ∑ i ∈ P, w i ≤ W)
    (hiv : ∀ i, ∑ z ∈ D, pz z * u z i ^ 2 ≤ qv i)
    (hiii : ∀ z ∈ D, ∀ i, u z i ^ 2 ≤ C₁ * Jv i) :
    ∑ z ∈ D, 2 * ε * pz z * (∑ i ∈ P, 5 * θ * w i *
        (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4 + K1 * s ^ 2)) -
      ∑ i ∈ P, θ * w i * (80 * (ε * qv i)) * x i ^ 2 / 2 ≤
    ε * θ * (20 + 80 * C₁) * ∑ i ∈ P, w i * qv i * (B1 i + Jv i) +
      10 * ε * θ * K1 * s ^ 2 * n * W := by
  set Wp := ∑ i ∈ P, w i with hWp
  have hWp0 : 0 ≤ Wp := sum_nonneg fun i _ => hw i
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  -- split off the `K1 s²` part
  have hsplit : ∀ z ∈ D, 2 * ε * pz z * (∑ i ∈ P, 5 * θ * w i *
        (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4 + K1 * s ^ 2)) =
      ∑ i ∈ P, 2 * ε * pz z * (5 * θ * w i *
        (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4)) +
      10 * ε * θ * K1 * s ^ 2 * Wp * pz z := by
    intro z _
    have e : 10 * ε * θ * K1 * s ^ 2 * Wp * pz z =
        ∑ i ∈ P, 10 * ε * θ * K1 * s ^ 2 * pz z * w i := by
      rw [hWp, ← mul_sum]; ring
    rw [e, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_comm, ← mul_sum]
  -- the main part, per coordinate
  have hmain : ∀ i ∈ P, ∑ z ∈ D, 2 * ε * pz z * (5 * θ * w i *
        (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4)) ≤
      10 * ε * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * qv i + 8 * (C₁ * Jv i * qv i)) := by
    intro i _
    have e : ∑ z ∈ D, 2 * ε * pz z * (5 * θ * w i *
        (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4)) =
        10 * ε * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * ∑ z ∈ D, pz z * u z i ^ 2 +
          8 * ∑ z ∈ D, pz z * u z i ^ 4) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun z _ => by ring
    have h4 : ∑ z ∈ D, pz z * u z i ^ 4 ≤ C₁ * Jv i * qv i := by
      calc ∑ z ∈ D, pz z * u z i ^ 4 ≤ ∑ z ∈ D, C₁ * Jv i * (pz z * u z i ^ 2) := by
            refine sum_le_sum fun z hz => ?_
            have := hiii z hz i
            have hp := hpz z
            have hu2 := sq_nonneg (u z i)
            have : u z i ^ 4 = u z i ^ 2 * u z i ^ 2 := by ring
            rw [this]
            nlinarith [mul_le_mul_of_nonneg_left (hiii z hz i) (mul_nonneg hp hu2)]
        _ = C₁ * Jv i * ∑ z ∈ D, pz z * u z i ^ 2 := by rw [mul_sum]
        _ ≤ C₁ * Jv i * qv i := mul_le_mul_of_nonneg_left (hiv i) (mul_nonneg hC₁ (hJ i))
    rw [e]
    have hc1 : 0 ≤ 10 * ε * θ * w i := by have := hw i; positivity
    have hc2 : 0 ≤ 2 * (2 * x i ^ 2 + B1 i) := by have := hB1 i; positivity
    have := mul_le_mul_of_nonneg_left (hiv i) hc2
    apply mul_le_mul_of_nonneg_left _ hc1
    linarith
  have hfin : ∀ i ∈ P, 10 * ε * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * qv i +
        8 * (C₁ * Jv i * qv i)) - θ * w i * (80 * (ε * qv i)) * x i ^ 2 / 2 ≤
      ε * θ * (20 + 80 * C₁) * (w i * qv i * (B1 i + Jv i)) := by
    intro i _
    have h0 : 0 ≤ ε * θ * (w i * qv i) := by
      have := hw i; have := hq i; positivity
    have h1 : 0 ≤ 20 * Jv i + 80 * C₁ * B1 i := by
      have := hJ i; have := hB1 i; positivity
    nlinarith [mul_nonneg h0 h1]
  have hrest : 10 * ε * θ * K1 * s ^ 2 * Wp * ∑ z ∈ D, pz z ≤ 10 * ε * θ * K1 * s ^ 2 * n * W := by
    have hpz0 : 0 ≤ ∑ z ∈ D, pz z := sum_nonneg fun z _ => hpz z
    have hc : 0 ≤ 10 * ε * θ * K1 * s ^ 2 := by positivity
    have := mul_le_mul hW hpzs hpz0 (le_trans hWp0 hW)
    calc 10 * ε * θ * K1 * s ^ 2 * Wp * ∑ z ∈ D, pz z =
          10 * ε * θ * K1 * s ^ 2 * (Wp * ∑ z ∈ D, pz z) := by ring
      _ ≤ 10 * ε * θ * K1 * s ^ 2 * (W * n) := mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  have hA := sum_le_sum hmain
  have hB := sum_le_sum hfin
  rw [sum_sub_distrib, ← mul_sum] at hB
  linarith

/-! ### Data constants of the remainder (fixed definitions; `A = 80`) -/

/-- Bound for `y_i² + B_i(k+1)`. -/
def lr_step_cY (Qb : ℝ) : ℝ := 1 + 160 * Qb
/-- `|y_i − x_i| ≤ c_q ε^{1/3}`. -/
def lr_step_cq (qbar : ℝ) : ℝ := 1 + 320 * |qbar|
/-- Remainder of the jump of the tilted mean: `|ρ| ≤ c_ρ ε^{1/3}`. -/
def lr_step_cr (n qbar : ℝ) : ℝ := 2 * n + lr_step_cq qbar
/-- The quartic term at `N = ∅` is at most `K₀ ε^{4/3}` per unit weight. -/
def lr_step_K0 (n Qb qbar : ℝ) : ℝ :=
  8 * lr_step_cY Qb * n ^ 2 + 51200 * qbar ^ 2 + lr_step_cr n qbar ^ 4
/-- The non-main part of the quartic term at `N = {z}` is at most `K₁ ε^{2/3}` per unit weight. -/
def lr_step_K1 (n Qb qbar : ℝ) : ℝ :=
  4 * lr_step_cq qbar ^ 2 + 2 * lr_step_cY Qb * lr_step_cr n qbar ^ 2 + 8 * lr_step_cr n qbar ^ 4
/-- A uniform bound on the jump exponent. -/
def lr_step_Qmax (θ W Qb : ℝ) : ℝ :=
  5 * θ * W * (lr_step_cY Qb * (2 + 80 * Qb) ^ 2 + (2 + 80 * Qb) ^ 4)
/-- The remainder constant `C'` of `lr_step` (depends on `θ, h₀, |V|, Σw, Q̄, q̄`). -/
def lr_step_C (θ h₀ n W Qb qbar : ℝ) : ℝ :=
  10 * θ * W * lr_step_K0 n Qb qbar + 10 * θ * lr_step_K1 n Qb qbar * n * W +
    Real.exp (lr_step_Qmax θ W Qb) * n ^ 2 * Real.exp (2 * h₀ * W)

theorem lr_step_cY_nonneg {Qb : ℝ} (hQb : 0 ≤ Qb) : 0 ≤ lr_step_cY Qb := by
  unfold lr_step_cY; linarith

theorem lr_step_cq_ge_one (qbar : ℝ) : 1 ≤ lr_step_cq qbar := by
  unfold lr_step_cq; have := abs_nonneg qbar; linarith

theorem lr_step_cr_nonneg {n : ℝ} (hn : 0 ≤ n) (qbar : ℝ) : 0 ≤ lr_step_cr n qbar := by
  unfold lr_step_cr; have := lr_step_cq_ge_one qbar; linarith

theorem lr_step_K0_nonneg {n Qb : ℝ} (hn : 0 ≤ n) (hQb : 0 ≤ Qb) (qbar : ℝ) :
    0 ≤ lr_step_K0 n Qb qbar := by
  unfold lr_step_K0; have := lr_step_cY_nonneg hQb; have := lr_step_cr_nonneg hn qbar; positivity

theorem lr_step_K1_nonneg {n Qb : ℝ} (hn : 0 ≤ n) (hQb : 0 ≤ Qb) (qbar : ℝ) :
    0 ≤ lr_step_K1 n Qb qbar := by
  unfold lr_step_K1; have := lr_step_cY_nonneg hQb; have := lr_step_cr_nonneg hn qbar; positivity

theorem lr_step_tiltMom_nonneg {V : Type} [Fintype V] [DecidableEq V] {M : ClockData V}
    (hM : M.Valid) (p h : V → ℝ) (A : Finset V) (k : ℕ) : 0 ≤ tiltMom M p h A k := by
  unfold tiltMom ClockData.postE
  exact sum_nonneg fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM A k I) (Real.exp_pos _).le

/-- The main part of the quartic term is linear in `|u|` (used with `O4Bounds` (i)). -/
theorem lr_step_main_le {x u B1 Qb : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1) (hB1 : 0 ≤ B1)
    (hB1Q : B1 ≤ 80 * Qb) :
    2 * (2 * x ^ 2 + B1) * u ^ 2 + 8 * u ^ 4 ≤ (12 + 160 * Qb) * |u| := by
  have hx2 : x ^ 2 ≤ 1 := by have := lr_step_sq_le_of_abs_le hx; simpa using this
  have hu0 := abs_nonneg u
  have hu2 : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith
  have hu4 : u ^ 4 ≤ |u| := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    have h2 : u ^ 2 ≤ 1 := by nlinarith
    have h3 : (u ^ 2) ^ 2 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    linarith
  have hc : 0 ≤ 2 * x ^ 2 + B1 := by positivity
  have h1 : 2 * (2 * x ^ 2 + B1) * u ^ 2 ≤ 2 * (2 + 80 * Qb) * |u| := by
    have := mul_le_mul (by linarith : 2 * x ^ 2 + B1 ≤ 2 + 80 * Qb) hu2 (sq_nonneg u)
      (by linarith)
    linarith
  nlinarith

/-! ### Per-coordinate bounds -/

/-- The roots at `k` and `k+1` (`c = 80 ε q_i(t_k)`): `|y−x| ≤ c_q s`, `(y²+B')(y−x)² ≤ 25600 q̄² ε²`,
`y² + B' ≤ c_Y`, `|y| ≤ 1 + 80 Q̄`. -/
theorem lr_step_root_bounds {x y B1 qi qbar ε s Qb : ℝ} (hB1 : 0 ≤ B1) (hqi0 : 0 ≤ qi)
    (hqi1 : qi ≤ qbar) (hε0 : 0 ≤ ε) (hs0 : 0 ≤ s) (hs3 : s ^ 3 = ε) (hx : |x| ≤ 1)
    (hB1Q : B1 ≤ 80 * Qb) (hBkQ : B1 + 80 * (ε * qi) ≤ 80 * Qb)
    (hxy : x ^ 3 + (B1 + 80 * (ε * qi)) * x = y ^ 3 + B1 * y) :
    |y - x| ≤ lr_step_cq qbar * s ∧ (y ^ 2 + B1) * (y - x) ^ 2 ≤ 25600 * qbar ^ 2 * ε ^ 2 ∧
      y ^ 2 + B1 ≤ lr_step_cY Qb ∧ |y| ≤ 1 + 80 * Qb := by
  have hc0 : 0 ≤ 80 * (ε * qi) := by positivity
  obtain ⟨c1, c2, c3, c4⟩ := lr_step_cube_cmp hB1 hc0 hx hxy
  have hcq1 := lr_step_cq_ge_one qbar
  have hqa : qi ≤ |qbar| := hqi1.trans (le_abs_self _)
  refine ⟨?_, ?_, ?_, by linarith⟩
  · have a1 : 4 * (80 * (ε * qi)) * |x| ≤ 4 * (80 * (ε * qi)) * 1 :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    have a2 : ε * qi ≤ ε * |qbar| := mul_le_mul_of_nonneg_left hqa hε0
    have a3 : 320 * (ε * |qbar|) ≤ lr_step_cq qbar * ε := by
      unfold lr_step_cq
      have : 0 ≤ ε := hε0
      nlinarith
    have a4 : lr_step_cq qbar * s ^ 3 ≤ lr_step_cq qbar ^ 3 * s ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs0 3)
      have h0 : 0 ≤ lr_step_cq qbar * (lr_step_cq qbar - 1) * (lr_step_cq qbar + 1) := by
        apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith
    have h1 : |y - x| ^ 3 ≤ (lr_step_cq qbar * s) ^ 3 := by
      have e : (lr_step_cq qbar * s) ^ 3 = lr_step_cq qbar ^ 3 * s ^ 3 := by ring
      have a3' : 320 * (ε * |qbar|) ≤ lr_step_cq qbar * s ^ 3 := by rw [hs3]; exact a3
      rw [e]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  · have hq2 : qi ^ 2 ≤ qbar ^ 2 := pow_le_pow_left₀ hqi0 hqi1 2
    have e : 4 * (80 * (ε * qi)) ^ 2 = 25600 * (qi ^ 2 * ε ^ 2) := by ring
    have : qi ^ 2 * ε ^ 2 ≤ qbar ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
    linarith
  · unfold lr_step_cY; linarith

/-- Per coordinate, `N = ∅`: the quartic term is `≤ K₀ s⁴`. -/
theorem lr_step_i0 {x y xe B1 ε s n qbar Qb : ℝ} (hQb : 0 ≤ Qb) (hn : 0 ≤ n) (hB1 : 0 ≤ B1)
    (hεs : ε ≤ s) (hε2 : ε ^ 2 ≤ s ^ 4) (hs0 : 0 ≤ s)
    (he : |xe - x| ≤ 2 * ε * n) (hδ : |y - x| ≤ lr_step_cq qbar * s)
    (hD2 : (y ^ 2 + B1) * (y - x) ^ 2 ≤ 25600 * qbar ^ 2 * ε ^ 2)
    (hY : y ^ 2 + B1 ≤ lr_step_cY Qb) :
    (y ^ 2 + B1) * (xe - y) ^ 2 + (xe - y) ^ 4 ≤ lr_step_K0 n Qb qbar * s ^ 4 := by
  have hxy : xe - y = (xe - x) - (y - x) := by ring
  rw [hxy]
  have hρ : |(xe - x) - (y - x)| ≤ lr_step_cr n qbar * s := by
    have a : 2 * ε * n ≤ 2 * s * n := by
      have := mul_le_mul_of_nonneg_right hεs hn; linarith
    calc |(xe - x) - (y - x)| ≤ |xe - x| + |y - x| := abs_sub _ _
      _ ≤ 2 * s * n + lr_step_cq qbar * s := by linarith
      _ = lr_step_cr n qbar * s := by unfold lr_step_cr; ring
  have hF := lr_step_F0 he hD2 hY (add_nonneg (sq_nonneg _) hB1) hρ
  refine hF.trans ?_
  have hcY := lr_step_cY_nonneg hQb
  have a1 : lr_step_cY Qb * n ^ 2 * ε ^ 2 ≤ lr_step_cY Qb * n ^ 2 * s ^ 4 :=
    mul_le_mul_of_nonneg_left hε2 (by positivity)
  have a2 : qbar ^ 2 * ε ^ 2 ≤ qbar ^ 2 * s ^ 4 := mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)
  have e1 : 2 * lr_step_cY Qb * (2 * ε * n) ^ 2 + 2 * (25600 * qbar ^ 2 * ε ^ 2) +
      lr_step_cr n qbar ^ 4 * s ^ 4 = 8 * (lr_step_cY Qb * n ^ 2 * ε ^ 2) +
      51200 * (qbar ^ 2 * ε ^ 2) + lr_step_cr n qbar ^ 4 * s ^ 4 := by ring
  have e2 : lr_step_K0 n Qb qbar * s ^ 4 = 8 * (lr_step_cY Qb * n ^ 2 * s ^ 4) +
      51200 * (qbar ^ 2 * s ^ 4) + lr_step_cr n qbar ^ 4 * s ^ 4 := by unfold lr_step_K0; ring
  rw [e1, e2]
  linarith

/-- Per coordinate, `N = {z}`: the quartic term is `≤ 2(2x²+B')u² + 8u⁴ + K₁ s²`. -/
theorem lr_step_iz {x y xz u B1 ε s n qbar Qb : ℝ} (hn : 0 ≤ n) (hB1 : 0 ≤ B1) (hεs : ε ≤ s)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (he : |xz - x - u| ≤ 2 * ε * n)
    (hδ : |y - x| ≤ lr_step_cq qbar * s) (hu : |u| ≤ 1) (hY : y ^ 2 + B1 ≤ lr_step_cY Qb) :
    (y ^ 2 + B1) * (xz - y) ^ 2 + (xz - y) ^ 4 ≤
      2 * (2 * x ^ 2 + B1) * u ^ 2 + 8 * u ^ 4 + lr_step_K1 n Qb qbar * s ^ 2 := by
  have hxy : xz - y = u + ((xz - x - u) - (y - x)) := by ring
  rw [hxy]
  have hρ : |(xz - x - u) - (y - x)| ≤ lr_step_cr n qbar * s := by
    have a : 2 * ε * n ≤ 2 * s * n := by
      have := mul_le_mul_of_nonneg_right hεs hn; linarith
    calc |(xz - x - u) - (y - x)| ≤ |xz - x - u| + |y - x| := abs_sub _ _
      _ ≤ 2 * s * n + lr_step_cq qbar * s := by linarith
      _ = lr_step_cr n qbar * s := by unfold lr_step_cr; ring
  have hF := lr_step_Fz hu hs0 hs1 hδ hρ hY hB1
  unfold lr_step_K1
  exact hF

/-- Per coordinate, any `N`: the quartic term is `≤ c_Y(2+80Q̄)² + (2+80Q̄)⁴`. -/
theorem lr_step_igen {xe y B1 Qb : ℝ} (hxe : |xe| ≤ 1) (hy : |y| ≤ 1 + 80 * Qb)
    (hY : y ^ 2 + B1 ≤ lr_step_cY Qb) (hB1 : 0 ≤ B1) :
    (y ^ 2 + B1) * (xe - y) ^ 2 + (xe - y) ^ 4 ≤
      lr_step_cY Qb * (2 + 80 * Qb) ^ 2 + (2 + 80 * Qb) ^ 4 := by
  have ha : |xe - y| ≤ 2 + 80 * Qb := by
    calc |xe - y| ≤ |xe| + |y| := abs_sub _ _
      _ ≤ 2 + 80 * Qb := by linarith
  exact lr_step_Fgen ha hY (add_nonneg (sq_nonneg _) hB1)

/-- `T (e^E − 1) ≤ 2aQ T₀` from `0 ≤ T ≤ a T₀`, `E ≤ Q ∈ [0,1]`. -/
theorem lr_step_texp {Tv T₀ a E Q : ℝ} (hT : 0 ≤ Tv) (hTa : Tv ≤ a * T₀) (hEQ : E ≤ Q)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) : Tv * (Real.exp E - 1) ≤ (2 * a * Q) * T₀ := by
  have h1 := mul_le_mul_of_nonneg_left (lr_step_exp_sub_one_le hEQ hQ0 hQ1) hT
  have h2 := mul_le_mul_of_nonneg_right hTa (by linarith : 0 ≤ 2 * Q)
  calc Tv * (Real.exp E - 1) ≤ Tv * (2 * Q) := h1
    _ ≤ a * T₀ * (2 * Q) := h2
    _ = (2 * a * Q) * T₀ := by ring

/-- `Σ_{i∈P} 5θ w_i c ≤ 5θ W c` and nonnegativity. -/
theorem lr_step_wsum_le {V : Type} [Fintype V] (P : Finset V) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    0 ≤ ∑ i ∈ P, 5 * θ * w i * c ∧ ∑ i ∈ P, 5 * θ * w i * c ≤ 5 * θ * (∑ i, w i) * c := by
  have e : ∑ i ∈ P, 5 * θ * w i * c = 5 * θ * (∑ i ∈ P, w i) * c := by
    rw [mul_sum, sum_mul]
  have hWP : ∑ i ∈ P, w i ≤ ∑ i, w i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)
  have hP0 : 0 ≤ ∑ i ∈ P, w i := sum_nonneg fun i _ => hw i
  rw [e]
  refine ⟨by positivity, ?_⟩
  apply mul_le_mul_of_nonneg_right _ hc
  exact mul_le_mul_of_nonneg_left hWP (by positivity)

/-- `Q_z ∈ [0,1]`: the main part by `O4Bounds` (i) and `θ` small, the rest by `ε` small. -/
theorem lr_step_Qz_le {V : Type} [Fintype V] (P : Finset V) (w x B1 uz : V → ℝ)
    {θ C₁ Qb K1 s : ℝ} (hθ : 0 ≤ θ) (hQb : 0 ≤ Qb) (hw : ∀ i, 0 ≤ w i) (hx1 : ∀ i, |x i| ≤ 1)
    (hu1 : ∀ i, |uz i| ≤ 1) (hB1 : ∀ i, 0 ≤ B1 i) (hB1Q : ∀ i, B1 i ≤ 80 * Qb)
    (hO1 : ∑ i, w i * |uz i| ≤ C₁) (hT3 : 5 * θ * (12 + 160 * Qb) * C₁ ≤ 1 / 2)
    (hK1 : 0 ≤ K1) (hs0 : 0 ≤ s) (hs2 : s ^ 2 ≤ s) (hsm1 : 10 * θ * (∑ i, w i) * K1 * s ≤ 1) :
    0 ≤ ∑ i ∈ P, 5 * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * uz i ^ 2 + 8 * uz i ^ 4 + K1 * s ^ 2) ∧
    ∑ i ∈ P, 5 * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * uz i ^ 2 + 8 * uz i ^ 4 + K1 * s ^ 2) ≤ 1 := by
  have hW0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hterm0 : ∀ i, 0 ≤ 5 * θ * w i *
      (2 * (2 * x i ^ 2 + B1 i) * uz i ^ 2 + 8 * uz i ^ 4 + K1 * s ^ 2) := by
    intro i; have := hw i; have := hB1 i; positivity
  refine ⟨sum_nonneg fun i _ => hterm0 i, ?_⟩
  have hterm : ∀ i ∈ P, 5 * θ * w i *
      (2 * (2 * x i ^ 2 + B1 i) * uz i ^ 2 + 8 * uz i ^ 4 + K1 * s ^ 2) ≤
      5 * θ * (12 + 160 * Qb) * (w i * |uz i|) + 5 * θ * w i * (K1 * s ^ 2) := by
    intro i _
    have hm := lr_step_main_le (hx1 i) (hu1 i) (hB1 i) (hB1Q i)
    have h5 : 0 ≤ 5 * θ * w i := by have := hw i; positivity
    have := mul_le_mul_of_nonneg_left hm h5
    have e : 5 * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * uz i ^ 2 + 8 * uz i ^ 4 + K1 * s ^ 2) =
        5 * θ * w i * (2 * (2 * x i ^ 2 + B1 i) * uz i ^ 2 + 8 * uz i ^ 4) +
          5 * θ * w i * (K1 * s ^ 2) := by ring
    have e2 : 5 * θ * w i * ((12 + 160 * Qb) * |uz i|) =
        5 * θ * (12 + 160 * Qb) * (w i * |uz i|) := by ring
    linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have hA : ∑ i ∈ P, w i * |uz i| ≤ C₁ :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (hw i) (abs_nonneg _))) hO1
  have hc : 0 ≤ 5 * θ * (12 + 160 * Qb) := by positivity
  have h1 : 5 * θ * (12 + 160 * Qb) * ∑ i ∈ P, w i * |uz i| ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hA hc) hT3
  have h2 := (lr_step_wsum_le P w hw hθ (c := K1 * s ^ 2) (by positivity)).2
  have h3 : 5 * θ * (∑ i, w i) * (K1 * s ^ 2) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 5 * θ * (∑ i, w i) * K1)
    nlinarith
  linarith


/-- **Combination at one state** (abstract form of report §4.4 item 7): the martingale `Σ T_N = T₀`,
the three kinds of outcomes and the bounds of the jump exponents. -/
theorem lr_step_comb {V : Type} [Fintype V] [DecidableEq V] (D Av : Finset V)
    (w x y B1 pz : V → ℝ) (xN : Finset V → V → ℝ) (u : V → V → ℝ)
    (T E : Finset V → ℝ) (T₀ : ℝ) {θ C₁ Qb qbar h₀ ε s n : ℝ}
    (hθ : 0 < θ) (hQb : 0 ≤ Qb) (hε : 0 ≤ ε) (hn0 : 0 ≤ n)
    (hT3 : 5 * θ * (12 + 160 * Qb) * C₁ ≤ 1 / 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hεs : ε ≤ s) (hε2 : ε ^ 2 ≤ s ^ 4) (hs4 : s ^ 4 ≤ s)
    (hs2 : s ^ 2 ≤ s)
    (hsm1 : 10 * θ * (∑ i, w i) * lr_step_K1 n Qb qbar * s ≤ 1)
    (hsm0 : 5 * θ * (∑ i, w i) * lr_step_K0 n Qb qbar * s ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hB1 : ∀ i, 0 ≤ B1 i) (hB1Q : ∀ i, B1 i ≤ 80 * Qb)
    (hx1 : ∀ i, |x i| ≤ 1) (hxN1 : ∀ N i, |xN N i| ≤ 1) (hu1 : ∀ z i, |u z i| ≤ 1)
    (hroot : ∀ i ∈ suppW w, |y i - x i| ≤ lr_step_cq qbar * s ∧
      (y i ^ 2 + B1 i) * (y i - x i) ^ 2 ≤ 25600 * qbar ^ 2 * ε ^ 2 ∧
      y i ^ 2 + B1 i ≤ lr_step_cY Qb ∧ |y i| ≤ 1 + 80 * Qb)
    (hT0 : ∀ N, 0 ≤ T N) (hT₀0 : 0 ≤ T₀) (hsum : ∑ N ∈ D.powerset, T N = T₀)
    (hEle : ∀ N, E N ≤ ∑ i ∈ suppW w, 5 * θ * w i *
      ((y i ^ 2 + B1 i) * (xN N i - y i) ^ 2 + (xN N i - y i) ^ 4))
    (hm1 : ∀ i, |xN ∅ i - x i| ≤ 2 * ε * n)
    (hm2 : ∀ z ∈ D, z ∈ Av → ∀ i, |xN {z} i - x i - u z i| ≤ 2 * ε * n)
    (hm3 : ∀ z, T {z} ≤ ε * pz z * T₀) (hAv : ∀ z, z ∉ Av → pz z = 0)
    (hm5 : ∑ N ∈ D.powerset, (if 2 ≤ N.card then T N else 0) ≤
      ε ^ 2 * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i) * T₀)
    (hO1 : ∀ z ∈ D, ∑ i, w i * |u z i| ≤ C₁) :
    ∑ N ∈ D.powerset, T N * Real.exp (E N) ≤
      T₀ * Real.exp (2 * (∑ i ∈ suppW w, 5 * θ * w i * (lr_step_K0 n Qb qbar * s ^ 4)) +
        ∑ z ∈ D, 2 * ε * pz z * (∑ i ∈ suppW w, 5 * θ * w i *
          (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4 + lr_step_K1 n Qb qbar * s ^ 2)) +
        Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) *
          (ε ^ 2 * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i))) := by
  have hK0 := lr_step_K0_nonneg hn0 hQb qbar
  have hK1 := lr_step_K1_nonneg hn0 hQb qbar
  have hW0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hcY := lr_step_cY_nonneg hQb
  refine lr_step_combine D T E T₀
    (2 * (∑ i ∈ suppW w, 5 * θ * w i * (lr_step_K0 n Qb qbar * s ^ 4)))
    (lr_step_Qmax θ (∑ i, w i) Qb) (ε ^ 2 * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i))
    (fun z => 2 * ε * pz z * (∑ i ∈ suppW w, 5 * θ * w i *
      (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4 + lr_step_K1 n Qb qbar * s ^ 2)))
    hT0 hsum ?_ ?_ ?_ hm5 hT₀0
  · -- `N = ∅`
    have hE0 : E ∅ ≤ ∑ i ∈ suppW w, 5 * θ * w i * (lr_step_K0 n Qb qbar * s ^ 4) := by
      refine (hEle ∅).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨r1, r2, r3, -⟩ := hroot i hi
      exact mul_le_mul_of_nonneg_left (lr_step_i0 hQb hn0 (hB1 i) hεs hε2 hs0 (hm1 i) r1 r2 r3)
        (by have := hw i; positivity)
    obtain ⟨hQ0, hQ1⟩ := lr_step_wsum_le (suppW w) w hw hθ.le
      (c := lr_step_K0 n Qb qbar * s ^ 4) (by positivity)
    have hQ1' : ∑ i ∈ suppW w, 5 * θ * w i * (lr_step_K0 n Qb qbar * s ^ 4) ≤ 1 := by
      refine hQ1.trans ?_
      have := mul_le_mul_of_nonneg_left hs4
        (by positivity : 0 ≤ 5 * θ * (∑ i, w i) * lr_step_K0 n Qb qbar)
      have e : 5 * θ * (∑ i, w i) * (lr_step_K0 n Qb qbar * s ^ 4) =
          5 * θ * (∑ i, w i) * lr_step_K0 n Qb qbar * s ^ 4 := by ring
      rw [e]; linarith
    have hTe : T ∅ ≤ 1 * T₀ := by
      rw [one_mul, ← hsum]; exact single_le_sum (fun N _ => hT0 N) (empty_mem_powerset D)
    have := lr_step_texp (hT0 ∅) hTe hE0 hQ0 hQ1'
    calc T ∅ * (Real.exp (E ∅) - 1) ≤ _ := this
      _ = _ := by ring
  · -- `N = {z}`
    intro z hz
    obtain ⟨hQz0, hQz1⟩ := lr_step_Qz_le (suppW w) w x B1 (u z) hθ.le hQb hw hx1 (hu1 z) hB1 hB1Q
      (hO1 z hz) hT3 hK1 hs0 hs2 hsm1
    by_cases hza : z ∈ Av
    · have hEz : E {z} ≤ ∑ i ∈ suppW w, 5 * θ * w i *
          (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4 + lr_step_K1 n Qb qbar * s ^ 2) := by
        refine (hEle {z}).trans (sum_le_sum fun i hi => ?_)
        obtain ⟨r1, -, r3, -⟩ := hroot i hi
        exact mul_le_mul_of_nonneg_left
          (lr_step_iz hn0 (hB1 i) hεs hs0 hs1 (hm2 z hz hza i) r1 (hu1 z i) r3)
          (by have := hw i; positivity)
      have := lr_step_texp (hT0 {z}) (hm3 z) hEz hQz0 hQz1
      calc T {z} * (Real.exp (E {z}) - 1) ≤ _ := this
        _ = _ := by ring
    · have hp0 := hAv z hza
      have hTz : T {z} = 0 := by
        refine le_antisymm ?_ (hT0 _)
        have := hm3 z; rw [hp0] at this; simpa using this
      rw [hTz, hp0]; simp
  · -- every `N`
    intro N
    refine (hEle N).trans ?_
    calc ∑ i ∈ suppW w, 5 * θ * w i *
          ((y i ^ 2 + B1 i) * (xN N i - y i) ^ 2 + (xN N i - y i) ^ 4)
        ≤ ∑ i ∈ suppW w, 5 * θ * w i *
          (lr_step_cY Qb * (2 + 80 * Qb) ^ 2 + (2 + 80 * Qb) ^ 4) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨-, -, r3, r4⟩ := hroot i hi
          exact mul_le_mul_of_nonneg_left (lr_step_igen (hxN1 N i) r4 r3 (hB1 i))
            (by have := hw i; positivity)
      _ ≤ 5 * θ * (∑ i, w i) * (lr_step_cY Qb * (2 + 80 * Qb) ^ 2 + (2 + 80 * Qb) ^ 4) :=
          (lr_step_wsum_le (suppW w) w hw hθ.le (by positivity)).2
      _ = lr_step_Qmax θ (∑ i, w i) Qb := by unfold lr_step_Qmax; ring

/-- **The exponent** (report §4.4 item 7, last lines): with `A = 80` the `x²` terms cancel against
the gain, and every remainder is `O(s⁴) = O(ε^{4/3})`. -/
theorem lr_step_final_exp {V : Type} [Fintype V] (D : Finset V)
    (w x J B1 qk pz : V → ℝ) (u : V → V → ℝ) {θ C₁ Qb qbar h₀ ε s n : ℝ}
    (hθ : 0 < θ) (hC₁ : 0 ≤ C₁) (hQb : 0 ≤ Qb) (hε : 0 ≤ ε) (hn0 : 0 ≤ n)
    (hs0 : 0 ≤ s) (hε2 : ε ^ 2 ≤ s ^ 4) (hεs2 : ε * s ^ 2 ≤ s ^ 4)
    (hw : ∀ i, 0 ≤ w i) (hJ : ∀ i, 0 ≤ J i) (hB1 : ∀ i, 0 ≤ B1 i) (hqk0 : ∀ i, 0 ≤ qk i)
    (hpz01 : ∀ z, 0 ≤ pz z ∧ pz z ≤ 1) (hpzs : ∑ z ∈ D, pz z ≤ n)
    (hiv : ∀ i, ∑ z ∈ D, pz z * u z i ^ 2 ≤ qk i)
    (hiii : ∀ z ∈ D, ∀ i, u z i ^ 2 ≤ C₁ * J i) :
    2 * (∑ i ∈ suppW w, 5 * θ * w i * (lr_step_K0 n Qb qbar * s ^ 4)) +
        ∑ z ∈ D, 2 * ε * pz z * (∑ i ∈ suppW w, 5 * θ * w i *
          (2 * (2 * x i ^ 2 + B1 i) * u z i ^ 2 + 8 * u z i ^ 4 + lr_step_K1 n Qb qbar * s ^ 2)) +
        Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) *
          (ε ^ 2 * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i)) ≤
      ∑ i ∈ suppW w, θ * w i * (80 * (ε * qk i)) * x i ^ 2 / 2 +
        (ε * θ * (20 + 80 * C₁) * ∑ i, w i * qk i * (B1 i + J i) +
          lr_step_C θ h₀ n (∑ i, w i) Qb qbar * s ^ 4) := by
  have hK0 := lr_step_K0_nonneg hn0 hQb qbar
  have hK1 := lr_step_K1_nonneg hn0 hQb qbar
  have hW0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hex := lr_step_exponent (suppW w) D w x B1 J qk pz u ε θ C₁ (lr_step_K1 n Qb qbar) s n
    (∑ i, w i) hε hθ.le hC₁ hK1 hw hqk0 hB1 hJ (fun z => (hpz01 z).1) hpzs
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw i)) hiv hiii
  have hsub : ∑ i ∈ suppW w, w i * qk i * (B1 i + J i) ≤ ∑ i, w i * qk i * (B1 i + J i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by
      have := hw i; have := hqk0 i; have := hB1 i; have := hJ i; positivity)
  have hsub' := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ ε * θ * (20 + 80 * C₁))
  have h0 := (lr_step_wsum_le (suppW w) w hw hθ.le (c := lr_step_K0 n Qb qbar * s ^ 4)
    (by positivity)).2
  have h1 : 10 * ε * θ * lr_step_K1 n Qb qbar * s ^ 2 * n * (∑ i, w i) ≤
      10 * θ * lr_step_K1 n Qb qbar * n * (∑ i, w i) * s ^ 4 := by
    have := mul_le_mul_of_nonneg_left hεs2
      (by positivity : 0 ≤ 10 * θ * lr_step_K1 n Qb qbar * n * (∑ i, w i))
    have e : 10 * ε * θ * lr_step_K1 n Qb qbar * s ^ 2 * n * (∑ i, w i) =
        10 * θ * lr_step_K1 n Qb qbar * n * (∑ i, w i) * (ε * s ^ 2) := by ring
    rw [e]; exact this
  have h2 : Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) *
        (ε ^ 2 * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i)) ≤
      Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i) * s ^ 4 := by
    have := mul_le_mul_of_nonneg_left hε2 (by positivity : 0 ≤
      Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i))
    have e : Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) *
        (ε ^ 2 * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i)) =
        Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i) *
          ε ^ 2 := by ring
    rw [e]; exact this
  have hC : lr_step_C θ h₀ n (∑ i, w i) Qb qbar * s ^ 4 =
      2 * (5 * θ * (∑ i, w i) * (lr_step_K0 n Qb qbar * s ^ 4)) +
        10 * θ * lr_step_K1 n Qb qbar * n * (∑ i, w i) * s ^ 4 +
        Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) * n ^ 2 * Real.exp (2 * h₀ * ∑ i, w i) * s ^ 4 := by
    unfold lr_step_C; ring
  rw [hC]
  linarith


/-! ### One state `(S, k)` -/

/-- **One step at a fixed state** (report §4.4 item 7). All constants fixed (`A = 80`,
`Cs = 20 + 80C₁`, `C' = lr_step_C …`); `s = ε^{1/3}` enters through `s³ = ε` and the two
smallness conditions on `s`. -/
theorem lr_step_state (H_lr_conj : LrConjStmt) (H_lr_foc : LrFocStmt) (H_lr_jump : LrJumpStmt)
    (H_lr_means : LrMeansStmt) {h₀ C₁ Qb θ : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hQb : 0 ≤ Qb)
    (hθ : 0 < θ) (hT1 : θ * (1 + 80 * Qb) < h₀)
    (hT2 : 2 * C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * (80 * Qb)) ≤ 1)
    (hT3 : 5 * θ * (12 + 160 * Qb) * C₁ ≤ 1 / 2)
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (qbar : ℝ)
    (hlam : ∀ v, 0 ≤ lam v) (hw : ∀ i, 0 ≤ w i) (hJ : ∀ i, 0 ≤ J i) (hq : ∀ i t, 0 ≤ q i t)
    (hqbar : ∀ i t, 0 ≤ t → q i t ≤ qbar) (hO4 : O4Bounds H lam D w h₀ C₁ J q)
    {ε s : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hεn : 2 * (Fintype.card V : ℝ) * ε ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs3 : s ^ 3 = ε)
    (hsm1 : 10 * θ * (∑ i, w i) * lr_step_K1 (Fintype.card V : ℝ) Qb qbar * s ≤ 1)
    (hsm0 : 5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar * s ≤ 1)
    {K : ℕ} (hQK : ∀ i, Qsum ε q K i ≤ Qb) {k : ℕ} (hk : k < K) (S : Finset V)
    (hS : S ∈ indepSets H univ)
    (hSN : ∀ N, (clockOf H lam D ε).transProb S k N ≠ 0 → S ∪ N ∈ indepSets H univ) :
    ∑ N ∈ D.powerset, (clockOf H lam D ε).transProb S k N *
        VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K (S ∪ N) (k + 1) ≤
      Real.exp (ε * θ * (20 + 80 * C₁) *
          ∑ i, w i * q i (gridT ε k) * (penB 80 ε q K (k + 1) i + J i) +
        lr_step_C θ h₀ (Fintype.card V : ℝ) (∑ i, w i) Qb qbar * s ^ 4) *
      VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K S k := by
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε.le, hε1.le⟩
  have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have htk : 0 ≤ gridT ε k := le_trans (by positivity) (gridT_bounds hε1 k).1
  have hwP : ∀ i ∈ suppW w, 0 < w i := fun i hi => (mem_filter.mp hi).2
  have hp01 : ∀ i, 0 ≤ pOcc H lam i ∧ pOcc H lam i ≤ 1 := fun i =>
    lr_step_hcOcc_mem H hlam univ i
  -- powers of `s`
  have hs2 : s ^ 2 ≤ s := by
    have := pow_le_pow_of_le_one hs0 hs1 (show 1 ≤ 2 by norm_num); simpa using this
  have hs4 : s ^ 4 ≤ s := by
    have := pow_le_pow_of_le_one hs0 hs1 (show 1 ≤ 4 by norm_num); simpa using this
  have hεs : ε ≤ s := by
    rw [← hs3]; have := pow_le_pow_of_le_one hs0 hs1 (show 1 ≤ 3 by norm_num); simpa using this
  have hε2 : ε ^ 2 ≤ s ^ 4 := by
    rw [← hs3, ← pow_mul]; exact pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hεs2 : ε * s ^ 2 ≤ s ^ 4 := by
    rw [← hs3, ← pow_add]; exact pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  -- penalties
  have hpen0 : ∀ j i, 0 ≤ penB 80 ε q K j i := fun j i =>
    mul_nonneg (by norm_num) (sum_nonneg fun l _ => mul_nonneg hε.le (hq _ _))
  have hpenQ : ∀ j i, penB 80 ε q K j i ≤ 80 * Qb := by
    intro j i
    unfold penB
    have : ∑ l ∈ Ico j K, ε * q i (gridT ε l) ≤ Qsum ε q K i := by
      unfold Qsum
      rw [range_eq_Ico]
      exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le j))
        (fun l _ _ => mul_nonneg hε.le (hq _ _))
    linarith [hQK i]
  have hpensplit : ∀ i, penB 80 ε q K k i =
      penB 80 ε q K (k + 1) i + 80 * (ε * q i (gridT ε k)) := by
    intro i; unfold penB; rw [sum_eq_sum_Ico_succ_bot hk]; ring
  have hjumpcond : ∀ i, 2 * C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) +
      θ * penB 80 ε q K (k + 1) i) ≤ 1 := by
    intro i
    refine le_trans ?_ hT2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_le_mul_of_nonneg_left (hpenQ (k + 1) i) hθ.le
    linarith
  -- (1) the maximizer at `(S, k)` (`lr_foc`)
  obtain ⟨h, hbox, hLV, hfoc⟩ := H_lr_foc H lam D w q θ 80 h₀ ε K k S hθ hh₀ hlam hw hε.le hε1
    hS (fun i => ⟨hpen0 k i, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (by linarith [hpenQ k i]) hθ.le) hT1⟩)
  -- (5) one step of the experiment through the tilt `h` (`lr_means`)
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ :=
    H_lr_means H lam D ε (pOcc H lam) h S k hlam hp01 hε.le hε1 hεn hS
  -- (6) the influence bounds at `T = V − N[S]`, `t = t_k`
  obtain ⟨hO1, -, hO3, hO4'⟩ := hO4 (availU H S) (gridT ε k) h htk hbox
  -- abstract names for the state quantities
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, ∀ i,
      tiltMean (clockOf H lam D ε) (pOcc H lam) h S k i = x i := ⟨_, fun _ => rfl⟩
  obtain ⟨xN, hxN⟩ : ∃ xN : Finset V → V → ℝ, ∀ N i,
      tiltMean (clockOf H lam D ε) (pOcc H lam) h (S ∪ N) (k + 1) i = xN N i :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : V → V → ℝ, ∀ z i,
      inflObs H (actObs lam D (gridT ε k) h) (availU H S) z i = u z i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨pz, hpz⟩ : ∃ pz : V → ℝ, ∀ z,
      hcOcc H (actObs lam D (gridT ε k) h) (availU H S) z = pz z := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset V → ℝ, ∀ N, (clockOf H lam D ε).transProb S k N *
      tiltMom (clockOf H lam D ε) (pOcc H lam) h (S ∪ N) (k + 1) = T N := ⟨_, fun _ => rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, tiltMom (clockOf H lam D ε) (pOcc H lam) h S k = T₀ := ⟨_, rfl⟩
  have hx1 : ∀ i, |x i| ≤ 1 := fun i => by
    rw [← hx]; exact lr_step_tiltMean_abs_le hM hp01 h S k i
  have hxN1 : ∀ N i, |xN N i| ≤ 1 := fun N i => by
    rw [← hxN]; exact lr_step_tiltMean_abs_le hM hp01 h _ _ i
  have hb0 := lr_step_actObs_nonneg hlam D (gridT ε k) h
  have hu1 : ∀ z i, |u z i| ≤ 1 := fun z i => by
    rw [← hu]; exact lr_step_inflObs_abs_le H hb0 _ z i
  have hpz01 : ∀ z, 0 ≤ pz z ∧ pz z ≤ 1 := fun z => by
    rw [← hpz]; exact lr_step_hcOcc_mem H hb0 _ z
  have hAv : ∀ z, z ∉ availU H S → pz z = 0 := fun z hz => by
    rw [← hpz]; exact SCClock.hcOcc_of_notMem _ hz
  have hpzs : ∑ z ∈ D, pz z ≤ (Fintype.card V : ℝ) := by
    calc ∑ z ∈ D, pz z ≤ ∑ z ∈ D, (1 : ℝ) := sum_le_sum fun z _ => (hpz01 z).2
      _ = (D.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_le_univ D
  have hT0 : ∀ N, 0 ≤ T N := fun N => by
    rw [← hT]
    exact mul_nonneg (ClockData.transProb_nonneg hM _ _ _) (lr_step_tiltMom_nonneg hM _ _ _ _)
  have hT₀0 : 0 ≤ T₀ := by rw [← hT₀]; exact lr_step_tiltMom_nonneg hM _ _ _ _
  have hm1' : ∀ i, |xN ∅ i - x i| ≤ 2 * ε * (Fintype.card V : ℝ) := by
    intro i; rw [← hxN, ← hx, union_empty]; exact hm1 i
  have hhsum : ∑ i, |h i| ≤ h₀ * ∑ i, w i := by
    rw [mul_sum]; exact sum_le_sum fun i _ => hbox i
  have hm5' : ∑ N ∈ D.powerset, (if 2 ≤ N.card then T N else 0) ≤
      ε ^ 2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (2 * h₀ * ∑ i, w i) * T₀ := by
    simp only [hT, hT₀] at hm5
    refine hm5.trans (mul_le_mul_of_nonneg_right ?_ hT₀0)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  simp only [hx] at hfoc
  simp only [hu, hpz] at hO1 hO3 hO4'
  simp only [hx, hxN, hu, hpz, hT, hT₀] at hm2 hm3 hm4
  -- (2) the roots `y_i` of `φ'_{i,k+1}(y) = h_i` (`lr_conj` (1))
  have hyex : ∀ i, ∃ yi : ℝ, 0 < w i →
      θ * w i * (yi ^ 3 + penB 80 ε q K (k + 1) i * yi) = h i := by
    intro i
    by_cases hi : 0 < w i
    · obtain ⟨yi, hyi⟩ :=
        (H_lr_conj θ (w i) (penB 80 ε q K (k + 1) i) hθ hi (hpen0 _ i)).1 (h i)
      exact ⟨yi, fun _ => hyi⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose y hy using hyex
  have hroot : ∀ i ∈ suppW w, |y i - x i| ≤ lr_step_cq qbar * s ∧
      (y i ^ 2 + penB 80 ε q K (k + 1) i) * (y i - x i) ^ 2 ≤ 25600 * qbar ^ 2 * ε ^ 2 ∧
      y i ^ 2 + penB 80 ε q K (k + 1) i ≤ lr_step_cY Qb ∧ |y i| ≤ 1 + 80 * Qb := by
    intro i hi
    have hwi := hwP i hi
    have hxy : x i ^ 3 + (penB 80 ε q K (k + 1) i + 80 * (ε * q i (gridT ε k))) * x i =
        y i ^ 3 + penB 80 ε q K (k + 1) i * y i := by
      have e1 := hfoc i hi
      have e2 := hy i hwi
      rw [hpensplit i] at e1
      have hθw : θ * w i ≠ 0 := (mul_pos hθ hwi).ne'
      apply mul_left_cancel₀ hθw
      rw [← e1, e2]
    have hpk : penB 80 ε q K (k + 1) i + 80 * (ε * q i (gridT ε k)) ≤ 80 * Qb := by
      rw [← hpensplit i]; exact hpenQ k i
    exact lr_step_root_bounds (hpen0 _ i) (hq i _) (hqbar i _ htk) hε.le hs0 hs3 (hx1 i)
      (hpenQ (k + 1) i) hpk hxy
  -- (3) the jump exponents (`lr_jump` at `(S ∪ N, k+1)`)
  obtain ⟨E, hE⟩ : ∃ E : Finset V → ℝ, ∀ N, (∑ i ∈ suppW w,
      (phiO θ (w i) (penB 80 ε q K (k + 1) i) (y i + 2 * (xN N i - y i)) -
        phiO θ (w i) (penB 80 ε q K (k + 1) i) (y i) - 2 * (xN N i - y i) * h i) / 2) = E N :=
    ⟨_, fun _ => rfl⟩
  have hLO : ∀ (S' : Finset V) (k' : ℕ),
      LO (clockOf H lam D ε) (pOcc H lam) w θ 80 q K S' k' h =
        Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K k' i) (h i)) *
          tiltMom (clockOf H lam D ε) (pOcc H lam) h S' k' := fun _ _ => rfl
  have hstepA : ∀ N ∈ D.powerset, (clockOf H lam D ε).transProb S k N *
        VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K (S ∪ N) (k + 1) ≤
      Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K (k + 1) i) (h i)) *
        (T N * Real.exp (E N)) := by
    intro N _
    by_cases htp : (clockOf H lam D ε).transProb S k N = 0
    · rw [htp, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hT0 N) (Real.exp_pos _).le)
    · have jump := H_lr_jump H lam D w J q θ 80 h₀ C₁ ε K (k + 1) (S ∪ N) h y hθ hh₀ hlam hw
        hO4 hε.le hε1 (hSN N htp) (fun i => ⟨hpen0 _ i, hjumpcond i⟩) hbox
        (fun i hi => hy i (hwP i hi))
      rw [hLO] at jump
      simp only [hxN] at jump
      rw [hE N] at jump
      have h0 := ClockData.transProb_nonneg hM S k N
      calc (clockOf H lam D ε).transProb S k N *
            VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K (S ∪ N) (k + 1)
          ≤ (clockOf H lam D ε).transProb S k N *
            (Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K (k + 1) i) (h i)) *
              tiltMom (clockOf H lam D ε) (pOcc H lam) h (S ∪ N) (k + 1) * Real.exp (E N)) :=
            mul_le_mul_of_nonneg_left jump h0
        _ = _ := by rw [← hT N]; ring
  have hEle : ∀ N, E N ≤ ∑ i ∈ suppW w, 5 * θ * w i *
      ((y i ^ 2 + penB 80 ε q K (k + 1) i) * (xN N i - y i) ^ 2 + (xN N i - y i) ^ 4) := by
    intro N
    rw [← hE N]
    refine sum_le_sum fun i hi => ?_
    have hwi := hwP i hi
    have := lr_step_quartic H_lr_conj (y := y i) (a := xN N i - y i) hθ hwi (hpen0 (k + 1) i)
    rw [hy i hwi] at this
    exact this
  -- (4) the gain
  have hgain : ∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K k i) (h i) +
      ∑ i ∈ suppW w, θ * w i * (80 * (ε * q i (gridT ε k))) * x i ^ 2 / 2 ≤
      ∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K (k + 1) i) (h i) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hwi := hwP i hi
    have hhi : h i = θ * w i * (x i ^ 3 +
        (penB 80 ε q K (k + 1) i + 80 * (ε * q i (gridT ε k))) * x i) := by
      rw [hfoc i hi, hpensplit i]
    rw [hpensplit i, hhi]
    exact lr_step_gain H_lr_conj hθ hwi (hpen0 _ i) (by have := hq i (gridT ε k); positivity)
  have hVO : VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K S k =
      Real.exp (-∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K k i) (h i)) * T₀ := by
    rw [← hLV, hLO, hT₀]
  -- combination and exponent
  have hcomb := lr_step_comb D (availU H S) w x y (fun i => penB 80 ε q K (k + 1) i) pz xN u T E
    T₀ hθ hQb hε.le hn0 hT3 hs0 hs1 hεs hε2 hs4 hs2 hsm1 hsm0 hw (hpen0 (k + 1))
    (hpenQ (k + 1)) hx1 hxN1 hu1 hroot hT0 hT₀0 hm4 hEle hm1' hm2 hm3 hAv hm5' hO1
  have hfin := lr_step_final_exp (h₀ := h₀) (qbar := qbar) D w x J
    (fun i => penB 80 ε q K (k + 1) i) (fun i => q i (gridT ε k)) pz u hθ hC₁ hQb hε.le hn0
    hs0 hε2 hεs2 hw hJ (hpen0 (k + 1)) (fun i => hq i _) hpz01 hpzs hO4' hO3
  set Ψk := ∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K k i) (h i)
  set Ψ1 := ∑ i ∈ suppW w, phiStarO θ (w i) (penB 80 ε q K (k + 1) i) (h i)
  set G := ∑ i ∈ suppW w, θ * w i * (80 * (ε * q i (gridT ε k))) * x i ^ 2 / 2
  set R := ε * θ * (20 + 80 * C₁) * ∑ i, w i * q i (gridT ε k) * (penB 80 ε q K (k + 1) i + J i) +
    lr_step_C θ h₀ (Fintype.card V : ℝ) (∑ i, w i) Qb qbar * s ^ 4
  set X := 2 * (∑ i ∈ suppW w, 5 * θ * w i * (lr_step_K0 (Fintype.card V : ℝ) Qb qbar * s ^ 4)) +
        ∑ z ∈ D, 2 * ε * pz z * (∑ i ∈ suppW w, 5 * θ * w i *
          (2 * (2 * x i ^ 2 + penB 80 ε q K (k + 1) i) * u z i ^ 2 + 8 * u z i ^ 4 +
            lr_step_K1 (Fintype.card V : ℝ) Qb qbar * s ^ 2)) +
        Real.exp (lr_step_Qmax θ (∑ i, w i) Qb) *
          (ε ^ 2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (2 * h₀ * ∑ i, w i))
  have hXGR : X ≤ G + R := hfin
  calc ∑ N ∈ D.powerset, (clockOf H lam D ε).transProb S k N *
        VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K (S ∪ N) (k + 1)
      ≤ ∑ N ∈ D.powerset, Real.exp (-Ψ1) * (T N * Real.exp (E N)) := sum_le_sum hstepA
    _ = Real.exp (-Ψ1) * ∑ N ∈ D.powerset, T N * Real.exp (E N) := by rw [mul_sum]
    _ ≤ Real.exp (-Ψ1) * (T₀ * Real.exp X) :=
        mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
    _ ≤ Real.exp (-Ψk + -G) * (T₀ * Real.exp (G + R)) := by
        apply mul_le_mul (Real.exp_le_exp.mpr (by linarith)) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXGR) hT₀0
    _ = Real.exp R * (Real.exp (-Ψk) * T₀) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_neg G]
        field_simp
    _ = Real.exp R * VO (clockOf H lam D ε) (pOcc H lam) w θ 80 h₀ q K S k := by rw [hVO]


/-! ### The node -/

/-- **One step of the optimized likelihood ratio** (frozen statement `SCObsNodes.lean:494`, with the
five sub-nodes it may assume as hypotheses, signature of `PlanSigs.lean`). Constants: `A = 80`,
`Cs = 20 + 80 C₁`, `θ₀ = min(h₀/(2(1+80Q̄)), τ³, 1/(320C₁Q̄+1), 1/(10(12+160Q̄)C₁+1))`,
`τ = 1/(1+12C₁h₀^{2/3})`; `C' = lr_step_C θ h₀ |V| (Σw) Q̄ q̄`,
`ε₀ = min(1/(2|V|+2), s₀³)`, `s₀ = 1/(1 + 10θ(Σw)K₁ + 5θ(Σw)K₀)`. -/
theorem lr_step (H_lr_conj : LrConjStmt) (H_lr_taylor : LrTaylorStmt) (H_lr_foc : LrFocStmt) (H_lr_jump : LrJumpStmt) (H_lr_means : LrMeansStmt) {h₀ C₁ Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hQb : 0 ≤ Qb) :
    ∃ A θ₀ Cs : ℝ, 0 < A ∧ 0 < θ₀ ∧ 0 ≤ Cs ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (qbar : ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ J i) → (∀ i t, 0 ≤ q i t) →
        (∀ i t, 0 ≤ t → q i t ≤ qbar) → O4Bounds H lam D w h₀ C₁ J q →
        ∃ C' ε₀ : ℝ, 0 ≤ C' ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : ℕ,
          (∀ i, Qsum ε q K i ≤ Qb) →
          ∀ k < K, ∀ r ∈ (clockOf H lam D ε).recs k, (clockOf H lam D ε).recordProb r ≠ 0 →
            ∑ N ∈ (clockOf H lam D ε).B.powerset, (clockOf H lam D ε).transProb (annSet r) k N *
                VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet (N :: r)) (k + 1) ≤
              Real.exp (stepExp A ε θ Cs C' w J q K k) *
                VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet r) k := by
  -- the constants `θ₀`
  have hh23 : 0 ≤ h₀ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hh₀.le _
  set τ : ℝ := 1 / (1 + 12 * C₁ * h₀ ^ ((2 : ℝ) / 3)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτe : τ * (1 + 12 * C₁ * h₀ ^ ((2 : ℝ) / 3)) = 1 := by
    rw [hτ]; field_simp
  set θ₀ : ℝ := min (h₀ / (2 * (1 + 80 * Qb))) (min (τ ^ 3)
    (min (1 / (320 * C₁ * Qb + 1)) (1 / (10 * (12 + 160 * Qb) * C₁ + 1)))) with hθ₀
  have hθ₀pos : 0 < θ₀ := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨80, θ₀, 20 + 80 * C₁, by norm_num, hθ₀pos, by positivity, ?_⟩
  intro θ hθ hθθ₀ V _ _ H _ lam D w J q qbar hlam hw hJ hq hqbar hO4
  have hθ1 : θ ≤ h₀ / (2 * (1 + 80 * Qb)) := hθθ₀.trans (min_le_left _ _)
  have hθ2 : θ ≤ τ ^ 3 := hθθ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ3 : θ ≤ 1 / (320 * C₁ * Qb + 1) :=
    hθθ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ4 : θ ≤ 1 / (10 * (12 + 160 * Qb) * C₁ + 1) :=
    hθθ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hθ1' : θ * (2 * (1 + 80 * Qb)) ≤ h₀ := (le_div_iff₀ (by positivity)).mp hθ1
  have hθ3' : θ * (320 * C₁ * Qb + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 320 * C₁ * Qb + 1)).mp hθ3; linarith
  have hθ4' : θ * (10 * (12 + 160 * Qb) * C₁ + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * (12 + 160 * Qb) * C₁ + 1)).mp hθ4
    linarith
  have hT1 : θ * (1 + 80 * Qb) < h₀ := by
    have e : θ * (1 + 80 * Qb) = θ * (2 * (1 + 80 * Qb)) / 2 := by ring
    rw [e]; linarith
  have hT2 : 2 * C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * (80 * Qb)) ≤ 1 := by
    have hr : θ ^ ((1 : ℝ) / 3) ≤ τ := by
      have h1 := Real.rpow_le_rpow hθ.le hθ2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : (τ ^ 3) ^ ((1 : ℝ) / 3) = τ := by
        rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hτ0.le (by norm_num)
      rw [h2] at h1; exact h1
    have a1 : 6 * C₁ * h₀ ^ ((2 : ℝ) / 3) * θ ^ ((1 : ℝ) / 3) ≤
        6 * C₁ * h₀ ^ ((2 : ℝ) / 3) * τ := mul_le_mul_of_nonneg_left hr (by positivity)
    have a2 : 6 * C₁ * h₀ ^ ((2 : ℝ) / 3) * τ ≤ 1 / 2 := by
      have e : 6 * C₁ * h₀ ^ ((2 : ℝ) / 3) * τ =
          (τ * (1 + 12 * C₁ * h₀ ^ ((2 : ℝ) / 3)) - τ) / 2 := by ring
      rw [e, hτe]; linarith
    have a3 : 160 * C₁ * Qb * θ ≤ 1 / 2 := by
      have e : 160 * C₁ * Qb * θ = (θ * (320 * C₁ * Qb + 1) - θ) / 2 := by ring
      rw [e]; linarith
    have e : 2 * C₁ * (3 * θ ^ ((1 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) + θ * (80 * Qb)) =
        6 * C₁ * h₀ ^ ((2 : ℝ) / 3) * θ ^ ((1 : ℝ) / 3) + 160 * C₁ * Qb * θ := by ring
    rw [e]; linarith
  have hT3 : 5 * θ * (12 + 160 * Qb) * C₁ ≤ 1 / 2 := by
    have e : 5 * θ * (12 + 160 * Qb) * C₁ = (θ * (10 * (12 + 160 * Qb) * C₁ + 1) - θ) / 2 := by
      ring
    rw [e]; linarith
  -- the data constants `C'`, `ε₀`
  have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have hW0 : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have hK0 := lr_step_K0_nonneg hn0 hQb qbar
  have hK1 := lr_step_K1_nonneg hn0 hQb qbar
  set s₀ : ℝ := 1 / (1 + 10 * θ * (∑ i, w i) * lr_step_K1 (Fintype.card V : ℝ) Qb qbar +
    5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hs₀e : s₀ * (1 + 10 * θ * (∑ i, w i) * lr_step_K1 (Fintype.card V : ℝ) Qb qbar +
      5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar) = 1 := by
    rw [hs₀]; field_simp
  refine ⟨lr_step_C θ h₀ (Fintype.card V : ℝ) (∑ i, w i) Qb qbar,
    min (1 / (2 * (Fintype.card V : ℝ) + 2)) (s₀ ^ 3), ?_, ?_, ?_⟩
  · unfold lr_step_C lr_step_Qmax; positivity
  · exact lt_min (by positivity) (by positivity)
  intro ε hε hεε₀ K hQK k hk r hr hrp
  have hεa : ε ≤ 1 / (2 * (Fintype.card V : ℝ) + 2) := hεε₀.trans (min_le_left _ _)
  have hεb : ε ≤ s₀ ^ 3 := hεε₀.trans (min_le_right _ _)
  have hεa' : ε * (2 * (Fintype.card V : ℝ) + 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hεa
  have hε1 : ε < 1 := by nlinarith
  have hεn : 2 * (Fintype.card V : ℝ) * ε ≤ 1 := by nlinarith
  -- `s = ε^{1/3}`
  have hs0 : 0 ≤ ε ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hε.le _
  have hs3 : (ε ^ ((1 : ℝ) / 3)) ^ 3 = ε := by
    rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hε.le (by norm_num)
  have hs1 : ε ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hε.le hε1.le (by norm_num)
  have hss₀ : ε ^ ((1 : ℝ) / 3) ≤ s₀ := by
    have h1 := Real.rpow_le_rpow hε.le hεb (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h2 : (s₀ ^ 3) ^ ((1 : ℝ) / 3) = s₀ := by
      rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hs₀0.le (by norm_num)
    rw [h2] at h1; exact h1
  have hsmul : ε ^ ((1 : ℝ) / 3) * (1 + 10 * θ * (∑ i, w i) *
      lr_step_K1 (Fintype.card V : ℝ) Qb qbar +
      5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right hss₀ (by positivity)) (le_of_eq hs₀e)
  have ha0 : 0 ≤ 10 * θ * (∑ i, w i) * lr_step_K1 (Fintype.card V : ℝ) Qb qbar *
      ε ^ ((1 : ℝ) / 3) := by positivity
  have hb0 : 0 ≤ 5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar *
      ε ^ ((1 : ℝ) / 3) := by positivity
  have esm : ε ^ ((1 : ℝ) / 3) * (1 + 10 * θ * (∑ i, w i) *
      lr_step_K1 (Fintype.card V : ℝ) Qb qbar +
      5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar) =
      ε ^ ((1 : ℝ) / 3) + 10 * θ * (∑ i, w i) * lr_step_K1 (Fintype.card V : ℝ) Qb qbar *
        ε ^ ((1 : ℝ) / 3) + 5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar *
        ε ^ ((1 : ℝ) / 3) := by ring
  rw [esm] at hsmul
  have hsm1 : 10 * θ * (∑ i, w i) * lr_step_K1 (Fintype.card V : ℝ) Qb qbar *
      ε ^ ((1 : ℝ) / 3) ≤ 1 := by linarith
  have hsm0 : 5 * θ * (∑ i, w i) * lr_step_K0 (Fintype.card V : ℝ) Qb qbar *
      ε ^ ((1 : ℝ) / 3) ≤ 1 := by linarith
  -- the state `S = annSet r`
  have hM : (clockOf H lam D ε).Valid := ⟨hlam, hε.le, hε1.le⟩
  have hS : annSet r ∈ indepSets H univ := (ClockData.annSet_valid hM hrp).1
  have hSN : ∀ N, (clockOf H lam D ε).transProb (annSet r) k N ≠ 0 →
      annSet r ∪ N ∈ indepSets H univ := by
    intro N hN
    have hrl : r.length = k := ClockData.length_of_mem_recs hr
    have hne : (clockOf H lam D ε).recordProb (N :: r) ≠ 0 := by
      rw [ClockData.recordProb_cons hM, hrl]; exact mul_ne_zero hrp hN
    exact (ClockData.annSet_valid hM hne).1
  have key := lr_step_state H_lr_conj H_lr_foc H_lr_jump H_lr_means hh₀ hC₁ hQb hθ hT1 hT2 hT3 H
    lam D w J q qbar hlam hw hJ hq hqbar hO4 hε hε1 hεn hs0 hs1 hs3 hsm1 hsm0 hQK hk (annSet r)
    hS hSN
  have h43 : ε ^ ((4 : ℝ) / 3) = (ε ^ ((1 : ℝ) / 3)) ^ 4 := by
    rw [show ((4 : ℝ) / 3) = ((1 : ℝ) / 3) * ((4 : ℕ) : ℝ) by norm_num, Real.rpow_mul hε.le,
      Real.rpow_natCast]
  unfold stepExp
  rw [h43]
  exact key

/-- The node under the task's name (identical statement). -/
theorem lr_step_proof (H_lr_conj : LrConjStmt) (H_lr_taylor : LrTaylorStmt) (H_lr_foc : LrFocStmt) (H_lr_jump : LrJumpStmt) (H_lr_means : LrMeansStmt) {h₀ C₁ Qb : ℝ} (hh₀ : 0 < h₀) (hC₁ : 0 ≤ C₁) (hQb : 0 ≤ Qb) :
    ∃ A θ₀ Cs : ℝ, 0 < A ∧ 0 < θ₀ ∧ 0 ≤ Cs ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
        (lam : V → ℝ) (D : Finset V) (w J : V → ℝ) (q : V → ℝ → ℝ) (qbar : ℝ),
        (∀ v, 0 ≤ lam v) → (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ J i) → (∀ i t, 0 ≤ q i t) →
        (∀ i t, 0 ≤ t → q i t ≤ qbar) → O4Bounds H lam D w h₀ C₁ J q →
        ∃ C' ε₀ : ℝ, 0 ≤ C' ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : ℕ,
          (∀ i, Qsum ε q K i ≤ Qb) →
          ∀ k < K, ∀ r ∈ (clockOf H lam D ε).recs k, (clockOf H lam D ε).recordProb r ≠ 0 →
            ∑ N ∈ (clockOf H lam D ε).B.powerset, (clockOf H lam D ε).transProb (annSet r) k N *
                VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet (N :: r)) (k + 1) ≤
              Real.exp (stepExp A ε θ Cs C' w J q K k) *
                VO (clockOf H lam D ε) (pOcc H lam) w θ A h₀ q K (annSet r) k :=
  lr_step H_lr_conj H_lr_taylor H_lr_foc H_lr_jump H_lr_means hh₀ hC₁ hQb


end CritFPTAS.SCObs.N
