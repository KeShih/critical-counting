import CritFPTAS.SCAngTree
import CritFPTAS.CritSSM
import CriticalCounting.HardCore.Contraction

/-!
# SC-ANG, part 3: critical SSM on general angle trees (node CRIT-SSM-GEN)

Shared node **CRIT-SSM-GEN** of `reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3:
"`crit_ssm`/`near_fixed_point` generalized: activities ≤ λ_c, pins, roots of degree d+1, critical
recurrence only within the agreement depth, arbitrary values below; plus a two-boundary agreement
form; plus the I_h sandwich."

The main-line `crit_ssm`/`near_fixed_point` (`CritSSM.lean`) are stated for critical
`DeletionTree`s only (G4 check §1.3: "`DeletionTree` requires the **critical** recurrence … at every
live node, at all depths"). Here the tree is abstract: nodes are words over `Fin d`; each node `γ`
of depth `< R` carries its own activity `act γ ∈ [0, λ_c]` and satisfies the angular recursion
`y γ = F_{act γ}(y (γ ++ [0]), …, y (γ ++ [d-1]))`, `F_λ(y) = arsinh(√λ ∏ sech y_i)`
(`CriticalCounting.angF`, reused); the depth-`R` values are arbitrary in the live angle range
`[0, A₀]`, `A₀ = arsinh √λ_c`.

**Encoding of pins and missing slots** (no extra hypothesis needed): a missing or unavailable slot,
and a vacant pin, is a node of activity `0` (its angle is `F_0 = 0`, occupancy `0`); the parent of
an occupied pin is a node of activity `0` (it is vacant, angle `0`), and the pin's own value is then
irrelevant to the root. A root of degree `d+1` is `critSSMGen_root` (any number `k` of subtrees).

Sources:
* `proof/arms.md` (A5): "In either query the directed cavity expansion agrees with the regular
  recursion down to a missing step, an unavailable child, or a noncritical field. … With the earlier
  obstructions replaced by the fixed point, the undetermined depth-`R` inputs change the answer by
  at most `C/√R` by critical angular contraction. Restore the original obstruction inputs up to depth
  `R`. Each row contracts the mean squared change of its inputs by the squared angular gradient bound.
  Hence the change is at most `C√Pr(obstruction by R)`."
* `proof/heat.md:35` ((H4a), two boundaries): "Iterating the resulting scalar inequality gives
  `C/√h`, and a single initial row costs a constant."
* `proof/clocks.md:305` (§6.2): "on the outer branches the minimum and maximum inward messages are
  trapped by iterations of the homogeneous scalar map started at its extreme inputs."
* WI §2 (sandwich, `reports/WI-projection.md:37–38`): "Let a vertex have `h` complete `d`-ary levels
  below it before any pin or dummy. Then its forward probability lies in
  `I_h=[min,max]{f^h(0),f^{h−1}(0)}`, for any pins and any real inputs in `[0,1]`. … the intervals
  are nested, `I_{h+1}⊂I_h`. Their width is `|I_h|≈c_d/√h`."

Reused: `cs_modulus`, `cs_seq`, `cs_seq_bounds`, `cs_seq_rate`, `cs_compare`, `cs_tanh_sq_lip`,
`cs_tanh_y0_sq`, `am_F_const`, `am_ang`, `am_ang_le`, `am_cosh_ang_sq`, `am_tanh_ang` (main line);
`CriticalCounting.angF`, `angF_nonneg`, `angF_le`, `hasDerivAt_angF_line`, `angF_sq_sub_le`
(previous project); `superMean_le`, `pathW_const` (`SCAngTree`).

## Targets (all proved, no hypotheses beyond the displayed ones)
`critSSMGen_agree` (two-boundary agreement, angles), `critSSMGen_near` (critical recurrence only within
depth `R`), `critSSMGen_root` (roots of any degree), `critSSMGen_agree_vac` / `critSSMGen_near_vac`
(vacancy forms generalizing `crit_ssm` / `near_fixed_point`), `critSSMGen_tc` (√ stopped mass),
`critSSMGen_sandwich` with `sand_mem`, `sand_fixed`, `sand_nested`, `sand_width` (the `I_h` sandwich).
Nodes: `angF_sub_le_of_le` (activity monotonicity of increments), `modulus_le`, `rms_le`, `root_lip`,
`ssm_agree_seq`, `angF_ang`, `IsVacTree.range`, `IsVacTree.toAng`, `iter_ang_near`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCAng

open CritFPTAS

/-! ### The angle map with an activity parameter -/

/-- The two critical-activity constants of the two projects agree. -/
lemma lamc_eq_lamC (d : ℕ) : lamc d = CriticalCounting.lamC d := rfl

/-- `am_F` is the previous project's `angF` at `λ_c`. -/
lemma amF_eq_angF {d : ℕ} (y : Fin d → ℝ) : am_F y = CriticalCounting.angF (lamc d) y := by
  unfold am_F CriticalCounting.angF
  rw [prod_inv_distrib]

/-- `arsinh (κ sinh ·)` is `1`-Lipschitz for `0 ≤ κ ≤ 1`. -/
lemma arsinh_mul_sinh_lip {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (a b : ℝ) :
    |Real.arsinh (κ * Real.sinh a) - Real.arsinh (κ * Real.sinh b)| ≤ |a - b| := by
  have hu : ∀ r : ℝ, HasDerivAt (fun r => b + r * (a - b)) (a - b) r := fun r => by
    simpa using ((hasDerivAt_id r).mul_const (a - b)).const_add b
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.arsinh (κ * Real.sinh (b + r * (a - b))))
      ((Real.sqrt (1 + (κ * Real.sinh (b + r * (a - b))) ^ 2))⁻¹ •
        (κ * (Real.cosh (b + r * (a - b)) * (a - b)))) r := fun r =>
    (((Real.hasDerivAt_sinh _).comp r (hu r)).const_mul κ).arsinh
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * |a - b|) |a - b| r := fun r => by
    simpa using (hasDerivAt_id r).mul_const |a - b|
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set u := b + r * (a - b)
    have hS : 0 < Real.sqrt (1 + (κ * Real.sinh u) ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hle : κ * Real.cosh u ≤ Real.sqrt (1 + (κ * Real.sinh u) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ κ * Real.cosh u)]
      apply Real.sqrt_le_sqrt
      have hc := Real.cosh_sq u
      have hk : κ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (Real.sinh u), mul_nonneg (sq_nonneg κ) (sq_nonneg (Real.sinh u))]
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hS), abs_mul, abs_mul,
      abs_of_nonneg hκ0, abs_of_pos (Real.cosh_pos u)]
    calc (Real.sqrt (1 + (κ * Real.sinh u) ^ 2))⁻¹ * (κ * (Real.cosh u * |a - b|))
        = (Real.sqrt (1 + (κ * Real.sinh u) ^ 2))⁻¹ * (κ * Real.cosh u) * |a - b| := by ring
      _ ≤ 1 * |a - b| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [inv_mul_le_iff₀ hS, mul_one]; exact hle
      _ = |a - b| := one_mul _)
  simpa using hcmp

/-- **Activity monotonicity of increments.** For `0 ≤ λ ≤ Λ`, `Λ > 0`, and any inputs,
`|F_λ(y) - F_λ(y')| ≤ |F_Λ(y) - F_Λ(y')|` (G4 check §1.3: "for a row with `λ ≤ λ_c`, non-expansion
follows from C-2 F3 (derivatives only decrease)"). -/
theorem angF_sub_le_of_le {k : ℕ} {lam Λ : ℝ} (hl0 : 0 ≤ lam) (hlΛ : lam ≤ Λ) (hΛ : 0 < Λ)
    (y y' : Fin k → ℝ) :
    |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤
      |CriticalCounting.angF Λ y - CriticalCounting.angF Λ y'| := by
  set κ := Real.sqrt lam / Real.sqrt Λ with hκ
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hκ0 : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) hsΛ.le
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hsΛ]; exact Real.sqrt_le_sqrt hlΛ
  have e : ∀ z : Fin k → ℝ, CriticalCounting.angF lam z =
      Real.arsinh (κ * Real.sinh (CriticalCounting.angF Λ z)) := by
    intro z
    unfold CriticalCounting.angF
    rw [Real.sinh_arsinh, hκ]
    congr 1
    field_simp
  rw [e y, e y']
  exact arsinh_mul_sinh_lip hκ0 hκ1 _ _

/-- **Modulus at activities `≤ λ_c`** (`cs_modulus` transported by `angF_sub_le_of_le`). -/
theorem modulus_le {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ 3 * c * am_A0 d ^ 2 ≤ 1 ∧
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) →
      (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) → (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d →
        (∀ i, |y i - y' i| ≤ b) →
          |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤ b * (1 - c * b ^ 2) := by
  obtain ⟨c, hc, hcA, hmod⟩ := cs_modulus hd
  refine ⟨c, hc, hcA, fun lam hl0 hl y y' hy0 hyA hy0' hyA' b hbA hyb => ?_⟩
  refine le_trans (angF_sub_le_of_le hl0 hl (lamc_pos hd) y y') ?_
  rw [← amF_eq_angF, ← amF_eq_angF]
  exact hmod y y' hy0 hyA hy0' hyA' b hbA hyb

/-- **RMS contraction at activities `≤ λ_c`** (`CriticalCounting.angF_sq_sub_le`, transported):
`(F_λ(y) - F_λ(y'))² ≤ d⁻¹ ∑ (y_i - y'_i)²` for all real inputs. -/
theorem rms_le {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (y y' : Fin d → ℝ) :
    (CriticalCounting.angF lam y - CriticalCounting.angF lam y') ^ 2 ≤
      (∑ i, (y i - y' i) ^ 2) / d := by
  have h1 := angF_sub_le_of_le hl0 hl (lamc_pos hd) y y'
  have h2 := CriticalCounting.angF_sq_sub_le hd y' y
  rw [← lamc_eq_lamC] at h2
  calc (CriticalCounting.angF lam y - CriticalCounting.angF lam y') ^ 2
      = |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ^ 2 := (sq_abs _).symm
    _ ≤ |CriticalCounting.angF (lamc d) y - CriticalCounting.angF (lamc d) y'| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (CriticalCounting.angF (lamc d) y - CriticalCounting.angF (lamc d) y') ^ 2 := sq_abs _
    _ ≤ (∑ i, (y i - y' i) ^ 2) / d := h2

/-- **Root rows of any degree** (`k` slots, e.g. `k = d+1`): `F_λ` is `1`-Lipschitz from `ℓ¹`. -/
theorem root_lip {k : ℕ} {lam : ℝ} (hl0 : 0 ≤ lam) (z z' : Fin k → ℝ) :
    |CriticalCounting.angF lam z - CriticalCounting.angF lam z'| ≤ ∑ i, |z i - z' i| := by
  set δ : Fin k → ℝ := fun i => z i - z' i with hδ
  have hφ := CriticalCounting.hasDerivAt_angF_line lam z' δ
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * ∑ i, |δ i|) (∑ i, |δ i|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (∑ i, |δ i|)
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set P := ∏ i, (Real.cosh (z' i + r * δ i))⁻¹ with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
    set S := Real.sqrt lam * P with hSdef
    have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hP0
    have hR : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hSle : S ≤ Real.sqrt (1 + S ^ 2) :=
      calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
        _ ≤ Real.sqrt (1 + S ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have htb : |∑ i, Real.tanh (z' i + r * δ i) * δ i| ≤ ∑ i, |δ i| := by
      refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have := Real.abs_tanh_lt_one (z' i + r * δ i)
      nlinarith [abs_nonneg (δ i)]
    rw [show (Real.sqrt (1 + (Real.sqrt lam * P) ^ 2))⁻¹ *
        (Real.sqrt lam * (P * -∑ i, Real.tanh (z' i + r * δ i) * δ i)) =
        -((Real.sqrt (1 + S ^ 2))⁻¹ * S * ∑ i, Real.tanh (z' i + r * δ i) * δ i) by
      rw [hSdef]; ring]
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (1 + S ^ 2))⁻¹ * S)]
    have h1 : (Real.sqrt (1 + S ^ 2))⁻¹ * S ≤ 1 := by rw [inv_mul_le_iff₀ hR, mul_one]; exact hSle
    calc (Real.sqrt (1 + S ^ 2))⁻¹ * S * |∑ i, Real.tanh (z' i + r * δ i) * δ i|
        ≤ 1 * ∑ i, |δ i| :=
          mul_le_mul h1 htb (abs_nonneg _) zero_le_one
      _ = ∑ i, |δ i| := one_mul _)
  have e1 : (fun i => z' i + 1 * δ i) = z := by funext i; simp [hδ]
  have e0 : (fun i => z' i + 0 * δ i) = z' := by funext i; simp
  simpa [hδ] using hcmp

/-! ### Angle trees -/

/-- An **angle tree of depth `R`** over `Fin d`: activities in `[0, λ_c]` and the angular recursion
at every node of depth `< R`; arbitrary values in the live range `[0, A₀]` at depth `R`. -/
structure IsAngTree (d R : ℕ) (act y : List (Fin d) → ℝ) : Prop where
  act_nonneg : ∀ γ : List (Fin d), γ.length < R → 0 ≤ act γ
  act_le : ∀ γ : List (Fin d), γ.length < R → act γ ≤ lamc d
  recur : ∀ γ : List (Fin d), γ.length < R →
    y γ = CriticalCounting.angF (act γ) (fun i => y (γ ++ [i]))
  leaf_nonneg : ∀ γ : List (Fin d), γ.length = R → 0 ≤ y γ
  leaf_le : ∀ γ : List (Fin d), γ.length = R → y γ ≤ am_A0 d

lemma angF_le_A0 {d k : ℕ} {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) (y : Fin k → ℝ) :
    CriticalCounting.angF lam y ≤ am_A0 d := by
  refine le_trans (CriticalCounting.angF_le lam y) ?_
  unfold am_A0
  exact Real.arsinh_le_arsinh.2 (Real.sqrt_le_sqrt hl)

lemma IsAngTree.range {d R : ℕ} {act y : List (Fin d) → ℝ} (h : IsAngTree d R act y)
    (γ : List (Fin d)) (hγ : γ.length ≤ R) : 0 ≤ y γ ∧ y γ ≤ am_A0 d := by
  rcases hγ.lt_or_eq with hlt | heq
  · rw [h.recur γ hlt]
    exact ⟨CriticalCounting.angF_nonneg _ _, angF_le_A0 (h.act_nonneg γ hlt) (h.act_le γ hlt) _⟩
  · exact ⟨h.leaf_nonneg γ heq, h.leaf_le γ heq⟩

lemma IsAngTree.shift {d R : ℕ} {act y : List (Fin d) → ℝ} (h : IsAngTree d (R + 1) act y)
    (i : Fin d) : IsAngTree d R (SCAng.shift act i) (SCAng.shift y i) where
  act_nonneg δ hδ := h.act_nonneg (i :: δ) (by simp; omega)
  act_le δ hδ := h.act_le (i :: δ) (by simp; omega)
  recur δ hδ := h.recur (i :: δ) (by simp; omega)
  leaf_nonneg δ hδ := h.leaf_nonneg (i :: δ) (by simp; omega)
  leaf_le δ hδ := h.leaf_le (i :: δ) (by simp; omega)

/-- **Two-boundary agreement, angle form, explicit modulus**: two angle trees with the same
activities through depth `R` have root angles within `cs_seq c A₀ R`. -/
theorem ssm_agree_seq {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (hcA : 3 * c * am_A0 d ^ 2 ≤ 1)
    (hmod : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lamc d → ∀ y y' : Fin d → ℝ, (∀ i, 0 ≤ y i) →
      (∀ i, y i ≤ am_A0 d) → (∀ i, 0 ≤ y' i) → (∀ i, y' i ≤ am_A0 d) → ∀ b : ℝ, b ≤ am_A0 d →
        (∀ i, |y i - y' i| ≤ b) →
          |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤ b * (1 - c * b ^ 2)) :
    ∀ (R : ℕ) (act y y' : List (Fin d) → ℝ), IsAngTree d R act y → IsAngTree d R act y' →
      |y [] - y' []| ≤ cs_seq c (am_A0 d) R := by
  have hA := cs_A0_pos hd
  intro R
  induction R with
  | zero =>
    intro act y y' h h'
    have h1 := h.range [] le_rfl
    have h2 := h'.range [] le_rfl
    show _ ≤ am_A0 d
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | succ R ih =>
    intro act y y' h h'
    have hb := cs_seq_bounds hc hA hcA R
    show _ ≤ cs_seq c (am_A0 d) R * (1 - c * cs_seq c (am_A0 d) R ^ 2)
    rw [h.recur [] (by simp), h'.recur [] (by simp)]
    have hr : ∀ i : Fin d, 0 ≤ y ([] ++ [i]) ∧ y ([] ++ [i]) ≤ am_A0 d := fun i =>
      h.range _ (by simp)
    have hr' : ∀ i : Fin d, 0 ≤ y' ([] ++ [i]) ∧ y' ([] ++ [i]) ≤ am_A0 d := fun i =>
      h'.range _ (by simp)
    refine hmod (act []) (h.act_nonneg [] (by simp)) (h.act_le [] (by simp)) _ _
      (fun i => (hr i).1) (fun i => (hr i).2) (fun i => (hr' i).1) (fun i => (hr' i).2) _ hb.2.1
      fun i => ?_
    exact ih (SCAng.shift act i) (SCAng.shift y i) (SCAng.shift y' i) (h.shift i) (h'.shift i)

/-- **CRIT-SSM-GEN, two-boundary agreement form** (generalizes `crit_ssm`): there is `C` such
that any two angle trees of depth `R` with the same activities (each in `[0, λ_c]`) and arbitrary
range-valid values at depth `R` have root angles within `C/√(R+1)`. -/
theorem critSSMGen_agree {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (act y y' : List (Fin d) → ℝ), IsAngTree d R act y →
      IsAngTree d R act y' → |y [] - y' []| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨c, hc, hcA, hmod⟩ := modulus_le hd
  have hA := cs_A0_pos hd
  refine ⟨Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))), Real.sqrt_nonneg _,
    fun R act y y' h h' => ?_⟩
  exact le_trans (ssm_agree_seq hd hc hcA hmod R act y y' h h') (cs_seq_rate hc hA hcA R)

/-- The constant tree at the critical angle is an angle tree for critical activities. -/
lemma isAngTree_const {d R : ℕ} (hd : 2 ≤ d) {act : List (Fin d) → ℝ}
    (hact : ∀ γ : List (Fin d), γ.length < R → act γ = lamc d) :
    IsAngTree d R act (fun _ => am_y0 d) where
  act_nonneg γ hγ := by rw [hact γ hγ]; exact (lamc_pos hd).le
  act_le γ hγ := by rw [hact γ hγ]
  recur γ hγ := by rw [hact γ hγ, ← amF_eq_angF, am_F_const hd]
  leaf_nonneg _ _ := am_y0_nonneg d
  leaf_le _ _ := am_y0_le_A0 hd

/-- **CRIT-SSM-GEN, near the fixed point** (generalizes `near_fixed_point`): the critical recursion is
required only within depth `R`; the depth-`R` values are arbitrary in `[0, A₀]`. -/
theorem critSSMGen_near {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (act y : List (Fin d) → ℝ), IsAngTree d R act y →
      (∀ γ : List (Fin d), γ.length < R → act γ = lamc d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨C, hC, hag⟩ := critSSMGen_agree hd
  exact ⟨C, hC, fun R act y h hact => hag R act y _ h (isAngTree_const hd hact)⟩

/-- **CRIT-SSM-GEN, roots of any degree** (e.g. `d+1`): if the root has activity `λ ∈ [0, λ_c]` and
`k` subtrees, each pair of which are angle trees with common activities, the root angles differ by
at most `k · C/√(R+1)`. -/
theorem critSSMGen_root {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k R : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ (acts ys ys' : Fin k → List (Fin d) → ℝ), (∀ j, IsAngTree d R (acts j) (ys j)) →
        (∀ j, IsAngTree d R (acts j) (ys' j)) →
          |CriticalCounting.angF lam (fun j => ys j []) -
            CriticalCounting.angF lam (fun j => ys' j [])| ≤ k * (C / Real.sqrt (R + 1)) := by
  obtain ⟨C, hC, hag⟩ := critSSMGen_agree hd
  refine ⟨C, hC, fun k R lam hl0 acts ys ys' h h' => ?_⟩
  refine le_trans (root_lip hl0 _ _) ?_
  calc ∑ j, |ys j [] - ys' j []| ≤ ∑ _j : Fin k, C / Real.sqrt (R + 1) :=
        sum_le_sum fun j _ => hag R (acts j) (ys j) (ys' j) (h j) (h' j)
    _ = k * (C / Real.sqrt (R + 1)) := by simp

/-! ### Vacancy trees (the form of `crit_ssm`) -/

/-- A **vacancy tree of depth `R`**: activities in `[0, λ_c]` and the hard-core recursion
`1/z = 1 + act · ∏ z_child` at every node of depth `< R`; arbitrary vacancies in the live range
`[1/(1+λ_c), 1]` at depth `R`. -/
structure IsVacTree (d R : ℕ) (act z : List (Fin d) → ℝ) : Prop where
  act_nonneg : ∀ γ : List (Fin d), γ.length < R → 0 ≤ act γ
  act_le : ∀ γ : List (Fin d), γ.length < R → act γ ≤ lamc d
  recur : ∀ γ : List (Fin d), γ.length < R → 1 / z γ = 1 + act γ * ∏ i, z (γ ++ [i])
  leaf_ge : ∀ γ : List (Fin d), γ.length = R → 1 / (1 + lamc d) ≤ z γ
  leaf_le : ∀ γ : List (Fin d), γ.length = R → z γ ≤ 1

/-- The hard-core recursion in angles, at any activity `λ ≥ 0` (`am_F_ang` with a parameter). -/
theorem angF_ang {d : ℕ} {lam : ℝ} (hl : 0 ≤ lam) (zc : Fin d → ℝ) (hz0 : ∀ i, 0 < zc i)
    (hz1 : ∀ i, zc i ≤ 1) {z : ℝ} (hrec : 1 / z = 1 + lam * ∏ i, zc i) :
    CriticalCounting.angF lam (fun i => am_ang (zc i)) = am_ang z := by
  unfold CriticalCounting.angF
  beta_reduce
  rw [prod_inv_distrib]
  have hC : (∏ i, Real.cosh (am_ang (zc i))) ^ 2 = (∏ i, zc i)⁻¹ := by
    rw [← prod_pow, prod_congr rfl fun i _ => am_cosh_ang_sq (hz0 i) (hz1 i)]
    simp [one_div, prod_inv_distrib]
  have hnn : 0 ≤ Real.sqrt lam * (∏ i, Real.cosh (am_ang (zc i)))⁻¹ := by
    have : 0 < ∏ i, Real.cosh (am_ang (zc i)) := prod_pos fun i _ => Real.cosh_pos _
    positivity
  have key : (Real.sqrt lam * (∏ i, Real.cosh (am_ang (zc i)))⁻¹) ^ 2 = 1 / z - 1 := by
    rw [mul_pow, Real.sq_sqrt hl, inv_pow, hC, inv_inv, hrec]
    ring
  have : Real.sqrt lam * (∏ i, Real.cosh (am_ang (zc i)))⁻¹ = Real.sqrt (1 / z - 1) := by
    rw [← key, Real.sqrt_sq hnn]
  rw [this]
  rfl

/-- Vacancies of a vacancy tree stay in `[1/(1+λ_c), 1]`. -/
lemma IsVacTree.range {d R : ℕ} (hd : 2 ≤ d) {act z : List (Fin d) → ℝ} (h : IsVacTree d R act z) :
    ∀ γ : List (Fin d), γ.length ≤ R → 1 / (1 + lamc d) ≤ z γ ∧ z γ ≤ 1 := by
  have hl := lamc_pos hd
  have key : ∀ n : ℕ, ∀ γ : List (Fin d), γ.length + n = R →
      1 / (1 + lamc d) ≤ z γ ∧ z γ ≤ 1 := by
    intro n
    induction n with
    | zero => intro γ hγ; exact ⟨h.leaf_ge γ (by omega), h.leaf_le γ (by omega)⟩
    | succ n ih =>
      intro γ hγ
      have hlt : γ.length < R := by omega
      have hc : ∀ i, 1 / (1 + lamc d) ≤ z (γ ++ [i]) ∧ z (γ ++ [i]) ≤ 1 := fun i =>
        ih (γ ++ [i]) (by simp; omega)
      have hc0 : ∀ i, 0 < z (γ ++ [i]) := fun i => lt_of_lt_of_le (by positivity) (hc i).1
      have hP0 : 0 < ∏ i, z (γ ++ [i]) := prod_pos fun i _ => hc0 i
      have hP1 : ∏ i, z (γ ++ [i]) ≤ 1 := prod_le_one₀ (fun i _ => (hc0 i).le) fun i _ => (hc i).2
      have hr := h.recur γ hlt
      have ha0 := h.act_nonneg γ hlt
      have ha1 := h.act_le γ hlt
      have hinv1 : 1 ≤ 1 / z γ := by rw [hr]; nlinarith
      have hinv2 : 1 / z γ ≤ 1 + lamc d := by rw [hr]; nlinarith
      have hz : 0 < z γ := one_div_pos.1 (lt_of_lt_of_le one_pos hinv1)
      constructor
      · rw [div_le_iff₀ hz] at hinv2
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      · rw [le_div_iff₀ hz] at hinv1; linarith
  intro γ hγ
  exact key (R - γ.length) γ (by omega)

/-- Bridge: the angles of a vacancy tree form an angle tree. -/
theorem IsVacTree.toAng {d R : ℕ} (hd : 2 ≤ d) {act z : List (Fin d) → ℝ}
    (h : IsVacTree d R act z) : IsAngTree d R act (fun γ => am_ang (z γ)) where
  act_nonneg := h.act_nonneg
  act_le := h.act_le
  recur γ hγ := by
    have hl := lamc_pos hd
    have hc : ∀ i, 1 / (1 + lamc d) ≤ z (γ ++ [i]) ∧ z (γ ++ [i]) ≤ 1 := fun i =>
      h.range hd (γ ++ [i]) (by simp; omega)
    exact (angF_ang (h.act_nonneg γ hγ) (fun i => z (γ ++ [i]))
      (fun i => lt_of_lt_of_le (by positivity) (hc i).1) (fun i => (hc i).2) (h.recur γ hγ)).symm
  leaf_nonneg γ _ := am_ang_nonneg _
  leaf_le γ hγ := am_ang_le hd (h.leaf_ge γ hγ)

/-- **CRIT-SSM-GEN, vacancy form** (generalizes `crit_ssm` from critical `DeletionTree`s to
activities `≤ λ_c`, pins and arbitrary depth-`R` values). -/
theorem critSSMGen_agree_vac {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (act z z' : List (Fin d) → ℝ), IsVacTree d R act z →
      IsVacTree d R act z' → |z [] - z' []| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨C, hC, hag⟩ := critSSMGen_agree hd
  refine ⟨2 * C, by positivity, fun R act z z' h h' => ?_⟩
  have hang := hag R act _ _ (h.toAng hd) (h'.toAng hd)
  have hr := h.range hd [] (Nat.zero_le _)
  have hr' := h'.range hd [] (Nat.zero_le _)
  have hl := lamc_pos hd
  have hz0 : 0 < z [] := lt_of_lt_of_le (by positivity) hr.1
  have hz0' : 0 < z' [] := lt_of_lt_of_le (by positivity) hr'.1
  have e1 := cs_v_eq hz0 hr.2
  have e2 := cs_v_eq hz0' hr'.2
  have hlip := cs_tanh_sq_lip (am_ang (z' [])) (am_ang (z []))
  rw [abs_sub_comm (am_ang (z' []))] at hlip
  calc |z [] - z' []|
      = |Real.tanh (am_ang (z' [])) ^ 2 - Real.tanh (am_ang (z [])) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (z []) - am_ang (z' [])| := hlip
    _ ≤ 2 * (C / Real.sqrt (R + 1)) := by linarith
    _ = 2 * C / Real.sqrt (R + 1) := by ring

/-- **CRIT-SSM-GEN, vacancy form near the fixed point** (generalizes `near_fixed_point`). -/
theorem critSSMGen_near_vac {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (act z : List (Fin d) → ℝ), IsVacTree d R act z →
      (∀ γ : List (Fin d), γ.length < R → act γ = lamc d) →
        |z [] - qd d| ≤ C / Real.sqrt (R + 1) := by
  obtain ⟨C, hC, hnear⟩ := critSSMGen_near hd
  refine ⟨2 * C, by positivity, fun R act z h hact => ?_⟩
  have hang := hnear R act _ (h.toAng hd) hact
  have hr := h.range hd [] (Nat.zero_le _)
  have hl := lamc_pos hd
  have hz0 : 0 < z [] := lt_of_lt_of_le (by positivity) hr.1
  have e1 := cs_v_eq hz0 hr.2
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have e2 : qd d = 1 - Real.tanh (am_y0 d) ^ 2 := by
    rw [cs_tanh_y0_sq hd]; unfold qd
    have : (d : ℝ) ≠ 0 := by linarith
    field_simp
  have hlip := cs_tanh_sq_lip (am_y0 d) (am_ang (z []))
  rw [abs_sub_comm (am_y0 d)] at hlip
  calc |z [] - qd d|
      = |Real.tanh (am_y0 d) ^ 2 - Real.tanh (am_ang (z [])) ^ 2| := by
        congr 1; linarith
    _ ≤ 2 * |am_ang (z []) - am_y0 d| := hlip
    _ ≤ 2 * (C / Real.sqrt (R + 1)) := by linarith
    _ = 2 * C / Real.sqrt (R + 1) := by ring

/-! ### The √(stopped mass) comparison (TC, restoring obstructions) -/

/-- **TC-RMS** (`arms.md` (A5), `cuts.md` (P7): "Restore the original obstruction inputs up to depth
`R`. Each row contracts the mean squared change of its inputs by the squared angular gradient bound.
Hence the change is at most `C√Pr(obstruction by R)`"). Two angle recursions that share activities
(in `[0, λ_c]`) at every node of depth `< R` below no first discrepancy, agree at depth `R` below no
first discrepancy, and differ by at most `B` at the first discrepancies `S` (a prefix-free set of
nodes of depth `≤ R`), have root angles within `B · √(∑_{σ∈S} d^{-|σ|})`. -/
theorem critSSMGen_tc {d : ℕ} (hd : 2 ≤ d) (R : ℕ) (act y y' : List (Fin d) → ℝ)
    (S : Finset (List (Fin d))) (hS : PrefixFree S) (hSR : ∀ σ ∈ S, σ.length ≤ R)
    (hact : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      0 ≤ act γ ∧ act γ ≤ lamc d)
    (hrec : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y γ = CriticalCounting.angF (act γ) (fun i => y (γ ++ [i])) ∧
        y' γ = CriticalCounting.angF (act γ) (fun i => y' (γ ++ [i])))
    (hleaf : ∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ)
    {B : ℝ} (hB : ∀ σ ∈ S, |y σ - y' σ| ≤ B) :
    |y [] - y' []| ≤ B * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hsup := superMean_le R (fun _ _ => (d : ℝ)⁻¹) (fun γ => (y γ - y' γ) ^ 2) S
    (fun _ _ => (inv_pos.2 hdpos).le) hS hSR
    (fun γ hγ hγS => by
      obtain ⟨h1, h2⟩ := hrec γ hγ hγS
      obtain ⟨ha0, ha⟩ := hact γ hγ hγS
      rw [h1, h2, ← mul_sum]
      have := rms_le hd ha0 ha (fun i => y (γ ++ [i])) (fun i => y' (γ ++ [i]))
      rwa [div_eq_inv_mul] at this)
    (fun γ hγ hγS => by rw [hleaf γ hγ hγS]; simp)
  simp only [pathW_const] at hsup
  have hB0 : ∀ σ ∈ S, 0 ≤ B := fun σ hσ => le_trans (abs_nonneg _) (hB σ hσ)
  have hsq : (y [] - y' []) ^ 2 ≤ B ^ 2 * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length := by
    refine le_trans hsup ?_
    rw [mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    have h1 : (y σ - y' σ) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB σ hσ) 2
    have h2 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ σ.length := by positivity
    nlinarith
  by_cases hSe : S = ∅
  · subst hSe
    simp at hsq
    have : y [] - y' [] = 0 := by nlinarith [sq_nonneg (y [] - y' [])]
    rw [this, abs_zero]; simp
  obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.2 hSe
  have hB0' := hB0 σ₀ hσ₀
  have hM0 : 0 ≤ ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length := sum_nonneg fun σ _ => by positivity
  calc |y [] - y' []| = Real.sqrt ((y [] - y' []) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (B ^ 2 * ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := Real.sqrt_le_sqrt hsq
    _ = B * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB0']

/-! ### The interval sandwich `I_h` -/

/-- The scalar forward map at criticality: the occupancy of a vertex whose `d` children all have
occupancy `x`, `f(x) = λ_c (1-x)^d / (1 + λ_c (1-x)^d)`. -/
def fwd (d : ℕ) (x : ℝ) : ℝ := lamc d * (1 - x) ^ d / (1 + lamc d * (1 - x) ^ d)

/-- The forward occupancy of a vertex with child occupancies `q` at activity `lam`. -/
def fwdV {d : ℕ} (lam : ℝ) (q : Fin d → ℝ) : ℝ :=
  lam * (∏ i, (1 - q i)) / (1 + lam * ∏ i, (1 - q i))

/-- The sandwich interval `I_h = [min, max]{f^h(0), f^{h-1}(0)}` (WI §2). -/
def sandI (d h : ℕ) : Set ℝ := Set.uIcc ((fwd d)^[h] 0) ((fwd d)^[h - 1] 0)

/-- A **critical occupancy tree with `h` complete levels**: the critical forward recursion at every
node of depth `< h`, arbitrary occupancies in `[0,1]` at depth `h` (pins included). -/
structure IsCritOccTree (d h : ℕ) (q : List (Fin d) → ℝ) : Prop where
  recur : ∀ γ : List (Fin d), γ.length < h → q γ = fwdV (lamc d) (fun i => q (γ ++ [i]))
  leaf_nonneg : ∀ γ : List (Fin d), γ.length = h → 0 ≤ q γ
  leaf_le : ∀ γ : List (Fin d), γ.length = h → q γ ≤ 1

lemma IsCritOccTree.shift {d h : ℕ} {q : List (Fin d) → ℝ} (hq : IsCritOccTree d (h + 1) q)
    (i : Fin d) : IsCritOccTree d h (SCAng.shift q i) where
  recur δ hδ := hq.recur (i :: δ) (by simp; omega)
  leaf_nonneg δ hδ := hq.leaf_nonneg (i :: δ) (by simp; omega)
  leaf_le δ hδ := hq.leaf_le (i :: δ) (by simp; omega)

lemma fwd_eq {d : ℕ} (x : ℝ) : fwd d x = fwdV (lamc d) (fun _ : Fin d => x) := by
  unfold fwd fwdV; rw [prod_const, card_univ, Fintype.card_fin]

lemma ratio_mono {lam u u' : ℝ} (hl : 0 ≤ lam) (hu : 0 ≤ u) (huu : u ≤ u') :
    lam * u / (1 + lam * u) ≤ lam * u' / (1 + lam * u') := by
  have h1 : 0 ≤ lam * u := mul_nonneg hl hu
  have h2 : lam * u ≤ lam * u' := mul_le_mul_of_nonneg_left huu hl
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma fwdV_anti {d : ℕ} {lam : ℝ} (hl : 0 ≤ lam) {q q' : Fin d → ℝ} (h0 : ∀ i, 0 ≤ q i)
    (hqq : ∀ i, q i ≤ q' i) (h1 : ∀ i, q' i ≤ 1) : fwdV lam q' ≤ fwdV lam q := by
  unfold fwdV
  exact ratio_mono hl (prod_nonneg fun i _ => by linarith [h1 i])
    (prod_le_prod₀ (fun i _ => by linarith [h1 i]) fun i _ => by linarith [hqq i])

lemma fwd_anti {d : ℕ} (hd : 2 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    fwd d y ≤ fwd d x := by
  rw [fwd_eq, fwd_eq]
  exact fwdV_anti (lamc_pos hd).le (fun _ => hx) (fun _ => hxy) (fun _ => hy)

lemma fwd_nonneg {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ≤ 1) : 0 ≤ fwd d x := by
  have := lamc_pos hd
  have : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
  unfold fwd; positivity

lemma fwd_le_one {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ≤ 1) : fwd d x ≤ 1 := by
  have := lamc_pos hd
  have : 0 ≤ (1 - x) ^ d := pow_nonneg (by linarith) d
  unfold fwd; rw [div_le_one (by positivity)]; linarith

lemma fwd_one {d : ℕ} (hd : 2 ≤ d) : fwd d 1 = 0 := by
  unfold fwd; simp [zero_pow (by omega : d ≠ 0)]

lemma iter_mem {d : ℕ} (hd : 2 ≤ d) : ∀ k : ℕ, 0 ≤ (fwd d)^[k] 0 ∧ (fwd d)^[k] 0 ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have := iter_mem hd k
    exact ⟨fwd_nonneg hd this.2, fwd_le_one hd this.2⟩

lemma fwdV_mem_uIcc {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    {q : Fin d → ℝ} (hq : ∀ i, q i ∈ Set.uIcc a b) :
    fwdV (lamc d) q ∈ Set.uIcc (fwd d a) (fwd d b) := by
  have hl := (lamc_pos hd).le
  rcases le_total a b with hab | hab
  · have hq' : ∀ i, a ≤ q i ∧ q i ≤ b := fun i => by
      have := hq i; rwa [Set.uIcc_of_le hab] at this
    rw [Set.uIcc_of_ge (fwd_anti hd ha.1 hab hb.2), fwd_eq, fwd_eq]
    exact ⟨fwdV_anti hl (fun i => le_trans ha.1 (hq' i).1) (fun i => (hq' i).2) (fun _ => hb.2),
      fwdV_anti hl (fun _ => ha.1) (fun i => (hq' i).1) (fun i => le_trans (hq' i).2 hb.2)⟩
  · have hq' : ∀ i, b ≤ q i ∧ q i ≤ a := fun i => by
      have := hq i; rwa [Set.uIcc_of_ge hab] at this
    rw [Set.uIcc_of_le (fwd_anti hd hb.1 hab ha.2), fwd_eq, fwd_eq]
    exact ⟨fwdV_anti hl (fun i => le_trans hb.1 (hq' i).1) (fun i => (hq' i).2) (fun _ => ha.2),
      fwdV_anti hl (fun _ => hb.1) (fun i => (hq' i).1) (fun i => le_trans (hq' i).2 ha.2)⟩

lemma fwd_mem_uIcc {d : ℕ} (hd : 2 ≤ d) {a b x : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hx : x ∈ Set.uIcc a b) : fwd d x ∈ Set.uIcc (fwd d a) (fwd d b) := by
  have := fwdV_mem_uIcc hd ha hb (q := fun _ : Fin d => x) fun _ => hx
  rwa [← fwd_eq] at this

lemma fwd_def {d : ℕ} (x : ℝ) : fwd d x = lamc d * (1 - x) ^ d / (1 + lamc d * (1 - x) ^ d) := rfl

lemma iter_succ' {d : ℕ} (k : ℕ) : fwd d ((fwd d)^[k] 0) = (fwd d)^[k + 1] 0 :=
  (Function.iterate_succ_apply' (fwd d) k 0).symm

lemma sandI_one {d : ℕ} : sandI d 1 = Set.uIcc (fwd d 0) 0 := by
  simp [sandI]

lemma sandI_succ {d h : ℕ} : sandI d (h + 1) = Set.uIcc ((fwd d)^[h + 1] 0) ((fwd d)^[h] 0) := by
  simp [sandI]

/-- **Sandwich membership**: the root of a critical occupancy tree with `h ≥ 1` complete levels lies
in `I_h`, whatever the depth-`h` inputs in `[0,1]`. -/
theorem sand_mem {d : ℕ} (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) {q : List (Fin d) → ℝ}
    (hq : IsCritOccTree d h q) : q [] ∈ sandI d h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  clear hh
  induction k generalizing q with
  | zero =>
    have := fwdV_mem_uIcc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (q := fun i => q ([] ++ [i])) fun i => by
        rw [Set.uIcc_of_le zero_le_one]
        exact ⟨hq.leaf_nonneg _ (by simp), hq.leaf_le _ (by simp)⟩
    rw [fwd_one hd] at this
    rw [sandI_one, hq.recur [] (by simp)]
    exact this
  | succ k ih =>
    have := fwdV_mem_uIcc hd (iter_mem hd (k + 1)) (iter_mem hd k)
      (q := fun i => q ([] ++ [i])) fun i => by
        have := ih (hq.shift i)
        rw [sandI_succ] at this
        simpa [SCAng.shift] using this
    rw [iter_succ' (k + 1), iter_succ' k] at this
    rw [sandI_succ, hq.recur [] (by simp)]
    exact this

/-- **The neutral occupancy `1/d` lies in every `I_h`.** -/
theorem sand_fixed {d : ℕ} (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) : (1 / d : ℝ) ∈ sandI d h := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hl := lamc_pos hd
  have hq := qd_pos hd
  have hq1 := qd_lt_one hd
  have hkey := lamc_mul_qd_pow hd
  have hqv : (1 : ℝ) - 1 / d = qd d := by unfold qd; field_simp
  have hfix : fwd d (1 / d) = 1 / d := by
    rw [fwd_def, hqv, hkey]
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring_nf; exact mul_inv_cancel₀ hd0
  have hmem : 0 ≤ (1 / d : ℝ) ∧ (1 / d : ℝ) ≤ 1 := ⟨by positivity, by
    rw [div_le_one (by linarith)]; linarith⟩
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  clear hh
  induction k with
  | zero =>
    rw [sandI_one, Set.uIcc_of_ge (fwd_nonneg hd (by norm_num : (0 : ℝ) ≤ 1))]
    refine ⟨hmem.1, ?_⟩
    have hqd : qd d ^ d ≤ 1 := pow_le_one₀ hq.le hq1.le
    have h1 : 1 / ((d : ℝ) - 1) ≤ lamc d := by rw [← hkey]; nlinarith
    rw [fwd_def]
    simp only [sub_zero, one_pow, mul_one]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    rw [div_le_iff₀ (by linarith)] at h1
    nlinarith
  | succ k ih =>
    have := fwd_mem_uIcc hd (iter_mem hd (k + 1)) (iter_mem hd k) (by rw [sandI_succ] at ih; exact ih)
    rw [hfix, iter_succ' (k + 1), iter_succ' k] at this
    rw [sandI_succ]; exact this

/-- **Nesting** `I_{h+1} ⊆ I_h`. -/
theorem sand_nested {d : ℕ} (hd : 2 ≤ d) {h : ℕ} (hh : 1 ≤ h) : sandI d (h + 1) ⊆ sandI d h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  clear hh
  induction k with
  | zero =>
    rw [sandI_one, sandI_succ]
    refine Set.uIcc_subset_uIcc ?_ (by simp)
    have := fwd_mem_uIcc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (x := fwd d 0)
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨fwd_nonneg hd zero_le_one, fwd_le_one hd zero_le_one⟩)
    rw [fwd_one hd] at this
    simpa using this
  | succ k ih =>
    rw [sandI_succ, sandI_succ]
    refine Set.uIcc_subset_uIcc ?_ (by simp)
    have hmem : (fwd d)^[k + 1 + 1] 0 ∈ sandI d (k + 1) := ih (by rw [sandI_succ]; simp)
    rw [sandI_succ] at hmem
    have := fwd_mem_uIcc hd (iter_mem hd (k + 1)) (iter_mem hd k) hmem
    rw [iter_succ' (k + 1 + 1), iter_succ' (k + 1), iter_succ' k] at this
    exact this

/-- The angles of the scalar iterates approach the critical angle at the modulus rate. -/
theorem iter_ang_near {d : ℕ} (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ 3 * c * am_A0 d ^ 2 ≤ 1 ∧
    ∀ k : ℕ, |am_ang (1 - (fwd d)^[k] 0) - am_y0 d| ≤ cs_seq c (am_A0 d) k := by
  obtain ⟨c, hc, hcA, hmod⟩ := cs_modulus hd
  have hA := cs_A0_pos hd
  have hl := lamc_pos hd
  refine ⟨c, hc, hcA, ?_⟩
  -- vacancies of the iterates stay in the live range
  have hvac : ∀ k : ℕ, 1 / (1 + lamc d) ≤ 1 - (fwd d)^[k] 0 ∧ 1 - (fwd d)^[k] 0 ≤ 1 := by
    intro k
    have hm := iter_mem hd k
    refine ⟨?_, by linarith [hm.1]⟩
    cases k with
    | zero => simp; exact inv_le_one_of_one_le₀ (by linarith)
    | succ k =>
      rw [Function.iterate_succ_apply']
      have hk := iter_mem hd k
      have h1 : fwd d ((fwd d)^[k] 0) ≤ fwd d 0 := fwd_anti hd le_rfl hk.1 hk.2
      have h2 : fwd d 0 = lamc d / (1 + lamc d) := by unfold fwd; simp
      rw [h2] at h1
      have : 1 - lamc d / (1 + lamc d) = 1 / (1 + lamc d) := by field_simp; ring
      linarith
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, sub_zero, am_ang_one, zero_sub, abs_neg]
    rw [abs_of_nonneg (am_y0_nonneg d)]
    exact am_y0_le_A0 hd
  | succ k ih =>
    obtain ⟨hb0, hbA, -⟩ := cs_seq_bounds hc hA hcA k
    show _ ≤ cs_seq c (am_A0 d) k * (1 - c * cs_seq c (am_A0 d) k ^ 2)
    set v := 1 - (fwd d)^[k] 0 with hv
    have hvk := hvac k
    have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hvk.1
    have hrec : 1 / (1 - (fwd d)^[k + 1] 0) = 1 + lamc d * ∏ _i : Fin d, v := by
      rw [Function.iterate_succ_apply', prod_const, card_univ, Fintype.card_fin, fwd_def, ← hv]
      have : 0 ≤ v ^ d := pow_nonneg hv0.le d
      field_simp
      ring
    have hF := am_F_ang hd (fun _ : Fin d => v) (fun _ => hv0) (fun _ => hvk.2) hrec
    rw [← hF, ← am_F_const hd]
    exact hmod _ _ (fun _ => am_ang_nonneg _) (fun _ => am_ang_le hd hvk.1)
      (fun _ => am_y0_nonneg d) (fun _ => am_y0_le_A0 hd) _ hbA (fun _ => ih)

/-- **Width** `|I_h| ≤ C/√h`. -/
theorem sand_width {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, 1 ≤ h →
      |(fwd d)^[h] 0 - (fwd d)^[h - 1] 0| ≤ C / Real.sqrt h := by
  obtain ⟨c, hc, hcA, hnear⟩ := iter_ang_near hd
  have hA := cs_A0_pos hd
  have hl := lamc_pos hd
  set K := Real.sqrt (max (am_A0 d ^ 2) (1 / (2 * c))) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- each iterate is within 2K/√(k+1) of 1/d
  have hocc : ∀ k : ℕ, |(fwd d)^[k] 0 - 1 / d| ≤ 2 * K / Real.sqrt (k + 1) := by
    intro k
    have hm := iter_mem hd k
    set v := 1 - (fwd d)^[k] 0 with hv
    have hv1 : v ≤ 1 := by linarith [hm.1]
    have hv0 : 0 < v := by
      cases k with
      | zero => simp [hv]
      | succ k =>
        have : (fwd d)^[k + 1] 0 < 1 := by
          rw [Function.iterate_succ_apply']
          have hk := iter_mem hd k
          have : 0 ≤ (1 - (fwd d)^[k] 0) ^ d := pow_nonneg (by linarith [hk.2]) d
          rw [fwd_def, div_lt_one (by positivity)]; linarith
        linarith
    have e1 := cs_v_eq hv0 hv1
    have e2 : (1 / d : ℝ) = Real.tanh (am_y0 d) ^ 2 := (cs_tanh_y0_sq hd).symm
    have hlip := cs_tanh_sq_lip (am_ang v) (am_y0 d)
    have hrate := cs_seq_rate hc hA hcA k
    have hn := hnear k
    rw [← hv] at hn
    calc |(fwd d)^[k] 0 - 1 / d| = |Real.tanh (am_ang v) ^ 2 - Real.tanh (am_y0 d) ^ 2| := by
          rw [e2]; congr 1; linarith
      _ ≤ 2 * |am_ang v - am_y0 d| := hlip
      _ ≤ 2 * (K / Real.sqrt (k + 1)) := by linarith
      _ = 2 * K / Real.sqrt (k + 1) := by ring
  refine ⟨4 * K, by positivity, fun h hh => ?_⟩
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  have h1 := hocc h
  have h2 := hocc (h - 1)
  have e : ((h - 1 : ℕ) : ℝ) + 1 = h := by
    rw [Nat.cast_sub hh]; ring
  rw [e] at h2
  have h3 : 2 * K / Real.sqrt (h + 1) ≤ 2 * K / Real.sqrt h :=
    div_le_div_of_nonneg_left (by positivity) hs (Real.sqrt_le_sqrt (by linarith))
  calc |(fwd d)^[h] 0 - (fwd d)^[h - 1] 0|
      ≤ |(fwd d)^[h] 0 - 1 / d| + |(fwd d)^[h - 1] 0 - 1 / d| := by
        rw [abs_sub_comm ((fwd d)^[h - 1] 0)]; exact abs_sub_le _ _ _
    _ ≤ 2 * K / Real.sqrt h + 2 * K / Real.sqrt h := by linarith
    _ = 4 * K / Real.sqrt h := by ring

/-- The neutral occupancy is the fixed point of the scalar forward map: `f(1/d) = 1/d`. -/
lemma fwd_fixed {d : ℕ} (hd : 2 ≤ d) : fwd d (1 / d) = 1 / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hkey := lamc_mul_qd_pow hd
  have hqv : (1 : ℝ) - 1 / d = qd d := by unfold qd; field_simp
  rw [fwd_def, hqv, hkey]
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring_nf; exact mul_inv_cancel₀ hd0

/-- **Non-vacuity witness**: the critical regular tree (all occupancies `1/d`) is a critical
occupancy tree with any number of complete levels. -/
theorem isCritOccTree_crit {d : ℕ} (hd : 2 ≤ d) (h : ℕ) :
    IsCritOccTree d h (fun _ => (1 / d : ℝ)) where
  recur _ _ := by rw [← fwd_eq, fwd_fixed hd]
  leaf_nonneg _ _ := by positivity
  leaf_le _ _ := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by linarith)]; linarith

/-- **Non-vacuity witness**: the critical regular tree (all vacancies `q = (d-1)/d`, all activities
`λ_c`) is a vacancy tree of every depth. -/
theorem isVacTree_crit {d : ℕ} (hd : 2 ≤ d) (R : ℕ) :
    IsVacTree d R (fun _ => lamc d) (fun _ => qd d) where
  act_nonneg _ _ := (lamc_pos hd).le
  act_le _ _ := le_rfl
  recur _ _ := by
    have hfix := fixed_point hd
    have hl := lamc_pos hd
    have hq := qd_pos hd
    rw [prod_const, card_univ, Fintype.card_fin]
    calc 1 / qd d = 1 / (1 / (1 + lamc d * qd d ^ d)) := by rw [hfix]
      _ = 1 + lamc d * qd d ^ d := one_div_one_div _
  leaf_ge _ _ := by
    have hfix := fixed_point hd
    have hl := lamc_pos hd
    have hq := qd_pos hd
    have hq1 := qd_lt_one hd
    have hqd : qd d ^ d ≤ 1 := pow_le_one₀ hq.le hq1.le
    calc 1 / (1 + lamc d) ≤ 1 / (1 + lamc d * qd d ^ d) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = qd d := hfix
  leaf_le _ _ := (qd_lt_one hd).le

/-- **CRIT-SSM-GEN, the `I_h` sandwich** (WI §2), in the form used by (K1), (K5), WN (B3): for every
`r > 0` there is `h₀` such that for all `h ≥ h₀`, the root of every critical occupancy tree with
`h` complete levels lies within `r` of the neutral occupancy `1/d`. -/
theorem critSSMGen_sandwich {d : ℕ} (hd : 2 ≤ d) :
    ∀ r : ℝ, 0 < r → ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h → ∀ q : List (Fin d) → ℝ,
      IsCritOccTree d h q → |q [] - 1 / d| < r := by
  obtain ⟨C, hC, hw⟩ := sand_width hd
  intro r hr
  -- choose h₀ with C/√h₀ < r
  obtain ⟨h₀, hh₀⟩ := exists_nat_gt ((C / r) ^ 2)
  refine ⟨h₀ + 1, le_add_self, fun h hh q hq => ?_⟩
  have hh1 : 1 ≤ h := le_trans le_add_self hh
  have hm := sand_mem hd hh1 hq
  have hf := sand_fixed hd hh1 (d := d)
  have hdiam : ∀ a ∈ sandI d h, ∀ b ∈ sandI d h,
      |a - b| ≤ |(fwd d)^[h] 0 - (fwd d)^[h - 1] 0| := fun a ha b hb => by
    have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hb ha)
    rwa [abs_sub_comm ((fwd d)^[h - 1] 0)] at this
  refine lt_of_le_of_lt (hdiam _ hm _ hf) (lt_of_le_of_lt (hw h hh1) ?_)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
  have hsq : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  rw [div_lt_iff₀ hsq]
  have h1 : (C / r) ^ 2 < h := by
    have : ((h₀ : ℕ) : ℝ) ≤ h := by exact_mod_cast le_trans (Nat.le_succ h₀) hh
    linarith
  have h2 : C / r < Real.sqrt h := by
    rw [← Real.sqrt_sq (div_nonneg hC hr.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rw [div_lt_iff₀ hr] at h2
  linarith

end CritFPTAS.SCAng
