import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [A7-PREF] `a7_pref`: proof (`N.a7_pref_proof`, the frozen type `A7PrefStmt d`)

arms.md:132–133: "Split at the first violation `v`, with `a=r(v)`, `s=r−a`. The squared product to
just before `v`, including the edge entering it at bounded cost, is at most
`C d^{−2a}exp(Cε₀Σ_{u⪯v}t(u))` by (A6). This remains true at a root violation by boundedness."
Frozen statement: `A7PrefStmt` (`SCArmsDefsPlan.lean:451`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a7_pref`
(`SCArmsSubNodes.lean:107`, sha256 `7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`).

The proof needs no `may_assume` input: `N.a7_pref_proof` has only `2 ≤ d`. The plan signature
`N.a7_pref` (with the binder `H_a6_alg : A6Stmt d`) is provided as well and is defined as
`a7_pref_proof hd` (the binder is unused).

**Proof.** Write `a = r(v)`, `w_k = armAt v k` (`w_0 = v`, `w_a` the root), `q_k = p(w_k)` (the
occupancies of `J`). All activities lie in `[0, λ_c]` (`a7_pref_act`), so every occupancy (of `J` and
of the exterior law) lies in `[0, P̄]`, `P̄ = 1 − 1/(1+λ_c) < 1` (`a7_pref_occ_le`, from the vacancy
bound `SCGen.vacf_bounds`). If `a = 0`, `g_v = 1`. If `a = m+1`, the exact identity
(`a7_pref_prod_id`, a rearrangement of (A6)(i) that needs no lower bound on occupancies)
`g_v² = q_0 q_a(1−q_a)/((1−q_0)(1−q_1)²) · ∏_{1≤k<a} a_k²`, `a_k = q_k/(1−q_{k+1})`,
bounds the prefactor by `(1−P̄)^{−3}` (this is the failing first factor `a_0` and the edge entering
`v`, "at bounded cost"). For `1 ≤ k < a`, `w_k ≠ v` passes (A7), `w_k ∉ X` and its parent is `w_{k+1}`
(`a7_pref_arm_depth`, `a7_pref_parent`), so by the ratio comparison (A6)(ii) (`a7_pref_ratio`, a copy
of `a6_ratio`) `|a_k − 1/d| ≤ B_0(w_k) + C_r B_1(w_k) ≤ (1+C_r) ε₀((1+r)^{−U} + t(w_k))`, and
`a_k² ≤ d^{−2} exp(2d|a_k − 1/d|)` (`a7_pref_sq_le`, from `1 + x ≤ eˣ`). Summing,
`Σ_{1≤k<a}(1+r)^{−U} ≤ a(1+r)^{−U} ≤ 1` (as `a ≤ r`) and `Σ_{1≤k<a} t(w_k) ≤ Σ_{u∈Γ_v} t(u)` (the
`w_k` are distinct, `a7_pref_sum_armSet`). With `ε₀ ≤ ε₁ = 1`, the constant
`C = (1−P̄)^{−3} d² e^{2d(1+C_r)} + 2d(1+C_r) + 1` works.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SCForest

/-! ## Elementary bounds -/

/-- (A6)(ii), the ratio comparison with bounded vacancy denominators: a verbatim copy of
`SCArms.a6_ratio` (`SCArmsN_a6_alg.lean`), renamed so that the two node files can be imported
together. -/
theorem a7_pref_ratio (d : ℕ) (Pb : ℝ) (hPb : Pb < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y x0 y0 : ℝ, 0 ≤ x → x ≤ Pb → 0 ≤ y → y ≤ Pb →
      0 ≤ x0 → x0 ≤ Pb → 0 ≤ y0 → y0 ≤ Pb →
        |x / (1 - y) - 1 / d| ≤ |x0 / (1 - y0) - 1 / d| + C * (|x - x0| + |y - y0|) := by
  have hq : 0 < 1 - Pb := by linarith
  refine ⟨1 / (1 - Pb) + 1 / (1 - Pb) ^ 2, by positivity,
    fun x y x0 y0 hx0 hx1 hy0 hy1 hx00 hx01 hy00 hy01 => ?_⟩
  have he : 1 - Pb ≤ 1 - y := by linarith
  have he0 : 1 - Pb ≤ 1 - y0 := by linarith
  have hepos : 0 < 1 - y := by linarith
  have he0pos : 0 < 1 - y0 := by linarith
  have hid : x / (1 - y) - x0 / (1 - y0) =
      (x - x0) / (1 - y) + x0 * (y - y0) / ((1 - y) * (1 - y0)) := by
    field_simp
    ring
  have h1 : |(x - x0) / (1 - y)| ≤ |x - x0| / (1 - Pb) := by
    rw [abs_div, abs_of_pos hepos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hq he
  have h2 : |x0 * (y - y0) / ((1 - y) * (1 - y0))| ≤ |y - y0| / (1 - Pb) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hx00, abs_of_pos (mul_pos hepos he0pos),
      div_le_div_iff₀ (mul_pos hepos he0pos) (by positivity)]
    have hprod : (1 - Pb) ^ 2 ≤ (1 - y) * (1 - y0) := by nlinarith
    have hx1' : x0 ≤ 1 := by linarith
    have ha := abs_nonneg (y - y0)
    calc x0 * |y - y0| * (1 - Pb) ^ 2 ≤ 1 * |y - y0| * (1 - Pb) ^ 2 := by gcongr
      _ ≤ |y - y0| * ((1 - y) * (1 - y0)) := by nlinarith
  have h3 : |x / (1 - y) - x0 / (1 - y0)| ≤ |x - x0| / (1 - Pb) + |y - y0| / (1 - Pb) ^ 2 := by
    rw [hid]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have h4 : |x / (1 - y) - 1 / d| ≤ |x0 / (1 - y0) - 1 / d| + |x / (1 - y) - x0 / (1 - y0)| := by
    have := abs_add_le (x0 / (1 - y0) - 1 / d) (x / (1 - y) - x0 / (1 - y0))
    rw [show x0 / (1 - y0) - 1 / d + (x / (1 - y) - x0 / (1 - y0)) = x / (1 - y) - 1 / d by ring]
      at this
    exact this
  have h5 : |x - x0| / (1 - Pb) + |y - y0| / (1 - Pb) ^ 2 ≤
      (1 / (1 - Pb) + 1 / (1 - Pb) ^ 2) * (|x - x0| + |y - y0|) := by
    have hA := abs_nonneg (x - x0)
    have hB := abs_nonneg (y - y0)
    have hc1 : 0 ≤ 1 / (1 - Pb) := by positivity
    have hc2 : 0 ≤ 1 / (1 - Pb) ^ 2 := by positivity
    have e1 : |x - x0| / (1 - Pb) = 1 / (1 - Pb) * |x - x0| := by ring
    have e2 : |y - y0| / (1 - Pb) ^ 2 = 1 / (1 - Pb) ^ 2 * |y - y0| := by ring
    rw [e1, e2]
    nlinarith [mul_nonneg hc2 hA, mul_nonneg hc1 hB]
  linarith

/-- `x² ≤ d^{−2} exp(2d|x − 1/d|)` for `x ≥ 0` ("`(d a_k)² ≤ exp(2d|a_k − 1/d|)`"), from
`1 + y ≤ e^y`. -/
theorem a7_pref_sq_le {d : ℕ} (hd0 : (0 : ℝ) < d) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ ((d : ℝ)⁻¹) ^ 2 * Real.exp (2 * d * |x - 1 / d|) := by
  have h1 : (d : ℝ) * x ≤ Real.exp (d * |x - 1 / d|) := by
    have h2 : (d : ℝ) * (x - 1 / d) ≤ d * |x - 1 / d| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hd0.le
    have h3 : (d : ℝ) * (x - 1 / d) + 1 = d * x := by
      rw [mul_sub, mul_one_div_cancel hd0.ne']; ring
    calc (d : ℝ) * x = d * (x - 1 / d) + 1 := h3.symm
      _ ≤ Real.exp (d * (x - 1 / d)) := Real.add_one_le_exp _
      _ ≤ Real.exp (d * |x - 1 / d|) := Real.exp_le_exp.2 h2
  have h4 : ((d : ℝ) * x) ^ 2 ≤ Real.exp (d * |x - 1 / d|) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hd0.le hx) h1 2
  have h5 : Real.exp (d * |x - 1 / d|) ^ 2 = Real.exp (2 * d * |x - 1 / d|) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h6 : x ^ 2 = ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * x) ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow, one_mul]
  rw [h6, ← h5]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The exact product identity behind (A6)(i), in the form that needs no lower bound on the
occupancies: for `a = m + 1`,
`∏_{k<a} q_k q_{k+1}/((1−q_k)(1−q_{k+1})) = q_0 q_a(1−q_a)/((1−q_0)(1−q_1)²) · ∏_{1≤k<a} a_k²`,
`a_k = q_k/(1−q_{k+1})`. -/
theorem a7_pref_prod_id (q : ℕ → ℝ) (hq : ∀ k, q k < 1) (m : ℕ) :
    ∏ k ∈ range (m + 1), q k * q (k + 1) / ((1 - q k) * (1 - q (k + 1))) =
      q 0 * q (m + 1) * (1 - q (m + 1)) / ((1 - q 0) * (1 - q 1) ^ 2) *
        ∏ k ∈ range m, (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2 := by
  have hne : ∀ k, 1 - q k ≠ 0 := fun k => (sub_pos.2 (hq k)).ne'
  induction m with
  | zero =>
    have h0 := hne 0
    have h1 := hne 1
    simp only [zero_add, prod_range_one, range_zero, prod_empty, mul_one]
    field_simp
  | succ m ih =>
    conv_lhs => rw [prod_range_succ]
    rw [ih]
    conv_rhs => rw [prod_range_succ]
    have h0 := hne 0
    have h1 := hne 1
    have hm1 := hne (m + 1)
    have hm2 := hne (m + 1 + 1)
    field_simp

/-! ## Occupancies and activities -/

/-- Every hard-core occupancy at activities in `[0, Λ]` lies in `[0, 1 − 1/(1+Λ)]` (from the vacancy
bound `SCGen.vacf_bounds`). -/
theorem a7_pref_occ_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {Λ : ℝ} (hbl : ∀ v, b v ≤ Λ) (T : Finset V) (z : V) :
    0 ≤ SCClock.hcOcc G b T z ∧ SCClock.hcOcc G b T z ≤ 1 - 1 / (1 + Λ) := by
  have hΛ : 0 ≤ Λ := (hb z).trans (hbl z)
  by_cases hz : z ∈ T
  · have h1 := SCClock.hcOcc_eq (G := G) hb hz
    have h2 := SCClock.Zw_delete (G := G) b hz
    have h3 := (SCGen.vacf_bounds (G := G) hb hbl T z).1
    have hZ := SCClock.Zw_pos (G := G) hb T
    have hN := (SCClock.Zw_pos (G := G) hb (delN G T z)).le
    have h3' : 1 / (1 + Λ) ≤ SCClock.Zw G b (T.erase z) / SCClock.Zw G b T := h3
    rw [h1]
    refine ⟨div_nonneg (mul_nonneg (hb z) hN) hZ.le, ?_⟩
    have e : b z * SCClock.Zw G b (delN G T z) / SCClock.Zw G b T =
        1 - SCClock.Zw G b (T.erase z) / SCClock.Zw G b T := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hZ.ne', h2]
      ring
    rw [e]
    linarith
  · rw [SCClock.hcOcc_of_notMem b hz]
    refine ⟨le_rfl, ?_⟩
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith

/-- Admissible labels give exterior activities in `[0, λ_c]` (root activities
`λ_c(1−u)/(1+u/(d−1))` with `u ∈ [0, 1]`, critical activity elsewhere). -/
theorem a7_pref_act {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a)
    {X Y' Y : Finset V} {u : V → ℝ} (hu : LabelsAdm a X Y' Y u) (v : V) :
    0 ≤ extAct d X u v ∧ extAct d X u v ≤ lamc d := by
  have hl := lamc_pos hd
  unfold extAct
  split_ifs with hvX
  · have hu01 : 0 ≤ u v ∧ u v ≤ 1 := by
      obtain ⟨h1, h2, h3⟩ := hu
      by_cases hvY : v ∈ Y
      · by_cases hvY' : v ∈ Y'
        · have := h1 v hvY'
          exact ⟨this.1, by linarith [this.2]⟩
        · rw [h2 v (mem_sdiff.2 ⟨hvY, hvY'⟩)]
          norm_num
      · rcases h3 v (mem_sdiff.2 ⟨hvX, hvY⟩) with h | h
        · exact ⟨h.1, by linarith [h.2]⟩
        · rw [h]
          norm_num
    unfold rootAct
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have hden : 1 ≤ 1 + u v / ((d : ℝ) - 1) := by
      have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg hu01.1 (by linarith)
      linarith
    refine ⟨div_nonneg (mul_nonneg hl.le (by linarith [hu01.2])) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    calc lamc d * (1 - u v) ≤ lamc d * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hu01.1]) hl.le
      _ ≤ lamc d * (1 + u v / ((d : ℝ) - 1)) := mul_le_mul_of_nonneg_left hden hl.le
  · exact ⟨hl.le, le_rfl⟩

/-- `t(v) = e^{−κ dist}` is nonnegative. -/
theorem a7_pref_expDistWt_nonneg {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (κ : ℝ) (v : V) (B : Finset V) : 0 ≤ expDistWt H κ v B := by
  unfold expDistWt
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-! ## The arm of a rooted vertex in a breadth-first forest -/

section arm

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)
  (par : V → Option V)

/-- A root has depth `0`. -/
theorem a7_pref_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨x, hx, SimpleGraph.Walk.nil, rfl⟩)

/-- Below the depth, `armAt v k` is the `k`-th parent iterate. -/
theorem a7_pref_armAt_of_le {v : V} {k : ℕ} (hk : k ≤ depth H X v) :
    armAt H X par v k = (fun y => (par y).getD y)^[k] v := by
  unfold armAt
  rw [min_eq_left hk]

/-- Along the arm of a rooted vertex, every vertex is rooted and `r(w_k) + k = r(v)`. -/
theorem a7_pref_arm_depth (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) :
    ∀ k, k ≤ depth H X v →
      Rooted H X (armAt H X par v k) ∧ depth H X (armAt H X par v k) + k = depth H X v := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [a7_pref_armAt_of_le H X par (Nat.zero_le _)]
    exact ⟨hv, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hr, hdep⟩ := ih (by omega)
    have hyX : armAt H X par v k ∉ X := by
      intro hyX
      have := a7_pref_depth_of_mem H X hyX
      omega
    obtain ⟨y', hpy, hadj, hd'⟩ := (hpar (armAt H X par v k)).1 ⟨hr, hyX⟩
    have hstep : armAt H X par v (k + 1) = y' := by
      rw [a7_pref_armAt_of_le H X par hk, Function.iterate_succ_apply',
        ← a7_pref_armAt_of_le H X par (by omega : k ≤ depth H X v)]
      show (par (armAt H X par v k)).getD (armAt H X par v k) = y'
      rw [hpy]
      rfl
    rw [hstep]
    refine ⟨?_, by omega⟩
    obtain ⟨i, hi, hreach⟩ := hr
    exact ⟨i, hi, hadj.symm.reachable.trans hreach⟩

/-- The parent of `w_k` is `w_{k+1}` (`k < r(v)`). -/
theorem a7_pref_parent {v : V} {k : ℕ} (hk : k + 1 ≤ depth H X v) :
    parentOf par (armAt H X par v k) = armAt H X par v (k + 1) := by
  rw [a7_pref_armAt_of_le H X par hk, Function.iterate_succ_apply',
    ← a7_pref_armAt_of_le H X par (by omega : k ≤ depth H X v)]
  rfl

/-- `w_k ∉ X` for `k < r(v)`. -/
theorem a7_pref_notMem (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) {k : ℕ}
    (hk : k < depth H X v) : armAt H X par v k ∉ X := by
  intro hX
  have h1 := (a7_pref_arm_depth H X par hpar hv k hk.le).2
  have h2 := a7_pref_depth_of_mem H X hX
  omega

/-- The arm vertices `w_0, …, w_{r(v)}` are distinct. -/
theorem a7_pref_inj (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v) {j k : ℕ}
    (hj : j ≤ depth H X v) (hk : k ≤ depth H X v)
    (h : armAt H X par v j = armAt H X par v k) : j = k := by
  have h1 := (a7_pref_arm_depth H X par hpar hv j hj).2
  have h2 := (a7_pref_arm_depth H X par hpar hv k hk).2
  rw [h] at h1
  omega

/-- `w_k ∈ Γ_v` for `k ≤ r(v)`. -/
theorem a7_pref_mem_armSet {v : V} {k : ℕ} (hk : k ≤ depth H X v) :
    armAt H X par v k ∈ armSet H X par v :=
  mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le hk))

/-- A sum over the arm `Γ_v` is the sum over `k ≤ r(v)` (the arm vertices are distinct). -/
theorem a7_pref_sum_armSet (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v)
    (g : V → ℝ) :
    ∑ w ∈ armSet H X par v, g w = ∑ j ∈ range (depth H X v + 1), g (armAt H X par v j) := by
  unfold armSet
  rw [sum_image]
  intro j hj k hk h
  exact a7_pref_inj H X par hpar hv (Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hj)))
    (Nat.lt_succ_iff.1 (mem_range.1 (mem_coe.1 hk))) h

end arm

/-! ## The node -/

/-- **[A7-PREF] proved** (the frozen type `A7PrefStmt d`; arms.md:132 "The squared product to just
before `v`, including the edge entering it at bounded cost, is at most `C d^{−2a}exp(Cε₀Σ_{u⪯v}t(u))`
by (A6). This remains true at a root violation by boundedness"). `ε₁ = 1`. -/
theorem a7_pref_proof {d : ℕ} (hd : 2 ≤ d) : A7PrefStmt d := by
  intro a b ha hb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl := lamc_pos hd
  have hq0 : 0 < 1 / (1 + lamc d) := by positivity
  -- the occupancy bound `P̄`
  obtain ⟨Pb, hPbdef⟩ : ∃ Pb : ℝ, Pb = 1 - 1 / (1 + lamc d) := ⟨_, rfl⟩
  have hPb1 : Pb < 1 := by rw [hPbdef]; linarith
  have h1Pb : 0 < 1 - Pb := by linarith
  obtain ⟨Cr, hCr, hratio⟩ := a7_pref_ratio d Pb hPb1
  -- the constants
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 1 + Cr := ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 1 / (1 - Pb) ^ 3 := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; exact div_nonneg zero_le_one (pow_nonneg h1Pb.le 3)
  have hA0 : 0 ≤ K₀ * (d : ℝ) ^ 2 * Real.exp (2 * d * c₂) := by positivity
  have hB0 : 0 ≤ 2 * (d : ℝ) * c₂ := by positivity
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C : ℝ, K₀ * (d : ℝ) ^ 2 * Real.exp (2 * d * c₂) ≤ C ∧
      2 * (d : ℝ) * c₂ ≤ C ∧ 1 ≤ C :=
    ⟨K₀ * (d : ℝ) ^ 2 * Real.exp (2 * d * c₂) + 2 * d * c₂ + 1, by linarith, by linarith,
      by linarith⟩
  refine ⟨1, one_pos, C, by linarith, ?_⟩
  intro L V _ _ H _ X par hdeg hpar Y' Y hY' hY u hu ω ε₀ hε0 hε1 r v hv hroot hdr hJ hpass
  generalize crowdSet H X par L = D at hJ hpass ⊢
  have hact := a7_pref_act hd ha.le hu
  have hpJ : ∀ w, 0 ≤ pJ H X d u D ω w ∧ pJ H X d u D ω w ≤ Pb := by
    intro w
    have h := a7_pref_occ_le H (fun w => (hact w).1) (fun w => (hact w).2)
      (jSet H (extAct d X u) D ω) w
    exact ⟨h.1, by rw [hPbdef]; exact h.2⟩
  have hpO : ∀ w, 0 ≤ SCObs.pOcc H (extAct d X u) w ∧ SCObs.pOcc H (extAct d X u) w ≤ Pb := by
    intro w
    have h := a7_pref_occ_le H (fun w => (hact w).1) (fun w => (hact w).2) univ w
    exact ⟨h.1, by rw [hPbdef]; exact h.2⟩
  -- `t` and its arm sum
  have ht0 : ∀ w, 0 ≤ expDistWt H (b * Real.log d) w D := fun w =>
    a7_pref_expDistWt_nonneg H _ w D
  have hS0 : 0 ≤ ∑ w ∈ armSet H X par v, expDistWt H (b * Real.log d) w D :=
    sum_nonneg fun w _ => ht0 w
  -- `g_v²` as the product of the squared edge factors
  have hg : gArm H X par (pJ H X d u D ω) v ^ 2 =
      ∏ k ∈ range (depth H X v),
        pJ H X d u D ω (armAt H X par v k) * pJ H X d u D ω (armAt H X par v (k + 1)) /
          ((1 - pJ H X d u D ω (armAt H X par v k)) *
            (1 - pJ H X d u D ω (armAt H X par v (k + 1)))) := by
    unfold gArm kEdge
    rw [← prod_pow]
    refine prod_congr rfl fun k _ => Real.sq_sqrt ?_
    have h1 := hpJ (armAt H X par v k)
    have h2 := hpJ (armAt H X par v (k + 1))
    exact div_nonneg (mul_nonneg h1.1 h2.1) (mul_nonneg (by linarith) (by linarith))
  rw [hg]
  obtain h0 | ⟨m, hm⟩ : depth H X v = 0 ∨ ∃ m, depth H X v = m + 1 := by
    rcases Nat.eq_zero_or_pos (depth H X v) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨depth H X v - 1, by omega⟩
  · -- `a = 0`: `g_v = 1`
    rw [h0, range_zero, prod_empty, mul_zero, pow_zero, mul_one]
    calc (1 : ℝ) ≤ C := hC3
      _ ≤ C * Real.exp (C * ε₀ * ∑ w ∈ armSet H X par v, expDistWt H (b * Real.log d) w D) :=
          le_mul_of_one_le_right (by linarith)
            (Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) hε0) hS0))
  · -- `a = m + 1`
    have hid := a7_pref_prod_id (fun k => pJ H X d u D ω (armAt H X par v k))
      (fun k => lt_of_le_of_lt (hpJ _).2 hPb1) m
    beta_reduce at hid
    rw [hm, hid]
    -- abbreviations
    set q : ℕ → ℝ := fun k => pJ H X d u D ω (armAt H X par v k) with hqdef
    set S := ∑ w ∈ armSet H X par v, expDistWt H (b * Real.log d) w D with hSdef
    set ρ : ℝ := ((1 + (r : ℝ)) ^ armsU)⁻¹ with hρ
    have hq : ∀ k, 0 ≤ q k ∧ q k ≤ Pb := fun k => hpJ _
    -- the prefactor (the failing first factor and the root variance: bounded)
    have hpre0 : 0 ≤ q 0 * q (m + 1) * (1 - q (m + 1)) / ((1 - q 0) * (1 - q 1) ^ 2) := by
      have h0 := hq 0
      have h1 := hq 1
      have h2 := hq (m + 1)
      exact div_nonneg (mul_nonneg (mul_nonneg h0.1 h2.1) (by linarith))
        (mul_nonneg (by linarith) (pow_nonneg (by linarith) 2))
    have hpre : q 0 * q (m + 1) * (1 - q (m + 1)) / ((1 - q 0) * (1 - q 1) ^ 2) ≤ K₀ := by
      have h0 := hq 0
      have h1 := hq 1
      have h2 := hq (m + 1)
      rw [hK₀]
      apply div_le_div₀ zero_le_one
      · have e1 : q 0 ≤ 1 := by linarith
        have e2 : q (m + 1) * (1 - q (m + 1)) ≤ 1 := by nlinarith
        have e3 : 0 ≤ q (m + 1) * (1 - q (m + 1)) := mul_nonneg h2.1 (by linarith)
        calc q 0 * q (m + 1) * (1 - q (m + 1)) = q 0 * (q (m + 1) * (1 - q (m + 1))) := by ring
          _ ≤ 1 * 1 := mul_le_mul e1 e2 e3 zero_le_one
          _ = 1 := one_mul 1
      · exact pow_pos h1Pb 3
      · have e1 : 1 - Pb ≤ 1 - q 0 := by linarith
        have e2 : (1 - Pb) ^ 2 ≤ (1 - q 1) ^ 2 := pow_le_pow_left₀ h1Pb.le (by linarith) 2
        calc (1 - Pb) ^ 3 = (1 - Pb) * (1 - Pb) ^ 2 := by ring
          _ ≤ (1 - q 0) * (1 - q 1) ^ 2 :=
            mul_le_mul e1 e2 (pow_nonneg h1Pb.le 2) (by linarith)
    -- the passing factors
    have hfac : ∀ k ∈ range m, (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2 ≤
        ((d : ℝ)⁻¹) ^ 2 * Real.exp (2 * d * c₂ * ε₀ *
          (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D)) := by
      intro k hk
      have hk' : k < m := mem_range.1 hk
      have hlt : k + 1 < depth H X v := by omega
      have hwX := a7_pref_notMem H X par hpar hv hlt
      have hpar' := a7_pref_parent H X par (v := v) (k := k + 1) (by omega)
      have hmem := a7_pref_mem_armSet H X par (v := v) hlt.le
      have hne : armAt H X par v (k + 1) ≠ v := by
        intro h
        have h0 : armAt H X par v 0 = v := by
          rw [a7_pref_armAt_of_le H X par (Nat.zero_le _)]
          rfl
        have := a7_pref_inj H X par hpar hv hlt.le (Nat.zero_le _) (h.trans h0.symm)
        omega
      have hP := hpass _ hmem hne
      unfold ArmPass bStat bPost at hP
      rw [if_neg hwX, if_neg hwX, hpar'] at hP
      have hx := hq (k + 1)
      have hy := hq (k + 1 + 1)
      have hx0 := hpO (armAt H X par v (k + 1))
      have hy0 := hpO (armAt H X par v (k + 1 + 1))
      have hr := hratio (q (k + 1)) (q (k + 1 + 1)) (SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1)))
        (SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1 + 1))) hx.1 hx.2 hy.1 hy.2 hx0.1 hx0.2
        hy0.1 hy0.2
      have hBs := abs_nonneg (SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1)) /
        (1 - SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1 + 1))) - 1 / d)
      have hB1 : 0 ≤ |q (k + 1) - SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1))| +
          |q (k + 1 + 1) - SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1 + 1))| := by
        positivity
      have hdev : |q (k + 1) / (1 - q (k + 1 + 1)) - 1 / d| ≤
          c₂ * (ε₀ * (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D)) := by
        rw [hc₂]
        have hP' : |SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1)) /
              (1 - SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1 + 1))) - 1 / d| +
            (|q (k + 1) - SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1))| +
              |q (k + 1 + 1) - SCObs.pOcc H (extAct d X u) (armAt H X par v (k + 1 + 1))|) ≤
            ε₀ * (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D) := hP
        nlinarith [mul_nonneg hCr hBs, mul_nonneg hCr (sub_nonneg.2 hP'), mul_nonneg hCr hB1]
      have hxy : 0 ≤ q (k + 1) / (1 - q (k + 1 + 1)) := div_nonneg hx.1 (by linarith)
      calc (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2
          ≤ ((d : ℝ)⁻¹) ^ 2 * Real.exp (2 * d * |q (k + 1) / (1 - q (k + 1 + 1)) - 1 / d|) :=
            a7_pref_sq_le hd0 hxy
        _ ≤ ((d : ℝ)⁻¹) ^ 2 * Real.exp (2 * d * c₂ * ε₀ *
              (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            calc 2 * (d : ℝ) * |q (k + 1) / (1 - q (k + 1 + 1)) - 1 / d|
                ≤ 2 * d * (c₂ * (ε₀ * (ρ + expDistWt H (b * Real.log d)
                    (armAt H X par v (k + 1)) D))) :=
                  mul_le_mul_of_nonneg_left hdev (by positivity)
              _ = _ := by ring
    -- the sums: `m ρ ≤ 1` and the arm sum
    have hmρ : (m : ℝ) * ρ ≤ 1 := by
      rw [hρ]
      have hr1 : (1 : ℝ) ≤ 1 + r := by have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r); linarith
      have hpow : (1 + (r : ℝ)) ≤ (1 + (r : ℝ)) ^ armsU :=
        le_self_pow₀ hr1 (by unfold armsU; norm_num)
      have hmr : (m : ℝ) ≤ 1 + r := by
        have : m ≤ r := by omega
        have : (m : ℝ) ≤ r := by exact_mod_cast this
        linarith
      rw [mul_inv_le_iff₀ (by positivity)]
      linarith
    have htS : ∑ k ∈ range m, expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D ≤ S := by
      rw [hSdef, a7_pref_sum_armSet H X par hpar hv, hm, sum_range_succ', sum_range_succ]
      have := ht0 (armAt H X par v (m + 1))
      have := ht0 (armAt H X par v 0)
      linarith
    have hsum : ∑ k ∈ range m, 2 * (d : ℝ) * c₂ * ε₀ *
        (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D) ≤
          2 * d * c₂ * ε₀ * (1 + S) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hmρ htS) (mul_nonneg hB0 hε0)
    -- the product of the passing factors
    have hprod : ∏ k ∈ range m, (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2 ≤
        ((d : ℝ)⁻¹) ^ (2 * m) * Real.exp (2 * d * c₂ * ε₀ * (1 + S)) := by
      calc ∏ k ∈ range m, (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2
          ≤ ∏ k ∈ range m, (((d : ℝ)⁻¹) ^ 2 * Real.exp (2 * d * c₂ * ε₀ *
              (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D))) :=
            prod_le_prod₀ (fun k _ => sq_nonneg _) hfac
        _ = ((d : ℝ)⁻¹) ^ (2 * m) * Real.exp (∑ k ∈ range m, 2 * (d : ℝ) * c₂ * ε₀ *
              (ρ + expDistWt H (b * Real.log d) (armAt H X par v (k + 1)) D)) := by
            rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, Real.exp_sum]
        _ ≤ ((d : ℝ)⁻¹) ^ (2 * m) * Real.exp (2 * d * c₂ * ε₀ * (1 + S)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum) (by positivity)
    -- assemble
    have hP0 : 0 ≤ ∏ k ∈ range m, (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2 :=
      prod_nonneg fun k _ => sq_nonneg _
    have hdpow : ((d : ℝ)⁻¹) ^ (2 * m) = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * (m + 1)) := by
      have e : (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
      calc ((d : ℝ)⁻¹) ^ (2 * m) = ((d : ℝ)⁻¹) ^ (2 * m) * ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ 2) := by
            rw [e, mul_one]
        _ = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * (m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
            ring
    have hexp : Real.exp (2 * d * c₂ * ε₀ * (1 + S)) ≤
        Real.exp (2 * d * c₂) * Real.exp (C * ε₀ * S) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : 2 * (d : ℝ) * c₂ * ε₀ ≤ 2 * d * c₂ := by
        have := mul_le_mul_of_nonneg_left hε1 hB0
        linarith
      have e2 : 2 * (d : ℝ) * c₂ * ε₀ * S ≤ C * ε₀ * S := by
        have := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hε0 hS0)
        linarith
      linarith
    have hDpos : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * (m + 1)) := by positivity
    calc q 0 * q (m + 1) * (1 - q (m + 1)) / ((1 - q 0) * (1 - q 1) ^ 2) *
          ∏ k ∈ range m, (q (k + 1) / (1 - q (k + 1 + 1))) ^ 2
        ≤ K₀ * (((d : ℝ)⁻¹) ^ (2 * m) * Real.exp (2 * d * c₂ * ε₀ * (1 + S))) :=
          mul_le_mul hpre hprod hP0 hK₀0
      _ ≤ K₀ * ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (2 * (m + 1)) *
            (Real.exp (2 * d * c₂) * Real.exp (C * ε₀ * S))) := by
          rw [hdpow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp (by positivity)) hK₀0
      _ = (K₀ * (d : ℝ) ^ 2 * Real.exp (2 * d * c₂)) * ((d : ℝ)⁻¹) ^ (2 * (m + 1)) *
            Real.exp (C * ε₀ * S) := by ring
      _ ≤ C * ((d : ℝ)⁻¹) ^ (2 * (m + 1)) * Real.exp (C * ε₀ * S) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hDpos) (Real.exp_pos _).le

set_option linter.unusedVariables false in
/-- **[A7-PREF]** under the plan signature (`scratch/scarms/plan/PlanSigs.lean`, `may_assume`
`a6_alg` as the explicit binder `H_a6_alg`, not needed by the proof): the same theorem as
`a7_pref_proof`. -/
theorem a7_pref {d : ℕ} (hd : 2 ≤ d) (H_a6_alg : A6Stmt d) : A7PrefStmt d :=
  a7_pref_proof hd

end N
end SCArms
end CritFPTAS
