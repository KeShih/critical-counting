import CritFPTAS.SCHeatH2uLib
import CritFPTAS.SCHeatN_h6_rep
import CritFPTAS.SCHeatN_h4a

/-!
# SC-HEAT node `h2u_unroll` — proof (node file, round 2)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §14 (plan) and
§12.h2u_unroll (this proof). Frozen statement: `CritFPTAS.SCHeat.h2u_unroll` of
`SCHeatNodes2.lean` (v3), restated verbatim as the conclusion of `N.h2u_unroll` (alias
`h2u_unroll_proof`) with five of its `may_assume` entries as explicit hypotheses, verbatim the
frozen statements at `α : Type`: `h6_rep_path`, `h5_ident`, `cfg_split`, `tree_rec`, `h3`.
The file imports only sorry-free modules (`SCHeatH2uLib`, `SCHeatN_h6_rep`, `SCHeatN_h4a`).

## Proof (heat.md §2; C-3 §2 and the proof of Lemma B up to its last sentence)

Take `h₀ = 2`. For `l ≤ 2` apply `h6_rep_path` (ii) at the root to `F(x) = −q_o(x−1)`. For `l ≥ 3`
put `L = l − 2` and, along every route, the main tests of heat §2
`M_v = c_v + (H_v − 1)U_v` (`|v| ≤ L`), with the closed form of the recursion `U_i = −p_vL_iU_v`,
`U_o = −q_o`:
`U_v = (−1)^{|v|+1} q_o D_o pathW(secW β)(v) / (∏_{t<|v|} H_{v_t} · D_v)`, `D_u = ddT(Y_u,Y*_u)/q_u`
(`= −Φ_u`), and `c_v` the centring constant in the descendant law of `v` (outside data fixed).
* (H7) (`h2u_H7_identity`) gives `(H_v−1)U_v/H_v = Σ_i(H_{vi}−1)U_{vi}`, hence the product test
  `P_v = M_v/H_v − Σ_i M_{vi} = c_v/H_v − Σ_i c_{vi}` (`|v| < L`), and `P_v = M_v/H_v` at `|v| = L`.
* `P_v` is centred under the product law (density `H6R.density_inv`, Fubini `H6R.fubE'`) and has
  partial Lipschitz constants `K·e_v·|U_v(β∖sub v)|`, `e_v = heatE v` (`|v| < L`) or `1`.
* `h6_rep_path` (i) represents `P_v`; the children's representations are lifted to the product law
  (`H6R.condLev_T`) and everything is transferred to the descendant law (`H6R.transfer`,
  coefficients `× H_v^{(s)}`, omission kept). Downward induction from depth `L` to the root.
* (H8): `∏_{t'≤t} H_{v_{t'}}(β∪s)·|U_{v_t}| ≤ K·pathW(secW β)(v_t)` for both `β` and `β ∪ s`, from
  log-Lipschitz bounds of every route factor in the posterior angles and the angle contraction
  `|ΔY_v| ≤ β_c|ΔY_{vk}|` (a geometric series, by induction along the route).

Hypotheses (all frozen node statements, verbatim, at `α : Type`): `H_h6_rep_path`, `H_h5_ident`,
`H_cfg_split`, `H_tree_rec`, `H_h3`. The other `may_assume` entries (`h4b_sharp`, `h6_rep`, `h4a`,
`h4b`, `c5_alpha`, `c5_msg`, `reroot`) are not used: the target keeps `heatE`, `secW` and `piF`
unbounded, so no rate or row bound is needed here.

Reused: `SCHeatH2uLib` (`h2u_H7_identity`, `h2u_ddT`, `h2u_ddT_spec`'s integrand, `h2u_lhs_eq`,
`h2u_EH`, `h2u_level_zero`, `h2u_hasDerivAt_angA_line`, `h2u_line`, `h2u_tanh_sq_line_le`,
`h2u_min_le_tanh_sq_line`, `h2u_continuous_integrand`, `h2u_secW_nonneg`, `h2u_angA_nonneg`,
`h2u_line_nonneg`, `h2u_tanh_sq_le_one`, `h2u_line_eq_secLine`); `SCHeatN_h6_rep` (`H6R.CfgSplitAt`,
`H3At`, `H5At`, `transfer`, `density_inv`, `fubE'`, `condLev_T`, `postMsg_local`, `Hrat_local`,
`Hrat_notMem`, `occMsg_notMem`, `Hrat_nonneg`, `occMsg_lt_one`, `cfg_sub`, `wt_pos`, `hcZ_pos`,
`hcE_*`, `le_hcE`, `hcE_le`, `lev_*`, `level_sub`, `level_sub0`, `sub0_strict`, `subtree_sub0`,
`mem_sub0`, `notMem_of_strict`, `pre_child_eq`, `child_pre_of`, `dropLast_child`);
`SCHeatN_h4a` (`N.h4a_occ_mem`, `N.h4a_parOcc_mem`, `N.h4a_root_lip`); `CritFPTAS.cs_compare`,
`am_tanh_lip` (`CritSSM`, `AngularMax`); `SCRP.angA`, `SCRP.parOcc`, `SCRP.tanh_sq_angA`;
`SCAng.pathW`, `pathW_append_single`, `pathW_nonneg`; `CriticalCounting.one_sub_tanh_sq`,
`CriticalCounting.AngularLoss.Warm.tanh_deriv`, `log_cosh_deriv`,
`CriticalCounting.Walks.Prop31.Join.tanh_nonneg_of`, `tanh_le_tanh_of`, `continuous_rtanh`;
Mathlib `Real.tanh_artanh`, `Real.artanh_tanh`, `Real.artanh_le_artanh`, `Real.log_le_sub_one_of_pos`,
`exists_hasDerivAt_eq_slope`, `intervalIntegral.integral_sub`,
`intervalIntegral.norm_integral_le_of_norm_le_const`, `intervalIntegral.integral_mono_on`,
`Finset.insert_Icc_add_one_left_eq_Icc`, `Finset.Ioo_insert_left`, `Nat.range_succ_eq_Icc_zero`,
`Finset.mul_prod_erase`, `Finset.sdiff_idem`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCHeat.H2UU

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat.H6R
open CriticalCounting.Walks.Prop31.Join

/-! ### Part 1. Elementary real analysis -/

section Real1

/-- `|a − b| ≤ max a b · |log a − log b|` for positive `a, b`. -/
lemma sub_le_max_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ max a b * |Real.log a - Real.log b| := by
  have key : ∀ x y : ℝ, 0 < x → 0 < y → y ≤ x → x - y ≤ x * (Real.log x - Real.log y) := by
    intro x y hx hy hxy
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have e : x * (y / x - 1) = y - x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hx.le]
  rcases le_total b a with h | h
  · rw [max_eq_left h, abs_of_nonneg (by linarith),
      abs_of_nonneg (by have := Real.log_le_log hb h; linarith)]
    exact key a b ha hb h
  · rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm,
      abs_of_nonneg (by have := Real.log_le_log ha h; linarith)]
    exact key b a hb ha h

/-- `|log a − log b| ≤ |a − b| / m` for `a, b ≥ m > 0`. -/
lemma abs_log_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ x y : ℝ, m ≤ x → m ≤ y → y ≤ x → Real.log x - Real.log y ≤ (x - y) / m := by
    intro x y hx hy hxy
    have hy0 : 0 < y := lt_of_lt_of_le hm hy
    have hx0 : 0 < x := lt_of_lt_of_le hm hx
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at h
    calc Real.log x - Real.log y ≤ x / y - 1 := h
      _ = (x - y) / y := by field_simp
      _ ≤ (x - y) / m := div_le_div_of_nonneg_left (by linarith) hm hy
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (by have := Real.log_le_log (lt_of_lt_of_le hm hb) h; linarith),
      abs_of_nonneg (by linarith)]
    exact key a b ha hb h
  · rw [abs_sub_comm, abs_of_nonneg (by have := Real.log_le_log (lt_of_lt_of_le hm ha) h; linarith),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key b a hb ha h

/-- From a log-Lipschitz bound to a multiplicative one. -/
lemma le_mul_exp_of_abs_log {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log a - Real.log b| ≤ δ) : a ≤ b * Real.exp δ := by
  have e : a = b * Real.exp (Real.log a - Real.log b) := by
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((le_abs_self _).trans h)) hb.le

/-- `|tanh a tanh b − tanh a' tanh b'| ≤ |a − a'| + |b − b'|`. -/
lemma tanh_mul_lip (a b a' b' : ℝ) :
    |Real.tanh a * Real.tanh b - Real.tanh a' * Real.tanh b'| ≤ |a - a'| + |b - b'| := by
  have h1 := am_tanh_lip a a'
  have h2 := am_tanh_lip b b'
  have hb := (Real.abs_tanh_lt_one b).le
  have ha' := (Real.abs_tanh_lt_one a').le
  have e : Real.tanh a * Real.tanh b - Real.tanh a' * Real.tanh b' =
      (Real.tanh a - Real.tanh a') * Real.tanh b + Real.tanh a' * (Real.tanh b - Real.tanh b') := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul h1 hb (abs_nonneg _) (abs_nonneg _)
  have := mul_le_mul ha' h2 (abs_nonneg _) zero_le_one
  linarith

/-- `tanh²` is monotone on `[0, ∞)`. -/
lemma tanh_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Real.tanh x ^ 2 ≤ Real.tanh y ^ 2 :=
  pow_le_pow_left₀ (tanh_nonneg_of hx) (tanh_le_tanh_of hxy) 2

/-- `|log(1 − tanh² a) − log(1 − tanh² b)| ≤ 2|a − b|`. -/
lemma abs_log_one_sub_tanh_sq (a b : ℝ) :
    |Real.log (1 - Real.tanh a ^ 2) - Real.log (1 - Real.tanh b ^ 2)| ≤ 2 * |a - b| := by
  have e : ∀ x : ℝ, Real.log (1 - Real.tanh x ^ 2) = -2 * Real.log (Real.cosh x) := by
    intro x
    rw [CriticalCounting.one_sub_tanh_sq, Real.log_pow, Real.log_inv]; push_cast; ring
  rw [e, e]
  have hφ : ∀ r : ℝ, HasDerivAt (fun r => Real.log (Real.cosh (b + r * (a - b))))
      (Real.tanh (b + r * (a - b)) * (a - b)) r := by
    intro r
    have hl : HasDerivAt (fun r => b + r * (a - b)) (a - b) r := by
      simpa using ((hasDerivAt_id r).mul_const (a - b)).const_add b
    exact (CriticalCounting.AngularLoss.Warm.log_cosh_deriv (b + r * (a - b))).comp r hl
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * |a - b|) |a - b| r := fun r => by
    simpa using (hasDerivAt_id r).mul_const |a - b|
  have h := cs_compare hφ hG (fun r _ _ => by
    rw [abs_mul]
    have := (Real.abs_tanh_lt_one (b + r * (a - b))).le
    nlinarith [abs_nonneg (a - b)])
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at h
  rw [show -2 * Real.log (Real.cosh a) - -2 * Real.log (Real.cosh b) =
    -2 * (Real.log (Real.cosh a) - Real.log (Real.cosh b)) by ring, abs_mul]
  norm_num
  linarith

/-- The inverse of `x ↦ tanh² x` is Lipschitz on the part of `[0,∞)` where `tanh² ∈ [c, B]`. -/
lemma abs_sub_le_of_tanh_sq {a b c B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hB : B < 1)
    (hac : c ≤ Real.tanh a ^ 2) (hbc : c ≤ Real.tanh b ^ 2) (haB : Real.tanh a ^ 2 ≤ B)
    (hbB : Real.tanh b ^ 2 ≤ B) :
    |a - b| ≤ |Real.tanh a ^ 2 - Real.tanh b ^ 2| / (2 * Real.sqrt c * (1 - B)) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1B' : 0 < 1 - B := by linarith
  have hden : 0 < 2 * Real.sqrt c * (1 - B) := by positivity
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → c ≤ Real.tanh x ^ 2 → c ≤ Real.tanh y ^ 2 →
      Real.tanh y ^ 2 ≤ B → (y - x) * (2 * Real.sqrt c * (1 - B)) ≤
        Real.tanh y ^ 2 - Real.tanh x ^ 2 := by
    intro x y hx hxy hxc hyc hyB
    have htx : Real.sqrt c ≤ Real.tanh x := by
      rw [← Real.sqrt_sq (tanh_nonneg_of hx)]; exact Real.sqrt_le_sqrt hxc
    have hty : Real.sqrt c ≤ Real.tanh y := by
      rw [← Real.sqrt_sq (tanh_nonneg_of (hx.trans hxy))]; exact Real.sqrt_le_sqrt hyc
    have hdiff : (1 - B) * (y - x) ≤ Real.tanh y - Real.tanh x := by
      rcases hxy.eq_or_lt with h | h
      · rw [h]; simp
      · obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun x => 1 / Real.cosh x ^ 2) h
          (fun z _ => (CriticalCounting.AngularLoss.Warm.tanh_deriv z).continuousAt.continuousWithinAt)
          (fun z _ => CriticalCounting.AngularLoss.Warm.tanh_deriv z)
        have hsech : 1 / Real.cosh ξ ^ 2 = 1 - Real.tanh ξ ^ 2 := by
          rw [CriticalCounting.one_sub_tanh_sq, inv_pow, one_div]
        have hξB : Real.tanh ξ ^ 2 ≤ B :=
          (tanh_sq_mono (hx.trans hξ.1.le) hξ.2.le).trans hyB
        have hyx : 0 < y - x := by linarith
        have e : Real.tanh y - Real.tanh x = (1 / Real.cosh ξ ^ 2) * (y - x) := by
          rw [hξ']; field_simp
        rw [e, hsech]
        exact mul_le_mul_of_nonneg_right (by linarith) hyx.le
    have e2 : Real.tanh y ^ 2 - Real.tanh x ^ 2 =
        (Real.tanh y - Real.tanh x) * (Real.tanh y + Real.tanh x) := by ring
    rw [e2]
    have h1B : 0 ≤ 1 - B := by linarith
    have hyx : 0 ≤ y - x := by linarith
    have h2 : 2 * Real.sqrt c ≤ Real.tanh y + Real.tanh x := by linarith
    calc (y - x) * (2 * Real.sqrt c * (1 - B)) = ((1 - B) * (y - x)) * (2 * Real.sqrt c) := by ring
      _ ≤ (Real.tanh y - Real.tanh x) * (Real.tanh y + Real.tanh x) :=
          mul_le_mul hdiff h2 (by positivity) (le_trans (by positivity) hdiff)
  rw [le_div_iff₀ hden]
  rcases le_total a b with h | h
  · rw [abs_sub_comm a b, abs_of_nonneg (by linarith), abs_sub_comm,
      abs_of_nonneg (by have := key a b ha h hac hbc hbB; nlinarith)]
    exact key a b ha h hac hbc hbB
  · rw [abs_of_nonneg (by linarith),
      abs_of_nonneg (by have := key b a hb h hbc hac haB; nlinarith)]
    exact key b a hb h hbc hac haB

end Real1

/-! ### Part 1b. Angles, the angle map, secant weights, `ddT` -/

section Angles

/-- `β_c = λ_c/(1+λ_c)`. -/
def bc (d : ℕ) : ℝ := lamc d / (1 + lamc d)

/-- The lower bound `c₀ = λ₋(1−β_c)^{d+1}/(1+λ_c)` of the free messages. -/
def c0 (d : ℕ) (lamLo : ℝ) : ℝ := lamLo * (1 - bc d) ^ (d + 1) / (1 + lamc d)

lemma bc_pos {d : ℕ} (hd : 2 ≤ d) : 0 < bc d := by
  have := lamc_pos hd; unfold bc; positivity

lemma bc_lt_one {d : ℕ} (hd : 2 ≤ d) : bc d < 1 := by
  have := lamc_pos hd; unfold bc; rw [div_lt_one (by linarith)]; linarith

lemma one_sub_bc {d : ℕ} (hd : 2 ≤ d) : 1 - bc d = 1 / (1 + lamc d) := by
  have := lamc_pos hd; unfold bc; field_simp; ring

lemma c0_pos {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) : 0 < c0 d lamLo := by
  have := lamc_pos hd
  have : 0 < 1 - bc d := by linarith [bc_lt_one hd]
  unfold c0; positivity

lemma tanh_angY {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : Real.tanh (angY p) = Real.sqrt p := by
  unfold angY
  refine Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg p], ?_⟩
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_lt_sqrt h0 h1

lemma tanh_sq_angY {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : Real.tanh (angY p) ^ 2 = p := by
  rw [tanh_angY h0 h1, Real.sq_sqrt h0]

lemma angY_nonneg (p : ℝ) : 0 ≤ angY p := Real.artanh_nonneg (Real.sqrt_nonneg _)

lemma angY_zero : angY 0 = 0 := by simp [angY]

lemma angY_eq_of_tanh_sq {x p : ℝ} (hx : 0 ≤ x) (h : Real.tanh x ^ 2 = p) : x = angY p := by
  unfold angY; rw [← h, Real.sqrt_sq (tanh_nonneg_of hx), Real.artanh_tanh]

lemma angY_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) : angY p ≤ angY q := by
  unfold angY
  refine Real.artanh_le_artanh (by linarith [Real.sqrt_nonneg p]) ?_ (Real.sqrt_le_sqrt hpq)
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_lt_sqrt (hp.trans hpq) hq

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `parOcc` is bounded below by `c₀` on inputs in `[0, β_c]` and activities in `[λ₋, λ_c]`. -/
lemma parOcc_ge {d : ℕ} (hd : 2 ≤ d) {lamLo lam : ℝ} (hlo : 0 < lamLo) (hl0 : lamLo ≤ lam)
    (hl : lam ≤ lamc d) (hcard : Fintype.card α ≤ d + 1) (p : α → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ bc d) : c0 d lamLo ≤ parOcc lam p := by
  have hlc := lamc_pos hd
  have hb1 := bc_lt_one hd
  have hq0 : 0 ≤ 1 - bc d := by linarith
  have hP1 : ∏ i, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [hp1 i]) fun i _ => by linarith [hp0 i]
  have hP0 : (1 - bc d) ^ (d + 1) ≤ ∏ i, (1 - p i) := by
    calc (1 - bc d) ^ (d + 1) ≤ (1 - bc d) ^ (Fintype.card α) :=
          pow_le_pow_of_le_one hq0 (by linarith [bc_pos hd]) hcard
      _ = ∏ _i : α, (1 - bc d) := by rw [prod_const, card_univ]
      _ ≤ ∏ i, (1 - p i) := prod_le_prod₀ (fun _ _ => hq0) fun i _ => by linarith [hp1 i]
  have hlam : 0 < lam := lt_of_lt_of_le hlo hl0
  have hx0 : 0 ≤ lam * ∏ i, (1 - p i) := mul_nonneg hlam.le (le_trans (by positivity) hP0)
  unfold parOcc c0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : lamLo * (1 - bc d) ^ (d + 1) ≤ lam * ∏ i, (1 - p i) :=
    mul_le_mul hl0 hP0 (by positivity) hlam.le
  have h2 : 1 + lam * ∏ i, (1 - p i) ≤ 1 + lamc d := by
    have : lam * ∏ i, (1 - p i) ≤ lam * 1 := mul_le_mul_of_nonneg_left hP1 hlam.le
    linarith
  calc lamLo * (1 - bc d) ^ (d + 1) * (1 + lam * ∏ i, (1 - p i))
      ≤ (lam * ∏ i, (1 - p i)) * (1 + lamc d) :=
        mul_le_mul h1 h2 (by positivity) hx0
    _ = _ := by ring

/-- `tanh²(angA λ y) ≤ β_c`. -/
lemma tanh_sq_angA_le {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (y : α → ℝ) : Real.tanh (angA lam y) ^ 2 ≤ bc d := by
  rw [tanh_sq_angA hl0]
  exact (N.h4a_parOcc_mem hd hl0 hl _ (fun i => sq_nonneg _) fun i => h2u_tanh_sq_le_one _).2

/-- **Angle contraction in one slot**: changing one child angle `y_k` (both values with
`tanh² ≤ β_c`) changes `angA λ y` by at most `β_c |Δy_k|` (C-3 Lemma F, `|∂Y_v/∂Y_c| =
√(p_v p_c) ≤ β_c`). -/
lemma angA_contr {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (y y' : α → ℝ) (k : α) (hk : ∀ j, j ≠ k → y j = y' j) (hy : ∀ j, 0 ≤ y j)
    (hy' : ∀ j, 0 ≤ y' j) (hyk : Real.tanh (y k) ^ 2 ≤ bc d) (hyk' : Real.tanh (y' k) ^ 2 ≤ bc d) :
    |angA lam y - angA lam y'| ≤ bc d * |y k - y' k| := by
  have hb0 := (bc_pos hd).le
  have hφ := fun r => h2u_hasDerivAt_angA_line lam y' (fun i => y i - y' i) r
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (bc d * |y k - y' k|)) (bc d * |y k - y' k|) r :=
    fun r => by simpa using (hasDerivAt_id r).mul_const (bc d * |y k - y' k|)
  have h := cs_compare hφ hG (fun r hr0 hr1 => by
    have hs : ∑ i, Real.tanh (y' i + r * (y i - y' i)) * (y i - y' i) =
        Real.tanh (y' k + r * (y k - y' k)) * (y k - y' k) := by
      refine sum_eq_single k (fun j _ hj => by rw [hk j hj, sub_self, mul_zero]) (by simp)
    rw [hs, abs_neg, ← mul_assoc, abs_mul]
    have hA := tanh_sq_angA_le hd hl0 hl (fun i => y' i + r * (y i - y' i))
    have hz : Real.tanh (y' k + r * (y k - y' k)) ^ 2 ≤ bc d := by
      have := h2u_tanh_sq_line_le hy' hy ⟨hr0, hr1⟩ k
      simp only [h2u_line] at this
      exact this.trans (max_le hyk' hyk)
    have hprod : |Real.tanh (angA lam fun i => y' i + r * (y i - y' i)) *
        Real.tanh (y' k + r * (y k - y' k))| ≤ bc d := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (Real.tanh (angA lam fun i => y' i + r * (y i - y' i)) -
        Real.tanh (y' k + r * (y k - y' k))), sq_nonneg (Real.tanh (angA lam fun i => y' i +
          r * (y i - y' i)) + Real.tanh (y' k + r * (y k - y' k)))]
    exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _))
  have e1 : (fun i => y' i + 1 * (y i - y' i)) = y := by funext i; ring
  have e0 : (fun i => y' i + 0 * (y i - y' i)) = y' := by funext i; ring
  have h' : |angA lam (fun i => y' i + 1 * (y i - y' i)) -
      angA lam (fun i => y' i + 0 * (y i - y' i))| ≤
      1 * (bc d * |y k - y' k|) - 0 * (bc d * |y k - y' k|) := h
  rw [e1, e0] at h'
  linarith

/-- **The secant weight is Lipschitz** in a single posterior child angle. -/
lemma secWt_lip {lam : ℝ} (hl0 : 0 ≤ lam) (y0 y1 y1' : α → ℝ) (k : α)
    (hk : ∀ j, j ≠ k → y1 j = y1' j) (i : α) :
    |secWt lam y0 y1 i - secWt lam y0 y1' i| ≤ 2 * |y1 k - y1' k| := by
  show |(∫ τ in (0 : ℝ)..1, Real.tanh (angA lam (h2u_line y0 y1 τ)) *
      Real.tanh (h2u_line y0 y1 τ i)) - ∫ τ in (0 : ℝ)..1, Real.tanh (angA lam (h2u_line y0 y1' τ)) *
      Real.tanh (h2u_line y0 y1' τ i)| ≤ 2 * |y1 k - y1' k|
  rw [← intervalIntegral.integral_sub ((h2u_continuous_integrand lam y0 y1 i).intervalIntegrable 0 1)
    ((h2u_continuous_integrand lam y0 y1' i).intervalIntegrable 0 1)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := 2 * |y1 k - y1' k|) (f := fun τ => Real.tanh (angA lam (h2u_line y0 y1 τ)) *
      Real.tanh (h2u_line y0 y1 τ i) - Real.tanh (angA lam (h2u_line y0 y1' τ)) *
      Real.tanh (h2u_line y0 y1' τ i)) (fun τ hτ => by
    rw [Set.uIoc_of_le zero_le_one] at hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    rw [Real.norm_eq_abs]
    refine (tanh_mul_lip _ _ _ _).trans ?_
    have hdiff : ∀ j, h2u_line y0 y1 τ j - h2u_line y0 y1' τ j = τ * (y1 j - y1' j) := fun j => by
      simp only [h2u_line]; ring
    have h1 := N.h4a_root_lip hl0 (h2u_line y0 y1 τ) (h2u_line y0 y1' τ)
    have hs : ∑ j, |h2u_line y0 y1 τ j - h2u_line y0 y1' τ j| = τ * |y1 k - y1' k| := by
      rw [sum_eq_single k (fun j _ hj => by rw [hdiff j, hk j hj, sub_self, mul_zero, abs_zero])
        (by simp), hdiff k, abs_mul, abs_of_nonneg hτ0.le]
    have hi : |h2u_line y0 y1 τ i - h2u_line y0 y1' τ i| ≤ τ * |y1 k - y1' k| := by
      rw [hdiff i, abs_mul, abs_of_nonneg hτ0.le]
      by_cases hik : i = k
      · rw [hik]
      · rw [hk i hik, sub_self, abs_zero, mul_zero]; positivity
    have hk0 : 0 ≤ |y1 k - y1' k| := abs_nonneg _
    nlinarith)
  simpa using hb

/-- Lower bound of the secant weight: parent occupancy `≥ c₀` along the segment (inputs in
`[0, β_c]`), child occupancy `≥ c` at both ends. -/
lemma secWt_ge {d : ℕ} (hd : 2 ≤ d) {lamLo lam c : ℝ} (hlo : 0 < lamLo) (hl0 : lamLo ≤ lam)
    (hl : lam ≤ lamc d) (hcard : Fintype.card α ≤ d + 1) (y0 y1 : α → ℝ) (hy0 : ∀ j, 0 ≤ y0 j)
    (hy1 : ∀ j, 0 ≤ y1 j) (hb0 : ∀ j, Real.tanh (y0 j) ^ 2 ≤ bc d)
    (hb1 : ∀ j, Real.tanh (y1 j) ^ 2 ≤ bc d) (i : α) (hc0 : 0 ≤ c) (hi0 : c ≤ Real.tanh (y0 i) ^ 2)
    (hi1 : c ≤ Real.tanh (y1 i) ^ 2) :
    Real.sqrt (c0 d lamLo) * Real.sqrt c ≤ secWt lam y0 y1 i := by
  have hlam : 0 ≤ lam := (lt_of_lt_of_le hlo hl0).le
  show _ ≤ ∫ τ in (0 : ℝ)..1, Real.tanh (angA lam (h2u_line y0 y1 τ)) *
      Real.tanh (h2u_line y0 y1 τ i)
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (c0 d lamLo) * Real.sqrt c ≤
      Real.tanh (angA lam (h2u_line y0 y1 τ)) * Real.tanh (h2u_line y0 y1 τ i) := by
    intro τ hτ
    have hA : c0 d lamLo ≤ Real.tanh (angA lam (h2u_line y0 y1 τ)) ^ 2 := by
      rw [tanh_sq_angA hlam]
      exact parOcc_ge hd hlo hl0 hl hcard _ (fun j => sq_nonneg _) fun j =>
        (h2u_tanh_sq_line_le hy0 hy1 hτ j).trans (max_le (hb0 j) (hb1 j))
    have hI : c ≤ Real.tanh (h2u_line y0 y1 τ i) ^ 2 :=
      (le_min hi0 hi1).trans (h2u_min_le_tanh_sq_line hy0 hy1 hτ i)
    have hA0 : 0 ≤ Real.tanh (angA lam (h2u_line y0 y1 τ)) := tanh_nonneg_of (h2u_angA_nonneg _ _)
    have hI0 : 0 ≤ Real.tanh (h2u_line y0 y1 τ i) := tanh_nonneg_of (h2u_line_nonneg hy0 hy1 hτ i)
    have h1 : Real.sqrt (c0 d lamLo) ≤ Real.tanh (angA lam (h2u_line y0 y1 τ)) := by
      rw [← Real.sqrt_sq hA0]; exact Real.sqrt_le_sqrt hA
    have h2 : Real.sqrt c ≤ Real.tanh (h2u_line y0 y1 τ i) := by
      rw [← Real.sqrt_sq hI0]; exact Real.sqrt_le_sqrt hI
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) hA0
  calc Real.sqrt (c0 d lamLo) * Real.sqrt c
      = ∫ _ in (0 : ℝ)..1, Real.sqrt (c0 d lamLo) * Real.sqrt c := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((h2u_continuous_integrand lam y0 y1 i).intervalIntegrable 0 1) hpt

/-- The secant weight is at most one. -/
lemma secWt_le_one (lam : ℝ) (y0 y1 : α → ℝ) (i : α) : secWt lam y0 y1 i ≤ 1 := by
  show ∫ τ in (0 : ℝ)..1, Real.tanh (angA lam (h2u_line y0 y1 τ)) *
      Real.tanh (h2u_line y0 y1 τ i) ≤ 1
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Real.tanh (angA lam (h2u_line y0 y1 τ)) * Real.tanh (h2u_line y0 y1 τ i) ≤ 1 := by
    intro τ _
    have h1 := (abs_le.1 (Real.abs_tanh_lt_one (angA lam (h2u_line y0 y1 τ))).le)
    have h2 := (abs_le.1 (Real.abs_tanh_lt_one (h2u_line y0 y1 τ i)).le)
    nlinarith
  calc _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
        ((h2u_continuous_integrand lam y0 y1 i).intervalIntegrable 0 1) intervalIntegrable_const hpt
    _ = 1 := by simp

/-! #### The divided difference `ddT` of `tanh²` -/

lemma g_lip (x x' : ℝ) :
    |2 * Real.tanh x * (1 - Real.tanh x ^ 2) - 2 * Real.tanh x' * (1 - Real.tanh x' ^ 2)| ≤
      4 * |x - x'| := by
  set t := Real.tanh x
  set t' := Real.tanh x'
  have ht := (abs_le.1 (Real.abs_tanh_lt_one x).le)
  have ht' := (abs_le.1 (Real.abs_tanh_lt_one x').le)
  have e : 2 * t * (1 - t ^ 2) - 2 * t' * (1 - t' ^ 2) = 2 * (t - t') * (1 - (t ^ 2 + t * t' + t' ^ 2)) := by
    ring
  rw [e, abs_mul, abs_mul]
  have hX : |1 - (t ^ 2 + t * t' + t' ^ 2)| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t + t'), sq_nonneg (t - t')]
  have hl := am_tanh_lip x x'
  have : |(2 : ℝ)| = 2 := by norm_num
  rw [this]
  nlinarith [abs_nonneg (t - t'), abs_nonneg (1 - (t ^ 2 + t * t' + t' ^ 2))]

lemma ddT_cont (a b : ℝ) : Continuous (fun τ : ℝ => 2 * Real.tanh (a + τ * (b - a)) *
    (1 - Real.tanh (a + τ * (b - a)) ^ 2)) := by
  have : Continuous (fun τ : ℝ => Real.tanh (a + τ * (b - a))) := continuous_rtanh.comp (by fun_prop)
  fun_prop

/-- `ddT` is `4`-Lipschitz in its second argument. -/
lemma ddT_lip (a b b' : ℝ) : |h2u_ddT a b - h2u_ddT a b'| ≤ 4 * |b - b'| := by
  unfold h2u_ddT
  rw [← intervalIntegral.integral_sub ((ddT_cont a b).intervalIntegrable 0 1)
    ((ddT_cont a b').intervalIntegrable 0 1)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := 4 * |b - b'|) (f := fun τ => 2 * Real.tanh (a + τ * (b - a)) *
      (1 - Real.tanh (a + τ * (b - a)) ^ 2) - 2 * Real.tanh (a + τ * (b' - a)) *
      (1 - Real.tanh (a + τ * (b' - a)) ^ 2)) (fun τ hτ => by
    rw [Set.uIoc_of_le zero_le_one] at hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    rw [Real.norm_eq_abs]
    refine (g_lip _ _).trans ?_
    rw [show a + τ * (b - a) - (a + τ * (b' - a)) = τ * (b - b') by ring, abs_mul,
      abs_of_nonneg hτ0.le]
    nlinarith [abs_nonneg (b - b')])
  simpa using hb

lemma between_of_line {a b τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    min a b ≤ a + τ * (b - a) ∧ a + τ * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

/-- Lower bound of `ddT` on the part of `[0,∞)` where `tanh² ∈ [c, B]`. -/
lemma ddT_ge {a b c B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hac : c ≤ Real.tanh a ^ 2)
    (hbc : c ≤ Real.tanh b ^ 2) (haB : Real.tanh a ^ 2 ≤ B) (hbB : Real.tanh b ^ 2 ≤ B) :
    2 * Real.sqrt c * (1 - B) ≤ h2u_ddT a b := by
  unfold h2u_ddT
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 2 * Real.sqrt c * (1 - B) ≤
      2 * Real.tanh (a + τ * (b - a)) * (1 - Real.tanh (a + τ * (b - a)) ^ 2) := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := between_of_line (a := a) (b := b) hτ.1 hτ.2
    have hx0 : 0 ≤ a + τ * (b - a) := le_trans (le_min ha hb) h1
    have hlo : c ≤ Real.tanh (a + τ * (b - a)) ^ 2 := by
      rcases le_total a b with h | h
      · rw [min_eq_left h] at h1; exact hac.trans (tanh_sq_mono ha h1)
      · rw [min_eq_right h] at h1; exact hbc.trans (tanh_sq_mono hb h1)
    have hhi : Real.tanh (a + τ * (b - a)) ^ 2 ≤ B := by
      rcases le_total a b with h | h
      · rw [max_eq_right h] at h2; exact (tanh_sq_mono hx0 h2).trans hbB
      · rw [max_eq_left h] at h2; exact (tanh_sq_mono hx0 h2).trans haB
    have ht0 : 0 ≤ Real.tanh (a + τ * (b - a)) := tanh_nonneg_of hx0
    have hsq : Real.sqrt c ≤ Real.tanh (a + τ * (b - a)) := by
      rw [← Real.sqrt_sq ht0]; exact Real.sqrt_le_sqrt hlo
    have h1B : 1 - B ≤ 1 - Real.tanh (a + τ * (b - a)) ^ 2 := by linarith
    have h1B0 : 0 ≤ 1 - B ∨ 1 - B < 0 := le_or_gt 0 (1 - B)
    rcases h1B0 with h0 | h0
    · have := mul_le_mul hsq h1B h0 ht0
      nlinarith
    · have : 0 ≤ 2 * Real.tanh (a + τ * (b - a)) * (1 - Real.tanh (a + τ * (b - a)) ^ 2) := by
        have := h2u_tanh_sq_le_one (a + τ * (b - a)); positivity
      have : 2 * Real.sqrt c * (1 - B) ≤ 0 := by
        have := Real.sqrt_nonneg c; nlinarith
      linarith
  calc 2 * Real.sqrt c * (1 - B) = ∫ _ in (0 : ℝ)..1, 2 * Real.sqrt c * (1 - B) := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((ddT_cont a b).intervalIntegrable 0 1) hpt

/-- `ddT ≤ 2`. -/
lemma ddT_le_two (a b : ℝ) : h2u_ddT a b ≤ 2 := by
  unfold h2u_ddT
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      2 * Real.tanh (a + τ * (b - a)) * (1 - Real.tanh (a + τ * (b - a)) ^ 2) ≤ 2 := by
    intro τ _
    have h1 := (abs_le.1 (Real.abs_tanh_lt_one (a + τ * (b - a))).le)
    have h2 := h2u_tanh_sq_le_one (a + τ * (b - a))
    have h3 := sq_nonneg (Real.tanh (a + τ * (b - a)))
    nlinarith
  calc _ ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
        ((ddT_cont a b).intervalIntegrable 0 1) intervalIntegrable_const hpt
    _ = 2 := by simp

end Angles

/-! ### Part 2. Messages, posteriors and angles on a heat tree -/

/-- The frozen statement of `tree_rec`, at a fixed alphabet. -/
def TRAt (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  ∀ (S : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ v : List α,
    occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The baseline angle `Y(p_u)`. -/
def yB (S : Finset (List α)) (lam : List α → ℝ) (u : List α) : ℝ := angY (occMsg S lam u)

/-- The posterior angle `Y(p*_u(β))`. -/
def yP (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α)) (u : List α) : ℝ :=
  angY (postMsg S lam l β u)

section Tree

variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {S : Finset (List α)}
  {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
include hd hlo hT

lemma hpos : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hT.lam_lo x hx)

lemma hbnd : ∀ v ∈ S, 0 < lam v ∧ lam v ≤ lamc d :=
  fun v hv => ⟨hpos hd hlo hT v hv, hT.lam_hi v hv⟩

lemma truncPin_sub (l : ℕ) (β : Finset (List α)) : truncPin S l β ⊆ S :=
  (filter_subset _ _).trans (filter_subset _ _)

include TR

lemma occ_mem (u : List α) : 0 ≤ occMsg S lam u ∧ occMsg S lam u ≤ bc d :=
  N.h4a_occ_mem TR hd S lam (hbnd hd hlo hT) u

lemma occ_mem_of_sub {X : Finset (List α)} (hX : X ⊆ S) (u : List α) :
    0 ≤ occMsg X lam u ∧ occMsg X lam u ≤ bc d :=
  N.h4a_occ_mem TR hd X lam (fun v hv => hbnd hd hlo hT v (hX hv)) u

lemma occ_ge_of_sub {X : Finset (List α)} (hX : X ⊆ S) {u : List α} (hu : u ∈ X) :
    c0 d lamLo ≤ occMsg X lam u := by
  rw [TR X lam (fun v hv => (hpos hd hlo hT v (hX hv)).le) u, if_pos hu]
  exact parOcc_ge hd hlo (hT.lam_lo u (hX hu)) (hT.lam_hi u (hX hu)) hT.card_le _
    (fun i => (occ_mem_of_sub hd hlo hT TR hX _).1) fun i => (occ_mem_of_sub hd hlo hT TR hX _).2

lemma occ_ge {u : List α} (hu : u ∈ S) : c0 d lamLo ≤ occMsg S lam u :=
  occ_ge_of_sub hd hlo hT TR (subset_refl S) hu

omit TR in
lemma post_eq {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    postMsg S lam l β u = occMsg (truncPin S l β) lam u := by
  unfold postMsg; rw [if_neg (by omega)]

lemma post_mem {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    0 ≤ postMsg S lam l β u ∧ postMsg S lam l β u ≤ bc d := by
  rw [post_eq hd hlo hT β hul]
  exact occ_mem_of_sub hd hlo hT TR (truncPin_sub hd hlo hT l β) u

omit TR in
lemma mem_truncPin {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    (hul : u.length + 2 ≤ l) : u ∈ truncPin S l β := by
  unfold truncPin
  refine mem_filter.2 ⟨mem_filter.2 ⟨hu, by omega⟩, fun s hs he => ?_⟩
  have hsl := (mem_filter.1 (hβ hs)).2
  have := congrArg List.length he
  rw [List.length_dropLast] at this
  omega

lemma post_ge {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    (hul : u.length + 2 ≤ l) : c0 d lamLo ≤ postMsg S lam l β u := by
  rw [post_eq hd hlo hT β (by omega)]
  exact occ_ge_of_sub hd hlo hT TR (truncPin_sub hd hlo hT l β) (mem_truncPin hd hlo hT hβ hu hul)

lemma occ_rec {u : List α} (hu : u ∈ S) :
    occMsg S lam u = parOcc (lam u) (fun i => occMsg S lam (u ++ [i])) := by
  rw [TR S lam (fun v hv => (hpos hd hlo hT v hv).le) u, if_pos hu]

lemma post_rec {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    (hul : u.length + 2 ≤ l) :
    postMsg S lam l β u = parOcc (lam u) (fun i => postMsg S lam l β (u ++ [i])) := by
  have hX := truncPin_sub hd hlo hT l β
  rw [post_eq hd hlo hT β (by omega), TR _ lam (fun v hv => (hpos hd hlo hT v (hX hv)).le) u,
    if_pos (mem_truncPin hd hlo hT hβ hu hul)]
  congr 1
  funext i
  rw [post_eq hd hlo hT β (by simp; omega)]

lemma tanh_sq_yB (u : List α) : Real.tanh (yB S lam u) ^ 2 = occMsg S lam u :=
  tanh_sq_angY (occ_mem hd hlo hT TR u).1 ((occ_mem hd hlo hT TR u).2.trans_lt (bc_lt_one hd))

lemma tanh_sq_yP {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    Real.tanh (yP S lam l β u) ^ 2 = postMsg S lam l β u :=
  tanh_sq_angY (post_mem hd hlo hT TR β hul).1
    ((post_mem hd hlo hT TR β hul).2.trans_lt (bc_lt_one hd))

lemma yB_rec {u : List α} (hu : u ∈ S) :
    angA (lam u) (fun j => yB S lam (u ++ [j])) = yB S lam u := by
  have hl0 := (hpos hd hlo hT u hu).le
  refine angY_eq_of_tanh_sq (h2u_angA_nonneg _ _) ?_
  rw [tanh_sq_angA hl0, occ_rec hd hlo hT TR hu]
  congr 1; funext j; exact tanh_sq_yB hd hlo hT TR _

lemma yP_rec {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    (hul : u.length + 2 ≤ l) :
    angA (lam u) (fun j => yP S lam l β (u ++ [j])) = yP S lam l β u := by
  have hl0 := (hpos hd hlo hT u hu).le
  refine angY_eq_of_tanh_sq (h2u_angA_nonneg _ _) ?_
  rw [tanh_sq_angA hl0, post_rec hd hlo hT TR hβ hu hul]
  congr 1; funext j; exact tanh_sq_yP hd hlo hT TR β (by simp; omega)

lemma yP_le {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    yP S lam l β u ≤ angY (bc d) :=
  angY_mono (post_mem hd hlo hT TR β hul).1 (post_mem hd hlo hT TR β hul).2 (bc_lt_one hd)

lemma Hrat_tanh {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    Hrat S lam l β u = (1 - Real.tanh (yP S lam l β u) ^ 2) / (1 - Real.tanh (yB S lam u) ^ 2) := by
  rw [tanh_sq_yP hd hlo hT TR β hul, tanh_sq_yB hd hlo hT TR]; rfl

lemma H_le {l : ℕ} (β : Finset (List α)) (u : List α) : Hrat S lam l β u ≤ 1 + lamc d := by
  have h1 := occ_mem hd hlo hT TR u
  have hq : 1 / (1 + lamc d) ≤ 1 - occMsg S lam u := by rw [← one_sub_bc hd]; linarith
  have hq0 : 0 < 1 / (1 + lamc d) := by have := lamc_pos hd; positivity
  have hp0 := postMsg_nonneg (hpos hd hlo hT) l β u
  unfold Hrat
  rw [div_le_iff₀ (lt_of_lt_of_le hq0 hq)]
  have := lamc_pos hd
  calc 1 - postMsg S lam l β u ≤ 1 := by linarith
    _ = (1 + lamc d) * (1 / (1 + lamc d)) := by field_simp
    _ ≤ (1 + lamc d) * (1 - occMsg S lam u) := mul_le_mul_of_nonneg_left hq (by linarith)

lemma H_ge {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    1 - bc d ≤ Hrat S lam l β u := by
  have h1 := occ_mem hd hlo hT TR u
  have h2 := post_mem hd hlo hT TR β hul
  have hq : 0 < 1 - occMsg S lam u := by linarith [bc_lt_one hd]
  unfold Hrat
  rw [le_div_iff₀ hq]
  nlinarith [bc_lt_one hd, bc_pos hd]

lemma H_pos {l : ℕ} (β : Finset (List α)) {u : List α} (hul : u.length < l) :
    0 < Hrat S lam l β u :=
  lt_of_lt_of_le (by linarith [bc_lt_one hd]) (H_ge hd hlo hT TR β hul)

omit TR in
lemma H_nonneg {l : ℕ} (β : Finset (List α)) (u : List α) : 0 ≤ Hrat S lam l β u :=
  Hrat_nonneg (hpos hd hlo hT) l β u

end Tree

/-! ### Part 3. The main tests of heat §2 (fixed definitions) and the (H7) identity -/

section Tests

variable {α : Type} [Fintype α] [DecidableEq α]
variable (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)

/-- `D_u = ddT(Y_u, Y*_u)/q_u`, i.e. `−Φ_u` of heat §2 (with its continuous value at one). -/
def Dd (β : Finset (List α)) (u : List α) : ℝ :=
  h2u_ddT (yB S lam u) (yP S lam l β u) / (1 - occMsg S lam u)

/-- Every vertex of the route of `v` (including `v` and the root) is free. -/
def RouteOK (v : List α) : Prop := ∀ t ∈ range (v.length + 1), v.take t ∈ S

instance routeOK_dec (v : List α) : Decidable (RouteOK S v) :=
  inferInstanceAs (Decidable (∀ t ∈ range (v.length + 1), v.take t ∈ S))

/-- `∏_{t<|v|} H_{v_t}`. -/
def Pr (β : Finset (List α)) (v : List α) : ℝ := ∏ t ∈ range v.length, Hrat S lam l β (v.take t)

/-- The route quantity `q_o D_o pathW(secW β)(v) / ∏_{t<|v|} H_{v_t}`. -/
def Qr (β : Finset (List α)) (v : List α) : ℝ :=
  (1 - occMsg S lam []) * Dd S lam l β [] * pathW (secW S lam l β) v / Pr S lam l β v

/-- **The function `U_v`** of heat §2 at the data `β` (closed form of `U_{vi} = −p_vL_iU_v`,
`U_o = −q_o`; `0` off free routes). -/
def Uf (β : Finset (List α)) (v : List α) : ℝ :=
  if RouteOK S v then (-1) ^ (v.length + 1) * (Qr S lam l β v / Dd S lam l β v) else 0

/-- The expectation over the data below `v` under the descendant law of `v`, the data outside
the subtree of `v` fixed (`E_v[· | B∖sub v]`). -/
def Ein (v : List α) (g : Finset (List α) → ℝ) (β : Finset (List α)) : ℝ :=
  hcE (subtree S v) lam (fun J => g (β \ subtree S v ∪ lev l J))

/-- The centring constant `c_v = F_v(1) = −E_v[(H_v − 1) U_v]`. -/
def cf (v : List α) (β : Finset (List α)) : ℝ :=
  -Ein S lam l v (fun β' => (Hrat S lam l β' v - 1) * Uf S lam l β' v) β

/-- **The main test** `M_v = F_v(H_v) = c_v + (H_v − 1) U_v` at `v`. -/
def Mt (v : List α) (β : Finset (List α)) : ℝ :=
  cf S lam l v β + (Hrat S lam l β v - 1) * Uf S lam l β v

/-- **The product-law test** at `v`: `M_v/H_v − Σ_i M_{vi}` (remainder, `|v| < L`), or `M_v/H_v`
(final test, `|v| = L`). -/
def Pt (L : ℕ) (v : List α) (β : Finset (List α)) : ℝ :=
  Mt S lam l v β / Hrat S lam l β v - if v.length < L then ∑ i, Mt S lam l (v ++ [i]) β else 0

variable {S lam l}

lemma routeOK_nil : RouteOK S ([] : List α) ↔ ([] : List α) ∈ S := by
  unfold RouteOK; simp

lemma routeOK_append (v : List α) (i : α) :
    RouteOK S (v ++ [i]) ↔ RouteOK S v ∧ v ++ [i] ∈ S := by
  unfold RouteOK
  simp only [List.length_append, List.length_singleton, mem_range]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, ?_⟩
    · have := h t (by omega)
      rwa [List.take_append_of_le_length (by omega)] at this
    · have := h (v.length + 1) (by omega)
      rwa [List.take_of_length_le (by simp)] at this
  · rintro ⟨h1, h2⟩ t ht
    rcases Nat.lt_or_ge t (v.length + 1) with h | h
    · rw [List.take_append_of_le_length (by omega)]; exact h1 t h
    · rw [List.take_of_length_le (by simp; omega)]; exact h2

lemma RouteOK.mem {v : List α} (h : RouteOK S v) : v ∈ S := by
  have := h v.length (by simp); rwa [List.take_length] at this

lemma RouteOK.take {v : List α} (h : RouteOK S v) {t : ℕ} (ht : t ≤ v.length) :
    RouteOK S (v.take t) := by
  intro t' ht'
  rw [List.take_take]
  refine h (min t' t) (mem_range.2 ?_)
  simp only [mem_range, List.length_take] at ht' ⊢
  omega

lemma Pr_append (β : Finset (List α)) (v : List α) (i : α) :
    Pr S lam l β (v ++ [i]) = Pr S lam l β v * Hrat S lam l β v := by
  unfold Pr
  rw [List.length_append, List.length_singleton, prod_range_succ,
    List.take_append_of_le_length le_rfl, List.take_length]
  congr 1
  exact prod_congr rfl fun t ht => by
    rw [List.take_append_of_le_length (by simp at ht; omega)]

lemma Qr_append (β : Finset (List α)) (v : List α) (i : α) (hP : Pr S lam l β v ≠ 0)
    (hH : Hrat S lam l β v ≠ 0) :
    Qr S lam l β (v ++ [i]) = Qr S lam l β v * secW S lam l β v i / Hrat S lam l β v := by
  unfold Qr
  rw [pathW_append_single, Pr_append]
  field_simp

lemma Uf_of_not {β : Finset (List α)} {v : List α} (h : ¬ RouteOK S v) : Uf S lam l β v = 0 := by
  unfold Uf; rw [if_neg h]

lemma Mt_of_not {β : Finset (List α)} {v : List α} (h : ¬ RouteOK S v) : Mt S lam l v β = 0 := by
  unfold Mt cf Ein
  simp only [Uf_of_not h, mul_zero, add_zero, neg_eq_zero]
  unfold hcE; simp

lemma Uf_nil {β : Finset (List α)} (hS : ([] : List α) ∈ S) (hD : Dd S lam l β [] ≠ 0) :
    Uf S lam l β [] = -(1 - occMsg S lam []) := by
  unfold Uf Qr Pr
  rw [if_pos (routeOK_nil.2 hS)]
  simp only [List.length_nil, range_zero, prod_empty, pathW_nil, zero_add, pow_one]
  field_simp

end Tests

section Ident

variable {α : Type} [Fintype α] [DecidableEq α]
variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {S : Finset (List α)}
  {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
include hd hlo hT TR

lemma Dd_ge {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    (hul : u.length + 2 ≤ l) : 2 * Real.sqrt (c0 d lamLo) * (1 - bc d) ≤ Dd S lam l β u := by
  have h1 := occ_mem hd hlo hT TR u
  have h2 := post_mem hd hlo hT TR (l := l) β (u := u) (by omega)
  have hq : 0 < 1 - occMsg S lam u := by linarith [bc_lt_one hd]
  have hdd := ddT_ge (a := yB S lam u) (b := yP S lam l β u) (c := c0 d lamLo) (B := bc d)
    (angY_nonneg _) (angY_nonneg _)
    (c0_pos hd hlo).le (by rw [tanh_sq_yB hd hlo hT TR]; exact occ_ge hd hlo hT TR hu)
    (by rw [tanh_sq_yP hd hlo hT TR β (by omega)]; exact post_ge hd hlo hT TR hβ hu hul)
    (by rw [tanh_sq_yB hd hlo hT TR]; exact h1.2)
    (by rw [tanh_sq_yP hd hlo hT TR β (by omega)]; exact h2.2)
  unfold Dd
  rw [le_div_iff₀ hq]
  have h0 : 0 ≤ 2 * Real.sqrt (c0 d lamLo) * (1 - bc d) := by
    have := bc_lt_one hd; have := Real.sqrt_nonneg (c0 d lamLo); nlinarith
  have hq1 : 1 - occMsg S lam u ≤ 1 := by linarith [h1.1]
  calc 2 * Real.sqrt (c0 d lamLo) * (1 - bc d) * (1 - occMsg S lam u)
      ≤ 2 * Real.sqrt (c0 d lamLo) * (1 - bc d) * 1 := mul_le_mul_of_nonneg_left hq1 h0
    _ ≤ _ := by rw [mul_one]; exact hdd

lemma Dd_pos {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    (hul : u.length + 2 ≤ l) : 0 < Dd S lam l β u := by
  refine lt_of_lt_of_le ?_ (Dd_ge hd hlo hT TR hβ hu hul)
  have := bc_lt_one hd
  have := Real.sqrt_pos.2 (c0_pos hd hlo)
  have : 0 < 1 - bc d := by linarith
  positivity

lemma Dd_le {l : ℕ} (β : Finset (List α)) (u : List α) : Dd S lam l β u ≤ 2 * (1 + lamc d) := by
  have h1 := occ_mem hd hlo hT TR u
  have hq : 1 / (1 + lamc d) ≤ 1 - occMsg S lam u := by rw [← one_sub_bc hd]; linarith
  have hlc := lamc_pos hd
  have hq0 : 0 < 1 / (1 + lamc d) := by positivity
  unfold Dd
  rw [div_le_iff₀ (lt_of_lt_of_le hq0 hq)]
  have h2 := ddT_le_two (yB S lam u) (yP S lam l β u)
  calc h2u_ddT (yB S lam u) (yP S lam l β u) ≤ 2 := h2
    _ = 2 * (1 + lamc d) * (1 / (1 + lamc d)) := by field_simp
    _ ≤ 2 * (1 + lamc d) * (1 - occMsg S lam u) := mul_le_mul_of_nonneg_left hq (by positivity)

lemma Pr_pos {l : ℕ} (β : Finset (List α)) {v : List α} (hvl : v.length < l) :
    0 < Pr S lam l β v :=
  prod_pos fun t ht => H_pos hd hlo hT TR β (by
    rw [List.length_take]; simp only [mem_range] at ht; omega)

/-- **(H7) on the main tests**: `(H_v − 1)U_v/H_v = Σᵢ(H_{vi} − 1)U_{vi}` (heat §2: "where
`U_i(H_i)=−p_vL_iU_v(H_v)` … By (H7)"), for `|v| + 3 ≤ l`. -/
lemma ident (H3 : H3At α) {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) (v : List α)
    (hvl : v.length + 3 ≤ l) :
    (Hrat S lam l β v - 1) * Uf S lam l β v / Hrat S lam l β v =
      ∑ i, (Hrat S lam l β (v ++ [i]) - 1) * Uf S lam l β (v ++ [i]) := by
  by_cases hR : RouteOK S v
  swap
  · rw [Uf_of_not hR, mul_zero, zero_div]
    refine (sum_eq_zero fun i _ => ?_).symm
    rw [Uf_of_not (fun h => hR ((routeOK_append v i).1 h).1), mul_zero]
  have hv := hR.mem
  have hP := hpos hd hlo hT
  have hlv := hP v hv
  set y0 : α → ℝ := fun j => yB S lam (v ++ [j]) with hy0
  set y1 : α → ℝ := fun j => yP S lam l β (v ++ [j]) with hy1
  have hA0 : angA (lam v) y0 = yB S lam v := yB_rec hd hlo hT TR hv
  have hA1 : angA (lam v) y1 = yP S lam l β v := yP_rec hd hlo hT TR hβ hv (by omega)
  have h7 := h2u_H7_identity hlv (y0 := y0) (y1 := y1) (fun i => angY_nonneg _)
    (fun i => angY_nonneg _) (P0 := occMsg S lam v) (P1 := postMsg S lam l β v)
    (Hv := Hrat S lam l β v) (by rw [hA0, tanh_sq_yB hd hlo hT TR])
    (by rw [hA1, tanh_sq_yP hd hlo hT TR β (by omega)]) rfl
  rw [hA0, hA1] at h7
  have hHc : ∀ i, (1 - Real.tanh (y1 i) ^ 2) / (1 - Real.tanh (y0 i) ^ 2) =
      Hrat S lam l β (v ++ [i]) := fun i =>
    (Hrat_tanh hd hlo hT TR (l := l) β (u := v ++ [i]) (by simp; omega)).symm
  simp only [hHc] at h7
  -- (H3) at `v`
  have h3 := H3 S lam (fun x hx => (hP x hx).le) l β hβ v hv (by omega)
  have hHv := H_pos hd hlo hT TR (l := l) β (u := v) (by omega)
  have hpv := occ_ge hd hlo hT TR hv
  have hp0 : 0 < occMsg S lam v := lt_of_lt_of_le (c0_pos hd hlo) hpv
  have hqv : 0 < 1 - occMsg S lam v := by linarith [(occ_mem hd hlo hT TR v).2, bc_lt_one hd]
  have hkey : (Hrat S lam l β v - 1) / Hrat S lam l β v =
      -occMsg S lam v * (∏ i, Hrat S lam l β (v ++ [i]) - 1) := by
    have hden : 0 < 1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i]) := by
      have : 0 ≤ ∏ i, Hrat S lam l β (v ++ [i]) := prod_nonneg fun i _ => H_nonneg hd hlo hT β _
      nlinarith
    rw [h3]; field_simp; ring
  rw [mul_comm (Hrat S lam l β v - 1), mul_div_assoc, hkey, h7, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : v ++ [i] ∈ S
  swap
  · rw [Hrat_notMem hβ hi]; ring
  by_cases heq : y1 i = y0 i
  · have : Hrat S lam l β (v ++ [i]) = 1 := by
      rw [← hHc i, heq, div_self]
      have := (occ_mem hd hlo hT TR (v ++ [i])).2
      rw [hy0]; simp only; rw [tanh_sq_yB hd hlo hT TR]; linarith [bc_lt_one hd]
    rw [this]; ring
  rw [if_neg heq]
  have hRi : RouteOK S (v ++ [i]) := (routeOK_append v i).2 ⟨hR, hi⟩
  have hDv := Dd_pos hd hlo hT TR hβ hv (by omega)
  have hDi := Dd_pos hd hlo hT TR hβ hi (by simp; omega)
  have hPr := Pr_pos hd hlo hT TR (l := l) β (v := v) (by omega)
  unfold Uf
  rw [if_pos hR, if_pos hRi, Qr_append β v i hPr.ne' hHv.ne', List.length_append,
    List.length_singleton]
  have hq0i : 1 - Real.tanh (y0 i) ^ 2 = 1 - occMsg S lam (v ++ [i]) := by
    rw [hy0]; simp only; rw [tanh_sq_yB hd hlo hT TR]
  have hqi : 0 < 1 - occMsg S lam (v ++ [i]) := by
    linarith [(occ_mem hd hlo hT TR (v ++ [i])).2, bc_lt_one hd]
  rw [hq0i]
  have hdv : h2u_ddT (yB S lam v) (yP S lam l β v) ≠ 0 := by
    intro h0; unfold Dd at hDv; rw [h0, zero_div] at hDv; exact lt_irrefl _ hDv
  have hdi : h2u_ddT (y0 i) (y1 i) ≠ 0 := by
    intro h0; unfold Dd at hDi; rw [hy0, hy1] at h0; simp only at h0; rw [h0, zero_div] at hDi
    exact lt_irrefl _ hDi
  have hw : h2u_secW (lam v) y0 y1 i = secW S lam l β v i := rfl
  rw [hw]
  unfold Dd
  rw [hy0, hy1] at hdi ⊢
  simp only at hdi ⊢
  field_simp
  ring

lemma Pt_eq (H3 : H3At α) {l L : ℕ} (hL : L + 2 = l) {β : Finset (List α)}
    (hβ : β ⊆ level S l) (v : List α) (hvL : v.length < L) :
    Pt S lam l L v β = cf S lam l v β / Hrat S lam l β v - ∑ i, cf S lam l (v ++ [i]) β := by
  have hHv := H_pos hd hlo hT TR (l := l) β (u := v) (by omega)
  have hid := ident hd hlo hT TR H3 hβ v (by omega)
  unfold Pt Mt
  rw [if_pos hvL, sum_add_distrib, ← hid]
  field_simp
  ring

end Ident

/-! ### Part 4. Route factors are log-Lipschitz in the posterior angles ((H8)) -/

section Route

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `β` and `β'` agree outside the subtree of `x`. -/
def Agree (x : List α) (β β' : Finset (List α)) : Prop := ∀ s, ¬ x <+: s → (s ∈ β ↔ s ∈ β')

lemma Agree.mono {x x' : List α} {β β' : Finset (List α)} (h : Agree x' β β') (hx : x <+: x') :
    Agree x β β' := fun s hs => h s fun h' => hs (hx.trans h')

lemma Agree.symm {x : List α} {β β' : Finset (List α)} (h : Agree x β β') : Agree x β' β :=
  fun s hs => (h s hs).symm

lemma Agree.inside_sib {v : List α} {i k : α} (hik : i ≠ k) {β β' : Finset (List α)}
    (h : Agree (v ++ [k]) β β') : ∀ s, v ++ [i] <+: s → (s ∈ β ↔ s ∈ β') := fun s hs =>
  h s fun hk => hik (pre_child_eq hs hk)

/-- The constants of the route estimates. -/
def KD (d : ℕ) (lamLo : ℝ) : ℝ := 4 / (2 * Real.sqrt (c0 d lamLo) * (1 - bc d))
def K1 (d : ℕ) : ℝ := 2 * bc d / (1 - bc d)
def K2 (d : ℕ) (lamLo : ℝ) : ℝ := (2 / c0 d lamLo) / (1 - bc d)
def KQ (d : ℕ) (lamLo : ℝ) : ℝ := KD d lamLo + K1 d + K2 d lamLo

variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
include hd hlo

lemma Dmin_pos : 0 < 2 * Real.sqrt (c0 d lamLo) * (1 - bc d) := by
  have := bc_lt_one hd
  have := Real.sqrt_pos.2 (c0_pos hd hlo)
  have : 0 < 1 - bc d := by linarith
  positivity

lemma KD_nonneg : 0 ≤ KD d lamLo := by unfold KD; have := Dmin_pos hd hlo; positivity
omit hlo in
lemma K1_nonneg : 0 ≤ K1 d := by
  unfold K1; have := bc_pos hd; have := bc_lt_one hd; have : 0 < 1 - bc d := by linarith
  positivity
lemma K2_nonneg : 0 ≤ K2 d lamLo := by
  unfold K2; have := c0_pos hd hlo; have := bc_lt_one hd; have : 0 < 1 - bc d := by linarith
  positivity
lemma KQ_nonneg : 0 ≤ KQ d lamLo := by
  unfold KQ; linarith [KD_nonneg hd hlo, K1_nonneg (d := d) hd, K2_nonneg hd hlo]

variable {S : Finset (List α)} {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
include hT TR

lemma contr {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {v : List α} (hv : v ∈ S) (hvl : v.length + 2 ≤ l) (k : α) (hag : Agree (v ++ [k]) β β') :
    |yP S lam l β v - yP S lam l β' v| ≤ bc d * |yP S lam l β (v ++ [k]) - yP S lam l β' (v ++ [k])| := by
  rw [← yP_rec hd hlo hT TR hβ hv hvl, ← yP_rec hd hlo hT TR hβ' hv hvl]
  have hl := hT.lam_hi v hv
  have hl0 := (hpos hd hlo hT v hv).le
  refine angA_contr hd hl0 hl _ _ k (fun j hj => ?_) (fun j => angY_nonneg _)
    (fun j => angY_nonneg _) ?_ ?_
  · unfold yP; rw [postMsg_local (hag.inside_sib hj)]
  · rw [tanh_sq_yP hd hlo hT TR (l := l) β (by simp; omega)]
    exact (post_mem hd hlo hT TR β (by simp; omega)).2
  · rw [tanh_sq_yP hd hlo hT TR (l := l) β' (by simp; omega)]
    exact (post_mem hd hlo hT TR β' (by simp; omega)).2

lemma yP_diff_le {l : ℕ} (β β' : Finset (List α)) {u : List α} (hul : u.length < l) :
    |yP S lam l β u - yP S lam l β' u| ≤ angY (bc d) := by
  have h1 := yP_le hd hlo hT TR β hul
  have h2 := yP_le hd hlo hT TR β' hul
  have h3 := angY_nonneg (postMsg S lam l β u)
  have h4 := angY_nonneg (postMsg S lam l β' u)
  unfold yP at *
  rw [abs_le]; constructor <;> linarith

lemma logH_lip {l : ℕ} (β β' : Finset (List α)) {u : List α} (hul : u.length < l) :
    |Real.log (Hrat S lam l β u) - Real.log (Hrat S lam l β' u)| ≤
      2 * |yP S lam l β u - yP S lam l β' u| := by
  rw [Hrat_tanh hd hlo hT TR β hul, Hrat_tanh hd hlo hT TR β' hul]
  have hq : 0 < 1 - Real.tanh (yB S lam u) ^ 2 := by
    rw [tanh_sq_yB hd hlo hT TR]; linarith [(occ_mem hd hlo hT TR u).2, bc_lt_one hd]
  have h1 : 0 < 1 - Real.tanh (yP S lam l β u) ^ 2 := by
    rw [tanh_sq_yP hd hlo hT TR β hul]; linarith [(post_mem hd hlo hT TR β hul).2, bc_lt_one hd]
  have h2 : 0 < 1 - Real.tanh (yP S lam l β' u) ^ 2 := by
    rw [tanh_sq_yP hd hlo hT TR β' hul]; linarith [(post_mem hd hlo hT TR β' hul).2, bc_lt_one hd]
  rw [Real.log_div h1.ne' hq.ne', Real.log_div h2.ne' hq.ne', sub_sub_sub_cancel_right]
  exact abs_log_one_sub_tanh_sq _ _

lemma secW_ge {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hu : u ∈ S)
    {j : α} (hj : u ++ [j] ∈ S) (hul : u.length + 3 ≤ l) : c0 d lamLo ≤ secW S lam l β u j := by
  have h := secWt_ge hd hlo (hT.lam_lo u hu) (hT.lam_hi u hu) hT.card_le
    (fun k => yB S lam (u ++ [k])) (fun k => yP S lam l β (u ++ [k])) (fun k => angY_nonneg _)
    (fun k => angY_nonneg _) (fun k => by rw [tanh_sq_yB hd hlo hT TR]; exact (occ_mem hd hlo hT TR _).2)
    (fun k => by
      rw [tanh_sq_yP hd hlo hT TR (l := l) β (by simp; omega)]
      exact (post_mem hd hlo hT TR β (by simp; omega)).2) j (c0_pos hd hlo).le
    (by rw [tanh_sq_yB hd hlo hT TR]; exact occ_ge hd hlo hT TR hj)
    (by rw [tanh_sq_yP hd hlo hT TR (l := l) β (by simp; omega)]
        exact post_ge hd hlo hT TR hβ hj (by simp; omega))
  rw [Real.mul_self_sqrt (c0_pos hd hlo).le] at h
  exact h

lemma secW_lip {l : ℕ} (β β' : Finset (List α)) {v : List α} (hv : v ∈ S) (k i : α)
    (hag : Agree (v ++ [k]) β β') :
    |secW S lam l β v i - secW S lam l β' v i| ≤
      2 * |yP S lam l β (v ++ [k]) - yP S lam l β' (v ++ [k])| :=
  secWt_lip (hpos hd hlo hT v hv).le _ _ _ k (fun j hj => by
    show angY _ = angY _; rw [postMsg_local (hag.inside_sib hj)]) i

lemma Dd_ll {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {u : List α} (hu : u ∈ S) (hul : u.length + 2 ≤ l) :
    |Real.log (Dd S lam l β u) - Real.log (Dd S lam l β' u)| ≤
      KD d lamLo * |yP S lam l β u - yP S lam l β' u| := by
  have hq : 0 < 1 - occMsg S lam u := by linarith [(occ_mem hd hlo hT TR u).2, bc_lt_one hd]
  have hD1 := Dd_ge hd hlo hT TR hβ hu hul
  have hD2 := Dd_ge hd hlo hT TR hβ' hu hul
  have hm := Dmin_pos hd hlo
  -- ddT lower bounds
  have hdd : ∀ b : Finset (List α), b ⊆ level S l →
      2 * Real.sqrt (c0 d lamLo) * (1 - bc d) ≤ h2u_ddT (yB S lam u) (yP S lam l b u) := by
    intro b hb
    have := Dd_ge hd hlo hT TR hb hu hul
    unfold Dd at this
    have hq1 : 1 - occMsg S lam u ≤ 1 := by linarith [(occ_mem hd hlo hT TR u).1]
    exact ddT_ge (angY_nonneg _) (angY_nonneg _) (c0_pos hd hlo).le
      (by rw [tanh_sq_yB hd hlo hT TR]; exact occ_ge hd hlo hT TR hu)
      (by rw [tanh_sq_yP hd hlo hT TR b (by omega)]; exact post_ge hd hlo hT TR hb hu hul)
      (by rw [tanh_sq_yB hd hlo hT TR]; exact (occ_mem hd hlo hT TR u).2)
      (by rw [tanh_sq_yP hd hlo hT TR b (by omega)]; exact (post_mem hd hlo hT TR b (by omega)).2)
  unfold Dd
  rw [Real.log_div (lt_of_lt_of_le hm (hdd β hβ)).ne' hq.ne',
    Real.log_div (lt_of_lt_of_le hm (hdd β' hβ')).ne' hq.ne', sub_sub_sub_cancel_right]
  refine (abs_log_sub_le hm (hdd β hβ) (hdd β' hβ')).trans ?_
  have := ddT_lip (yB S lam u) (yP S lam l β u) (yP S lam l β' u)
  unfold KD
  rw [div_le_iff₀ hm]
  calc |h2u_ddT (yB S lam u) (yP S lam l β u) - h2u_ddT (yB S lam u) (yP S lam l β' u)|
      ≤ 4 * |yP S lam l β u - yP S lam l β' u| := this
    _ = 4 / (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)) * |yP S lam l β u - yP S lam l β' u| *
        (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hm.ne']

lemma pathW_pos {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) :
    ∀ u : List α, RouteOK S u → u.length + 2 ≤ l → 0 < pathW (secW S lam l β) u := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro _ _; simp
  | append_singleton u j ih =>
    intro hR hl
    obtain ⟨hRu, hj⟩ := (routeOK_append u j).1 hR
    simp only [List.length_append, List.length_singleton] at hl
    rw [pathW_append_single]
    exact mul_pos (ih hRu (by omega))
      (lt_of_lt_of_le (c0_pos hd hlo) (secW_ge hd hlo hT TR hβ hRu.mem hj (by omega)))

/-- **The route induction** (the geometric series of (H8)): along a free route, the root angle,
`log ∏H` and `log pathW(secW)` move by at most `1`, `K₁`, `K₂` times the angle change at the end
of the route, when the data change only below that end. -/
lemma route_ll {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l) :
    ∀ u : List α, RouteOK S u → u.length + 2 ≤ l → Agree u β β' →
      |yP S lam l β [] - yP S lam l β' []| ≤ |yP S lam l β u - yP S lam l β' u| ∧
      |Real.log (Pr S lam l β u) - Real.log (Pr S lam l β' u)| ≤
        K1 d * |yP S lam l β u - yP S lam l β' u| ∧
      |Real.log (pathW (secW S lam l β) u) - Real.log (pathW (secW S lam l β') u)| ≤
        K2 d lamLo * |yP S lam l β u - yP S lam l β' u| := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _ _ _
    refine ⟨le_rfl, ?_, ?_⟩
    · simp only [Pr, List.length_nil, range_zero, prod_empty, sub_self, abs_zero]
      exact mul_nonneg (K1_nonneg hd) (abs_nonneg _)
    · simp only [pathW_nil, sub_self, abs_zero]
      exact mul_nonneg (K2_nonneg hd hlo) (abs_nonneg _)
  | append_singleton u j ih =>
    intro hR hl hag
    obtain ⟨hRu, hj⟩ := (routeOK_append u j).1 hR
    have hu := hRu.mem
    simp only [List.length_append, List.length_singleton] at hl
    obtain ⟨h0, h1, h2⟩ := ih hRu (by omega) (hag.mono (List.prefix_append u [j]))
    have hc := contr hd hlo hT TR hβ hβ' hu (by omega) j hag
    set Δu := |yP S lam l β u - yP S lam l β' u|
    set Δj := |yP S lam l β (u ++ [j]) - yP S lam l β' (u ++ [j])|
    have hb0 := bc_pos hd
    have hb1 := bc_lt_one hd
    have hΔj : 0 ≤ Δj := abs_nonneg _
    have hΔu : 0 ≤ Δu := abs_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · rw [Pr_append, Pr_append,
        Real.log_mul (Pr_pos hd hlo hT TR (l := l) β (by omega)).ne'
          (H_pos hd hlo hT TR β (by omega)).ne',
        Real.log_mul (Pr_pos hd hlo hT TR (l := l) β' (by omega)).ne'
          (H_pos hd hlo hT TR β' (by omega)).ne']
      have hH := logH_lip hd hlo hT TR (l := l) β β' (u := u) (by omega)
      have e : (K1 d + 2) * bc d = K1 d := by
        have hne : 1 - bc d ≠ 0 := by linarith
        unfold K1; field_simp; ring
      calc |Real.log (Pr S lam l β u) + Real.log (Hrat S lam l β u) -
            (Real.log (Pr S lam l β' u) + Real.log (Hrat S lam l β' u))|
          ≤ |Real.log (Pr S lam l β u) - Real.log (Pr S lam l β' u)| +
            |Real.log (Hrat S lam l β u) - Real.log (Hrat S lam l β' u)| := by
            rw [show Real.log (Pr S lam l β u) + Real.log (Hrat S lam l β u) -
              (Real.log (Pr S lam l β' u) + Real.log (Hrat S lam l β' u)) =
              (Real.log (Pr S lam l β u) - Real.log (Pr S lam l β' u)) +
              (Real.log (Hrat S lam l β u) - Real.log (Hrat S lam l β' u)) by ring]
            exact abs_add_le _ _
        _ ≤ (K1 d + 2) * Δu := by linarith
        _ ≤ (K1 d + 2) * (bc d * Δj) :=
            mul_le_mul_of_nonneg_left hc (by linarith [K1_nonneg (d := d) hd])
        _ = K1 d * Δj := by rw [← mul_assoc, e]
    · have hwp := pathW_pos hd hlo hT TR hβ u hRu (by omega)
      have hwp' := pathW_pos hd hlo hT TR hβ' u hRu (by omega)
      have hs := secW_ge hd hlo hT TR hβ hu hj (by omega)
      have hs' := secW_ge hd hlo hT TR hβ' hu hj (by omega)
      have hc0 := c0_pos hd hlo
      rw [pathW_append_single, pathW_append_single,
        Real.log_mul hwp.ne' (lt_of_lt_of_le hc0 hs).ne',
        Real.log_mul hwp'.ne' (lt_of_lt_of_le hc0 hs').ne']
      have hw := (abs_log_sub_le hc0 hs hs').trans
        (div_le_div_of_nonneg_right (secW_lip hd hlo hT TR (l := l) β β' hu j j hag) hc0.le)
      have e : K2 d lamLo * bc d + 2 / c0 d lamLo = K2 d lamLo := by
        have hne : 1 - bc d ≠ 0 := by linarith
        unfold K2; field_simp; ring
      calc |Real.log (pathW (secW S lam l β) u) + Real.log (secW S lam l β u j) -
            (Real.log (pathW (secW S lam l β') u) + Real.log (secW S lam l β' u j))|
          ≤ |Real.log (pathW (secW S lam l β) u) - Real.log (pathW (secW S lam l β') u)| +
            |Real.log (secW S lam l β u j) - Real.log (secW S lam l β' u j)| := by
            rw [show Real.log (pathW (secW S lam l β) u) + Real.log (secW S lam l β u j) -
              (Real.log (pathW (secW S lam l β') u) + Real.log (secW S lam l β' u j)) =
              (Real.log (pathW (secW S lam l β) u) - Real.log (pathW (secW S lam l β') u)) +
              (Real.log (secW S lam l β u j) - Real.log (secW S lam l β' u j)) by ring]
            exact abs_add_le _ _
        _ ≤ K2 d lamLo * Δu + 2 * Δj / c0 d lamLo := add_le_add h2 hw
        _ ≤ K2 d lamLo * (bc d * Δj) + 2 * Δj / c0 d lamLo :=
            add_le_add (mul_le_mul_of_nonneg_left hc (K2_nonneg hd hlo)) le_rfl
        _ = (K2 d lamLo * bc d + 2 / c0 d lamLo) * Δj := by ring
        _ = K2 d lamLo * Δj := by rw [e]

lemma Qr_pos {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hR : RouteOK S u)
    (hl : u.length + 2 ≤ l) : 0 < Qr S lam l β u := by
  have h0 : ([] : List α) ∈ S := hR 0 (by simp)
  have hq : 0 < 1 - occMsg S lam [] := by linarith [(occ_mem hd hlo hT TR []).2, bc_lt_one hd]
  have hD : 0 < Dd S lam l β [] := Dd_pos hd hlo hT TR hβ h0 (by simp only [List.length_nil]; omega)
  have hw : 0 < pathW (secW S lam l β) u := pathW_pos hd hlo hT TR hβ u hR hl
  have hP : 0 < Pr S lam l β u := Pr_pos hd hlo hT TR (l := l) β (v := u) (by omega)
  unfold Qr
  exact div_pos (mul_pos (mul_pos hq hD) hw) hP

lemma Qr_ll {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {u : List α} (hR : RouteOK S u) (hl : u.length + 2 ≤ l) (hag : Agree u β β') :
    |Real.log (Qr S lam l β u) - Real.log (Qr S lam l β' u)| ≤
      KQ d lamLo * |yP S lam l β u - yP S lam l β' u| := by
  have h0 : ([] : List α) ∈ S := hR 0 (by simp)
  obtain ⟨hr0, hr1, hr2⟩ := route_ll hd hlo hT TR hβ hβ' u hR hl hag
  have hl0 : ([] : List α).length + 2 ≤ l := by simp only [List.length_nil]; omega
  have hD := Dd_ll hd hlo hT TR hβ hβ' h0 hl0
  have hq : 0 < 1 - occMsg S lam [] := by linarith [(occ_mem hd hlo hT TR []).2, bc_lt_one hd]
  have hD1 := Dd_pos hd hlo hT TR hβ h0 hl0
  have hD2 := Dd_pos hd hlo hT TR hβ' h0 hl0
  have hw1 := pathW_pos hd hlo hT TR hβ u hR hl
  have hw2 := pathW_pos hd hlo hT TR hβ' u hR hl
  have hP1 := Pr_pos hd hlo hT TR β (l := l) (v := u) (by omega)
  have hP2 := Pr_pos hd hlo hT TR β' (l := l) (v := u) (by omega)
  unfold Qr
  rw [Real.log_div (mul_pos (mul_pos hq hD1) hw1).ne' hP1.ne',
    Real.log_div (mul_pos (mul_pos hq hD2) hw2).ne' hP2.ne',
    Real.log_mul (mul_pos hq hD1).ne' hw1.ne', Real.log_mul (mul_pos hq hD2).ne' hw2.ne',
    Real.log_mul hq.ne' hD1.ne', Real.log_mul hq.ne' hD2.ne']
  have hKD := KD_nonneg hd hlo
  have e : Real.log (1 - occMsg S lam []) + Real.log (Dd S lam l β []) +
      Real.log (pathW (secW S lam l β) u) - Real.log (Pr S lam l β u) -
      (Real.log (1 - occMsg S lam []) + Real.log (Dd S lam l β' []) +
        Real.log (pathW (secW S lam l β') u) - Real.log (Pr S lam l β' u)) =
      (Real.log (Dd S lam l β []) - Real.log (Dd S lam l β' [])) +
      (Real.log (pathW (secW S lam l β) u) - Real.log (pathW (secW S lam l β') u)) -
      (Real.log (Pr S lam l β u) - Real.log (Pr S lam l β' u)) := by ring
  rw [e]
  have hDo : |Real.log (Dd S lam l β []) - Real.log (Dd S lam l β' [])| ≤
      KD d lamLo * |yP S lam l β u - yP S lam l β' u| :=
    hD.trans (mul_le_mul_of_nonneg_left hr0 hKD)
  unfold KQ
  calc _ ≤ |Real.log (Dd S lam l β []) - Real.log (Dd S lam l β' [])| +
        |Real.log (pathW (secW S lam l β) u) - Real.log (pathW (secW S lam l β') u)| +
        |Real.log (Pr S lam l β u) - Real.log (Pr S lam l β' u)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

end Route

/-! ### Part 4b. Bounds on `U` -/

section UfBounds

variable {α : Type} [Fintype α] [DecidableEq α]

def KU (d : ℕ) (lamLo : ℝ) : ℝ := Real.exp ((KQ d lamLo + KD d lamLo) * angY (bc d))
def KS (d : ℕ) (lamLo : ℝ) : ℝ := KQ d lamLo * bc d + 2 / c0 d lamLo + 2 * bc d
def KW (d : ℕ) (lamLo : ℝ) : ℝ :=
  2 * (1 + lamc d) / ((1 - bc d) * (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)))

variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
include hd hlo

lemma KU_pos : 0 < KU d lamLo := Real.exp_pos _
lemma KS_nonneg : 0 ≤ KS d lamLo := by
  unfold KS; have := KQ_nonneg hd hlo; have := bc_pos hd; have := c0_pos hd hlo; positivity
lemma KW_nonneg : 0 ≤ KW d lamLo := by
  unfold KW; have := Dmin_pos hd hlo; have := lamc_pos hd; have := bc_lt_one hd
  have : 0 < 1 - bc d := by linarith
  positivity

variable {S : Finset (List α)} {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
include hT TR

lemma Ua_pos {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hR : RouteOK S u)
    (hl : u.length + 2 ≤ l) : 0 < Qr S lam l β u / Dd S lam l β u :=
  div_pos (Qr_pos hd hlo hT TR hβ hR hl) (Dd_pos hd hlo hT TR hβ hR.mem hl)

lemma abs_Uf {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {u : List α} (hR : RouteOK S u)
    (hl : u.length + 2 ≤ l) : |Uf S lam l β u| = Qr S lam l β u / Dd S lam l β u := by
  unfold Uf
  rw [if_pos hR, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Ua_pos hd hlo hT TR hβ hR hl)]

lemma Ua_ll {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {u : List α} (hR : RouteOK S u) (hl : u.length + 2 ≤ l) (hag : Agree u β β') :
    |Real.log (Qr S lam l β u / Dd S lam l β u) - Real.log (Qr S lam l β' u / Dd S lam l β' u)| ≤
      (KQ d lamLo + KD d lamLo) * |yP S lam l β u - yP S lam l β' u| := by
  rw [Real.log_div (Qr_pos hd hlo hT TR hβ hR hl).ne' (Dd_pos hd hlo hT TR hβ hR.mem hl).ne',
    Real.log_div (Qr_pos hd hlo hT TR hβ' hR hl).ne' (Dd_pos hd hlo hT TR hβ' hR.mem hl).ne']
  have h1 := Qr_ll hd hlo hT TR hβ hβ' hR hl hag
  have h2 := Dd_ll hd hlo hT TR hβ hβ' hR.mem hl
  rw [show Real.log (Qr S lam l β u) - Real.log (Dd S lam l β u) -
      (Real.log (Qr S lam l β' u) - Real.log (Dd S lam l β' u)) =
      (Real.log (Qr S lam l β u) - Real.log (Qr S lam l β' u)) -
      (Real.log (Dd S lam l β u) - Real.log (Dd S lam l β' u)) by ring]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **The ratio bound for `U`** under a change of the data below `u`. -/
lemma Uf_ratio {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {u : List α} (hl : u.length + 2 ≤ l) (hag : Agree u β β') :
    |Uf S lam l β u| ≤ KU d lamLo * |Uf S lam l β' u| := by
  by_cases hR : RouteOK S u
  · rw [abs_Uf hd hlo hT TR hβ hR hl, abs_Uf hd hlo hT TR hβ' hR hl]
    have h := le_mul_exp_of_abs_log (Ua_pos hd hlo hT TR hβ hR hl) (Ua_pos hd hlo hT TR hβ' hR hl)
      (Ua_ll hd hlo hT TR hβ hβ' hR hl hag)
    refine h.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ua_pos hd hlo hT TR hβ' hR hl).le
    exact mul_le_mul_of_nonneg_left (yP_diff_le hd hlo hT TR β β' (by omega))
      (by linarith [KQ_nonneg hd hlo, KD_nonneg hd hlo])
  · rw [Uf_of_not hR, Uf_of_not hR, abs_zero, mul_zero]

/-- **`U` is Lipschitz in its own posterior angle** under a change of the data below `u`. -/
lemma Uf_lip {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {u : List α} (hl : u.length + 2 ≤ l) (hag : Agree u β β') :
    |Uf S lam l β u - Uf S lam l β' u| ≤ max |Uf S lam l β u| |Uf S lam l β' u| *
      ((KQ d lamLo + KD d lamLo) * |yP S lam l β u - yP S lam l β' u|) := by
  by_cases hR : RouteOK S u
  · rw [abs_Uf hd hlo hT TR hβ hR hl, abs_Uf hd hlo hT TR hβ' hR hl]
    have e : Uf S lam l β u - Uf S lam l β' u = (-1) ^ (u.length + 1) *
        (Qr S lam l β u / Dd S lam l β u - Qr S lam l β' u / Dd S lam l β' u) := by
      unfold Uf; rw [if_pos hR, if_pos hR]; ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (sub_le_max_mul_log (Ua_pos hd hlo hT TR hβ hR hl) (Ua_pos hd hlo hT TR hβ' hR hl)).trans ?_
    exact mul_le_mul_of_nonneg_left (Ua_ll hd hlo hT TR hβ hβ' hR hl hag)
      (le_max_of_le_left (Ua_pos hd hlo hT TR hβ hR hl).le)
  · rw [Uf_of_not hR, Uf_of_not hR, sub_self, abs_zero]; simp

/-- **`U_{vi}` is Lipschitz in a sibling's posterior angle** (`i ≠ k`, data changed below `vk`). -/
lemma Uf_sib {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {v : List α} (hl : v.length + 3 ≤ l) {i k : α} (hik : i ≠ k) (hag : Agree (v ++ [k]) β β') :
    |Uf S lam l β (v ++ [i]) - Uf S lam l β' (v ++ [i])| ≤
      max |Uf S lam l β (v ++ [i])| |Uf S lam l β' (v ++ [i])| *
        (KS d lamLo * |yP S lam l β (v ++ [k]) - yP S lam l β' (v ++ [k])|) := by
  by_cases hRi : RouteOK S (v ++ [i])
  swap
  · rw [Uf_of_not hRi, Uf_of_not hRi, sub_self, abs_zero]; simp
  obtain ⟨hR, hi⟩ := (routeOK_append v i).1 hRi
  have hv := hR.mem
  have hli : (v ++ [i]).length + 2 ≤ l := by simp; omega
  rw [abs_Uf hd hlo hT TR hβ hRi hli, abs_Uf hd hlo hT TR hβ' hRi hli]
  have e : Uf S lam l β (v ++ [i]) - Uf S lam l β' (v ++ [i]) = (-1) ^ ((v ++ [i]).length + 1) *
      (Qr S lam l β (v ++ [i]) / Dd S lam l β (v ++ [i]) -
        Qr S lam l β' (v ++ [i]) / Dd S lam l β' (v ++ [i])) := by
    unfold Uf; rw [if_pos hRi, if_pos hRi]; ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (sub_le_max_mul_log (Ua_pos hd hlo hT TR hβ hRi hli) (Ua_pos hd hlo hT TR hβ' hRi hli)).trans
    (mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left (Ua_pos hd hlo hT TR hβ hRi hli).le))
  -- the log difference
  have hDi : Dd S lam l β (v ++ [i]) = Dd S lam l β' (v ++ [i]) := by
    unfold Dd yP; rw [postMsg_local (hag.inside_sib hik)]
  have hPr := Pr_pos hd hlo hT TR (l := l) β (v := v) (by omega)
  have hPr' := Pr_pos hd hlo hT TR (l := l) β' (v := v) (by omega)
  have hH := H_pos hd hlo hT TR (l := l) β (u := v) (by omega)
  have hH' := H_pos hd hlo hT TR (l := l) β' (u := v) (by omega)
  have hQ := Qr_pos hd hlo hT TR hβ hR (by omega)
  have hQ' := Qr_pos hd hlo hT TR hβ' hR (by omega)
  have hc0 := c0_pos hd hlo
  have hw := secW_ge hd hlo hT TR hβ hv hi hl
  have hw' := secW_ge hd hlo hT TR hβ' hv hi hl
  have hDp := Dd_pos hd hlo hT TR hβ hi hli
  rw [Qr_append β v i hPr.ne' hH.ne', Qr_append β' v i hPr'.ne' hH'.ne', ← hDi,
    Real.log_div (div_pos (mul_pos hQ (lt_of_lt_of_le hc0 hw)) hH).ne' hDp.ne',
    Real.log_div (div_pos (mul_pos hQ' (lt_of_lt_of_le hc0 hw')) hH').ne' hDp.ne',
    Real.log_div (mul_pos hQ (lt_of_lt_of_le hc0 hw)).ne' hH.ne',
    Real.log_div (mul_pos hQ' (lt_of_lt_of_le hc0 hw')).ne' hH'.ne',
    Real.log_mul hQ.ne' (lt_of_lt_of_le hc0 hw).ne', Real.log_mul hQ'.ne' (lt_of_lt_of_le hc0 hw').ne']
  have hagv : Agree v β β' := hag.mono (List.prefix_append v [k])
  have h1 := Qr_ll hd hlo hT TR hβ hβ' hR (by omega) hagv
  have h2 := (abs_log_sub_le hc0 hw hw').trans
    (div_le_div_of_nonneg_right (secW_lip hd hlo hT TR (l := l) β β' hv k i hag) hc0.le)
  have h3 := logH_lip hd hlo hT TR (l := l) β β' (u := v) (by omega)
  have hc := contr hd hlo hT TR hβ hβ' hv (by omega) k hag
  set Δv := |yP S lam l β v - yP S lam l β' v|
  set Δk := |yP S lam l β (v ++ [k]) - yP S lam l β' (v ++ [k])|
  have hKQ := KQ_nonneg hd hlo
  rw [show Real.log (Qr S lam l β v) + Real.log (secW S lam l β v i) - Real.log (Hrat S lam l β v) -
      Real.log (Dd S lam l β (v ++ [i])) -
      (Real.log (Qr S lam l β' v) + Real.log (secW S lam l β' v i) - Real.log (Hrat S lam l β' v) -
        Real.log (Dd S lam l β (v ++ [i]))) =
      (Real.log (Qr S lam l β v) - Real.log (Qr S lam l β' v)) +
      (Real.log (secW S lam l β v i) - Real.log (secW S lam l β' v i)) -
      (Real.log (Hrat S lam l β v) - Real.log (Hrat S lam l β' v)) by ring]
  have hsum : |(Real.log (Qr S lam l β v) - Real.log (Qr S lam l β' v)) +
      (Real.log (secW S lam l β v i) - Real.log (secW S lam l β' v i)) -
      (Real.log (Hrat S lam l β v) - Real.log (Hrat S lam l β' v))| ≤
      KQ d lamLo * Δv + 2 * Δk / c0 d lamLo + 2 * Δv :=
    ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  refine hsum.trans ?_
  unfold KS
  have := mul_le_mul_of_nonneg_left hc hKQ
  have hb := bc_pos hd
  have : 2 * Δk / c0 d lamLo = 2 / c0 d lamLo * Δk := by ring
  nlinarith

/-- `|U_{vi}| ≤ K_W |U_v|`. -/
lemma Uf_child_le {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {v : List α}
    (hl : v.length + 3 ≤ l) (i : α) :
    |Uf S lam l β (v ++ [i])| ≤ KW d lamLo * |Uf S lam l β v| := by
  by_cases hRi : RouteOK S (v ++ [i])
  swap
  · rw [Uf_of_not hRi, abs_zero]; exact mul_nonneg (KW_nonneg hd hlo) (abs_nonneg _)
  obtain ⟨hR, hi⟩ := (routeOK_append v i).1 hRi
  have hli : (v ++ [i]).length + 2 ≤ l := by simp; omega
  rw [abs_Uf hd hlo hT TR hβ hRi hli, abs_Uf hd hlo hT TR hβ hR (by omega)]
  have hPr := Pr_pos hd hlo hT TR (l := l) β (v := v) (by omega)
  have hH := H_pos hd hlo hT TR (l := l) β (u := v) (by omega)
  have hHg := H_ge hd hlo hT TR (l := l) β (u := v) (by omega)
  have hQ := Qr_pos hd hlo hT TR hβ hR (by omega)
  have hw1 := secWt_le_one (lam v) (fun k => yB S lam (v ++ [k])) (fun k => yP S lam l β (v ++ [k])) i
  have hw0 := (lt_of_lt_of_le (c0_pos hd hlo) (secW_ge hd hlo hT TR hβ hR.mem hi hl)).le
  have hDi := Dd_ge hd hlo hT TR hβ hi hli
  have hDv := Dd_le hd hlo hT TR (l := l) β v
  have hDvp := Dd_pos hd hlo hT TR hβ hR.mem (by omega)
  have hm := Dmin_pos hd hlo
  have hb1 : 0 < 1 - bc d := by linarith [bc_lt_one hd]
  rw [Qr_append β v i hPr.ne' hH.ne']
  unfold KW
  change Qr S lam l β v * secWt (lam v) (fun k => yB S lam (v ++ [k]))
    (fun k => yP S lam l β (v ++ [k])) i / Hrat S lam l β v / Dd S lam l β (v ++ [i]) ≤ _
  set w := secWt (lam v) (fun k => yB S lam (v ++ [k])) (fun k => yP S lam l β (v ++ [k])) i
  set m := 2 * Real.sqrt (c0 d lamLo) * (1 - bc d)
  rw [div_div, div_le_iff₀ (mul_pos hH (lt_of_lt_of_le hm hDi))]
  have key : Qr S lam l β v * w ≤ Qr S lam l β v := by nlinarith
  have hlc := lamc_pos hd
  calc Qr S lam l β v * w ≤ Qr S lam l β v := key
    _ = 2 * (1 + lamc d) / ((1 - bc d) * m) * (Qr S lam l β v / Dd S lam l β v) *
        ((1 - bc d) * m * Dd S lam l β v / (2 * (1 + lamc d))) := by
        field_simp
    _ ≤ 2 * (1 + lamc d) / ((1 - bc d) * m) * (Qr S lam l β v / Dd S lam l β v) *
        (Hrat S lam l β v * Dd S lam l β (v ++ [i])) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have h1 : (1 - bc d) * m ≤ Hrat S lam l β v * Dd S lam l β (v ++ [i]) :=
          mul_le_mul hHg hDi hm.le hH.le
        calc (1 - bc d) * m * Dd S lam l β v ≤ (1 - bc d) * m * (2 * (1 + lamc d)) :=
              mul_le_mul_of_nonneg_left hDv (by positivity)
          _ ≤ Hrat S lam l β v * Dd S lam l β (v ++ [i]) * (2 * (1 + lamc d)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)

end UfBounds

/-! ### Part 5. Expectations, the data split, and the centring of the product tests -/

section Expect

variable {α : Type} [Fintype α] [DecidableEq α] {X : Finset (List α)} {lam : List α → ℝ}

lemma hcE_mono (hX : ∀ x ∈ X, 0 < lam x) {f g : Finset (List α) → ℝ}
    (h : ∀ I : Cfg X, f I.1 ≤ g I.1) : hcE X lam f ≤ hcE X lam g := by
  unfold hcE
  exact div_le_div_of_nonneg_right (sum_le_sum fun I _ =>
    mul_le_mul_of_nonneg_left (h I) (wt_pos hX I).le) (hcZ_pos hX).le

lemma abs_hcE_le_hcE_abs (hX : ∀ x ∈ X, 0 < lam x) (f : Finset (List α) → ℝ) :
    |hcE X lam f| ≤ hcE X lam (fun J => |f J|) := by
  rw [abs_le]
  constructor
  · have h := hcE_mono hX (f := fun J => -|f J|) (g := f) (fun I => neg_abs_le _)
    have e : hcE X lam (fun J => -|f J|) = -hcE X lam (fun J => |f J|) := by
      rw [show (fun J => -|f J|) = fun J => (-1) * |f J| from funext fun J => by ring,
        hcE_mul_left]; ring
    linarith
  · exact hcE_mono hX (fun I => le_abs_self _)

/-- Cauchy–Schwarz for the Gibbs expectation: `E|f| ≤ √(E f²)`. -/
lemma hcE_abs_le_sqrt (hX : ∀ x ∈ X, 0 < lam x) (f : Finset (List α) → ℝ) :
    hcE X lam (fun J => |f J|) ≤ Real.sqrt (hcE X lam (fun J => f J ^ 2)) := by
  set m := hcE X lam (fun J => |f J|)
  have hm0 : 0 ≤ m := le_hcE hX fun I => abs_nonneg _
  have h0 : 0 ≤ hcE X lam (fun J => (|f J| - m) ^ 2) := le_hcE hX fun I => sq_nonneg _
  have e : hcE X lam (fun J => (|f J| - m) ^ 2) = hcE X lam (fun J => f J ^ 2) - m ^ 2 := by
    have e1 : (fun J => (|f J| - m) ^ 2) =
        fun J => (f J ^ 2 + (-2 * m) * |f J|) + m ^ 2 := by
      funext J; rw [show (|f J| - m) ^ 2 = |f J| ^ 2 - 2 * m * |f J| + m ^ 2 by ring, sq_abs]
      ring
    rw [e1, hcE_add, hcE_add, hcE_mul_left, hcE_const' hX (φ := fun _ => m ^ 2) (m ^ 2) fun _ => rfl]
    ring
  rw [e] at h0
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma hcE_mul_le (hX : ∀ x ∈ X, 0 < lam x) (f g : Finset (List α) → ℝ) {M : ℝ}
    (hg : ∀ I : Cfg X, |g I.1| ≤ M) :
    |hcE X lam (fun J => f J * g J)| ≤ M * hcE X lam (fun J => |f J|) := by
  refine (abs_hcE_le_hcE_abs hX _).trans ?_
  rw [← hcE_mul_left]
  exact hcE_mono hX fun I => by
    rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hg I) (abs_nonneg _)

end Expect

section Split

variable {α : Type} [Fintype α] [DecidableEq α]

lemma sdiff_union_inter_eq {S β : Finset (List α)} (v : List α) :
    β \ subtree S v ∪ β ∩ subtree S v = β := sdiff_union_inter β _

/-- The data `β₀ ∪ b` with `β₀` outside and `b` inside the subtree of `v`. -/
lemma split_sub_level {S β₀ b : Finset (List α)} {l : ℕ} (h₀ : β₀ ⊆ level S l)
    (hb : b ⊆ level S l) : β₀ ∪ b ⊆ level S l := union_subset h₀ hb

lemma union_sdiff_subtree {S β₀ b : Finset (List α)} {v : List α}
    (h₀ : ∀ s ∈ β₀, s ∉ subtree S v) (hb : b ⊆ subtree S v) :
    (β₀ ∪ b) \ subtree S v = β₀ := by
  ext s; simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd (hb h1) h2
  · intro h; exact ⟨Or.inl h, h₀ s h⟩

lemma union_inter_subtree {S β₀ b : Finset (List α)} {v : List α}
    (h₀ : ∀ s ∈ β₀, s ∉ subtree S v) (hb : b ⊆ subtree S v) :
    (β₀ ∪ b) ∩ subtree S v = b := by
  ext s; simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h2 (h₀ s h1)
    · exact h1
  · intro h; exact ⟨Or.inr h, hb h⟩

lemma sdiff_not_mem {S β : Finset (List α)} (v : List α) :
    ∀ s ∈ β \ subtree S v, s ∉ subtree S v := fun s hs => (mem_sdiff.1 hs).2

lemma agree_split {S β b : Finset (List α)} {l : ℕ} (hβ : β ⊆ level S l) {v : List α}
    (hb : b ⊆ subtree S v) : Agree v (β \ subtree S v ∪ b) β := by
  intro s hs
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro (⟨h1, -⟩ | h1)
    · exact h1
    · exact absurd (mem_filter.1 (hb h1)).2 hs
  · intro h
    exact Or.inl ⟨h, fun h' => hs (mem_filter.1 h').2⟩

lemma sdiff_eq_of_agree {S β β' : Finset (List α)} {l : ℕ} (hβ : β ⊆ level S l)
    (hβ' : β' ⊆ level S l) {v : List α} (hag : Agree v β β') :
    β \ subtree S v = β' \ subtree S v := by
  ext s
  simp only [mem_sdiff]
  by_cases hs : v <+: s
  · have h1 : s ∈ β → s ∈ subtree S v := fun h =>
      mem_filter.2 ⟨(mem_filter.1 (hβ h)).1, hs⟩
    have h2 : s ∈ β' → s ∈ subtree S v := fun h =>
      mem_filter.2 ⟨(mem_filter.1 (hβ' h)).1, hs⟩
    constructor
    · rintro ⟨h, h'⟩; exact absurd (h1 h) h'
    · rintro ⟨h, h'⟩; exact absurd (h2 h) h'
  · have hn : s ∉ subtree S v := fun h => hs (mem_filter.1 h).2
    simp [hn, hag s hs]

lemma inside_split {S β₀ b : Finset (List α)} {v : List α} (h₀ : ∀ s ∈ β₀, s ∉ subtree S v)
    (hβ₀ : β₀ ⊆ S) : ∀ s, v <+: s → (s ∈ β₀ ∪ b ↔ s ∈ b) := by
  intro s hs
  simp only [mem_union]
  constructor
  · rintro (h | h)
    · exact absurd (mem_filter.2 ⟨hβ₀ h, hs⟩) (h₀ s h)
    · exact h
  · exact Or.inr

lemma lev_cfg_sub {X : Finset (List α)} (l : ℕ) (J : Cfg X) : lev l J.1 ⊆ X :=
  (lev_sub l J.1).trans (cfg_sub J)

lemma Agree.trans {x : List α} {β β' β'' : Finset (List α)} (h1 : Agree x β β')
    (h2 : Agree x β' β'') : Agree x β β'' := fun s hs => (h1 s hs).trans (h2 s hs)

end Split

section Cent

variable {α : Type} [Fintype α] [DecidableEq α] {S : Finset (List α)} {lam : List α → ℝ}
  {l : ℕ}

lemma cf_split (u : List α) {x₀ b : Finset (List α)} (h₀ : ∀ s ∈ x₀, s ∉ subtree S u)
    (hb : b ⊆ subtree S u) :
    cf S lam l u (x₀ ∪ b) = -hcE (subtree S u) lam (fun J =>
      (Hrat S lam l (x₀ ∪ lev l J) u - 1) * Uf S lam l (x₀ ∪ lev l J) u) := by
  unfold cf Ein; rw [union_sdiff_subtree h₀ hb]

/-- **Centring of the main tests** in the descendant law (outside data fixed). -/
lemma Mt_cent (hpos : ∀ x ∈ S, 0 < lam x) (u : List α) {x₀ : Finset (List α)}
    (h₀ : ∀ s ∈ x₀, s ∉ subtree S u) :
    hcE (subtree S u) lam (fun J => Mt S lam l u (x₀ ∪ lev l J)) = 0 := by
  have hX : ∀ x ∈ subtree S u, 0 < lam x := fun x hx => hpos x (subtree_sub S u hx)
  set m := hcE (subtree S u) lam (fun J =>
      (Hrat S lam l (x₀ ∪ lev l J) u - 1) * Uf S lam l (x₀ ∪ lev l J) u) with hm
  have e : ∀ I : Cfg (subtree S u), Mt S lam l u (x₀ ∪ lev l I.1) =
      (fun _ => -m) I.1 + (fun J => (Hrat S lam l (x₀ ∪ lev l J) u - 1) *
        Uf S lam l (x₀ ∪ lev l J) u) I.1 := by
    intro I
    unfold Mt
    rw [cf_split u h₀ (lev_cfg_sub l I)]
  rw [hcE_congr' (ψ := fun J => (fun _ => -m) J + (fun J => (Hrat S lam l (x₀ ∪ lev l J) u - 1) *
        Uf S lam l (x₀ ∪ lev l J) u) J) e, hcE_add,
    hcE_const' hX (φ := fun _ => -m) (-m) (fun _ => rfl), ← hm]
  ring

/-- **Centring of the product tests** under the product law of the children (heat §2:
"`F(H_v)/H_v` is centered"; each main test of a child is centred in that child). -/
lemma Pt_cent (Hc : CfgSplitAt α) (H3 : H3At α) (hpos : ∀ x ∈ S, 0 < lam x) (L : ℕ)
    {β : Finset (List α)} (hβ : β ⊆ level S l) {v : List α} (hv : v ∈ S) (hvl : v.length < l) :
    hcE (sub0 S v) lam (fun J => Pt S lam l L v (β \ subtree S v ∪ lev l J)) = 0 := by
  set β₀ := β \ subtree S v
  have h₀ : ∀ s ∈ β₀, s ∉ subtree S v := sdiff_not_mem v
  have hβ₀S : β₀ ⊆ S := fun s hs => (mem_filter.1 (hβ (mem_sdiff.1 hs).1)).1
  unfold Pt
  rw [hcE_sub]
  -- the parent term: density
  have hA : hcE (sub0 S v) lam (fun J => Mt S lam l v (β₀ ∪ lev l J) /
      Hrat S lam l (β₀ ∪ lev l J) v) = 0 := by
    have e : ∀ I : Cfg (sub0 S v), Mt S lam l v (β₀ ∪ lev l I.1) / Hrat S lam l (β₀ ∪ lev l I.1) v =
        (fun b => Mt S lam l v (β₀ ∪ b)) (lev l I.1) / Hrat S lam l (lev l I.1) v := by
      intro I
      rw [Hrat_local (inside_split h₀ hβ₀S)]
    rw [hcE_congr' (ψ := fun J => (fun b => Mt S lam l v (β₀ ∪ b)) (lev l J) /
        Hrat S lam l (lev l J) v) e,
      ← density_inv Hc H3 hpos l hv hvl (fun b => Mt S lam l v (β₀ ∪ b))]
    exact Mt_cent hpos v h₀
  rw [hA, zero_sub, neg_eq_zero]
  split_ifs with hL
  swap
  · exact hcE_const' (fun x hx => hpos x (subtree_sub S v (mem_of_mem_erase hx))) 0 (fun _ => rfl)
  rw [hcE_sum]
  refine sum_eq_zero fun i _ => ?_
  have hc : v ++ [i] = [] ∨ (v ++ [i]).dropLast ∉ sub0 S v :=
    Or.inr (by rw [dropLast_child]; exact notMem_of_strict (sub0_strict S v))
  have hsub : subtree (sub0 S v) (v ++ [i]) = subtree S (v ++ [i]) :=
    subtree_sub0 S (List.prefix_append v [i]) (by simp)
  rw [fubE' Hc (sub0 S v) (v ++ [i]) hc]
  have hX : ∀ x ∈ sub0 S v \ subtree (sub0 S v) (v ++ [i]), 0 < lam x :=
    fun x hx => hpos x (subtree_sub S v (mem_of_mem_erase (mem_sdiff.1 hx).1))
  refine hcE_const' hX 0 fun I => ?_
  set A := I.1
  have hA0 : ∀ s ∈ β₀ ∪ lev l A, s ∉ subtree S (v ++ [i]) := by
    intro s hs
    rcases mem_union.1 hs with h | h
    · exact fun h' => h₀ s h (mem_filter.2 ⟨(mem_filter.1 h').1,
        (List.prefix_append v [i]).trans (mem_filter.1 h').2⟩)
    · have := (mem_sdiff.1 (cfg_sub I ((lev_sub l _) h))).2
      rw [hsub] at this; exact this
  show hcE (subtree (sub0 S v) (v ++ [i])) lam
    (fun J => Mt S lam l (v ++ [i]) (β₀ ∪ lev l (A ∪ J))) = 0
  rw [hsub]
  rw [hcE_congr' (ψ := fun J => Mt S lam l (v ++ [i]) ((β₀ ∪ lev l A) ∪ lev l J))
    (fun J => by rw [lev_union, union_assoc])]
  exact Mt_cent hpos (v ++ [i]) hA0

end Cent

/-! ### Part 5b. The partial Lipschitz constants of the product tests -/

section Lip

variable {α : Type} [Fintype α] [DecidableEq α]

def K3 (d : ℕ) : ℝ := (1 + lamc d) ^ (d + 1)
def KyH (d : ℕ) (lamLo : ℝ) : ℝ := 1 / (2 * Real.sqrt (c0 d lamLo) * (1 - bc d))
def KL (d : ℕ) (lamLo : ℝ) : ℝ := KU d lamLo * (KW d lamLo * KS d lamLo * KyH d lamLo +
  K3 d * (3 + lamc d + (2 + lamc d) * (KQ d lamLo + KD d lamLo) * KyH d lamLo * (1 + lamc d) ^ 2))

/-- The remainder rate `e_v`: `heatE v` for a remainder (`|v| < L`), `1` for a final test. -/
def eR (S : Finset (List α)) (lam : List α → ℝ) (l L : ℕ) (v : List α) : ℝ :=
  if v.length < L then heatE S lam l v else 1

lemma heatE_nonneg (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α) :
    0 ≤ heatE S lam l v := by
  unfold heatE
  exact add_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

lemma eR_nonneg (S : Finset (List α)) (lam : List α → ℝ) (l L : ℕ) (v : List α) :
    0 ≤ eR S lam l L v := by
  unfold eR; split_ifs
  · exact heatE_nonneg S lam l v
  · exact zero_le_one

variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
include hd hlo

omit hlo in
lemma K3_pos : 0 < K3 d := by unfold K3; have := lamc_pos hd; positivity
lemma KyH_pos : 0 < KyH d lamLo := by unfold KyH; have := Dmin_pos hd hlo; positivity
lemma KL_nonneg : 0 ≤ KL d lamLo := by
  unfold KL
  have := KU_pos hd hlo; have := KW_nonneg hd hlo; have := KS_nonneg hd hlo
  have := KyH_pos hd hlo; have := K3_pos (d := d) hd; have := KQ_nonneg hd hlo
  have := KD_nonneg hd hlo; have := lamc_pos hd
  positivity

variable {S : Finset (List α)} {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
include hT TR

lemma invH_lip (H3 : H3At α) {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l)
    (hβ' : β' ⊆ level S l) {v : List α} (hv : v ∈ S) (hvl : v.length < l) (k : α)
    (hag : Agree (v ++ [k]) β β') :
    |1 / Hrat S lam l β v - 1 / Hrat S lam l β' v| ≤
      K3 d * |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])| := by
  have hP := hpos hd hlo hT
  rw [H3 S lam (fun x hx => (hP x hx).le) l β hβ v hv hvl,
    H3 S lam (fun x hx => (hP x hx).le) l β' hβ' v hv hvl, one_div_one_div, one_div_one_div]
  have hprod : ∀ b : Finset (List α), ∏ i, Hrat S lam l b (v ++ [i]) =
      Hrat S lam l b (v ++ [k]) * ∏ i ∈ univ.erase k, Hrat S lam l b (v ++ [i]) :=
    fun b => (mul_prod_erase univ _ (mem_univ k)).symm
  have hrest : ∏ i ∈ univ.erase k, Hrat S lam l β (v ++ [i]) =
      ∏ i ∈ univ.erase k, Hrat S lam l β' (v ++ [i]) :=
    prod_congr rfl fun i hi => Hrat_local (hag.inside_sib (ne_of_mem_erase hi))
  rw [hprod β, hprod β', hrest]
  set R := ∏ i ∈ univ.erase k, Hrat S lam l β' (v ++ [i])
  have e : 1 - occMsg S lam v + occMsg S lam v * (Hrat S lam l β (v ++ [k]) * R) -
      (1 - occMsg S lam v + occMsg S lam v * (Hrat S lam l β' (v ++ [k]) * R)) =
      occMsg S lam v * R * (Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])) := by ring
  rw [e, abs_mul, abs_mul]
  have hp := occ_mem hd hlo hT TR v
  have hlc := lamc_pos hd
  have hR0 : 0 ≤ R := prod_nonneg fun i _ => H_nonneg hd hlo hT β' _
  have hR : R ≤ K3 d := by
    calc R ≤ ∏ _i ∈ univ.erase k, (1 + lamc d) :=
          prod_le_prod₀ (fun i _ => H_nonneg hd hlo hT β' _) fun i _ => H_le hd hlo hT TR β' _
      _ = (1 + lamc d) ^ (univ.erase k).card := prod_const _
      _ ≤ (1 + lamc d) ^ (d + 1) := by
          refine pow_le_pow_right₀ (by linarith) ?_
          have := card_erase_le (s := (univ : Finset α)) (a := k)
          rw [card_univ] at this
          exact this.trans hT.card_le
  rw [abs_of_nonneg hp.1, abs_of_nonneg hR0]
  have hp1 : occMsg S lam v ≤ 1 := hp.2.trans (bc_lt_one hd).le
  calc occMsg S lam v * R * |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])|
      ≤ 1 * K3 d * |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])| :=
        mul_le_mul_of_nonneg_right (mul_le_mul hp1 hR hR0 zero_le_one) (abs_nonneg _)
    _ = _ := by ring

lemma yP_lip_H {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {u : List α} (hul : u.length + 2 ≤ l) :
    |yP S lam l β u - yP S lam l β' u| ≤ KyH d lamLo * |Hrat S lam l β u - Hrat S lam l β' u| := by
  by_cases hu : u ∈ S
  · have hp := occ_mem hd hlo hT TR u
    have hq : 0 < 1 - occMsg S lam u := by linarith [bc_lt_one hd]
    have h := abs_sub_le_of_tanh_sq (a := yP S lam l β u) (b := yP S lam l β' u)
      (c := c0 d lamLo) (B := bc d) (angY_nonneg _) (angY_nonneg _) (c0_pos hd hlo) (bc_lt_one hd)
      (by rw [tanh_sq_yP hd hlo hT TR β (by omega)]; exact post_ge hd hlo hT TR hβ hu hul)
      (by rw [tanh_sq_yP hd hlo hT TR β' (by omega)]; exact post_ge hd hlo hT TR hβ' hu hul)
      (by rw [tanh_sq_yP hd hlo hT TR β (by omega)]; exact (post_mem hd hlo hT TR β (by omega)).2)
      (by rw [tanh_sq_yP hd hlo hT TR β' (by omega)]; exact (post_mem hd hlo hT TR β' (by omega)).2)
    rw [tanh_sq_yP hd hlo hT TR β (by omega), tanh_sq_yP hd hlo hT TR β' (by omega)] at h
    have e : postMsg S lam l β u - postMsg S lam l β' u =
        -(1 - occMsg S lam u) * (Hrat S lam l β u - Hrat S lam l β' u) := by
      unfold Hrat; field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos hq] at h
    refine h.trans ?_
    unfold KyH
    rw [div_le_iff₀ (Dmin_pos hd hlo)]
    have hq1 : 1 - occMsg S lam u ≤ 1 := by linarith [hp.1]
    have hm := Dmin_pos hd hlo
    calc (1 - occMsg S lam u) * |Hrat S lam l β u - Hrat S lam l β' u|
        ≤ 1 * |Hrat S lam l β u - Hrat S lam l β' u| :=
          mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
      _ = 1 / (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)) * |Hrat S lam l β u - Hrat S lam l β' u| *
          (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)) := by
          rw [mul_comm (1 / _) _, mul_assoc, one_div_mul_cancel hm.ne', mul_one, one_mul]
  · have h0 : ∀ b : Finset (List α), yP S lam l b u = 0 := fun b => by
      unfold yP
      rw [post_eq hd hlo hT b (by omega),
        occMsg_notMem (fun h => hu (truncPin_sub hd hlo hT l b h)), angY_zero]
    rw [h0, h0, sub_self, abs_zero]
    exact mul_nonneg (KyH_pos hd hlo).le (abs_nonneg _)

omit TR in
lemma cf_eq_of_agree {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l)
    (hβ' : β' ⊆ level S l) {v : List α} (hag : Agree v β β') :
    cf S lam l v β = cf S lam l v β' := by
  unfold cf Ein; rw [sdiff_eq_of_agree hβ hβ' hag]

lemma agree_out {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {v : List α}
    {b : Finset (List α)} (hb : b ⊆ subtree S v) :
    Agree v (β \ subtree S v ∪ b) (β \ subtree S v) := by
  have h1 := agree_split hβ hb
  have h2 := agree_split hβ (empty_subset (subtree S v))
  rw [union_empty] at h2
  exact h1.trans h2.symm

lemma Uf_in_le {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {v : List α}
    (hl : v.length + 2 ≤ l) {b : Finset (List α)} (hb : b ⊆ subtree S v) (hbl : b ⊆ level S l) :
    |Uf S lam l (β \ subtree S v ∪ b) v| ≤ KU d lamLo * |Uf S lam l (β \ subtree S v) v| :=
  Uf_ratio hd hlo hT TR (union_subset (sdiff_subset.trans hβ) hbl) (sdiff_subset.trans hβ) hl
    (agree_out hd hlo hT TR hβ hb)

lemma cf_le {l : ℕ} {β : Finset (List α)} (hβ : β ⊆ level S l) {v : List α}
    (hl : v.length + 2 ≤ l) :
    |cf S lam l v β| ≤ KU d lamLo * |Uf S lam l (β \ subtree S v) v| *
      hcE (subtree S v) lam (fun J => |Hrat S lam l (lev l J) v - 1|) := by
  have hX : ∀ x ∈ subtree S v, 0 < lam x := fun x hx => hpos hd hlo hT x (subtree_sub S v hx)
  unfold cf Ein
  rw [abs_neg]
  have h₀ := sdiff_not_mem (S := S) (β := β) v
  have hβ₀S : β \ subtree S v ⊆ S := fun s hs => (mem_filter.1 (hβ (mem_sdiff.1 hs).1)).1
  rw [hcE_congr' (ψ := fun J => (Hrat S lam l (lev l J) v - 1) *
      Uf S lam l (β \ subtree S v ∪ lev l J) v) (fun I => by
    beta_reduce; rw [Hrat_local (inside_split h₀ hβ₀S)])]
  refine hcE_mul_le hX _ _ fun I => ?_
  exact Uf_in_le hd hlo hT TR hβ hl (lev_cfg_sub l I)
    (lev_le_level ((cfg_sub I).trans (subtree_sub S v)))

lemma cf_child_lip {l : ℕ} {β β' : Finset (List α)} (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l)
    {v : List α} (hl : v.length + 3 ≤ l) {i k : α} (hik : i ≠ k) (hag : Agree (v ++ [k]) β β') :
    |cf S lam l (v ++ [i]) β - cf S lam l (v ++ [i]) β'| ≤
      (KW d lamLo * KU d lamLo * |Uf S lam l (β \ subtree S v) v| * KS d lamLo *
        (KyH d lamLo * |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])|)) *
        hcE (subtree S (v ++ [i])) lam (fun J => |Hrat S lam l (lev l J) (v ++ [i]) - 1|) := by
  have hX : ∀ x ∈ subtree S (v ++ [i]), 0 < lam x :=
    fun x hx => hpos hd hlo hT x (subtree_sub S _ hx)
  have hβS : ∀ b : Finset (List α), b ⊆ level S l → b \ subtree S (v ++ [i]) ⊆ S :=
    fun b hb s hs => (mem_filter.1 (hb (mem_sdiff.1 hs).1)).1
  have hagv : Agree v β β' := hag.mono (List.prefix_append v [k])
  have hvc : v <+: v ++ [i] := List.prefix_append v [i]
  have e : cf S lam l (v ++ [i]) β - cf S lam l (v ++ [i]) β' =
      -(hcE (subtree S (v ++ [i])) lam (fun J =>
        (Hrat S lam l (lev l J) (v ++ [i]) - 1) *
          (Uf S lam l (β \ subtree S (v ++ [i]) ∪ lev l J) (v ++ [i]) -
            Uf S lam l (β' \ subtree S (v ++ [i]) ∪ lev l J) (v ++ [i])))) := by
    unfold cf Ein
    rw [neg_sub_neg, ← neg_sub, ← hcE_sub]
    congr 1
    refine hcE_congr' fun I => ?_
    beta_reduce
    rw [Hrat_local (inside_split (sdiff_not_mem (v ++ [i])) (hβS β hβ)),
      Hrat_local (inside_split (sdiff_not_mem (v ++ [i])) (hβS β' hβ'))]
    ring
  rw [e, abs_neg]
  refine hcE_mul_le hX _ _ fun I => ?_
  set J := I.1
  have hJ : lev l J ⊆ subtree S (v ++ [i]) := lev_cfg_sub l I
  have hJl : lev l J ⊆ level S l := lev_le_level ((cfg_sub I).trans (subtree_sub S _))
  set x := β \ subtree S (v ++ [i]) ∪ lev l J
  set x' := β' \ subtree S (v ++ [i]) ∪ lev l J
  have hx : x ⊆ level S l := union_subset (sdiff_subset.trans hβ) hJl
  have hx' : x' ⊆ level S l := union_subset (sdiff_subset.trans hβ') hJl
  have hxβ : Agree (v ++ [i]) x β := agree_split hβ hJ
  have hxβ' : Agree (v ++ [i]) x' β' := agree_split hβ' hJ
  have hagx : Agree (v ++ [k]) x x' := by
    intro s hs
    by_cases hc : v ++ [i] <+: s
    · rw [inside_split (sdiff_not_mem (v ++ [i])) (hβS β hβ) s hc,
        inside_split (sdiff_not_mem (v ++ [i])) (hβS β' hβ') s hc]
    · rw [hxβ s hc, hag s hs, ← hxβ' s hc]
  have h1 := Uf_sib hd hlo hT TR hx hx' hl hik hagx
  -- the angle change at `vk` is that of `β, β'`
  have hyk : yP S lam l x (v ++ [k]) = yP S lam l β (v ++ [k]) := by
    unfold yP; rw [postMsg_local (fun s hs => hxβ s fun h => hik (pre_child_eq h hs))]
  have hyk' : yP S lam l x' (v ++ [k]) = yP S lam l β' (v ++ [k]) := by
    unfold yP; rw [postMsg_local (fun s hs => hxβ' s fun h => hik (pre_child_eq h hs))]
  rw [hyk, hyk'] at h1
  have h2 := yP_lip_H hd hlo hT TR hβ hβ' (u := v ++ [k]) (by simp; omega)
  -- the magnitudes
  have hout : ∀ b : Finset (List α), b ⊆ level S l → Agree v (b \ subtree S v) b := by
    intro b hb
    have h := agree_split hb (empty_subset (subtree S v)); rwa [union_empty] at h
  have hAx : |Uf S lam l x v| ≤ KU d lamLo * |Uf S lam l (β \ subtree S v) v| :=
    Uf_ratio hd hlo hT TR hx (sdiff_subset.trans hβ) (by omega)
      ((hxβ.mono hvc).trans (hout β hβ).symm)
  have hAx' : |Uf S lam l x' v| ≤ KU d lamLo * |Uf S lam l (β \ subtree S v) v| := by
    rw [sdiff_eq_of_agree hβ hβ' hagv]
    exact Uf_ratio hd hlo hT TR hx' (sdiff_subset.trans hβ') (by omega)
      ((hxβ'.mono hvc).trans (hout β' hβ').symm)
  have hc1 := Uf_child_le hd hlo hT TR hx hl i
  have hc2 := Uf_child_le hd hlo hT TR hx' hl i
  have hKW := KW_nonneg hd hlo
  have hKS := KS_nonneg hd hlo
  have hmax : max |Uf S lam l x (v ++ [i])| |Uf S lam l x' (v ++ [i])| ≤
      KW d lamLo * KU d lamLo * |Uf S lam l (β \ subtree S v) v| := by
    refine max_le (hc1.trans ?_) (hc2.trans ?_)
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hAx hKW
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hAx' hKW
  refine h1.trans ?_
  have hKU := KU_pos hd hlo
  have hm0 : 0 ≤ KW d lamLo * KU d lamLo * |Uf S lam l (β \ subtree S v) v| := by positivity
  calc max |Uf S lam l x (v ++ [i])| |Uf S lam l x' (v ++ [i])| *
        (KS d lamLo * |yP S lam l β (v ++ [k]) - yP S lam l β' (v ++ [k])|)
      ≤ (KW d lamLo * KU d lamLo * |Uf S lam l (β \ subtree S v) v|) *
        (KS d lamLo * (KyH d lamLo * |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])|)) :=
        mul_le_mul hmax (mul_le_mul_of_nonneg_left h2 hKS)
          (mul_nonneg hKS (abs_nonneg _)) hm0
    _ = _ := by ring

omit hd hlo hT TR in
lemma fin_ineq {KU A Δ K3 lc KQD KyH KW KS : ℝ} (hP1 : 0 ≤ KU * A) (hΔ : 0 ≤ Δ)
    (hW : 0 ≤ KW * KS * KyH) (hK3 : 0 ≤ K3) :
    KU * A * (1 + lc) * (K3 * Δ) + (2 + lc) * (KU * A * (KQD * (KyH * ((1 + lc) ^ 2 * (K3 * Δ))))) +
      K3 * Δ * (KU * A) ≤
      KU * (KW * KS * KyH + K3 * (3 + lc + (2 + lc) * KQD * KyH * (1 + lc) ^ 2)) * 1 * A * Δ := by
  have e : KU * (KW * KS * KyH + K3 * (3 + lc + (2 + lc) * KQD * KyH * (1 + lc) ^ 2)) * 1 * A * Δ -
      (KU * A * (1 + lc) * (K3 * Δ) + (2 + lc) * (KU * A * (KQD * (KyH * ((1 + lc) ^ 2 * (K3 * Δ))))) +
        K3 * Δ * (KU * A)) = (KU * A) * Δ * (KW * KS * KyH + K3) := by ring
  have : 0 ≤ (KU * A) * Δ * (KW * KS * KyH + K3) := mul_nonneg (mul_nonneg hP1 hΔ) (add_nonneg hW hK3)
  linarith

omit TR in
lemma hcE_absH_le_sqrt {u : List α} {l : ℕ} :
    hcE (subtree S u) lam (fun J => |Hrat S lam l (lev l J) u - 1|) ≤ Real.sqrt (heatV S lam l u) :=
  hcE_abs_le_sqrt (fun x hx => hpos hd hlo hT x (subtree_sub S u hx)) _

lemma hcE_absH_le_const {u : List α} {l : ℕ} :
    hcE (subtree S u) lam (fun J => |Hrat S lam l (lev l J) u - 1|) ≤ 1 + lamc d := by
  refine hcE_le (fun x hx => hpos hd hlo hT x (subtree_sub S u hx)) fun I => ?_
  have h1 := H_le hd hlo hT TR (l := l) (lev l I.1) u
  have h0 := H_nonneg hd hlo hT (l := l) (lev l I.1) u
  have := lamc_pos hd
  rw [abs_le]; constructor <;> linarith

/-- **The partial Lipschitz constants of the product test** at `v` (heat §2: "Its partial
Lipschitz constants are bounded by `Ce^{−ch}(‖U_v‖_∞+Lip U_v)`"; C-3 Lemma B's proof: "The
remainder `R_t` has partial Lipschitz constants at most `Ce_t(‖U_t‖_∞+Lip U_t)`"), with the rate
`e_v = heatE v` for a remainder and `1` for a final test. -/
lemma Pt_lip (H3 : H3At α) {l L : ℕ} (hL : L + 2 = l) {β β' : Finset (List α)}
    (hβ : β ⊆ level S l) (hβ' : β' ⊆ level S l) {v : List α} (hv : v ∈ S) (hvL : v.length ≤ L)
    (k : α) (hag : Agree (v ++ [k]) β β') :
    |Pt S lam l L v β - Pt S lam l L v β'| ≤
      KL d lamLo * eR S lam l L v * |Uf S lam l (β \ subtree S v) v| *
        |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])| := by
  set A := |Uf S lam l (β \ subtree S v) v| with hAdef
  set Δ := |Hrat S lam l β (v ++ [k]) - Hrat S lam l β' (v ++ [k])| with hΔdef
  have hagv : Agree v β β' := hag.mono (List.prefix_append v [k])
  have hcv := cf_eq_of_agree hd hlo hT hβ hβ' hagv
  have hvl : v.length < l := by omega
  have hinv := invH_lip hd hlo hT TR H3 hβ hβ' hv hvl k hag
  have hA0 : 0 ≤ A := abs_nonneg _
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hKU := KU_pos hd hlo
  have hK3 := K3_pos (d := d) hd
  have hKW := KW_nonneg hd hlo
  have hKS := KS_nonneg hd hlo
  have hKyH := KyH_pos hd hlo
  have hKQ := KQ_nonneg hd hlo
  have hKD := KD_nonneg hd hlo
  have hlc := lamc_pos hd
  have hsd : β' \ subtree S v = β \ subtree S v := (sdiff_eq_of_agree hβ hβ' hagv).symm
  have hcvb : |cf S lam l v β'| ≤ KU d lamLo * A *
      hcE (subtree S v) lam (fun J => |Hrat S lam l (lev l J) v - 1|) := by
    have := cf_le hd hlo hT TR hβ' (v := v) (by omega)
    rwa [hsd] at this
  by_cases hlt : v.length < L
  · rw [Pt_eq hd hlo hT TR H3 hL hβ v hlt, Pt_eq hd hlo hT TR H3 hL hβ' v hlt, hcv]
    unfold eR; rw [if_pos hlt]
    have e : cf S lam l v β' / Hrat S lam l β v - ∑ i, cf S lam l (v ++ [i]) β -
        (cf S lam l v β' / Hrat S lam l β' v - ∑ i, cf S lam l (v ++ [i]) β') =
        cf S lam l v β' * (1 / Hrat S lam l β v - 1 / Hrat S lam l β' v) -
          ∑ i, (cf S lam l (v ++ [i]) β - cf S lam l (v ++ [i]) β') := by
      rw [sum_sub_distrib]; ring
    rw [e]
    set B := KW d lamLo * KU d lamLo * A * KS d lamLo * (KyH d lamLo * Δ)
    have hB0 : 0 ≤ B := by positivity
    have hci : ∀ i, |cf S lam l (v ++ [i]) β - cf S lam l (v ++ [i]) β'| ≤
        B * Real.sqrt (heatV S lam l (v ++ [i])) := by
      intro i
      by_cases hik : i = k
      · rw [hik, cf_eq_of_agree hd hlo hT hβ hβ' hag, sub_self, abs_zero]
        exact mul_nonneg hB0 (Real.sqrt_nonneg _)
      · exact (cf_child_lip hd hlo hT TR hβ hβ' (by omega) hik hag).trans
          (mul_le_mul_of_nonneg_left (hcE_absH_le_sqrt hd hlo hT (u := v ++ [i]) (l := l)) hB0)
    have hV := hcE_absH_le_sqrt hd hlo hT (u := v) (l := l)
    have h1 : |cf S lam l v β' * (1 / Hrat S lam l β v - 1 / Hrat S lam l β' v)| ≤
        KU d lamLo * A * Real.sqrt (heatV S lam l v) * (K3 d * Δ) := by
      rw [abs_mul]
      exact mul_le_mul (hcvb.trans (mul_le_mul_of_nonneg_left hV (by positivity))) hinv
        (abs_nonneg _) (by positivity)
    have h2 : |∑ i, (cf S lam l (v ++ [i]) β - cf S lam l (v ++ [i]) β')| ≤
        B * ∑ i, Real.sqrt (heatV S lam l (v ++ [i])) := by
      rw [mul_sum]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hci i)
    have hsq0 : 0 ≤ Real.sqrt (heatV S lam l v) := Real.sqrt_nonneg _
    have hsq1 : 0 ≤ ∑ i, Real.sqrt (heatV S lam l (v ++ [i])) :=
      sum_nonneg fun _ _ => Real.sqrt_nonneg _
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    unfold heatE KL
    have hX : 0 ≤ K3 d * (3 + lamc d + (2 + lamc d) * (KQ d lamLo + KD d lamLo) * KyH d lamLo *
        (1 + lamc d) ^ 2) := by positivity
    have hY : 0 ≤ KW d lamLo * KS d lamLo * KyH d lamLo := by positivity
    have hK3le : K3 d ≤ K3 d * (3 + lamc d + (2 + lamc d) * (KQ d lamLo + KD d lamLo) *
        KyH d lamLo * (1 + lamc d) ^ 2) := by
      have : 1 ≤ 3 + lamc d + (2 + lamc d) * (KQ d lamLo + KD d lamLo) * KyH d lamLo *
          (1 + lamc d) ^ 2 := by
        have : 0 ≤ (2 + lamc d) * (KQ d lamLo + KD d lamLo) * KyH d lamLo * (1 + lamc d) ^ 2 := by
          positivity
        linarith
      nlinarith
    have hAΔ : 0 ≤ A * Δ := mul_nonneg hA0 hΔ0
    calc KU d lamLo * A * Real.sqrt (heatV S lam l v) * (K3 d * Δ) +
          B * ∑ i, Real.sqrt (heatV S lam l (v ++ [i]))
        = KU d lamLo * (A * Δ) * (K3 d * Real.sqrt (heatV S lam l v) +
            KW d lamLo * KS d lamLo * KyH d lamLo * ∑ i, Real.sqrt (heatV S lam l (v ++ [i]))) := by
          ring
      _ ≤ KU d lamLo * (A * Δ) * ((KW d lamLo * KS d lamLo * KyH d lamLo +
            K3 d * (3 + lamc d + (2 + lamc d) * (KQ d lamLo + KD d lamLo) * KyH d lamLo *
              (1 + lamc d) ^ 2)) *
            (Real.sqrt (heatV S lam l v) + ∑ i, Real.sqrt (heatV S lam l (v ++ [i])))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = _ := by ring
  · have hLe : v.length = L := by omega
    unfold Pt eR
    rw [if_neg hlt, if_neg hlt, sub_zero, sub_zero]
    unfold Mt
    rw [hcv]
    have hH := H_pos hd hlo hT TR β (u := v) hvl
    have hH' := H_pos hd hlo hT TR β' (u := v) hvl
    obtain ⟨U, hUdef⟩ : ∃ U, U = Uf S lam l β v := ⟨_, rfl⟩
    obtain ⟨U', hU'def⟩ : ∃ U', U' = Uf S lam l β' v := ⟨_, rfl⟩
    obtain ⟨c, hcdef⟩ : ∃ c, c = cf S lam l v β' := ⟨_, rfl⟩
    rw [← hUdef, ← hU'def, ← hcdef]
    rw [← hcdef] at hcvb
    have e : (c + (Hrat S lam l β v - 1) * U) / Hrat S lam l β v -
        (c + (Hrat S lam l β' v - 1) * U') / Hrat S lam l β' v =
        c * (1 / Hrat S lam l β v - 1 / Hrat S lam l β' v) +
          (1 - 1 / Hrat S lam l β v) * (U - U') -
          (1 / Hrat S lam l β v - 1 / Hrat S lam l β' v) * U' := by
      field_simp; ring
    rw [e]
    have hout : ∀ b : Finset (List α), b ⊆ level S l → Agree v (b \ subtree S v) b := by
      intro b hb
      have h := agree_split hb (empty_subset (subtree S v)); rwa [union_empty] at h
    have hvl2 : v.length + 2 ≤ l := by omega
    have hU : |U| ≤ KU d lamLo * A := by
      rw [hUdef]
      exact Uf_ratio hd hlo hT TR hβ (sdiff_subset.trans hβ) hvl2 (hout β hβ).symm
    have hU' : |U'| ≤ KU d lamLo * A := by
      rw [hU'def, hAdef, ← hsd]
      exact Uf_ratio hd hlo hT TR hβ' (sdiff_subset.trans hβ') hvl2 (hout β' hβ').symm
    have hc : |c| ≤ KU d lamLo * A * (1 + lamc d) :=
      hcvb.trans (mul_le_mul_of_nonneg_left (hcE_absH_le_const hd hlo hT TR (u := v) (l := l))
        (mul_nonneg hKU.le hA0))
    have hinvH : 1 / Hrat S lam l β v ≤ 1 + lamc d := by
      rw [div_le_iff₀ hH]
      have := H_ge hd hlo hT TR β (u := v) hvl
      rw [one_sub_bc hd] at this
      have h1 := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + lamc d)
      rw [mul_one_div_cancel (by linarith)] at h1
      linarith
    have h1H : |1 - 1 / Hrat S lam l β v| ≤ 2 + lamc d := by
      have : 0 < 1 / Hrat S lam l β v := by positivity
      rw [abs_le]; constructor <;> linarith
    have hdH : |Hrat S lam l β v - Hrat S lam l β' v| ≤ (1 + lamc d) ^ 2 * (K3 d * Δ) := by
      have e2 : Hrat S lam l β v - Hrat S lam l β' v = Hrat S lam l β v * Hrat S lam l β' v *
          (1 / Hrat S lam l β' v - 1 / Hrat S lam l β v) := by field_simp
      rw [e2, abs_mul, abs_mul, abs_of_pos hH, abs_of_pos hH', abs_sub_comm]
      have := H_le hd hlo hT TR (l := l) β v
      have := H_le hd hlo hT TR (l := l) β' v
      calc Hrat S lam l β v * Hrat S lam l β' v *
            |1 / Hrat S lam l β v - 1 / Hrat S lam l β' v|
          ≤ (1 + lamc d) * (1 + lamc d) * (K3 d * Δ) :=
            mul_le_mul (mul_le_mul (by assumption) (by assumption) hH'.le (by linarith)) hinv
              (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hP1 : 0 ≤ KU d lamLo * A := mul_nonneg hKU.le hA0
    have hKQD : 0 ≤ KQ d lamLo + KD d lamLo := add_nonneg hKQ hKD
    have hdU : |U - U'| ≤ KU d lamLo * A * ((KQ d lamLo + KD d lamLo) *
        (KyH d lamLo * ((1 + lamc d) ^ 2 * (K3 d * Δ)))) := by
      have hlip := Uf_lip hd hlo hT TR hβ hβ' hvl2 hagv
      rw [← hUdef, ← hU'def] at hlip
      refine hlip.trans ?_
      refine mul_le_mul (max_le hU hU') ?_ (mul_nonneg hKQD (abs_nonneg _)) hP1
      refine mul_le_mul_of_nonneg_left ?_ hKQD
      exact (yP_lip_H hd hlo hT TR hβ hβ' hvl2).trans
        (mul_le_mul_of_nonneg_left hdH hKyH.le)
    have t1 : |c * (1 / Hrat S lam l β v - 1 / Hrat S lam l β' v)| ≤
        KU d lamLo * A * (1 + lamc d) * (K3 d * Δ) := by
      rw [abs_mul]; exact mul_le_mul hc hinv (abs_nonneg _) (mul_nonneg hP1 (add_nonneg zero_le_one hlc.le))
    have t2 : |(1 - 1 / Hrat S lam l β v) * (U - U')| ≤ (2 + lamc d) * (KU d lamLo * A *
        ((KQ d lamLo + KD d lamLo) * (KyH d lamLo * ((1 + lamc d) ^ 2 * (K3 d * Δ))))) := by
      rw [abs_mul]; exact mul_le_mul h1H hdU (abs_nonneg _) (add_nonneg zero_le_two hlc.le)
    have t3 : |(1 / Hrat S lam l β v - 1 / Hrat S lam l β' v) * U'| ≤
        K3 d * Δ * (KU d lamLo * A) := by
      rw [abs_mul]; exact mul_le_mul hinv hU' (abs_nonneg _) (mul_nonneg hK3.le hΔ0)
    have hfin := fin_ineq (KU := KU d lamLo) (A := A) (Δ := Δ) (K3 := K3 d) (lc := lamc d)
      (KQD := KQ d lamLo + KD d lamLo) (KyH := KyH d lamLo) (KW := KW d lamLo) (KS := KS d lamLo)
      hP1 hΔ0 (mul_nonneg (mul_nonneg hKW hKS) hKyH.le) hK3.le
    unfold KL
    rw [if_neg hlt]
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add t1 t2) t3).trans hfin)

end Lip

/-! ### Part 6. Representations with the outside data as parameters -/

section RepLayer

variable {α : Type} [Fintype α] [DecidableEq α]
variable (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)

/-- A representation of a test `G` of all level data by the innovations of the descendant law
of `v` (coefficients may depend on the data outside the subtree of `v`, and omit their own spin). -/
def DRep (v : List α) (G : Finset (List α) → ℝ) (a : List α → Finset (List α) → ℝ) : Prop :=
  ∀ β ⊆ level S l, G β = ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
    condLev (subtree S v) lam l (Ysh (subtree S v) lam s) (β ∩ subtree S v)

/-- The same under the product law of the children of `v`. -/
def PRep (v : List α) (G : Finset (List α) → ℝ) (a : List α → Finset (List α) → ℝ) : Prop :=
  ∀ β ⊆ level S l, G β = ∑ s ∈ level (sub0 S v) l, a s (β.erase s) *
    condLev (sub0 S v) lam l (Ysh (sub0 S v) lam s) (β ∩ subtree S v)

variable {S lam l}

lemma PRep_add {v : List α} {G₁ G₂ : Finset (List α) → ℝ} {a₁ a₂ : List α → Finset (List α) → ℝ}
    (h₁ : PRep S lam l v G₁ a₁) (h₂ : PRep S lam l v G₂ a₂) :
    PRep S lam l v (fun β => G₁ β + G₂ β) (fun s γ => a₁ s γ + a₂ s γ) := by
  intro β hβ
  show G₁ β + G₂ β = _
  rw [h₁ β hβ, h₂ β hβ, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

lemma PRep_sum {v : List α} {G : α → Finset (List α) → ℝ} {a : α → List α → Finset (List α) → ℝ}
    (h : ∀ i, PRep S lam l v (G i) (a i)) :
    PRep S lam l v (fun β => ∑ i, G i β) (fun s γ => ∑ i, a i s γ) := by
  intro β hβ
  show ∑ i, G i β = _
  rw [sum_congr rfl fun i _ => h i β hβ, sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_mul]

lemma DRep_zero (v : List α) : DRep S lam l v (fun _ => 0) (fun _ _ => 0) := by
  intro β _; simp

/-- **Lift to the product law**: a descendant-law representation at the child `vi` is a
product-law representation at `v` (`H6R.condLev_T`, from `cfg_split`). -/
lemma inter_subtree_inter {β : Finset (List α)} {v c : List α} (h : v <+: c) :
    (β ∩ subtree S v) ∩ subtree S c = β ∩ subtree S c := by
  rw [inter_assoc]
  congr 1
  refine inter_eq_right.2 fun x hx => mem_subtree.2 ⟨(mem_subtree.1 hx).1, h.trans (mem_subtree.1 hx).2⟩

lemma lift (Hc : CfgSplitAt α) (hpos : ∀ x ∈ S, 0 < lam x) {v : List α} (hvl : v.length < l)
    (i : α) {G : Finset (List α) → ℝ} {a : List α → Finset (List α) → ℝ}
    (h : DRep S lam l (v ++ [i]) G a) :
    PRep S lam l v G (fun s γ => if v ++ [i] <+: s then a s γ else 0) := by
  intro β hβ
  have hX : ∀ x ∈ sub0 S v, 0 < lam x := fun x hx => hpos x (subtree_sub S v (mem_of_mem_erase hx))
  have hsub : subtree (sub0 S v) (v ++ [i]) = subtree S (v ++ [i]) :=
    subtree_sub0 S (List.prefix_append v [i]) (by simp)
  have hlev : (level (sub0 S v) l).filter (fun s => v ++ [i] <+: s) = level (subtree S (v ++ [i])) l := by
    ext s
    simp only [mem_filter, mem_level, mem_sub0, mem_subtree]
    constructor
    · rintro ⟨⟨⟨h1, -, -⟩, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      refine ⟨⟨⟨h1, (List.prefix_append v [i]).trans h3, fun he => ?_⟩, h2⟩, h3⟩
      rw [he] at h3; have := h3.length_le; simp at this
  have hβX : β ∩ subtree S v ⊆ level (sub0 S v) l := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_inter.1 hs
    have hsl := (mem_level.1 (hβ h1)).2
    refine mem_level.2 ⟨mem_sub0.2 ⟨(mem_level.1 (hβ h1)).1, (mem_subtree.1 h2).2, fun he => ?_⟩, hsl⟩
    rw [he] at hsl; omega
  rw [h β hβ]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, hlev]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ∈ subtree (sub0 S v) (v ++ [i]) := by
    rw [hsub]; exact (mem_filter.1 hs).1
  rw [condLev_T Hc i (sub0_strict S v) hX l hs' hβX, hsub,
    inter_subtree_inter (List.prefix_append v [i])]

lemma erase_split {β₀ b : Finset (List α)} {s : List α} (hs : s ∉ β₀) :
    (β₀ ∪ b).erase s = β₀ ∪ b.erase s := by
  rw [erase_union_distrib, erase_eq_of_notMem hs]

lemma sub0_level_sub {v : List α} {b : Finset (List α)} (hb : b ⊆ level (sub0 S v) l) :
    b ⊆ subtree S v ∧ b ⊆ level S l := by
  refine ⟨fun x hx => mem_of_mem_erase (level_sub l (hb hx)), fun x hx => ?_⟩
  exact mem_level.2 ⟨subtree_sub S v (mem_of_mem_erase (level_sub l (hb hx))),
    (mem_level.1 (hb hx)).2⟩

/-- **Transfer to the descendant law** (heat (H5), `H6R.transfer`): coefficients `× H_v^{(s)}`. -/
lemma transfer_out (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α) (hpos : ∀ x ∈ S, 0 < lam x)
    {v : List α} (hv : v ∈ S) (hvl : v.length < l) {G : Finset (List α) → ℝ}
    {a : List α → Finset (List α) → ℝ} (h : PRep S lam l v (fun β => G β / Hrat S lam l β v) a) :
    DRep S lam l v G (fun s γ => a s γ * Hrat S lam l (insert s γ) v) := by
  intro β hβ
  set β₀ := β \ subtree S v
  set b := β ∩ subtree S v
  have h₀ : ∀ s ∈ β₀, s ∉ subtree S v := sdiff_not_mem v
  have hβ₀S : β₀ ⊆ S := fun s hs => (mem_filter.1 (hβ (mem_sdiff.1 hs).1)).1
  have hβ₀l : β₀ ⊆ level S l := sdiff_subset.trans hβ
  have hb : b ⊆ level (subtree S v) l := fun s hs =>
    mem_level.2 ⟨(mem_inter.1 hs).2, (mem_level.1 (hβ (mem_inter.1 hs).1)).2⟩
  have hnot : ∀ s ∈ subtree S v, s ∉ β₀ := fun s hs h' => h₀ s h' hs
  have key := transfer Hc H3 H5 hpos hv hvl (fun b' => G (β₀ ∪ b'))
    (fun s γ => a s (β₀ ∪ γ)) (fun b' hb' => by
      obtain ⟨hb'v, hb'l⟩ := sub0_level_sub (S := S) (l := l) hb'
      have hx := h (β₀ ∪ b') (union_subset hβ₀l hb'l)
      beta_reduce at hx ⊢
      rw [Hrat_local (inside_split h₀ hβ₀S), union_inter_subtree h₀ hb'v] at hx
      rw [hx]
      refine sum_congr rfl fun s hs => ?_
      rw [erase_split (hnot s (mem_of_mem_erase (level_sub l hs)))]) b hb
  have hβe : β₀ ∪ b = β := sdiff_union_inter β _
  beta_reduce at key
  rw [hβe] at key
  rw [key]
  refine sum_congr rfl fun s hs => ?_
  have hsv : s ∈ subtree S v := level_sub l hs
  have e1 : β₀ ∪ b.erase s = β.erase s := by
    rw [← erase_split (hnot s hsv), hβe]
  have e2 : Hrat S lam l (insert s (b.erase s)) v = Hrat S lam l (insert s (β.erase s)) v := by
    refine Hrat_local fun x hx => ?_
    constructor
    · intro hx'
      rcases mem_insert.1 hx' with h1 | h1
      · exact mem_insert.2 (Or.inl h1)
      · obtain ⟨h2, h3⟩ := mem_erase.1 h1
        exact mem_insert.2 (Or.inr (mem_erase.2 ⟨h2, (mem_inter.1 h3).1⟩))
    · intro hx'
      rcases mem_insert.1 hx' with h1 | h1
      · exact mem_insert.2 (Or.inl h1)
      · obtain ⟨h2, h3⟩ := mem_erase.1 h1
        exact mem_insert.2 (Or.inr (mem_erase.2 ⟨h2, mem_inter.2 ⟨h3,
          mem_subtree.2 ⟨(mem_level.1 (hβ h3)).1, hx⟩⟩⟩))
  rw [e1, e2]

/-- **The §1 representation of a product test, outside data as parameters** (`h6_rep_path` (i)
applied for each outside assignment, the families glued by choice). -/
lemma prep_of_h6 {C : ℝ} {v : List α} (hvl : v.length < l)
    (H6 : ∀ Λ : ℝ, 0 ≤ Λ → ∀ G : Finset (List α) → ℝ,
      (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
        β' ⊆ level ((subtree S v).erase v) l →
        (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
        |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
      hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
      ∃ a : List α → Finset (List α) → ℝ,
        (∀ β ⊆ level ((subtree S v).erase v) l, G β =
          ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
            condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
        (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
          |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t)))
    (G : Finset (List α) → ℝ) (Λf : Finset (List α) → ℝ) (hΛ : ∀ β, 0 ≤ Λf β)
    (hLip : ∀ β ⊆ level S l, ∀ β' ⊆ level S l, ∀ i : α, Agree (v ++ [i]) β β' →
      |G β - G β'| ≤ Λf (β \ subtree S v) * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|)
    (hcent : ∀ β ⊆ level S l, hcE (sub0 S v) lam (fun J => G (β \ subtree S v ∪ lev l J)) = 0) :
    ∃ a : List α → Finset (List α) → ℝ, PRep S lam l v G a ∧
      ∀ β ⊆ level S l, ∀ s ∈ level (sub0 S v) l,
        |a s (β.erase s)| ≤ C * Λf (β \ subtree S v) * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t) := by
  have hex : ∀ β₀ : Finset (List α), ∃ a : List α → Finset (List α) → ℝ,
      β₀ ⊆ level S l → (∀ s ∈ β₀, s ∉ subtree S v) →
        (∀ b ⊆ level (sub0 S v) l, G (β₀ ∪ b) = ∑ s ∈ level (sub0 S v) l, a s (b.erase s) *
          condLev (sub0 S v) lam l (Ysh (sub0 S v) lam s) b) ∧
        (∀ b ⊆ level (sub0 S v) l, ∀ s ∈ level (sub0 S v) l,
          |a s (b.erase s)| ≤ C * Λf β₀ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) := by
    intro β₀
    by_cases hv0 : β₀ ⊆ level S l ∧ ∀ s ∈ β₀, s ∉ subtree S v
    · obtain ⟨hβ₀l, h₀⟩ := hv0
      have hβ₀S : β₀ ⊆ S := fun s hs => (mem_level.1 (hβ₀l hs)).1
      obtain ⟨a, ha1, ha2⟩ := H6 (Λf β₀) (hΛ β₀) (fun b => G (β₀ ∪ b)) (fun i b b' hb hb' hag => by
        obtain ⟨hbv, hbl⟩ := sub0_level_sub (S := S) (l := l) hb
        obtain ⟨hb'v, hb'l⟩ := sub0_level_sub (S := S) (l := l) hb'
        have hag' : Agree (v ++ [i]) (β₀ ∪ b) (β₀ ∪ b') := by
          intro s hs; simp only [mem_union]; rw [hag s hs]
        have := hLip (β₀ ∪ b) (union_subset hβ₀l hbl) (β₀ ∪ b') (union_subset hβ₀l hb'l) i hag'
        rw [union_sdiff_subtree h₀ hbv] at this
        have hloc : ∀ c : Finset (List α), c ⊆ subtree S v →
            Hrat S lam l (β₀ ∪ c) (v ++ [i]) = Hrat S lam l c (v ++ [i]) := fun c hc =>
          Hrat_local fun s hs => inside_split h₀ hβ₀S s ((List.prefix_append v [i]).trans hs)
        rwa [hloc b hbv, hloc b' hb'v] at this) (by
        have := hcent β₀ hβ₀l
        rwa [show β₀ \ subtree S v = β₀ from sdiff_eq_self_of_disjoint
          (disjoint_left.2 fun s hs => h₀ s hs)] at this)
      exact ⟨a, fun _ _ => ⟨ha1, ha2⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hv0⟩
  choose A hA using hex
  refine ⟨fun s γ => A (γ \ subtree S v) s (γ ∩ subtree S v), fun β hβ => ?_, fun β hβ s hs => ?_⟩
  · have hβ₀l : β \ subtree S v ⊆ level S l := sdiff_subset.trans hβ
    have hb : β ∩ subtree S v ⊆ level (sub0 S v) l := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_inter.1 hs
      have hsl := (mem_level.1 (hβ h1)).2
      refine mem_level.2 ⟨mem_sub0.2 ⟨(mem_level.1 (hβ h1)).1, (mem_subtree.1 h2).2, fun he => ?_⟩, hsl⟩
      rw [he] at hsl; omega
    have := (hA (β \ subtree S v) hβ₀l (sdiff_not_mem v)).1 _ hb
    rw [sdiff_union_inter] at this
    rw [this]
    refine sum_congr rfl fun s hs => ?_
    have hsv : s ∈ subtree S v := mem_of_mem_erase (level_sub l hs)
    have e1 : (β.erase s) \ subtree S v = β \ subtree S v := by
      ext x; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun he => h2 (he ▸ hsv), h1⟩, h2⟩
    have e2 : (β.erase s) ∩ subtree S v = (β ∩ subtree S v).erase s := by
      ext x; simp only [mem_inter, mem_erase]; tauto
    beta_reduce
    rw [e1, e2]
  · have hβ₀l : β \ subtree S v ⊆ level S l := sdiff_subset.trans hβ
    have hb : β ∩ subtree S v ⊆ level (sub0 S v) l := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_inter.1 hs
      have hsl := (mem_level.1 (hβ h1)).2
      refine mem_level.2 ⟨mem_sub0.2 ⟨(mem_level.1 (hβ h1)).1, (mem_subtree.1 h2).2, fun he => ?_⟩, hsl⟩
      rw [he] at hsl; omega
    have hsv : s ∈ subtree S v := mem_of_mem_erase (level_sub l hs)
    have := (hA (β \ subtree S v) hβ₀l (sdiff_not_mem v)).2 _ hb s hs
    have e1 : (β.erase s) \ subtree S v = β \ subtree S v := by
      ext x; simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun he => h2 (he ▸ hsv), h1⟩, h2⟩
    have e2 : (β.erase s) ∩ subtree S v = (β ∩ subtree S v).erase s := by
      ext x; simp only [mem_inter, mem_erase]; tauto
    simp only
    rw [e1, e2]
    exact this

end RepLayer

/-! ### Part 7. The unrolled construction: downward induction from depth `L` to the root -/

section Claim

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The Lipschitz constant of the product test at `v` (outside data of `β`). -/
def Lam (d : ℕ) (lamLo : ℝ) (S : Finset (List α)) (lam : List α → ℝ) (l L : ℕ) (v : List α)
    (β : Finset (List α)) : ℝ :=
  KL d lamLo * eR S lam l L v * |Uf S lam l (β \ subtree S v) v|

/-- The §1 coefficient bound of the test at depth `t` of the route of `s`. -/
def Wt (d : ℕ) (lamLo : ℝ) (S : Finset (List α)) (lam : List α → ℝ) (l L : ℕ) (C : ℝ)
    (s : List α) (t : ℕ) (β : Finset (List α)) : ℝ :=
  C * Lam d lamLo S lam l L (s.take t) β * ∏ t' ∈ Ioo t l, piF S lam l (s.take t')

/-- The (H5) transfer factors `∏_{a ≤ t' ≤ b} H^{(s)}_{s|_{t'}}`. -/
def HP (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (s : List α) (a b : ℕ)
    (β : Finset (List α)) : ℝ :=
  ∏ t' ∈ Icc a b, Hrat S lam l (insert s (β.erase s)) (s.take t')

/-- The coefficient bound of the representation of `M_v`. -/
def Bnd (d : ℕ) (lamLo : ℝ) (S : Finset (List α)) (lam : List α → ℝ) (l L : ℕ) (C : ℝ)
    (v s : List α) (β : Finset (List α)) : ℝ :=
  ∑ t ∈ Icc v.length L, HP S lam l s v.length t β * Wt d lamLo S lam l L C s t β

lemma Lam_sdiff (d : ℕ) (lamLo : ℝ) (S : Finset (List α)) (lam : List α → ℝ) (l L : ℕ)
    (v : List α) (β : Finset (List α)) :
    Lam d lamLo S lam l L v (β \ subtree S v) = Lam d lamLo S lam l L v β := by
  unfold Lam; rw [Finset.sdiff_idem]

variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {S : Finset (List α)}
  {lam : List α → ℝ} (hT : HeatTree d lamLo S lam)
include hd hlo hT

lemma Hsup_nonneg {l : ℕ} (u : List α) : 0 ≤ Hsup S lam l u :=
  (H_nonneg hd hlo hT ∅ u).trans (Hrat_le_Hsup S lam (empty_subset _) u)

lemma Hinf_nonneg {l : ℕ} (u : List α) : 0 ≤ Hinf S lam l u :=
  le_inf' _ _ fun β _ => H_nonneg hd hlo hT β u

lemma piF_nonneg' {l : ℕ} (u : List α) : 0 ≤ piF S lam l u := by
  unfold piF
  have h1 := occMsg_nonneg (hpos hd hlo hT) u
  have h2 : 0 ≤ ∏ k, max 1 (Hsup S lam l (u ++ [k])) :=
    prod_nonneg fun k _ => le_trans zero_le_one (le_max_left _ _)
  have h3 := Hsup_nonneg hd hlo hT (l := l) u
  have h4 := Hinf_le_Hsup S lam l u
  have h5 : 0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by linarith
  positivity

lemma Lam_nonneg {l L : ℕ} (v : List α) (β : Finset (List α)) :
    0 ≤ Lam d lamLo S lam l L v β :=
  mul_nonneg (mul_nonneg (KL_nonneg hd hlo) (eR_nonneg S lam l L v)) (abs_nonneg _)

lemma Wt_nonneg {l L : ℕ} {C : ℝ} (hC : 0 ≤ C) (s : List α) (t : ℕ) (β : Finset (List α)) :
    0 ≤ Wt d lamLo S lam l L C s t β :=
  mul_nonneg (mul_nonneg hC (Lam_nonneg hd hlo hT _ _))
    (prod_nonneg fun _ _ => piF_nonneg' hd hlo hT _)

lemma HP_nonneg {l : ℕ} (s : List α) (a b : ℕ) (β : Finset (List α)) : 0 ≤ HP S lam l s a b β :=
  prod_nonneg fun _ _ => H_nonneg hd hlo hT _ _

lemma Bnd_nonneg {l L : ℕ} {C : ℝ} (hC : 0 ≤ C) (v s : List α) (β : Finset (List α)) :
    0 ≤ Bnd d lamLo S lam l L C v s β :=
  sum_nonneg fun _ _ => mul_nonneg (HP_nonneg hd hlo hT _ _ _ _) (Wt_nonneg hd hlo hT hC _ _ _)

omit hd hlo hT in
lemma Bnd_last {l L : ℕ} {C : ℝ} {v s : List α} (hv : v.length = L) (β : Finset (List α)) :
    Bnd d lamLo S lam l L C v s β =
      Hrat S lam l (insert s (β.erase s)) (s.take L) * Wt d lamLo S lam l L C s L β := by
  unfold Bnd HP; rw [hv, Icc_self, sum_singleton, Icc_self, prod_singleton]

omit hd hlo hT in
lemma Bnd_step {l L : ℕ} {C : ℝ} {v s : List α} (hv : v.length < L) (i : α)
    (β : Finset (List α)) :
    Bnd d lamLo S lam l L C v s β = Hrat S lam l (insert s (β.erase s)) (s.take v.length) *
      (Wt d lamLo S lam l L C s v.length β + Bnd d lamLo S lam l L C (v ++ [i]) s β) := by
  unfold Bnd
  rw [List.length_append, List.length_singleton, ← insert_Icc_add_one_left_eq_Icc hv.le,
    sum_insert (by simp), mul_add, mul_sum]
  congr 1
  · unfold HP; rw [Icc_self, prod_singleton]
  · refine sum_congr rfl fun t ht => ?_
    unfold HP
    rw [← insert_Icc_add_one_left_eq_Icc (by simp at ht; omega), prod_insert (by simp)]
    ring

end Claim

/-- The form (i) of `h6_rep_path` at the vertex `v` with constant `C`. -/
def H6i {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (C : ℝ) (v : List α) : Prop :=
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ G : Finset (List α) → ℝ,
    (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
      β' ⊆ level ((subtree S v).erase v) l →
      (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
      |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
    hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
    ∃ a : List α → Finset (List α) → ℝ,
      (∀ β ⊆ level ((subtree S v).erase v) l, G β =
        ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
          condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
      (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
        |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t))

section ClaimA

variable {α : Type} [Fintype α] [DecidableEq α]
variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {S : Finset (List α)}
  {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α) (Hc : CfgSplitAt α)
  (H3 : H3At α) (H5 : H5At α)
include hd hlo hT TR Hc H3 H5

/-- The §1 representation of the product test at a free vertex of depth `≤ L`. -/
lemma core {l L : ℕ} (hL : L + 2 = l) {C : ℝ} {v : List α} (hv : v ∈ S) (hvL : v.length ≤ L)
    (H6 : H6i S lam l C v) :
    ∃ r, PRep S lam l v (Pt S lam l L v) r ∧ ∀ β ⊆ level S l, ∀ s ∈ level (sub0 S v) l,
      |r s (β.erase s)| ≤ C * Lam d lamLo S lam l L v β *
        ∏ t ∈ Ioo v.length l, piF S lam l (s.take t) := by
  have hvl : v.length < l := by omega
  obtain ⟨r, hr1, hr2⟩ := prep_of_h6 hvl H6 (Pt S lam l L v) (Lam d lamLo S lam l L v)
    (fun β => Lam_nonneg hd hlo hT v β)
    (fun β hβ β' hβ' i hag => by
      rw [Lam_sdiff]; exact Pt_lip hd hlo hT TR H3 hL hβ hβ' hv hvL i hag)
    (fun β hβ => Pt_cent Hc H3 (hpos hd hlo hT) L hβ hv hvl)
  exact ⟨r, hr1, fun β hβ s hs => by have := hr2 β hβ s hs; rwa [Lam_sdiff] at this⟩

/-- **Claim A** (heat §2 unrolled; C-3 §2 "Hence exactly `a_s=Σ_tA_tρ_t(s)+A_{l−h₀}ρ'(s)`"): the
main test `M_v` at depth `L − n` has a descendant-law representation with coefficients bounded by
`Σ_{|v| ≤ t ≤ L} (∏_{|v|≤t'≤t} H^{(s)}_{s|_{t'}}) C Λ_t ∏_{t<t'<l} π(s|_{t'})`. -/
lemma claimA {l L : ℕ} (hL : L + 2 = l) {C : ℝ} (hC : 0 ≤ C)
    (H6 : ∀ v : List α, v ∈ S → v.length < l → H6i S lam l C v) :
    ∀ n : ℕ, ∀ v : List α, v.length + n = L → ∃ a : List α → Finset (List α) → ℝ,
      DRep S lam l v (Mt S lam l v) a ∧ ∀ β ⊆ level S l, ∀ s ∈ level (subtree S v) l,
        |a s (β.erase s)| ≤ Bnd d lamLo S lam l L C v s β := by
  intro n
  induction n with
  | zero =>
    intro v hvL
    have hvL' : v.length = L := by omega
    by_cases hv : v ∈ S
    swap
    · refine ⟨fun _ _ => 0, fun β hβ => ?_, fun β hβ s hs => ?_⟩
      · rw [Mt_of_not (fun h => hv h.mem)]; simp
      · rw [abs_zero]; exact Bnd_nonneg hd hlo hT hC v s β
    have hvl : v.length < l := by omega
    obtain ⟨r, hr1, hr2⟩ := core hd hlo hT TR Hc H3 H5 hL hv hvL'.le (H6 v hv hvl)
    have hP : PRep S lam l v (fun β => Mt S lam l v β / Hrat S lam l β v) r := by
      intro β hβ
      have := hr1 β hβ
      unfold Pt at this
      rw [if_neg (by omega), sub_zero] at this
      exact this
    refine ⟨_, transfer_out Hc H3 H5 (hpos hd hlo hT) hv hvl hP, fun β hβ s hs => ?_⟩
    have hs0 : s ∈ level (sub0 S v) l := by rw [level_sub0 hvl]; exact hs
    have hvs : v <+: s := (mem_subtree.1 (level_sub l hs)).2
    have htake : s.take v.length = v := (List.prefix_iff_eq_take.1 hvs).symm
    have htake' : s.take L = v := by rw [← hvL']; exact htake
    rw [Bnd_last hvL', abs_mul, abs_of_nonneg (H_nonneg hd hlo hT _ _), mul_comm]
    unfold Wt
    have h2 := hr2 β hβ s hs0
    rw [hvL'] at h2
    rw [htake']
    exact mul_le_mul_of_nonneg_left h2 (H_nonneg hd hlo hT _ _)
  | succ n ih =>
    intro v hvL
    have hlt : v.length < L := by omega
    by_cases hv : v ∈ S
    swap
    · refine ⟨fun _ _ => 0, fun β hβ => ?_, fun β hβ s hs => ?_⟩
      · rw [Mt_of_not (fun h => hv h.mem)]; simp
      · rw [abs_zero]; exact Bnd_nonneg hd hlo hT hC v s β
    have hvl : v.length < l := by omega
    obtain ⟨r, hr1, hr2⟩ := core hd hlo hT TR Hc H3 H5 hL hv hlt.le (H6 v hv hvl)
    have hch : ∀ i : α, ∃ a : List α → Finset (List α) → ℝ,
        DRep S lam l (v ++ [i]) (Mt S lam l (v ++ [i])) a ∧ ∀ β ⊆ level S l,
          ∀ s ∈ level (subtree S (v ++ [i])) l,
            |a s (β.erase s)| ≤ Bnd d lamLo S lam l L C (v ++ [i]) s β :=
      fun i => ih (v ++ [i]) (by simp; omega)
    choose A hA1 hA2 using hch
    have hadd := PRep_add hr1 (PRep_sum fun i => lift Hc (hpos hd hlo hT) hvl i (hA1 i))
    have hP : PRep S lam l v (fun β => Mt S lam l v β / Hrat S lam l β v)
        (fun s γ => r s γ + ∑ i, (if v ++ [i] <+: s then A i s γ else 0)) := by
      intro β hβ
      rw [← hadd β hβ]
      unfold Pt
      beta_reduce
      rw [if_pos hlt]
      ring
    refine ⟨_, transfer_out Hc H3 H5 (hpos hd hlo hT) hv hvl hP, fun β hβ s hs => ?_⟩
    have hsS := mem_subtree.1 (level_sub l hs)
    have hsl : s.length = l := (mem_level.1 hs).2
    have htake : s.take v.length = v := (List.prefix_iff_eq_take.1 hsS.2).symm
    obtain ⟨i₀, hi₀⟩ := child_pre_of hsS.2 (by omega)
    have hsum1 : ∑ i, (if v ++ [i] <+: s then A i s (β.erase s) else 0) = A i₀ s (β.erase s) := by
      rw [sum_eq_single i₀ (fun j _ hj => if_neg fun h => hj (pre_child_eq h hi₀)) (by simp),
        if_pos hi₀]
    have hs0 : s ∈ level (sub0 S v) l := by rw [level_sub0 hvl]; exact hs
    have hsi : s ∈ level (subtree S (v ++ [i₀])) l := mem_level.2 ⟨mem_subtree.2 ⟨hsS.1, hi₀⟩, hsl⟩
    rw [hsum1, Bnd_step hlt i₀, htake, abs_mul, abs_of_nonneg (H_nonneg hd hlo hT _ _), mul_comm]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ (hA2 i₀ β hβ s hsi)))
      (H_nonneg hd hlo hT _ _)
    unfold Wt
    rw [htake]
    exact hr2 β hβ s hs0

end ClaimA

/-! ### Part 8. (H8), the root, and the bounded heights -/

section Final

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The (H8) constant. -/
def K8 (d : ℕ) (lamLo : ℝ) : ℝ :=
  KU d lamLo * (1 + lamc d) * (2 * (1 + lamc d)) * Real.exp (K2 d lamLo * angY (bc d)) /
    (2 * Real.sqrt (c0 d lamLo) * (1 - bc d))

lemma secW_nonneg (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (v : List α) (i : α) : 0 ≤ secW S lam l β v i :=
  h2u_secW_nonneg (lam v) (fun _ => angY_nonneg _) (fun _ => angY_nonneg _) i

lemma pathW_secW_nonneg (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ)
    (β : Finset (List α)) (v : List α) : 0 ≤ pathW (secW S lam l β) v :=
  pathW_nonneg (fun γ i => secW_nonneg S lam l β γ i) v

variable {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo)
include hd hlo

lemma K8_nonneg : 0 ≤ K8 d lamLo := by
  unfold K8
  have := KU_pos hd hlo; have := lamc_pos hd; have := Dmin_pos hd hlo
  positivity

variable {S : Finset (List α)} {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
include hT TR

lemma Hsup_le {l : ℕ} (u : List α) : Hsup S lam l u ≤ 1 + lamc d :=
  sup'_le _ _ fun β _ => H_le hd hlo hT TR β u

lemma piF_le {l : ℕ} (u : List α) : piF S lam l u ≤ 2 * (1 + lamc d) ^ (d + 3) := by
  have hlc := lamc_pos hd
  have h1 := occ_mem hd hlo hT TR u
  have hp1 : occMsg S lam u ≤ 1 := h1.2.trans (bc_lt_one hd).le
  have hprod : ∏ k, max 1 (Hsup S lam l (u ++ [k])) ≤ (1 + lamc d) ^ (d + 1) := by
    calc ∏ k, max 1 (Hsup S lam l (u ++ [k])) ≤ ∏ _k : α, (1 + lamc d) :=
          prod_le_prod₀ (fun k _ => le_trans zero_le_one (le_max_left _ _))
            fun k _ => max_le (by linarith) (Hsup_le hd hlo hT TR _)
      _ = (1 + lamc d) ^ Fintype.card α := by rw [prod_const, card_univ]
      _ ≤ (1 + lamc d) ^ (d + 1) := pow_le_pow_right₀ (by linarith) hT.card_le
  have hs := Hsup_le hd hlo hT TR (l := l) u
  have hs0 := Hsup_nonneg hd hlo hT (l := l) u
  have hi0 := Hinf_nonneg hd hlo hT (l := l) u
  have hp0 : 0 ≤ ∏ k, max 1 (Hsup S lam l (u ++ [k])) :=
    prod_nonneg fun k _ => le_trans zero_le_one (le_max_left _ _)
  have h2 : 2 * Hsup S lam l u - Hinf S lam l u ≤ 2 * (1 + lamc d) := by linarith
  have h20 : 0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by linarith [Hinf_le_Hsup S lam l u]
  unfold piF
  calc occMsg S lam u * (∏ k, max 1 (Hsup S lam l (u ++ [k]))) *
        (2 * Hsup S lam l u - Hinf S lam l u) * Hsup S lam l u
      ≤ 1 * (1 + lamc d) ^ (d + 1) * (2 * (1 + lamc d)) * (1 + lamc d) := by
        gcongr
    _ = 2 * (1 + lamc d) ^ (d + 3) := by ring

/-- **(H8)** (heat §2: "`A_v^{(s)}(‖U_v‖_∞+Lip U_v)≤CB_v`"; C-3 Lemma B's proof: "(H8) gives
`A^{(s)}_t(‖U_t‖+Lip U_t)≤C_8B_t`, where `B_t=q_o∏_{t'<t}w_{v_{t'}v_{t'+1}}(B)`"), at the actual
data `β` and at `β ∪ {s}` alike: the transfer factors times `|U|` at the outside data are at most
`K₈` times the route product of the secant weights. -/
lemma H8 {l L : ℕ} (hL : L + 2 = l) {β : Finset (List α)} (hβ : β ⊆ level S l) {s : List α}
    (hs : s ∈ level S l) {t : ℕ} (ht : t ≤ L) :
    HP S lam l s 0 t β * |Uf S lam l (β \ subtree S (s.take t)) (s.take t)| ≤
      K8 d lamLo * pathW (secW S lam l β) (s.take t) := by
  have hsl : s.length = l := (mem_level.1 hs).2
  set v := s.take t with hvdef
  have hvlen : v.length = t := by rw [hvdef, List.length_take]; omega
  have hvs : v <+: s := List.take_prefix t s
  set γs := insert s (β.erase s) with hγs
  have hγl : γs ⊆ level S l := insert_subset hs ((erase_subset s β).trans hβ)
  have hagγ : Agree v γs β := by
    intro x hx
    have hxs : x ≠ s := fun h => hx (h ▸ hvs)
    rw [hγs, mem_insert, mem_erase]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact absurd h hxs
      · exact h
    · intro h; exact Or.inr ⟨hxs, h⟩
  have hout : Agree v (β \ subtree S v) β := by
    have h := agree_split hβ (empty_subset (subtree S v)); rwa [union_empty] at h
  have hK8 := K8_nonneg hd hlo
  by_cases hR : RouteOK S v
  swap
  · rw [Uf_of_not hR, abs_zero, mul_zero]
    exact mul_nonneg hK8 (pathW_secW_nonneg S lam l β v)
  have hvl2 : v.length + 2 ≤ l := by omega
  have hU1 : |Uf S lam l (β \ subtree S v) v| ≤ KU d lamLo * |Uf S lam l γs v| :=
    Uf_ratio hd hlo hT TR (sdiff_subset.trans hβ) hγl hvl2 (hout.trans hagγ.symm)
  rw [abs_Uf hd hlo hT TR hγl hR hvl2] at hU1
  -- the transfer factors
  have hHP : HP S lam l s 0 t β = Pr S lam l γs v * Hrat S lam l γs v := by
    unfold HP Pr
    rw [← Nat.range_succ_eq_Icc_zero, prod_range_succ, hvlen]
    congr 1
    refine prod_congr rfl fun t' ht' => ?_
    rw [hvdef, List.take_take, min_eq_left (by simp at ht'; omega)]
  have hP := Pr_pos hd hlo hT TR (l := l) γs (v := v) (by omega)
  have hH := H_pos hd hlo hT TR (l := l) γs (u := v) (by omega)
  have hHle := H_le hd hlo hT TR (l := l) γs v
  have hD := Dd_ge hd hlo hT TR hγl hR.mem hvl2
  have hm := Dmin_pos hd hlo
  have h0S : ([] : List α) ∈ S := hR 0 (by simp)
  have hD0 := Dd_le hd hlo hT TR (l := l) γs []
  have hq0 : 0 ≤ 1 - occMsg S lam [] := by linarith [(occ_mem hd hlo hT TR []).2, bc_lt_one hd]
  have hq1 : 1 - occMsg S lam [] ≤ 1 := by linarith [(occ_mem hd hlo hT TR []).1]
  have hD0p := Dd_pos hd hlo hT TR hγl h0S (by simp; omega)
  have hW := pathW_pos hd hlo hT TR hγl v hR hvl2
  have hWβ := pathW_pos hd hlo hT TR hβ v hR hvl2
  -- the route products at `γs` and at `β`
  have hWr : pathW (secW S lam l γs) v ≤ pathW (secW S lam l β) v *
      Real.exp (K2 d lamLo * angY (bc d)) := by
    have := (route_ll hd hlo hT TR hγl hβ v hR hvl2 hagγ).2.2
    refine le_mul_exp_of_abs_log hW hWβ (this.trans ?_)
    exact mul_le_mul_of_nonneg_left (yP_diff_le hd hlo hT TR γs β (by omega)) (K2_nonneg hd hlo)
  have hlc := lamc_pos hd
  have hKU := KU_pos hd hlo
  rw [hHP]
  unfold Qr at hU1
  calc Pr S lam l γs v * Hrat S lam l γs v * |Uf S lam l (β \ subtree S v) v|
      ≤ Pr S lam l γs v * Hrat S lam l γs v * (KU d lamLo *
          ((1 - occMsg S lam []) * Dd S lam l γs [] * pathW (secW S lam l γs) v /
            Pr S lam l γs v / Dd S lam l γs v)) :=
        mul_le_mul_of_nonneg_left hU1 (mul_nonneg hP.le hH.le)
    _ = KU d lamLo * Hrat S lam l γs v * (1 - occMsg S lam []) * Dd S lam l γs [] *
          pathW (secW S lam l γs) v / Dd S lam l γs v := by
        field_simp
    _ ≤ KU d lamLo * (1 + lamc d) * 1 * (2 * (1 + lamc d)) * pathW (secW S lam l γs) v /
          (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)) := by
        refine div_le_div₀ (by positivity) ?_ hm hD
        gcongr
    _ ≤ KU d lamLo * (1 + lamc d) * 1 * (2 * (1 + lamc d)) * (pathW (secW S lam l β) v *
          Real.exp (K2 d lamLo * angY (bc d))) / (2 * Real.sqrt (c0 d lamLo) * (1 - bc d)) := by
        gcongr
    _ = K8 d lamLo * pathW (secW S lam l β) v := by unfold K8; ring

/-- **The root test is the (H2) left side**: `M_o = E[σ_o − p_o | B_l] = −q_o(H_o − 1)`. -/
lemma Mt_root {l : ℕ} (hl : 2 ≤ l) (hS : ([] : List α) ∈ S) {β : Finset (List α)}
    (hβ : β ⊆ level S l) :
    Mt S lam l [] β = condLev S lam l (fun J => ind [] J - occMsg S lam []) β := by
  have hP := hpos hd hlo hT
  have hU : ∀ b : Finset (List α), b ⊆ level S l → Uf S lam l b [] = -(1 - occMsg S lam []) :=
    fun b hb => Uf_nil hS (Dd_pos hd hlo hT TR hb hS (by simp; omega)).ne'
  have hq : occMsg S lam [] ≠ 1 := (occMsg_lt_one hP hS).ne
  rw [h2u_lhs_eq hP (by omega) hβ hq]
  unfold Mt
  rw [hU β hβ]
  have hc : cf S lam l [] β = 0 := by
    unfold cf Ein
    have hβ₀S : β \ subtree S [] ⊆ S := fun x hx => (mem_level.1 (hβ (mem_sdiff.1 hx).1)).1
    have hX : ∀ x ∈ subtree S [], 0 < lam x := fun x hx => hP x (subtree_sub S [] hx)
    rw [hcE_congr' (ψ := fun J => -(1 - occMsg S lam []) * Hrat S lam l (lev l J) [] +
        (1 - occMsg S lam [])) (fun I => by
      beta_reduce
      rw [hU _ (union_subset (sdiff_subset.trans hβ) (lev_le_level ((cfg_sub I).trans
        (subtree_sub S [])))), Hrat_local (inside_split (sdiff_not_mem []) hβ₀S)]
      ring)]
    rw [hcE_add, hcE_mul_left, hcE_const' hX (φ := fun _ => 1 - occMsg S lam [])
      (1 - occMsg S lam []) (fun _ => rfl), h2u_EH hP (v := []) (l := l) (by simp; omega)]
    ring
  rw [hc]
  ring

end Final

/-! ### Part 9. The statement for one tree and one level -/

section Main

/-- The final constant. -/
def Cf (d : ℕ) (lamLo C₆ : ℝ) : ℝ :=
  1 + C₆ * (2 * (1 + lamc d) ^ (d + 3)) + C₆ * KL d lamLo * K8 d lamLo

variable {α : Type} [Fintype α] [DecidableEq α]

lemma rhs_nonneg {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {S : Finset (List α)}
    {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (l n : ℕ) (β : Finset (List α))
    (s : List α) : 0 ≤ ∑ t ∈ range n, pathW (secW S lam l β) (s.take t) *
      (if t + 2 < l then heatE S lam l (s.take t) else 1) *
        ∏ t' ∈ Ioo t l, piF S lam l (s.take t') := by
  refine sum_nonneg fun t _ => mul_nonneg (mul_nonneg (pathW_secW_nonneg S lam l β _) ?_)
    (prod_nonneg fun _ _ => piF_nonneg' hd hlo hT _)
  split_ifs
  · exact heatE_nonneg S lam l _
  · exact zero_le_one

lemma Cf_ge {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {C₆ : ℝ} (hC₆ : 0 ≤ C₆) :
    1 ≤ Cf d lamLo C₆ ∧ C₆ * (2 * (1 + lamc d) ^ (d + 3)) ≤ Cf d lamLo C₆ ∧
      C₆ * KL d lamLo * K8 d lamLo ≤ Cf d lamLo C₆ := by
  have hlc := lamc_pos hd
  have h1 : 0 ≤ C₆ * (2 * (1 + lamc d) ^ (d + 3)) := by positivity
  have h2 : 0 ≤ C₆ * KL d lamLo * K8 d lamLo :=
    mul_nonneg (mul_nonneg hC₆ (KL_nonneg hd hlo)) (K8_nonneg hd hlo)
  unfold Cf
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`h2u_unroll` for one heat tree and one level**, with `h₀ = 2`. -/
lemma main {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {C₆ : ℝ} (hC₆ : 0 ≤ C₆)
    {S : Finset (List α)} {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (TR : TRAt α)
    (Hc : CfgSplitAt α) (H3 : H3At α) (H5 : H5At α)
    (H6 : ∀ (l : ℕ) (v : List α), v ∈ S → v.length ≤ l → ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ Λ * |x - y|) →
          hcE (subtree S v) lam (fun J => F (Hrat S lam l (lev l J) v)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level (subtree S v) l, F (Hrat S lam l β v) =
              ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
                condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β) ∧
            (∀ β ⊆ level (subtree S v) l, ∀ s ∈ level (subtree S v) l,
              |a s (β.erase s)| ≤ C₆ * Λ * ∏ t ∈ Ico v.length l, piF S lam l (s.take t))) ∧
        (v.length < l → ∀ G : Finset (List α) → ℝ,
          (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
            β' ⊆ level ((subtree S v).erase v) l →
            (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
            |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
          hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level ((subtree S v).erase v) l, G β =
              ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
                condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
            (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
              |a s (β.erase s)| ≤ C₆ * Λ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t))))
    (l : ℕ) :
    ∃ a : List α → Finset (List α) → ℝ,
      (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
        ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
      (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ Cf d lamLo C₆ *
        ∑ t ∈ range (l - 2 + 1), pathW (secW S lam l β) (s.take t) *
          (if t + 2 < l then heatE S lam l (s.take t) else 1) *
            ∏ t' ∈ Ioo t l, piF S lam l (s.take t')) := by
  have hP := hpos hd hlo hT
  obtain ⟨hC1, hC2, hC3⟩ := Cf_ge hd hlo hC₆
  by_cases hS : ([] : List α) ∈ S
  swap
  · -- the root is not free: both sides vanish
    refine ⟨fun _ _ => 0, fun β hβ => ?_, fun β hβ s hs => ?_⟩
    · simp only [zero_mul, sum_const_zero]
      have hm : occMsg S lam [] = 0 := occMsg_notMem hS
      unfold condLev
      rw [div_eq_zero_iff]; left
      refine sum_eq_zero fun I _ => ?_
      have : ([] : List α) ∉ I.1 := fun h => hS (cfg_sub I h)
      simp [ind, this, hm]
    · rw [abs_zero]
      exact mul_nonneg (by linarith) (rhs_nonneg hd hlo hT l _ β s)
  rcases Nat.lt_or_ge 2 l with hl | hl
  · -- the unrolled construction, `L = l − 2 ≥ 1`
    set L := l - 2 with hLdef
    have hL : L + 2 = l := by omega
    have H6all : ∀ v : List α, v ∈ S → v.length < l → H6i S lam l C₆ v :=
      fun v hv hvl Λ hΛ G hG hG0 => (H6 l v hv hvl.le Λ hΛ).2 hvl G hG hG0
    obtain ⟨a, hrep, hbnd⟩ := claimA hd hlo hT TR Hc H3 H5 hL hC₆ H6all L [] (by simp)
    have hSS : subtree S ([] : List α) = S := subtree_nil S
    refine ⟨a, fun β hβ => ?_, fun β hβ s hs => ?_⟩
    · rw [← Mt_root hd hlo hT TR hl.le hS hβ, hrep β hβ, hSS,
        inter_eq_left.2 fun x hx => (mem_level.1 (hβ hx)).1]
    · have hs' : s ∈ level (subtree S []) l := by rw [hSS]; exact hs
      have hsl : s.length = l := (mem_level.1 hs).2
      refine (hbnd β hβ s hs').trans ?_
      unfold Bnd
      rw [List.length_nil, ← Nat.range_succ_eq_Icc_zero, mul_sum]
      refine sum_le_sum fun t ht => ?_
      have htL : t ≤ L := by simp at ht; omega
      have hlen : (s.take t).length = t := by rw [List.length_take]; omega
      have h8 := H8 hd hlo hT TR hL hβ hs htL
      unfold Wt Lam eR
      rw [hlen]
      have hif : (if t < L then heatE S lam l (s.take t) else 1) =
          (if t + 2 < l then heatE S lam l (s.take t) else 1) := by
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
      rw [hif]
      set e := (if t + 2 < l then heatE S lam l (s.take t) else 1)
      set PP := ∏ t' ∈ Ioo t l, piF S lam l (s.take t')
      have he : 0 ≤ e := by
        simp only [e]; split_ifs
        · exact heatE_nonneg S lam l _
        · exact zero_le_one
      have hPP : 0 ≤ PP := prod_nonneg fun _ _ => piF_nonneg' hd hlo hT _
      have hW := pathW_secW_nonneg S lam l β (s.take t)
      have hKL := KL_nonneg hd hlo
      calc HP S lam l s 0 t β * (C₆ * (KL d lamLo * e *
            |Uf S lam l (β \ subtree S (s.take t)) (s.take t)|) * PP)
          = C₆ * KL d lamLo * e * PP * (HP S lam l s 0 t β *
              |Uf S lam l (β \ subtree S (s.take t)) (s.take t)|) := by ring
        _ ≤ C₆ * KL d lamLo * e * PP * (K8 d lamLo * pathW (secW S lam l β) (s.take t)) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (C₆ * KL d lamLo * K8 d lamLo) * (pathW (secW S lam l β) (s.take t) * e * PP) := by
            ring
        _ ≤ Cf d lamLo C₆ * (pathW (secW S lam l β) (s.take t) * e * PP) :=
            mul_le_mul_of_nonneg_right hC3 (by positivity)
  · -- bounded levels `l ≤ 2`
    have hsum : ∀ (β : Finset (List α)) (s : List α),
        ∑ t ∈ range (l - 2 + 1), pathW (secW S lam l β) (s.take t) *
          (if t + 2 < l then heatE S lam l (s.take t) else 1) *
            ∏ t' ∈ Ioo t l, piF S lam l (s.take t') = ∏ t' ∈ Ioo 0 l, piF S lam l (s.take t') := by
      intro β s
      rw [show l - 2 + 1 = 1 by omega, sum_range_one, List.take_zero, pathW_nil,
        if_neg (by omega), one_mul, one_mul]
    rcases Nat.eq_zero_or_pos l with hl0 | hl0
    · subst hl0
      obtain ⟨h1, -, -⟩ := h2u_level_zero d 2 2 (Cf d lamLo C₆) 0 hC1 S lam
      refine ⟨fun _ _ => 1, h1, fun β hβ s hs => ?_⟩
      rw [hsum]
      simp only [Ioo_self, prod_empty, mul_one, abs_one]
      exact hC1
    · set q := 1 - occMsg S lam [] with hqdef
      have hq0 : 0 ≤ q := by have := occMsg_le_one hP []; linarith
      have hq1 : q ≤ 1 := by have := occMsg_nonneg hP []; linarith
      have hq : occMsg S lam [] ≠ 1 := (occMsg_lt_one hP hS).ne
      set F : ℝ → ℝ := fun x => -q * (x - 1) with hF
      have hFL : ∀ x y, |F x - F y| ≤ q * |x - y| := fun x y => by
        rw [hF]; simp only
        rw [show -q * (x - 1) - -q * (y - 1) = -q * (x - y) by ring, abs_mul, abs_neg,
          abs_of_nonneg hq0]
      have hX : ∀ x ∈ subtree S [], 0 < lam x := fun x hx => hP x (subtree_sub S [] hx)
      have hcent : hcE (subtree S []) lam (fun J => F (Hrat S lam l (lev l J) [])) = 0 := by
        have hE := h2u_EH hP (v := []) (l := l) (by simpa using hl0)
        rw [hcE_congr' (ψ := fun J => -q * Hrat S lam l (lev l J) [] + q) (fun I => by
          rw [hF]; ring), hcE_add, hcE_mul_left, hE,
          hcE_const' hX (φ := fun _ => q) q (fun _ => rfl)]
        ring
      obtain ⟨a, hid, hbd⟩ := (H6 l [] hS (Nat.zero_le _) q hq0).1 F hFL hcent
      rw [subtree_nil] at hid hbd
      refine ⟨a, fun β hβ => ?_, fun β hβ s hs => ?_⟩
      · rw [h2u_lhs_eq hP hl0 hβ hq]
        exact hid β hβ
      · rw [hsum]
        have h := hbd β hβ s hs
        simp only [List.length_nil] at h
        rw [← Ioo_insert_left hl0, prod_insert (by simp), List.take_zero] at h
        have hpi := piF_le hd hlo hT TR (l := l) ([] : List α)
        have hPP : 0 ≤ ∏ t' ∈ Ioo 0 l, piF S lam l (s.take t') :=
          prod_nonneg fun _ _ => piF_nonneg' hd hlo hT _
        have hpi0 := piF_nonneg' hd hlo hT (l := l) ([] : List α)
        refine h.trans ?_
        calc C₆ * q * (piF S lam l [] * ∏ t' ∈ Ioo 0 l, piF S lam l (s.take t'))
            ≤ C₆ * 1 * (2 * (1 + lamc d) ^ (d + 3) * ∏ t' ∈ Ioo 0 l, piF S lam l (s.take t')) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hq1 hC₆) (mul_le_mul_of_nonneg_right hpi hPP)
                (mul_nonneg hpi0 hPP) (by rw [mul_one]; exact hC₆)
          _ = C₆ * (2 * (1 + lamc d) ^ (d + 3)) * ∏ t' ∈ Ioo 0 l, piF S lam l (s.take t') := by
              ring
          _ ≤ Cf d lamLo C₆ * ∏ t' ∈ Ioo 0 l, piF S lam l (s.take t') :=
              mul_le_mul_of_nonneg_right hC2 hPP

end Main

end CritFPTAS.SCHeat.H2UU

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat.H6R
  CritFPTAS.SCHeat.H2UU

/-- **(H2) unrolled, before the summation** (node `h2u_unroll`; v3 sub-node of `h2u`), proved from
five frozen `may_assume` entries taken verbatim at `α : Type`: `h6_rep_path`, `h5_ident`,
`cfg_split`, `tree_rec`, `h3`.

heat.md §2: "For `F(H_v)=F(1)+(H_v−1)U_v(H_v)`, centered in the law of `H_v`, the main test for
child `i` is `(H_i−1)U_i(H_i)` centered by subtracting its expectation in this child, where
`U_i(H_i)=−p_vL_iU_v(H_v)` … For the initial test `p_o^*−p_o`, `U_o=−q_o`. By (H7) the remaining
product-centered test is `F(1)/H_v+Σ_iE_i[(H_i−1)U_i(H_i)]` … Apply (H6) directly to these
remainders"; "Put `B_v=∏_{ai∈[o,v]}w_{ai}` at the assignment … `A_v^{(s)}(‖U_v‖_∞+Lip U_v)≤CB_v`.
(H8)"; "The final main tests at `h_0` …". C-3 §2: "Hence exactly
`a_s=Σ_{t<l−h₀}A^{(s)}_tρ_t(s)+A^{(s)}_{l−h₀}ρ'(s)`, `A^{(s)}_t=∏_{t'<t}H^{(s)}_{v_{t'}}`"; C-3
§3, proof of Lemma B: "Apply (*) to `ρ_t` and `ρ′`. The remainder `R_t` has partial Lipschitz
constants at most `Ce_t(‖U_t‖_∞+Lip U_t)` … (H8) gives `A^{(s)}_t(‖U_t‖+Lip U_t)≤C_8B_t`."

Here `h₀ = 2`; the final tests at depth `l − 2` are represented through form (i) and the (H5)
transfer, like the remainders. -/
theorem h2u_unroll_proof
    (H_h6_rep_path : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v ∈ S →
          v.length ≤ l → ∀ Λ : ℝ, 0 ≤ Λ →
          (∀ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ Λ * |x - y|) →
            hcE (subtree S v) lam (fun J => F (Hrat S lam l (lev l J) v)) = 0 →
            ∃ a : List α → Finset (List α) → ℝ,
              (∀ β ⊆ level (subtree S v) l, F (Hrat S lam l β v) =
                ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
                  condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β) ∧
              (∀ β ⊆ level (subtree S v) l, ∀ s ∈ level (subtree S v) l,
                |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ico v.length l, piF S lam l (s.take t))) ∧
          (v.length < l → ∀ G : Finset (List α) → ℝ,
            (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
              β' ⊆ level ((subtree S v).erase v) l →
              (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
              |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
            hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
            ∃ a : List α → Finset (List α) → ℝ,
              (∀ β ⊆ level ((subtree S v).erase v) l, G β =
                ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
                  condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
              (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
                |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t))))
    (H_h5_ident : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ) (s : List α)
      (hs : s ∈ level S l) (A g : Finset (List α) → ℝ),
      hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
        (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
          (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))))
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_h3 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
      (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (β : Finset (List α)) (hβ : β ⊆ level S l)
      (v : List α) (hv : v ∈ S) (hvl : v.length < l),
      Hrat S lam l β v =
        1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ (h₀ : ℕ) (C : ℝ), 2 ≤ h₀ ∧ 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C *
            ∑ t ∈ range (l - h₀ + 1), pathW (secW S lam l β) (s.take t) *
              (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
                ∏ t' ∈ Ioo t l, piF S lam l (s.take t')) := by
  obtain ⟨C₆, hC₆, H6⟩ := H_h6_rep_path hd hlo
  refine ⟨2, Cf d lamLo C₆, le_rfl, by linarith [(Cf_ge hd hlo hC₆).1], ?_⟩
  intro α _ _ S lam hT l
  exact main hd hlo hC₆ hT (fun S lam h v => H_tree_rec S lam h v)
    (fun S lam v F => H_cfg_split S lam v F)
    (fun S lam hlam l β hβ v hv hvl => H_h3 S lam hlam l β hβ v hv hvl)
    (fun S lam hlam l s hs A g => H_h5_ident S lam hlam l s hs A g)
    (H6 α S lam hT) l

/-- The workflow-standard alias (§11.2 naming) of `h2u_unroll_proof`. -/
alias N.h2u_unroll := h2u_unroll_proof

end CritFPTAS.SCHeat
