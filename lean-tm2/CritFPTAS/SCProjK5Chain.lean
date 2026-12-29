import CritFPTAS.SCAngSSM
-- PROMOTED (SC-PROJECTION, obligation scproj, 2026-12-23): verbatim copy of the probe module
-- `ProbeK5Chain.lean` (sha256 b3af222b107b4466df6b790fc37963a2be32cfdd1d876605df45bef2e473afa9), namespace changed to `CritFPTAS.SC.Proj.K5` (K5-VERDICT §8 item 2,
-- LAYOUT-VERDICT §6.1; REUSE FIRST). Proof bodies unchanged.

/-!
# Probe K5, part (b): the scalar chain core of (K5) (Lemma C of K5-derivation-A)

Probe module (outside the root `CritFPTAS.lean`; not part of the delivered main line).

Source (read-only): `proof/projection.md:76-80`, the justification of (K5):
"Each derivative of the `L`-level forward update at neutrality has modulus `d^{-L}`, so the change of
the forward probability is bounded the same way on the small real input interval."
Both independent derivations (K5-derivation-A §4 "Lemma C", K5-derivation-B §2.3) found that this
sentence is literally false at fixed `b` (see `ProbeK5Sharp`) but true with an `α`-slack once `b` is
chosen after `α`. This module proves the slack version **unconditionally**:

* `step_le_env`, `step_bound`: one route step. Write the forward update at a route vertex as
  `v ↦ λ_c P (1-v)/(1 + λ_c P (1-v))` with the side product `P`; its exact divided difference is
  `P/((1+P(1-v))(1+P(1-v')))`, which is `≤ stepEnv d r` when all inputs are within `r` of `1/d`, and
  `stepEnv d r → 1/d` as `r → 0`.
* `chain_contract`: along a route of `l` steps with shared sides,
  `|v₀ - v̂₀| ≤ θ^l |v_l - v̂_l|` whenever all inputs are within `r` of `1/d` and `stepEnv d r ≤ θ`.
* `k5_chain_eta`, `k5_chain_alpha`: with the critical sandwich `I_b` (CRIT-SSM-GEN, reused from
  `SCAngSSM`), for every `θ > 1/d` (resp. every `α < 1`) there is `b₀` such that every route whose
  sides and bottom values lie in `I_b`, `b ≥ b₀`, satisfies `|v₀ - v̂₀| ≤ θ^l |v_l - v̂_l|`
  (resp. `≤ d^{-α l} |v_l - v̂_l|`). `b₀` depends on `d` and `α` only (not on `l`).
* `k5_tree_chain`, `k5_tree_chain_hat`: the same on critical occupancy trees (`IsCritOccTree`):
  sides and the bottom route vertex with `b` complete levels below them. With the (K4) hat
  `t̂_a = 1/d` this is `|t_x - t̂_x| ≤ (C/√b) d^{-α l}` (K5-derivation-A (C)).

What is **not** here (remains informal): the block transfer bound `|Q_a| ≤ d^{-α l}` (Lemma T,
from (K1)/(K2)); the identity (K4) itself; the layout (regular blocks, last pieces, promotions).

Reused: `SCAng.fwdV`, `SCAng.sandI`, `SCAng.IsCritOccTree`, `SCAng.sand_mem`, `SCAng.sand_fixed`,
`SCAng.sand_nested`, `SCAng.sand_width`, `SCAng.fwdV_mem_uIcc`, `SCAng.iter_mem`, `lamc_pos`,
`qd_pos`, `lamc_mul_qd_pow` (main line).
-/

noncomputable section

open Finset Real

namespace CritFPTAS.SC.Proj.K5

open CritFPTAS CritFPTAS.SCAng

variable {d : ℕ}

/-- The side weight `λ_c ∏_{i ≠ j} (1 - s_i)` at a route vertex whose route child is slot `j`. -/
def sideW (d : ℕ) (s : Fin d → ℝ) (j : Fin d) : ℝ := lamc d * ∏ i ∈ univ.erase j, (1 - s i)

/-- One route step `φ_P(v) = P(1-v)/(1+P(1-v))`. -/
def stepF (P v : ℝ) : ℝ := P * (1 - v) / (1 + P * (1 - v))

lemma prod_update_erase (s : Fin d → ℝ) (j : Fin d) (v : ℝ) :
    ∏ i, (1 - Function.update s j v i) = (1 - v) * ∏ i ∈ univ.erase j, (1 - s i) := by
  rw [← Finset.mul_prod_erase univ (fun i => 1 - Function.update s j v i) (mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- The forward update with route input `v` in slot `j` is the route step at the side weight. -/
lemma fwdV_update (s : Fin d → ℝ) (j : Fin d) (v : ℝ) :
    fwdV (lamc d) (Function.update s j v) = stepF (sideW d s j) v := by
  unfold fwdV stepF sideW
  rw [prod_update_erase]
  ring

/-- Exact divided difference of one route step. -/
lemma stepF_sub {P v v' : ℝ} (h1 : 0 < 1 + P * (1 - v)) (h2 : 0 < 1 + P * (1 - v')) :
    stepF P v - stepF P v' = P * (v' - v) / ((1 + P * (1 - v)) * (1 + P * (1 - v'))) := by
  unfold stepF
  rw [div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  ring

/-- Envelope of the per-step divided difference when all inputs are within `r` of `1/d`:
`λ_c (q+r)^{d-1} / (1 + λ_c (q-r)^d)²`, `q = (d-1)/d`. -/
def stepEnv (d : ℕ) (r : ℝ) : ℝ :=
  lamc d * (qd d + r) ^ (d - 1) / (1 + lamc d * (qd d - r) ^ d) ^ 2

lemma one_sub_inv_d (hd : 2 ≤ d) : (1 : ℝ) - 1 / d = qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  unfold qd; field_simp

/-- At `r = 0` the envelope is exactly `1/d` (criticality: `∂f/∂t_j = -1/d` at neutrality). -/
lemma stepEnv_zero (hd : 2 ≤ d) : stepEnv d 0 = 1 / d := by
  unfold stepEnv
  simp only [add_zero, sub_zero]
  have hkey := lamc_mul_qd_pow hd
  have hq := qd_pos hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hpow : qd d ^ d = qd d ^ (d - 1) * qd d := by
    rw [← pow_succ]; congr 1; omega
  have h1 : lamc d * qd d ^ (d - 1) = 1 / ((d : ℝ) - 1) / qd d := by
    rw [← hkey, hpow]; field_simp
  rw [h1, hkey]
  unfold qd
  have h2 : 1 + 1 / ((d : ℝ) - 1) = d / ((d : ℝ) - 1) := by field_simp; ring
  have h3 : 1 / ((d : ℝ) - 1) / (((d : ℝ) - 1) / d) = d / ((d : ℝ) - 1) ^ 2 := by field_simp
  rw [h2, h3, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hd1)]
  rw [pow_two, div_mul_eq_div_div, div_self hd0]

lemma stepEnv_contAt (hd : 2 ≤ d) : ContinuousAt (stepEnv d) 0 := by
  have hq := qd_pos hd
  have hl := lamc_pos hd
  unfold stepEnv
  have hn : ContinuousAt (fun r : ℝ => lamc d * (qd d + r) ^ (d - 1)) 0 := by fun_prop
  have hm : ContinuousAt (fun r : ℝ => (1 + lamc d * (qd d - r) ^ d) ^ 2) 0 := by fun_prop
  refine hn.div hm ?_
  simp only [sub_zero]
  positivity

/-- **One route step.** If the sides (slots `i ≠ j`) and both route inputs are within `r ≤ q` of
`1/d`, the forward update changes by at most `stepEnv d r` times the change of the route input. -/
lemma step_le_env (hd : 2 ≤ d) {r : ℝ} (_hr0 : 0 ≤ r) (hrq : r ≤ qd d) (s : Fin d → ℝ) (j : Fin d)
    {v v' : ℝ} (hs : ∀ i, i ≠ j → |s i - 1 / d| ≤ r) (hv : |v - 1 / d| ≤ r)
    (hv' : |v' - 1 / d| ≤ r) :
    |stepF (sideW d s j) v - stepF (sideW d s j) v'| ≤ stepEnv d r * |v - v'| := by
  have hq := one_sub_inv_d hd
  have hl := lamc_pos hd
  have hqr : 0 ≤ qd d - r := by linarith
  have hcard : (univ.erase j).card = d - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hsi : ∀ i ∈ univ.erase j, qd d - r ≤ 1 - s i ∧ 1 - s i ≤ qd d + r := by
    intro i hi
    have := hs i (ne_of_mem_erase hi)
    rw [abs_le] at this
    constructor <;> linarith
  set P := sideW d s j with hPdef
  have hPlo : lamc d * (qd d - r) ^ (d - 1) ≤ P := by
    have : (qd d - r) ^ (d - 1) ≤ ∏ i ∈ univ.erase j, (1 - s i) := by
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => hqr) (fun i hi => (hsi i hi).1)
    exact mul_le_mul_of_nonneg_left this hl.le
  have hPhi : P ≤ lamc d * (qd d + r) ^ (d - 1) := by
    have : ∏ i ∈ univ.erase j, (1 - s i) ≤ (qd d + r) ^ (d - 1) := by
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun i hi => le_trans hqr (hsi i hi).1) (fun i hi => (hsi i hi).2)
    exact mul_le_mul_of_nonneg_left this hl.le
  have hPmin0 : 0 ≤ lamc d * (qd d - r) ^ (d - 1) := mul_nonneg hl.le (pow_nonneg hqr _)
  have hP0 : 0 ≤ P := le_trans hPmin0 hPlo
  have h1v : qd d - r ≤ 1 - v := by rw [abs_le] at hv; linarith
  have h1v' : qd d - r ≤ 1 - v' := by rw [abs_le] at hv'; linarith
  set E := 1 + lamc d * (qd d - r) ^ d with hE
  have hE0 : 0 < E := by have := pow_nonneg hqr d; positivity
  have hpw : lamc d * (qd d - r) ^ d = lamc d * (qd d - r) ^ (d - 1) * (qd d - r) := by
    rw [mul_assoc, ← pow_succ]; congr 2; omega
  have hD1 : E ≤ 1 + P * (1 - v) := by
    have := mul_le_mul hPlo h1v hqr hP0
    rw [hE, hpw]; linarith
  have hD2 : E ≤ 1 + P * (1 - v') := by
    have := mul_le_mul hPlo h1v' hqr hP0
    rw [hE, hpw]; linarith
  have hD1p : 0 < 1 + P * (1 - v) := lt_of_lt_of_le hE0 hD1
  have hD2p : 0 < 1 + P * (1 - v') := lt_of_lt_of_le hE0 hD2
  rw [stepF_sub hD1p hD2p, abs_div, abs_mul, abs_of_nonneg hP0, abs_of_pos (mul_pos hD1p hD2p),
    abs_sub_comm v' v]
  unfold stepEnv
  rw [← hE, div_mul_eq_mul_div]
  apply div_le_div₀ (mul_nonneg (le_trans hP0 hPhi) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hPhi (abs_nonneg _)) (by positivity)
  rw [pow_two]
  exact mul_le_mul hD1 hD2 hE0.le hD1p.le

/-- For every per-step rate `θ > 1/d` there is a radius `r > 0` with `stepEnv d r ≤ θ`. -/
theorem step_bound (hd : 2 ≤ d) {θ : ℝ} (hθ : 1 / d < θ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ qd d ∧ stepEnv d r ≤ θ := by
  have hc := stepEnv_contAt hd
  have h0 : stepEnv d 0 < θ := by rw [stepEnv_zero hd]; exact hθ
  have hev : ∀ᶠ x in nhds (0 : ℝ), stepEnv d x < θ := Filter.Tendsto.eventually_lt_const h0 hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hq := qd_pos hd
  refine ⟨min (ε / 2) (qd d), lt_min (by linarith) hq, min_le_right _ _, ?_⟩
  apply le_of_lt
  apply hball
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) hq)]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- **Chain contraction** (K5-derivation-A Lemma C, exact telescoping): along a route of `l` steps
whose two value sequences `v, v'` share the side vectors `S k` (route slot `J k`), if every side and
every route input `v k, v' k` (`1 ≤ k ≤ l`) is within `r` of `1/d` and `stepEnv d r ≤ θ`, then
`|v 0 - v' 0| ≤ θ^l |v l - v' l|`. -/
theorem chain_contract (hd : 2 ≤ d) {θ r : ℝ} (hθ : 0 ≤ θ) (hr0 : 0 ≤ r) (hrq : r ≤ qd d)
    (henv : stepEnv d r ≤ θ) :
    ∀ (l : ℕ) (v v' : ℕ → ℝ) (S : ℕ → Fin d → ℝ) (J : ℕ → Fin d),
      (∀ k, k < l → v k = fwdV (lamc d) (Function.update (S k) (J k) (v (k + 1)))) →
      (∀ k, k < l → v' k = fwdV (lamc d) (Function.update (S k) (J k) (v' (k + 1)))) →
      (∀ k, k < l → ∀ i, i ≠ J k → |S k i - 1 / d| ≤ r) →
      (∀ k, 1 ≤ k → k ≤ l → |v k - 1 / d| ≤ r ∧ |v' k - 1 / d| ≤ r) →
      |v 0 - v' 0| ≤ θ ^ l * |v l - v' l| := by
  intro l
  induction l with
  | zero => intro v v' S J _ _ _ _; simp
  | succ l ih =>
    intro v v' S J hv hv' hS hin
    have h1 := ih (fun k => v (k + 1)) (fun k => v' (k + 1)) (fun k => S (k + 1))
      (fun k => J (k + 1)) (fun k hk => hv (k + 1) (by omega))
      (fun k hk => hv' (k + 1) (by omega)) (fun k hk => hS (k + 1) (by omega))
      (fun k hk1 hkl => hin (k + 1) (by omega) (by omega))
    have hstep : |v 0 - v' 0| ≤ θ * |v 1 - v' 1| := by
      rw [hv 0 (by omega), hv' 0 (by omega), fwdV_update, fwdV_update]
      obtain ⟨a, b⟩ := hin 1 le_rfl (by omega)
      exact le_trans (step_le_env hd hr0 hrq (S 0) (J 0) (hS 0 (by omega)) a b)
        (mul_le_mul_of_nonneg_right henv (abs_nonneg _))
    calc |v 0 - v' 0| ≤ θ * |v 1 - v' 1| := hstep
      _ ≤ θ * (θ ^ l * |v (l + 1) - v' (l + 1)|) := mul_le_mul_of_nonneg_left h1 hθ
      _ = θ ^ (l + 1) * |v (l + 1) - v' (l + 1)| := by ring

/-! ### The critical sandwich `I_b` -/

/-- Diameter of `I_h`. -/
lemma sand_diam {h : ℕ} {a b : ℝ} (ha : a ∈ sandI d h) (hb : b ∈ sandI d h) :
    |a - b| ≤ |(fwd d)^[h] 0 - (fwd d)^[h - 1] 0| := by
  have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hb ha)
  rwa [abs_sub_comm ((fwd d)^[h - 1] 0)] at this

/-- Every point of `I_b` is within `C/√b` of `1/d` (from `sand_width`, `sand_fixed`). -/
theorem sandI_near (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 1 ≤ b → ∀ x ∈ sandI d b, |x - 1 / d| ≤ C / Real.sqrt b := by
  obtain ⟨C, hC, hw⟩ := sand_width hd
  exact ⟨C, hC, fun b hb x hx => le_trans (sand_diam hx (sand_fixed hd hb)) (hw b hb)⟩

/-- `I_b` is invariant under the forward update: if every child value lies in `I_b` (`b ≥ 1`), so
does the parent (it lies in `I_{b+1} ⊆ I_b`). -/
lemma fwdV_sand (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b) (q : Fin d → ℝ) (hq : ∀ i, q i ∈ sandI d b) :
    fwdV (lamc d) q ∈ sandI d b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hq' : ∀ i, q i ∈ Set.uIcc ((fwd d)^[k + 1] 0) ((fwd d)^[k] 0) := fun i => by
    have := hq i; rwa [sandI_succ] at this
  have := fwdV_mem_uIcc hd (iter_mem hd (k + 1)) (iter_mem hd k) hq'
  rw [iter_succ' (k + 1), iter_succ' k] at this
  apply sand_nested hd (by omega : 1 ≤ k + 1)
  rw [sandI_succ]
  exact this

/-- Route values stay in `I_b`: if the sides and the bottom value lie in `I_b`, so does every route
value `v k`, `k ≤ l`. -/
lemma route_mem (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b) (l : ℕ) (v : ℕ → ℝ) (S : ℕ → Fin d → ℝ)
    (J : ℕ → Fin d)
    (hv : ∀ k, k < l → v k = fwdV (lamc d) (Function.update (S k) (J k) (v (k + 1))))
    (hS : ∀ k, k < l → ∀ i, i ≠ J k → S k i ∈ sandI d b) (hl : v l ∈ sandI d b) :
    ∀ k, k ≤ l → v k ∈ sandI d b := by
  have key : ∀ m k, k + m = l → v k ∈ sandI d b := by
    intro m
    induction m with
    | zero => intro k hk; rw [show k = l by omega]; exact hl
    | succ m ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      rw [hv k (by omega)]
      apply fwdV_sand hd hb
      intro i
      by_cases hi : i = J k
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hS k (by omega) i hi
  intro k hk
  exact key (l - k) k (by omega)

/-- `b₀` with `C/√b ≤ r` for all `b ≥ b₀`. -/
lemma exists_b0 {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → C / Real.sqrt b ≤ r := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((C / r) ^ 2)
  refine ⟨n + 1, by omega, fun b hb => ?_⟩
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hbpos
  have h1 : (C / r) ^ 2 < b := by
    have : ((n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
    push_cast at this; linarith
  have h2 : C / r < Real.sqrt b := by
    rw [← Real.sqrt_sq (div_nonneg hC hr.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rw [div_lt_iff₀ hr] at h2
  rw [div_le_iff₀ hs]
  linarith

/-- **(K5) chain core, rate form.** For every per-step rate `θ > 1/d` there is `b₀` (depending on
`d, θ` only) such that for every `b ≥ b₀`, every route length `l`, and all value sequences on a route
with shared sides in `I_b` and bottom values in `I_b`,
`|v 0 - v' 0| ≤ θ^l |v l - v' l|`. -/
theorem k5_chain_eta (hd : 2 ≤ d) {θ : ℝ} (hθ : 1 / d < θ) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      ∀ (l : ℕ) (v v' : ℕ → ℝ) (S : ℕ → Fin d → ℝ) (J : ℕ → Fin d),
      (∀ k, k < l → v k = fwdV (lamc d) (Function.update (S k) (J k) (v (k + 1)))) →
      (∀ k, k < l → v' k = fwdV (lamc d) (Function.update (S k) (J k) (v' (k + 1)))) →
      (∀ k, k < l → ∀ i, i ≠ J k → S k i ∈ sandI d b) →
      v l ∈ sandI d b → v' l ∈ sandI d b →
      |v 0 - v' 0| ≤ θ ^ l * |v l - v' l| := by
  obtain ⟨r, hr0, hrq, henv⟩ := step_bound hd hθ
  obtain ⟨C, hC, hnear⟩ := sandI_near hd
  obtain ⟨b₀, hb₀, hb⟩ := exists_b0 hC hr0
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ.le
  refine ⟨b₀, hb₀, fun b hbb l v v' S J hv hv' hS hvl hvl' => ?_⟩
  have hb1 : 1 ≤ b := le_trans hb₀ hbb
  have hrad : ∀ x ∈ sandI d b, |x - 1 / d| ≤ r := fun x hx =>
    le_trans (hnear b hb1 x hx) (hb b hbb)
  have hm := route_mem hd hb1 l v S J hv hS hvl
  have hm' := route_mem hd hb1 l v' S J hv' hS hvl'
  exact chain_contract hd hθ0 hr0.le hrq henv l v v' S J hv hv'
    (fun k hk i hi => hrad _ (hS k hk i hi))
    (fun k _ hkl => ⟨hrad _ (hm k hkl), hrad _ (hm' k hkl)⟩)

/-- `1/d < d^{-α}` for `α < 1`. -/
lemma inv_lt_rpow_neg (hd : 2 ≤ d) {α : ℝ} (hα : α < 1) : 1 / (d : ℝ) < (d : ℝ) ^ (-α) := by
  have hd1 : (1 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  rw [one_div, ← rpow_neg_one]
  exact (rpow_lt_rpow_left_iff hd1).2 (by linarith)

lemma rpow_neg_pow (hd : 2 ≤ d) (α : ℝ) (l : ℕ) :
    ((d : ℝ) ^ (-α)) ^ l = (d : ℝ) ^ (-(α * l)) := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  rw [← rpow_natCast, ← rpow_mul hd0, neg_mul]

/-- **(K5) chain core, exponent form** (K5-derivation-A (C), K5-derivation-B Lemma C): for every
`α < 1` there is `b₀ = b₀(d, α)` such that, for all `b ≥ b₀` and all route lengths `l`,
`|v 0 - v' 0| ≤ d^{-α l} |v l - v' l|` for routes with shared sides and bottom values in `I_b`. -/
theorem k5_chain_alpha (hd : 2 ≤ d) {α : ℝ} (hα : α < 1) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      ∀ (l : ℕ) (v v' : ℕ → ℝ) (S : ℕ → Fin d → ℝ) (J : ℕ → Fin d),
      (∀ k, k < l → v k = fwdV (lamc d) (Function.update (S k) (J k) (v (k + 1)))) →
      (∀ k, k < l → v' k = fwdV (lamc d) (Function.update (S k) (J k) (v' (k + 1)))) →
      (∀ k, k < l → ∀ i, i ≠ J k → S k i ∈ sandI d b) →
      v l ∈ sandI d b → v' l ∈ sandI d b →
      |v 0 - v' 0| ≤ (d : ℝ) ^ (-(α * l)) * |v l - v' l| := by
  obtain ⟨b₀, hb₀, h⟩ := k5_chain_eta hd (inv_lt_rpow_neg hd hα)
  refine ⟨b₀, hb₀, fun b hb l v v' S J hv hv' hS hl hl' => ?_⟩
  have := h b hb l v v' S J hv hv' hS hl hl'
  rwa [rpow_neg_pow hd] at this

/-! ### Tree form -/

/-- The route vertex at depth `k` along the route slots `J 0, J 1, …`. -/
def node (J : ℕ → Fin d) (k : ℕ) : List (Fin d) := (List.range k).map J

lemma node_zero (J : ℕ → Fin d) : node J 0 = [] := rfl

lemma node_succ (J : ℕ → Fin d) (k : ℕ) : node J (k + 1) = node J k ++ [J k] := by
  simp [node, List.range_succ]

/-- **(K5) chain core on critical occupancy trees.** For every `α < 1` there is `b₀(d, α)` such that
for all `b ≥ b₀` and all route lengths `l`: let `q, q'` be occupancy functions on words satisfying
the critical forward recursion at the route vertices `node J k`, `k < l`, and agreeing at the side
children; let every side child of `q` and the bottom route vertex of `q` carry `b` complete critical
levels (`IsCritOccTree d b` of the subtree), and let `q'` at the bottom route vertex lie in `I_b`
(for instance the neutral value `1/d` of the (K4) hat). Then
`|q [] - q' []| ≤ d^{-α l} |q (node J l) - q' (node J l)|`. -/
theorem k5_tree_chain (hd : 2 ≤ d) {α : ℝ} (hα : α < 1) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      ∀ (l : ℕ) (J : ℕ → Fin d) (q q' : List (Fin d) → ℝ),
      (∀ k, k < l → q (node J k) = fwdV (lamc d) (fun i => q (node J k ++ [i]))) →
      (∀ k, k < l → q' (node J k) = fwdV (lamc d) (fun i => q' (node J k ++ [i]))) →
      (∀ k, k < l → ∀ i, i ≠ J k → IsCritOccTree d b (fun δ => q (node J k ++ [i] ++ δ))) →
      (∀ k, k < l → ∀ i, i ≠ J k → q (node J k ++ [i]) = q' (node J k ++ [i])) →
      IsCritOccTree d b (fun δ => q (node J l ++ δ)) →
      q' (node J l) ∈ sandI d b →
      |q [] - q' []| ≤ (d : ℝ) ^ (-(α * l)) * |q (node J l) - q' (node J l)| := by
  obtain ⟨b₀, hb₀, h⟩ := k5_chain_alpha hd hα
  refine ⟨b₀, hb₀, fun b hb l J q q' hq hq' hside hagree hbot hbot' => ?_⟩
  have hb1 : 1 ≤ b := le_trans hb₀ hb
  set S : ℕ → Fin d → ℝ := fun k i => q (node J k ++ [i]) with hSdef
  have hupd : ∀ k, Function.update (S k) (J k) (q (node J (k + 1))) = fun i => q (node J k ++ [i]) := by
    intro k
    funext i
    by_cases hi : i = J k
    · subst hi; rw [Function.update_self, node_succ]
    · rw [Function.update_of_ne hi]
  have hupd' : ∀ k, k < l →
      Function.update (S k) (J k) (q' (node J (k + 1))) = fun i => q' (node J k ++ [i]) := by
    intro k hk
    funext i
    by_cases hi : i = J k
    · subst hi; rw [Function.update_self, node_succ]
    · rw [Function.update_of_ne hi]; exact hagree k hk i hi
  have key := h b hb l (fun k => q (node J k)) (fun k => q' (node J k)) S J
    (fun k hk => by
      show q (node J k) = fwdV (lamc d) (Function.update (S k) (J k) (q (node J (k + 1))))
      rw [hupd k]; exact hq k hk)
    (fun k hk => by
      show q' (node J k) = fwdV (lamc d) (Function.update (S k) (J k) (q' (node J (k + 1))))
      rw [hupd' k hk]; exact hq' k hk)
    (fun k hk i hi => by
      have := sand_mem hd hb1 (hside k hk i hi)
      simpa using this)
    (by have := sand_mem hd hb1 hbot; simpa using this)
    hbot'
  simpa [node_zero] using key

/-- **(K5) chain term with the (K4) hat** (K5-derivation-A (C)): with `t̂_a = 1/d` at the bottom route
vertex, `|t_x - t̂_x| ≤ (C/√b) d^{-α l}`, where `C = C(d)` is the sandwich width constant. -/
theorem k5_tree_chain_hat (hd : 2 ≤ d) {α : ℝ} (hα : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      ∀ (l : ℕ) (J : ℕ → Fin d) (q q' : List (Fin d) → ℝ),
      (∀ k, k < l → q (node J k) = fwdV (lamc d) (fun i => q (node J k ++ [i]))) →
      (∀ k, k < l → q' (node J k) = fwdV (lamc d) (fun i => q' (node J k ++ [i]))) →
      (∀ k, k < l → ∀ i, i ≠ J k → IsCritOccTree d b (fun δ => q (node J k ++ [i] ++ δ))) →
      (∀ k, k < l → ∀ i, i ≠ J k → q (node J k ++ [i]) = q' (node J k ++ [i])) →
      IsCritOccTree d b (fun δ => q (node J l ++ δ)) →
      q' (node J l) = 1 / d →
      |q [] - q' []| ≤ C / Real.sqrt b * (d : ℝ) ^ (-(α * l)) := by
  obtain ⟨C, hC, hnear⟩ := sandI_near hd
  obtain ⟨b₀, hb₀, h⟩ := k5_tree_chain hd hα
  refine ⟨C, hC, b₀, hb₀, fun b hb l J q q' hq hq' hside hagree hbot hhat => ?_⟩
  have hb1 : 1 ≤ b := le_trans hb₀ hb
  have hfix : q' (node J l) ∈ sandI d b := by rw [hhat]; exact sand_fixed hd hb1
  have key := h b hb l J q q' hq hq' hside hagree hbot hfix
  have hbot_mem : q (node J l) ∈ sandI d b := by
    have := sand_mem hd hb1 hbot; simpa using this
  have hdist : |q (node J l) - q' (node J l)| ≤ C / Real.sqrt b := by
    rw [hhat]; exact hnear b hb1 _ hbot_mem
  have hpos : 0 ≤ (d : ℝ) ^ (-(α * l)) := by positivity
  calc |q [] - q' []| ≤ (d : ℝ) ^ (-(α * l)) * |q (node J l) - q' (node J l)| := key
    _ ≤ (d : ℝ) ^ (-(α * l)) * (C / Real.sqrt b) := mul_le_mul_of_nonneg_left hdist hpos
    _ = C / Real.sqrt b * (d : ℝ) ^ (-(α * l)) := by ring

end CritFPTAS.SC.Proj.K5
