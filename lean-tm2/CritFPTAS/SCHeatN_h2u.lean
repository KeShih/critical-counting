import CritFPTAS.SCHeatH2uLib
import CritFPTAS.SCHeatN_h6_rep
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-HEAT node `h2u` — proof file (round 2: the summation)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §12.h2u (round 1), §14
(round-2 plan) and §15.h2u (this round). The 31 proved building blocks of round 1 are in the
sorry-free library `SCHeatH2uLib.lean`. This file proves the frozen statement
`CritFPTAS.SCHeat.h2u` of `SCHeatNodes.lean:214` (v2, sha256 `d5698b02…4ecc`), restated verbatim as
the conclusion of `CritFPTAS.SCHeat.h2u_proof` (alias `CritFPTAS.SCHeat.N.h2u`), from six of its
round-2 `may_assume` entries, taken as explicit hypotheses copied verbatim from the frozen
statements (implicit `{d}`/`{lamLo}`/`{pbar}` become `∀ {d : ℕ}, 2 ≤ d → …`; `tree_rec` at
`α : Type`, the universe of `h2u`), in `may_assume` order:
* `H_h2u_unroll` = frozen `h2u_unroll` (`SCHeatNodes2.lean:142`, v3),
* `H_h4b_sharp` = frozen `h4b_sharp` (`SCHeatNodes2.lean:48`, v3),
* `H_path_lb` = frozen `path_lb` (`SCHeatNodes2.lean:114`, v3),
* `H_piF_theta` = frozen `piF_theta` (`SCHeatNodes2.lean:100`, v3),
* `H_c5_alpha` = frozen `c5_alpha` (`SCHeatNodes.lean:441`, v2),
* `H_tree_rec` = frozen `tree_rec` (`SCHeatNodes.lean:86`, v2).
The remaining `may_assume` entries (`c5_msg`, `h4a`, `h3`, `cfg_split`, `h5_ident`, `reroot`) are
not used. The file imports only sorry-free modules (`SCHeatH2uLib`, the round-1 node file
`SCHeatN_h6_rep` for its message bounds); it does not import `SCHeatNodes`, `SCHeatNodes2`,
`SCRPNodes` or `SCHeat`. Sorry-free; no new axioms.

## Proof (heat §2, C-3 Lemma B and Corollary R's summation; design log §14.3 item 6)

`h2u_unroll` gives one coefficient family `a` with the (H2) identity and the per-depth bound
`|a_s| ≤ C₁ Σ_{t ≤ l−h₀} B_t(s) e_t(s) Π_t(s)`, `B_t = pathW (secW β) (s|_t)` (main product),
`e_t = heatE(s|_t)` or `1` (remainder rate), `Π_t = ∏_{t<t'<l} piF(s|_{t'})` (§1 path product).
* **Rates.** `heatE(v) ≤ C_e e^{C_e√h} d^{−h/2}` from `h4b_sharp` at `v` and its children
  (`E|X| ≤ √(EX²)` is built into `heatE`; a deleted site has `heatV = 0`), hence
  `e_t ≤ C_e ε_{l−t}` with `ε = epsH` (`eFac_le`).
* **Lemma B** (C-3 Lemma A(a)): every secant weight on a row strictly above the level satisfies
  `w ≤ d⁻¹e^{Kθ^B}` (`h2u_secW_le_exp` at a free row, `tanh²(angY p) = p` since `p ≤ p̄ < 1`,
  `tree_rec` for the parent; a deleted row has `θ^B ≥ 1/d` and `w ≤ 1`), so
  `B_t ≤ d^{−t}e^{KΣθ^B}` (`SCRP.rp_sup`); `piF_theta` gives `Π_t ≤ d^{−(l−t−1)}e^{KΣθ^∞}`.
* **`ℓ^b` clause.** A weighted power mean over the depths (`SCHeat.rpow_wsum_le`, weights
  `(1−x)x^{l−t}`, `x = d^{−1/2}`) replaces Minkowski. The level sum at depth `t` is regrouped by
  `v = s|_t` (fibre `level (subtree S v) l`) and bounded by `path_lb` at `v`; the level sum of the
  main products is `≤ (d+1)d^{(1−b)(t−1)}` (`SCRP.levelMass_le` after masking the deleted rows:
  the edge into a deleted site has secant weight `0`; the noninitial rows by `h2u_secW_c5` with
  `c5_alpha`, the root row by `card α ≤ d+1`). The exponents of `d` cancel exactly, and
  `Σ_h e^{c√h}x^h < ∞` (`SCRP.rp_eps`).

Reused (exact names): `SCHeat.h2u_secW_c5`, `h2u_secW_le_exp`, `h2u_secW_nonneg`,
`h2u_continuous_integrand`, `h2u_secW_eq_secWt` (`SCHeatH2uLib`); `SCHeat.rpow_wsum_le`,
`sum_level_le`, `thetaB_nonneg`, `thetaInf_nonneg` (`SCHeatDefs`); `SCRP.levelMass_le`, `rp_sup`,
`rp_eps`; `SCAng.pathW_rpow`, `pathW_nonneg`, `pathW_cons`; `SCHeat.H6R.occMsg_nonneg`,
`occMsg_le_one`, `occMsg_notMem`, `postMsg_nonneg`, `one_sub_occ_ge`, `Hrat_nonneg`, `Hrat_notMem`,
`cfg_sub`, `lev_le_level`, `subtree_sub` (`SCHeatN_h6_rep`); `piF_nonneg`/`prod_piF_le` of the
planner's `scratch/scheat/plan2/Consistency.lean` (re-proved here verbatim, as `H2US.piF_nonneg`,
`H2US.prod_piF_le`); `CritFPTAS.lamc_pos`; Mathlib `Real.tanh_artanh`, `Real.artanh_nonneg`,
`Real.abs_tanh_lt_one`, `Finset.sum_fiberwise_of_maps_to`, `Finset.sum_range_reflect`,
`geom_sum_lt`, `Real.rpow_*`, `Real.exp_mul`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

universe u

namespace CritFPTAS.SCHeat.H2US

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat
  CritFPTAS.SCHeat.H6R

/-! ### Part 1. Angles and message bounds -/

section Msg

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma angY_nonneg (p : ℝ) : 0 ≤ angY p := Real.artanh_nonneg (Real.sqrt_nonneg p)

@[simp] lemma angY_zero : angY 0 = 0 := by simp [angY]

lemma tanh_angY_sq {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : Real.tanh (angY p) ^ 2 = p := by
  have hs : Real.sqrt p < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using h1)
  unfold angY
  rw [Real.tanh_artanh ⟨by linarith [Real.sqrt_nonneg p], hs⟩, Real.sq_sqrt h0]

lemma truncPin_sub (S : Finset (List α)) (l : ℕ) (β : Finset (List α)) : truncPin S l β ⊆ S :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma pbar_lt_one {d : ℕ} (hd : 2 ≤ d) : 1 - 1 / (1 + lamc d) < 1 := by
  have := lamc_pos hd
  have : 0 < 1 / (1 + lamc d) := by positivity
  linarith

lemma pbar_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ 1 - 1 / (1 + lamc d) := by
  have := lamc_pos hd
  have : 1 / (1 + lamc d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-- The uniform occupancy bound `p ≤ p̄ = 1 − 1/(1+λ_c)` (from `1 − p_u ≥ 1/(1+λ_u)`). -/
lemma occMsg_le_pbar {d : ℕ} (hd : 2 ≤ d) {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) (u : List α) :
    occMsg S lam u ≤ 1 - 1 / (1 + lamc d) := by
  by_cases hu : u ∈ S
  · have h1 := one_sub_occ_ge hlam hu
    have h2 : 1 / (1 + lamc d) ≤ 1 / (1 + lam u) :=
      one_div_le_one_div_of_le (by linarith [hlam u hu]) (by linarith [hhi u hu])
    linarith
  · rw [occMsg_notMem hu]
    exact pbar_nonneg hd

lemma postMsg_eq_of_lt {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} {β : Finset (List α)}
    {u : List α} (hu : u.length < l) : postMsg S lam l β u = occMsg (truncPin S l β) lam u := by
  unfold postMsg; rw [if_neg hu.ne]

lemma postMsg_le_pbar {d : ℕ} (hd : 2 ≤ d) {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) {l : ℕ} (β : Finset (List α))
    {u : List α} (hu : u.length < l) :
    postMsg S lam l β u ≤ 1 - 1 / (1 + lamc d) := by
  rw [postMsg_eq_of_lt hu]
  exact occMsg_le_pbar hd (fun x hx => hlam x (truncPin_sub S l β hx))
    (fun x hx => hhi x (truncPin_sub S l β hx)) u

lemma postMsg_notMem {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} (β : Finset (List α))
    {u : List α} (hu : u.length < l) (huS : u ∉ S) : postMsg S lam l β u = 0 := by
  rw [postMsg_eq_of_lt hu]
  exact occMsg_notMem (fun h => huS (truncPin_sub S l β h))

lemma tanh_angY_occ {d : ℕ} (hd : 2 ≤ d) {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) (u : List α) :
    Real.tanh (angY (occMsg S lam u)) ^ 2 = occMsg S lam u :=
  tanh_angY_sq (occMsg_nonneg hlam u)
    (lt_of_le_of_lt (occMsg_le_pbar hd hlam hhi u) (pbar_lt_one hd))

lemma tanh_angY_post {d : ℕ} (hd : 2 ≤ d) {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) {l : ℕ} (β : Finset (List α))
    {u : List α} (hu : u.length < l) :
    Real.tanh (angY (postMsg S lam l β u)) ^ 2 = postMsg S lam l β u :=
  tanh_angY_sq (postMsg_nonneg hlam l β u)
    (lt_of_le_of_lt (postMsg_le_pbar hd hlam hhi β hu) (pbar_lt_one hd))

lemma kid_mem {S : Finset (List α)} {γ : List α} {j : α} (h : γ ++ [j] ∈ S) :
    γ ++ [j] ∈ kids S γ :=
  mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

end Msg

/-! ### Part 2. Secant weights -/

section Sec

variable {α : Type u} [Fintype α] [DecidableEq α]

lemma secW_eq (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (v : List α) (i : α) :
    secW S lam l β v i = h2u_secW (lam v) (fun j => angY (occMsg S lam (v ++ [j])))
      (fun j => angY (postMsg S lam l β (v ++ [j]))) i := rfl

lemma secW_nonneg (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (v : List α) (i : α) : 0 ≤ secW S lam l β v i := by
  rw [secW_eq]
  exact h2u_secW_nonneg _ (fun j => angY_nonneg _) (fun j => angY_nonneg _) i

lemma tanh_mul_tanh_le_one (a b : ℝ) : Real.tanh a * Real.tanh b ≤ 1 := by
  have ha := Real.abs_tanh_lt_one a
  have hb := Real.abs_tanh_lt_one b
  calc Real.tanh a * Real.tanh b ≤ |Real.tanh a * Real.tanh b| := le_abs_self _
    _ = |Real.tanh a| * |Real.tanh b| := abs_mul _ _
    _ ≤ 1 := mul_le_one₀ ha.le (abs_nonneg _) hb.le

lemma secW_le_one (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α))
    (v : List α) (i : α) : secW S lam l β v i ≤ 1 := by
  rw [secW_eq]
  calc h2u_secW (lam v) (fun j => angY (occMsg S lam (v ++ [j])))
        (fun j => angY (postMsg S lam l β (v ++ [j]))) i ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((h2u_continuous_integrand (lam v) _ _ i).intervalIntegrable 0 1)
          intervalIntegrable_const (fun τ _ => tanh_mul_tanh_le_one _ _)
    _ = 1 := by simp

/-- The secant weight into a dead child (both angles `0`) vanishes. -/
lemma secW_dead {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} {β : Finset (List α)}
    {v : List α} {i : α} (h0 : occMsg S lam (v ++ [i]) = 0)
    (h1 : postMsg S lam l β (v ++ [i]) = 0) : secW S lam l β v i = 0 := by
  rw [secW_eq]
  unfold h2u_secW h2u_line
  simp [h0, h1]

/-- The secant weight into a deleted site strictly above the level vanishes. -/
lemma secW_notMem {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} (β : Finset (List α))
    {v : List α} {i : α} (hl : (v ++ [i]).length < l) (hS : v ++ [i] ∉ S) :
    secW S lam l β v i = 0 :=
  secW_dead (occMsg_notMem hS) (postMsg_notMem β hl hS)

/-- **The (C5) row of the secant weights** (heat (H7): "`Σᵢw_{vi}^b ≤ d^{1−b}` using (H3) and
Jensen's inequality with (C5)"), at a free noninitial row strictly above the level, from the
conclusion `hc5` of the frozen `c5_alpha` at `p̄ = 1 − 1/(1+λ_c)`. -/
lemma secW_row_c5 {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} {S : Finset (List α)} {lam : List α → ℝ}
    (hT : HeatTree d lamLo S lam) (hlam : ∀ x ∈ S, 0 < lam x) {b : ℝ} (hb : 1 ≤ b)
    (hc5 : ∀ lam' : ℝ, 0 ≤ lam' → lam' ≤ lamc d → ∀ p : α → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ 1 - 1 / (1 + lamc d)) → (univ.filter (fun i => p i ≠ 0)).card ≤ d →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam' p * p i)) ^ b ≤ 1)
    {l : ℕ} (β : Finset (List α)) {γ : List α} (hγ : γ ∈ S) (hne : γ ≠ [])
    (hγl : γ.length + 1 < l) :
    ∑ i, secW S lam l β γ i ^ b ≤ (d : ℝ) ^ (1 - b) := by
  have hhi := hT.lam_hi
  have hcl : ∀ i : α, (γ ++ [i]).length < l := fun i => by simp; omega
  show ∑ i, h2u_secW (lam γ) (fun j => angY (occMsg S lam (γ ++ [j])))
      (fun j => angY (postMsg S lam l β (γ ++ [j]))) i ^ b ≤ _
  refine h2u_secW_c5 hd hb (hlam γ hγ).le (hc5 (lam γ) (hlam γ hγ).le (hhi γ hγ))
    (fun j => angY_nonneg _) (fun j => angY_nonneg _)
    (fun j => (tanh_angY_occ hd hlam hhi _).trans_le (occMsg_le_pbar hd hlam hhi _))
    (fun j => (tanh_angY_post hd hlam hhi β (hcl j)).trans_le
      (postMsg_le_pbar hd hlam hhi β (hcl j))) ?_
  refine le_trans (card_le_card fun j hj => ?_) (hT.branch γ hne)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  by_contra hc
  rcases hj with h | h
  · exact h (by rw [occMsg_notMem hc, angY_zero])
  · exact h (by rw [postMsg_notMem β (hcl j) hc, angY_zero])

/-- The crude row bound: every secant weight is in `[0,1]` and there are `≤ d+1` slots. -/
lemma secW_row_crude {d : ℕ} (hcard : Fintype.card α ≤ d + 1) {b : ℝ} (hb : 0 ≤ b)
    (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α)) (γ : List α) :
    ∑ i, secW S lam l β γ i ^ b ≤ (d : ℝ) + 1 := by
  calc ∑ i, secW S lam l β γ i ^ b ≤ ∑ _i : α, (1 : ℝ) := sum_le_sum fun i _ =>
        Real.rpow_le_one (secW_nonneg S lam l β γ i) (secW_le_one S lam l β γ i) hb
    _ = Fintype.card α := by simp
    _ ≤ (d : ℝ) + 1 := by exact_mod_cast hcard

/-- **C-3 Lemma A(a) on a row strictly above the level** ("if `h(v)≥h₀+1`, then
`w_{vc}(B)≤d^{−1}e^{Kθ^B(v)}`"): at a free row by `h2u_secW_le_exp`; at a deleted row
`θ^B ≥ |0 − 1/d| = 1/d` and `w ≤ 1 ≤ d⁻¹e^{d}`. -/
lemma secW_le_theta {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} {S : Finset (List α)} {lam : List α → ℝ}
    (hT : HeatTree d lamLo S lam) (hlam : ∀ x ∈ S, 0 < lam x)
    (Htr : ∀ v, occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i]))
      else 0)
    {K : ℝ} (hK0 : (d : ℝ) * (1 + lamc d * ((d : ℝ) + 1)) ≤ K) (hK1 : (d : ℝ) ^ 2 ≤ K)
    {l : ℕ} (β : Finset (List α)) {γ : List α} (hγl : γ.length + 1 < l) (i : α) :
    secW S lam l β γ i ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaB d S lam l β γ) := by
  have hhi := hT.lam_hi
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set θ := thetaB d S lam l β γ with hθdef
  have hθ0 : 0 ≤ θ := thetaB_nonneg d S lam l β γ
  have hmem : ∀ u ∈ insert γ (kids S γ),
      max |occMsg S lam u - (d : ℝ)⁻¹| |postMsg S lam l β u - (d : ℝ)⁻¹| ≤ θ := fun u hu => by
    rw [hθdef]; unfold thetaB
    exact le_sup' (fun u => max |occMsg S lam u - (d : ℝ)⁻¹| |postMsg S lam l β u - (d : ℝ)⁻¹|) hu
  have hcl : ∀ j : α, (γ ++ [j]).length < l := fun j => by simp; omega
  by_cases hγ : γ ∈ S
  · have hrow := h2u_secW_le_exp hd (hlam γ hγ).le (hhi γ hγ) hT.card_le
      (y0 := fun j => angY (occMsg S lam (γ ++ [j])))
      (y1 := fun j => angY (postMsg S lam l β (γ ++ [j])))
      (fun j => angY_nonneg _) (fun j => angY_nonneg _) hθ0 (fun j => ?_) ?_ i
    · refine hrow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right hK0 hθ0)) (inv_nonneg.2 hdpos.le))
    · by_cases hj : γ ++ [j] ∈ S
      · right
        have hk := hmem _ (mem_insert_of_mem (kid_mem hj))
        refine ⟨?_, ?_⟩
        · rw [tanh_angY_occ hd hlam hhi]; exact (le_max_left _ _).trans hk
        · rw [tanh_angY_post hd hlam hhi β (hcl j)]; exact (le_max_right _ _).trans hk
      · left
        exact ⟨by rw [occMsg_notMem hj, angY_zero], by rw [postMsg_notMem β (hcl j) hj, angY_zero]⟩
    · have e : (fun j => Real.tanh (angY (occMsg S lam (γ ++ [j]))) ^ 2) =
          fun j => occMsg S lam (γ ++ [j]) := funext fun j => tanh_angY_occ hd hlam hhi _
      have hp : parOcc (lam γ) (fun j => occMsg S lam (γ ++ [j])) = occMsg S lam γ := by
        rw [Htr γ, if_pos hγ]
      show |parOcc (lam γ) (fun j => Real.tanh (angY (occMsg S lam (γ ++ [j]))) ^ 2) -
        (d : ℝ)⁻¹| ≤ θ
      rw [e, hp]
      exact (le_max_left _ _).trans (hmem γ (mem_insert_self _ _))
  · have hθd : (d : ℝ)⁻¹ ≤ θ := by
      have := (le_max_left _ _).trans (hmem γ (mem_insert_self _ _))
      rwa [occMsg_notMem hγ, zero_sub, abs_neg, abs_of_pos (inv_pos.2 hdpos)] at this
    have hKθ : (d : ℝ) ≤ K * θ := by
      calc (d : ℝ) = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ := by field_simp
        _ ≤ K * θ := mul_le_mul hK1 hθd (inv_nonneg.2 hdpos.le) (le_trans (by positivity) hK1)
    have hexp : (d : ℝ) ≤ Real.exp (K * θ) := by
      have := Real.add_one_le_exp (K * θ); linarith
    calc secW S lam l β γ i ≤ 1 := secW_le_one S lam l β γ i
      _ = (d : ℝ)⁻¹ * d := (inv_mul_cancel₀ hdpos.ne').symm
      _ ≤ (d : ℝ)⁻¹ * Real.exp (K * θ) := mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hdpos.le)

/-- **The main product of Lemma B**: `B_t = pathW (secW β) (s|_t) ≤ d^{−t}e^{KΣ_{t'<t}θ^B(s|_{t'})}`
for `t` strictly above the level (or `t = 0`), via `SCRP.rp_sup`. -/
lemma pathW_secW_le {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} {S : Finset (List α)} {lam : List α → ℝ}
    (hT : HeatTree d lamLo S lam) (hlam : ∀ x ∈ S, 0 < lam x)
    (Htr : ∀ v, occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i]))
      else 0)
    {K : ℝ} (hK0 : (d : ℝ) * (1 + lamc d * ((d : ℝ) + 1)) ≤ K) (hK1 : (d : ℝ) ^ 2 ≤ K)
    {l : ℕ} (β : Finset (List α)) (s : List α) {t : ℕ} (hts : t ≤ s.length) (htl : t = 0 ∨ t < l) :
    pathW (secW S lam l β) (s.take t) ≤
      ((d : ℝ)⁻¹) ^ t * Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t')) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlen : (s.take t).length = t := by rw [List.length_take]; omega
  have h := rp_sup (secW S lam l β) (fun γ i => secW_nonneg S lam l β γ i) hdpos
    (fun t' => K * thetaB d S lam l β (s.take t')) (s.take t) (fun t' ht' => by
      rw [hlen] at ht'
      have e1 : (s.take t).take t' = s.take t' := by rw [List.take_take, min_eq_left ht'.le]
      rw [e1]
      exact secW_le_theta hd hT hlam Htr hK0 hK1 β (by rw [List.length_take]; omega) _)
  rw [hlen] at h
  rwa [mul_sum]

end Sec

/-! ### Part 3. The path factor and the remainder rates -/

section Rates

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- `piF ≥ 0` (the planner's `Consistency.piF_nonneg`, re-proved verbatim). -/
lemma piF_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ x ∈ S, 0 < lam x) (l : ℕ)
    (u : List α) : 0 ≤ piF S lam l u := by
  have hH : ∀ w, 0 ≤ Hsup S lam l w := fun w =>
    (Hrat_nonneg hlam l ∅ w).trans (Hrat_le_Hsup S lam (empty_subset _) w)
  have h2 : 0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by
    have := Hinf_le_Hsup S lam l u; linarith [hH u]
  unfold piF
  exact mul_nonneg (mul_nonneg (mul_nonneg (occMsg_nonneg hlam u)
    (prod_nonneg fun k _ => le_trans zero_le_one (le_max_left _ _))) h2) (hH u)

/-- `∏_{t∈T} piF(s|_t) ≤ (d⁻¹)^{|T|} exp(K Σ_{t∈T} θ^∞(s|_t))` for index sets below `l` (the
planner's `Consistency.prod_piF_le`, re-proved verbatim). -/
lemma prod_piF_le {d : ℕ} {K : ℝ} {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ x ∈ S, 0 < lam x) {l : ℕ}
    (hK : ∀ u : List α, u.length < l →
      piF S lam l u ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l u))
    (s : List α) (T : Finset ℕ) (hT : ∀ t ∈ T, t < l) :
    ∏ t ∈ T, piF S lam l (s.take t) ≤
      ((d : ℝ)⁻¹) ^ T.card * Real.exp (K * ∑ t ∈ T, thetaInf d S lam l (s.take t)) := by
  calc ∏ t ∈ T, piF S lam l (s.take t)
      ≤ ∏ t ∈ T, ((d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l (s.take t))) :=
        prod_le_prod₀ (fun t _ => piF_nonneg hlam l _) fun t ht => hK _ (by
          rw [List.length_take]; exact lt_of_le_of_lt (min_le_left _ _) (hT t ht))
    _ = _ := by
        rw [prod_mul_distrib, prod_const, ← Real.exp_sum, mul_sum]

lemma heatV_notMem {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ} {u : List α} (hu : u ∉ S) :
    heatV S lam l u = 0 := by
  unfold heatV hcE
  rw [sum_eq_zero fun I _ => by
    show wt (subtree S u) lam I * (Hrat S lam l (lev l I.1) u - 1) ^ 2 = 0
    rw [Hrat_notMem (lev_le_level ((cfg_sub I).trans (subtree_sub S u))) hu]; ring, zero_div]

lemma heatE_nonneg (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α) :
    0 ≤ heatE S lam l v := by
  unfold heatE
  exact add_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun k _ => Real.sqrt_nonneg _)

/-- `√V ≤ √C e^{C√h/2} d^{−h/2}` from `V ≤ C e^{C√h} d^{−h}`. -/
lemma sqrt_rate_le {D C V : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (h : ℕ)
    (hV : V ≤ C * Real.exp (C * Real.sqrt h) * D⁻¹ ^ h) :
    Real.sqrt V ≤ Real.sqrt C * Real.exp (C / 2 * Real.sqrt h) * ((Real.sqrt D)⁻¹) ^ h := by
  have hX : 0 ≤ Real.sqrt C * Real.exp (C / 2 * Real.sqrt h) * ((Real.sqrt D)⁻¹) ^ h := by
    positivity
  have e1 : Real.exp (C / 2 * Real.sqrt h) ^ 2 = Real.exp (C * Real.sqrt h) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : (((Real.sqrt D)⁻¹) ^ h) ^ 2 = D⁻¹ ^ h := by
    rw [← pow_mul, mul_comm h 2, pow_mul, inv_pow, Real.sq_sqrt hD]
  have e : (Real.sqrt C * Real.exp (C / 2 * Real.sqrt h) * ((Real.sqrt D)⁻¹) ^ h) ^ 2 =
      C * Real.exp (C * Real.sqrt h) * D⁻¹ ^ h := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, e1, e2]
  calc Real.sqrt V ≤ Real.sqrt ((Real.sqrt C * Real.exp (C / 2 * Real.sqrt h) *
        ((Real.sqrt D)⁻¹) ^ h) ^ 2) := Real.sqrt_le_sqrt (hV.trans e.symm.le)
    _ = _ := Real.sqrt_sq hX

/-- **The remainder rate from `h4b_sharp`**: `heatE(v) ≤ √C(1+(d+1)√d) e^{C√h/2} d^{−h/2}`,
`h = l − |v| ≥ 1`. -/
lemma heatE_le {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) {S : Finset (List α)}
    {lam : List α → ℝ} {l : ℕ} (hcard : Fintype.card α ≤ d + 1)
    (H : ∀ u : List α, u.length ≤ l → heatV S lam l u ≤
      C * Real.exp (C * Real.sqrt ((l - u.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - u.length))
    {v : List α} (hv : v.length + 1 ≤ l) :
    heatE S lam l v ≤ Real.sqrt C * (1 + ((d : ℝ) + 1) * Real.sqrt d) *
      Real.exp (C / 2 * Real.sqrt ((l - v.length : ℕ) : ℝ)) *
        ((Real.sqrt d)⁻¹) ^ (l - v.length) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  set h := l - v.length with hh
  obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  set A := Real.sqrt C * Real.exp (C / 2 * Real.sqrt (h : ℝ)) * ((Real.sqrt d)⁻¹) ^ h with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 : Real.sqrt (heatV S lam l v) ≤ A :=
    sqrt_rate_le hdpos.le hC h (H v (by omega))
  have h2 : ∀ k : α, Real.sqrt (heatV S lam l (v ++ [k])) ≤ A * Real.sqrt d := fun k => by
    have hlk : l - (v ++ [k]).length = m := by
      simp only [List.length_append, List.length_singleton]; omega
    have := sqrt_rate_le (V := heatV S lam l (v ++ [k])) hdpos.le hC m (by
      have := H (v ++ [k]) (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [hlk] at this)
    refine this.trans ?_
    have hmono : Real.exp (C / 2 * Real.sqrt (m : ℝ)) ≤ Real.exp (C / 2 * Real.sqrt (h : ℝ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        rw [hm]; push_cast; linarith)) (by positivity))
    have hpow : ((Real.sqrt d)⁻¹) ^ m = ((Real.sqrt d)⁻¹) ^ h * Real.sqrt d := by
      rw [hm, pow_succ, mul_assoc, inv_mul_cancel₀ hsd.ne', mul_one]
    rw [hA, hpow]
    calc Real.sqrt C * Real.exp (C / 2 * Real.sqrt (m : ℝ)) *
          (((Real.sqrt d)⁻¹) ^ h * Real.sqrt d)
        ≤ Real.sqrt C * Real.exp (C / 2 * Real.sqrt (h : ℝ)) *
          (((Real.sqrt d)⁻¹) ^ h * Real.sqrt d) := by gcongr
      _ = _ := by ring
  unfold heatE
  calc Real.sqrt (heatV S lam l v) + ∑ k, Real.sqrt (heatV S lam l (v ++ [k]))
      ≤ A + ∑ _k : α, A * Real.sqrt d := add_le_add h1 (sum_le_sum fun k _ => h2 k)
    _ = A * (1 + (Fintype.card α : ℝ) * Real.sqrt d) := by simp; ring
    _ ≤ A * (1 + ((d : ℝ) + 1) * Real.sqrt d) := by
        gcongr; exact_mod_cast hcard
    _ = _ := by rw [hA]; ring

end Rates

/-! ### Part 4. Scalar lemmas: rates, weights, series -/

section Scalar

lemma epsH_mono {d : ℕ} {C C' : ℝ} (h : C ≤ C') (h₀ k : ℕ) :
    epsH d C h₀ k ≤ epsH d C' h₀ k := by
  unfold epsH
  split_ifs
  · exact le_rfl
  · gcongr

/-- `ε_h ≤ d^{h₀/2} e^{C√h} d^{−h/2}` for every `h` (also for `h ≤ h₀`, where `ε_h = 1`). -/
lemma epsH_le {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C) (h₀ k : ℕ) :
    epsH d C h₀ k ≤
      (Real.sqrt d) ^ h₀ * (Real.exp (C * Real.sqrt k) * ((Real.sqrt d)⁻¹) ^ k) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd1
  have hs0 : 0 < Real.sqrt d := lt_of_lt_of_le one_pos hs1
  have he1 : 1 ≤ Real.exp (C * Real.sqrt k) := Real.one_le_exp (by positivity)
  unfold epsH
  split_ifs with hk
  · have e : (Real.sqrt d) ^ h₀ * (Real.exp (C * Real.sqrt k) * ((Real.sqrt d)⁻¹) ^ k) =
        (Real.sqrt d) ^ (h₀ - k) * Real.exp (C * Real.sqrt k) := by
      rw [show (Real.sqrt d) ^ h₀ = (Real.sqrt d) ^ (h₀ - k) * (Real.sqrt d) ^ k by
        rw [← pow_add]; congr 1; omega]
      rw [inv_pow]; field_simp
    rw [e]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) he1
  · exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs1)

/-- The remainder factor of `h2u_unroll` is at most `C_e ε_{l−t}`. -/
lemma eFac_le {d : ℕ} {Ce : ℝ} (hCe1 : 1 ≤ Ce) {h₀ l t : ℕ} {e : ℝ}
    (he : t + h₀ < l →
      e ≤ Ce * Real.exp (Ce * Real.sqrt ((l - t : ℕ) : ℝ)) * ((Real.sqrt d)⁻¹) ^ (l - t)) :
    (if t + h₀ < l then e else 1) ≤ Ce * epsH d Ce h₀ (l - t) := by
  unfold epsH
  split_ifs with h1 h2 h2
  · omega
  · exact (he h1).trans (le_of_eq (by ring))
  · linarith
  · omega

/-- A weighted power mean (Hölder with weights `u`, `Σu ≤ 1`):
`(Σ xᵢ)^b ≤ Σ uᵢ^{1−b} xᵢ^b` (from `SCHeat.rpow_wsum_le`). -/
lemma pm_le {ι : Type*} (s : Finset ι) {b : ℝ} (hb : 1 ≤ b) (u x : ι → ℝ) (hu : ∀ i, 0 < u i)
    (hx : ∀ i, 0 ≤ x i) (hu1 : ∑ i ∈ s, u i ≤ 1) :
    (∑ i ∈ s, x i) ^ b ≤ ∑ i ∈ s, u i ^ (1 - b) * x i ^ b := by
  have h := rpow_wsum_le s hb u (fun i => x i / u i) (fun i => (hu i).le)
    (fun i => div_nonneg (hx i) (hu i).le) hu1
  have e1 : ∑ i ∈ s, u i * (x i / u i) = ∑ i ∈ s, x i :=
    sum_congr rfl fun i _ => by field_simp [(hu i).ne']
  have e2 : ∀ i, u i * (x i / u i) ^ b = u i ^ (1 - b) * x i ^ b := fun i => by
    rw [Real.div_rpow (hx i) (hu i).le, Real.rpow_sub (hu i), Real.rpow_one]; ring
  rw [e1] at h
  rwa [sum_congr rfl fun i _ => e2 i] at h

/-- `Σ_{t ≤ l−h₀} f(l−t) ≤ Σ_{h ≤ l} f(h)` for `f ≥ 0`. -/
lemma sum_reflect_le (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) (l h₀ : ℕ) :
    ∑ t ∈ range (l - h₀ + 1), f (l - t) ≤ ∑ h ∈ range (l + 1), f h := by
  calc ∑ t ∈ range (l - h₀ + 1), f (l - t) ≤ ∑ t ∈ range (l + 1), f (l - t) :=
        sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (by
          have := mem_range.1 hx; omega)) (fun _ _ _ => hf _)
    _ = ∑ h ∈ range (l + 1), f h := by
        rw [← sum_range_reflect f (l + 1)]
        exact sum_congr rfl fun j _ => congrArg f (by omega)

/-- `Σ_h e^{c√h} q^h` is bounded for `0 < q < 1` (from `SCRP.rp_eps`). -/
lemma series_le (c : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∑ h ∈ range n, Real.exp (c * Real.sqrt h) * q ^ h ≤ M := by
  set r := Real.sqrt q with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hq0
  have hr1 : r < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hq1)
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq0.le
  obtain ⟨C, hC, HC⟩ := rp_eps (d := r⁻¹) (c := c) (ε := 1) ((one_lt_inv₀ hr0).2 hr1) one_pos
  refine ⟨C / (1 - r), div_nonneg hC.le (sub_pos.2 hr1).le, fun n => ?_⟩
  have hterm : ∀ h : ℕ, Real.exp (c * Real.sqrt h) * q ^ h ≤ C * r ^ h := fun h => by
    have := HC h
    rw [one_mul, Real.rpow_natCast] at this
    calc Real.exp (c * Real.sqrt h) * q ^ h ≤ C * r⁻¹ ^ h * q ^ h :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = C * (r⁻¹ * r ^ 2) ^ h := by rw [hr2, mul_pow, mul_assoc]
      _ = C * r ^ h := by
          rw [show r⁻¹ * r ^ 2 = r by rw [sq, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]]
  calc ∑ h ∈ range n, Real.exp (c * Real.sqrt h) * q ^ h ≤ ∑ h ∈ range n, C * r ^ h :=
        sum_le_sum fun h _ => hterm h
    _ = C * ∑ h ∈ range n, r ^ h := (mul_sum _ _ _).symm
    _ ≤ C * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (by
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0.le hr1
          rwa [← range_eq_Ico, pow_zero] at this) hC.le
    _ = C / (1 - r) := by ring

/-- The exponents of `d` cancel exactly:
`d^{−l}(d^l)^b · d^{(1−b)t} · d^{(1−b)(l−t)} = 1`. -/
lemma bracket_eq {D b : ℝ} (hD : 0 < D) {l t : ℕ} (htl : t ≤ l) :
    D⁻¹ ^ l * (D ^ l) ^ b * D ^ ((1 - b) * (t : ℝ)) * D ^ ((1 - b) * ((l - t : ℕ) : ℝ)) = 1 := by
  rw [Nat.cast_sub htl, inv_pow, ← Real.rpow_natCast D l, ← Real.rpow_mul hD.le,
    ← Real.rpow_neg hD.le, ← Real.rpow_add hD, ← Real.rpow_add hD, ← Real.rpow_add hD]
  rw [show -(l : ℝ) + (l : ℝ) * b + (1 - b) * (t : ℝ) + (1 - b) * ((l : ℝ) - (t : ℝ)) = 0 by
    ring, Real.rpow_zero]

/-- The weighted term of the depth sum. -/
lemma weight_term {x b Cq c c₂ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hb : 1 ≤ b) (hCq : 0 ≤ Cq)
    (h : ℕ) {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ Cq * Real.exp (c * Real.sqrt h) * x ^ h) :
    ((1 - x) * x ^ h) ^ (1 - b) * (Real.exp (c₂ * Real.sqrt h) * E ^ b) ≤
      (1 - x) ^ (1 - b) * Cq ^ b * (Real.exp ((b * c + c₂) * Real.sqrt h) * x ^ h) := by
  have hxh : 0 < x ^ h := pow_pos hx0 h
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have hEb : E ^ b ≤ Cq ^ b * Real.exp (b * c * Real.sqrt h) * (x ^ h) ^ b := by
    calc E ^ b ≤ (Cq * Real.exp (c * Real.sqrt h) * x ^ h) ^ b :=
          Real.rpow_le_rpow hE0 hE (by linarith)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) hxh.le, Real.mul_rpow hCq (by positivity),
            ← Real.exp_mul]
          congr 3; ring
  rw [Real.mul_rpow h1x.le hxh.le]
  calc (1 - x) ^ (1 - b) * (x ^ h) ^ (1 - b) * (Real.exp (c₂ * Real.sqrt h) * E ^ b)
      ≤ (1 - x) ^ (1 - b) * (x ^ h) ^ (1 - b) * (Real.exp (c₂ * Real.sqrt h) *
          (Cq ^ b * Real.exp (b * c * Real.sqrt h) * (x ^ h) ^ b)) := by gcongr
    _ = (1 - x) ^ (1 - b) * Cq ^ b * (Real.exp (c₂ * Real.sqrt h) *
          Real.exp (b * c * Real.sqrt h)) * ((x ^ h) ^ (1 - b) * (x ^ h) ^ b) := by ring
    _ = _ := by
        rw [← Real.rpow_add hxh, ← Real.exp_add, sub_add_cancel, Real.rpow_one,
          show c₂ * Real.sqrt h + b * c * Real.sqrt h = (b * c + c₂) * Real.sqrt h by ring]
        ring

end Scalar

/-! ### Part 5. Level sums -/

section Level

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- **Masking deleted rows.** If every weight into a row on which `w` and `ν` differ vanishes,
the route product of `w` is dominated by that of `ν` (budget `n` on the word length). -/
lemma pathW_le_mask : ∀ (γ : List α) (n : ℕ) (w ν : List α → α → ℝ), γ.length ≤ n →
    (∀ δ j, 0 ≤ ν δ j) → (∀ δ j, 0 ≤ w δ j) → (0 < n → ∀ k, w [] k ≤ ν [] k) →
    (∀ δ j, δ.length + 1 < n → w δ j = 0 ∨ ∀ k, w (δ ++ [j]) k ≤ ν (δ ++ [j]) k) →
    pathW w γ ≤ pathW ν γ := by
  intro γ
  induction γ with
  | nil => intros; simp
  | cons i γ ih =>
    intro n w ν hlen hν hw hroot hstep
    rw [pathW_cons, pathW_cons]
    have hn : 0 < n := by simp at hlen; omega
    have hi := hroot hn i
    by_cases h0 : w [] i = 0
    · rw [h0, zero_mul]
      exact mul_nonneg (hν [] i) (pathW_nonneg (fun δ j => hν _ j) γ)
    · have hP := ih (n - 1) (shift w i) (shift ν i) (by simp at hlen; omega)
        (fun δ j => hν _ j) (fun δ j => hw _ j)
        (fun hn1 k => by
          rcases hstep [] i (by simp; omega) with h | h
          · exact absurd h h0
          · simpa using h k)
        (fun δ j hδ => by
          rcases hstep (i :: δ) j (by simp; omega) with h | h
          · left; simpa [shift] using h
          · right; intro k; simpa [shift] using h k)
      exact mul_le_mul hi hP (pathW_nonneg (fun δ j => hw _ j) γ) (hν [] i)

/-- **The level sum of the main products** (heat (H7)/(C5), "the powered sum … follows from (C5)"):
`Σ_{|v|=t} pathW(secW β)(v)^b ≤ (d+1)d^{b−1}d^{(1−b)t}` for `t` strictly above the level (or
`t = 0`). -/
lemma pathW_level_sum {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} {S : Finset (List α)}
    {lam : List α → ℝ} (hT : HeatTree d lamLo S lam) (hlam : ∀ x ∈ S, 0 < lam x) {b : ℝ}
    (hb : 1 ≤ b)
    (hc5 : ∀ lam' : ℝ, 0 ≤ lam' → lam' ≤ lamc d → ∀ p : α → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p i ≤ 1 - 1 / (1 + lamc d)) → (univ.filter (fun i => p i ≠ 0)).card ≤ d →
        (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam' p * p i)) ^ b ≤ 1)
    {l : ℕ} (β : Finset (List α)) {t : ℕ} (htl : t = 0 ∨ t < l) (T : Finset (List α))
    (hT' : ∀ γ ∈ T, γ.length = t) :
    ∑ v ∈ T, pathW (secW S lam l β) v ^ b ≤
      ((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * (d : ℝ) ^ ((1 - b) * (t : ℝ)) := by
  have hb0 : 0 < b := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hw0 : ∀ δ j, 0 ≤ secW S lam l β δ j := fun δ j => secW_nonneg S lam l β δ j
  set ν : List α → α → ℝ := fun δ k => if δ = [] ∨ δ ∈ S then secW S lam l β δ k ^ b else 0
    with hνdef
  have hν0 : ∀ δ k, 0 ≤ ν δ k := fun δ k => by
    simp only [hνdef]; split_ifs
    · exact Real.rpow_nonneg (hw0 δ k) _
    · exact le_rfl
  set r : ℕ → ℝ := fun k => if 1 ≤ k ∧ k + 1 < l then (d : ℝ) ^ (1 - b) else (d : ℝ) + 1
    with hrdef
  have hr0 : ∀ k, 0 ≤ r k := fun k => by
    simp only [hrdef]; split_ifs
    · exact Real.rpow_nonneg hdpos.le _
    · positivity
  calc ∑ v ∈ T, pathW (secW S lam l β) v ^ b
      ≤ ∑ f : Fin t → α, pathW (secW S lam l β) (List.ofFn f) ^ b :=
        sum_level_le T t hT' _ (fun γ => Real.rpow_nonneg (pathW_nonneg hw0 γ) _)
    _ ≤ ∑ f : Fin t → α, pathW ν (List.ofFn f) := sum_le_sum fun f _ => by
        rw [pathW_rpow hw0]
        refine pathW_le_mask _ t _ ν (by simp) hν0
          (fun δ k => Real.rpow_nonneg (hw0 δ k) _) (fun _ k => by simp [hνdef])
          (fun δ j hδ => ?_)
        by_cases hS : δ ++ [j] ∈ S
        · right; intro k; simp [hνdef, hS]
        · left
          have hl' : (δ ++ [j]).length < l := by simp; omega
          show secW S lam l β δ j ^ b = 0
          rw [secW_notMem β hl' hS, Real.zero_rpow hb0.ne']
    _ ≤ ∏ k ∈ range t, r k := levelMass_le t ν r hν0 hr0 (fun γ => by
        by_cases hm : γ = [] ∨ γ ∈ S
        · have e : ∑ i, ν γ i = ∑ i, secW S lam l β γ i ^ b :=
            sum_congr rfl fun i _ => by simp only [hνdef, if_pos hm]
          rw [e]
          simp only [hrdef]
          split_ifs with hk
          · have hne : γ ≠ [] := by intro h; rw [h] at hk; simp at hk
            exact secW_row_c5 hd hT hlam hb hc5 β (hm.resolve_left hne) hne hk.2
          · exact secW_row_crude hT.card_le hb0.le S lam l β γ
        · have e : ∑ i, ν γ i = 0 :=
            sum_eq_zero fun i _ => by simp only [hνdef, if_neg hm]
          rw [e]; exact hr0 _)
    _ ≤ _ := by
        rcases Nat.eq_zero_or_pos t with h0 | hpos
        · subst h0
          have : 1 ≤ (d : ℝ) ^ (b - 1) := Real.one_le_rpow hd1 (by linarith)
          simp only [range_zero, prod_empty, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
          nlinarith
        · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
          have htl' : m + 1 < l := htl.resolve_left (by omega)
          rw [prod_range_succ']
          have e1 : ∏ k ∈ range m, r (k + 1) = ((d : ℝ) ^ (1 - b)) ^ m := by
            rw [prod_congr rfl fun k hk => (show r (k + 1) = (d : ℝ) ^ (1 - b) by
              simp only [hrdef]; rw [if_pos ⟨by omega, by have := mem_range.1 hk; omega⟩]),
              prod_const, card_range]
          have e2 : r 0 = (d : ℝ) + 1 := by simp only [hrdef]; rw [if_neg (by omega)]
          have e3 : ((d : ℝ) ^ (1 - b)) ^ m =
              (d : ℝ) ^ (b - 1) * (d : ℝ) ^ ((1 - b) * ((m + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hdpos.le, ← Real.rpow_add hdpos]
            congr 1; push_cast; ring
          rw [e1, e2, e3]
          exact le_of_eq (by ring)

/-- **Regrouping a level sum by the depth-`t` ancestor** (the fibre of `s ↦ s|_t` lies in
`level (subtree S v) l`). -/
lemma sum_fibre_le (S : Finset (List α)) (l t : ℕ) (F G : List α → ℝ) (hF : ∀ v, 0 ≤ F v)
    (hG : ∀ s, 0 ≤ G s) :
    ∑ s ∈ level S l, F (s.take t) * G s ≤
      ∑ v ∈ (level S l).image (fun s => s.take t), F v * ∑ s ∈ level (subtree S v) l, G s := by
  rw [← sum_fiberwise_of_maps_to (g := fun s => s.take t)
    (t := (level S l).image (fun s => s.take t)) (fun s hs => mem_image_of_mem _ hs)]
  refine sum_le_sum fun v _ => ?_
  rw [mul_sum]
  calc ∑ s ∈ (level S l).filter (fun s => s.take t = v), F (s.take t) * G s
      = ∑ s ∈ (level S l).filter (fun s => s.take t = v), F v * G s :=
        sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
    _ ≤ ∑ s ∈ level (subtree S v) l, F v * G s :=
        sum_le_sum_of_subset_of_nonneg (fun s hs => by
          obtain ⟨hsL, hst⟩ := mem_filter.1 hs
          obtain ⟨hsS, hsl⟩ := mem_filter.1 hsL
          exact mem_filter.2 ⟨mem_filter.2 ⟨hsS, hst ▸ List.take_prefix t s⟩, hsl⟩)
          (fun s _ _ => mul_nonneg (hF v) (hG s))

/-- **Steps A–C of the `ℓ^b` clause**: from `|A_s| ≤ C₁Σ_t X_t(s)`, the weighted power mean over
the depths. -/
lemma lb_split {ι : Type*} (L : Finset ι) (R : Finset ℕ) {D b C₁ : ℝ} (hD : 0 < D) (hb : 1 ≤ b)
    (hC₁ : 0 ≤ C₁) (l : ℕ) (A : ι → ℝ) (X : ℕ → ι → ℝ) (hX : ∀ t s, 0 ≤ X t s)
    (hA : ∀ s ∈ L, |A s| ≤ C₁ * ∑ t ∈ R, X t s) (u : ℕ → ℝ) (hu : ∀ t, 0 < u t)
    (hu1 : ∑ t ∈ R, u t ≤ 1) :
    ∑ s ∈ L, D⁻¹ ^ l * |D ^ l * A s| ^ b ≤
      C₁ ^ b * ∑ t ∈ R, u t ^ (1 - b) * (D⁻¹ ^ l * (D ^ l) ^ b * ∑ s ∈ L, X t s ^ b) := by
  have hDl : 0 ≤ D ^ l := by positivity
  have hstep : ∀ s ∈ L, D⁻¹ ^ l * |D ^ l * A s| ^ b ≤
      D⁻¹ ^ l * ∑ t ∈ R, u t ^ (1 - b) * ((D ^ l) ^ b * C₁ ^ b * X t s ^ b) := by
    intro s hs
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : |D ^ l * A s| ≤ ∑ t ∈ R, D ^ l * C₁ * X t s := by
      rw [abs_mul, abs_of_nonneg hDl, ← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA s hs) hDl
    calc |D ^ l * A s| ^ b ≤ (∑ t ∈ R, D ^ l * C₁ * X t s) ^ b :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ ≤ ∑ t ∈ R, u t ^ (1 - b) * (D ^ l * C₁ * X t s) ^ b :=
          pm_le R hb u _ hu (fun t => mul_nonneg (mul_nonneg hDl hC₁) (hX t s)) hu1
      _ = _ := sum_congr rfl fun t _ => by
          rw [Real.mul_rpow (mul_nonneg hDl hC₁) (hX t s), Real.mul_rpow hDl hC₁]
  calc ∑ s ∈ L, D⁻¹ ^ l * |D ^ l * A s| ^ b
      ≤ ∑ s ∈ L, D⁻¹ ^ l * ∑ t ∈ R, u t ^ (1 - b) * ((D ^ l) ^ b * C₁ ^ b * X t s ^ b) :=
        sum_le_sum hstep
    _ = C₁ ^ b * ∑ t ∈ R, u t ^ (1 - b) * (D⁻¹ ^ l * (D ^ l) ^ b * ∑ s ∈ L, X t s ^ b) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

end Level

end CritFPTAS.SCHeat.H2US

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-! ### Main theorem -/

/-- **(H2), unrolled (H2-U)** (node `h2u`; merge M-5 of SPINCORE-SIMPLIFIED §3.2; C-3 Lemma B).
heat.md (H2): "We first represent `E[σ_o−p_o|B_l]=E[Σ_{|s|=l}a_sY_s|B_l]`,
`a_s=a_s(B_l∖{σ_s})`, `Σ_{|s|=l}d^{−l}|d^la_s|^b≤C`", with `Y_s=σ_s−p_s(1−σ_{par(s)})`, "with an
absent predecessor vacant". C-3 §2: "Hence exactly `a_s=Σ_{t<l−h₀}A^{(s)}_tρ_t(s)+A^{(s)}_{l−h₀}ρ'(s)`";
C-3 Lemma B: "In setting (T), at every assignment `B`,
`|a_s(B)|≤Cd^{−l}Σ_{t=0}^{l−h₀}ε_{l−t}exp(KΣ_{t'<t}θ^B(v_{t'})+KΣ_{t'>t}θ^∞(v_{t'}))`", with
"`ε_h:=e^{C√h}d^{−h/2}` for `h>h₀`, and `ε_{h₀}:=1`".

Proved from the frozen `h2u_unroll`, `h4b_sharp`, `path_lb`, `piF_theta`, `c5_alpha`, `tree_rec`
(explicit hypotheses, verbatim; module docstring) by summation. The conclusion is verbatim the
frozen statement of `h2u` (`SCHeatNodes.lean:214`). -/
theorem h2u_proof
    (H_h2u_unroll : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ (h₀ : ℕ) (C : ℝ), 2 ≤ h₀ ∧ 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C *
              ∑ t ∈ range (l - h₀ + 1), pathW (secW S lam l β) (s.take t) *
                (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
                  ∏ t' ∈ Ioo t l, piF S lam l (s.take t')))
    (H_h4b_sharp : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
          hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
            C * Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - v.length))
    (H_path_lb : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v.length ≤ l →
            ∑ s ∈ level (subtree S v) l, (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b ≤
              C * (d : ℝ) ^ ((1 - b) * ((l - v.length : ℕ) : ℝ)) *
                Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)))
    (H_piF_theta : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (u : List α), u.length < l →
          piF S lam l u ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l u))
    (H_c5_alpha : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
          ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
            (univ.filter (fun i => p i ≠ 0)).card ≤ d →
              (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1)
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hlc := lamc_pos hd
  -- the constants of the sub-nodes (all before the inputs)
  obtain ⟨h₀, C₁, hh₀, hC₁, HU⟩ := H_h2u_unroll hd hlo
  obtain ⟨C₃, hC₃, H4⟩ := H_h4b_sharp hd hlo
  obtain ⟨ρ₁, hρ₁, HPL⟩ := H_path_lb hd hlo
  obtain ⟨Kπ, hKπ, HPT⟩ := H_piF_theta hd hlo
  obtain ⟨sα, hsα, HC5⟩ := H_c5_alpha hd (H2US.pbar_nonneg hd) (H2US.pbar_lt_one hd)
  refine ⟨min ρ₁ (2 + 2 * sα), lt_min hρ₁ (by linarith), fun b hb2 hbρ => ?_⟩
  have hbρ₁ : b ≤ ρ₁ := hbρ.trans (min_le_left _ _)
  have hbs : b ≤ 2 + 2 * sα := hbρ.trans (min_le_right _ _)
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨C₂, hC₂, HP⟩ := HPL b hb2 hbρ₁
  -- derived constants
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (Real.sqrt d)⁻¹ := ⟨_, rfl⟩
  have hsd1 : 1 < Real.sqrt d := (Real.lt_sqrt zero_le_one).2 (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have hx0 : 0 < x := by rw [hxdef]; exact inv_pos.2 (by linarith)
  have hx1 : x < 1 := by rw [hxdef]; exact inv_lt_one_of_one_lt₀ hsd1
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  set Ce : ℝ := 1 + C₃ + Real.sqrt C₃ * (1 + ((d : ℝ) + 1) * Real.sqrt d) with hCedef
  have hCe0 : 0 ≤ Real.sqrt C₃ * (1 + ((d : ℝ) + 1) * Real.sqrt d) := by positivity
  have hCe1 : 1 ≤ Ce := by linarith
  set Cq : ℝ := Ce * (Real.sqrt d) ^ h₀ with hCqdef
  have hCq : 0 ≤ Cq := by positivity
  obtain ⟨M, hM0, HM⟩ := H2US.series_le (b * Ce + C₂) hx0 hx1
  set P0 : ℝ := ((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * C₂ * ((1 - x) ^ (1 - b) * Cq ^ b) with hP0def
  have hP0 : 0 ≤ P0 := mul_nonneg (by positivity)
    (mul_nonneg (Real.rpow_nonneg h1x.le _) (Real.rpow_nonneg hCq _))
  set Cl : ℝ := C₁ ^ b * (P0 * M) with hCldef
  have hCl : 0 ≤ Cl := mul_nonneg (Real.rpow_nonneg hC₁ _) (mul_nonneg hP0 hM0)
  set K₀ : ℝ := (d : ℝ) * (1 + lamc d * ((d : ℝ) + 1)) with hK₀def
  have hK₀ : 0 ≤ K₀ := by positivity
  set K : ℝ := Kπ + K₀ + (d : ℝ) ^ 2 with hKdef
  have hdsq : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have hK0 : K₀ ≤ K := by linarith
  have hK1 : (d : ℝ) ^ 2 ≤ K := by linarith
  have hKπK : Kπ ≤ K := by linarith
  set Cb : ℝ := Cl + C₁ * Ce * d + Ce with hCbdef
  have hC₁Ce : 0 ≤ C₁ * Ce * d := by positivity
  refine ⟨h₀, Cb, K, by linarith, by linarith, ?_⟩
  intro α _ _ S lam hT l
  have hlam : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hT.lam_lo x hx)
  have Htr := H_tree_rec S lam (fun v hv => (hlam v hv).le)
  have hc5 := HC5 b hb0 hbs α
  obtain ⟨a, ha1, ha2⟩ := HU α S lam hT l
  -- the remainder rates (`h4b_sharp`)
  have hV : ∀ u : List α, u.length ≤ l → heatV S lam l u ≤
      C₃ * Real.exp (C₃ * Real.sqrt ((l - u.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - u.length) :=
    fun u hu => by
      by_cases huS : u ∈ S
      · exact H4 α S lam hT l u huS hu
      · rw [H2US.heatV_notMem huS]; positivity
  have hE : ∀ (t : ℕ) (v : List α), v.length = t → t ≤ l →
      (if t + h₀ < l then heatE S lam l v else 1) ≤ Ce * epsH d Ce h₀ (l - t) := by
    intro t v hv htl
    refine H2US.eFac_le hCe1 (fun hlt => ?_)
    have := H2US.heatE_le hd hC₃ hT.card_le hV (v := v) (by omega)
    rw [hv] at this
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
      (Real.exp_pos _).le (by linarith)) (by positivity))
  have heps0 : ∀ k : ℕ, 0 ≤ epsH d Ce h₀ k := fun k => by unfold epsH; split_ifs <;> positivity
  have he0 : ∀ (t : ℕ) (v : List α), 0 ≤ (if t + h₀ < l then heatE S lam l v else 1) := by
    intro t v
    split_ifs
    · exact H2US.heatE_nonneg S lam l v
    · exact zero_le_one
  have hpiF0 : ∀ (t : ℕ) (s : List α), 0 ≤ ∏ t' ∈ Ioo t l, piF S lam l (s.take t') :=
    fun t s => prod_nonneg fun t' _ => H2US.piF_nonneg hlam l _
  have hR : ∀ t ∈ range (l - h₀ + 1), t ≤ l ∧ (t = 0 ∨ t < l) := fun t ht => by
    have := mem_range.1 ht; omega
  refine ⟨a, ha1, fun β hβ => ?_, fun β hβ s hs => ?_⟩
  · -- the loss-free `ℓ^b` clause
    set X : ℕ → List α → ℝ := fun t s => pathW (secW S lam l β) (s.take t) *
      (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
        ∏ t' ∈ Ioo t l, piF S lam l (s.take t') with hXdef
    have hP0' : ∀ γ : List α, 0 ≤ pathW (secW S lam l β) γ :=
      fun γ => pathW_nonneg (fun γ i => H2US.secW_nonneg S lam l β γ i) γ
    have hX : ∀ t s, 0 ≤ X t s := fun t s =>
      mul_nonneg (mul_nonneg (hP0' _) (he0 t _)) (hpiF0 t s)
    set u : ℕ → ℝ := fun t => (1 - x) * x ^ (l - t) with hudef
    have hu : ∀ t, 0 < u t := fun t => mul_pos h1x (pow_pos hx0 _)
    have hu1 : ∑ t ∈ range (l - h₀ + 1), u t ≤ 1 := by
      refine (H2US.sum_reflect_le (fun h => (1 - x) * x ^ h)
        (fun h => (mul_pos h1x (pow_pos hx0 h)).le) l h₀).trans ?_
      rw [← mul_sum]
      have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := l + 1) hx0.le hx1
      rw [← range_eq_Ico, pow_zero] at hg
      calc (1 - x) * ∑ i ∈ range (l + 1), x ^ i ≤ (1 - x) * (1 / (1 - x)) :=
            mul_le_mul_of_nonneg_left hg h1x.le
        _ = 1 := by field_simp
    set f : ℕ → ℝ := fun h => Real.exp ((b * Ce + C₂) * Real.sqrt h) * x ^ h with hfdef
    have hf0 : ∀ h, 0 ≤ f h := fun h => mul_nonneg (Real.exp_pos _).le (pow_nonneg hx0.le _)
    have hterm : ∀ t ∈ range (l - h₀ + 1),
        u t ^ (1 - b) * (((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l) ^ b * ∑ s ∈ level S l, X t s ^ b) ≤
          P0 * f (l - t) := by
      intro t ht
      obtain ⟨htl, ht0⟩ := hR t ht
      set Et : ℝ := Ce * epsH d Ce h₀ (l - t) with hEtdef
      have hEt0 : 0 ≤ Et := mul_nonneg (by linarith) (heps0 _)
      set Bt : ℝ := C₂ * (d : ℝ) ^ ((1 - b) * ((l - t : ℕ) : ℝ)) *
        Real.exp (C₂ * Real.sqrt ((l - t : ℕ) : ℝ)) with hBtdef
      have hBt0 : 0 ≤ Bt := by positivity
      have hTlen : ∀ v ∈ (level S l).image (fun s => s.take t), v.length = t := fun v hv => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
        rw [List.length_take, (mem_filter.1 hs).2]; exact min_eq_left htl
      have hQ : ∑ s ∈ level S l, X t s ^ b ≤ Et ^ b * Bt *
          (((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * (d : ℝ) ^ ((1 - b) * (t : ℝ))) := by
        have hX' : ∀ s, X t s ^ b = (pathW (secW S lam l β) (s.take t) *
            (if t + h₀ < l then heatE S lam l (s.take t) else 1)) ^ b *
              (∏ t' ∈ Ioo t l, piF S lam l (s.take t')) ^ b := fun s =>
          Real.mul_rpow (mul_nonneg (hP0' _) (he0 t _)) (hpiF0 t s)
        rw [sum_congr rfl fun s _ => hX' s]
        refine (H2US.sum_fibre_le S l t
          (fun v => (pathW (secW S lam l β) v * (if t + h₀ < l then heatE S lam l v else 1)) ^ b)
          (fun s => (∏ t' ∈ Ioo t l, piF S lam l (s.take t')) ^ b)
          (fun v => Real.rpow_nonneg (mul_nonneg (hP0' _) (he0 t _)) _)
          (fun s => Real.rpow_nonneg (hpiF0 t s) _)).trans ?_
        calc ∑ v ∈ (level S l).image (fun s => s.take t),
              (pathW (secW S lam l β) v * (if t + h₀ < l then heatE S lam l v else 1)) ^ b *
                ∑ s ∈ level (subtree S v) l, (∏ t' ∈ Ioo t l, piF S lam l (s.take t')) ^ b
            ≤ ∑ v ∈ (level S l).image (fun s => s.take t),
                pathW (secW S lam l β) v ^ b * (Et ^ b * Bt) := sum_le_sum fun v hv => by
              have hPv := HP α S lam hT l v (by rw [hTlen v hv]; exact htl)
              rw [hTlen v hv] at hPv
              rw [Real.mul_rpow (hP0' _) (he0 t _), mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul
                (Real.rpow_le_rpow (he0 t v) (hE t v (hTlen v hv) htl) hb0.le) hPv
                (sum_nonneg fun s _ => Real.rpow_nonneg (hpiF0 t s) _)
                (Real.rpow_nonneg hEt0 _)) (Real.rpow_nonneg (hP0' _) _)
          _ = Et ^ b * Bt * ∑ v ∈ (level S l).image (fun s => s.take t),
                pathW (secW S lam l β) v ^ b := by
              rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (H2US.pathW_level_sum hd hT hlam hb1 hc5 β ht0 _ hTlen)
              (mul_nonneg (Real.rpow_nonneg hEt0 _) hBt0)
      have hEt : Et ≤ Cq * Real.exp (Ce * Real.sqrt ((l - t : ℕ) : ℝ)) * x ^ (l - t) := by
        have := H2US.epsH_le (d := d) (by omega) (by linarith : (0 : ℝ) ≤ Ce) h₀ (l - t)
        rw [← hxdef] at this
        calc Et = Ce * epsH d Ce h₀ (l - t) := rfl
          _ ≤ Ce * ((Real.sqrt d) ^ h₀ *
                (Real.exp (Ce * Real.sqrt ((l - t : ℕ) : ℝ)) * x ^ (l - t))) :=
              mul_le_mul_of_nonneg_left this (by linarith)
          _ = _ := by rw [hCqdef]; ring
      have hw := H2US.weight_term (c₂ := C₂) hx0 hx1 hb1 hCq (l - t) hEt0 hEt
      have hbr := H2US.bracket_eq hdpos (b := b) htl
      have hut : 0 ≤ u t ^ (1 - b) := Real.rpow_nonneg (hu t).le _
      calc u t ^ (1 - b) * (((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l) ^ b * ∑ s ∈ level S l, X t s ^ b)
          ≤ u t ^ (1 - b) * (((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l) ^ b * (Et ^ b * Bt *
              (((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * (d : ℝ) ^ ((1 - b) * (t : ℝ))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ (by positivity)) hut
        _ = ((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * C₂ * (u t ^ (1 - b) *
              (Real.exp (C₂ * Real.sqrt ((l - t : ℕ) : ℝ)) * Et ^ b)) *
              (((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l) ^ b * (d : ℝ) ^ ((1 - b) * (t : ℝ)) *
                (d : ℝ) ^ ((1 - b) * ((l - t : ℕ) : ℝ))) := by
            rw [hBtdef]; ring
        _ = ((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * C₂ * (u t ^ (1 - b) *
              (Real.exp (C₂ * Real.sqrt ((l - t : ℕ) : ℝ)) * Et ^ b)) := by
            rw [hbr, mul_one]
        _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ (b - 1) * C₂ * ((1 - x) ^ (1 - b) * Cq ^ b *
              (Real.exp ((b * Ce + C₂) * Real.sqrt ((l - t : ℕ) : ℝ)) * x ^ (l - t))) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
        _ = P0 * f (l - t) := by simp only [hP0def, hfdef]; ring
    calc ∑ s ∈ level S l, ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b
        ≤ C₁ ^ b * ∑ t ∈ range (l - h₀ + 1), u t ^ (1 - b) *
            (((d : ℝ)⁻¹) ^ l * ((d : ℝ) ^ l) ^ b * ∑ s ∈ level S l, X t s ^ b) :=
          H2US.lb_split (level S l) (range (l - h₀ + 1)) hdpos hb1 hC₁ l
            (fun s => a s (β.erase s)) X hX (fun s hs => ha2 β hβ s hs) u hu hu1
      _ ≤ C₁ ^ b * ∑ t ∈ range (l - h₀ + 1), P0 * f (l - t) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (Real.rpow_nonneg hC₁ _)
      _ = C₁ ^ b * (P0 * ∑ t ∈ range (l - h₀ + 1), f (l - t)) := by rw [← mul_sum]
      _ ≤ C₁ ^ b * (P0 * M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((H2US.sum_reflect_le f hf0 l h₀).trans (HM (l + 1))) hP0) (Real.rpow_nonneg hC₁ _)
      _ ≤ Cb := by linarith
  · -- C-3 Lemma B
    have hsl : s.length = l := (mem_filter.1 hs).2
    have hKπ' : ∀ u : List α, u.length < l →
        piF S lam l u ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l u) := fun u hu =>
      (HPT α S lam hT l u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right hKπK (thetaInf_nonneg d S lam l u))) (inv_nonneg.2 hdpos.le))
    have hepsB : ∀ k : ℕ, 0 ≤ epsH d Cb h₀ k := fun k => by unfold epsH; split_ifs <;> positivity
    set G : ℕ → ℝ := fun t => epsH d Cb h₀ (l - t) *
      Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
        K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t')) with hGdef
    have hG0 : ∀ t, 0 ≤ G t := fun t => mul_nonneg (hepsB _) (Real.exp_pos _).le
    have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
    have hterm : ∀ t ∈ range (l - h₀ + 1),
        pathW (secW S lam l β) (s.take t) * (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
          ∏ t' ∈ Ioo t l, piF S lam l (s.take t') ≤ Ce * d * ((d : ℝ)⁻¹) ^ l * G t := by
      intro t ht
      obtain ⟨htl, ht0⟩ := hR t ht
      have h1 := H2US.pathW_secW_le hd hT hlam Htr hK0 hK1 β s (by rw [hsl]; exact htl) ht0
      have h2 := hE t (s.take t) (by rw [List.length_take, hsl]; exact min_eq_left htl) htl
      have h3 := H2US.prod_piF_le hlam hKπ' s (Ioo t l) (fun t' ht' => (mem_Ioo.1 ht').2)
      rw [Nat.card_Ioo] at h3
      have hpow : ((d : ℝ)⁻¹) ^ t * ((d : ℝ)⁻¹) ^ (l - t - 1) ≤ d * ((d : ℝ)⁻¹) ^ l := by
        rcases Nat.lt_or_ge t l with htl' | htl'
        · obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
          rw [← pow_add, show t + (l - t - 1) = m by omega, hm, pow_succ]
          refine le_of_eq ?_
          field_simp
        · rw [show l - t - 1 = 0 by omega, pow_zero, mul_one, show t = l by omega]
          exact le_mul_of_one_le_left (by positivity) hd1
      have heps : epsH d Ce h₀ (l - t) ≤ epsH d Cb h₀ (l - t) :=
        H2US.epsH_mono (by linarith) _ _
      calc pathW (secW S lam l β) (s.take t) *
            (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
              ∏ t' ∈ Ioo t l, piF S lam l (s.take t')
          ≤ (((d : ℝ)⁻¹) ^ t * Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t'))) *
              (Ce * epsH d Ce h₀ (l - t)) * (((d : ℝ)⁻¹) ^ (l - t - 1) *
                Real.exp (K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) :=
            mul_le_mul (mul_le_mul h1 h2 (he0 _ _) (by positivity)) h3 (hpiF0 t s)
              (mul_nonneg (by positivity) (mul_nonneg (by linarith) (heps0 _)))
        _ = Ce * (((d : ℝ)⁻¹) ^ t * ((d : ℝ)⁻¹) ^ (l - t - 1)) * (epsH d Ce h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) := by
            rw [Real.exp_add]; ring
        _ ≤ Ce * (d * ((d : ℝ)⁻¹) ^ l) * (epsH d Cb h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith))
              (mul_le_mul_of_nonneg_right heps (Real.exp_pos _).le)
              (mul_nonneg (heps0 _) (Real.exp_pos _).le)
              (mul_nonneg (by linarith) (by positivity))
        _ = Ce * d * ((d : ℝ)⁻¹) ^ l * G t := by simp only [hGdef]; ring
    calc |a s (β.erase s)|
        ≤ C₁ * ∑ t ∈ range (l - h₀ + 1), pathW (secW S lam l β) (s.take t) *
            (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
              ∏ t' ∈ Ioo t l, piF S lam l (s.take t') := ha2 β hβ s hs
      _ ≤ C₁ * ∑ t ∈ range (l - h₀ + 1), Ce * d * ((d : ℝ)⁻¹) ^ l * G t :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) hC₁
      _ = C₁ * Ce * d * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1), G t := by
          rw [← mul_sum]; ring
      _ ≤ Cb * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1), G t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (sum_nonneg fun t _ => hG0 t)

/-- The workflow-standard alias (§11.2 naming) of `h2u_proof`. -/
alias N.h2u := h2u_proof

end CritFPTAS.SCHeat
