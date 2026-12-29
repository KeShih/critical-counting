import CritFPTAS.SCHeatDefs
import CritFPTAS.SCClockHC
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-HEAT node `h12_flip` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11.3 row `h12_flip`,
§12.h12_flip). This file proves the frozen statement `CritFPTAS.SCHeat.h12_flip` of
`SCHeatNodes.lean:475`, restated verbatim as the conclusion of `CritFPTAS.SCHeat.h12_flip_proof`
(alias `CritFPTAS.SCHeat.N.h12_flip`, §11.2 naming), from three of its `may_assume` entries, taken
as explicit hypotheses, verbatim at the universe `Type` (the only universe the proof uses for the
alphabet `α`; `Z : Type*` stays polymorphic):
* `H_rp_mvt` = `@SCRP.rp_mvt.{0}` (`SCRPNodes.lean:49`);
* `H_tree_rec` = `@SCHeat.tree_rec.{0}` (`SCHeatNodes.lean:86`);
* `H_marg_nbr` = `@SCHeat.marg_nbr.{0}` (`SCHeatNodes.lean:95`).
The `may_assume` entries `c5_msg`, `c5_alpha` and `cfg_split` are not needed. The file does **not**
import `SCHeatNodes`, `SCRPNodes` or `SCHeat`.

## Proof (heat.md (H12))

Constants (before all inputs, P16): `C₀ = ⌈2K_bal⌉₊ ≥ 2`; `p_min = λ₋(1+λ_c)^{−(d+1)}/(1+λ_c)`,
`s = √p_min`; `β = √(λ_c/(1+λ_c)) < 1`; `E = exp(2A₀Δ/((1−β)s))`; `C = 2 + 2A₀E(1+s⁻²)`.
Write `τ' = τ[z ↦ ¬τ z]`; the claim is `|M(τ) − M(τ')| ≤ Σ_{γ→z} C·truncRoute (msgW τ) C₀ γ`.
* **Case A: some pin at depth `≤ 2`.** Balance at the free root (`PinTree.root_mem`) puts every pin
  at depth `≤ 2K_bal ≤ C₀`, so every truncated route product is `1`; `|M| ≤ 1` (`pred_abs_le`) gives
  `|ΔM| ≤ 2 ≤ C·#occurrences`, and `ΔM = 0` without occurrences (`pinS_agree`).
* **Case B: every pin at depth `≥ 3`.** The root and its children are never deleted by a pin.
  - *Angle form* (`ang`, `ang_rec`): `y_v = artanh √p_v` satisfies `y_v = angA(act_v)(y ∘ children)`
    with `act_v = λ_v` at free sites and `0` at deleted ones (`tree_rec`, `SCRP.tanh_sq_angA`); and
    `msgW τ v j = tanh y_v · tanh y_{vj}` (`msgRow_eq`); free sites have `p_v ≥ p_min`
    (`occMsg_ge`: "Other nonzero probabilities there are uniformly positive").
  - *Changed nodes*: `S'` = the prefix-minimal parents of the occurrences of `z` (`minimal`). Off
    `S'` the two assignments delete the same sites (`pinS_agree`), so the two angle trees follow the
    same recursion there; `|S'| ≤ Δ` ("Infinitesimal changes come from at most `Δ` occurrences").
  - `core` (log-product stability): `rp_mvt` gives the intermediate tree `ys`; the deviation
    `|ys_v − y_v|` is at most `A₀ Σ_{σ∈S', v≤σ} β^{|σ|−|v|}` (`angA_lip`: "the incoming angular
    derivative from any one child is at most `β<1`"; `phi_child`: "bounded by a geometric series");
    on the first `|σ|+1−C₀` steps of the route to `σ ∈ S'` every vertex is unstopped, so
    `|tanh ys_v| ≤ tanh y_v · exp(|ys_v−y_v|/s)` (`tanh y_v ≥ s` at free vertices, `ys_v = 0` at
    deleted ones), and the product of these vertex factors is at most `E` (`phi_route`: "the
    logarithm of the product on the first steps changes by at most a constant"). The last steps cost
    at most `1` (`angDer ≤ 1`, `pathW_le_take`: "The last `C₀` steps cost only a constant").
  - *Observables*: the root marginal is `tanh² y_o` (2-Lipschitz, `cs_tanh_sq_lip`); for the
    neighbours, `marg_nbr` gives `|ΔM| ≤ |Δp_o| + Σᵢ|Δp_{[i]}|` (`pred_diff`), and `core` on the
    subtree of `[i]` (`SCAng.sub`, `unst_shift`) with the root edge factor
    `tanh y_o · tanh y_{[i]} ≥ s²` ("likewise for a neighbor observable after its bounded shift").
  - Each `σ ∈ S'` is the parent of an occurrence `γ`, and `σ.take (|σ|+1−C₀) = γ.take (|γ|−C₀)`.
Balance is used only in Case A; in Case B, `C₀ ≥ 2` suffices (the route to `σ` stops two edges
above the occurrence; the review numerics found that `C₀ = 1` fails).

Reused: `SCRP.angA`, `SCRP.angDer`, `SCRP.angDer_nonneg`, `SCRP.parOcc`, `SCRP.tanh_sq_angA`,
`SCRP.truncRoute`, `SCRP.truncRoute_nonneg`; `SCAng.pathW`, `pathW_cons`, `pathW_nil`, `pathW_mul`,
`pathW_nonneg`, `shift`, `PrefixFree`, `sub`, `mem_sub`, `sub_prefixFree`, `sum_split`;
`SCHeatDefs` (`pinS`, `predObs`, `msgW`, `msgRow`, `occMsg`, `marg`, `hcE_linObs`, `occMsg_nil`,
`PinTree.heat`, `msgW_nonneg`); `CritFPTAS.cs_compare`, `cs_tanh_nonneg`, `cs_tanh_sq_lip`
(`CritSSM`), `am_tanh_lip`, `am_A0` (`AngularMax`), `lamc_pos`; `SCClock.empty_mem_indepSets`;
`SCAn.Poisson.mem_indepSets_iff`; `CriticalCounting.angF`, `CriticalCounting.hasDerivAt_angF_line`;
the proof of `SCAng.root_lip` (adapted in `angF_lip_beta` with the sharper constant `β`); the
`α`-helpers of `SCHeatN_h11_alpha` (`prod_sech_pos`, `prod_sech_le_one`, `angA_nonneg`,
`angA_le_A0`, `angDer_le_one`, copied here since node files are not imported); Mathlib
`Real.artanh`, `Real.tanh_artanh`, `Real.tanh_injective`, `geom_sum_Ico_le_of_lt_one`,
`Finset.sum_image_le_of_nonneg`, `Set.abs_sub_left_of_mem_uIcc`, `List.prefix_concat_iff`,
`List.prefix_cons_iff`, `List.IsPrefix.eq_of_length`, `List.take_concat_get'`, `Nat.le_ceil`.

Helpers live in the namespace `CritFPTAS.SCHeat.H12F` (node prefix, §11.2).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

namespace H12F

/-! ### Route products -/

section PathW

variable {α : Type*}

/-- Route monotonicity: `0 ≤ a ≤ b` on the edges of the route gives `pathW a u ≤ pathW b u`. -/
lemma pathW_le_route : ∀ (a b : List α → α → ℝ) (u : List α),
    (∀ t (ht : t < u.length), 0 ≤ a (u.take t) u[t] ∧ a (u.take t) u[t] ≤ b (u.take t) u[t]) →
    0 ≤ pathW a u ∧ pathW a u ≤ pathW b u := by
  intro a b u
  induction u generalizing a b with
  | nil => intro _; simp
  | cons i u ih =>
    intro h
    rw [pathW_cons, pathW_cons]
    have h0 : 0 ≤ a [] i ∧ a [] i ≤ b [] i := h 0 (by simp)
    have h1 := ih (shift a i) (shift b i) (fun t ht => by
      have := h (t + 1) (by simp; omega)
      simpa [shift, List.take_succ_cons] using this)
    exact ⟨mul_nonneg h0.1 h1.1, mul_le_mul h0.2 h1.2 h1.1 (h0.1.trans h0.2)⟩

/-- Route products of weights in `[0,1]` decrease along prefixes. -/
lemma pathW_le_take {ν : List α → α → ℝ} (h0 : ∀ γ i, 0 ≤ ν γ i) (h1 : ∀ γ i, ν γ i ≤ 1) :
    ∀ (u : List α) (m : ℕ), pathW ν u ≤ pathW ν (u.take m) := by
  intro u
  induction u generalizing ν with
  | nil => intro m; simp
  | cons i u ih =>
    intro m
    cases m with
    | zero =>
      simp only [List.take_zero, pathW_nil, pathW_cons]
      have hp : pathW (shift ν i) u ≤ 1 := by
        have := ih (ν := shift ν i) (fun γ j => h0 _ j) (fun γ j => h1 _ j) 0
        simpa using this
      have := h0 [] i
      have := h1 [] i
      have : 0 ≤ pathW (shift ν i) u := pathW_nonneg (fun γ j => h0 _ j) u
      nlinarith
    | succ m =>
      rw [List.take_succ_cons, pathW_cons, pathW_cons]
      exact mul_le_mul_of_nonneg_left (ih (ν := shift ν i) (fun γ j => h0 _ j)
        (fun γ j => h1 _ j) m) (h0 [] i)

/-- Vertex weights along a route. -/
lemma pathW_vertex : ∀ (g : List α → ℝ) (u : List α),
    pathW (fun v _ => g v) u = ∏ t ∈ range u.length, g (u.take t) := by
  intro g u
  induction u generalizing g with
  | nil => simp
  | cons i u ih =>
    rw [pathW_cons, List.length_cons, prod_range_succ']
    have hs : shift (fun (v : List α) (_ : α) => g v) i = fun v _ => (fun w => g (i :: w)) v := rfl
    rw [hs, ih (fun w => g (i :: w)), mul_comm]
    simp [List.take_succ_cons]

/-- Child-vertex weights along a route. -/
lemma pathW_vertex_succ : ∀ (g : List α → ℝ) (u : List α),
    pathW (fun v j => g (v ++ [j])) u = ∏ t ∈ range u.length, g (u.take (t + 1)) := by
  intro g u
  induction u generalizing g with
  | nil => simp
  | cons i u ih =>
    rw [pathW_cons, List.length_cons, prod_range_succ']
    have hs : shift (fun (v : List α) (j : α) => g (v ++ [j])) i =
        fun v j => (fun w => g (i :: w)) (v ++ [j]) := rfl
    rw [hs, ih (fun w => g (i :: w)), mul_comm]
    simp [List.take_succ_cons]

end PathW

/-! ### The potential `Φ(v) = Σ_{σ∈S, v ≤ σ} β^{|σ|−|v|}` -/

section Phi

variable {α : Type*} [DecidableEq α]

/-- The geometric potential of the stopped set `S` below `v`. -/
def phi (β : ℝ) (S : Finset (List α)) (v : List α) : ℝ :=
  ∑ σ ∈ S, if v <+: σ then β ^ (σ.length - v.length) else 0

lemma phi_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Finset (List α)) (v : List α) : 0 ≤ phi β S v :=
  sum_nonneg fun σ _ => by split_ifs <;> positivity

lemma one_le_phi {β : ℝ} (hβ : 0 ≤ β) {S : Finset (List α)} {v : List α} (hv : v ∈ S) :
    1 ≤ phi β S v := by
  unfold phi
  have := single_le_sum (f := fun σ => if v <+: σ then β ^ (σ.length - v.length) else 0)
    (fun σ _ => by split_ifs <;> positivity) hv
  simpa using this

/-- One step down: `β Σᵢ Φ(v i) ≤ Φ(v)`. -/
lemma phi_child [Fintype α] {β : ℝ} (hβ : 0 ≤ β) (S : Finset (List α)) (v : List α) :
    β * ∑ i, phi β S (v ++ [i]) ≤ phi β S v := by
  unfold phi
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun σ _ => ?_
  by_cases hex : ∃ i₀, v ++ [i₀] <+: σ
  · obtain ⟨i₀, hi₀⟩ := hex
    have hv : v <+: σ := (List.prefix_append v [i₀]).trans hi₀
    have hlen : v.length + 1 ≤ σ.length := by simpa using hi₀.length_le
    have hk : σ.length - v.length = (σ.length - (v ++ [i₀]).length) + 1 := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [sum_eq_single i₀]
    · rw [if_pos hi₀, if_pos hv, hk, pow_succ']
    · intro i _ hi
      have : ¬ v ++ [i] <+: σ := fun h => by
        have := (List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h hi₀ (by simp)) (by simp))
        simp at this
        exact hi this
      rw [if_neg this, mul_zero]
    · intro h; exact absurd (mem_univ i₀) h
  · push Not at hex
    rw [sum_eq_zero fun i _ => by rw [if_neg (hex i), mul_zero]]
    split_ifs <;> positivity

/-- The potential summed along a route is at most `|S|/(1−β)`. -/
lemma phi_route {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (S : Finset (List α)) (u : List α) :
    ∑ t ∈ range (u.length + 1), phi β S (u.take t) ≤ S.card / (1 - β) := by
  unfold phi
  rw [sum_comm]
  have hper : ∀ σ ∈ S, ∑ t ∈ range (u.length + 1),
      (if u.take t <+: σ then β ^ (σ.length - (u.take t).length) else 0) ≤ 1 / (1 - β) := by
    intro σ _
    have h1 : ∀ t ∈ range (u.length + 1),
        (if u.take t <+: σ then β ^ (σ.length - (u.take t).length) else 0) ≤
          (if t ≤ σ.length then β ^ (σ.length - t) else 0) := by
      intro t ht
      have htl : (u.take t).length = t := by
        rw [List.length_take]; have := mem_range.1 ht; omega
      by_cases hp : u.take t <+: σ
      · have : t ≤ σ.length := by have := hp.length_le; omega
        rw [if_pos hp, if_pos this, htl]
      · rw [if_neg hp]; split_ifs <;> positivity
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter]
    have h2 : ∑ t ∈ (range (u.length + 1)).filter (fun t => t ≤ σ.length), β ^ (σ.length - t) ≤
        ∑ t ∈ range (σ.length + 1), β ^ (σ.length - t) :=
      sum_le_sum_of_subset_of_nonneg (fun t ht => by
        rw [mem_filter] at ht; exact mem_range.2 (by omega)) (fun _ _ _ => by positivity)
    refine h2.trans ?_
    have h3 : ∑ t ∈ range (σ.length + 1), β ^ (σ.length - t) =
        ∑ j ∈ range (σ.length + 1), β ^ j := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      congr 1
      have := mem_range.1 hj
      omega
    rw [h3, range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := σ.length + 1) hβ0 hβ1
  calc ∑ σ ∈ S, ∑ t ∈ range (u.length + 1),
        (if u.take t <+: σ then β ^ (σ.length - (u.take t).length) else 0)
      ≤ ∑ σ ∈ S, 1 / (1 - β) := sum_le_sum hper
    _ = S.card / (1 - β) := by rw [sum_const, nsmul_eq_mul]; ring

end Phi

/-! ### The angle map: range, zero activity, Lipschitz constant `β = √(Λ/(1+Λ)) < 1` -/

section Angle

variable {α : Type*} [Fintype α]

lemma prod_sech_pos (y : α → ℝ) : 0 < ∏ i, (Real.cosh (y i))⁻¹ :=
  prod_pos fun _ _ => inv_pos.2 (Real.cosh_pos _)

lemma prod_sech_le_one (y : α → ℝ) : ∏ i, (Real.cosh (y i))⁻¹ ≤ 1 :=
  prod_le_one₀ (fun _ _ => (inv_pos.2 (Real.cosh_pos _)).le)
    (fun _ _ => inv_le_one_of_one_le₀ (Real.one_le_cosh _))

lemma angA_nonneg (lam : ℝ) (y : α → ℝ) : 0 ≤ angA lam y := by
  unfold angA
  rw [Real.arsinh_nonneg_iff]
  exact mul_nonneg (Real.sqrt_nonneg _) (prod_sech_pos y).le

lemma angA_le_A0 {d : ℕ} {lam : ℝ} (hl : lam ≤ lamc d) (y : α → ℝ) : angA lam y ≤ am_A0 d := by
  unfold angA am_A0
  refine Real.arsinh_le_arsinh.2 ?_
  calc Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹ ≤ Real.sqrt lam * 1 :=
        mul_le_mul_of_nonneg_left (prod_sech_le_one y) (Real.sqrt_nonneg _)
    _ = Real.sqrt lam := mul_one _
    _ ≤ Real.sqrt (lamc d) := Real.sqrt_le_sqrt hl

lemma angA_zero (y : α → ℝ) : angA 0 y = 0 := by
  unfold angA; simp

omit [Fintype α] in
lemma angDer_le_one (y : List α → ℝ) (γ : List α) (i : α) : angDer y γ i ≤ 1 := by
  unfold angDer
  rw [abs_mul]
  have h1 := (Real.abs_tanh_lt_one (y γ)).le
  have h2 := (Real.abs_tanh_lt_one (y (γ ++ [i]))).le
  nlinarith [abs_nonneg (Real.tanh (y γ)), abs_nonneg (Real.tanh (y (γ ++ [i])))]

end Angle

/-- **Lipschitz bound with constant `β < 1`** on `Fin k` (the proof of `SCAng.root_lip`, with the
sharper bound `S/√(1+S²) ≤ √(Λ/(1+Λ))` for `S = √λ∏sech ≤ √Λ`): heat.md (H12), "the incoming
angular derivative from any one child is at most `β<1`". -/
lemma angF_lip_beta {k : ℕ} {lam Λ : ℝ} (hl0 : 0 ≤ lam) (hlΛ : lam ≤ Λ) (z z' : Fin k → ℝ) :
    |CriticalCounting.angF lam z - CriticalCounting.angF lam z'| ≤
      Real.sqrt (Λ / (1 + Λ)) * ∑ i, |z i - z' i| := by
  have hΛ0 : 0 ≤ Λ := hl0.trans hlΛ
  set δ : Fin k → ℝ := fun i => z i - z' i with hδ
  set B := Real.sqrt (Λ / (1 + Λ)) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hφ := CriticalCounting.hasDerivAt_angF_line lam z' δ
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (B * ∑ i, |δ i|)) (B * ∑ i, |δ i|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (B * ∑ i, |δ i|)
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set P := ∏ i, (Real.cosh (z' i + r * δ i))⁻¹ with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
    have hP1 : P ≤ 1 := prod_le_one₀ (fun i _ => (inv_pos.2 (Real.cosh_pos _)).le)
      (fun i _ => inv_le_one_of_one_le₀ (Real.one_le_cosh _))
    set S := Real.sqrt lam * P with hSdef
    have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hP0
    have hS2 : S ^ 2 ≤ Λ := by
      rw [hSdef, mul_pow, Real.sq_sqrt hl0]
      have : P ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hR : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h1 : (Real.sqrt (1 + S ^ 2))⁻¹ * S ≤ B := by
      have e : (Real.sqrt (1 + S ^ 2))⁻¹ * S = Real.sqrt (S ^ 2 / (1 + S ^ 2)) := by
        rw [Real.sqrt_div (sq_nonneg S), Real.sqrt_sq hS0]; field_simp
      rw [e, hB]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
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
    exact mul_le_mul h1 htb (abs_nonneg _) hB0)
  simpa [hδ] using hcmp

/-- **Lipschitz bound with constant `β < 1`** on any finite alphabet (transport to `Fin k`). -/
lemma angA_lip {α : Type*} [Fintype α] {lam Λ : ℝ} (hl0 : 0 ≤ lam) (hlΛ : lam ≤ Λ)
    (z z' : α → ℝ) :
    |angA lam z - angA lam z'| ≤ Real.sqrt (Λ / (1 + Λ)) * ∑ i, |z i - z' i| := by
  set e := Fintype.equivFin α
  have hA : ∀ y : α → ℝ, angA lam y = CriticalCounting.angF lam (fun j => y (e.symm j)) := by
    intro y
    unfold angA CriticalCounting.angF
    rw [Equiv.prod_comp e.symm (fun i => (Real.cosh (y i))⁻¹)]
  have hs : ∑ i, |z i - z' i| = ∑ j, |z (e.symm j) - z' (e.symm j)| :=
    (Equiv.sum_comp e.symm (fun i => |z i - z' i|)).symm
  rw [hA z, hA z', hs]
  exact angF_lip_beta hl0 hlΛ _ _

/-! ### The core: log-product stability along the interpolation -/

section Core

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The edge weights `tanh(y_v) tanh(y_{vj})` of an angle tree (`= √(p_v p_{vj})` for messages). -/
def tw (y : List α → ℝ) : List α → α → ℝ := fun v j => Real.tanh (y v) * Real.tanh (y (v ++ [j]))

/-- **Core of (H12)** for two angle trees that follow the same recursion off a prefix-free set `S`
of changed nodes. heat.md (H12): "the incoming angular derivative from any one child is at most
`β<1`. Infinitesimal changes come from at most `Δ` occurrences of the label. Along the common
portion of any one route with the route to such an occurrence, the sum of angular changes is
bounded by a geometric series, and off it that occurrence has no effect. Hence the logarithm of the
product on the first steps changes by at most a constant." `rp_mvt` gives the intermediate tree
`ys`; the deviation `|ys_v − y_v|` is at most `Y Σ_{σ∈S, v≤σ} β^{|σ|−|v|}` (geometric series); on the
first `|σ|+1−C₀` steps of the route to `σ ∈ S` every vertex is unstopped, so
`|tanh ys_v| ≤ tanh y_v · exp(|ys_v−y_v|/s)` (`tanh y_v ≥ s` at live vertices, `ys_v = 0` at dead
ones), and the product of these factors along the route is at most `exp(2Y N/((1−β)s))`. -/
theorem core
    (H_rp_mvt : ∀ {α : Type} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
      (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
      (hSR : ∀ σ ∈ S, σ.length ≤ R)
      (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = angA (act γ) (fun i => y (γ ++ [i])))
      (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
      (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ),
      ∃ ys : List α → ℝ,
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
        (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
        |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ|)
    {Lc Y s : ℝ} (hLc : 0 ≤ Lc) (hY : 0 ≤ Y) (hs : 0 < s) {C₀ N R : ℕ} (hC₀ : 2 ≤ C₀)
    {act act' y y' : List α → ℝ} {S : Finset (List α)} (hS : PrefixFree S)
    (hSR : ∀ σ ∈ S, σ.length ≤ R) (hSN : S.card ≤ N)
    (hact0 : ∀ γ, 0 ≤ act γ) (hact1 : ∀ γ, act γ ≤ Lc)
    (hy : ∀ γ, y γ = angA (act γ) (fun i => y (γ ++ [i])))
    (hy' : ∀ γ, y' γ = angA (act' γ) (fun i => y' (γ ++ [i])))
    (hagree : ∀ γ, (∀ σ ∈ S, ¬ σ <+: γ) → act' γ = act γ)
    (hleaf : ∀ γ : List α, γ.length = R → y γ = y' γ)
    (hval : ∀ σ ∈ S, |y σ - y' σ| ≤ Y)
    (hpos : ∀ γ, (∀ σ ∈ S, ¬ σ <+: γ) → act γ ≠ 0 → s ≤ Real.tanh (y γ)) :
    |y [] - y' []| ≤ ∑ σ ∈ S, Y * Real.exp (2 * (Y * (N / (1 - Real.sqrt (Lc / (1 + Lc)))) / s)) *
      pathW (tw y) (σ.take (σ.length + 1 - C₀)) := by
  set β := Real.sqrt (Lc / (1 + Lc)) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβ1 : β < 1 := by
    rw [hβ, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith
  set D := Y * (N / (1 - β)) with hD
  have hy0 : ∀ γ, 0 ≤ y γ := fun γ => by rw [hy γ]; exact angA_nonneg _ _
  have htw0 : ∀ v j, 0 ≤ tw y v j := fun v j =>
    mul_nonneg (cs_tanh_nonneg (hy0 v)) (cs_tanh_nonneg (hy0 _))
  obtain ⟨ys, hys_rec, hys_leaf, hys_S, hmvt⟩ := H_rp_mvt R act y y' S hS hSR
    (fun γ _ _ => hy γ) (fun γ _ hγ => by rw [hy' γ, hagree γ hγ]) (fun γ hγ _ => hleaf γ hγ)
  -- the deviation at a changed node
  have hdevS : ∀ v ∈ S, |ys v - y v| ≤ Y * phi β S v := fun v hvS =>
    (Set.abs_sub_left_of_mem_uIcc (hys_S v hvS)).trans ((abs_sub_comm _ _).le.trans
      ((hval v hvS).trans (le_mul_of_one_le_right hY (one_le_phi hβ0 hvS))))
  -- the deviation: a geometric series
  have hdev : ∀ n : ℕ, ∀ v : List α, R - v.length = n → v.length ≤ R →
      (∀ σ ∈ S, σ <+: v → σ = v) → |ys v - y v| ≤ Y * phi β S v := by
    intro n
    induction n with
    | zero =>
      intro v hn hvR hv
      have hvl : v.length = R := by omega
      by_cases hvS : v ∈ S
      · exact hdevS v hvS
      · have hu : ∀ σ ∈ S, ¬ σ <+: v := fun σ hσ hp => hvS (hv σ hσ hp ▸ hσ)
        rw [hys_leaf v hvl hu, sub_self, abs_zero]
        exact mul_nonneg hY (phi_nonneg hβ0 S v)
    | succ n ih =>
      intro v hn hvR hv
      by_cases hvS : v ∈ S
      · exact hdevS v hvS
      · have hu : ∀ σ ∈ S, ¬ σ <+: v := fun σ hσ hp => hvS (hv σ hσ hp ▸ hσ)
        have hvl : v.length < R := by omega
        rw [hys_rec v hvl hu, hy v]
        refine (angA_lip (hact0 v) (hact1 v) _ _).trans ?_
        have hch : ∀ i, |ys (v ++ [i]) - y (v ++ [i])| ≤ Y * phi β S (v ++ [i]) := fun i =>
          ih (v ++ [i]) (by simp; omega) (by simp; omega) (fun σ hσ hp => by
            rcases List.prefix_concat_iff.1 hp with h | h
            · exact h
            · exact absurd h (hu σ hσ))
        calc β * ∑ i, |ys (v ++ [i]) - y (v ++ [i])| ≤ β * ∑ i, Y * phi β S (v ++ [i]) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hch i) hβ0
          _ = Y * (β * ∑ i, phi β S (v ++ [i])) := by rw [← mul_sum]; ring
          _ ≤ Y * phi β S v := mul_le_mul_of_nonneg_left (phi_child hβ0 S v) hY
  -- the vertex factor
  have hvert : ∀ v : List α, v.length < R → (∀ σ ∈ S, ¬ σ <+: v) →
      |Real.tanh (ys v)| ≤ Real.tanh (y v) * Real.exp (Y * phi β S v / s) := by
    intro v hvl hu
    have hty : 0 ≤ Real.tanh (y v) := cs_tanh_nonneg (hy0 v)
    have hφ0 : 0 ≤ Y * phi β S v := mul_nonneg hY (phi_nonneg hβ0 S v)
    by_cases ha : act v = 0
    · rw [hys_rec v hvl hu, ha, angA_zero, Real.tanh_zero, abs_zero]; positivity
    · have hsv := hpos v hu ha
      have hd := hdev (R - v.length) v rfl hvl.le (fun σ hσ hp => absurd hp (hu σ hσ))
      have h1 : |Real.tanh (ys v)| ≤ Real.tanh (y v) + Y * phi β S v := by
        have := am_tanh_lip (ys v) (y v)
        have h2 := abs_sub_abs_le_abs_sub (Real.tanh (ys v)) (Real.tanh (y v))
        rw [abs_of_nonneg hty] at h2
        linarith
      have h3 : Real.tanh (y v) + Y * phi β S v ≤
          Real.tanh (y v) * (1 + Y * phi β S v / s) := by
        rw [mul_add, mul_one]
        have : Y * phi β S v ≤ Real.tanh (y v) * (Y * phi β S v / s) := by
          rw [mul_div_assoc', le_div_iff₀ hs]
          nlinarith
        linarith
      have h4 : 1 + Y * phi β S v / s ≤ Real.exp (Y * phi β S v / s) := by
        have := Real.add_one_le_exp (Y * phi β S v / s); linarith
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h4 hty))
  -- the route bound
  have hroute : ∀ σ ∈ S, pathW (angDer ys) σ ≤
      Real.exp (2 * (D / s)) * pathW (tw y) (σ.take (σ.length + 1 - C₀)) := by
    intro σ hσ
    set u := σ.take (σ.length + 1 - C₀) with hu
    have hulen : u.length = σ.length + 1 - C₀ := by rw [hu, List.length_take]; omega
    have hvert_u : ∀ t, t ≤ u.length → 0 < u.length →
        (∀ σ' ∈ S, ¬ σ' <+: u.take t) ∧ (u.take t).length < R := by
      intro t ht hpos'
      have hσl : u.length < σ.length := by omega
      have hut : u.take t = σ.take t := by
        rw [hu, List.take_take]; congr 1; omega
      have htl : (σ.take t).length = t := by rw [List.length_take]; omega
      rw [hut]
      refine ⟨fun σ' hσ' hp => ?_, ?_⟩
      · have h1 : σ' = σ := hS σ' hσ' σ hσ (hp.trans (List.take_prefix t σ))
        have := hp.length_le
        rw [h1, htl] at this
        omega
      · rw [htl]; have := hSR σ hσ; omega
    set g : List α → ℝ := fun v => Real.exp (Y * phi β S v / s) with hg
    have hg0 : ∀ v, 0 ≤ g v := fun v => (Real.exp_pos _).le
    have h1 : pathW (angDer ys) σ ≤ pathW (angDer ys) u :=
      pathW_le_take (angDer_nonneg ys) (angDer_le_one ys) σ _
    have h2 : pathW (angDer ys) u ≤ pathW (fun v j => tw y v j * (g v * g (v ++ [j]))) u := by
      refine (pathW_le_route _ _ u (fun t ht => ?_)).2
      have hv1 := hvert_u t ht.le (by omega)
      have hv2 := hvert_u (t + 1) (by omega) (by omega)
      have hj : u.take t ++ [u[t]] = u.take (t + 1) := List.take_concat_get' u t ht
      refine ⟨angDer_nonneg _ _ _, ?_⟩
      have a1 := hvert (u.take t) hv1.2 hv1.1
      have a2 := hvert (u.take (t + 1)) hv2.2 hv2.1
      show |Real.tanh (ys (u.take t)) * Real.tanh (ys (u.take t ++ [u[t]]))| ≤
        Real.tanh (y (u.take t)) * Real.tanh (y (u.take t ++ [u[t]])) *
          (g (u.take t) * g (u.take t ++ [u[t]]))
      rw [abs_mul, hj]
      calc |Real.tanh (ys (u.take t))| * |Real.tanh (ys (u.take (t + 1)))|
          ≤ (Real.tanh (y (u.take t)) * g (u.take t)) *
              (Real.tanh (y (u.take (t + 1))) * g (u.take (t + 1))) :=
            mul_le_mul a1 a2 (abs_nonneg _)
              (mul_nonneg (cs_tanh_nonneg (hy0 _)) (hg0 _))
        _ = Real.tanh (y (u.take t)) * Real.tanh (y (u.take (t + 1))) *
              (g (u.take t) * g (u.take (t + 1))) := by ring
    have h3 : pathW (fun v j => tw y v j * (g v * g (v ++ [j]))) u =
        pathW (tw y) u * (pathW (fun v _ => g v) u * pathW (fun v j => g (v ++ [j])) u) := by
      rw [pathW_mul (fun v _ => g v) (fun v j => g (v ++ [j])), pathW_mul]
    have hsum := phi_route hβ0 hβ1 S u
    have hSN' : (S.card : ℝ) / (1 - β) ≤ N / (1 - β) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hSN) (by linarith)
    have hsum' : ∑ t ∈ range (u.length + 1), Y * phi β S (u.take t) / s ≤ D / s := by
      rw [← sum_div, ← mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum.trans hSN') hY) hs.le
    have hterm0 : ∀ t, 0 ≤ Y * phi β S (u.take t) / s := fun t =>
      div_nonneg (mul_nonneg hY (phi_nonneg hβ0 S _)) hs.le
    have h4 : pathW (fun v _ => g v) u ≤ Real.exp (D / s) := by
      rw [pathW_vertex, hg]
      simp only
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 (le_trans ?_ hsum')
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ _))
        (fun t _ _ => hterm0 t)
    have h5 : pathW (fun v j => g (v ++ [j])) u ≤ Real.exp (D / s) := by
      rw [pathW_vertex_succ, hg]
      simp only
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.2 (le_trans ?_ hsum')
      rw [sum_range_succ' (fun t => Y * phi β S (u.take t) / s)]
      have := hterm0 0
      linarith
    have hP0 : 0 ≤ pathW (tw y) u := pathW_nonneg htw0 u
    calc pathW (angDer ys) σ ≤ pathW (tw y) u *
          (pathW (fun v _ => g v) u * pathW (fun v j => g (v ++ [j])) u) := by
          rw [← h3]; exact h1.trans h2
      _ ≤ pathW (tw y) u * (Real.exp (D / s) * Real.exp (D / s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 (pathW_nonneg (fun v j => hg0 _) u)
            (Real.exp_pos _).le) hP0
      _ = Real.exp (2 * (D / s)) * pathW (tw y) u := by
          rw [← Real.exp_add, two_mul]; ring
  calc |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ| := hmvt
    _ ≤ ∑ σ ∈ S, Y * Real.exp (2 * (D / s)) * pathW (tw y) (σ.take (σ.length + 1 - C₀)) :=
        sum_le_sum fun σ hσ => by
          calc pathW (angDer ys) σ * |y σ - y' σ|
              ≤ (Real.exp (2 * (D / s)) * pathW (tw y) (σ.take (σ.length + 1 - C₀))) * Y :=
                mul_le_mul (hroute σ hσ) (hval σ hσ) (abs_nonneg _)
                  (mul_nonneg (Real.exp_pos _).le (pathW_nonneg htw0 _))
            _ = _ := by ring

end Core

/-! ### Messages in angle form -/

section Msg

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The frozen statement `tree_rec` at universe `Type` (abbreviation used by the helpers only; the
main theorem takes the verbatim statement). -/
abbrev TreeRecStmt : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
    occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0

lemma wt_nonneg {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 ≤ lam v)
    (I : Cfg T) : 0 ≤ wt T lam I :=
  prod_nonneg fun v hv => hlam v (((mem_indepSets_iff (treeG α)).1 I.2).1 hv)

lemma hcZ_pos {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 ≤ lam v) :
    0 < hcZ T lam := by
  have h0 : (∅ : Finset (List α)) ∈ indepSets (treeG α) T :=
    SCClock.empty_mem_indepSets (G := treeG α) T
  have hle := single_le_sum (f := fun I : Cfg T => wt T lam I)
    (fun I _ => wt_nonneg hlam I) (mem_univ (⟨∅, h0⟩ : Cfg T))
  have hw : wt T lam ⟨∅, h0⟩ = 1 := by simp [wt, hcWt]
  unfold hcZ
  linarith

/-- Marginals are probabilities. -/
lemma marg_mem {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 ≤ lam v)
    (x : List α) : 0 ≤ marg T lam x ∧ marg T lam x ≤ 1 := by
  have hZ := hcZ_pos hlam
  unfold marg hcE
  have hind : ∀ J : Finset (List α), 0 ≤ ind x J ∧ ind x J ≤ 1 := fun J => by
    unfold ind; split_ifs <;> norm_num
  have h1 : 0 ≤ ∑ I : Cfg T, wt T lam I * ind x I.1 :=
    sum_nonneg fun I _ => mul_nonneg (wt_nonneg hlam I) (hind _).1
  have h2 : ∑ I : Cfg T, wt T lam I * ind x I.1 ≤ hcZ T lam := by
    unfold hcZ
    exact sum_le_sum fun I _ => by
      have := wt_nonneg hlam I
      have := hind I.1
      nlinarith
  exact ⟨div_nonneg h1 hZ.le, (div_le_one hZ).2 h2⟩

lemma occMsg_mem {T : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ T, 0 ≤ lam v)
    (v : List α) : 0 ≤ occMsg T lam v ∧ occMsg T lam v ≤ 1 :=
  marg_mem (fun u hu => hlam u (mem_filter.1 hu).1) v

lemma parOcc_le {lam L : ℝ} (hl0 : 0 ≤ lam) (hlL : lam ≤ L) {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) : 0 ≤ parOcc lam p ∧ parOcc lam p ≤ L / (1 + L) := by
  have hQ0 : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => by linarith [hp1 i]
  have hQ1 : ∏ i, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [hp1 i]) (fun i _ => by linarith [hp0 i])
  have hx0 : 0 ≤ lam * ∏ i, (1 - p i) := mul_nonneg hl0 hQ0
  have hxL : lam * ∏ i, (1 - p i) ≤ L := by nlinarith
  unfold parOcc
  refine ⟨div_nonneg hx0 (by linarith), ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma parOcc_ge {d : ℕ} {lam lamLo L : ℝ} (hL : 0 ≤ L) (hlo0 : 0 ≤ lamLo) (hlo : lamLo ≤ lam)
    (hlL : lam ≤ L) (hα : Fintype.card α ≤ d + 1) {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ L / (1 + L)) :
    lamLo * (1 / (1 + L)) ^ (d + 1) / (1 + L) ≤ parOcc lam p := by
  have hL1 : 0 < 1 + L := by linarith
  have hc : ∀ i, 1 / (1 + L) ≤ 1 - p i := fun i => by
    have : 1 - L / (1 + L) = 1 / (1 + L) := by field_simp; ring
    linarith [hp1 i]
  have hb0 : 0 ≤ 1 / (1 + L) := by positivity
  have hb1 : 1 / (1 + L) ≤ 1 := by rw [div_le_one hL1]; linarith
  have hQ : (1 / (1 + L)) ^ (d + 1) ≤ ∏ i, (1 - p i) := by
    calc (1 / (1 + L)) ^ (d + 1) ≤ (1 / (1 + L)) ^ (Fintype.card α) :=
          pow_le_pow_of_le_one hb0 hb1 hα
      _ = ∏ _i : α, (1 / (1 + L)) := by rw [prod_const, card_univ]
      _ ≤ ∏ i, (1 - p i) := prod_le_prod₀ (fun i _ => hb0) (fun i _ => hc i)
  have hp1' : ∀ i, p i ≤ 1 := fun i => (hp1 i).trans (by rw [div_le_one hL1]; linarith)
  have hQ1 : ∏ i, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [hp1' i]) (fun i _ => by linarith [hp0 i])
  have hQ0 : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => by linarith [hp1' i]
  have hx : lamLo * (1 / (1 + L)) ^ (d + 1) ≤ lam * ∏ i, (1 - p i) :=
    mul_le_mul hlo hQ (by positivity) (hlo0.trans hlo)
  have hxL : lam * ∏ i, (1 - p i) ≤ L := by nlinarith
  have hx0 : 0 ≤ lam * ∏ i, (1 - p i) := mul_nonneg (hlo0.trans hlo) hQ0
  unfold parOcc
  calc lamLo * (1 / (1 + L)) ^ (d + 1) / (1 + L) ≤ lam * (∏ i, (1 - p i)) / (1 + L) :=
        div_le_div_of_nonneg_right hx hL1.le
    _ ≤ lam * (∏ i, (1 - p i)) / (1 + lam * ∏ i, (1 - p i)) :=
        div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)

/-- The angle form of the messages, `y_v = artanh √p_v` (heat.md (H4): "the angle
`Y = artanh √p`"). -/
def ang (T : Finset (List α)) (lam : List α → ℝ) (v : List α) : ℝ :=
  Real.artanh (Real.sqrt (occMsg T lam v))

/-- The activity of the angle recursion: `λ_v` at a free site, `0` at a deleted one. -/
def actT (T : Finset (List α)) (lam : List α → ℝ) (v : List α) : ℝ := if v ∈ T then lam v else 0

variable (H : TreeRecStmt) {d : ℕ} (hd : 2 ≤ d) {T : Finset (List α)} {lam : List α → ℝ}
  (hlam0 : ∀ v ∈ T, 0 ≤ lam v) (hlamc : ∀ v ∈ T, lam v ≤ lamc d)
include H hd hlam0 hlamc

lemma occMsg_le_beta (v : List α) : occMsg T lam v ≤ lamc d / (1 + lamc d) := by
  have hL := lamc_pos hd
  rw [H T lam hlam0 v]
  split_ifs with hv
  · exact (parOcc_le (hlam0 v hv) (hlamc v hv) (fun i => (occMsg_mem hlam0 _).1)
      (fun i => (occMsg_mem hlam0 _).2)).2
  · positivity

lemma sqrt_occMsg_mem (v : List α) :
    Real.sqrt (occMsg T lam v) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hL := lamc_pos hd
  have h1 := occMsg_le_beta H hd hlam0 hlamc v
  have h2 : lamc d / (1 + lamc d) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨by linarith [Real.sqrt_nonneg (occMsg T lam v)], ?_⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

lemma tanh_ang (v : List α) : Real.tanh (ang T lam v) = Real.sqrt (occMsg T lam v) :=
  Real.tanh_artanh (sqrt_occMsg_mem H hd hlam0 hlamc v)

lemma occMsg_eq (v : List α) : occMsg T lam v = Real.tanh (ang T lam v) ^ 2 := by
  rw [tanh_ang H hd hlam0 hlamc, Real.sq_sqrt (occMsg_mem hlam0 v).1]

omit H hd hlam0 hlamc in
lemma ang_nonneg (v : List α) : 0 ≤ ang T lam v := Real.artanh_nonneg (Real.sqrt_nonneg _)

/-- The angle recursion of the messages (heat.md §4: "the angle is
`arsinh(√λ_v∏ᵢ√(1−pᵢ))` on the unpinned children"; `tree_rec` and `SCRP.tanh_sq_angA`). -/
lemma ang_rec (v : List α) :
    ang T lam v = angA (actT T lam v) (fun i => ang T lam (v ++ [i])) := by
  by_cases hv : v ∈ T
  · have hrec := H T lam hlam0 v
    rw [if_pos hv] at hrec
    unfold actT
    rw [if_pos hv]
    have h1 : Real.tanh (angA (lam v) (fun i => ang T lam (v ++ [i]))) ^ 2 =
        Real.tanh (ang T lam v) ^ 2 := by
      rw [tanh_sq_angA (hlam0 v hv)]
      have : (fun i => Real.tanh (ang T lam (v ++ [i])) ^ 2) = fun i => occMsg T lam (v ++ [i]) :=
        funext fun i => (occMsg_eq H hd hlam0 hlamc _).symm
      rw [this, ← hrec, occMsg_eq H hd hlam0 hlamc]
    have h2 := (pow_left_inj₀ (cs_tanh_nonneg (angA_nonneg _ _)) (cs_tanh_nonneg (ang_nonneg v))
      two_ne_zero).1 h1
    exact (Real.tanh_injective h2).symm
  · have h0 : occMsg T lam v = 0 := by rw [H T lam hlam0 v, if_neg hv]
    unfold actT
    rw [if_neg hv, angA_zero]
    unfold ang
    rw [h0, Real.sqrt_zero, Real.artanh_zero]

lemma ang_le (v : List α) : ang T lam v ≤ am_A0 d := by
  rw [ang_rec H hd hlam0 hlamc v]
  refine angA_le_A0 ?_ _
  unfold actT
  split_ifs with hv
  · exact hlamc v hv
  · exact (lamc_pos hd).le

lemma ang_of_not_mem {v : List α} (hv : v ∉ T) : ang T lam v = 0 := by
  unfold ang
  rw [H T lam hlam0 v, if_neg hv, Real.sqrt_zero, Real.artanh_zero]

/-- The (C5) edge weights of the messages are the angle edge weights. -/
lemma msgRow_eq (v : List α) (j : α) : msgRow T lam v j = tw (ang T lam) v j := by
  unfold msgRow tw
  rw [tanh_ang H hd hlam0 hlamc, tanh_ang H hd hlam0 hlamc,
    Real.sqrt_mul (occMsg_mem hlam0 v).1]

/-- Messages of free sites are uniformly positive (heat.md (H12): "Other nonzero probabilities
there are uniformly positive"). -/
lemma occMsg_ge {lamLo : ℝ} (hlo0 : 0 ≤ lamLo) (hlo : ∀ v ∈ T, lamLo ≤ lam v)
    (hα : Fintype.card α ≤ d + 1) {v : List α} (hv : v ∈ T) :
    lamLo * (1 / (1 + lamc d)) ^ (d + 1) / (1 + lamc d) ≤ occMsg T lam v := by
  rw [H T lam hlam0 v, if_pos hv]
  exact parOcc_ge (lamc_pos hd).le hlo0 (hlo v hv) (hlamc v hv) hα
    (fun i => (occMsg_mem hlam0 _).1) (fun i => occMsg_le_beta H hd hlam0 hlamc _)

end Msg

/-! ### The changed nodes: minimal parents of the occurrences -/

section Stop

variable {α : Type*} [DecidableEq α]

/-- The minimal elements of a finite set of words under the prefix order. -/
def minimal (A : Finset (List α)) : Finset (List α) :=
  A.filter (fun a => ∀ a' ∈ A, a' <+: a → a' = a)

lemma minimal_subset (A : Finset (List α)) : minimal A ⊆ A := filter_subset _ _

lemma minimal_prefixFree (A : Finset (List α)) : PrefixFree (minimal A) := fun a ha b hb hab =>
  (mem_filter.1 hb).2 a (mem_filter.1 ha).1 hab

lemma exists_minimal {A : Finset (List α)} {a : List α} (ha : a ∈ A) :
    ∃ m ∈ minimal A, m <+: a := by
  have hne : (A.filter (· <+: a)).Nonempty := ⟨a, mem_filter.2 ⟨ha, List.prefix_refl a⟩⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image _ List.length hne
  rw [mem_filter] at hm
  refine ⟨m, mem_filter.2 ⟨hm.1, fun a' ha' hp => ?_⟩, hm.2⟩
  have h1 := hmin a' (mem_filter.2 ⟨ha', hp.trans hm.2⟩)
  exact hp.eq_of_length (le_antisymm hp.length_le h1)

/-- Off the parents of the occurrences of `z`, the free sites do not depend on the spin of `z`. -/
lemma pinS_agree [Fintype α] {Z : Type*} [DecidableEq Z] (S P : Finset (List α))
    (lab : List α → Z) (τ : Z → Bool) (z : Z) (b : Bool) {v : List α}
    (hv : v ∉ (P.filter (fun γ => lab γ = z)).image List.dropLast) :
    v ∈ pinS S P lab (Function.update τ z b) ↔ v ∈ pinS S P lab τ := by
  unfold pinS
  simp only [mem_filter]
  refine and_congr_right fun _ => forall₂_congr fun γ hγ => imp_congr_right fun hγv => ?_
  have hne : lab γ ≠ z := fun h => hv (mem_image.2 ⟨γ, mem_filter.2 ⟨hγ, h⟩, hγv⟩)
  rw [Function.update_of_ne hne]

/-- A word unstopped in the subtree of `[i]` is unstopped after prefixing `i`. -/
lemma unst_shift [Fintype α] {S' : Finset (List α)} (h0 : ([] : List α) ∉ S') {i : α}
    {γ : List α} (hγ : ∀ σ' ∈ sub S' i, ¬ σ' <+: γ) : ∀ σ ∈ S', ¬ σ <+: i :: γ := by
  intro σ hσ hp
  rcases List.prefix_cons_iff.1 hp with h | ⟨t, rfl, ht⟩
  · exact h0 (h ▸ hσ)
  · exact hγ t (mem_sub.2 hσ) ht

end Stop

/-! ### Predictions -/

section Pred

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The frozen statement `marg_nbr` at universe `Type` (abbreviation used by the helpers). -/
abbrev MargNbrStmt : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α),
    marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i]

lemma pred_abs_le {T : Finset (List α)} {lam : List α → ℝ} (h0 : ∀ v ∈ T, 0 ≤ lam v)
    {a0 : ℝ} {w : α → ℝ} (hw : |a0| + ∑ i, |w i| ≤ 1) : |hcE T lam (linObs a0 w)| ≤ 1 := by
  rw [hcE_linObs]
  refine (abs_add_le _ _).trans ?_
  have h1 : |a0 * marg T lam []| ≤ |a0| := by
    rw [abs_mul, abs_of_nonneg (marg_mem h0 []).1]
    nlinarith [abs_nonneg a0, (marg_mem h0 []).2]
  have h2 : |∑ i, w i * marg T lam [i]| ≤ ∑ i, |w i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (marg_mem h0 _).1]
      nlinarith [abs_nonneg (w i), (marg_mem h0 [i]).2])
  linarith

/-- The change of a root/neighbour prediction is at most the change of the root marginal plus the
changes of the neighbour messages (heat.md (H11): "A linear neighbor observable costs a constant by
splitting the edge into two directed conditional probabilities"; `marg_nbr`). -/
lemma pred_diff (H : MargNbrStmt) {T T' : Finset (List α)} {lam : List α → ℝ}
    (h0 : ∀ v ∈ T, 0 ≤ lam v) (h0' : ∀ v ∈ T', 0 ≤ lam v) {a0 : ℝ} {w : α → ℝ}
    (hw : |a0| + ∑ i, |w i| ≤ 1) :
    |hcE T lam (linObs a0 w) - hcE T' lam (linObs a0 w)| ≤
      |marg T lam [] - marg T' lam []| + ∑ i, |occMsg T lam [i] - occMsg T' lam [i]| := by
  rw [hcE_linObs, hcE_linObs]
  simp only [H T lam h0, H T' lam h0']
  set m := marg T lam []
  set m' := marg T' lam []
  have hm := marg_mem h0 []
  have hwi : ∀ i, |w i| ≤ 1 := fun i =>
    (single_le_sum (fun j _ => abs_nonneg (w j)) (mem_univ i)).trans (by linarith [abs_nonneg a0])
  have hrow : ∀ i, |w i * ((1 - m) * occMsg T lam [i]) - w i * ((1 - m') * occMsg T' lam [i])| ≤
      |w i| * |m - m'| + |occMsg T lam [i] - occMsg T' lam [i]| := by
    intro i
    set q := occMsg T lam [i]
    set q' := occMsg T' lam [i]
    have hq' := occMsg_mem h0' [i]
    rw [← mul_sub, abs_mul]
    have e : (1 - m) * q - (1 - m') * q' = (1 - m) * (q - q') + (m' - m) * q' := by ring
    have h1 : |(1 - m) * q - (1 - m') * q'| ≤ |q - q'| + |m - m'| := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hm.2] : 0 ≤ 1 - m), abs_of_nonneg hq'.1,
        abs_sub_comm m' m]
      nlinarith [abs_nonneg (q - q'), abs_nonneg (m - m'), hm.1]
    calc |w i| * |(1 - m) * q - (1 - m') * q'| ≤ |w i| * (|q - q'| + |m - m'|) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |w i| * |m - m'| + |q - q'| := by
          nlinarith [hwi i, abs_nonneg (w i), abs_nonneg (q - q'), abs_nonneg (m - m')]
  have e : a0 * m + ∑ i, w i * ((1 - m) * occMsg T lam [i]) -
      (a0 * m' + ∑ i, w i * ((1 - m') * occMsg T' lam [i])) =
      a0 * (m - m') + ∑ i, (w i * ((1 - m) * occMsg T lam [i]) -
        w i * ((1 - m') * occMsg T' lam [i])) := by
    rw [sum_sub_distrib]; ring
  rw [e]
  calc |a0 * (m - m') + ∑ i, (w i * ((1 - m) * occMsg T lam [i]) -
        w i * ((1 - m') * occMsg T' lam [i]))|
      ≤ |a0 * (m - m')| + ∑ i, (|w i| * |m - m'| + |occMsg T lam [i] - occMsg T' lam [i]|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hrow i)))
    _ = (|a0| + ∑ i, |w i|) * |m - m'| + ∑ i, |occMsg T lam [i] - occMsg T' lam [i]| := by
        rw [sum_add_distrib, ← sum_mul, abs_mul]; ring
    _ ≤ 1 * |m - m'| + ∑ i, |occMsg T lam [i] - occMsg T' lam [i]| :=
        add_le_add_left (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) _
    _ = _ := by rw [one_mul]

end Pred

end H12F

open H12F in
/-- **(H12), flip bound at one common assignment** (node `h12_flip`; verbatim restatement of the
frozen statement `SCHeatNodes.lean:475`), from the frozen statements `SCRP.rp_mvt`, `tree_rec` and
`marg_nbr` (hypotheses `H_rp_mvt`, `H_tree_rec`, `H_marg_nbr`, verbatim at universe `Type`).
heat.md (H12): "At one common assignment the absolute single-site changes of the prediction admit
weights `T_γ` on occurrences with `|Δ_zM|≤Σ_{γ→z}T_γ` … on a route to a level-`k` terminal take the
product of absolute angular derivatives at the common assignment down to `k−C₀`, with a bounded
final factor." `C₀ = ⌈2K_bal⌉₊`, `C = 2 + 2A₀E(1+s⁻²)`. -/
theorem h12_flip_proof
    (H_rp_mvt : ∀ {α : Type} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
      (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
      (hSR : ∀ σ ∈ S, σ.length ≤ R)
      (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = angA (act γ) (fun i => y (γ ++ [i])))
      (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
      (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ),
      ∃ ys : List α → ℝ,
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
        (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
        |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ|)
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_marg_nbr : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α),
      marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i])
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ, ∃ (C₀ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → MultBound Δ P lab →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ (τ : Z → Bool) (z : Z),
          |predObs S P lab lam (Function.update τ z true) a0 w -
              predObs S P lab lam (Function.update τ z false) a0 w| ≤
            ∑ γ ∈ P.filter (fun γ => lab γ = z), C * truncRoute (msgW S P lab lam τ) C₀ γ := by
  intro Kbal hK Δ
  have hLc := lamc_pos hd
  set pmin : ℝ := lamLo * (1 / (1 + lamc d)) ^ (d + 1) / (1 + lamc d) with hpmin
  have hpmin0 : 0 < pmin := by positivity
  set s : ℝ := Real.sqrt pmin with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpmin0
  set Y : ℝ := am_A0 d with hY
  have hY0 : 0 ≤ Y := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)
  set E : ℝ := Real.exp (2 * (Y * ((Δ : ℝ) / (1 - Real.sqrt (lamc d / (1 + lamc d)))) / s))
    with hE
  set K : ℝ := 2 * Y * E * (1 + 1 / s ^ 2) with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨⌈2 * Kbal⌉₊, 2 + K, by positivity, ?_⟩
  intro α _ _ Z _ S P lab lam hP hB hM a0 w hw τ z
  set C₀ := ⌈2 * Kbal⌉₊ with hC₀
  have hC₀2 : 2 ≤ C₀ := by
    have h := Nat.le_ceil (2 * Kbal)
    have : (2 : ℝ) ≤ (C₀ : ℝ) := by linarith
    exact_mod_cast this
  set O := P.filter (fun γ => lab γ = z) with hO
  set w' := msgW S P lab lam τ with hw'
  have htr0 : ∀ γ, 0 ≤ truncRoute w' C₀ γ := truncRoute_nonneg (msgW_nonneg S P lab lam τ) C₀
  set τ' := Function.update τ z (!τ z) with hτ'
  set T := pinS S P lab τ with hT
  set T' := pinS S P lab τ' with hT'
  have hHT := hP.heat lab τ
  have hHT' := hP.heat lab τ'
  have hlam0 : ∀ v ∈ T, 0 ≤ lam v := fun v hv => hlo.le.trans (hHT.lam_lo v hv)
  have hlam0' : ∀ v ∈ T', 0 ≤ lam v := fun v hv => hlo.le.trans (hHT'.lam_lo v hv)
  have hlamc : ∀ v ∈ T, lam v ≤ lamc d := hHT.lam_hi
  have hlamc' : ∀ v ∈ T', lam v ≤ lamc d := hHT'.lam_hi
  suffices key : |predObs S P lab lam τ a0 w - predObs S P lab lam τ' a0 w| ≤
      ∑ γ ∈ O, (2 + K) * truncRoute w' C₀ γ by
    cases hτz : τ z
    · have e1 : Function.update τ z false = τ := by
        rw [← hτz]; exact Function.update_eq_self z τ
      have e2 : Function.update τ z true = τ' := by rw [hτ', hτz]; rfl
      rw [e1, e2, abs_sub_comm]; exact key
    · have e1 : Function.update τ z true = τ := by
        rw [← hτz]; exact Function.update_eq_self z τ
      have e2 : Function.update τ z false = τ' := by rw [hτ', hτz]; rfl
      rw [e1, e2]; exact key
  have hpredT := pred_abs_le hlam0 hw
  have hpredT' := pred_abs_le hlam0' hw
  by_cases hA : ∃ γ ∈ P, γ.length ≤ 2
  · /- Case A: a pin at depth `≤ 2`. By balance every pin has depth `≤ 2K_bal ≤ C₀`, so every
    truncated route product is the empty product `1`. -/
    obtain ⟨γ₀, hγ₀, hγ₀l⟩ := hA
    have hall : ∀ γ ∈ P, γ.length ≤ C₀ := by
      intro γ hγ
      have := hB [] hP.root_mem γ hγ γ₀ hγ₀ List.nil_prefix List.nil_prefix
      simp only [List.length_nil, Nat.sub_zero] at this
      have h2 : (γ.length : ℝ) ≤ C₀ := by
        calc (γ.length : ℝ) ≤ Kbal * γ₀.length := this
          _ ≤ Kbal * 2 := mul_le_mul_of_nonneg_left (by exact_mod_cast hγ₀l) (by linarith)
          _ = 2 * Kbal := by ring
          _ ≤ C₀ := Nat.le_ceil _
      exact_mod_cast h2
    have htr1 : ∀ γ ∈ O, (2 + K) * truncRoute w' C₀ γ = 2 + K := fun γ hγ => by
      unfold truncRoute
      rw [Nat.sub_eq_zero_of_le (hall γ (mem_filter.1 hγ).1), List.take_zero, pathW_nil, mul_one]
    rw [sum_congr rfl htr1, sum_const, nsmul_eq_mul]
    by_cases hOe : O = ∅
    · have hTT : T' = T := by
        ext v
        exact pinS_agree S P lab τ z (!τ z) (by rw [← hO, hOe]; simp)
      unfold predObs
      rw [← hT, ← hT', hTT, sub_self, abs_zero]
      positivity
    · have h1 : (1 : ℝ) ≤ O.card := by exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 hOe)
      calc |predObs S P lab lam τ a0 w - predObs S P lab lam τ' a0 w|
          ≤ |predObs S P lab lam τ a0 w| + |predObs S P lab lam τ' a0 w| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hpredT hpredT'
        _ ≤ O.card * (2 + K) := by nlinarith
  · /- Case B: every pin has depth `≥ 3`; the root and its children are never deleted by a pin. -/
    push Not at hA
    have h3 : ∀ γ ∈ P, 3 ≤ γ.length := fun γ hγ => hA γ hγ
    set A := O.image List.dropLast with hAdef
    set S' := minimal A with hS'def
    have hS'A : S' ⊆ A := minimal_subset A
    have hS'pf : PrefixFree S' := minimal_prefixFree A
    have hA2 : ∀ a ∈ A, 2 ≤ a.length := by
      intro a ha
      obtain ⟨γ, hγ, rfl⟩ := mem_image.1 ha
      rw [List.length_dropLast]
      have := h3 γ (mem_filter.1 hγ).1
      omega
    have hnilS' : ([] : List α) ∉ S' := fun h => by have := hA2 _ (hS'A h); simp at this
    have hS'N : S'.card ≤ Δ := (card_le_card hS'A).trans (card_image_le.trans (hM z))
    set R := S.sup List.length + 1 with hR
    have hSR' : ∀ σ ∈ S', σ.length ≤ R := by
      intro σ hσ
      obtain ⟨γ, hγ, rfl⟩ := mem_image.1 (hS'A hσ)
      have := le_sup (f := List.length) (hP.pin_par γ (mem_filter.1 hγ).1).2
      omega
    have hdeep : ∀ v : List α, R ≤ v.length → v ∉ S := fun v hv hvS => by
      have := le_sup (f := List.length) hvS
      omega
    have hunst : ∀ v, (∀ σ ∈ S', ¬ σ <+: v) → v ∉ A := fun v hv hvA => by
      obtain ⟨m, hm, hmv⟩ := exists_minimal hvA
      exact hv m hm hmv
    have hagreeT : ∀ v, v ∉ A → (v ∈ T' ↔ v ∈ T) := fun v hv =>
      pinS_agree S P lab τ z (!τ z) hv
    -- the angle trees of the two assignments
    set y := ang T lam with hydef
    set y' := ang T' lam with hy'def
    set act := actT T lam with hactdef
    set act' := actT T' lam with hact'def
    have hy : ∀ γ, y γ = angA (act γ) (fun i => y (γ ++ [i])) :=
      ang_rec H_tree_rec hd hlam0 hlamc
    have hy' : ∀ γ, y' γ = angA (act' γ) (fun i => y' (γ ++ [i])) :=
      ang_rec H_tree_rec hd hlam0' hlamc'
    have hagree : ∀ γ, (∀ σ ∈ S', ¬ σ <+: γ) → act' γ = act γ := fun γ hγ => by
      have h := hagreeT γ (hunst γ hγ)
      simp only [hactdef, hact'def, actT]
      by_cases h1 : γ ∈ T
      · rw [if_pos h1, if_pos (h.2 h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (h.1 h2))]
    have hact0 : ∀ γ, 0 ≤ act γ := fun γ => by
      simp only [hactdef, actT]; split_ifs with h
      · exact hlam0 γ h
      · exact le_rfl
    have hact1 : ∀ γ, act γ ≤ lamc d := fun γ => by
      simp only [hactdef, actT]; split_ifs with h
      · exact hlamc γ h
      · exact hLc.le
    have hzero : ∀ γ : List α, R ≤ γ.length → y γ = 0 ∧ y' γ = 0 := fun γ hγ =>
      ⟨ang_of_not_mem H_tree_rec hd hlam0 hlamc (fun h => hdeep γ hγ (mem_filter.1 h).1),
        ang_of_not_mem H_tree_rec hd hlam0' hlamc' (fun h => hdeep γ hγ (mem_filter.1 h).1)⟩
    have hleaf : ∀ γ : List α, γ.length = R → y γ = y' γ := fun γ hγ => by
      rw [(hzero γ hγ.ge).1, (hzero γ hγ.ge).2]
    have hrange : ∀ v, (0 ≤ y v ∧ y v ≤ Y) ∧ (0 ≤ y' v ∧ y' v ≤ Y) := fun v =>
      ⟨⟨ang_nonneg v, ang_le H_tree_rec hd hlam0 hlamc v⟩,
        ⟨ang_nonneg v, ang_le H_tree_rec hd hlam0' hlamc' v⟩⟩
    have hval : ∀ σ ∈ S', |y σ - y' σ| ≤ Y := fun σ _ => by
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hrange σ
      rw [abs_le]; constructor <;> linarith
    have hpos : ∀ γ, (∀ σ ∈ S', ¬ σ <+: γ) → act γ ≠ 0 → s ≤ Real.tanh (y γ) := by
      intro γ _ hγ
      have hγT : γ ∈ T := by
        by_contra h
        exact hγ (by simp only [hactdef, actT]; rw [if_neg h])
      rw [hydef, tanh_ang H_tree_rec hd hlam0 hlamc]
      exact Real.sqrt_le_sqrt
        (occMsg_ge H_tree_rec hd hlam0 hlamc hlo.le hHT.lam_lo hP.card_le hγT)
    have htw : tw y = w' := by
      funext v j
      exact (msgRow_eq H_tree_rec hd hlam0 hlamc v j).symm
    have htw0 : ∀ v j, 0 ≤ tw y v j := fun v j => by rw [htw]; exact msgW_nonneg _ _ _ _ _ _ _
    set F : List α → ℝ := fun σ => pathW (tw y) (σ.take (σ.length + 1 - C₀)) with hF
    have hF0 : ∀ σ, 0 ≤ F σ := fun σ => pathW_nonneg htw0 _
    -- the root: `rp_mvt` and the log-product stability (`core`)
    have hroot : |y [] - y' []| ≤ ∑ σ ∈ S', Y * E * F σ :=
      core H_rp_mvt hLc.le hY0 hs0 hC₀2 hS'pf hSR' hS'N hact0 hact1 hy hy' hagree hleaf hval hpos
    -- the neighbours: `core` on the subtree of `[i]`, and the root factor `≥ s²`
    have hroot_unst : ∀ σ ∈ S', ¬ σ <+: [] := fun σ hσ hp =>
      hnilS' (List.prefix_nil.1 hp ▸ hσ)
    have hrT : ([] : List α) ∈ T := by
      refine mem_filter.2 ⟨hP.root_mem, fun γ hγ hγd => absurd hγd ?_⟩
      intro h
      have := congrArg List.length h
      rw [List.length_dropLast] at this
      have := h3 γ hγ
      simp at *
      omega
    have ha_root : act [] ≠ 0 := by
      simp only [hactdef, actT]
      rw [if_pos hrT]
      exact (hlo.trans_le (hP.lam_lo [] hP.root_mem)).ne'
    have hs1 : s ^ 2 ≤ 1 := by
      have h1 := hpos [] hroot_unst ha_root
      have h2 := Real.tanh_lt_one (y [])
      nlinarith
    have hnbr : ∀ i : α, |y [i] - y' [i]| ≤
        ∑ σ' ∈ sub S' i, Y * E * (1 / s ^ 2) * F (i :: σ') := by
      intro i
      have hiu : ∀ σ ∈ S', ¬ σ <+: [i] := fun σ hσ hp => by
        have h1 := hA2 σ (hS'A hσ)
        have h2 := hp.length_le
        simp at h2
        omega
      by_cases hai : act [i] = 0
      · have e1 : y [i] = 0 := by rw [hy [i], hai, angA_zero]
        have e2 : y' [i] = 0 := by rw [hy' [i], hagree [i] hiu, hai, angA_zero]
        rw [e1, e2, sub_self, abs_zero]
        exact sum_nonneg fun σ' _ => by have := hF0 (i :: σ'); positivity
      · have hsh := core H_rp_mvt hLc.le hY0 hs0 hC₀2 (N := Δ) (R := R)
          (act := fun γ => act (i :: γ)) (act' := fun γ => act' (i :: γ))
          (y := fun γ => y (i :: γ)) (y' := fun γ => y' (i :: γ)) (S := sub S' i)
          (sub_prefixFree hS'pf i)
          (fun σ' hσ' => by have := hSR' _ (mem_sub.1 hσ'); simp at this; omega)
          ((card_image_le.trans (card_filter_le _ _)).trans hS'N)
          (fun γ => hact0 _) (fun γ => hact1 _) (fun γ => hy (i :: γ)) (fun γ => hy' (i :: γ))
          (fun γ hγ => hagree _ (unst_shift hnilS' hγ))
          (fun γ hγ => by
            rw [(hzero (i :: γ) (by simp; omega)).1, (hzero (i :: γ) (by simp; omega)).2])
          (fun σ' hσ' => hval _ (mem_sub.1 hσ'))
          (fun γ hγ ha => hpos _ (unst_shift hnilS' hγ) ha)
        rw [← hE] at hsh
        refine hsh.trans (sum_le_sum fun σ' _ => ?_)
        have hedge : s ^ 2 ≤ tw y [] i := by
          rw [sq]
          exact mul_le_mul (hpos [] hroot_unst ha_root) (hpos [i] hiu hai) hs0.le
            (cs_tanh_nonneg (ang_nonneg _))
        have hshift : tw (fun γ => y (i :: γ)) = shift (tw y) i := rfl
        rw [hshift, mul_assoc (Y * E)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hs2 : 0 < s ^ 2 := by positivity
        simp only [hF]
        rcases Nat.eq_zero_or_pos ((i :: σ').length + 1 - C₀) with h0 | hpos'
        · have hn0 : σ'.length + 1 - C₀ = 0 := by simp at h0; omega
          rw [h0, hn0, List.take_zero, List.take_zero, pathW_nil, pathW_nil, mul_one,
            le_div_iff₀ hs2, one_mul]
          exact hs1
        · have e : (i :: σ').length + 1 - C₀ = (σ'.length + 1 - C₀) + 1 := by
            simp only [List.length_cons] at hpos' ⊢; omega
          rw [e, List.take_succ_cons, pathW_cons]
          have hp0 : 0 ≤ pathW (shift (tw y) i) (σ'.take (σ'.length + 1 - C₀)) :=
            pathW_nonneg (fun v j => htw0 _ _) _
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs2]
          calc pathW (shift (tw y) i) (σ'.take (σ'.length + 1 - C₀)) * s ^ 2
              ≤ pathW (shift (tw y) i) (σ'.take (σ'.length + 1 - C₀)) * tw y [] i :=
                mul_le_mul_of_nonneg_left hedge hp0
            _ = _ := mul_comm _ _
    -- the prediction change
    have hdiff := pred_diff H_marg_nbr hlam0 hlam0' hw (lam := lam)
    have hm : |marg T lam [] - marg T' lam []| ≤ 2 * |y [] - y' []| := by
      rw [← occMsg_nil, ← occMsg_nil, occMsg_eq H_tree_rec hd hlam0 hlamc,
        occMsg_eq H_tree_rec hd hlam0' hlamc']
      exact cs_tanh_sq_lip _ _
    have hq : ∀ i : α, |occMsg T lam [i] - occMsg T' lam [i]| ≤ 2 * |y [i] - y' [i]| := by
      intro i
      rw [occMsg_eq H_tree_rec hd hlam0 hlamc, occMsg_eq H_tree_rec hd hlam0' hlamc']
      exact cs_tanh_sq_lip _ _
    have htot : |predObs S P lab lam τ a0 w - predObs S P lab lam τ' a0 w| ≤
        ∑ σ ∈ S', K * F σ := by
      unfold predObs
      rw [← hT, ← hT']
      calc |hcE T lam (linObs a0 w) - hcE T' lam (linObs a0 w)|
          ≤ |marg T lam [] - marg T' lam []| + ∑ i, |occMsg T lam [i] - occMsg T' lam [i]| :=
            hdiff
        _ ≤ 2 * |y [] - y' []| + ∑ i, 2 * |y [i] - y' [i]| :=
            add_le_add hm (sum_le_sum fun i _ => hq i)
        _ ≤ 2 * ∑ σ ∈ S', Y * E * F σ +
              ∑ i, 2 * ∑ σ' ∈ sub S' i, Y * E * (1 / s ^ 2) * F (i :: σ') :=
            add_le_add (mul_le_mul_of_nonneg_left hroot (by norm_num))
              (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnbr i) (by norm_num))
        _ = ∑ σ ∈ S', 2 * (Y * E * F σ) + ∑ σ ∈ S', 2 * (Y * E * (1 / s ^ 2) * F σ) := by
            rw [mul_sum, sum_split hnilS' (fun σ => 2 * (Y * E * (1 / s ^ 2) * F σ))]
            congr 1
            exact sum_congr rfl fun i _ => by rw [mul_sum]
        _ = ∑ σ ∈ S', K * F σ := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun σ _ => by rw [hKdef]; ring
    have hFγ : ∀ γ ∈ O, F γ.dropLast = truncRoute w' C₀ γ := by
      intro γ hγ
      have hl := h3 γ (mem_filter.1 hγ).1
      simp only [hF, truncRoute, ← htw]
      congr 1
      rw [List.length_dropLast, List.dropLast_eq_take, List.take_take]
      congr 1
      omega
    calc |predObs S P lab lam τ a0 w - predObs S P lab lam τ' a0 w| ≤ ∑ σ ∈ S', K * F σ := htot
      _ ≤ ∑ σ ∈ A, K * F σ :=
          sum_le_sum_of_subset_of_nonneg hS'A (fun σ _ _ => mul_nonneg hK0 (hF0 σ))
      _ ≤ ∑ γ ∈ O, K * F γ.dropLast :=
          sum_image_le_of_nonneg (fun σ _ => mul_nonneg hK0 (hF0 σ))
      _ = ∑ γ ∈ O, K * truncRoute w' C₀ γ := sum_congr rfl fun γ hγ => by rw [hFγ γ hγ]
      _ ≤ ∑ γ ∈ O, (2 + K) * truncRoute w' C₀ γ :=
          sum_le_sum fun γ _ => mul_le_mul_of_nonneg_right (by linarith) (htr0 γ)


/-- The node `h12_flip` under the §11.2 naming convention (`CritFPTAS.SCHeat.N.<node>`). -/
theorem N.h12_flip
    (H_rp_mvt : ∀ {α : Type} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
      (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
      (hSR : ∀ σ ∈ S, σ.length ≤ R)
      (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = angA (act γ) (fun i => y (γ ++ [i])))
      (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
      (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ),
      ∃ ys : List α → ℝ,
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
        (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
        |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ|)
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_marg_nbr : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α),
      marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i])
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ, ∃ (C₀ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → MultBound Δ P lab →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ (τ : Z → Bool) (z : Z),
          |predObs S P lab lam (Function.update τ z true) a0 w -
              predObs S P lab lam (Function.update τ z false) a0 w| ≤
            ∑ γ ∈ P.filter (fun γ => lab γ = z), C * truncRoute (msgW S P lab lam τ) C₀ γ :=
  h12_flip_proof H_rp_mvt H_tree_rec H_marg_nbr hd hlo

end CritFPTAS.SCHeat
