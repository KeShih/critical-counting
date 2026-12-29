import CritFPTAS.SCHeatDefs2
import CritFPTAS.SCHeatN_h6_rep
import CritFPTAS.SCHeatN_h12_flip

/-!
# SC-HEAT node `path_lb` — proof (node file, v3 sub-node of `h2u`)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§14 plan,
§15.path_lb log). This file proves the frozen statement `CritFPTAS.SCHeat.path_lb` of
`SCHeatNodes2.lean:114` (v3), restated verbatim as the conclusion of
`CritFPTAS.SCHeat.N.path_lb` (alias `CritFPTAS.SCHeat.path_lb_proof`), from **two** of its
`may_assume` entries, taken as explicit hypotheses copied verbatim from `SCHeatNodes.lean`
(implicit `{d}`/`{lamLo}` written `∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo → …`):
* `H_h4a` = frozen `h4a` ((H4) first bound, `|H_v − 1| ≤ C/√(1+h)`),
* `H_c5_msg` = frozen `c5_msg` (the (C5) rows `d⁻¹Σᵢ(d·msgRow v i)^b ≤ 1`, `v ≠ []`).
The other entries (`tree_rec`, `h3`, `cfg_split`) are not needed. The file imports only the
sorry-free definitions module `SCHeatDefs2` and the sorry-free round-1 node files `SCHeatN_h6_rep`
and `SCHeatN_h12_flip`; it does **not** import `SCHeatNodes`/`SCHeatNodes2`. Sorry-free; no new
axioms.

## Proof (heat.md (H6): "Iterate and telescope the endpoint square roots … By (C5) the norm with
counting measure on level `h` is …")

Fix `b ∈ [2, ρ]` (`ρ` of `c5_msg`), a word `v`, `l ≥ |v|`, `h = l − |v|`.
* **Factor bound** (`path_lb_factor`): for `|u| < l`,
  `piF(u) ≤ p_u (1+3ε)^{d+3} ≤ p_u exp(3(d+3)C₄/√(l−|u|))`, `ε = C₄/√(l−|u|)`: `h4a` at `u` gives
  `sup H_u ≤ 1+ε`, `inf H_u ≥ 1−ε`; `h4a` at a free child `uk` (remaining height `l−|u|−1`) gives
  `sup H_{uk} ≤ 1+ε`; a non-free child has `H ≡ 1` (`H6R.Hrat_notMem`); `|α| ≤ d+1` slots. A
  non-free `u` has `p_u = 0 = piF(u)` (so a non-prefix-closed `S` is harmless). `piF ≥ 0`
  (`path_lb_piF_nonneg`).
* **Telescoping** (`path_lb_tele`): for messages `q_k ∈ [0,1]` along the route,
  `∏_{k<n} q_k ≤ ∏_{k<n−1} √(q_k q_{k+1})` (the two endpoint square roots are `≤ 1`; this avoids
  any lower bound on `p_s`). With `msgRow = √(p p')` the product of the messages at the inner
  route vertices `s|_t`, `|v| < t < l`, is at most the product of the `h−2` inner edge weights
  `msgRow(s|_t, ·)`, `|v| < t < l−1`, all at non-root vertices.
* **Level sum** (`SCRP.levelMass_le` on words `Fin h → α`, after `SCHeat.sum_level_le` on
  `s ↦ s.drop |v|`): edge weight `msgRow(v++γ, i)^b` on the inner edges, `1` on the first and the
  last edge. Row sums: `Σᵢ msgRow(x,i)^b ≤ d^{1−b}` (`c5_msg`, `x ≠ []`), and `≤ |α| ≤ d+1` on the
  two outer edges. Hence `Σ ≤ (d+1)²(d^{1−b})^{h−2} ≤ (d+1)²d^{2(b−1)}·d^{(1−b)h}`.
* **Correction product**: `Σ_{0<j<h} 3(d+3)C₄/√j ≤ 6(d+3)C₄√h` (`SCRP.sum_inv_sqrt_le`, pattern
  of `SCRP.rp_sqrt`); raised to `b`.
* Constant: `C = (d+1)²d^{2(b−1)} + 2b·3(d+3)C₄`.

Reused (exact names): `CritFPTAS.SCRP.levelMass_le`, `SCRP.sum_inv_sqrt_le` (`SCRP`);
`CritFPTAS.SCHeat.sum_level_le`, `msgRow_nonneg` (`SCHeatDefs`); `CritFPTAS.SCHeat.Hrat_le_Hsup`,
`Hinf_le_Hrat`, `Hinf_le_Hsup` (`SCHeatDefs2`); `CritFPTAS.SCHeat.H6R.occMsg_nonneg`,
`H6R.occMsg_le_one`, `H6R.occMsg_notMem`, `H6R.Hrat_notMem`, `H6R.Hrat_nonneg` (`SCHeatN_h6_rep`);
`CritFPTAS.SCHeat.H12F.pathW_vertex_succ` (`SCHeatN_h12_flip`); `CritFPTAS.SCAng.pathW`
(`SCAngTree`); Mathlib `Finset.prod_Ico_eq_prod_range`, `Finset.Ico_add_one_left_eq_Ioo`,
`Finset.sum_range_reflect`, `Finset.prod_filter`, `Finset.prod_image`, `Finset.prod_ite`,
`Finset.card_filter_add_card_filter_not`, `Finset.sup'_le`, `Finset.le_inf'`,
`Real.finsetProd_rpow`, `Real.mul_rpow`, `Real.rpow_mul_natCast`, `Real.exp_nat_mul`,
`Real.exp_mul`, `Real.exp_sum`, `Real.add_one_le_exp`; core `List.take_length_add_append`,
`List.dropLast_take`, `List.dropLast_concat`, `List.prefix_iff_eq_append`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat

/-! ### Scalar lemmas on sequences -/

/-- Telescoping invariant: `∏_{k≤n} q_k ≤ (∏_{k<n} √(q_k q_{k+1}))·√q_n` for `q ∈ [0,1]`. -/
lemma path_lb_tele_aux (q : ℕ → ℝ) (h0 : ∀ t, 0 ≤ q t) (h1 : ∀ t, q t ≤ 1) (n : ℕ) :
    ∏ k ∈ range (n + 1), q k ≤
      (∏ k ∈ range n, Real.sqrt (q k * q (k + 1))) * Real.sqrt (q n) := by
  induction n with
  | zero =>
    simp only [zero_add, prod_range_one, prod_range_zero, one_mul]
    calc q 0 = Real.sqrt (q 0) * Real.sqrt (q 0) := (Real.mul_self_sqrt (h0 0)).symm
      _ ≤ Real.sqrt (q 0) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (h1 0)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (q 0) := mul_one _
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ (fun k => Real.sqrt (q k * q (k + 1))),
      Real.sqrt_mul (h0 n)]
    have hs := Real.mul_self_sqrt (h0 (n + 1))
    calc (∏ k ∈ range (n + 1), q k) * q (n + 1)
        ≤ ((∏ k ∈ range n, Real.sqrt (q k * q (k + 1))) * Real.sqrt (q n)) * q (n + 1) :=
          mul_le_mul_of_nonneg_right ih (h0 _)
      _ = (∏ k ∈ range n, Real.sqrt (q k * q (k + 1))) *
            (Real.sqrt (q n) * Real.sqrt (q (n + 1))) * Real.sqrt (q (n + 1)) := by
          linear_combination
            (-((∏ k ∈ range n, Real.sqrt (q k * q (k + 1))) * Real.sqrt (q n))) * hs

/-- **Telescoping the endpoint square roots**: `∏_{k<n} q_k ≤ ∏_{k<n−1} √(q_k q_{k+1})` for
`q ∈ [0,1]`. -/
lemma path_lb_tele (q : ℕ → ℝ) (h0 : ∀ t, 0 ≤ q t) (h1 : ∀ t, q t ≤ 1) (n : ℕ) :
    ∏ k ∈ range n, q k ≤ ∏ k ∈ range (n - 1), Real.sqrt (q k * q (k + 1)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    refine (path_lb_tele_aux q h0 h1 n).trans ?_
    have hR : 0 ≤ ∏ k ∈ range n, Real.sqrt (q k * q (k + 1)) :=
      prod_nonneg fun k _ => Real.sqrt_nonneg _
    exact mul_le_of_le_one_right hR (Real.sqrt_le_one.2 (h1 n))

/-- The inner indices `1 ≤ t ≤ h − 2` of `range h`. -/
lemma path_lb_filter (h : ℕ) :
    (range h).filter (fun t => 1 ≤ t ∧ t + 2 ≤ h) = (range (h - 2)).image (· + 1) := by
  ext t
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨t - 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    omega

/-- A product over the inner indices. -/
lemma path_lb_prod_mid {M : Type*} [CommMonoid M] (Z : ℕ → M) (h : ℕ) :
    ∏ j ∈ range h, (if 1 ≤ j ∧ j + 2 ≤ h then Z j else 1) = ∏ k ∈ range (h - 2), Z (k + 1) := by
  rw [← prod_filter, path_lb_filter, prod_image (fun a _ b _ hab => by simpa using hab)]

/-- `Σ_{k<n} K/√(n−k) ≤ 2K√n` (`SCRP.sum_inv_sqrt_le`, reflected). -/
lemma path_lb_sum_sqrt {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ∑ k ∈ range n, K / Real.sqrt ((n - k : ℕ) : ℝ) ≤ 2 * K * Real.sqrt n := by
  have e : ∑ k ∈ range n, K / Real.sqrt ((n - k : ℕ) : ℝ) =
      K * ∑ j ∈ range n, 1 / Real.sqrt ((j : ℝ) + 1) := by
    rw [mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [show n - (n - 1 - j) = j + 1 by omega, mul_one_div, Nat.cast_add, Nat.cast_one]
  rw [e]
  have := sum_inv_sqrt_le n
  calc K * ∑ j ∈ range n, 1 / Real.sqrt ((j : ℝ) + 1) ≤ K * (2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left this hK
    _ = 2 * K * Real.sqrt n := by ring

/-- The product of the row bounds: `∏_{t<h} r_t ≤ (d+1)² d^{2(b−1)} d^{(1−b)h}`, with
`r_t = d^{1−b}` on the inner depths `1 ≤ t ≤ h−2` and `r_t = d+1` on the two outer depths. -/
lemma path_lb_prod_r {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 1 ≤ b) (h : ℕ) :
    ∏ t ∈ range h, (if 1 ≤ t ∧ t + 2 ≤ h then (d : ℝ) ^ (1 - b) else (d : ℝ) + 1) ≤
      ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * (b - 1)) * (d : ℝ) ^ ((1 - b) * (h : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hcard : ((range h).filter (fun t => 1 ≤ t ∧ t + 2 ≤ h)).card = h - 2 := by
    rw [path_lb_filter, card_image_of_injective _ (add_left_injective 1), card_range]
  have hcard' : ((range h).filter (fun t => ¬ (1 ≤ t ∧ t + 2 ≤ h))).card ≤ 2 := by
    have := card_filter_add_card_filter_not (s := range h) (fun t => 1 ≤ t ∧ t + 2 ≤ h)
    rw [hcard, card_range] at this
    omega
  rw [prod_ite, prod_const, prod_const, hcard]
  have hD : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hpow : ((d : ℝ) + 1) ^ ((range h).filter (fun t => ¬ (1 ≤ t ∧ t + 2 ≤ h))).card ≤
      ((d : ℝ) + 1) ^ 2 := pow_le_pow_right₀ hD hcard'
  have e1 : ((d : ℝ) ^ (1 - b)) ^ (h - 2) = (d : ℝ) ^ ((1 - b) * ((h - 2 : ℕ) : ℝ)) :=
    (Real.rpow_mul_natCast hd0.le _ _).symm
  have hh2 : (h : ℝ) ≤ ((h - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : h ≤ h - 2 + 2)
  have e2 : (d : ℝ) ^ ((1 - b) * ((h - 2 : ℕ) : ℝ)) ≤
      (d : ℝ) ^ (2 * (b - 1)) * (d : ℝ) ^ ((1 - b) * (h : ℝ)) := by
    rw [← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hh2)]
  rw [e1]
  refine (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd0.le _)).trans ?_
  calc (d : ℝ) ^ ((1 - b) * ((h - 2 : ℕ) : ℝ)) * ((d : ℝ) + 1) ^ 2
      ≤ ((d : ℝ) ^ (2 * (b - 1)) * (d : ℝ) ^ ((1 - b) * (h : ℝ))) * ((d : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
    _ = ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * (b - 1)) * (d : ℝ) ^ ((1 - b) * (h : ℝ)) := by ring

/-! ### The tree layer -/

section Tree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The vertex form of the route weight of the level sum below `v` at height `h`: at a word `δ`
(below `v`) of length `2 ≤ |δ| ≤ h − 1`, the powered (C5) edge weight
`√(p_{v++δ.dropLast} p_{v++δ})^b = msgRow(v ++ δ.dropLast, ·)^b` of the edge into `δ`; `1` on the
first and the last edge. -/
def path_lb_g (S : Finset (List α)) (lam : List α → ℝ) (v : List α) (h : ℕ) (b : ℝ)
    (δ : List α) : ℝ :=
  if 2 ≤ δ.length ∧ δ.length + 1 ≤ h then
    Real.sqrt (occMsg S lam (v ++ δ.dropLast) * occMsg S lam (v ++ δ)) ^ b
  else 1

lemma path_lb_g_nonneg (S : Finset (List α)) (lam : List α → ℝ) (v : List α) (h : ℕ) (b : ℝ)
    (δ : List α) : 0 ≤ path_lb_g S lam v h b δ := by
  unfold path_lb_g
  split_ifs
  · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  · exact zero_le_one

/-- The (H6) transfer factor is nonnegative (positive activities). -/
lemma path_lb_piF_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ x ∈ S, 0 < lam x)
    (l : ℕ) (u : List α) : 0 ≤ piF S lam l u := by
  have hsup0 : 0 ≤ Hsup S lam l u :=
    (H6R.Hrat_nonneg hlam l ∅ u).trans (Hrat_le_Hsup S lam (empty_subset _) u)
  have hmid : 0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by
    have := Hinf_le_Hsup S lam l u
    linarith
  unfold piF
  exact mul_nonneg (mul_nonneg (mul_nonneg (H6R.occMsg_nonneg hlam u)
    (prod_nonneg fun k _ => le_trans zero_le_one (le_max_left _ _))) hmid) hsup0

/-- **Factor bound**: `piF(u) ≤ p_u exp(3(d+3)C₄/√(l−|u|))` for `|u| < l`, from the (H4) first
bound `h4a` at `u` and at its free children (non-free children have `H ≡ 1`, a non-free `u` has
`p_u = 0`). -/
lemma path_lb_factor {d : ℕ} {lamLo : ℝ} (hlo : 0 < lamLo) {S : Finset (List α)}
    {lam : List α → ℝ} (hS : HeatTree d lamLo S lam) {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (h4 : ∀ (l : ℕ) (β : Finset (List α)), β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
      |Hrat S lam l β v - 1| ≤ C₄ / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    {l : ℕ} {u : List α} (hu : u.length < l) :
    piF S lam l u ≤ occMsg S lam u *
      Real.exp (3 * ((d : ℝ) + 3) * C₄ / Real.sqrt ((l - u.length : ℕ) : ℝ)) := by
  have hlam : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hS.lam_lo x hx)
  have hp0 : 0 ≤ occMsg S lam u := H6R.occMsg_nonneg hlam u
  by_cases huS : u ∈ S
  swap
  · unfold piF
    rw [H6R.occMsg_notMem huS]
    simp
  have hr1 : (1 : ℝ) ≤ ((l - u.length : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ l - u.length)
  set r : ℝ := ((l - u.length : ℕ) : ℝ) with hr
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 (by linarith)
  set e : ℝ := C₄ / Real.sqrt r with he
  have he0 : 0 ≤ e := div_nonneg hC₄ hsr.le
  have hHu : ∀ β ⊆ level S l, |Hrat S lam l β u - 1| ≤ e := fun β hβ =>
    (h4 l β hβ u huS hu.le).trans
      (div_le_div_of_nonneg_left hC₄ hsr (Real.sqrt_le_sqrt (by linarith)))
  have hHk : ∀ (k : α) (β : Finset (List α)), β ⊆ level S l →
      Hrat S lam l β (u ++ [k]) ≤ 1 + e := by
    intro k β hβ
    by_cases hk : u ++ [k] ∈ S
    · have hlen : (u ++ [k]).length = u.length + 1 := by simp
      have h1 := h4 l β hβ (u ++ [k]) hk (by rw [hlen]; omega)
      have hc : (1 : ℝ) + ((l - (u ++ [k]).length : ℕ) : ℝ) = r := by
        rw [hr, hlen, show l - u.length = (l - (u.length + 1)) + 1 by omega]
        push_cast
        ring
      rw [hc] at h1
      linarith [(abs_le.1 h1).2]
    · rw [H6R.Hrat_notMem hβ hk]
      linarith
  have hβ0 : (∅ : Finset (List α)) ⊆ level S l := empty_subset _
  have hsup_le : Hsup S lam l u ≤ 1 + e := by
    unfold Hsup
    exact sup'_le _ _ fun β hβ => by linarith [(abs_le.1 (hHu β (mem_powerset.1 hβ))).2]
  have hsup_ge : 1 - e ≤ Hsup S lam l u :=
    le_trans (by linarith [(abs_le.1 (hHu ∅ hβ0)).1]) (Hrat_le_Hsup S lam hβ0 u)
  have hinf_ge : 1 - e ≤ Hinf S lam l u := by
    unfold Hinf
    exact le_inf' _ _ fun β hβ => by linarith [(abs_le.1 (hHu β (mem_powerset.1 hβ))).1]
  have hslot : ∀ k : α, max 1 (Hsup S lam l (u ++ [k])) ≤ 1 + e := fun k => by
    refine max_le (by linarith) ?_
    unfold Hsup
    exact sup'_le _ _ fun β hβ => hHk k β (mem_powerset.1 hβ)
  set X : ℝ := 1 + 3 * e with hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hprod : ∏ k, max 1 (Hsup S lam l (u ++ [k])) ≤ X ^ Fintype.card α := by
    calc ∏ k, max 1 (Hsup S lam l (u ++ [k])) ≤ ∏ _k : α, X :=
          prod_le_prod₀ (fun k _ => le_trans zero_le_one (le_max_left _ _))
            (fun k _ => (hslot k).trans (by linarith))
      _ = X ^ Fintype.card α := by rw [prod_const, card_univ]
  have hsup0 : 0 ≤ Hsup S lam l u :=
    (H6R.Hrat_nonneg hlam l ∅ u).trans (Hrat_le_Hsup S lam hβ0 u)
  have hmid0 : 0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by
    have := Hinf_le_Hsup S lam l u
    linarith
  have hmid : 2 * Hsup S lam l u - Hinf S lam l u ≤ X := by linarith
  have hsupX : Hsup S lam l u ≤ X := by linarith
  have hexp : X ≤ Real.exp (3 * e) := by
    have := Real.add_one_le_exp (3 * e)
    linarith
  have hcard : Fintype.card α ≤ d + 1 := hS.card_le
  have hXc : X ^ Fintype.card α ≤ X ^ (d + 1) := pow_le_pow_right₀ hX1 hcard
  have hpX : 0 ≤ occMsg S lam u * X ^ (d + 1) := mul_nonneg hp0 (pow_nonneg hX0 _)
  unfold piF
  calc occMsg S lam u * (∏ k, max 1 (Hsup S lam l (u ++ [k]))) *
        (2 * Hsup S lam l u - Hinf S lam l u) * Hsup S lam l u
      ≤ occMsg S lam u * X ^ (d + 1) * X * X := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hprod.trans hXc) hp0) hmid
          hmid0 hpX) hsupX hsup0 (mul_nonneg hpX hX0)
    _ = occMsg S lam u * X ^ (d + 3) := by ring
    _ ≤ occMsg S lam u * Real.exp (3 * e) ^ (d + 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hexp _) hp0
    _ = occMsg S lam u * Real.exp (3 * ((d : ℝ) + 3) * C₄ / Real.sqrt r) := by
        rw [← Real.exp_nat_mul, he]
        congr 2
        push_cast
        ring

/-- The level-`l` sites below `v`, read as words of length `l − |v|` below `v`. -/
lemma path_lb_level_le (S : Finset (List α)) (v : List α) (l : ℕ) (G : List α → ℝ)
    (hG : ∀ γ, 0 ≤ G γ) :
    ∑ s ∈ level (subtree S v) l, G (s.drop v.length) ≤
      ∑ f : Fin (l - v.length) → α, G (List.ofFn f) := by
  have hmem : ∀ s ∈ level (subtree S v) l, v <+: s ∧ s.length = l := fun s hs => by
    unfold level subtree at hs
    simp only [mem_filter] at hs
    exact ⟨hs.1.2, hs.2⟩
  have hinj : Set.InjOn (fun s : List α => s.drop v.length) (level (subtree S v) l) := by
    intro s hs s' hs' heq
    calc s = v ++ s.drop v.length := (List.prefix_iff_eq_append.1 (hmem s hs).1).symm
      _ = v ++ s'.drop v.length := by simp only at heq; rw [heq]
      _ = s' := List.prefix_iff_eq_append.1 (hmem s' hs').1
  rw [← sum_image (f := G) hinj]
  refine sum_level_le _ (l - v.length) ?_ G hG
  intro γ hγ
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hγ
  rw [List.length_drop, (hmem s hs).2]

/-- The row sums of the route weight: `Σᵢ msgRow(x,i)^b ≤ d^{1−b}` on the inner depths (`c5_msg`,
`x ≠ []`) and `≤ |α| ≤ d+1` on the outer depths. -/
lemma path_lb_row {d : ℕ} (hd : 2 ≤ d) {S : Finset (List α)} {lam : List α → ℝ}
    (hcard : Fintype.card α ≤ d + 1) {b : ℝ}
    (hrow : ∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1)
    (v : List α) (h : ℕ) (γ : List α) :
    ∑ i, path_lb_g S lam v h b (γ ++ [i]) ≤
      (if 1 ≤ γ.length ∧ γ.length + 2 ≤ h then (d : ℝ) ^ (1 - b) else (d : ℝ) + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hg : ∀ i, path_lb_g S lam v h b (γ ++ [i]) =
      if 1 ≤ γ.length ∧ γ.length + 2 ≤ h then msgRow S lam (v ++ γ) i ^ b else 1 := by
    intro i
    unfold path_lb_g msgRow
    rw [List.length_append, List.length_singleton, List.dropLast_concat, ← List.append_assoc]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [sum_congr rfl fun i _ => hg i]
  split_ifs with hc
  · have hne : v ++ γ ≠ [] := by
      intro h'
      have := congrArg List.length h'
      rw [List.length_append, List.length_nil] at this
      omega
    have h1 := hrow (v ++ γ) hne
    have e : ∑ i, ((d : ℝ) * msgRow S lam (v ++ γ) i) ^ b =
        (d : ℝ) ^ b * ∑ i, msgRow S lam (v ++ γ) i ^ b := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => Real.mul_rpow hd0.le (msgRow_nonneg _ _ _ _)
    rw [e] at h1
    have h2 := (inv_mul_le_iff₀ hd0).1 h1
    have hdb : 0 < (d : ℝ) ^ b := Real.rpow_pos_of_pos hd0 _
    rw [Real.rpow_sub hd0, Real.rpow_one, le_div_iff₀ hdb]
    calc (∑ i, msgRow S lam (v ++ γ) i ^ b) * (d : ℝ) ^ b
        = (d : ℝ) ^ b * ∑ i, msgRow S lam (v ++ γ) i ^ b := mul_comm _ _
      _ ≤ (d : ℝ) * 1 := h2
      _ = d := mul_one _
  · simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard

/-- **The per-word bound**: for a word `w` of length `h` below `v` (`l = |v| + h`), the `b`-th
power of the path product of the transfer factors is at most `e^{2Kb√h}` times the route product
of `path_lb_g`. -/
lemma path_lb_word {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ x ∈ S, 0 < lam x)
    {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (v w : List α) {h l : ℕ} (hw : w.length = h)
    (hl : l = v.length + h)
    (hfac : ∀ u : List α, u.length < l →
      piF S lam l u ≤ occMsg S lam u * Real.exp (K / Real.sqrt ((l - u.length : ℕ) : ℝ)))
    (hpos : ∀ u, 0 ≤ piF S lam l u) :
    (∏ t ∈ Ioo v.length l, piF S lam l ((v ++ w).take t)) ^ b ≤
      Real.exp (2 * K * b * Real.sqrt (h : ℝ)) *
        pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) w := by
  set Q : ℕ → ℝ := fun j => occMsg S lam (v ++ w.take j) with hQ
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => H6R.occMsg_nonneg hlam _
  have hQ1 : ∀ j, Q j ≤ 1 := fun j => H6R.occMsg_le_one hlam _
  -- Step A: reindex the inner route vertices `|v| < t < l`
  have hA : ∏ t ∈ Ioo v.length l, piF S lam l ((v ++ w).take t) =
      ∏ k ∈ range (h - 1), piF S lam l (v ++ w.take (k + 1)) := by
    rw [← Finset.Ico_add_one_left_eq_Ioo, prod_Ico_eq_prod_range,
      show l - (v.length + 1) = h - 1 by omega]
    refine prod_congr rfl fun k _ => ?_
    rw [show v.length + 1 + k = v.length + (k + 1) by omega, List.take_length_add_append]
  -- Step B: the factor bounds
  have hB : ∏ k ∈ range (h - 1), piF S lam l (v ++ w.take (k + 1)) ≤
      (∏ k ∈ range (h - 1), Q (k + 1)) *
        ∏ k ∈ range (h - 1), Real.exp (K / Real.sqrt ((h - 1 - k : ℕ) : ℝ)) := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun k _ => hpos _) fun k hk => ?_
    have hk' := mem_range.1 hk
    have hlen : (v ++ w.take (k + 1)).length = v.length + (k + 1) := by
      rw [List.length_append, List.length_take, hw]
      omega
    have h1 := hfac (v ++ w.take (k + 1)) (by rw [hlen]; omega)
    rwa [hlen, show l - (v.length + (k + 1)) = h - 1 - k by omega] at h1
  -- Step C: the correction product
  have hC : ∏ k ∈ range (h - 1), Real.exp (K / Real.sqrt ((h - 1 - k : ℕ) : ℝ)) ≤
      Real.exp (2 * K * Real.sqrt h) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ((path_lb_sum_sqrt hK (h - 1)).trans ?_)
    have : Real.sqrt ((h - 1 : ℕ) : ℝ) ≤ Real.sqrt h :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le h 1)
    nlinarith
  -- Step D: telescoping the endpoint square roots
  have hD : ∏ k ∈ range (h - 1), Q (k + 1) ≤
      ∏ k ∈ range (h - 2), Real.sqrt (Q (k + 1) * Q (k + 1 + 1)) := by
    have := path_lb_tele (fun k => Q (k + 1)) (fun k => hQ0 _) (fun k => hQ1 _) (h - 1)
    rwa [show h - 1 - 1 = h - 2 by omega] at this
  -- Step E: the route product of `path_lb_g`
  have hE : pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) w =
      (∏ k ∈ range (h - 2), Real.sqrt (Q (k + 1) * Q (k + 1 + 1))) ^ b := by
    rw [H12F.pathW_vertex_succ (path_lb_g S lam v h b) w, hw,
      ← Real.finsetProd_rpow _ _ (fun k _ => Real.sqrt_nonneg _),
      ← path_lb_prod_mid (fun j => Real.sqrt (Q j * Q (j + 1)) ^ b) h]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have hlen : (w.take (j + 1)).length = j + 1 := by
      rw [List.length_take, hw]
      omega
    unfold path_lb_g
    rw [hlen]
    split_ifs
    · rw [List.dropLast_take (by omega), Nat.add_sub_cancel]
    · exfalso; omega
    · exfalso; omega
    · rfl
  -- combine
  rw [hA]
  have hprod0 : 0 ≤ ∏ k ∈ range (h - 1), piF S lam l (v ++ w.take (k + 1)) :=
    prod_nonneg fun k _ => hpos _
  have hT0 : 0 ≤ ∏ k ∈ range (h - 2), Real.sqrt (Q (k + 1) * Q (k + 1 + 1)) :=
    prod_nonneg fun k _ => Real.sqrt_nonneg _
  have hX0 : 0 ≤ ∏ k ∈ range (h - 1), Real.exp (K / Real.sqrt ((h - 1 - k : ℕ) : ℝ)) :=
    prod_nonneg fun k _ => (Real.exp_pos _).le
  have hle : ∏ k ∈ range (h - 1), piF S lam l (v ++ w.take (k + 1)) ≤
      (∏ k ∈ range (h - 2), Real.sqrt (Q (k + 1) * Q (k + 1 + 1))) *
        Real.exp (2 * K * Real.sqrt h) :=
    hB.trans (mul_le_mul hD hC hX0 hT0)
  calc (∏ k ∈ range (h - 1), piF S lam l (v ++ w.take (k + 1))) ^ b
      ≤ ((∏ k ∈ range (h - 2), Real.sqrt (Q (k + 1) * Q (k + 1 + 1))) *
          Real.exp (2 * K * Real.sqrt h)) ^ b := Real.rpow_le_rpow hprod0 hle hb
    _ = (∏ k ∈ range (h - 2), Real.sqrt (Q (k + 1) * Q (k + 1 + 1))) ^ b *
          Real.exp (2 * K * Real.sqrt h) ^ b := Real.mul_rpow hT0 (Real.exp_pos _).le
    _ = Real.exp (2 * K * b * Real.sqrt (h : ℝ)) *
          pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) w := by
        rw [hE, ← Real.exp_mul, mul_comm]
        congr 2
        ring

end Tree

/-! ### The node -/

/-- **The `ℓ^b` level norm of the path products** (node `path_lb`; v3 sub-node of `h2u`).
Verbatim the frozen statement `CritFPTAS.SCHeat.path_lb` (`SCHeatNodes2.lean:114`), from the
frozen `h4a` and `c5_msg` (`SCHeatNodes.lean`) as hypotheses. heat.md (H6): "Iterate and telescope
the endpoint square roots. … By (C5) the norm with counting measure on level `h` is consequently
at most `C_εd^{−(1−1/b−ε)h}Lip F` for `b>2` as in (C5)"; (H4): "`sup|H_v−1|≤C(1+h)^{−1/2}`". -/
theorem path_lb
    (H_h4a : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
          β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
            |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    (H_c5_msg : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam →
            (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
            ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ b))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v.length ≤ l →
          ∑ s ∈ level (subtree S v) l, (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b ≤
            C * (d : ℝ) ^ ((1 - b) * ((l - v.length : ℕ) : ℝ)) *
              Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) := by
  obtain ⟨C₄, hC₄, h4⟩ := H_h4a hd hlo
  obtain ⟨ρ, hρ, hc5⟩ := H_c5_msg hd hlo
  refine ⟨ρ, hρ, fun b hb2 hbρ => ?_⟩
  have hK0 : 0 ≤ 3 * ((d : ℝ) + 3) * C₄ := by positivity
  have hb0 : 0 ≤ b := by linarith
  have hA0 : 0 ≤ ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * (b - 1)) := by positivity
  have hKb : 0 ≤ 2 * (3 * ((d : ℝ) + 3) * C₄) * b := by positivity
  refine ⟨((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * (b - 1)) + 2 * (3 * ((d : ℝ) + 3) * C₄) * b,
    by positivity, ?_⟩
  intro α _ _ S lam hS l v hvl
  have hlam : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hS.lam_lo x hx)
  have hrow := (hc5 b (by linarith) hbρ α S lam hS).1
  have hpos : ∀ u, 0 ≤ piF S lam l u := path_lb_piF_nonneg hlam l
  have hfac : ∀ u : List α, u.length < l → piF S lam l u ≤ occMsg S lam u *
      Real.exp (3 * ((d : ℝ) + 3) * C₄ / Real.sqrt ((l - u.length : ℕ) : ℝ)) :=
    fun u hu => path_lb_factor hlo hS hC₄ (h4 α S lam hS) hu
  set h := l - v.length with hh
  have hl : l = v.length + h := by omega
  -- Step 1: level sites → words of length `h`
  have h1 : ∑ s ∈ level (subtree S v) l, (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b ≤
      ∑ f : Fin h → α,
        (∏ t ∈ Ioo v.length l, piF S lam l ((v ++ List.ofFn f).take t)) ^ b := by
    have e : ∀ s ∈ level (subtree S v) l,
        (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b =
          (fun γ : List α => (∏ t ∈ Ioo v.length l, piF S lam l ((v ++ γ).take t)) ^ b)
            (s.drop v.length) := by
      intro s hs
      have hpre : v <+: s := by
        unfold level subtree at hs
        simp only [mem_filter] at hs
        exact hs.1.2
      show _ = (∏ t ∈ Ioo v.length l, piF S lam l ((v ++ s.drop v.length).take t)) ^ b
      rw [List.prefix_iff_eq_append.1 hpre]
    have hle := path_lb_level_le S v l
      (fun γ : List α => (∏ t ∈ Ioo v.length l, piF S lam l ((v ++ γ).take t)) ^ b)
      (fun γ => Real.rpow_nonneg (prod_nonneg fun t _ => hpos _) _)
    rw [sum_congr rfl e]
    exact hle
  -- Step 2: the per-word bound
  have h2 : ∀ f : Fin h → α,
      (∏ t ∈ Ioo v.length l, piF S lam l ((v ++ List.ofFn f).take t)) ^ b ≤
        Real.exp (2 * (3 * ((d : ℝ) + 3) * C₄) * b * Real.sqrt (h : ℝ)) *
          pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) (List.ofFn f) := fun f =>
    path_lb_word hlam hK0 hb0 v (List.ofFn f) List.length_ofFn hl hfac hpos
  -- Step 3: the level mass of the route weights
  have h3 : ∑ f : Fin h → α, pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) (List.ofFn f) ≤
      ∏ t ∈ range h, (if 1 ≤ t ∧ t + 2 ≤ h then (d : ℝ) ^ (1 - b) else (d : ℝ) + 1) :=
    levelMass_le h (fun γ i => path_lb_g S lam v h b (γ ++ [i]))
      (fun t => if 1 ≤ t ∧ t + 2 ≤ h then (d : ℝ) ^ (1 - b) else (d : ℝ) + 1)
      (fun γ i => path_lb_g_nonneg S lam v h b _)
      (fun t => by
        split_ifs
        · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        · positivity)
      (fun γ => path_lb_row hd hS.card_le hrow v h γ)
  have h4' := path_lb_prod_r hd (by linarith : (1 : ℝ) ≤ b) h
  -- combine
  set A : ℝ := ((d : ℝ) + 1) ^ 2 * (d : ℝ) ^ (2 * (b - 1)) with hA
  set Kb : ℝ := 2 * (3 * ((d : ℝ) + 3) * C₄) * b with hKbdef
  have hD0 : 0 ≤ (d : ℝ) ^ ((1 - b) * (h : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hexp : Real.exp (Kb * Real.sqrt (h : ℝ)) ≤ Real.exp ((A + Kb) * Real.sqrt (h : ℝ)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.sqrt_nonneg (h : ℝ)])
  have hAX : A * (d : ℝ) ^ ((1 - b) * (h : ℝ)) ≤ (A + Kb) * (d : ℝ) ^ ((1 - b) * (h : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hD0
  calc ∑ s ∈ level (subtree S v) l, (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b
      ≤ ∑ f : Fin h → α, Real.exp (Kb * Real.sqrt (h : ℝ)) *
          pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) (List.ofFn f) :=
        h1.trans (sum_le_sum fun f _ => h2 f)
    _ = Real.exp (Kb * Real.sqrt (h : ℝ)) * ∑ f : Fin h → α,
          pathW (fun γ i => path_lb_g S lam v h b (γ ++ [i])) (List.ofFn f) := (mul_sum _ _ _).symm
    _ ≤ Real.exp (Kb * Real.sqrt (h : ℝ)) * (A * (d : ℝ) ^ ((1 - b) * (h : ℝ))) :=
        mul_le_mul_of_nonneg_left (h3.trans h4') (Real.exp_pos _).le
    _ ≤ Real.exp ((A + Kb) * Real.sqrt (h : ℝ)) * ((A + Kb) * (d : ℝ) ^ ((1 - b) * (h : ℝ))) :=
        mul_le_mul hexp hAX (mul_nonneg hA0 hD0) (Real.exp_pos _).le
    _ = (A + Kb) * (d : ℝ) ^ ((1 - b) * (h : ℝ)) * Real.exp ((A + Kb) * Real.sqrt (h : ℝ)) := by
        ring

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

/-- The task-standard alias (`<node>_proof`) of `N.path_lb`: the implication from the frozen
`may_assume` entries `h4a` and `c5_msg` (`SCHeatNodes.lean`, verbatim, as explicit hypotheses) to
the frozen statement `CritFPTAS.SCHeat.path_lb` (`SCHeatNodes2.lean:114`, verbatim). -/
theorem path_lb_proof
    (H_h4a : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
          β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
            |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    (H_c5_msg : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam →
            (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
            ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ b))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v.length ≤ l →
          ∑ s ∈ level (subtree S v) l, (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b ≤
            C * (d : ℝ) ^ ((1 - b) * ((l - v.length : ℕ) : ℝ)) *
              Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) :=
  N.path_lb H_h4a H_c5_msg hd hlo

end CritFPTAS.SCHeat
