import CritFPTAS.SCHeatDefs2
import CritFPTAS.SCHeatN_h6_rep

/-!
# SC-HEAT node `piF_theta` — proof (node file, v3 sub-node of `h2u`)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§14 plan,
§15.piF_theta log). This file proves the frozen statement `CritFPTAS.SCHeat.piF_theta` of
`SCHeatNodes2.lean:100` (v3), restated verbatim as the type of `CritFPTAS.SCHeat.N.piF_theta`
(alias `CritFPTAS.SCHeat.piF_theta_proof`). **Unconditional**: the `may_assume` entry `tree_rec`
is not needed, so the theorem has no hypotheses beyond those of the frozen statement. The file
imports only the sorry-free definitions module `SCHeatDefs2` and the sorry-free round-1 node file
`SCHeatN_h6_rep`; it does **not** import `SCHeatNodes`/`SCHeatNodes2`. Sorry-free; no new axioms.

## Proof (C-3 Lemma A(b))

Constant `K = d + c₁(d+4)` with `c₁ = 2(1+λ_c)`, `θ = θ^∞(u)`.
* `u ∉ S`: `p_u = 0` (`H6R.occMsg_notMem`), so `piF u = 0 ≤ d⁻¹e^{Kθ}`.
* `u ∈ S`: `p_u ≤ d⁻¹ + θ` (`H6R.theta_occ`); `H6R.Hrat_theta` at `u` and at its free children
  gives `|H(β) − 1| ≤ c₁θ` and `|H(β) − H(β')| ≤ c₁θ` for all level data `β, β'`; a non-free child
  has `H ≡ 1` (`H6R.Hrat_notMem`). Hence (`Finset.sup'_le`, `Finset.le_inf'`)
  `max(1, sup H_{uk}) ≤ 1 + c₁θ` for every slot `k`, `sup H_u ≤ 1 + c₁θ`, and
  `2 sup H_u − inf H_u = sup H_u + (sup H_u − inf H_u) ≤ 1 + 2c₁θ` (diameter bound). The product
  `(d⁻¹+θ)(1+c₁θ)^{|α|}(1+2c₁θ)(1+c₁θ)` with `|α| ≤ d+1` is at most `d⁻¹e^{(d+c₁(d+4))θ}` by
  `H6R.factor_le` (from `1 + x ≤ eˣ`).

Reused (exact names): `CritFPTAS.SCHeat.H6R.Hrat_theta`, `H6R.theta_occ`, `H6R.factor_le`,
`H6R.occMsg_notMem`, `H6R.Hrat_notMem`, `H6R.occMsg_nonneg`, `H6R.Hrat_nonneg`, `H6R.mem_kids`;
`CritFPTAS.SCHeat.Hrat_le_Hsup`, `Hinf_le_Hsup` (`SCHeatDefs2`); `CritFPTAS.lamc_pos`;
`CritFPTAS.SCHeat.thetaInf_nonneg`; Mathlib `Finset.sup'_le`, `Finset.le_inf'`,
`Finset.prod_le_prod₀`, `Finset.prod_const`, `Finset.card_univ`, `Finset.prod_nonneg`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson CritFPTAS.SCHeat.H6R

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `sup H_u ≤ 1 + c₁θ^∞(v)` for `u` = `v` or a free child of `v` (free `u`). -/
lemma piF_theta_Hsup_le {d : ℕ} {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) {v u : List α}
    (hu : u ∈ insert v (kids S v)) (huS : u ∈ S) :
    Hsup S lam l u ≤ 1 + 2 * (1 + lamc d) * thetaInf d S lam l v := by
  unfold Hsup
  refine sup'_le _ _ fun β hβ => ?_
  have h := (Hrat_theta (l := l) hlam hhi hu huS (mem_powerset.1 hβ) (mem_powerset.1 hβ)).1
  have := le_abs_self (Hrat S lam l β u - 1)
  linarith

/-- `sup H_u − inf H_u ≤ c₁θ^∞(v)` for `u` = `v` or a free child of `v` (free `u`). -/
lemma piF_theta_diam_le {d : ℕ} {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) {v u : List α}
    (hu : u ∈ insert v (kids S v)) (huS : u ∈ S) :
    Hsup S lam l u ≤ Hinf S lam l u + 2 * (1 + lamc d) * thetaInf d S lam l v := by
  have key : ∀ β ∈ (level S l).powerset, ∀ β' ∈ (level S l).powerset,
      Hrat S lam l β u ≤ Hrat S lam l β' u + 2 * (1 + lamc d) * thetaInf d S lam l v := by
    intro β hβ β' hβ'
    have h := (Hrat_theta (l := l) hlam hhi hu huS (mem_powerset.1 hβ) (mem_powerset.1 hβ')).2
    have := le_abs_self (Hrat S lam l β u - Hrat S lam l β' u)
    linarith
  unfold Hsup
  refine sup'_le _ _ fun β hβ => ?_
  have : Hrat S lam l β u - 2 * (1 + lamc d) * thetaInf d S lam l v ≤ Hinf S lam l u := by
    unfold Hinf
    refine le_inf' _ _ fun β' hβ' => ?_
    have := key β hβ β' hβ'
    linarith
  linarith

/-- Every slot factor of `piF`: `max(1, sup H_{uk}) ≤ 1 + c₁θ^∞(u)` for free `u`. -/
lemma piF_theta_slot_le {d : ℕ} (hd : 2 ≤ d) {S : Finset (List α)} {lam : List α → ℝ} {l : ℕ}
    (hlam : ∀ x ∈ S, 0 < lam x) (hhi : ∀ x ∈ S, lam x ≤ lamc d) (u : List α) (k : α) :
    max 1 (Hsup S lam l (u ++ [k])) ≤ 1 + 2 * (1 + lamc d) * thetaInf d S lam l u := by
  have hθ : 0 ≤ thetaInf d S lam l u := thetaInf_nonneg d S lam l u
  have hc : 0 ≤ 2 * (1 + lamc d) * thetaInf d S lam l u := by
    have := lamc_pos hd
    positivity
  refine max_le (by linarith) ?_
  by_cases hk : u ++ [k] ∈ S
  · exact piF_theta_Hsup_le hlam hhi (mem_insert_of_mem (mem_kids hk)) hk
  · unfold Hsup
    refine sup'_le _ _ fun β hβ => ?_
    rw [Hrat_notMem (mem_powerset.1 hβ) hk]
    linarith

/-- **C-3 Lemma A(b) for the path factor** (node `piF_theta`; v3 sub-node of `h2u`). Verbatim the
frozen statement `CritFPTAS.SCHeat.piF_theta` (`SCHeatNodes2.lean:100`). C-3 Lemma A: "(b) if
`h(v)≥1`, then `π_{vc}:=p_v(∏_{k≠c}sup H_k)(sup H_v+diam H_v)sup H_v≤d^{−1}e^{Kθ^∞(v)}`. This is
the (H6) Doob-transfer factor including the (H5) factor"; proof: "(b): `π` is a smooth function
of occupancies on a compact set, and equals `p` at `θ=0`. Both factors are globally bounded:
`w≤β`, and `sup H≤1/(1−β)`. So a single exponential constant `K` covers all `θ∈[0,1]`." -/
theorem piF_theta {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (u : List α), u.length < l →
        piF S lam l u ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l u) := by
  have hlc := lamc_pos hd
  refine ⟨d + 2 * (1 + lamc d) * (d + 4), by positivity, ?_⟩
  intro α _ _ S lam hHT l u _hul
  have hlam : ∀ x ∈ S, 0 < lam x := fun x hx => lt_of_lt_of_le hlo (hHT.lam_lo x hx)
  have hhi := hHT.lam_hi
  set θ := thetaInf d S lam l u with hθdef
  have hθ : 0 ≤ θ := thetaInf_nonneg d S lam l u
  set c₁ : ℝ := 2 * (1 + lamc d) with hc₁
  have hc : 0 ≤ c₁ := by positivity
  have hRHS : 0 ≤ (d : ℝ)⁻¹ * Real.exp ((d + c₁ * (d + 4)) * θ) := by positivity
  by_cases huS : u ∈ S
  swap
  · unfold piF
    rw [occMsg_notMem huS]
    simpa using hRHS
  · have huu : u ∈ insert u (kids S u) := mem_insert_self _ _
    -- the four factors
    have hp : occMsg S lam u ≤ (d : ℝ)⁻¹ + θ := by
      have := theta_occ (d := d) (lam := lam) (l := l) huu
      have := le_abs_self (occMsg S lam u - (d : ℝ)⁻¹)
      linarith
    have hp0 : 0 ≤ occMsg S lam u := occMsg_nonneg hlam u
    have hslot : ∀ k : α, max 1 (Hsup S lam l (u ++ [k])) ≤ 1 + c₁ * θ :=
      fun k => piF_theta_slot_le hd hlam hhi u k
    have hprod : ∏ k, max 1 (Hsup S lam l (u ++ [k])) ≤ (1 + c₁ * θ) ^ Fintype.card α := by
      calc ∏ k, max 1 (Hsup S lam l (u ++ [k])) ≤ ∏ _k : α, (1 + c₁ * θ) :=
            prod_le_prod₀ (fun k _ => le_trans zero_le_one (le_max_left _ _))
              (fun k _ => hslot k)
        _ = (1 + c₁ * θ) ^ Fintype.card α := by rw [prod_const, card_univ]
    have hprod0 : 0 ≤ ∏ k, max 1 (Hsup S lam l (u ++ [k])) :=
      prod_nonneg fun k _ => le_trans zero_le_one (le_max_left _ _)
    have hsup : Hsup S lam l u ≤ 1 + c₁ * θ := piF_theta_Hsup_le hlam hhi huu huS
    have hdiam : Hsup S lam l u ≤ Hinf S lam l u + c₁ * θ := piF_theta_diam_le hlam hhi huu huS
    have hsup0 : 0 ≤ Hsup S lam l u :=
      (Hrat_nonneg hlam l ∅ u).trans (Hrat_le_Hsup S lam (empty_subset _) u)
    have hmid : 2 * Hsup S lam l u - Hinf S lam l u ≤ 1 + 2 * c₁ * θ := by linarith
    have hmid0 : 0 ≤ 2 * Hsup S lam l u - Hinf S lam l u := by
      have := Hinf_le_Hsup S lam l u; linarith
    have hfac := factor_le hd hHT.card_le hc hθ
    unfold piF
    calc occMsg S lam u * (∏ k, max 1 (Hsup S lam l (u ++ [k]))) *
          (2 * Hsup S lam l u - Hinf S lam l u) * Hsup S lam l u
        ≤ ((d : ℝ)⁻¹ + θ) * (1 + c₁ * θ) ^ Fintype.card α * (1 + 2 * c₁ * θ) *
            (1 + c₁ * θ) := by
          gcongr
      _ ≤ (d : ℝ)⁻¹ * Real.exp ((d + c₁ * (d + 4)) * θ) := hfac

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

/-- The task-standard alias (`<node>_proof`) of `N.piF_theta`; its type is verbatim the frozen
statement `CritFPTAS.SCHeat.piF_theta` (`SCHeatNodes2.lean:100`). -/
theorem piF_theta_proof {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (u : List α), u.length < l →
        piF S lam l u ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l u) :=
  N.piF_theta hd hlo

end CritFPTAS.SCHeat
