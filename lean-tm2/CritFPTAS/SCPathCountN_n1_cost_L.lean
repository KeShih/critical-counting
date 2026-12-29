import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1L] `n1_cost_L`: the failure charge is a path cost

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (parallel round 1). Source:
`proof/levels.md` §1: "Let `L_{j,s}` be the probability given the live prefix at position `j` that
the first bare failure occurs exactly `s` steps later, zero on failed prefixes. For fixed `s` its
sum in `j` has conditional remaining expectation at most one, by uniqueness of the first failure.
Thus `Σ_{j,s≥1}(1+s)^{-2}L_{j,s}`, including the start in the `j` sum, is a cost by restart and
convexity."

The frozen statement is `N1LStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_cost_L d hd)` of `SCPathCountNodes.lean:115` (sha256 `80ab0201…`). The node has
no `may_assume` hypotheses.

Derivation:
* `lCharge_rev`: for a display `l` (newest first), `lCharge G d l.reverse = prefCharge f l` with
  the charge known on arrival `f σ = Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L(σ, s)` (`fL`), because
  `prefixAt l.reverse j` is the suffix of `l` of length `j+1` (`sum_prefixAt_rev`).
* `sum_liveWt_Lfail_le` (uniqueness of the first failure): from every live prefix `τ`, for
  `s ≥ 1`, `Σ_{l ⊒ τ} π(l) L(l,s) ≤ π(τ)`. Indeed `π(l) L(l,s)` is the stopped mass of the displays
  `l' ⊒ l` of length `|l|+s-1`; a display `l' ⊒ τ` has at most one suffix of each length, so it is
  counted at most once, and `Σ_{l' ⊒ τ} Pr(P = l') ≤ π(τ)` (`Walks.sum_disp_ext_le`).
* `sum_inv_sq_le`: `Σ_{1 ≤ s ≤ N} (1+s)^{-2} ≤ 1 - 1/(N+1) ≤ 1` (telescoping, induction on `N`), so
  the OM-LIST hypothesis holds with `M = 1` (`fL_remaining`).
* `Walks.om_list_root` at `θ = 1/2`: `E e^{prefCharge f / 2} ≤ 2` over the stopped display;
  `Walks.vertE_le_stopE` (monotone along prefixes by `Walks.prefCharge_mono`) passes to the fixed
  horizon; with `e^{1/2} ≤ 3` the bound is `6 ≤ (2n+2)^3`; `isPathCost_of_vert` adds the dart
  clause. Constants: `c = 1/2`, `C = 3` (then `C + 1 = 4` after `isPathCost_of_vert`), fixed before
  the graph.

This module is sorry-free. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1LAux

section prefsum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The chronological prefixes of `l.reverse` are the suffixes of the display `l`:
`Σ_{j < |l|} f(P_j) = prefCharge f l` for `P = l.reverse`. -/
lemma sum_prefixAt_rev (f : List V → ℝ) : ∀ l : List V,
    ∑ j ∈ range l.length, f (prefixAt l.reverse j) = prefCharge f l
  | [] => by simp
  | x :: l => by
    rw [List.length_cons, Finset.sum_range_succ, prefCharge_cons, ← sum_prefixAt_rev f l,
      add_comm]
    congr 1
    · unfold prefixAt
      rw [List.reverse_cons, List.take_of_length_le (by simp), List.reverse_append,
        List.reverse_reverse]
      rfl
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      unfold prefixAt
      rw [List.reverse_cons, List.take_append_of_le_length (by simp; omega)]

end prefsum

section om

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- The charge known on arrival: `f(σ) = Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L(σ, s)`. -/
noncomputable def fL (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (σ : List V) : ℝ :=
  ∑ s ∈ Icc 1 (Fintype.card V + 2), (((1 : ℝ) + s) ^ 2)⁻¹ * Lfail G d σ s

lemma fL_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (σ : List V) : 0 ≤ fL G d σ :=
  Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Lfail_nonneg hd hdeg σ s)

/-- `lCharge` of the chronological path is the prefix charge of `fL` along the display. -/
lemma lCharge_rev (l : List V) : lCharge G d l.reverse = prefCharge (fL G d) l := by
  rw [← sum_prefixAt_rev (fL G d) l]
  unfold lCharge fL
  rw [List.length_reverse]

/-- A display has at most one suffix of each length: for `s ≥ 1`, the suffixes `l` of `l'` with
`|l'| = |l| + s - 1` contribute at most one copy of `x ≥ 0`. -/
lemma sum_ite_suffix_le (S : Finset (List V)) (l' : List V) {s : ℕ} (hs : 1 ≤ s) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ l ∈ S, (if l <:+ l' ∧ l'.length = l.length + s - 1 then x else 0) ≤ x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.filter (fun l => l <:+ l' ∧ l'.length = l.length + s - 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun l1 h1 l2 h2 => ?_
    obtain ⟨-, s1, e1⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, s2, e2⟩ := Finset.mem_filter.1 h2
    exact (List.suffix_of_suffix_length_le s1 s2 (by omega)).eq_of_length (by omega)
  calc ((S.filter (fun l => l <:+ l' ∧ l'.length = l.length + s - 1)).card : ℝ) * x
      ≤ 1 * x := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hx
    _ = x := one_mul x

/-- **Uniqueness of the first failure** (levels.md §1: "For fixed `s` its sum in `j` has
conditional remaining expectation at most one, by uniqueness of the first failure"), unnormalized,
from every live prefix `τ`: `Σ_{l ⊒ τ} π(l) L(l, s) ≤ π(τ)` for `s ≥ 1`. -/
lemma sum_liveWt_Lfail_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) {τ : List V}
    (hτ : τ ∈ liveSet G a) {s : ℕ} (hs : 1 ≤ s) :
    ∑ l ∈ sufCls G a τ, liveWt d l * Lfail G d l s ≤ liveWt d τ := by
  have hτl := (mem_liveSet G).1 hτ
  have h1 : ∀ l ∈ sufCls G a τ, liveWt d l * Lfail G d l s =
      ∑ l' ∈ sufCls G a τ,
        (if l <:+ l' ∧ l'.length = l.length + s - 1 then disp G d l' else 0) := by
    intro l hl
    have hll := (mem_liveSet G).1 (mem_sufCls.1 hl).1
    have hτsl := (mem_sufCls.1 hl).2
    have hne : liveWt d l ≠ 0 := (liveWt_pos hd l).ne'
    unfold Lfail
    rw [hll.1]
    simp only
    rw [← Finset.sum_div, mul_div_cancel₀ _ hne, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l'
    simp only [Finset.mem_filter, mem_sufCls]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, hτsl.trans h2⟩, h2, h3⟩
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun l' hl' => ?_) (sum_disp_ext_le hd hdeg a τ hτl)
  exact sum_ite_suffix_le _ l' hs (disp_nonneg a hd hdeg (mem_sufCls.1 hl').1)

/-- `Σ_{1 ≤ s ≤ N} (1+s)^{-2} ≤ 1 - 1/(N+1)` (telescoping against `1/s - 1/(s+1)`). -/
lemma sum_inv_sq_le : ∀ N : ℕ,
    ∑ s ∈ Icc 1 N, (((1 : ℝ) + s) ^ 2)⁻¹ ≤ 1 - ((N : ℝ) + 1)⁻¹
  | 0 => by
    rw [Finset.Icc_eq_empty (by norm_num)]
    norm_num
  | N + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have ih := sum_inv_sq_le N
    have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : ((N : ℝ) + 1)⁻¹ - ((N : ℝ) + 1 + 1)⁻¹ = (((N : ℝ) + 1) * ((N : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    have h2 : ((1 + ((N + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (((N : ℝ) + 1) * ((N : ℝ) + 2))⁻¹ := by
      apply inv_anti₀ (by positivity)
      push_cast
      nlinarith
    push_cast at h2 ⊢
    linarith

/-- **The OM-LIST hypothesis with `M = 1`**: from every live prefix `τ`,
`Σ_{l ⊒ τ} π(l) f(l) ≤ π(τ)`. -/
lemma fL_remaining (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * fL G d l ≤ 1 * liveWt d τ := by
  intro τ hτ
  have e : ∀ l : List V, liveWt d l * fL G d l = ∑ s ∈ Icc 1 (Fintype.card V + 2),
      (((1 : ℝ) + s) ^ 2)⁻¹ * (liveWt d l * Lfail G d l s) := by
    intro l
    unfold fL
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_comm]
  calc ∑ s ∈ Icc 1 (Fintype.card V + 2), ∑ l ∈ sufCls G a τ,
        (((1 : ℝ) + s) ^ 2)⁻¹ * (liveWt d l * Lfail G d l s)
      = ∑ s ∈ Icc 1 (Fintype.card V + 2), (((1 : ℝ) + s) ^ 2)⁻¹ *
          ∑ l ∈ sufCls G a τ, liveWt d l * Lfail G d l s :=
        Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    _ ≤ ∑ s ∈ Icc 1 (Fintype.card V + 2), (((1 : ℝ) + s) ^ 2)⁻¹ * liveWt d τ :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
          (sum_liveWt_Lfail_le hd hdeg a hτ (Finset.mem_Icc.1 hs).1) (by positivity)
    _ = (∑ s ∈ Icc 1 (Fintype.card V + 2), (((1 : ℝ) + s) ^ 2)⁻¹) * liveWt d τ := by
        rw [Finset.sum_mul]
    _ ≤ 1 * liveWt d τ := by
        refine mul_le_mul_of_nonneg_right ?_ (liveWt_nonneg d τ)
        have h := sum_inv_sq_le (Fintype.card V + 2)
        have : (0 : ℝ) ≤ (((Fintype.card V + 2 : ℕ) : ℝ) + 1)⁻¹ := by positivity
        linarith

end om

end N1LAux

open N1LAux in
/-- **[N1L] The failure charge is a path cost** (levels.md §1: "Thus `Σ_{j,s≥1}(1+s)^{-2}L_{j,s}`,
including the start in the `j` sum, is a cost by restart and convexity"): the frozen statement
`N1LStmt d` of `n1_cost_L` (`SCPathCountNodes.lean:115`). Constants `c = 1/2`, `C = 4`. -/
theorem n1_cost_L_proof {d : ℕ} (hd : 2 ≤ d) : N1LStmt d := by
  have hd1 : 1 ≤ d := by omega
  unfold N1LStmt
  refine isPathCost_of_vert hd1 (c := 1 / 2) (C := 3) (by norm_num)
    (fun V _ _ G _ hdeg => ⟨fun P => ?_, fun a t => ?_⟩)
  · have := lCharge_nonneg hd1 hdeg P
    show 1 ≤ 1 + lCharge G d P
    linarith
  · have hf : ∀ σ : List V, 0 ≤ fL G d σ := fun σ => fL_nonneg hd1 hdeg σ
    have h := om_list_root hd1 a (fL G d) hf (fL_remaining hd1 hdeg a)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 : (1 : ℝ) / (1 - 1 / 2 * 1) = 2 := by norm_num
    rw [h2] at h
    have hv := vertE_le_stopE hd1 hdeg a t
      (fun l => Real.exp (1 / 2 * prefCharge (fL G d) l)) (fun _ => (Real.exp_pos _).le)
      (fun τ l hs => Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (prefCharge_mono hf hs) (by norm_num)))
    have e : (fun l : List V => Real.exp (1 / 2 * (1 + lCharge G d l.reverse))) =
        (fun l => Real.exp (1 / 2) * Real.exp (1 / 2 * prefCharge (fL G d) l)) := by
      funext l
      rw [lCharge_rev, ← Real.exp_add]
      congr 1
      ring
    show vertE G d a t (fun l => Real.exp (1 / 2 * (1 + lCharge G d l.reverse))) ≤ _
    rw [e, vertE_smul]
    have hexp : Real.exp (1 / 2) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hv0 : 0 ≤ vertE G d a t (fun l => Real.exp (1 / 2 * prefCharge (fL G d) l)) := by
      unfold vertE
      exact Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (Real.exp_pos _).le
    have hN : (2 : ℝ) ≤ 2 * (Fintype.card V : ℝ) + 2 := by
      have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      linarith
    calc Real.exp (1 / 2) * vertE G d a t (fun l => Real.exp (1 / 2 * prefCharge (fL G d) l))
        ≤ 3 * 2 := mul_le_mul hexp (hv.trans h) hv0 (by norm_num)
      _ ≤ 2 ^ 3 := by norm_num
      _ ≤ (2 * (Fintype.card V : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hN 3

end SCPathCount
end CritFPTAS
