import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1J] `n1_cost_J`: the alternative charge is a path cost

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (parallel round 1). Source:
`proof/levels.md` §1: "Each `J_{a,s}` is bounded by first arrival. Its expectation given the live
prefix at `a` is at most `C D(v_a)` by summing oriented simple cycles with a prescribed first `s`
steps along the backbone. … Since `Σ_a D(v_a)` is a cost, Cauchy–Schwarz and convexity show that
`Σ_a J_{a,s}/s` is a cost uniformly in `s`." Summed against `s e^{-ηs}`.

The frozen statement is `N1JStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_cost_J d hd)` of `SCPathCountNodes.lean:152` (sha256 `80ab0201…`). The only
hypothesis is the frozen sub-node [N1JC] `n1_jcond`, taken verbatim as `N1JCStmt d`
(the `may_assume` list of report §14).

Derivation (round 1: the residue-class supermartingale of the source is replaced by OM-LIST):
* `Jalt_take`, `Jalt_eq_zero_of_le`: `J_{a,s}` depends only on the backbone up to `a+s` (both
  endpoints and the segment `seg P a (a+s)`), and vanishes when `a + s ≥ |P|`.
* `sum_Jalt_take`: `Σ_{j<N} J_{j-s,s}(P_{≤j}) = Σ_{a<N-s} J_{a,s}(P)` (induction on `N`), and
  `sum_Jalt_range`: `Σ_{a<|P|} J_{a,s}(P) = Σ_{a<|P|-s} J_{a,s}(P)`.
* `jCharge_rev`: for a display `l` (newest first), `jCharge G d η l.reverse = prefCharge (fJ η) l`,
  with the charge revealed at a display `σ`, `fJ η σ = Σ_{1≤s≤n} e^{-ηs} J_{|σ|-1-s,s}(σ.reverse)`
  (the alternatives whose segment ends at the newest vertex). This is exactly the functional of
  the frozen [N1JC], so [N1JC] is the OM-LIST hypothesis with its constant `M`.
* `Walks.om_list_root` at `θ = 1/(2M+1)` (`θM < 1/2`): `E e^{θ prefCharge} ≤ 2` over the stopped
  display; `Walks.vertE_le_stopE` (monotone by `Walks.prefCharge_mono`) passes to the fixed
  horizon; with `e^θ ≤ e ≤ 3` the bound is `6 ≤ (2n+2)^3`; `isPathCost_of_vert` adds the dart
  clause. Constants `c = 1/(2M+1)`, `C = 3` (`C + 1 = 4` after `isPathCost_of_vert`), fixed
  before the graph (`M` comes from [N1JC], which precedes the graph).

This module is sorry-free. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1JAux

section prefsum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The chronological prefixes of `l.reverse` are the suffixes of the display `l`:
`Σ_{j < |l|} f(P_j) = prefCharge f l` for `P = l.reverse` (same proof as the node-private
`N1LAux.sum_prefixAt_rev` of [N1L], which is not importable in round 1). -/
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

section jalt

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `J_{a,s}` vanishes when the far endpoint `a + s` is beyond the backbone. -/
lemma Jalt_eq_zero_of_le (P : List V) {a s : ℕ} (h : P.length ≤ a + s) : Jalt G d P a s = 0 := by
  have hn : P[a + s]? = none := List.getElem?_eq_none h
  unfold Jalt
  split
  · rename_i x y _ hy
    rw [hn] at hy
    exact absurd hy (by simp)
  · rfl

/-- `J_{a,s}` depends only on the backbone up to `a + s`. -/
lemma Jalt_take (P : List V) {k a s : ℕ} (h : a + s < k) :
    Jalt G d (P.take k) a s = Jalt G d P a s := by
  have h1 : (P.take k)[a]? = P[a]? := List.getElem?_take_of_lt (by omega)
  have h2 : (P.take k)[a + s]? = P[a + s]? := List.getElem?_take_of_lt h
  have h3 : seg (P.take k) a (a + s) = seg P a (a + s) := by
    unfold seg
    rw [if_pos (by omega), if_pos (by omega), List.drop_take, List.take_take]
    congr 1
    omega
  unfold Jalt
  rw [h1, h2, h3]

/-- The revealed charges, summed over the chronological prefixes, recover `Σ_a J_{a,s}`:
`Σ_{j<N} J_{j-s,s}(P_{≤j}) = Σ_{a<N-s} J_{a,s}(P)`. -/
lemma sum_Jalt_take (P : List V) (s : ℕ) : ∀ N : ℕ,
    ∑ j ∈ range N, Jalt G d (P.take (j + 1)) (j - s) s = ∑ a ∈ range (N - s), Jalt G d P a s
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_Jalt_take P s N]
    by_cases hs : s ≤ N
    · rw [show N + 1 - s = (N - s) + 1 by omega, Finset.sum_range_succ,
        Jalt_take P (by omega : N - s + s < N + 1)]
    · rw [show N + 1 - s = N - s by omega,
        Jalt_eq_zero_of_le (P.take (N + 1)) (by rw [List.length_take]; omega), add_zero]

/-- Terms with `a + s ≥ |P|` vanish: `Σ_{a<|P|} J_{a,s} = Σ_{a<|P|-s} J_{a,s}`. -/
lemma sum_Jalt_range (P : List V) (s : ℕ) :
    ∑ a ∈ range P.length, Jalt G d P a s = ∑ a ∈ range (P.length - s), Jalt G d P a s := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le P.length s)]
  have h0 : ∑ a ∈ Ico (P.length - s) P.length, Jalt G d P a s = 0 :=
    Finset.sum_eq_zero fun a ha => Jalt_eq_zero_of_le P (by
      have := (Finset.mem_Ico.1 ha).1
      omega)
  rw [h0, add_zero]

/-- The charge revealed at a display `σ` (newest first): `Σ_{1≤s≤n} e^{-ηs} J_{|σ|-1-s,s}`, the
alternatives whose segment ends at the newest vertex (the functional of the frozen [N1JC]). -/
noncomputable def fJ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (η : ℝ) (σ : List V) : ℝ :=
  ∑ s ∈ Icc 1 (Fintype.card V), Real.exp (-η * s) * Jalt G d σ.reverse (σ.length - 1 - s) s

lemma fJ_nonneg (η : ℝ) (σ : List V) : 0 ≤ fJ G d η σ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Jalt_nonneg _ _ _)

/-- `fJ` at the chronological prefix `P_j`, `j < |P|`. -/
lemma fJ_prefixAt (η : ℝ) (P : List V) {j : ℕ} (hj : j < P.length) :
    fJ G d η (prefixAt P j) =
      ∑ s ∈ Icc 1 (Fintype.card V), Real.exp (-η * s) * Jalt G d (P.take (j + 1)) (j - s) s := by
  unfold fJ prefixAt
  rw [List.reverse_reverse, List.length_reverse, List.length_take,
    Nat.min_eq_left (by omega : j + 1 ≤ P.length), Nat.add_sub_cancel]

/-- `jCharge η` of the chronological path is the prefix charge of `fJ η` along the display. -/
lemma jCharge_rev (η : ℝ) (l : List V) : jCharge G d η l.reverse = prefCharge (fJ G d η) l := by
  rw [← sum_prefixAt_rev (fJ G d η) l]
  have e1 : ∑ j ∈ range l.length, fJ G d η (prefixAt l.reverse j) =
      ∑ j ∈ range l.reverse.length, ∑ s ∈ Icc 1 (Fintype.card V),
        Real.exp (-η * s) * Jalt G d (l.reverse.take (j + 1)) (j - s) s := by
    rw [List.length_reverse]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact fJ_prefixAt η l.reverse (by rw [List.length_reverse]; exact Finset.mem_range.1 hj)
  rw [e1, Finset.sum_comm]
  unfold jCharge Jsum
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, sum_Jalt_take, sum_Jalt_range]

end jalt

end N1JAux

open N1JAux in
/-- **[N1J] The alternative charge is a path cost** (levels.md §1: "Since `Σ_a D(v_a)` is a cost,
Cauchy–Schwarz and convexity show that `Σ_a J_{a,s}/s` is a cost uniformly in `s`", summed against
`s e^{-ηs}`): the frozen statement `N1JStmt d` of `n1_cost_J` (`SCPathCountNodes.lean:152`), from
the frozen sub-node [N1JC] `n1_jcond` (`N1JCStmt d`, verbatim). Constants `c = 1/(2M+1)`, `C = 4`,
with `M` the constant of [N1JC]. -/
theorem n1_cost_J_proof {d : ℕ} (hd : 2 ≤ d) (h_n1_jcond : N1JCStmt d) : N1JStmt d := by
  have hd1 : 1 ≤ d := by omega
  intro η hη
  obtain ⟨M, hM0, hM⟩ := h_n1_jcond η hη
  have hθ0 : (0 : ℝ) < 1 / (2 * M + 1) := by positivity
  have hθ1 : 1 / (2 * M + 1) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    linarith
  have hθM : 1 / (2 * M + 1) * M < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hstop : 1 / (1 - 1 / (2 * M + 1) * M) ≤ (2 : ℝ) := by
    have e : 1 - 1 / (2 * M + 1) * M = (M + 1) / (2 * M + 1) := by
      field_simp
      ring
    rw [e, one_div_div, div_le_iff₀ (by positivity)]
    linarith
  refine isPathCost_of_vert hd1 (c := 1 / (2 * M + 1)) (C := 3) hθ0
    (fun V _ _ G _ hdeg => ⟨fun P => ?_, fun a t => ?_⟩)
  · have := jCharge_nonneg (G := G) (d := d) η P
    show 1 ≤ 1 + jCharge G d η P
    linarith
  · set θ : ℝ := 1 / (2 * M + 1) with hθdef
    have hf : ∀ σ : List V, 0 ≤ fJ G d η σ := fun σ => fJ_nonneg η σ
    have hrem : ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * fJ G d η l ≤ M * liveWt d τ :=
      fun τ hτ => hM V G hdeg a τ hτ
    have h := om_list_root hd1 a (fJ G d η) hf hrem hθ0.le hθM
    have hv := vertE_le_stopE hd1 hdeg a t
      (fun l => Real.exp (θ * prefCharge (fJ G d η) l)) (fun _ => (Real.exp_pos _).le)
      (fun τ l hs => Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (prefCharge_mono hf hs) hθ0.le))
    have e : (fun l : List V => Real.exp (θ * (1 + jCharge G d η l.reverse))) =
        (fun l => Real.exp θ * Real.exp (θ * prefCharge (fJ G d η) l)) := by
      funext l
      rw [jCharge_rev, ← Real.exp_add]
      congr 1
      ring
    show vertE G d a t (fun l => Real.exp (θ * (1 + jCharge G d η l.reverse))) ≤ _
    rw [e, vertE_smul]
    have hexp : Real.exp θ ≤ 3 :=
      (Real.exp_le_exp.2 hθ1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hv0 : 0 ≤ vertE G d a t (fun l => Real.exp (θ * prefCharge (fJ G d η) l)) := by
      unfold vertE
      exact Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (Real.exp_pos _).le
    have hN : (2 : ℝ) ≤ 2 * (Fintype.card V : ℝ) + 2 := by
      have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      linarith
    calc Real.exp θ * vertE G d a t (fun l => Real.exp (θ * prefCharge (fJ G d η) l))
        ≤ 3 * 2 := mul_le_mul hexp ((hv.trans h).trans hstop) hv0 (by norm_num)
      _ ≤ 2 ^ 3 := by norm_num
      _ ≤ (2 * (Fintype.card V : ℝ) + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hN 3

end SCPathCount
end CritFPTAS
