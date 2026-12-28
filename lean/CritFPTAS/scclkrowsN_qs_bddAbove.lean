import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `qs_bddAbove` (QS-BDD): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 235 (`N.qs_bddAbove`), signature copied verbatim
from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2). No
`may_assume` hypotheses.

Source (SCClkRowsNodes.lean docstring of `qs_bddAbove`): "The set defining `q_s(x)` is bounded
above, so `qs` is the true supremum (on a finite graph every descent has at most `|V|^{|V|}` paths,
occupancies and `√(pp')` are at most one)."

Proof. Fix `G`, `d ≥ 1`, `x`, `s`, and write `N = |V|`. For a valid configuration `κ` (activities
`b ≥ 0`, `τ ≥ 0`, a slot order):
* the discounted activities `b e^{-τ}` are nonnegative, so every occupancy `occf` lies in `[0,1]`
  (`SCGen.one_le_Zf`: `Z ≥ 1`; the numerator is a sub-sum of `Z`), hence `√(p p') ≤ 1` and
  `0 ≤ angProd(Γ) ≤ d^{|Γ|}` (induction on `Γ`);
* a term of `M_l(x,z)` is `d^{-l} e^{h min(τ,1) l} angProd(Γ)` with `|Γ| = l`, so it lies in
  `[0, e^{|h| l}]` (`0 ≤ min(τ,1) ≤ 1`);
* the number of ordered paths with fuel `n` is at most `(N+1)^n` (induction on the fuel: a slot list
  is duplicate-free, so it has at most `N` entries; `SCGen.length_kids`), and the fuel of
  `SCGen.opaths` is `|T| + 1 ≤ N + 1`.
Hence `0 ≤ M_l(x,z) ≤ (N+1)^{N+1} e^{2|h|s}` for `l < 2s`, the block sum over `l ∈ [s, 2s)` lies in
`[0, s(N+1)^{N+1}e^{2|h|s}]`, and `blockSq ≤ N (s (N+1)^{N+1} e^{2|h|s})²`, a bound independent of `κ`.
(The count is cruder than the hint's injection into simple paths; it suffices for boundedness.)

Reused: `SCGen.one_le_Zf`, `SCGen.length_kids`, `SCGen.opathsN`, `SCGen.opaths`, `SCGen.occf`,
`SCGen.Zf` (SCGenOrdPath, sngen v1); `angProd`, `bDisc`, `Mrow`, `blockSq`, `DescCfg.Valid`
(SCClkRowsDefs); Mathlib `List.Nodup.length_le_card`, `List.length_flatMap`,
`List.sum_le_card_nsmul`, `List.sum_nonneg`, `List.length_filter_le`, `Finset.card_le_univ`,
`Finset.sum_le_card_nsmul`, `Nat.card_Ico`, `Real.sqrt_le_sqrt`, `Real.exp_le_exp`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section qsbdd

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Occupancies at nonnegative activities lie in `[0, 1]`. -/
theorem qs_bddAbove_occf_mem {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (j : V) :
    0 ≤ SCGen.occf G b T j ∧ SCGen.occf G b T j ≤ 1 := by
  have hZ : 1 ≤ SCGen.Zf G b T := SCGen.one_le_Zf (G := G) hb T
  have hnum0 : 0 ≤ ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v :=
    sum_nonneg fun J _ => prod_nonneg fun v _ => hb v
  have hnum1 : ∑ J ∈ (indepSets G T).filter (fun J => j ∈ J), ∏ v ∈ J, b v ≤ SCGen.Zf G b T :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => prod_nonneg fun v _ => hb v
  unfold SCGen.occf
  exact ⟨div_nonneg hnum0 (by linarith), (div_le_one (by linarith)).2 hnum1⟩

/-- The angular product at nonnegative activities and a start occupancy in `[0,1]` lies in
`[0, d^{|Γ|}]`. -/
theorem qs_bddAbove_angProd (d : ℕ) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ p0 → p0 ≤ 1 →
      0 ≤ angProd G d b p0 Γ ∧ angProd G d b p0 Γ ≤ (d : ℝ) ^ Γ.length := by
  intro Γ
  induction Γ with
  | nil => intro p0 _ _; simp [angProd]
  | cons q Γ ih =>
    intro p0 h0 h1
    obtain ⟨hq0, hq1⟩ := qs_bddAbove_occf_mem G hb q.1 q.2
    obtain ⟨hA0, hA1⟩ := ih _ hq0 hq1
    have hs0 : 0 ≤ Real.sqrt (p0 * SCGen.occf G b q.1 q.2) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (p0 * SCGen.occf G b q.1 q.2) ≤ 1 := by
      have hp : p0 * SCGen.occf G b q.1 q.2 ≤ 1 := by nlinarith
      calc Real.sqrt (p0 * SCGen.occf G b q.1 q.2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hp
        _ = 1 := Real.sqrt_one
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    simp only [angProd, List.length_cons, pow_succ]
    refine ⟨mul_nonneg (mul_nonneg hd0 hs0) hA0, ?_⟩
    calc (d : ℝ) * Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
          angProd G d b (SCGen.occf G b q.1 q.2) Γ ≤ (d : ℝ) * 1 * (d : ℝ) ^ Γ.length := by
          gcongr
      _ = (d : ℝ) ^ Γ.length * d := by ring

/-- At most `(|V|+1)^n` ordered paths with fuel `n` (slot lists are duplicate-free). -/
theorem qs_bddAbove_opathsN_length [Fintype V] {ord : Finset V → V → List V}
    (hord : ∀ T v, (ord T v).Nodup) (j : V) :
    ∀ (n : ℕ) (T : Finset V) (i : V),
      (SCGen.opathsN ord n T i j).length ≤ (Fintype.card V + 1) ^ n := by
  intro n
  induction n with
  | zero => intro T i; simp [SCGen.opathsN]
  | succ n ih =>
    intro T i
    simp only [SCGen.opathsN]
    split_ifs with hij
    · simp only [List.length_singleton]
      exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    · rw [List.length_flatMap]
      have h1 := List.sum_le_card_nsmul ((SCGen.kids (T.erase i) (ord T i)).map
          (fun p => ((SCGen.opathsN ord n p.1 p.2 j).map (fun γ => p :: γ)).length))
          ((Fintype.card V + 1) ^ n) (by
            intro y hy
            obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
            rw [List.length_map]
            exact ih _ _)
      rw [List.length_map, SCGen.length_kids, smul_eq_mul] at h1
      have h2 : (ord T i).length ≤ Fintype.card V := (hord T i).length_le_card
      calc _ ≤ (ord T i).length * (Fintype.card V + 1) ^ n := h1
        _ ≤ (Fintype.card V + 1) * (Fintype.card V + 1) ^ n :=
          Nat.mul_le_mul_right _ (h2.trans (Nat.le_succ _))
        _ = (Fintype.card V + 1) ^ (n + 1) := by rw [pow_succ, mul_comm]

/-- Each fixed-length row entry `M_l(x,z)` of a valid configuration lies in
`[0, (|V|+1)^{|V|+1} e^{|h| l}]`. -/
theorem qs_bddAbove_mrow [Fintype V] {d : ℕ} (hd : 1 ≤ d) {κ : DescCfg V} {x : V}
    (hκ : κ.Valid G d x) (l : ℕ) (z : V) :
    0 ≤ Mrow G d κ.b κ.τ κ.ord κ.T x l z ∧
      Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤
        ((Fintype.card V : ℝ) + 1) ^ (Fintype.card V + 1) * Real.exp (|SCAng.scH d| * l) := by
  obtain ⟨_, hbκ, hτ, hord⟩ := hκ
  set b' : V → ℝ := bDisc κ.b κ.τ with hb'def
  have hb' : ∀ v, 0 ≤ b' v := fun v => mul_nonneg (hbκ v).1 (Real.exp_pos _).le
  obtain ⟨hp0, hp1⟩ := qs_bddAbove_occf_mem G hb' κ.T x
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 ≤ min κ.τ 1 := le_min hτ zero_le_one
  have hm1 : min κ.τ 1 ≤ 1 := min_le_right _ _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hE : Real.exp (SCAng.scH d * min κ.τ 1 * l) ≤ Real.exp (|SCAng.scH d| * l) := by
    apply Real.exp_le_exp.2
    have h1 : SCAng.scH d * min κ.τ 1 ≤ |SCAng.scH d| * 1 :=
      mul_le_mul (le_abs_self _) hm1 hm0 (abs_nonneg _)
    calc SCAng.scH d * min κ.τ 1 * l ≤ |SCAng.scH d| * 1 * l :=
          mul_le_mul_of_nonneg_right h1 hl0
      _ = |SCAng.scH d| * l := by ring
  -- the terms
  have hterm : ∀ Γ ∈ (SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l),
      0 ≤ ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
          angProd G d b' (SCGen.occf G b' κ.T x) Γ ∧
        ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
          angProd G d b' (SCGen.occf G b' κ.T x) Γ ≤ Real.exp (|SCAng.scH d| * l) := by
    intro Γ hΓ
    have hlen : Γ.length = l := of_decide_eq_true (List.mem_filter.1 hΓ).2
    obtain ⟨hA0, hA1⟩ := qs_bddAbove_angProd G d hb' Γ _ hp0 hp1
    rw [hlen] at hA1
    have hinv0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := pow_nonneg (inv_nonneg.2 hdpos.le) l
    have hexp0 : 0 ≤ Real.exp (SCAng.scH d * min κ.τ 1 * l) := (Real.exp_pos _).le
    refine ⟨mul_nonneg (mul_nonneg hinv0 hexp0) hA0, ?_⟩
    have hcancel : ((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ l = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hdpos.ne', one_pow]
    calc ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
          angProd G d b' (SCGen.occf G b' κ.T x) Γ
        ≤ ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) * (d : ℝ) ^ l :=
          mul_le_mul_of_nonneg_left hA1 (mul_nonneg hinv0 hexp0)
      _ = Real.exp (SCAng.scH d * min κ.τ 1 * l) * (((d : ℝ)⁻¹) ^ l * (d : ℝ) ^ l) := by ring
      _ = Real.exp (SCAng.scH d * min κ.τ 1 * l) := by rw [hcancel, mul_one]
      _ ≤ Real.exp (|SCAng.scH d| * l) := hE
  -- the number of terms
  have hcount : ((((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length : ℕ) : ℝ) ≤
      ((Fintype.card V : ℝ) + 1) ^ (Fintype.card V + 1) := by
    have h1 := List.length_filter_le (fun Γ : List (Finset V × V) => decide (Γ.length = l))
      (SCGen.opaths κ.ord κ.T x z)
    have h2 := qs_bddAbove_opathsN_length (V := V) (fun T v => (hord T v).1) z
      (κ.T.card + 1) κ.T x
    have h3 : (Fintype.card V + 1) ^ (κ.T.card + 1) ≤ (Fintype.card V + 1) ^ (Fintype.card V + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Finset.card_le_univ _))
    have h4 : ((SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l)).length ≤
        (Fintype.card V + 1) ^ (Fintype.card V + 1) :=
      h1.trans (h2.trans h3)
    exact_mod_cast h4
  unfold Mrow
  rw [← hb'def]
  refine ⟨List.sum_nonneg ?_, ?_⟩
  · intro y hy
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hy
    exact (hterm Γ hΓ).1
  · have h := List.sum_le_card_nsmul (((SCGen.opaths κ.ord κ.T x z).filter
        (fun Γ => Γ.length = l)).map (fun Γ =>
          ((d : ℝ)⁻¹) ^ l * Real.exp (SCAng.scH d * min κ.τ 1 * l) *
            angProd G d b' (SCGen.occf G b' κ.T x) Γ))
        (Real.exp (|SCAng.scH d| * l)) (by
          intro y hy
          obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hy
          exact (hterm Γ hΓ).2)
    rw [List.length_map, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le)

/-- The bound on `blockSq`, independent of the configuration. -/
theorem qs_bddAbove_blockSq [Fintype V] {d : ℕ} (hd : 1 ≤ d) {κ : DescCfg V} {x : V}
    (hκ : κ.Valid G d x) (s : ℕ) :
    blockSq G d κ x s ≤ (Fintype.card V : ℝ) * ((s : ℝ) *
      (((Fintype.card V : ℝ) + 1) ^ (Fintype.card V + 1) *
        Real.exp (|SCAng.scH d| * (2 * s)))) ^ 2 := by
  set K : ℝ := ((Fintype.card V : ℝ) + 1) ^ (Fintype.card V + 1) *
    Real.exp (|SCAng.scH d| * (2 * s)) with hKdef
  have hrow : ∀ z, 0 ≤ ∑ l ∈ Ico s (2 * s), Mrow G d κ.b κ.τ κ.ord κ.T x l z ∧
      ∑ l ∈ Ico s (2 * s), Mrow G d κ.b κ.τ κ.ord κ.T x l z ≤ (s : ℝ) * K := by
    intro z
    refine ⟨sum_nonneg fun l _ => (qs_bddAbove_mrow G hd hκ l z).1, ?_⟩
    have h := Finset.sum_le_card_nsmul (Ico s (2 * s))
      (fun l => Mrow G d κ.b κ.τ κ.ord κ.T x l z) K (by
        intro l hl
        have hl2 : (l : ℝ) ≤ 2 * s := by
          have := (Finset.mem_Ico.1 hl).2
          exact_mod_cast this.le
        refine (qs_bddAbove_mrow G hd hκ l z).2.trans ?_
        rw [hKdef]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hl2 (abs_nonneg _)))
    rw [Nat.card_Ico, nsmul_eq_mul] at h
    have hs : ((2 * s - s : ℕ) : ℝ) = s := by
      rw [show 2 * s - s = s by omega]
    rw [hs] at h
    exact h
  unfold blockSq
  calc ∑ z, (∑ l ∈ Ico s (2 * s), Mrow G d κ.b κ.τ κ.ord κ.T x l z) ^ 2
      ≤ ∑ _z : V, ((s : ℝ) * K) ^ 2 :=
        sum_le_sum fun z _ => pow_le_pow_left₀ (hrow z).1 (hrow z).2 2
    _ = (Fintype.card V : ℝ) * ((s : ℝ) * K) ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end qsbdd

/-- **[QS-BDD]** (frozen `N.qs_bddAbove`, `SCClkRowsNodes.lean` v1 line 235; signature verbatim).
The set defining `q_s(x)` is bounded above, so `qs` is the true supremum. -/
theorem qs_bddAbove {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (x : V) (s : ℕ) :
    BddAbove ((fun κ : DescCfg V => blockSq G d κ x s) '' {κ | κ.Valid G d x}) := by
  refine ⟨(Fintype.card V : ℝ) * ((s : ℝ) *
      (((Fintype.card V : ℝ) + 1) ^ (Fintype.card V + 1) *
        Real.exp (|SCAng.scH d| * (2 * s)))) ^ 2, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  exact qs_bddAbove_blockSq G hd hκ s

/-- The name requested by the prover task (same frozen signature). -/
theorem qs_bddAbove_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (x : V) (s : ℕ) :
    BddAbove ((fun κ : DescCfg V => blockSq G d κ x s) '' {κ | κ.Valid G d x}) :=
  qs_bddAbove G hd x s

/-- Bridge check: the node as its `Stmt` proposition (`QsBddStmt`, SCClkRowsDefsStmt). -/
theorem qs_bddAbove_asStmt (d : ℕ) : QsBddStmt d :=
  fun G _ hd x s => qs_bddAbove G hd x s

end NP
end SCClkRows
end CritFPTAS
