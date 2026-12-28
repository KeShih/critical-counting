import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.WalksCycleB
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# scclkrows node `c8` ([C8]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 343 (`CritFPTAS.SCClkRows.N.c8`), signature copied
verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2).
No `may_assume` hypotheses. `c8_proof` is the theorem under the prover-task name, `c8` the same
theorem under its plan name, `c8_asStmt : C8Stmt d` the consumer form (used by `c6`).

Source (clocks.md (C8): "The identical paths in `u_s` contribute at most `C d^{-s/2}`. The rest,
denoted by `u_s^≠`, obey `Σ_{s≥4} u_s^≠ ≤ C Σ_{k≥0} d^{-k} G_k D`"). The second part is walks.md
§2.3, (17) (green.tex Lemma `lem:distinct`), which is already formalised in the root as
`Walks.Hc_le`; this node is a bridge to it.

## Proof

* **Identical paths** (`c8_uId_le`, constant `3`). Regroup by length:
  `s·u^=_s(x) = Σ_{l ∈ [s/2,2s)} d^{-l} Σ_y G_l(x,y)` (`c8_sum_len`). The number of simple paths of
  length `l` from `x` is at most `(d+1)d^{l-1}`, i.e. `Σ_y G_l(x,y) ≤ (d+1)/d` (`c8_sum_greenLen_le`:
  reversed, a path is a live prefix of length `l+1` ending at `x` with `d^{-l} ≤ ((d+1)/d) π(l)`,
  and the live prefixes of a fixed length have total `π`-mass `survLen ≤ 1`). The geometric tail
  `Σ_{l ≥ s/2} d^{-l} ≤ 2 d^{-s/2}` (`d ≥ 2`) and `1/s ≤ 1` give `u^=_s ≤ 3 d^{-s/2}`.
* **Distinct paths.** In list form (`Walks.pl`, `Walks.wd`) with the window
  `W_s(x,y) = {c ∈ pl x y : s/2 ≤ |c| < 2s}` (`c8W`), `s(u_s − u^=_s)(x) =
  Σ_y Σ_{c ∈ W} Σ_{c' ∈ W∖{c}} wd c · wd c'` (`c8_us_sub`). For `s = 2^k` the window `[2^{k-1}, 2^{k+1})`
  lies in walks.md's `J_k = [2^{k-2}, 2^{k+1}]` (`Walks.inJ`), so the `k`-th term is at most
  `2^{-k} E_{2^k}(x) = 2^{-k} Walks.offJ G d k x`; for `k ≥ |V|` the window is empty (simple paths
  have fewer than `|V|` edges and `2^{k-1} ≥ k`), so the scale sum is at most
  `Walks.Hc G d x = Σ_{2 ≤ k < |V|} 2^{-k} offJ k x` (`c8_dist_le_Hc`). Then the root theorem
  `Walks.Hc_le` (first divergence / first reunion decomposition into a common prefix paid twice, an
  oriented simple cycle through its end with a marked reunion point, and two tails bounded by the
  bubble `B = max_x Σ_y G(x,y)²`; `Σ_{r ≥ |C|/4} 1/r ≤ 8/|C|` absorbs the `|C|` reunion points)
  gives `≤ 16 B Σ_y Σ_{π : x → y} d^{-2|π|} D(y)`, and
  `Σ_{π : x → y} d^{-2|π|} = Σ_{m < |V|} d^{-m} G_m(x,y)` (`c8_rhs_eq`). `B` comes from the root
  theorem `Walks.green_square_sum` (walks.md (T1)) and is fixed before the graph.
* Constant: `C = 3 + 16 max(B, 0)`.

Reused (exact names): `Walks.Hc_le`, `Walks.Hc`, `Walks.offJ`, `Walks.offJ_eq`, `Walks.pJ`,
`Walks.inJ`, `Walks.pl`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.cycD` (= `cycleSum`, `rfl`),
`Walks.length_lt_card_of_mem_pl`, `Walks.sum_pl_symm`, `Walks.sum_pl_to_live`
(WalksCycleA/B/C); `Walks.green_square_sum` (Walks); `Walks.sum_path_eq_sum_live`,
`Walks.liveSet`, `Walks.mem_liveSet`, `Walks.liveWt` (WalksModel); `Walks.live_ne_nil` (WalksT4);
`Walks.survLen`, `Walks.survLen_le_one` (WalksPaths); `Walks.greenLen` (WalksDefs); the per-path
comparison `d^{-l} ≤ ((d+1)/d) π` is adapted from `SCTransport.gn_greenLen_le_Ssurv`
(`SCTransportN_greenLen_le_nbMat`, not in the root); Mathlib `geom_sum_Ico_le_of_lt_one`,
`Finset.sum_ite_eq`, `Finset.sum_comm`, `Finset.sum_mul_sum`, `Finset.add_sum_erase`,
`Finset.erase_subset_erase`, `Nat.lt_two_pow_self`. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section c8helpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Regrouping a doubled-weight path sum by lengths:
`Σ_{a ≤ l < b} d^{-l} G_l(x,y) = Σ_{π : x → y, a ≤ |π| < b} d^{-2|π|}`. -/
theorem c8_sum_len (a b : ℕ) (x y : V) :
    ∑ l ∈ Ico a b, ((d : ℝ)⁻¹) ^ l * Walks.greenLen G d l x y =
      ∑ p : G.Path x y,
        (if a ≤ p.1.length ∧ p.1.length < b then (((d : ℝ)⁻¹) ^ p.1.length) ^ 2 else 0) := by
  unfold Walks.greenLen
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_Ico]
  split_ifs <;> ring

/-- A path sum with a length predicate, as a sum over path lists (`Walks.pl`). -/
theorem c8_path_list (P : ℕ → Prop) [DecidablePred P] (g : ℕ → ℝ) (x y : V) :
    ∑ p ∈ (univ : Finset (G.Path x y)).filter (fun p => P p.1.length), g p.1.length =
      ∑ c ∈ (Walks.pl G x y).filter (fun c => P (c.length - 1)), g (c.length - 1) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Walks.sum_path_eq_sum_live G (fun n => if P n then g n else 0) x y

/-- `Σ_y G_l(x,y) ≤ (d+1)/d`: at most `(d+1) d^{l-1}` simple paths of length `l` start at `x`. -/
theorem c8_sum_greenLen_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (x : V) :
    ∑ y, Walks.greenLen G d l x y ≤ ((d : ℝ) + 1) / d := by
  set f : ℕ → ℝ := fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0 with hf
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ y, Walks.greenLen G d l x y = ∑ c ∈ Walks.pl G x y, f (c.length - 1) := by
    intro y
    unfold Walks.greenLen
    rw [Finset.sum_filter]
    exact Walks.sum_path_eq_sum_live G f x y
  have h2 : ∑ y, ∑ c ∈ Walks.pl G x y, f (c.length - 1) =
      ∑ c ∈ Walks.liveSet G x, f (c.length - 1) := by
    rw [← Walks.sum_pl_to_live (G := G) (fun c => f (c.length - 1)) x]
    exact Finset.sum_congr rfl fun y _ => Walks.sum_pl_symm (G := G) (fun n => f (n - 1)) x y
  have h3 : ∀ c ∈ Walks.liveSet G x, f (c.length - 1) ≤
      ((d : ℝ) + 1) / d * (if c.length = l + 1 then Walks.liveWt d c else 0) := by
    intro c hc
    have hne := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hc)
    have hpos : 1 ≤ c.length := List.length_pos_iff.2 hne
    by_cases hj : c.length = l + 1
    · have hlj : c.length - 1 = l := by omega
      rw [if_pos hj, hf]
      simp only
      rw [if_pos hlj, hlj]
      unfold Walks.liveWt
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hdpos, one_mul]
        linarith
      · rw [if_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        have hk : c.length - 2 = k := by omega
        rw [hk]
        refine le_of_eq ?_
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
        rw [pow_succ]
        field_simp
    · have hlj : ¬ c.length - 1 = l := by omega
      rw [if_neg hj, mul_zero, hf]
      simp only
      rw [if_neg hlj]
  calc ∑ y, Walks.greenLen G d l x y = ∑ c ∈ Walks.liveSet G x, f (c.length - 1) := by
        rw [← h2]; exact Finset.sum_congr rfl fun y _ => h1 y
    _ ≤ ∑ c ∈ Walks.liveSet G x,
          ((d : ℝ) + 1) / d * (if c.length = l + 1 then Walks.liveWt d c else 0) :=
        Finset.sum_le_sum h3
    _ = ((d : ℝ) + 1) / d * Walks.survLen G d x (l + 1) := by
        rw [← Finset.mul_sum, Walks.survLen, Finset.sum_filter]
    _ ≤ ((d : ℝ) + 1) / d * 1 :=
        mul_le_mul_of_nonneg_left (Walks.survLen_le_one hd hdeg x (l + 1)) (by positivity)
    _ = ((d : ℝ) + 1) / d := mul_one _

/-- **Identical paths** (clocks.md (C8), first part): `u^=_s(x) ≤ 3 d^{-s/2}` for `s ≥ 1`. -/
theorem c8_uId_le (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℕ} (hs : 1 ≤ s) (x : V) :
    uId G d s x ≤ 3 * ((d : ℝ)⁻¹) ^ (s / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have e : uId G d s x = (1 / (s : ℝ)) *
      ∑ l ∈ Ico (s / 2) (2 * s), ((d : ℝ)⁻¹) ^ l * ∑ y, Walks.greenLen G d l x y := by
    unfold uId
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [c8_sum_len, Finset.sum_filter]
  have hinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hdpos (by norm_num)]; linarith
  have hs1 : 1 / (s : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hs)]; exact_mod_cast hs
  have hs0 : 0 ≤ 1 / (s : ℝ) := by positivity
  have hq : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
    rw [div_le_iff₀ hdpos]; linarith
  have hg : ∑ l ∈ Ico (s / 2) (2 * s), ((d : ℝ)⁻¹) ^ l ≤ 2 * ((d : ℝ)⁻¹) ^ (s / 2) := by
    refine (geom_sum_Ico_le_of_lt_one hinv0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (s / 2) := by positivity
    nlinarith
  have hg0 : 0 ≤ ∑ l ∈ Ico (s / 2) (2 * s), ((d : ℝ)⁻¹) ^ l :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc uId G d s x = _ := e
    _ ≤ (1 / (s : ℝ)) * ∑ l ∈ Ico (s / 2) (2 * s), ((d : ℝ)⁻¹) ^ l * (((d : ℝ) + 1) / d) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hs0
        exact mul_le_mul_of_nonneg_left (c8_sum_greenLen_le G d hd1 hdeg l x) (by positivity)
    _ = (1 / (s : ℝ)) * ((((d : ℝ) + 1) / d) * ∑ l ∈ Ico (s / 2) (2 * s), ((d : ℝ)⁻¹) ^ l) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ 1 * ((3 / 2) * (2 * ((d : ℝ)⁻¹) ^ (s / 2))) := by
        refine mul_le_mul hs1 (mul_le_mul hq hg hg0 (by norm_num)) ?_ (by norm_num)
        exact mul_nonneg (by positivity) hg0
    _ = 3 * ((d : ℝ)⁻¹) ^ (s / 2) := by ring

/-- The window `W_s(x,y)`: path lists `x → y` with `s/2 ≤ length < 2s` (as in `us`, `uId`). -/
def c8W (s : ℕ) (x y : V) : Finset (List V) :=
  (Walks.pl G x y).filter (fun c => s / 2 ≤ c.length - 1 ∧ c.length - 1 < 2 * s)

/-- `G_{[s/2,2s)}(x,y) = Σ_{c ∈ W_s(x,y)} d^{-|c|}`. -/
theorem c8_greenIco_eq (s : ℕ) (x y : V) :
    greenIco G d (s / 2) (2 * s) x y = ∑ c ∈ c8W G s x y, Walks.wd d c := by
  unfold greenIco
  have h := c8_sum_len G d (s / 2) (2 * s) x y
  calc ∑ l ∈ Ico (s / 2) (2 * s), Walks.greenLen G d l x y
      = ∑ p ∈ (univ : Finset (G.Path x y)).filter
          (fun p => s / 2 ≤ p.1.length ∧ p.1.length < 2 * s), ((d : ℝ)⁻¹) ^ p.1.length := by
        unfold Walks.greenLen
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_Ico]
    _ = ∑ c ∈ c8W G s x y, Walks.wd d c :=
        c8_path_list G (fun n => s / 2 ≤ n ∧ n < 2 * s) (fun n => ((d : ℝ)⁻¹) ^ n) x y

/-- The identical-path sum in list form: `Σ_{π ∈ I_s} d^{-2|π|} = Σ_{c ∈ W_s} wd(c)²`. -/
theorem c8_id_eq (s : ℕ) (x y : V) :
    ∑ p ∈ (univ : Finset (G.Path x y)).filter
        (fun p => s / 2 ≤ p.1.length ∧ p.1.length < 2 * s), (((d : ℝ)⁻¹) ^ p.1.length) ^ 2 =
      ∑ c ∈ c8W G s x y, Walks.wd d c ^ 2 :=
  c8_path_list G (fun n => s / 2 ≤ n ∧ n < 2 * s) (fun n => (((d : ℝ)⁻¹) ^ n) ^ 2) x y

/-- `s (u_s − u^=_s)(x) = Σ_y Σ_{c ≠ c' ∈ W_s(x,y)} wd c · wd c'` (ordered pairs of distinct paths). -/
theorem c8_us_sub (s : ℕ) (x : V) :
    us G d s x - uId G d s x = (1 / (s : ℝ)) *
      ∑ y, ∑ c ∈ c8W G s x y, ∑ c' ∈ (c8W G s x y).erase c, Walks.wd d c * Walks.wd d c' := by
  unfold us uId
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [c8_greenIco_eq, c8_id_eq, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.add_sum_erase _ _ hc]
  ring

/-- One dyadic scale `s = 2^k`, `k ≥ 2`: at most `2^{-k} E_{2^k}(x)` (walks.md's `offJ`) for
`k < |V|`, and `0` for `k ≥ |V|` (empty window). -/
theorem c8_term_le {k : ℕ} (hk : 2 ≤ k) (x : V) :
    us G d (2 ^ k) x - uId G d (2 ^ k) x ≤
      if k < Fintype.card V then (1 / 2 : ℝ) ^ k * Walks.offJ G d k x else 0 := by
  rw [c8_us_sub]
  have hcast : (1 / (((2 ^ k : ℕ)) : ℝ)) = (1 / 2 : ℝ) ^ k := by
    push_cast; rw [div_pow, one_pow]
  rw [hcast]
  have hp1 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show k = (k - 2) + 2 by omega, pow_add]; simp; ring
  have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  split_ifs with hkn
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Walks.offJ_eq]
    refine Finset.sum_le_sum fun y _ => ?_
    have hsub : c8W G (2 ^ k) x y ⊆ Walks.pJ G k x y := by
      intro c hc
      rw [c8W, Finset.mem_filter] at hc
      rw [Walks.pJ, Finset.mem_filter]
      refine ⟨hc.1, ?_, ?_⟩ <;> omega
    have hnn : ∀ c c' : List V, 0 ≤ Walks.wd d c * Walks.wd d c' := fun c c' =>
      mul_nonneg (Walks.wd_nonneg d c) (Walks.wd_nonneg d c')
    calc ∑ c ∈ c8W G (2 ^ k) x y, ∑ c' ∈ (c8W G (2 ^ k) x y).erase c, Walks.wd d c * Walks.wd d c'
        ≤ ∑ c ∈ c8W G (2 ^ k) x y, ∑ c' ∈ (Walks.pJ G k x y).erase c,
            Walks.wd d c * Walks.wd d c' :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase c hsub) fun _ _ _ => hnn _ _
      _ ≤ ∑ c ∈ Walks.pJ G k x y, ∑ c' ∈ (Walks.pJ G k x y).erase c,
            Walks.wd d c * Walks.wd d c' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => hnn _ _
  · have hempty : ∀ y, c8W G (2 ^ k) x y = ∅ := by
      intro y
      rw [c8W, Finset.filter_eq_empty_iff]
      intro c hc
      have h1 := Walks.length_lt_card_of_mem_pl hc
      have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [show k = (k - 1) + 1 by omega, pow_succ]; simp; ring
      omega
    simp [hempty]

/-- The dyadic scale sum of the distinct-path parts is at most `H(x) = Walks.Hc G d x`. -/
theorem c8_dist_le_Hc (x : V) :
    ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x) ≤ Walks.Hc G d x := by
  calc ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x)
      ≤ ∑ k ∈ Ico 2 (Fintype.card V + 2),
          (if k < Fintype.card V then (1 / 2 : ℝ) ^ k * Walks.offJ G d k x else 0) :=
        Finset.sum_le_sum fun k hk => c8_term_le G d (Finset.mem_Ico.1 hk).1 x
    _ = Walks.Hc G d x := by
        rw [← Finset.sum_filter, Walks.Hc]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega

/-- `Σ_{m < |V|} d^{-m} Σ_y G_m(x,y) D(y) = Σ_y Σ_{π : x → y} d^{-2|π|} D(y)` (list form). -/
theorem c8_rhs_eq (x : V) :
    ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
        ∑ y, Walks.greenLen G d m x y * cycleSum G d y =
      ∑ y, ∑ π ∈ Walks.pl G x y, Walks.wd d π ^ 2 * Walks.cycD G d y := by
  have hrow : ∀ y, ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m * Walks.greenLen G d m x y =
      ∑ π ∈ Walks.pl G x y, Walks.wd d π ^ 2 := by
    intro y
    rw [Finset.range_eq_Ico, c8_sum_len]
    have e1 : ∀ p : G.Path x y, (if 0 ≤ p.1.length ∧ p.1.length < Fintype.card V then
        (((d : ℝ)⁻¹) ^ p.1.length) ^ 2 else 0) = (((d : ℝ)⁻¹) ^ p.1.length) ^ 2 := fun p =>
      if_pos ⟨Nat.zero_le _, p.2.length_lt⟩
    simp_rw [e1]
    exact Walks.sum_path_eq_sum_live G (fun n => (((d : ℝ)⁻¹) ^ n) ^ 2) x y
  calc ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
        ∑ y, Walks.greenLen G d m x y * cycleSum G d y
      = ∑ y, (∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m * Walks.greenLen G d m x y) *
          cycleSum G d y := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ y, ∑ π ∈ Walks.pl G x y, Walks.wd d π ^ 2 * Walks.cycD G d y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hrow, Finset.sum_mul]
        rfl

end c8helpers

/-- **[C8]** (clocks.md (C8): "The identical paths in `u_s` contribute at most `C d^{-s/2}`. The rest,
denoted by `u_s^≠`, obey `Σ_{s≥4} u_s^≠ ≤ C Σ_{k≥0} d^{-k} G_k D`"). Proof under the prover-task
name. -/
theorem c8_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
        (∀ k : ℕ, 2 ≤ k → uId G d (2 ^ k) x ≤ C * ((d : ℝ)⁻¹) ^ (2 ^ k / 2)) ∧
        ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x) ≤
          C * ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
            ∑ y, Walks.greenLen G d m x y * cycleSum G d y := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  refine ⟨3 + 16 * max B 0, by positivity, fun V _ _ G _ hdeg x => ⟨fun k hk => ?_, ?_⟩⟩
  · have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine (c8_uId_le G d hd hdeg hpow x).trans ?_
    have : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (2 ^ k / 2) := by positivity
    have hB' : (0 : ℝ) ≤ 16 * max B 0 := by positivity
    nlinarith
  · have hBV := hB V G hdeg
    have hS0 : 0 ≤ ∑ y, ∑ π ∈ Walks.pl G x y, Walks.wd d π ^ 2 * Walks.cycD G d y :=
      Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun π _ =>
        mul_nonneg (sq_nonneg _) (Walks.cycD_nonneg d y)
    rw [c8_rhs_eq]
    calc ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x)
        ≤ Walks.Hc G d x := c8_dist_le_Hc G d x
      _ ≤ 16 * B * ∑ y, ∑ π ∈ Walks.pl G x y, Walks.wd d π ^ 2 * Walks.cycD G d y :=
          Walks.Hc_le hBV x
      _ ≤ (3 + 16 * max B 0) *
            ∑ y, ∑ π ∈ Walks.pl G x y, Walks.wd d π ^ 2 * Walks.cycD G d y := by
          refine mul_le_mul_of_nonneg_right ?_ hS0
          have := le_max_left B 0
          linarith

/-- **[C8]** under its plan name (§11.2); signature verbatim from the frozen template. -/
theorem c8 {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V,
        (∀ k : ℕ, 2 ≤ k → uId G d (2 ^ k) x ≤ C * ((d : ℝ)⁻¹) ^ (2 ^ k / 2)) ∧
        ∑ k ∈ Ico 2 (Fintype.card V + 2), (us G d (2 ^ k) x - uId G d (2 ^ k) x) ≤
          C * ∑ m ∈ range (Fintype.card V), ((d : ℝ)⁻¹) ^ m *
            ∑ y, Walks.greenLen G d m x y * cycleSum G d y :=
  c8_proof hd

/-- Consumer form: the node discharges the `may_assume` proposition `C8Stmt d`
(`SCClkRowsDefsStmt.lean`) used by `c6`. -/
theorem c8_asStmt {d : ℕ} (hd : 2 ≤ d) : C8Stmt d := c8 hd

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.c8_proof
#print axioms CritFPTAS.SCClkRows.NP.c8
#print axioms CritFPTAS.SCClkRows.NP.c8_asStmt
