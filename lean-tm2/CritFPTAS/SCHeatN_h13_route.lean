import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h13_route` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11 (plan), §12 (this
proof). This file proves the frozen statement `CritFPTAS.SCHeat.h13_route` of `SCHeatNodes.lean`
(restated verbatim below as `CritFPTAS.SCHeat.N.h13_route`) from its single `may_assume` entry,
`tree_rec`, taken as the explicit hypothesis `H_tree_rec` (verbatim the frozen statement of
`tree_rec`, at `α : Type`, since `h13_route` quantifies over `α : Type`). It does **not** import
`SCHeatNodes`. The alias `CritFPTAS.SCHeat.h13_route_proof` has the same type.

heat.md (H13): "In the full critical forward tree of depth `s` one also has, for every `ε>0`, the
deterministic bound `sup T_γ≤C_εd^{−(1−ε)s}`. Indeed all but boundedly many final steps have every
input uniformly close to `p=1/d` by (H4)'s scalar comparison with the constant fixed point, so their
factors are at most `d^{−1+ε}`. This last statement holds on a balanced regular branch up to any
leaf by the same argument with the shortest remaining distance." G3 S5: "prove the stronger,
quantifier-free form `T_γ≤Cd^{−s}exp(C√s)`."

## Proof
* **Pins as leaf values** (`h13_route_rec`). Under the assignment `τ` the free sites are
  `S' = pinS S P lab τ`. Give a pin the value `1` if it is occupied and `0` if it is vacant, and
  any other word its message `p_c = occMsg S' lam c` (`h13_route_Q`). Then at every noninitial
  `u ∈ S`, `p_u = parOcc λ_c (Q ∘ children)`: for `u ∈ S'` this is `tree_rec` on `S'` (a vacant pin
  child is not a free site, so its message is `0`); for `u ∉ S'` an occupied pin child gives the
  factor `1 − 1 = 0`, and `p_u = 0` by `tree_rec`.
* **Sandwich on words over `α`** (`h13_route_sand`). By `IsCritReg` and `PinTree.branch` every
  noninitial `u ∈ S` has exactly `d` children in `S ∪ P`; the other slots carry `0`. If no pin lies
  below `u` at relative depth `≤ k`, then `p_u ∈ I_{k+1}` (`SCAng.sandI`): induction on `k`, one
  row at a time (`h13_route_row_mem`, monotonicity of the critical row as in `SCAng.fwdV_mem_uIcc`,
  with the product over `α` restricted to the `d` live slots). No relabelling of the tree into
  `Fin d` words is needed.
* **Vertex bound** (`h13_route_vert`). By balance, at `u = γ.take j ∈ S` every pin below `u` has
  remaining distance `≥ (|γ|−j)/K_bal`, so `p_u ∈ I_k` with `k = ⌈(|γ|−j)/K_bal⌉₊ ≥ 1`. Since
  `1/d ∈ I_k` (`SCAng.sand_fixed`) and `|I_k| ≤ C_w/√k` (`SCAng.sand_width`),
  `p_u ≤ 1/d + C_w√K_bal/√(|γ|−j)`. A word off `S` has message `0`.
* **Route factors.** For `1 ≤ t < |γ|`, `√(p_{γ|t} p_{γ|t+1}) ≤ d⁻¹(1 + c₁/√(|γ|−t))` with
  `c₁ = d C_w √(2K_bal)` (for `t+1 < |γ|` use `|γ|−t−1 ≥ (|γ|−t)/2`; the pin `γ` itself has message
  `0`). The root factor is `≤ 1` (messages in `[0,1]`); dividing it by `d` (`h13_route_pathW_root`)
  costs a factor `d`. `SCRP.rp_sqrt` on the first `m = |γ|−C₀` steps gives
  `truncRoute ≤ d·d^{−m}e^{2c₁√m} ≤ d^{C₀+1} d^{−|γ|} e^{2c₁√|γ|}`; take
  `C = max(d^{C₀+1}, 2c₁)`, fixed before the alphabet and the tree (P16).

Reused: `SCRP.rp_sqrt`, `SCRP.truncRoute`, `SCRP.parOcc`; `SCAng.sandI`, `SCAng.sandI_one`,
`SCAng.sandI_succ`, `SCAng.sand_fixed`, `SCAng.sand_width`, `SCAng.fwd`, `SCAng.fwd_one`,
`SCAng.iter_mem`, `SCAng.iter_succ'`, `SCAng.ratio_mono` (`SCAngSSM`); `SCAng.pathW`,
`SCAng.pathW_cons`, `SCAng.pathW_nil`, `SCAng.shift` (`SCAngTree`);
`SCAn.Poisson.hcWt_pos`, `SCAn.Poisson.mem_indepSets_iff`; `CritFPTAS.lamc_pos`; Mathlib/core
`Finset.prod_subset`, `Finset.prod_le_prod₀`, `Finset.prod_const`, `Finset.prod_eq_zero`,
`Set.uIcc_of_le`, `Set.uIcc_of_ge`, `Set.uIcc_subset_uIcc`, `Set.abs_sub_le_of_uIcc_subset_uIcc`,
`Nat.ceil_le`, `Nat.ceil_pos`, `Nat.le_ceil`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul_self`,
`Real.sqrt_mul`, `Real.sqrt_div'`, `Real.sqrt_le_one`, `div_le_div_of_nonneg_left`,
`List.take_prefix`, `List.take_take`, `List.getElem_take`, `List.take_succ_eq_append_getElem`,
`List.take_of_length_le`, `List.dropLast_concat`, `List.dropLast_append_getLast`,
`List.prefix_append`, `List.IsPrefix.length_le`. Adapted copies (not in the root): the 10-line
`SCHeatN_h4a.h4a_marg_mem` (→ `h13_route_marg_mem`) and the 3-line
`ProbeK5.sand_diam`/`sandI_near` (inlined in `h13_route_vert`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section H13

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Gibbs marginals lie in `[0,1]` (positive activities on the free sites). Adapted copy of
`SCHeatN_h4a.h4a_marg_mem` (not in the root). -/
lemma h13_route_marg_mem (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (x : List α) : 0 ≤ marg S lam x ∧ marg S lam x ≤ 1 := by
  have hw : ∀ I : Cfg S, 0 < wt S lam I := fun I => hcWt_pos (treeG α) hlam I
  have hne : (univ : Finset (Cfg S)).Nonempty :=
    ⟨⟨∅, (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩⟩,
      mem_univ _⟩
  have hZ : 0 < hcZ S lam := sum_pos (fun I _ => hw I) hne
  have hind : ∀ J, 0 ≤ ind x J ∧ ind x J ≤ 1 := fun J => by
    unfold ind; split_ifs <;> norm_num
  unfold marg hcE
  constructor
  · exact div_nonneg (sum_nonneg fun I _ => mul_nonneg (hw I).le (hind _).1) hZ.le
  · rw [div_le_one hZ]
    unfold hcZ
    exact sum_le_sum fun I _ => mul_le_of_le_one_right (hw I).le (hind _).2

/-- Messages lie in `[0,1]`. -/
lemma h13_route_occ_mem (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (u : List α) : 0 ≤ occMsg S lam u ∧ occMsg S lam u ≤ 1 :=
  h13_route_marg_mem _ lam (fun v hv => hlam v (mem_filter.1 hv).1) u

/-- One critical row with `d` live slots `A` (the other slots carry `0`), inputs in `[a,b]`:
the parent lies in `[f(b), f(a)]`. -/
lemma h13_route_row_le {d : ℕ} (hd : 2 ≤ d) (A : Finset α) (hA : A.card = d) (x : α → ℝ)
    (hx0 : ∀ i, i ∉ A → x i = 0) {a b : ℝ} (_ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1)
    (hxA : ∀ i ∈ A, a ≤ x i ∧ x i ≤ b) :
    fwd d b ≤ parOcc (lamc d) x ∧ parOcc (lamc d) x ≤ fwd d a := by
  have hl := (lamc_pos hd).le
  have hprod : ∏ i, (1 - x i) = ∏ i ∈ A, (1 - x i) :=
    (prod_subset (subset_univ A) (fun i _ hi => by rw [hx0 i hi, sub_zero])).symm
  have h1 : (1 - b) ^ d ≤ ∏ i ∈ A, (1 - x i) := by
    rw [← hA, ← prod_const]
    exact prod_le_prod₀ (fun i _ => by linarith) (fun i hi => by linarith [(hxA i hi).2])
  have h2 : ∏ i ∈ A, (1 - x i) ≤ (1 - a) ^ d := by
    rw [← hA, ← prod_const]
    exact prod_le_prod₀ (fun i hi => by linarith [(hxA i hi).2])
      (fun i hi => by linarith [(hxA i hi).1])
  have hb0 : 0 ≤ (1 - b) ^ d := pow_nonneg (by linarith) d
  unfold parOcc fwd
  rw [hprod]
  exact ⟨ratio_mono hl hb0 h1, ratio_mono hl (hb0.trans h1) h2⟩

/-- The row bound in interval form (`SCAng.fwdV_mem_uIcc` on a general alphabet). -/
lemma h13_route_row_mem {d : ℕ} (hd : 2 ≤ d) (A : Finset α) (hA : A.card = d) (x : α → ℝ)
    (hx0 : ∀ i, i ∉ A → x i = 0) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hxA : ∀ i ∈ A, x i ∈ Set.uIcc a b) :
    parOcc (lamc d) x ∈ Set.uIcc (fwd d a) (fwd d b) := by
  rcases le_total a b with hab | hab
  · have h := h13_route_row_le hd A hA x hx0 ha.1 hab hb.2 (fun i hi => by
      have := hxA i hi; rwa [Set.uIcc_of_le hab] at this)
    rw [Set.uIcc_of_ge (h.1.trans h.2)]
    exact h
  · have h := h13_route_row_le hd A hA x hx0 hb.1 hab ha.2 (fun i hi => by
      have := hxA i hi; rwa [Set.uIcc_of_ge hab] at this)
    rw [Set.uIcc_of_le (h.1.trans h.2)]
    exact h

/-- **Sandwich on words** (`SCAng.sand_mem` on a general alphabet with pinned leaves). If every
noninitial free site has exactly `d` children in `S ∪ P`, the messages `p` satisfy the critical
recursion with leaf values `Q ∈ [0,1]` (`Q = p` off the pins), and no pin lies below `u` within
relative depth `k`, then `p_u ∈ I_{k+1}`. -/
lemma h13_route_sand {d : ℕ} (hd : 2 ≤ d) (S P : Finset (List α)) (p Q : List α → ℝ)
    (hrec : ∀ u ∈ S, u ≠ [] → p u = parOcc (lamc d) (fun i => Q (u ++ [i])))
    (hQp : ∀ c, c ∉ P → Q c = p c) (hQ : ∀ c, 0 ≤ Q c ∧ Q c ≤ 1)
    (hp0 : ∀ c, c ∉ S → p c = 0)
    (hcard : ∀ u ∈ S, u ≠ [] → (univ.filter (fun i => u ++ [i] ∈ S ∪ P)).card = d) :
    ∀ k : ℕ, ∀ u ∈ S, u ≠ [] → (∀ γ' ∈ P, u <+: γ' → u.length + (k + 1) ≤ γ'.length) →
      p u ∈ sandI d (k + 1) := by
  have hoff : ∀ u : List α, ∀ i, i ∉ univ.filter (fun i => u ++ [i] ∈ S ∪ P) →
      (fun i => Q (u ++ [i])) i = 0 := by
    intro u i hi
    simp only [mem_filter, mem_univ, true_and, mem_union, not_or] at hi
    show Q (u ++ [i]) = 0
    rw [hQp _ hi.2, hp0 _ hi.1]
  intro k
  induction k with
  | zero =>
    intro u hu hu0 _
    have h := h13_route_row_mem hd _ (hcard u hu hu0) (fun i => Q (u ++ [i])) (hoff u)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (fun i _ => by rw [Set.uIcc_of_le zero_le_one]; exact hQ _)
    rw [fwd_one hd] at h
    show p u ∈ sandI d 1
    rw [sandI_one, hrec u hu hu0]
    exact h
  | succ k ih =>
    intro u hu hu0 hpin
    have hkid : ∀ i ∈ univ.filter (fun i => u ++ [i] ∈ S ∪ P),
        (fun i => Q (u ++ [i])) i ∈ sandI d (k + 1) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi
      have hnP : u ++ [i] ∉ P := fun hP => by
        have := hpin _ hP (List.prefix_append u [i])
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hS : u ++ [i] ∈ S := hi.resolve_right hnP
      show Q (u ++ [i]) ∈ sandI d (k + 1)
      rw [hQp _ hnP]
      refine ih _ hS (by simp) (fun γ' hγ' hpre => ?_)
      have := hpin γ' hγ' ((List.prefix_append u [i]).trans hpre)
      simp only [List.length_append, List.length_singleton]
      omega
    have h := h13_route_row_mem hd _ (hcard u hu hu0) (fun i => Q (u ++ [i])) (hoff u)
      (iter_mem hd (k + 1)) (iter_mem hd k)
      (fun i hi => by have := hkid i hi; rwa [sandI_succ] at this)
    rw [iter_succ' (k + 1), iter_succ' k] at h
    rw [sandI_succ, hrec u hu hu0]
    exact h

/-- The pinned value of a word under the assignment `τ`: an occupied pin is `1`, a vacant pin `0`,
any other word carries its message in `pinS S P lab τ`. -/
def h13_route_Q (S P : Finset (List α)) {Z : Type*} (lab : List α → Z) (lam : List α → ℝ)
    (τ : Z → Bool) (c : List α) : ℝ :=
  if c ∈ P then (if τ (lab c) = true then 1 else 0) else occMsg (pinS S P lab τ) lam c

lemma h13_route_Q_mem {S P : Finset (List α)} {Z : Type*} (lab : List α → Z)
    {lam : List α → ℝ} (hpos : ∀ v ∈ S, 0 < lam v) (τ : Z → Bool) (c : List α) :
    0 ≤ h13_route_Q S P lab lam τ c ∧ h13_route_Q S P lab lam τ c ≤ 1 := by
  unfold h13_route_Q
  split_ifs
  · norm_num
  · norm_num
  · exact h13_route_occ_mem _ lam (fun v hv => hpos v (mem_filter.1 hv).1) c

/-- **Pins as leaf values**: at a noninitial free site of a critical regular pinned tree, the
message under `τ` is the critical row of the pinned values of its children. -/
lemma h13_route_rec
    (hrec : ∀ (S : Finset (List α)) (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ v : List α,
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} {lamLo : ℝ} (hlo : 0 < lamLo) {S P : Finset (List α)} {lam : List α → ℝ}
    (hP : PinTree d lamLo S P lam) (hC : IsCritReg d S P lam) {Z : Type*} (lab : List α → Z)
    (τ : Z → Bool) (u : List α) (hu : u ∈ S) (hu0 : u ≠ []) :
    occMsg (pinS S P lab τ) lam u =
      parOcc (lamc d) (fun i => h13_route_Q S P lab lam τ (u ++ [i])) := by
  have hpos : ∀ v ∈ pinS S P lab τ, 0 ≤ lam v := fun v hv =>
    (hlo.trans_le (hP.lam_lo v (mem_filter.1 hv).1)).le
  have hlam : lam u = lamc d := hC.1 u hu hu0
  by_cases hu' : u ∈ pinS S P lab τ
  · rw [hrec _ lam hpos u, if_pos hu', hlam]
    congr 1
    funext i
    unfold h13_route_Q
    split_ifs with hiP hτ
    · exfalso
      have := (mem_filter.1 hu').2 _ hiP List.dropLast_concat
      rw [this] at hτ
      exact Bool.false_ne_true hτ
    · rw [hrec _ lam hpos (u ++ [i]), if_neg]
      intro hmem
      exact Finset.disjoint_left.1 hP.disj (mem_filter.1 hmem).1 hiP
    · rfl
  · rw [hrec _ lam hpos u, if_neg hu']
    have hex : ∃ γ ∈ P, γ.dropLast = u ∧ τ (lab γ) = true := by
      by_contra hne
      push Not at hne
      exact hu' (mem_filter.2 ⟨hu, fun γ hγ hγu => by simpa using hne γ hγ hγu⟩)
    obtain ⟨γ, hγP, hγu, hγτ⟩ := hex
    have hγ0 : γ ≠ [] := (hP.pin_par γ hγP).1
    have hγeq : u ++ [γ.getLast hγ0] = γ := by
      rw [← hγu]; exact List.dropLast_append_getLast hγ0
    have hz : ∏ i, (1 - h13_route_Q S P lab lam τ (u ++ [i])) = 0 := by
      refine prod_eq_zero (mem_univ (γ.getLast hγ0)) ?_
      unfold h13_route_Q
      rw [hγeq, if_pos hγP, if_pos hγτ]
      ring
    unfold parOcc
    rw [hz]
    simp

/-- **Vertex bound** from balance and the sandwich: at depth `1 ≤ j < |γ|` on the route to the
pin `γ`, `p ≤ 1/d + C_w√K/√(|γ|−j)`. -/
lemma h13_route_vert {d : ℕ} (hd : 2 ≤ d) {K Cw : ℝ} (hK : 1 ≤ K) (hCw : 0 ≤ Cw)
    (hw : ∀ h : ℕ, 1 ≤ h → |(fwd d)^[h] 0 - (fwd d)^[h - 1] 0| ≤ Cw / Real.sqrt h)
    {S P : Finset (List α)} {p : List α → ℝ} (hbal : IsBalanced K S P)
    (hsand : ∀ k : ℕ, ∀ u ∈ S, u ≠ [] →
      (∀ γ' ∈ P, u <+: γ' → u.length + (k + 1) ≤ γ'.length) → p u ∈ sandI d (k + 1))
    (hp0 : ∀ c, c ∉ S → p c = 0) {γ : List α} (hγ : γ ∈ P) {j : ℕ} (hj1 : 1 ≤ j)
    (hjγ : j < γ.length) :
    p (γ.take j) ≤ 1 / d + Cw * Real.sqrt K / Real.sqrt ((γ.length : ℝ) - j) := by
  have hK0 : 0 < K := by linarith
  have hx : (0 : ℝ) < (γ.length : ℝ) - j := by
    have : (j : ℝ) < γ.length := by exact_mod_cast hjγ
    linarith
  have hB0 : 0 ≤ Cw * Real.sqrt K / Real.sqrt ((γ.length : ℝ) - j) :=
    div_nonneg (mul_nonneg hCw (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hd0 : (0 : ℝ) ≤ 1 / d := by positivity
  have hulen : (γ.take j).length = j := by rw [List.length_take]; omega
  by_cases hu : γ.take j ∈ S
  swap
  · rw [hp0 _ hu]; linarith
  have hu0 : γ.take j ≠ [] := by
    intro h; rw [h] at hulen; simp at hulen; omega
  set r : ℝ := ((γ.length : ℝ) - j) / K with hr
  have hr0 : 0 < r := div_pos hx hK0
  have hk1 : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.2 hr0
  obtain ⟨k, hk⟩ : ∃ k, ⌈r⌉₊ = k + 1 := ⟨⌈r⌉₊ - 1, by omega⟩
  have hpin : ∀ γ' ∈ P, γ.take j <+: γ' → (γ.take j).length + (k + 1) ≤ γ'.length := by
    intro γ' hγ' hpre
    have hb := hbal _ hu γ hγ γ' hγ' (List.take_prefix j γ) hpre
    rw [hulen] at hb
    have hjl : j ≤ γ'.length := hulen ▸ hpre.length_le
    have hc1 : ((γ.length - j : ℕ) : ℝ) = (γ.length : ℝ) - j := by rw [Nat.cast_sub hjγ.le]
    rw [hc1] at hb
    have hle : r ≤ ((γ'.length - j : ℕ) : ℝ) := by
      rw [hr, div_le_iff₀ hK0]
      linarith [mul_comm K ((γ'.length - j : ℕ) : ℝ)]
    have := Nat.ceil_le.2 hle
    rw [hulen]
    omega
  have hmem := hsand k _ hu hu0 hpin
  rw [← hk] at hmem
  have hfix := sand_fixed hd hk1 (d := d)
  have hdiam : |p (γ.take j) - 1 / d| ≤ |(fwd d)^[⌈r⌉₊] 0 - (fwd d)^[⌈r⌉₊ - 1] 0| := by
    have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hfix hmem)
    rwa [abs_sub_comm ((fwd d)^[⌈r⌉₊ - 1] 0)] at this
  have hwk := hw _ hk1
  have hsq : Real.sqrt r ≤ Real.sqrt (⌈r⌉₊ : ℝ) := Real.sqrt_le_sqrt (Nat.le_ceil r)
  have hsr : Real.sqrt r = Real.sqrt ((γ.length : ℝ) - j) / Real.sqrt K :=
    Real.sqrt_div' _ hK0.le
  have h3 : Cw / Real.sqrt (⌈r⌉₊ : ℝ) ≤ Cw * Real.sqrt K / Real.sqrt ((γ.length : ℝ) - j) := by
    calc Cw / Real.sqrt (⌈r⌉₊ : ℝ) ≤ Cw / Real.sqrt r :=
          div_le_div_of_nonneg_left hCw (Real.sqrt_pos.2 hr0) hsq
      _ = Cw * Real.sqrt K / Real.sqrt ((γ.length : ℝ) - j) := by
          rw [hsr, div_div_eq_mul_div]
  have h4 := le_abs_self (p (γ.take j) - 1 / d)
  linarith

/-- An elementary comparison: `C_w√K/√(x−1) ≤ C_w√(2K)/√x` for `x ≥ 2`. -/
lemma h13_route_aux {K Cw x : ℝ} (hK : 0 ≤ K) (hCw : 0 ≤ Cw) (hx : 2 ≤ x) :
    Cw * Real.sqrt K / Real.sqrt (x - 1) ≤ Cw * Real.sqrt (2 * K) / Real.sqrt x := by
  have h1 : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ h1 h2, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCw
  rw [← Real.sqrt_mul hK, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Dividing the root factor by `c ≥ 1` costs at most a factor `c` on a route product. -/
lemma h13_route_pathW_root (w : List α → α → ℝ) {c : ℝ} (hc : 1 ≤ c) (δ : List α) :
    pathW w δ ≤ c * pathW (fun v i => if v = [] then c⁻¹ * w v i else w v i) δ := by
  cases δ with
  | nil => rw [pathW_nil, pathW_nil, mul_one]; exact hc
  | cons i δ =>
    have hs : shift (fun (v : List α) (j : α) => if v = [] then c⁻¹ * w v j else w v j) i =
        shift w i := by
      funext v j; simp [shift]
    rw [pathW_cons, pathW_cons, hs]
    have hc0 : c ≠ 0 := by linarith
    simp only [if_true]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]

end H13

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

set_option linter.unusedVariables false in
/-- **(H13), the route bound** (node `h13_route`; quantifier-free form of G3 S5). heat.md (H13): "In
the full critical forward tree of depth `s` one also has, for every `ε>0`, the deterministic bound
`sup T_γ≤C_εd^{−(1−ε)s}`. Indeed all but boundedly many final steps have every input uniformly close
to `p=1/d` by (H4)'s scalar comparison with the constant fixed point, so their factors are at most
`d^{−1+ε}`. This last statement holds on a balanced regular branch up to any leaf by the same
argument with the shortest remaining distance." G3 S5: "prove the stronger, quantifier-free form
`T_γ≤Cd^{−s}exp(C√s)`." For every truncation `C₀`.

Proved from the frozen statement `tree_rec` (hypothesis `H_tree_rec`, at `α : Type`). -/
theorem h13_route
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ C₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → IsCritReg d S P lam →
        ∀ (τ : Z → Bool), ∀ γ ∈ P,
          truncRoute (msgW S P lab lam τ) C₀ γ ≤
            C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C * Real.sqrt γ.length) := by
  intro Kbal hK C₀
  obtain ⟨Cw, hCw, hw⟩ := sand_width hd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hK0 : 0 ≤ Kbal := by linarith
  set c₁ : ℝ := d * Cw * Real.sqrt (2 * Kbal) with hc₁
  have hc0 : 0 ≤ c₁ := mul_nonneg (mul_nonneg hd0.le hCw) (Real.sqrt_nonneg _)
  set C : ℝ := max ((d : ℝ) ^ (C₀ + 1)) (2 * c₁) with hCdef
  have hC1 : (d : ℝ) ^ (C₀ + 1) ≤ C := le_max_left _ _
  have hC2 : 2 * c₁ ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  refine ⟨C, hC0, ?_⟩
  intro α _ _ Z _ S P lab lam hP hB hCr τ γ hγ
  -- the messages under `τ`
  have hpos : ∀ v ∈ S, 0 < lam v := fun v hv => hlo.trans_le (hP.lam_lo v hv)
  have hpos' : ∀ v ∈ pinS S P lab τ, 0 ≤ lam v := fun v hv => (hpos v (mem_filter.1 hv).1).le
  have hpm : ∀ c, 0 ≤ occMsg (pinS S P lab τ) lam c ∧ occMsg (pinS S P lab τ) lam c ≤ 1 :=
    h13_route_occ_mem _ lam (fun v hv => hpos v (mem_filter.1 hv).1)
  have hp0 : ∀ c, c ∉ S → occMsg (pinS S P lab τ) lam c = 0 := fun c hc => by
    rw [H_tree_rec _ lam hpos' c,
      if_neg (show c ∉ pinS S P lab τ from fun h => hc (mem_filter.1 h).1)]
  have hsand := h13_route_sand hd S P (occMsg (pinS S P lab τ) lam) (h13_route_Q S P lab lam τ)
    (fun u hu hu0 => h13_route_rec H_tree_rec hlo hP hCr lab τ u hu hu0)
    (fun c hc => by unfold h13_route_Q; rw [if_neg hc]) (h13_route_Q_mem lab hpos τ) hp0
    (fun u hu hu0 => le_antisymm (hP.branch u hu0) (hCr.2 u hu))
  have hvert : ∀ j, 1 ≤ j → j < γ.length → occMsg (pinS S P lab τ) lam (γ.take j) ≤
      1 / d + Cw * Real.sqrt Kbal / Real.sqrt ((γ.length : ℝ) - j) := fun j hj1 hjγ =>
    h13_route_vert hd hK hCw hw hB hsand hp0 hγ hj1 hjγ
  have hγS : γ ∉ S := fun hS => Finset.disjoint_left.1 hP.disj hS hγ
  -- route factors below the root
  have hfac : ∀ t (ht : t < γ.length), 1 ≤ t →
      msgRow (pinS S P lab τ) lam (γ.take t) γ[t] ≤
        1 / d + Cw * Real.sqrt (2 * Kbal) / Real.sqrt ((γ.length : ℝ) - t) := by
    intro t ht ht1
    have hxt : (1 : ℝ) ≤ (γ.length : ℝ) - t := by
      have : ((t + 1 : ℕ) : ℝ) ≤ γ.length := by exact_mod_cast ht
      push_cast at this; linarith
    set M : ℝ := 1 / d + Cw * Real.sqrt (2 * Kbal) / Real.sqrt ((γ.length : ℝ) - t) with hM
    have hM0 : 0 ≤ M := add_nonneg (by positivity)
      (div_nonneg (mul_nonneg hCw (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have h1 : occMsg (pinS S P lab τ) lam (γ.take t) ≤ M := by
      refine (hvert t ht1 ht).trans ?_
      have : Cw * Real.sqrt Kbal / Real.sqrt ((γ.length : ℝ) - t) ≤
          Cw * Real.sqrt (2 * Kbal) / Real.sqrt ((γ.length : ℝ) - t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith)) hCw) (Real.sqrt_nonneg _)
      linarith
    have h2 : occMsg (pinS S P lab τ) lam (γ.take (t + 1)) ≤ M := by
      rcases Nat.lt_or_ge (t + 1) γ.length with h | h
      · refine (hvert (t + 1) (by omega) h).trans ?_
        have hx2 : (2 : ℝ) ≤ (γ.length : ℝ) - t := by
          have : ((t + 2 : ℕ) : ℝ) ≤ γ.length := by exact_mod_cast h
          push_cast at this; linarith
        have := h13_route_aux hK0 hCw hx2
        have e : (γ.length : ℝ) - ((t + 1 : ℕ) : ℝ) = (γ.length : ℝ) - t - 1 := by
          push_cast; ring
        rw [e]
        linarith
      · rw [List.take_of_length_le h, hp0 γ hγS]
        exact hM0
    unfold msgRow
    rw [← List.take_succ_eq_append_getElem ht]
    calc Real.sqrt (occMsg (pinS S P lab τ) lam (γ.take t) *
          occMsg (pinS S P lab τ) lam (γ.take (t + 1))) ≤ Real.sqrt (M * M) :=
          Real.sqrt_le_sqrt (mul_le_mul h1 h2 (hpm _).1 hM0)
      _ = M := Real.sqrt_mul_self hM0
  -- the truncated route and `rp_sqrt`
  unfold truncRoute msgW
  set m := γ.length - C₀ with hm
  set δ := γ.take m with hδ
  have hδlen : δ.length = m := by rw [hδ, List.length_take]; omega
  set a' : List α → α → ℝ := fun v i =>
    if v = [] then (d : ℝ)⁻¹ * msgRow (pinS S P lab τ) lam v i
    else msgRow (pinS S P lab τ) lam v i with ha'
  have ha'0 : ∀ v i, 0 ≤ a' v i := fun v i => by
    simp only [ha']
    split_ifs
    · exact mul_nonneg (by positivity) (msgRow_nonneg _ _ _ _)
    · exact msgRow_nonneg _ _ _ _
  have hrp := rp_sqrt a' ha'0 hd0 hc0 δ (fun t ht => by
    have htm : t < m := hδlen ▸ ht
    have htn : t < γ.length := by omega
    have hmt : (0 : ℝ) < (δ.length : ℝ) - t := by
      rw [hδlen]
      have : (t : ℝ) < m := by exact_mod_cast htm
      linarith
    have hq0 : 0 ≤ c₁ / Real.sqrt ((δ.length : ℝ) - t) := div_nonneg hc0 (Real.sqrt_nonneg _)
    rcases Nat.eq_zero_or_pos t with h0 | ht1
    · subst h0
      have hle : msgRow (pinS S P lab τ) lam [] δ[0] ≤ 1 := by
        unfold msgRow
        rw [Real.sqrt_le_one]
        exact mul_le_one₀ (hpm _).2 (hpm _).1 (hpm _).2
      simp only [ha', List.take_zero, if_true]
      calc (d : ℝ)⁻¹ * msgRow (pinS S P lab τ) lam [] δ[0] ≤ (d : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (d : ℝ)⁻¹ * (1 + c₁ / Real.sqrt ((δ.length : ℝ) - (0 : ℕ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hne : δ.take t ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_take, List.length_nil, hδlen] at this
        omega
      have e1 : δ.take t = γ.take t := by
        rw [hδ, List.take_take]; congr 1; omega
      have e2 : δ[t] = γ[t] := by
        simp only [hδ, List.getElem_take]
      simp only [ha', if_neg hne]
      rw [e2, e1]
      refine (hfac t htn ht1).trans ?_
      have hmn : (δ.length : ℝ) - t ≤ (γ.length : ℝ) - t := by
        rw [hδlen]
        have : (m : ℝ) ≤ γ.length := by exact_mod_cast Nat.sub_le γ.length C₀
        linarith
      have hcmp : Cw * Real.sqrt (2 * Kbal) / Real.sqrt ((γ.length : ℝ) - t) ≤
          Cw * Real.sqrt (2 * Kbal) / Real.sqrt ((δ.length : ℝ) - t) :=
        div_le_div_of_nonneg_left (mul_nonneg hCw (Real.sqrt_nonneg _))
          (Real.sqrt_pos.2 hmt) (Real.sqrt_le_sqrt hmn)
      have e3 : (d : ℝ)⁻¹ * (1 + c₁ / Real.sqrt ((δ.length : ℝ) - t)) =
          1 / d + Cw * Real.sqrt (2 * Kbal) / Real.sqrt ((δ.length : ℝ) - t) := by
        rw [hc₁]; field_simp
      rw [e3]
      linarith)
  rw [hδlen] at hrp
  have hroot := h13_route_pathW_root (msgRow (pinS S P lab τ) lam) hd1 δ
  -- combine
  have hexp : Real.exp (2 * c₁ * Real.sqrt m) ≤ Real.exp (C * Real.sqrt γ.length) := by
    refine Real.exp_le_exp.2 (mul_le_mul hC2 (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hC0)
    exact_mod_cast Nat.sub_le γ.length C₀
  have hpow : (d : ℝ) * ((d : ℝ)⁻¹) ^ m ≤ C * ((d : ℝ)⁻¹) ^ γ.length := by
    obtain ⟨e, he⟩ : ∃ e, γ.length = m + e := ⟨γ.length - m, by omega⟩
    have hle : e ≤ C₀ := by omega
    have hinv : (d : ℝ) ^ e * ((d : ℝ)⁻¹) ^ e = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
    calc (d : ℝ) * ((d : ℝ)⁻¹) ^ m = (d : ℝ) ^ (e + 1) * ((d : ℝ)⁻¹) ^ γ.length := by
          rw [he, pow_add ((d : ℝ)⁻¹) m e, pow_succ (d : ℝ) e]
          calc (d : ℝ) * ((d : ℝ)⁻¹) ^ m
              = (d : ℝ) * ((d : ℝ)⁻¹) ^ m * ((d : ℝ) ^ e * ((d : ℝ)⁻¹) ^ e) := by
                rw [hinv, mul_one]
            _ = (d : ℝ) ^ e * (d : ℝ) * (((d : ℝ)⁻¹) ^ m * ((d : ℝ)⁻¹) ^ e) := by ring
      _ ≤ (d : ℝ) ^ (C₀ + 1) * ((d : ℝ)⁻¹) ^ γ.length :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (by omega)) (by positivity)
      _ ≤ C * ((d : ℝ)⁻¹) ^ γ.length := mul_le_mul_of_nonneg_right hC1 (by positivity)
  have ha'eq : a' = fun v i => if v = [] then (d : ℝ)⁻¹ * msgRow (pinS S P lab τ) lam v i
      else msgRow (pinS S P lab τ) lam v i := ha'
  rw [← ha'eq] at hroot
  calc pathW (msgRow (pinS S P lab τ) lam) δ ≤ (d : ℝ) * pathW a' δ := hroot
    _ ≤ (d : ℝ) * (((d : ℝ)⁻¹) ^ m * Real.exp (2 * c₁ * Real.sqrt m)) :=
        mul_le_mul_of_nonneg_left hrp hd0.le
    _ = ((d : ℝ) * ((d : ℝ)⁻¹) ^ m) * Real.exp (2 * c₁ * Real.sqrt m) := by ring
    _ ≤ (C * ((d : ℝ)⁻¹) ^ γ.length) * Real.exp (C * Real.sqrt γ.length) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

set_option linter.unusedVariables false in
/-- **(H13), the route bound**: alias of `N.h13_route` under the name requested by the prover task
(`CritFPTAS.SCHeat.h13_route_proof`), with the same type: the frozen statement of `h13_route` from
the frozen statement of `tree_rec` (hypothesis `H_tree_rec`, at `α : Type`). -/
theorem h13_route_proof
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ C₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → IsCritReg d S P lam →
        ∀ (τ : Z → Bool), ∀ γ ∈ P,
          truncRoute (msgW S P lab lam τ) C₀ γ ≤
            C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C * Real.sqrt γ.length) :=
  N.h13_route H_tree_rec hd hlo

end CritFPTAS.SCHeat
