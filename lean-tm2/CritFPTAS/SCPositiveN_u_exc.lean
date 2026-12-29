import CritFPTAS.SCPositiveBasic
import CritFPTAS.SCPos0Mono
import CritFPTAS.WalksCycleA

/-!
# SC-POSITIVE node [U-EXC] (`u_exc`): excursion deletion for the positive walk kernel

Design report: `formalization/reports/SCPOSITIVE-design.md` (§14.1 node table, §14.2 hints).
Source: `proof/positive.md` §1, second paragraph:

> "It suffices to prove it at `τ=0`. For an induced subgraph `J` put `e_J=2Σ_l d^{-l}G_l^J D_J`,
> using simple paths and cycles of that subgraph. … In each `J` keep the original factors `a`. Give
> every walk weight `d^{-l}∏_{i=0}^l a_{x_i}`, equal to the edge product times `√(a_{x_0}a_{x_l})`.
> Sum first-return walks from `x` using this weight with the last factor `a_x` omitted, calling the
> sum `F_J(x)`. We claim `F_J(x) ≤ a_x e_J(x) ≤ 1−a_x`. … The claim follows since
> `e_J(x) ≥ 2D_J(x)+d^{-2}Σ_{u∼_J x}e_{J−x}(u)` … Applying the same deletion of excursions to a
> general walk, allowing them also at the initial and final vertices, proves the two bounds on `U`."

The theorem `u_exc_proof` has, verbatim, the type `PosUExcStmt d` of the frozen node `u_exc`
(`SCPositiveStmts.lean`, `SCPositiveNodes.lean:29`). No hypotheses.

## Proof architecture (all sums are finite truncations; summability comes for free)

* **Walk sums as recursions.** `uexc_ws G d K y b n p v` is the total weight of the
  nonbacktracking walks of `n` steps from `v` (previous vertex `p`, `none` = no constraint), every
  step entering the vertex set `K`, ending at `y`, with the weight `∏_{non-final} d⁻¹ a`
  ("this weight with the last factor omitted"); with `b = true` the walk is stopped at its first
  visit to `y` (first passage). `uexc_ex G d K x j` is the first-return (excursion) sum of length
  `j+1` at `x` inside `K` (the `F_K(x)` of the source, truncated).
* **Decompositions** (proved by induction on the length, never by list surgery):
  `uexc_dec` (first visit to the end vertex), `uexc_dec2` (first visit to an intermediate vertex),
  `uexc_fr` (first return to the start vertex).
* **The joint induction on `|K|`** (`uexc_main`): `uexc_Tc K` (first-passage sums `≤ G^K`, the
  simple-path kernel of the induced subgraph) and `uexc_Fc K` (`F_K(x) ≤ a_x e_K(x)`), with
  `e_K = SCPos0.posE (Walks.exG G Kᶜ) d`. The arithmetic of "`≤ a_u/(1−F) ≤ 1`" is `uexc_rec`.
* **Graph facts:** `uexc_pl_cons` (prepending a vertex to a simple path of `K − x`), the first-step
  bounds for `G`, `G_{[2,∞)}`, `G_l`, and `uexc_posE_rec` (`e_K(x) ≥ 2D_K(x) + d⁻²Σ e_{K−x}`).
* **Bridge** to `posUl` (`SCGen.nbw` lists): `uexc_wtW_mul_sqrt`, `uexc_br`.

## Reused (exact names)

`SCPos0.posE`, `SCPos0.posA`, `SCPos0.posR`, `SCPos0.posA_pos`, `SCPos0.posA_le_one`,
`SCPos0.one_sub_posA`, `SCPos0.posE_nonneg`, `SCPos0.pos0_bundle`, `SCPos0.posE_mono_graph`,
`SCPos0.cycleSum_mono_graph`, `SCPos0.path_sum_mono_graph`, `SCPos0.cycleSum_nonneg`,
`SCPos0.greenLen_nonneg`, `SCPos0.greenLen_eq_zero_of_card_le`, `Walks.exG`, `Walks.greenFn`,
`Walks.greenLen`, `Walks.greenTail`, `Walks.greenFn_nonneg`, `Walks.one_le_greenFn_self`,
`Walks.greenFn_eq_pl`, `Walks.greenTail_eq_gw`, `Walks.gw`, `Walks.pl`, `Walks.mem_pl`, `Walks.wd`,
`Walks.wd_nonneg`, `Walks.dp`, `Walks.sum_dp`, `Walks.mem_dp`, `Walks.sum_le_of_inj`,
`Walks.sum_path_eq_sum_live`, `CritFPTAS.cycleSum`, `SCGen.nbw`, `SCGen.wtW`,
`SCGen.N.nbJoin_decomp_mem_nbw`, `SCGen.N.nbJoin_decomp_isNBW_cons_cons`, `posUl_nonneg`
(`SCPositiveBasic`); Mathlib `summable_of_sum_range_le`, `Real.tsum_le_of_sum_range_le`,
`Finset.strongInduction`, `Finset.sum_sigma'`, `Finset.sum_mul_sum`, `Finset.sum_range_succ'`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks

section uexc

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-! ## 1. Walk sums as recursions -/

/-- The step weight `t(v) = d⁻¹ a_v` (one factor of `d^{-l}∏_{non-final} a`). -/
def uexc_t (v : V) : ℝ := (d : ℝ)⁻¹ * SCPos0.posA G d v

/-- The admissible next vertices from `v`: neighbours in `K`, not the previous vertex `p`. -/
def uexc_nb (K : Finset V) (p : Option V) (v : V) : Finset V :=
  univ.filter (fun w => G.Adj v w ∧ w ∈ K ∧ p ≠ some w)

/-- Nonbacktracking walk sums with `n` steps from `v` (previous vertex `p`) to `y`, every step
entering `K`, weight `∏_{non-final} d⁻¹ a`; stopped at the first visit to `y` when `b = true`. -/
def uexc_ws (K : Finset V) (y : V) (b : Bool) : ℕ → Option V → V → ℝ
  | 0, _, v => if v = y then 1 else 0
  | n + 1, p, v => if b = true ∧ v = y then 0 else
      uexc_t G d v * ∑ w ∈ uexc_nb G K p v, uexc_ws K y b n (some v) w

/-- First-return (excursion) sums at `x` inside `K`, of `j + 1` steps. -/
def uexc_ex (K : Finset V) (x : V) (j : ℕ) : ℝ :=
  uexc_t G d x * ∑ w ∈ uexc_nb G K none x, uexc_ws G d K x true j (some x) w

lemma uexc_t_nonneg (v : V) : 0 ≤ uexc_t G d v :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (SCPos0.posA_pos G d v).le

lemma uexc_mem_nb {K : Finset V} {p : Option V} {v w : V} :
    w ∈ uexc_nb G K p v ↔ G.Adj v w ∧ w ∈ K ∧ p ≠ some w := by
  simp [uexc_nb]

lemma uexc_ws_nonneg (K : Finset V) (y : V) (b : Bool) :
    ∀ (n : ℕ) (p : Option V) (v : V), 0 ≤ uexc_ws G d K y b n p v
  | 0, p, v => by simp only [uexc_ws]; split_ifs <;> norm_num
  | n + 1, p, v => by
      simp only [uexc_ws]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (uexc_t_nonneg G d v)
          (sum_nonneg fun w _ => uexc_ws_nonneg K y b n _ w)

lemma uexc_ex_nonneg (K : Finset V) (x : V) (j : ℕ) : 0 ≤ uexc_ex G d K x j :=
  mul_nonneg (uexc_t_nonneg G d x) (sum_nonneg fun w _ => uexc_ws_nonneg G d _ _ _ _ _ _)

lemma uexc_nb_sub_none (K : Finset V) (p : Option V) (v : V) :
    uexc_nb G K p v ⊆ uexc_nb G K none v := by
  intro w hw
  rw [uexc_mem_nb] at hw ⊢
  exact ⟨hw.1, hw.2.1, by simp⟩

/-- Dropping the nonbacktracking constraint at the start only increases the sum. -/
lemma uexc_ws_le_none (K : Finset V) (y : V) (b : Bool) :
    ∀ (n : ℕ) (p : Option V) (v : V), uexc_ws G d K y b n p v ≤ uexc_ws G d K y b n none v
  | 0, p, v => le_rfl
  | n + 1, p, v => by
      simp only [uexc_ws]
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (uexc_nb_sub_none G K p v)
            fun w _ _ => uexc_ws_nonneg G d K y b n _ w) (uexc_t_nonneg G d v)

lemma uexc_ws_stop_self (K : Finset V) (y : V) (p : Option V) :
    ∀ n : ℕ, uexc_ws G d K y true n p y = if n = 0 then 1 else 0
  | 0 => by simp [uexc_ws]
  | n + 1 => by simp [uexc_ws]

lemma uexc_ws_zero_ne (K : Finset V) (y : V) (b : Bool) (p : Option V) {v : V} (h : v ≠ y) :
    uexc_ws G d K y b 0 p v = 0 := by
  simp [uexc_ws, h]

lemma uexc_ws_succ_ne (K : Finset V) (y : V) (b : Bool) (p : Option V) (n : ℕ) {v : V}
    (h : v ≠ y) : uexc_ws G d K y b (n + 1) p v =
      uexc_t G d v * ∑ w ∈ uexc_nb G K p v, uexc_ws G d K y b n (some v) w := by
  simp [uexc_ws, h]

lemma uexc_ws_succ_false (K : Finset V) (y : V) (p : Option V) (n : ℕ) (v : V) :
    uexc_ws G d K y false (n + 1) p v =
      uexc_t G d v * ∑ w ∈ uexc_nb G K p v, uexc_ws G d K y false n (some v) w := by
  simp [uexc_ws]

omit [Fintype V] in
/-- Exchange of a double sum under a scalar. -/
lemma uexc_swap (t : ℝ) (s : Finset V) (r : Finset ℕ) (f : V → ℕ → ℝ) :
    t * ∑ w ∈ s, ∑ m ∈ r, f w m = ∑ m ∈ r, t * ∑ w ∈ s, f w m := by
  rw [Finset.sum_comm, Finset.mul_sum]

/-- `Σ_{k<L} [k = 0] ≤ 1`. -/
lemma uexc_sum_ite_zero_le (L : ℕ) : ∑ k ∈ range L, (if k = 0 then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_ite_eq' (range L) 0 (fun _ => (1 : ℝ))]
  split_ifs <;> norm_num

end uexc

/-! ## 2. Convolutions and the geometric recursion -/

/-- `Σ_{l<L} Σ_{m≤l} f_m g_{l−m} ≤ (Σ_{m<L} f_m)(Σ_{k<L} g_k)` for nonnegative sequences. -/
lemma uexc_conv (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (L : ℕ) :
    ∑ l ∈ range L, ∑ m ∈ range (l + 1), f m * g (l - m) ≤
      (∑ m ∈ range L, f m) * (∑ k ∈ range L, g k) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
  refine Walks.sum_le_of_inj (fun x => (x.2, x.1 - x.2))
    (fun q _ => mul_nonneg (hf _) (hg _)) ?_ ?_ (fun _ _ => le_rfl)
  · rintro ⟨l, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨l, m⟩ hx ⟨l', m'⟩ hy h
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : l = l' := by omega
    subst this
    rfl

/-- **The recursion `B ≤ N + φ B'`** (positive.md §1: the excursions at a vertex are "successive
first returns"; their total is `≤ 1/(1−F)`): if `b'(0) ≤ n(0)` and
`b'(k+1) ≤ n(k+1) + Σ_{j≤k} e_j b(k−j)` with `Σ e ≤ φ`, then `Σ_{k<L} b' ≤ Σ_{k<L} n + φ Σ_{k<L} b`. -/
lemma uexc_rec_sum {b b' n e : ℕ → ℝ} {φ : ℝ} (hb : ∀ k, 0 ≤ b k) (he : ∀ k, 0 ≤ e k)
    (hφ : ∀ L, ∑ j ∈ range L, e j ≤ φ) (h0 : b' 0 ≤ n 0)
    (hs : ∀ k, b' (k + 1) ≤ n (k + 1) + ∑ j ∈ range (k + 1), e j * b (k - j)) (L : ℕ) :
    ∑ k ∈ range L, b' k ≤ ∑ k ∈ range L, n k + φ * ∑ k ∈ range L, b k := by
  have hφ0 : 0 ≤ φ := le_trans (by simp) (hφ 0)
  have hB0 : ∀ L, 0 ≤ ∑ k ∈ range L, b k := fun L => sum_nonneg fun k _ => hb k
  cases L with
  | zero => simp
  | succ L =>
    rw [Finset.sum_range_succ' b', Finset.sum_range_succ' n]
    have h1 : ∑ k ∈ range L, b' (k + 1) ≤
        ∑ k ∈ range L, n (k + 1) + ∑ k ∈ range L, ∑ j ∈ range (k + 1), e j * b (k - j) := by
      rw [← Finset.sum_add_distrib]; exact sum_le_sum fun k _ => hs k
    have h2 := uexc_conv e b he hb L
    have h3 : (∑ j ∈ range L, e j) * (∑ k ∈ range L, b k) ≤ φ * ∑ k ∈ range (L + 1), b k := by
      refine mul_le_mul (hφ L) ?_ (hB0 L) hφ0
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ L))
        fun k _ _ => hb k
    linarith

/-- `Σ_{k<L} b ≤ (Σ_{k<L} n)/(1−φ)` for the recursion `b(k+1) ≤ n(k+1) + Σ_{j≤k} e_j b(k−j)`,
`Σ e ≤ φ < 1`. -/
lemma uexc_rec {b n e : ℕ → ℝ} {φ : ℝ} (hb : ∀ k, 0 ≤ b k) (he : ∀ k, 0 ≤ e k)
    (hφ : ∀ L, ∑ j ∈ range L, e j ≤ φ) (hφ1 : φ < 1) (h0 : b 0 ≤ n 0)
    (hs : ∀ k, b (k + 1) ≤ n (k + 1) + ∑ j ∈ range (k + 1), e j * b (k - j)) (L : ℕ) :
    ∑ k ∈ range L, b k ≤ (∑ k ∈ range L, n k) / (1 - φ) := by
  have h := uexc_rec_sum hb he hφ h0 hs L
  rw [le_div_iff₀ (by linarith)]
  nlinarith

section dec

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-! ## 3. Decompositions at first visits -/

/-- **First visit to the end vertex** ("allowing them also at … the final vertex"): a walk
to `y` is a first passage to `y` followed by a closed walk at `y` (junction constraint dropped). -/
lemma uexc_dec (K : Finset V) (y : V) : ∀ (n : ℕ) (p : Option V) (v : V),
    uexc_ws G d K y false n p v ≤ ∑ m ∈ range (n + 1),
      uexc_ws G d K y true m p v * uexc_ws G d K y false (n - m) none y := by
  intro n
  induction n with
  | zero =>
    intro p v
    by_cases hv : v = y
    · subst hv; simp [uexc_ws]
    · rw [uexc_ws_zero_ne G d K y false p hv]
      exact sum_nonneg fun m _ => mul_nonneg (uexc_ws_nonneg G d _ _ _ _ _ _)
        (uexc_ws_nonneg G d _ _ _ _ _ _)
  | succ n ih =>
    intro p v
    by_cases hv : v = y
    · subst hv
      have hterm : uexc_ws G d K v true 0 p v * uexc_ws G d K v false (n + 1 - 0) none v =
          uexc_ws G d K v false (n + 1) none v := by
        rw [uexc_ws_stop_self]; simp
      calc uexc_ws G d K v false (n + 1) p v ≤ uexc_ws G d K v false (n + 1) none v :=
            uexc_ws_le_none G d K v false (n + 1) p v
        _ = uexc_ws G d K v true 0 p v * uexc_ws G d K v false (n + 1 - 0) none v := hterm.symm
        _ ≤ ∑ m ∈ range (n + 1 + 1), uexc_ws G d K v true m p v *
              uexc_ws G d K v false (n + 1 - m) none v :=
            Finset.single_le_sum (f := fun m => uexc_ws G d K v true m p v *
              uexc_ws G d K v false (n + 1 - m) none v)
              (fun m _ => mul_nonneg (uexc_ws_nonneg G d _ _ _ _ _ _)
                (uexc_ws_nonneg G d _ _ _ _ _ _)) (Finset.mem_range.2 (by omega))
    · rw [uexc_ws_succ_false]
      have hstep : uexc_t G d v * ∑ w ∈ uexc_nb G K p v, ∑ m ∈ range (n + 1),
            uexc_ws G d K y true m (some v) w * uexc_ws G d K y false (n - m) none y =
          ∑ m ∈ range (n + 1), uexc_ws G d K y true (m + 1) p v *
            uexc_ws G d K y false (n + 1 - (m + 1)) none y := by
        rw [uexc_swap]
        refine sum_congr rfl fun m _ => ?_
        rw [uexc_ws_succ_ne G d K y true p m hv, Nat.add_sub_add_right, ← Finset.sum_mul,
          mul_assoc]
      calc uexc_t G d v * ∑ w ∈ uexc_nb G K p v, uexc_ws G d K y false n (some v) w
          ≤ uexc_t G d v * ∑ w ∈ uexc_nb G K p v, ∑ m ∈ range (n + 1),
              uexc_ws G d K y true m (some v) w * uexc_ws G d K y false (n - m) none y :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ih _ _) (uexc_t_nonneg G d v)
        _ = ∑ m ∈ range (n + 1), uexc_ws G d K y true (m + 1) p v *
              uexc_ws G d K y false (n + 1 - (m + 1)) none y := hstep
        _ ≤ ∑ m ∈ range (n + 1 + 1), uexc_ws G d K y true m p v *
              uexc_ws G d K y false (n + 1 - m) none y := by
            rw [Finset.sum_range_succ' _ (n + 1)]
            have : 0 ≤ uexc_ws G d K y true 0 p v * uexc_ws G d K y false (n + 1 - 0) none y :=
              mul_nonneg (uexc_ws_nonneg G d _ _ _ _ _ _) (uexc_ws_nonneg G d _ _ _ _ _ _)
            linarith

lemma uexc_nb_filter_ne (K : Finset V) (p : Option V) (u z : V) :
    (uexc_nb G K p u).filter (fun w => w ≠ z) = uexc_nb G (K.erase z) p u := by
  ext w
  simp only [Finset.mem_filter, uexc_mem_nb, Finset.mem_erase]
  tauto

/-- **First visit to an intermediate vertex `z`** (for first-passage walks to `y`): either the
walk avoids `z`, or it is a first passage to `z` avoiding `y`, then a first passage from `z`. -/
lemma uexc_dec2 (K : Finset V) {y z : V} (hy : y ∈ K) (hz : z ∈ K) (hzy : z ≠ y) :
    ∀ (n : ℕ) (p : Option V) (u : V),
      uexc_ws G d K y true n p u ≤ uexc_ws G d (K.erase z) y true n p u +
        ∑ m ∈ range (n + 1), uexc_ws G d (K.erase y) z true m p u *
          uexc_ws G d K y true (n - m) none z := by
  have hS0 : ∀ (n : ℕ) (p : Option V) (u : V), 0 ≤ ∑ m ∈ range (n + 1),
      uexc_ws G d (K.erase y) z true m p u * uexc_ws G d K y true (n - m) none z :=
    fun n p u => sum_nonneg fun m _ => mul_nonneg (uexc_ws_nonneg G d _ _ _ _ _ _)
      (uexc_ws_nonneg G d _ _ _ _ _ _)
  -- the case `u = z`, any length
  have hzcase : ∀ (n : ℕ) (p : Option V), uexc_ws G d K y true n p z ≤
      ∑ m ∈ range (n + 1), uexc_ws G d (K.erase y) z true m p z *
        uexc_ws G d K y true (n - m) none z := by
    intro n p
    calc uexc_ws G d K y true n p z ≤ uexc_ws G d K y true n none z :=
          uexc_ws_le_none G d K y true n p z
      _ = uexc_ws G d (K.erase y) z true 0 p z * uexc_ws G d K y true (n - 0) none z := by
          rw [uexc_ws_stop_self]; simp
      _ ≤ _ := Finset.single_le_sum (f := fun m => uexc_ws G d (K.erase y) z true m p z *
            uexc_ws G d K y true (n - m) none z)
            (fun m _ => mul_nonneg (uexc_ws_nonneg G d _ _ _ _ _ _)
              (uexc_ws_nonneg G d _ _ _ _ _ _)) (Finset.mem_range.2 (by omega))
  intro n
  induction n with
  | zero =>
    intro p u
    by_cases huy : u = y
    · subst huy
      rw [uexc_ws_stop_self, uexc_ws_stop_self]
      linarith [hS0 0 p u]
    · by_cases huz : u = z
      · subst huz
        have := hzcase 0 p
        linarith [uexc_ws_nonneg G d (K.erase u) y true 0 p u]
      · rw [uexc_ws_zero_ne G d K y true p huy]
        linarith [hS0 0 p u, uexc_ws_nonneg G d (K.erase z) y true 0 p u]
  | succ n ih =>
    intro p u
    by_cases huy : u = y
    · subst huy
      rw [uexc_ws_stop_self, uexc_ws_stop_self]
      linarith [hS0 (n + 1) p u]
    by_cases huz : u = z
    · subst huz
      have := hzcase (n + 1) p
      linarith [uexc_ws_nonneg G d (K.erase u) y true (n + 1) p u]
    set C : ℕ → ℝ := fun k => uexc_ws G d K y true k none z with hC
    -- termwise bound
    have hterm : ∀ w ∈ uexc_nb G K p u, uexc_ws G d K y true n (some u) w ≤
        (if w ≠ z then uexc_ws G d (K.erase z) y true n (some u) w else 0) +
        (if w ≠ y then ∑ m ∈ range (n + 1), uexc_ws G d (K.erase y) z true m (some u) w *
          C (n - m) else 0) := by
      intro w hw
      by_cases hwy : w = y
      · subst hwy
        rw [if_pos hzy.symm, if_neg (not_not.2 rfl), uexc_ws_stop_self, uexc_ws_stop_self]
        simp
      · by_cases hwz : w = z
        · subst hwz
          rw [if_neg (not_not.2 rfl), if_pos hwy, zero_add]
          exact hzcase n (some u)
        · rw [if_pos hwz, if_pos hwy]
          exact ih (some u) w
    have hsplit : ∑ w ∈ uexc_nb G K p u,
        ((if w ≠ z then uexc_ws G d (K.erase z) y true n (some u) w else 0) +
        (if w ≠ y then ∑ m ∈ range (n + 1), uexc_ws G d (K.erase y) z true m (some u) w *
          C (n - m) else 0)) =
        ∑ w ∈ uexc_nb G (K.erase z) p u, uexc_ws G d (K.erase z) y true n (some u) w +
        ∑ w ∈ uexc_nb G (K.erase y) p u, ∑ m ∈ range (n + 1),
          uexc_ws G d (K.erase y) z true m (some u) w * C (n - m) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        uexc_nb_filter_ne, uexc_nb_filter_ne]
    have hR2 : ∑ m ∈ range (n + 1 + 1), uexc_ws G d (K.erase y) z true m p u *
          C (n + 1 - m) =
        uexc_t G d u * ∑ w ∈ uexc_nb G (K.erase y) p u, ∑ m ∈ range (n + 1),
          uexc_ws G d (K.erase y) z true m (some u) w * C (n - m) := by
      rw [Finset.sum_range_succ', uexc_ws_zero_ne G d (K.erase y) z true p huz, zero_mul,
        add_zero, uexc_swap]
      refine sum_congr rfl fun m _ => ?_
      rw [uexc_ws_succ_ne G d (K.erase y) z true p m huz, Nat.add_sub_add_right, ← Finset.sum_mul,
        mul_assoc]
    rw [uexc_ws_succ_ne G d K y true p n huy, uexc_ws_succ_ne G d (K.erase z) y true p n huy, hR2]
    calc uexc_t G d u * ∑ w ∈ uexc_nb G K p u, uexc_ws G d K y true n (some u) w
        ≤ uexc_t G d u * ∑ w ∈ uexc_nb G K p u,
          ((if w ≠ z then uexc_ws G d (K.erase z) y true n (some u) w else 0) +
          (if w ≠ y then ∑ m ∈ range (n + 1), uexc_ws G d (K.erase y) z true m (some u) w *
            C (n - m) else 0)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (uexc_t_nonneg G d u)
      _ = _ := by rw [hsplit, mul_add]

lemma uexc_nb_erase_self (K : Finset V) (p : Option V) (v : V) :
    uexc_nb G (K.erase v) p v = uexc_nb G K p v := by
  ext w
  simp only [uexc_mem_nb, Finset.mem_erase]
  constructor
  · rintro ⟨h1, ⟨-, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨(G.ne_of_adj h1).symm, h2⟩, h3⟩

/-- **First return to the start vertex** (positive.md §1: "the skipped excursions at an interior
vertex `u` consist of successive first returns"): a first passage from `v` to `y` either never
returns to `v`, or makes a first excursion at `v` (avoiding `y`) and starts again. -/
lemma uexc_fr (K : Finset V) {y v : V} (hy : y ∈ K) (hv : v ∈ K) (hvy : v ≠ y) (k : ℕ)
    (p : Option V) :
    uexc_ws G d K y true (k + 1) p v ≤ uexc_ws G d (K.erase v) y true (k + 1) p v +
      ∑ j ∈ range (k + 1), uexc_ex G d (K.erase y) v j * uexc_ws G d K y true (k - j) none v := by
  set C : ℕ → ℝ := fun k => uexc_ws G d K y true k none v with hC
  have hterm : ∀ w ∈ uexc_nb G K p v, uexc_ws G d K y true k (some v) w ≤
      uexc_ws G d (K.erase v) y true k (some v) w +
      (if w ≠ y then ∑ j ∈ range (k + 1), uexc_ws G d (K.erase y) v true j (some v) w *
        C (k - j) else 0) := by
    intro w hw
    by_cases hwy : w = y
    · subst hwy
      rw [uexc_ws_stop_self, uexc_ws_stop_self, if_neg (not_not.2 rfl)]
      simp
    · rw [if_pos hwy]
      have hwv : w ≠ v := (G.ne_of_adj ((uexc_mem_nb G).1 hw).1).symm
      exact uexc_dec2 G d K hy hv hvy k (some v) w
  have hsub : (uexc_nb G K p v).filter (fun w => w ≠ y) ⊆ uexc_nb G (K.erase y) none v := by
    rw [uexc_nb_filter_ne]; exact uexc_nb_sub_none G _ p v
  have hB : ∑ w ∈ uexc_nb G K p v, (if w ≠ y then ∑ j ∈ range (k + 1),
        uexc_ws G d (K.erase y) v true j (some v) w * C (k - j) else 0) ≤
      ∑ w ∈ uexc_nb G (K.erase y) none v, ∑ j ∈ range (k + 1),
        uexc_ws G d (K.erase y) v true j (some v) w * C (k - j) := by
    rw [← Finset.sum_filter]
    exact sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => sum_nonneg fun j _ =>
      mul_nonneg (uexc_ws_nonneg G d _ _ _ _ _ _) (uexc_ws_nonneg G d _ _ _ _ _ _)
  have hE : uexc_t G d v * ∑ w ∈ uexc_nb G (K.erase y) none v, ∑ j ∈ range (k + 1),
        uexc_ws G d (K.erase y) v true j (some v) w * C (k - j) =
      ∑ j ∈ range (k + 1), uexc_ex G d (K.erase y) v j * C (k - j) := by
    rw [uexc_swap]
    refine sum_congr rfl fun j _ => ?_
    unfold uexc_ex
    rw [← Finset.sum_mul, mul_assoc]
  rw [uexc_ws_succ_ne G d K y true p k hvy, uexc_ws_succ_ne G d (K.erase v) y true p k hvy,
    uexc_nb_erase_self]
  calc uexc_t G d v * ∑ w ∈ uexc_nb G K p v, uexc_ws G d K y true k (some v) w
      ≤ uexc_t G d v * (∑ w ∈ uexc_nb G K p v, uexc_ws G d (K.erase v) y true k (some v) w +
          ∑ w ∈ uexc_nb G K p v, (if w ≠ y then ∑ j ∈ range (k + 1),
            uexc_ws G d (K.erase y) v true j (some v) w * C (k - j) else 0)) := by
        rw [← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (sum_le_sum hterm) (uexc_t_nonneg G d v)
    _ ≤ uexc_t G d v * (∑ w ∈ uexc_nb G K p v, uexc_ws G d (K.erase v) y true k (some v) w +
          ∑ w ∈ uexc_nb G (K.erase y) none v, ∑ j ∈ range (k + 1),
            uexc_ws G d (K.erase y) v true j (some v) w * C (k - j)) :=
        mul_le_mul_of_nonneg_left (by linarith) (uexc_t_nonneg G d v)
    _ = _ := by rw [mul_add, hE]

end dec

/-! ## 4. Simple paths of induced subgraphs -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

lemma uexc_exG_le (S : Finset V) : exG G S ≤ G := fun _ _ h => h.1

lemma uexc_exG_anti {S T : Finset V} (h : S ⊆ T) : exG G T ≤ exG G S :=
  fun _ _ hab => ⟨hab.1, fun ha => hab.2.1 (h ha), fun hb => hab.2.2 (h hb)⟩

/-- Every vertex of a chain of `exG G S` starting outside `S` lies outside `S`. -/
lemma uexc_chain_not_mem {S : Finset V} : ∀ (l : List V) (a : V), a ∉ S →
    (a :: l).IsChain (exG G S).Adj → ∀ u ∈ a :: l, u ∉ S
  | [], a, ha, _, u, hu => by
      rw [List.mem_singleton] at hu; rw [hu]; exact ha
  | b :: l, a, ha, h, u, hu => by
      rw [List.isChain_cons_cons] at h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ha
      · exact uexc_chain_not_mem l b h.1.2.2 h.2 u hu

/-- **Prepending the first vertex** (positive.md §1, "splitting off the first step"): the simple
paths of `K − x` from the neighbours `w ∈ K` of `x`, prefixed by `x`, are distinct simple paths of
`K` from `x`. -/
lemma uexc_pl_cons (K : Finset V) {x : V} (hx : x ∈ K) (z : V) (g : List V → ℝ)
    (hg : ∀ l, 0 ≤ g l) :
    ∑ w ∈ uexc_nb G K none x, ∑ l ∈ pl (exG G (K.erase x)ᶜ) w z, g (x :: l) ≤
      ∑ l ∈ pl (exG G Kᶜ) x z, g l := by
  have e := Walks.sum_dp (uexc_nb G K none x) (fun w => pl (exG G (K.erase x)ᶜ) w z)
    (fun q => g (x :: q.2))
  dsimp only at e
  rw [← e]
  refine Walks.sum_le_of_inj (fun q => x :: q.2) (fun l _ => hg l) ?_ ?_ (fun _ _ => le_rfl)
  · rintro ⟨w, l⟩ hq
    rw [Walks.mem_dp] at hq
    obtain ⟨hw, hl⟩ := hq
    rw [uexc_mem_nb] at hw
    rw [Walks.mem_pl] at hl ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hl
    obtain ⟨hxw, hwK, -⟩ := hw
    obtain ⟨w', l', rfl⟩ := List.exists_cons_of_ne_nil (Walks.ne_nil_of_head h1)
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hwS : w' ∉ (K.erase x)ᶜ := by
      simp [hwK, (G.ne_of_adj hxw).symm]
    have hall := uexc_chain_not_mem G l' w' hwS h4
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [List.getLast?_cons_cons]; exact h2
    · rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, h3⟩
      have := hall x hmem
      simp at this
    · rw [List.isChain_cons_cons]
      refine ⟨⟨hxw, by simpa using hx, by simpa using hwK⟩, h4.imp fun a b hab => ?_⟩
      exact uexc_exG_anti G (Finset.compl_subset_compl.2 (Finset.erase_subset x K)) hab
  · rintro ⟨w, l⟩ hq ⟨w', l'⟩ hq' h
    simp only [List.cons.injEq, true_and] at h
    subst h
    rw [Walks.mem_dp, Walks.mem_pl] at hq hq'
    have h' := hq.2.1.symm.trans hq'.2.1
    simp only [Option.some.injEq] at h'
    subst h'
    rfl

/-- A simple path between distinct vertices has at least two vertices. -/
lemma uexc_pl_len {H : SimpleGraph V} [DecidableRel H.Adj] {a b : V} (hab : a ≠ b) {l : List V}
    (hl : l ∈ pl H a b) : 2 ≤ l.length := by
  obtain ⟨h1, h2, -, -⟩ := Walks.mem_pl.1 hl
  rcases l with _ | ⟨c, _ | ⟨e, l⟩⟩
  · simp at h1
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    exact absurd (h1.symm.trans h2) hab
  · simp

lemma uexc_wd_cons (x : V) {l : List V} (hl : l ≠ []) :
    Walks.wd d (x :: l) = (d : ℝ)⁻¹ * Walks.wd d l := by
  unfold Walks.wd
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 :=
    ⟨l.length - 1, by have := List.length_pos_of_ne_nil hl; omega⟩
  rw [List.length_cons, hn, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
  ring

/-- First step of the Green function: `d⁻¹ Σ_{w∼_K x} G^{K−x}(w,z) ≤ G^K(x,z)`. -/
lemma uexc_green_step (K : Finset V) {x : V} (hx : x ∈ K) (z : V) :
    (d : ℝ)⁻¹ * ∑ w ∈ uexc_nb G K none x, greenFn (exG G (K.erase x)ᶜ) d w z ≤
      greenFn (exG G Kᶜ) d x z := by
  have h := uexc_pl_cons G K hx z (Walks.wd d) (Walks.wd_nonneg d)
  rw [Walks.greenFn_eq_pl (G := exG G Kᶜ) d x z]
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Walks.greenFn_eq_pl (G := exG G (K.erase x)ᶜ) d w z, Finset.mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [uexc_wd_cons d x (Walks.ne_nil_of_head (Walks.mem_pl.1 hl).1)]

/-- First step of the Green tail: paths `w → w' → ⋯ → x` with `w' ≠ x` have length `≥ 2`. -/
lemma uexc_tail_step (K : Finset V) {w : V} (hw : w ∈ K) (x : V) :
    (d : ℝ)⁻¹ * ∑ w' ∈ uexc_nb G (K.erase w) (some x) w,
        greenFn (exG G (K.erase w)ᶜ) d w' x ≤ greenTail (exG G Kᶜ) d 2 w x := by
  set g : List V → ℝ := fun l => if 2 ≤ l.length - 1 then Walks.wd d l else 0 with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => by
    simp only [hg]; split_ifs
    · exact Walks.wd_nonneg d l
    · exact le_rfl
  have h := uexc_pl_cons G K hw x g hg0
  have hT : greenTail (exG G Kᶜ) d 2 w x = ∑ l ∈ pl (exG G Kᶜ) w x, g l := by
    rw [Walks.greenTail_eq_gw, Walks.gw, Finset.sum_filter]
  rw [hT]
  refine le_trans ?_ h
  rw [Finset.mul_sum]
  have hsub : uexc_nb G (K.erase w) (some x) w ⊆ uexc_nb G K none w := by
    rw [← uexc_nb_erase_self G K none w]; exact uexc_nb_sub_none G _ _ w
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun w' _ _ => sum_nonneg fun l _ => hg0 _)
  refine sum_congr rfl fun w' hw' => ?_
  have hw'x : w' ≠ x := by
    intro h; rw [uexc_mem_nb] at hw'; exact hw'.2.2 (by rw [h])
  rw [Walks.greenFn_eq_pl (G := exG G (K.erase w)ᶜ) d w' x, Finset.mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hlen := uexc_pl_len hw'x hl
  have hne : l ≠ [] := by rintro rfl; simp at hlen
  simp only [hg, List.length_cons, Nat.add_sub_cancel]
  rw [if_pos hlen, uexc_wd_cons d w hne]

/-- `G_l` as a sum over path lists. -/
lemma uexc_greenLen_eq_pl (H : SimpleGraph V) [DecidableRel H.Adj] (j : ℕ) (x z : V) :
    greenLen H d j x z = ∑ l ∈ pl H x z, if l.length - 1 = j then Walks.wd d l else 0 := by
  unfold greenLen
  rw [Finset.sum_filter]
  exact Walks.sum_path_eq_sum_live H (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) x z

/-- First step of `G_l`: `d⁻¹ Σ_{w∼_K x} G^{K−x}_j(w,z) ≤ G^K_{j+1}(x,z)`. -/
lemma uexc_greenLen_step (K : Finset V) {x : V} (hx : x ∈ K) (z : V) (j : ℕ) :
    (d : ℝ)⁻¹ * ∑ w ∈ uexc_nb G K none x, greenLen (exG G (K.erase x)ᶜ) d j w z ≤
      greenLen (exG G Kᶜ) d (j + 1) x z := by
  set g : List V → ℝ := fun l => if l.length - 1 = j + 1 then Walks.wd d l else 0 with hg
  have hg0 : ∀ l, 0 ≤ g l := fun l => by
    simp only [hg]; split_ifs
    · exact Walks.wd_nonneg d l
    · exact le_rfl
  have h := uexc_pl_cons G K hx z g hg0
  rw [uexc_greenLen_eq_pl d (exG G Kᶜ) (j + 1) x z]
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [uexc_greenLen_eq_pl d (exG G (K.erase x)ᶜ) j w z, Finset.mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hne : l ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hl).1
  have hpos := List.length_pos_of_ne_nil hne
  simp only [hg, List.length_cons, Nat.add_sub_cancel]
  by_cases hj : l.length - 1 = j
  · rw [if_pos hj, if_pos (by omega), uexc_wd_cons d x hne]
  · rw [if_neg hj, if_neg (by omega), mul_zero]

lemma uexc_greenLen_zero_self (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    greenLen H d 0 x x = 1 := by
  unfold greenLen
  have : (univ : Finset (H.Path x x)).filter (fun p => p.1.length = 0) = {SimpleGraph.Path.nil} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      exact Subtype.ext
        (SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.length_eq_zero_iff.1 hp))
    · rintro rfl; rfl
  rw [this]; simp

/-- **`e_K(x) ≥ 2D_K(x) + d⁻² Σ_{w∼_K x} e_{K−x}(w)`** (positive.md §1: "by splitting off the
first step and using `D_J ≥ D_{J−x}` on the smaller graph"). -/
lemma uexc_posE_rec (K : Finset V) {x : V} (hx : x ∈ K) :
    2 * cycleSum (exG G Kᶜ) d x + ((d : ℝ)⁻¹) ^ 2 *
        ∑ w ∈ uexc_nb G K none x, SCPos0.posE (exG G (K.erase x)ᶜ) d w ≤
      SCPos0.posE (exG G Kᶜ) d x := by
  set H := exG G Kᶜ with hH
  set H' := exG G (K.erase x)ᶜ with hH'
  set N := Fintype.card V with hNdef
  set f : ℕ → ℝ := fun l => ∑ z, ((d : ℝ)⁻¹) ^ l * greenLen H d l x z * cycleSum H d z with hf
  have hHH' : H' ≤ H := uexc_exG_anti G (Finset.compl_subset_compl.2 (Finset.erase_subset x K))
  have hposE : SCPos0.posE H d x = 2 * ∑ l ∈ range N, f l := rfl
  have hfN : f N = 0 := by
    simp only [hf, SCPos0.greenLen_eq_zero_of_card_le H d (le_refl N), mul_zero, zero_mul,
      Finset.sum_const_zero]
  have hf0 : cycleSum H d x ≤ f 0 := by
    have h1 : ((d : ℝ)⁻¹) ^ 0 * greenLen H d 0 x x * cycleSum H d x = cycleSum H d x := by
      rw [uexc_greenLen_zero_self d H x]; ring
    rw [← h1]
    exact Finset.single_le_sum (f := fun z => ((d : ℝ)⁻¹) ^ 0 * greenLen H d 0 x z *
      cycleSum H d z) (fun z _ => mul_nonneg (mul_nonneg (by positivity)
        (SCPos0.greenLen_nonneg H d 0 x z)) (SCPos0.cycleSum_nonneg H d z)) (Finset.mem_univ x)
  have hshift : ∑ l ∈ range N, f (l + 1) = ∑ l ∈ range N, f l - f 0 := by
    have h1 := Finset.sum_range_succ' f N
    have h2 := Finset.sum_range_succ f N
    linarith
  have hexch : ∑ w ∈ uexc_nb G K none x, SCPos0.posE H' d w =
      2 * ∑ l ∈ range N, ∑ z, ((d : ℝ)⁻¹) ^ l *
        (∑ w ∈ uexc_nb G K none x, greenLen H' d l w z) * cycleSum H' d z := by
    unfold SCPos0.posE
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hA : ((d : ℝ)⁻¹) ^ 2 * ∑ w ∈ uexc_nb G K none x, SCPos0.posE H' d w ≤
      2 * ∑ l ∈ range N, f (l + 1) := by
    rw [hexch, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine sum_le_sum fun l _ => ?_
    simp only [hf]
    rw [Finset.mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hP3 := uexc_greenLen_step G d K hx z l
    have hD := SCPos0.cycleSum_mono_graph hHH' d z
    have hS0 : 0 ≤ ∑ w ∈ uexc_nb G K none x, greenLen H' d l w z :=
      sum_nonneg fun w _ => SCPos0.greenLen_nonneg H' d l w z
    have hp : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (l + 1) := by positivity
    calc ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ)⁻¹) ^ l *
          (∑ w ∈ uexc_nb G K none x, greenLen H' d l w z) * cycleSum H' d z)
        = ((d : ℝ)⁻¹) ^ (l + 1) * ((d : ℝ)⁻¹ *
            ∑ w ∈ uexc_nb G K none x, greenLen H' d l w z) * cycleSum H' d z := by ring
      _ ≤ ((d : ℝ)⁻¹) ^ (l + 1) * greenLen H d (l + 1) x z * cycleSum H d z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP3 hp) hD (SCPos0.cycleSum_nonneg H' d z)
            (mul_nonneg hp (SCPos0.greenLen_nonneg H d (l + 1) x z))
  rw [hposE]
  linarith

/-- `2 D_K(x) = Σ_{w∼_K x} d⁻¹ G^K_{[2,∞)}(w,x)` for `x ∈ K`. -/
lemma uexc_two_cycleSum (K : Finset V) {x : V} (hx : x ∈ K) :
    2 * cycleSum (exG G Kᶜ) d x =
      ∑ w ∈ uexc_nb G K none x, (d : ℝ)⁻¹ * greenTail (exG G Kᶜ) d 2 w x := by
  unfold cycleSum
  have hset : univ.filter ((exG G Kᶜ).Adj x) = uexc_nb G K none x := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, uexc_mem_nb]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by simpa using h3, by simp⟩
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, by simpa using hx, by simpa using h2⟩
  rw [hset]; ring

/-- `a_x e_J(x) ≤ a_x e(x) = 1 − a_x`. -/
lemma uexc_phi_le (S : Finset V) (v : V) :
    SCPos0.posA G d v * SCPos0.posE (exG G S) d v ≤ 1 - SCPos0.posA G d v := by
  rw [SCPos0.one_sub_posA, mul_comm (SCPos0.posE G d v)]
  exact mul_le_mul_of_nonneg_left (SCPos0.posE_mono_graph (uexc_exG_le G S) d v)
    (SCPos0.posA_pos G d v).le

lemma uexc_phi_nonneg (S : Finset V) (v : V) :
    0 ≤ SCPos0.posA G d v * SCPos0.posE (exG G S) d v :=
  mul_nonneg (SCPos0.posA_pos G d v).le (SCPos0.posE_nonneg _ d v)

end graph

/-! ## 5. The joint induction on `|K|` -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- First-passage sums inside `K` are at most the simple-path kernel of the induced subgraph
(the retained route of positive.md §1 is a simple path; every skipped excursion costs `≤ 1`). -/
def uexc_Tc (K : Finset V) : Prop :=
  ∀ v y : V, v ∈ K → y ∈ K → ∀ L : ℕ,
    ∑ k ∈ range L, uexc_ws G d K y true k none v ≤ greenFn (exG G Kᶜ) d v y

/-- **`F_K(x) ≤ a_x e_K(x)`** (positive.md §1, truncated at every length). -/
def uexc_Fc (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ L : ℕ, ∑ j ∈ range L, uexc_ex G d K x j ≤
    SCPos0.posA G d x * SCPos0.posE (exG G Kᶜ) d x

omit [Fintype V] [DecidableEq V] in
lemma uexc_shift {n : ℕ → ℝ} (hn : ∀ k, 0 ≤ n k) (h0 : n 0 = 0) (L : ℕ) :
    ∑ k ∈ range L, n k ≤ ∑ k ∈ range L, n (k + 1) := by
  have h1 := Finset.sum_range_succ' n L
  have h2 : ∑ k ∈ range L, n k ≤ ∑ k ∈ range (L + 1), n k :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ L)) fun k _ _ => hn k
  linarith

lemma uexc_greenFn_mono (S : Finset V) (x y : V) : greenFn (exG G S) d x y ≤ greenFn G d x y := by
  unfold greenFn
  exact SCPos0.path_sum_mono_graph (uexc_exG_le G S) x y (fun k => ((d : ℝ)⁻¹) ^ k)
    (fun k => by positivity)

/-- One step, then first-passage sums of `K'` bounded by its simple-path kernel. -/
lemma uexc_first_step_sum (K' : Finset V) {y v : V} (p : Option V) (hvy : v ≠ y) (hy : y ∈ K')
    (hT : uexc_Tc G d K') (L : ℕ) :
    ∑ k ∈ range L, uexc_ws G d K' y true k p v ≤
      uexc_t G d v * ∑ w ∈ uexc_nb G K' p v, greenFn (exG G K'ᶜ) d w y := by
  refine le_trans (uexc_shift (fun k => uexc_ws_nonneg G d K' y true k p v)
    (uexc_ws_zero_ne G d K' y true p hvy) L) ?_
  rw [Finset.sum_congr rfl (fun k _ => uexc_ws_succ_ne G d K' y true p k hvy), ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (uexc_t_nonneg G d v)
  rw [Finset.sum_comm]
  refine sum_le_sum fun w hw => ?_
  have hwK : w ∈ K' := ((uexc_mem_nb G).1 hw).2.1
  calc ∑ k ∈ range L, uexc_ws G d K' y true k (some v) w
      ≤ ∑ k ∈ range L, uexc_ws G d K' y true k none w :=
        sum_le_sum fun k _ => uexc_ws_le_none G d K' y true k _ w
    _ ≤ greenFn (exG G K'ᶜ) d w y := hT w y hwK hy L

/-- The induction step for the first-passage bound. -/
lemma uexc_Tc_step (K : Finset V) (hT : ∀ v ∈ K, uexc_Tc G d (K.erase v))
    (hF : ∀ y ∈ K, uexc_Fc G d (K.erase y)) : uexc_Tc G d K := by
  intro v y hv hy L
  by_cases hvy : v = y
  · subst hvy
    calc ∑ k ∈ range L, uexc_ws G d K v true k none v
        = ∑ k ∈ range L, (if k = 0 then (1 : ℝ) else 0) :=
          sum_congr rfl fun k _ => uexc_ws_stop_self G d K v none k
      _ ≤ 1 := uexc_sum_ite_zero_le L
      _ ≤ greenFn (exG G Kᶜ) d v v := Walks.one_le_greenFn_self _ d v
  have hφ : ∀ L, ∑ j ∈ range L, uexc_ex G d (K.erase y) v j ≤
      SCPos0.posA G d v * SCPos0.posE (exG G (K.erase y)ᶜ) d v :=
    hF y hy v (Finset.mem_erase.2 ⟨hvy, hv⟩)
  have hφa := uexc_phi_le G d (K.erase y)ᶜ v
  have ha := SCPos0.posA_pos G d v
  have hrec := uexc_rec (b := fun k => uexc_ws G d K y true k none v)
    (n := fun k => uexc_ws G d (K.erase v) y true k none v) (e := uexc_ex G d (K.erase y) v)
    (fun k => uexc_ws_nonneg G d _ _ _ _ _ _) (fun k => uexc_ex_nonneg G d _ _ _) hφ
    (by linarith)
    (by rw [uexc_ws_zero_ne G d K y true none hvy,
      uexc_ws_zero_ne G d (K.erase v) y true none hvy])
    (fun k => uexc_fr G d K hy hv hvy k none) L
  have hN : ∑ k ∈ range L, uexc_ws G d (K.erase v) y true k none v ≤
      SCPos0.posA G d v * greenFn (exG G Kᶜ) d v y := by
    have hy' : y ∈ K.erase v := Finset.mem_erase.2 ⟨Ne.symm hvy, hy⟩
    refine le_trans (uexc_first_step_sum G d (K.erase v) none hvy hy' (hT v hv) L) ?_
    rw [uexc_nb_erase_self]
    have h := uexc_green_step G d K hv y
    unfold uexc_t
    calc (d : ℝ)⁻¹ * SCPos0.posA G d v *
          ∑ w ∈ uexc_nb G K none v, greenFn (exG G (K.erase v)ᶜ) d w y
        = SCPos0.posA G d v * ((d : ℝ)⁻¹ *
            ∑ w ∈ uexc_nb G K none v, greenFn (exG G (K.erase v)ᶜ) d w y) := by ring
      _ ≤ SCPos0.posA G d v * greenFn (exG G Kᶜ) d v y := mul_le_mul_of_nonneg_left h ha.le
  have hG := Walks.greenFn_nonneg (exG G Kᶜ) d v y
  calc ∑ k ∈ range L, uexc_ws G d K y true k none v
      ≤ (∑ k ∈ range L, uexc_ws G d (K.erase v) y true k none v) /
          (1 - SCPos0.posA G d v * SCPos0.posE (exG G (K.erase y)ᶜ) d v) := hrec
    _ ≤ (SCPos0.posA G d v * greenFn (exG G Kᶜ) d v y) /
          (1 - SCPos0.posA G d v * SCPos0.posE (exG G (K.erase y)ᶜ) d v) :=
        div_le_div_of_nonneg_right hN (by linarith)
    _ ≤ greenFn (exG G Kᶜ) d v y := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith

/-- The extra route `x, w, x` of an excursion: `Σ_{k<L} N_k ≤ Σ_{k<L} N'_k + t(w)` (the only
difference between the two first steps from `w` is the immediate return to `x`). -/
lemma uexc_nn' (K : Finset V) {x w : V} (hx : x ∈ K) (hxw : G.Adj x w) (L : ℕ) :
    ∑ k ∈ range L, uexc_ws G d (K.erase w) x true k none w ≤
      ∑ k ∈ range L, uexc_ws G d (K.erase w) x true k (some x) w + uexc_t G d w := by
  have hwx : w ≠ x := (G.ne_of_adj hxw).symm
  have hmem : x ∈ uexc_nb G (K.erase w) none w :=
    (uexc_mem_nb G).2 ⟨hxw.symm, Finset.mem_erase.2 ⟨Ne.symm hwx, hx⟩, by simp⟩
  have herase : (uexc_nb G (K.erase w) none w).erase x = uexc_nb G (K.erase w) (some x) w := by
    ext w'
    simp only [Finset.mem_erase, uexc_mem_nb, ne_eq, Option.some.injEq, reduceCtorEq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, fun h => h1 h.symm⟩
    · rintro ⟨h2, h3, h1⟩; exact ⟨fun h => h1 h.symm, h2, h3⟩
  have hterm : ∀ k, uexc_ws G d (K.erase w) x true k none w ≤
      uexc_ws G d (K.erase w) x true k (some x) w + (if k = 1 then uexc_t G d w else 0) := by
    intro k
    cases k with
    | zero =>
      rw [uexc_ws_zero_ne G d _ x true none hwx, uexc_ws_zero_ne G d _ x true (some x) hwx]
      simp
    | succ k =>
      rw [uexc_ws_succ_ne G d _ x true none k hwx, uexc_ws_succ_ne G d _ x true (some x) k hwx,
        ← Finset.add_sum_erase _ _ hmem, herase, uexc_ws_stop_self]
      by_cases hk : k = 0
      · subst hk; simp; ring_nf; rfl
      · rw [if_neg hk, if_neg (by omega)]; ring_nf; rfl
  calc ∑ k ∈ range L, uexc_ws G d (K.erase w) x true k none w
      ≤ ∑ k ∈ range L, (uexc_ws G d (K.erase w) x true k (some x) w +
          (if k = 1 then uexc_t G d w else 0)) := sum_le_sum fun k _ => hterm k
    _ = ∑ k ∈ range L, uexc_ws G d (K.erase w) x true k (some x) w +
          (if 1 ∈ range L then uexc_t G d w else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    _ ≤ _ := by
        split_ifs
        · exact le_rfl
        · linarith [uexc_t_nonneg G d w]

/-- The excursions from `x` through a first step `x → w`: the retained simple cycles cost
`≤ d⁻¹ Σ_{w'} G^{K−w}(w',x)`, the route `x,w,x` costs `≤ d⁻¹ a_w e_{K−x}(w)` (positive.md §1). -/
lemma uexc_exc_bound (K : Finset V) (hT : ∀ v ∈ K, uexc_Tc G d (K.erase v))
    (hF : ∀ y ∈ K, uexc_Fc G d (K.erase y)) {x w : V} (hx : x ∈ K)
    (hw : w ∈ uexc_nb G K none x) (L : ℕ) :
    ∑ k ∈ range L, uexc_ws G d K x true k (some x) w ≤
      (d : ℝ)⁻¹ * (∑ w' ∈ uexc_nb G (K.erase w) (some x) w, greenFn (exG G (K.erase w)ᶜ) d w' x +
        SCPos0.posA G d w * SCPos0.posE (exG G (K.erase x)ᶜ) d w) := by
  obtain ⟨hxw, hwK, -⟩ := (uexc_mem_nb G).1 hw
  have hwx : w ≠ x := (G.ne_of_adj hxw).symm
  have hφ : ∀ L, ∑ j ∈ range L, uexc_ex G d (K.erase x) w j ≤
      SCPos0.posA G d w * SCPos0.posE (exG G (K.erase x)ᶜ) d w :=
    hF x hx w (Finset.mem_erase.2 ⟨hwx, hwK⟩)
  have hφa := uexc_phi_le G d (K.erase x)ᶜ w
  have hφ0 := uexc_phi_nonneg G d (K.erase x)ᶜ w
  have ha := SCPos0.posA_pos G d w
  have hR0 : 0 ≤ ∑ w' ∈ uexc_nb G (K.erase w) (some x) w, greenFn (exG G (K.erase w)ᶜ) d w' x :=
    sum_nonneg fun _ _ => Walks.greenFn_nonneg _ d _ _
  have htw0 := uexc_t_nonneg G d w
  have hB := uexc_rec (b := fun k => uexc_ws G d K x true k none w)
    (n := fun k => uexc_ws G d (K.erase w) x true k none w) (e := uexc_ex G d (K.erase x) w)
    (fun k => uexc_ws_nonneg G d _ _ _ _ _ _) (fun k => uexc_ex_nonneg G d _ _ _) hφ
    (by linarith)
    (by rw [uexc_ws_zero_ne G d K x true none hwx,
      uexc_ws_zero_ne G d (K.erase w) x true none hwx])
    (fun k => uexc_fr G d K hx hwK hwx k none) L
  have hB' := uexc_rec_sum (b := fun k => uexc_ws G d K x true k none w)
    (b' := fun k => uexc_ws G d K x true k (some x) w)
    (n := fun k => uexc_ws G d (K.erase w) x true k (some x) w) (e := uexc_ex G d (K.erase x) w)
    (fun k => uexc_ws_nonneg G d _ _ _ _ _ _) (fun k => uexc_ex_nonneg G d _ _ _) hφ
    (by rw [uexc_ws_zero_ne G d K x true (some x) hwx,
      uexc_ws_zero_ne G d (K.erase w) x true (some x) hwx])
    (fun k => uexc_fr G d K hx hwK hwx k (some x)) L
  have hx' : x ∈ K.erase w := Finset.mem_erase.2 ⟨Ne.symm hwx, hx⟩
  have hN' := uexc_first_step_sum G d (K.erase w) (some x) hwx hx' (hT w hwK) L
  have hNN' := uexc_nn' G d K hx hxw L
  -- abbreviations (as plain equalities, no `set`)
  generalize hBdef : ∑ k ∈ range L, uexc_ws G d K x true k none w = B at hB hB'
  generalize hB'def : ∑ k ∈ range L, uexc_ws G d K x true k (some x) w = B' at hB'
  generalize hNdef : ∑ k ∈ range L, uexc_ws G d (K.erase w) x true k none w = N at hB hNN'
  generalize hN'def : ∑ k ∈ range L, uexc_ws G d (K.erase w) x true k (some x) w = N' at hB' hN' hNN'
  generalize hRdef : ∑ w' ∈ uexc_nb G (K.erase w) (some x) w,
    greenFn (exG G (K.erase w)ᶜ) d w' x = R at hN' hR0
  generalize hφdef : SCPos0.posA G d w * SCPos0.posE (exG G (K.erase x)ᶜ) d w = φ at hB hB' hφa hφ0
  have hD : 0 < 1 - φ := by linarith
  have h1 : B' ≤ N' + φ * ((N' + uexc_t G d w) / (1 - φ)) := by
    have : φ * B ≤ φ * ((N' + uexc_t G d w) / (1 - φ)) :=
      mul_le_mul_of_nonneg_left (hB.trans (div_le_div_of_nonneg_right hNN' hD.le)) hφ0
    linarith
  have h2 : N' + φ * ((N' + uexc_t G d w) / (1 - φ)) = (N' + φ * uexc_t G d w) / (1 - φ) := by
    field_simp; ring
  have h3 : (N' + φ * uexc_t G d w) / (1 - φ) ≤
      (uexc_t G d w * R + φ * uexc_t G d w) / SCPos0.posA G d w := by
    calc (N' + φ * uexc_t G d w) / (1 - φ) ≤ (uexc_t G d w * R + φ * uexc_t G d w) / (1 - φ) :=
          div_le_div_of_nonneg_right (by linarith) hD.le
      _ ≤ (uexc_t G d w * R + φ * uexc_t G d w) / SCPos0.posA G d w :=
          div_le_div_of_nonneg_left (by positivity) ha (by linarith)
  have h4 : (uexc_t G d w * R + φ * uexc_t G d w) / SCPos0.posA G d w = (d : ℝ)⁻¹ * (R + φ) := by
    unfold uexc_t; field_simp
  linarith

/-- The induction step for `F_K(x) ≤ a_x e_K(x)`. -/
lemma uexc_Fc_step (K : Finset V) (hT : ∀ v ∈ K, uexc_Tc G d (K.erase v))
    (hF : ∀ y ∈ K, uexc_Fc G d (K.erase y)) : uexc_Fc G d K := by
  intro x hx L
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hterm : ∀ w ∈ uexc_nb G K none x,
      (d : ℝ)⁻¹ * (∑ w' ∈ uexc_nb G (K.erase w) (some x) w, greenFn (exG G (K.erase w)ᶜ) d w' x +
        SCPos0.posA G d w * SCPos0.posE (exG G (K.erase x)ᶜ) d w) ≤
      greenTail (exG G Kᶜ) d 2 w x + (d : ℝ)⁻¹ * SCPos0.posE (exG G (K.erase x)ᶜ) d w := by
    intro w hw
    have hwK : w ∈ K := ((uexc_mem_nb G).1 hw).2.1
    have h1 := uexc_tail_step G d K hwK x
    have h2 : SCPos0.posA G d w * SCPos0.posE (exG G (K.erase x)ᶜ) d w ≤
        SCPos0.posE (exG G (K.erase x)ᶜ) d w :=
      mul_le_of_le_one_left (SCPos0.posE_nonneg _ d w) (SCPos0.posA_le_one G d w)
    have h3 := mul_le_mul_of_nonneg_left h2 hdi
    rw [mul_add]
    linarith
  have hsum : ∑ j ∈ range L, uexc_ex G d K x j = uexc_t G d x *
      ∑ w ∈ uexc_nb G K none x, ∑ j ∈ range L, uexc_ws G d K x true j (some x) w := by
    unfold uexc_ex
    rw [← Finset.mul_sum, Finset.sum_comm]
  have e1 : ∑ w ∈ uexc_nb G K none x, (greenTail (exG G Kᶜ) d 2 w x +
        (d : ℝ)⁻¹ * SCPos0.posE (exG G (K.erase x)ᶜ) d w) =
      ∑ w ∈ uexc_nb G K none x, greenTail (exG G Kᶜ) d 2 w x +
        (d : ℝ)⁻¹ * ∑ w ∈ uexc_nb G K none x, SCPos0.posE (exG G (K.erase x)ᶜ) d w := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : 2 * cycleSum (exG G Kᶜ) d x =
      (d : ℝ)⁻¹ * ∑ w ∈ uexc_nb G K none x, greenTail (exG G Kᶜ) d 2 w x := by
    rw [uexc_two_cycleSum G d K hx, Finset.mul_sum]
  have hrec := uexc_posE_rec G d K hx
  have hax := SCPos0.posA_pos G d x
  rw [hsum]
  calc uexc_t G d x * ∑ w ∈ uexc_nb G K none x, ∑ j ∈ range L, uexc_ws G d K x true j (some x) w
      ≤ uexc_t G d x * ∑ w ∈ uexc_nb G K none x, (greenTail (exG G Kᶜ) d 2 w x +
          (d : ℝ)⁻¹ * SCPos0.posE (exG G (K.erase x)ᶜ) d w) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun w hw =>
          (uexc_exc_bound G d K hT hF hx hw L).trans (hterm w hw)) (uexc_t_nonneg G d x)
    _ = SCPos0.posA G d x * (2 * cycleSum (exG G Kᶜ) d x + ((d : ℝ)⁻¹) ^ 2 *
          ∑ w ∈ uexc_nb G K none x, SCPos0.posE (exG G (K.erase x)ᶜ) d w) := by
        rw [e1, e2]; unfold uexc_t; ring
    _ ≤ SCPos0.posA G d x * SCPos0.posE (exG G Kᶜ) d x := mul_le_mul_of_nonneg_left hrec hax.le

/-- **The joint induction on `|K|`** (positive.md §1: "by induction on the number of vertices …
The empty case starts the induction"). -/
theorem uexc_main (K : Finset V) : uexc_Tc G d K ∧ uexc_Fc G d K := by
  induction K using Finset.strongInduction with
  | H K ih =>
    have hT : ∀ v ∈ K, uexc_Tc G d (K.erase v) := fun v hv => (ih _ (Finset.erase_ssubset hv)).1
    have hF : ∀ v ∈ K, uexc_Fc G d (K.erase v) := fun v hv => (ih _ (Finset.erase_ssubset hv)).2
    exact ⟨uexc_Tc_step G d K hT hF, uexc_Fc_step G d K hT hF⟩

/-- **Closed walks** (positive.md §1: `U^0(x,x) = 1/(1−F_V(x)) ≤ 1+e(x)`): sequences of first
returns, junction constraints dropped. -/
lemma uexc_closed (K : Finset V) {x : V} (hx : x ∈ K) (hF : uexc_Fc G d K) (L : ℕ) :
    ∑ n ∈ range L, uexc_ws G d K x false n none x ≤ 1 + SCPos0.posE G d x := by
  have hφ := hF x hx
  have hφa := uexc_phi_le G d Kᶜ x
  have ha := SCPos0.posA_pos G d x
  have hrec := uexc_rec (b := fun k => uexc_ws G d K x false k none x)
    (n := fun k => if k = 0 then (1 : ℝ) else 0) (e := uexc_ex G d K x)
    (fun k => uexc_ws_nonneg G d _ _ _ _ _ _) (fun k => uexc_ex_nonneg G d _ _ _) hφ
    (by linarith) (by simp [uexc_ws]) (fun k => ?_) L
  · calc ∑ n ∈ range L, uexc_ws G d K x false n none x
        ≤ (∑ k ∈ range L, (if k = 0 then (1 : ℝ) else 0)) /
            (1 - SCPos0.posA G d x * SCPos0.posE (exG G Kᶜ) d x) := hrec
      _ ≤ 1 / (1 - SCPos0.posA G d x * SCPos0.posE (exG G Kᶜ) d x) :=
          div_le_div_of_nonneg_right (uexc_sum_ite_zero_le L) (by linarith)
      _ ≤ 1 / SCPos0.posA G d x := one_div_le_one_div_of_le ha (by linarith)
      _ = 1 + SCPos0.posE G d x := by unfold SCPos0.posA; rw [one_div, inv_inv]
  · rw [uexc_ws_succ_false, if_neg (Nat.succ_ne_zero k), zero_add]
    calc uexc_t G d x * ∑ w ∈ uexc_nb G K none x, uexc_ws G d K x false k (some x) w
        ≤ uexc_t G d x * ∑ w ∈ uexc_nb G K none x, ∑ m ∈ range (k + 1),
            uexc_ws G d K x true m (some x) w * uexc_ws G d K x false (k - m) none x :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => uexc_dec G d K x k (some x) w)
            (uexc_t_nonneg G d x)
      _ = ∑ j ∈ range (k + 1), uexc_ex G d K x j * uexc_ws G d K x false (k - j) none x := by
          rw [uexc_swap]
          refine sum_congr rfl fun j _ => ?_
          unfold uexc_ex
          rw [← Finset.sum_mul, mul_assoc]

/-- **General walks** (positive.md §1: "allowing them also at the initial and final vertices"):
`Σ_{l<L} (walks x → y) ≤ G(x,y)(1 + e(y))`. -/
lemma uexc_walk_bound (x y : V) (L : ℕ) :
    ∑ l ∈ range L, uexc_ws G d univ y false l none x ≤
      greenFn G d x y * (1 + SCPos0.posE G d y) := by
  have hm := uexc_main G d (univ : Finset V)
  have he := SCPos0.posE_nonneg G d y
  calc ∑ l ∈ range L, uexc_ws G d univ y false l none x
      ≤ ∑ l ∈ range L, ∑ m ∈ range (l + 1), uexc_ws G d univ y true m none x *
          uexc_ws G d univ y false (l - m) none y :=
        sum_le_sum fun l _ => uexc_dec G d univ y l none x
    _ ≤ (∑ m ∈ range L, uexc_ws G d univ y true m none x) *
          (∑ k ∈ range L, uexc_ws G d univ y false k none y) :=
        uexc_conv (fun m => uexc_ws G d univ y true m none x)
          (fun k => uexc_ws G d univ y false k none y) (fun _ => uexc_ws_nonneg G d _ _ _ _ _ _)
          (fun _ => uexc_ws_nonneg G d _ _ _ _ _ _) L
    _ ≤ greenFn (exG G univᶜ) d x y * (1 + SCPos0.posE G d y) :=
        mul_le_mul (hm.1 x y (mem_univ x) (mem_univ y) L)
          (uexc_closed G d univ (mem_univ y) hm.2 L)
          (sum_nonneg fun _ _ => uexc_ws_nonneg G d _ _ _ _ _ _) (Walks.greenFn_nonneg _ d _ _)
    _ ≤ greenFn G d x y * (1 + SCPos0.posE G d y) :=
        mul_le_mul_of_nonneg_right (uexc_greenFn_mono G d (univᶜ : Finset V) x y) (by linarith)

end main

/-! ## 6. The bridge to `posUl` (NB-WORD lists) -/

section bridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The weight `∏_{non-final} d⁻¹ a` of a vertex list. -/
def uexc_vw : List V → ℝ
  | a :: b :: l => uexc_t G d a * uexc_vw (b :: l)
  | _ => 1

lemma uexc_vw_nonneg : ∀ l : List V, 0 ≤ uexc_vw G d l
  | [] => by simp [uexc_vw]
  | [_] => by simp [uexc_vw]
  | a :: b :: l => by
      simp only [uexc_vw]
      exact mul_nonneg (uexc_t_nonneg G d a) (uexc_vw_nonneg (b :: l))

lemma uexc_posS_zero (x y : V) :
    posS G d 0 x y = (d : ℝ)⁻¹ * Real.sqrt (SCPos0.posA G d x * SCPos0.posA G d y) := by
  simp [posS, SCPos0.posR]

/-- positive.md §1: "Give every walk weight `d^{-l}∏_{i=0}^l a_{x_i}`, equal to the edge product
times `√(a_{x_0}a_{x_l})`", in the form `wt(w)·√a_{x_0} = vw(w)·√a_{x_l}`. -/
lemma uexc_wtW_mul_sqrt : ∀ (l : List V) (a : V),
    SCGen.wtW (posS G d 0) (a :: l) * Real.sqrt (SCPos0.posA G d a) =
      uexc_vw G d (a :: l) *
        Real.sqrt (SCPos0.posA G d ((a :: l).getLast (List.cons_ne_nil a l)))
  | [], a => by simp [SCGen.wtW, uexc_vw]
  | b :: l, a => by
      have ih := uexc_wtW_mul_sqrt l b
      have hsq := Real.mul_self_sqrt (SCPos0.posA_pos G d a).le
      simp only [List.getLast_cons_cons, SCGen.wtW, uexc_vw]
      rw [uexc_posS_zero, Real.sqrt_mul (SCPos0.posA_pos G d a).le, mul_assoc (uexc_t G d a),
        ← ih]
      unfold uexc_t
      linear_combination ((d : ℝ)⁻¹ * SCGen.wtW (posS G d 0) (b :: l) *
        Real.sqrt (SCPos0.posA G d b)) * hsq

/-- Nonbacktracking walks of `l` steps from `v` to `y` whose second vertex is not `p`. -/
def uexc_W (y : V) (l : ℕ) (p : Option V) (v : V) : Finset (List V) :=
  (SCGen.nbw G l).filter (fun w => w.head? = some v ∧ w.getLast? = some y ∧
    ∀ q, p = some q → w.tail.head? ≠ some q)

lemma uexc_W_succ {y : V} {l : ℕ} {p : Option V} {v : V} {w : List V}
    (hw : w ∈ uexc_W G y (l + 1) p v) :
    ∃ u r, w = v :: u :: r ∧ u ∈ uexc_nb G univ p v ∧ (u :: r) ∈ uexc_W G y l (some v) u := by
  simp only [uexc_W, Finset.mem_filter, SCGen.N.nbJoin_decomp_mem_nbw] at hw
  obtain ⟨⟨hlen, hnb⟩, hh, hl, hp⟩ := hw
  rcases w with _ | ⟨a, _ | ⟨u, r⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [SCGen.N.nbJoin_decomp_isNBW_cons_cons] at hnb
    obtain ⟨hadj, hr, hnb'⟩ := hnb
    refine ⟨u, r, rfl, (uexc_mem_nb G).2 ⟨hadj, Finset.mem_univ _, ?_⟩, ?_⟩
    · intro hpu; exact hp u hpu (by simp)
    · simp only [uexc_W, Finset.mem_filter, SCGen.N.nbJoin_decomp_mem_nbw]
      refine ⟨⟨by simpa using hlen, hnb'⟩, by simp, by simpa using hl, ?_⟩
      intro q hq
      simp only [Option.some.injEq] at hq
      subst hq
      simpa using hr

/-- **The bridge**: the NB-WORD walk sum is dominated by the recursion (first-step decomposition
of `SCGen.nbw`). -/
lemma uexc_br (y : V) (l : ℕ) : ∀ (p : Option V) (v : V),
    ∑ w ∈ uexc_W G y l p v, uexc_vw G d w ≤ uexc_ws G d univ y false l p v := by
  induction l with
  | zero =>
    intro p v
    have hsub : uexc_W G y 0 p v ⊆ (if v = y then {[v]} else ∅) := by
      intro w hw
      simp only [uexc_W, Finset.mem_filter, SCGen.N.nbJoin_decomp_mem_nbw] at hw
      obtain ⟨⟨hlen, -⟩, hh, hl, -⟩ := hw
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
      subst hh; subst hl
      simp
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun w _ _ => uexc_vw_nonneg G d w) ?_
    split_ifs with h
    · simp [uexc_vw, uexc_ws, h]
    · simp [uexc_ws, h]
  | succ l ih =>
    intro p v
    rw [uexc_ws_succ_false]
    have e := Walks.sum_dp (uexc_nb G univ p v) (fun u => uexc_W G y l (some v) u)
      (fun q => uexc_t G d v * uexc_vw G d q.2)
    dsimp only at e
    calc ∑ w ∈ uexc_W G y (l + 1) p v, uexc_vw G d w
        ≤ ∑ q ∈ Walks.dp (uexc_nb G univ p v) (fun u => uexc_W G y l (some v) u),
            uexc_t G d v * uexc_vw G d q.2 := by
          refine Walks.sum_le_of_inj (fun w => (w.tail.headD v, w.tail))
            (fun q _ => mul_nonneg (uexc_t_nonneg G d v) (uexc_vw_nonneg G d _)) ?_ ?_ ?_
          · intro w hw
            obtain ⟨u, r, rfl, hu, hr⟩ := uexc_W_succ G hw
            show (u, u :: r) ∈ Walks.dp _ _
            rw [Walks.mem_dp]
            exact ⟨hu, hr⟩
          · intro w hw w' hw' h
            obtain ⟨u, r, rfl, -, -⟩ := uexc_W_succ G hw
            obtain ⟨u', r', rfl, -, -⟩ := uexc_W_succ G hw'
            simp only [List.tail_cons, List.headD_cons, Prod.mk.injEq] at h
            rw [h.2]
          · intro w hw
            obtain ⟨u, r, rfl, -, -⟩ := uexc_W_succ G hw
            simp [uexc_vw]
      _ = uexc_t G d v * ∑ u ∈ uexc_nb G univ p v, ∑ w ∈ uexc_W G y l (some v) u,
            uexc_vw G d w := by
          rw [e, Finset.mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
      _ ≤ uexc_t G d v * ∑ u ∈ uexc_nb G univ p v, uexc_ws G d univ y false l (some v) u :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ih (some v) u) (uexc_t_nonneg G d v)

/-- `U^0_l(x,y)·√a_x ≤ √a_y·(recursion)`. -/
lemma uexc_posUl_le (l : ℕ) (x y : V) :
    posUl G d 0 l x y * Real.sqrt (SCPos0.posA G d x) ≤
      Real.sqrt (SCPos0.posA G d y) * uexc_ws G d univ y false l none x := by
  have hW : uexc_W G y l none x =
      (SCGen.nbw G l).filter (fun w => w.head? = some x ∧ w.getLast? = some y) := by
    unfold uexc_W
    exact Finset.filter_congr fun w _ => by simp
  have hterm : ∀ w ∈ (SCGen.nbw G l).filter (fun w => w.head? = some x ∧ w.getLast? = some y),
      SCGen.wtW (posS G d 0) w * Real.sqrt (SCPos0.posA G d x) =
        Real.sqrt (SCPos0.posA G d y) * uexc_vw G d w := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨-, hh, hl⟩ := hw
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (Walks.ne_nil_of_head hh)
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    have hl' : (a :: t).getLast (List.cons_ne_nil a t) = y := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hl
      exact Option.some.inj hl
    rw [uexc_wtW_mul_sqrt, hl', mul_comm]
  unfold posUl
  rw [Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hW]
  exact mul_le_mul_of_nonneg_left (uexc_br G d y l none x) (Real.sqrt_nonneg _)

end bridge

/-! ## 7. The node -/

/-- **[U-EXC]** (positive.md §1): "It suffices to prove it at `τ=0`. … We claim
`F_J(x) ≤ a_x e_J(x) ≤ 1−a_x`. … Applying the same deletion of excursions to a general walk,
allowing them also at the initial and final vertices, proves the two bounds on `U`." Summability:
"Absolute convergence holds by the preceding bound". The constant is `C = 1 + C_e` with `C_e` the
bound `e ≤ C_e` of `SCPos0.pos0_bundle`. Type: verbatim the frozen `PosUExcStmt d`. -/
theorem u_exc_proof {d : ℕ} (hd : 2 ≤ d) : PosUExcStmt d := by
  obtain ⟨Ce, hCe0, hCe⟩ := SCPos0.pos0_bundle hd
  refine ⟨1 + Ce, by linarith, ?_⟩
  intro V _ _ G _ hdeg
  obtain ⟨hE, -, -, -, -⟩ := hCe V G hdeg
  have hnn : ∀ (x y : V) (l : ℕ), 0 ≤ posUl G d 0 l x y := fun x y l => posUl_nonneg G d 0 l x y
  -- diagonal partial sums: `≤ 1/(1 − F_V(x)) ≤ 1 + e(x)`
  have hdiag : ∀ (x : V) (L : ℕ), ∑ l ∈ range L, posUl G d 0 l x x ≤ 1 + SCPos0.posE G d x := by
    intro x L
    have hs : 0 < Real.sqrt (SCPos0.posA G d x) := Real.sqrt_pos.2 (SCPos0.posA_pos G d x)
    have h1 : ∀ l, posUl G d 0 l x x ≤ uexc_ws G d univ x false l none x := by
      intro l
      have h := uexc_posUl_le G d l x x
      rw [mul_comm (Real.sqrt _)] at h
      exact le_of_mul_le_mul_right h hs
    exact (sum_le_sum fun l _ => h1 l).trans
      (uexc_closed G d univ (mem_univ x) (uexc_main G d univ).2 L)
  -- all partial sums: `≤ G(x,y)/√(a_x a_y) ≤ (1 + C_e) G(x,y)`
  have hoff : ∀ (x y : V) (L : ℕ),
      ∑ l ∈ range L, posUl G d 0 l x y ≤ (1 + Ce) * greenFn G d x y := by
    intro x y L
    have hS0 : 0 ≤ ∑ l ∈ range L, posUl G d 0 l x y := sum_nonneg fun l _ => hnn x y l
    have hax := SCPos0.posA_pos G d x
    have hay := SCPos0.posA_pos G d y
    have hey := SCPos0.posE_nonneg G d y
    have h1 : (∑ l ∈ range L, posUl G d 0 l x y) * Real.sqrt (SCPos0.posA G d x) ≤
        Real.sqrt (SCPos0.posA G d y) * (greenFn G d x y * (1 + SCPos0.posE G d y)) := by
      rw [Finset.sum_mul]
      calc ∑ l ∈ range L, posUl G d 0 l x y * Real.sqrt (SCPos0.posA G d x)
          ≤ ∑ l ∈ range L, Real.sqrt (SCPos0.posA G d y) * uexc_ws G d univ y false l none x :=
            sum_le_sum fun l _ => uexc_posUl_le G d l x y
        _ = Real.sqrt (SCPos0.posA G d y) * ∑ l ∈ range L, uexc_ws G d univ y false l none x :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt (SCPos0.posA G d y) * (greenFn G d x y * (1 + SCPos0.posE G d y)) :=
            mul_le_mul_of_nonneg_left (uexc_walk_bound G d x y L) (Real.sqrt_nonneg _)
    have hay1 : SCPos0.posA G d y * (1 + SCPos0.posE G d y) = 1 := by
      unfold SCPos0.posA
      exact inv_mul_cancel₀ (by linarith)
    have hsy := Real.mul_self_sqrt hay.le
    have h2 : (∑ l ∈ range L, posUl G d 0 l x y) *
        (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d y)) ≤ greenFn G d x y := by
      calc (∑ l ∈ range L, posUl G d 0 l x y) *
            (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d y))
          = ((∑ l ∈ range L, posUl G d 0 l x y) * Real.sqrt (SCPos0.posA G d x)) *
              Real.sqrt (SCPos0.posA G d y) := by ring
        _ ≤ (Real.sqrt (SCPos0.posA G d y) * (greenFn G d x y * (1 + SCPos0.posE G d y))) *
              Real.sqrt (SCPos0.posA G d y) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = greenFn G d x y * ((Real.sqrt (SCPos0.posA G d y) *
              Real.sqrt (SCPos0.posA G d y)) * (1 + SCPos0.posE G d y)) := by ring
        _ = greenFn G d x y := by rw [hsy, hay1, mul_one]
    have hpos : 0 < 1 + Ce := by linarith
    have hc : (1 + Ce)⁻¹ ≤ Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d y) := by
      have hax' : (1 + Ce)⁻¹ ≤ SCPos0.posA G d x := by
        unfold SCPos0.posA
        exact inv_anti₀ (by linarith [SCPos0.posE_nonneg G d x]) (by linarith [(hE x).2])
      have hay' : (1 + Ce)⁻¹ ≤ SCPos0.posA G d y := by
        unfold SCPos0.posA
        exact inv_anti₀ (by linarith) (by linarith [(hE y).2])
      have hsq : Real.sqrt ((1 + Ce)⁻¹) * Real.sqrt ((1 + Ce)⁻¹) = (1 + Ce)⁻¹ :=
        Real.mul_self_sqrt (by positivity)
      calc (1 + Ce)⁻¹ = Real.sqrt ((1 + Ce)⁻¹) * Real.sqrt ((1 + Ce)⁻¹) := hsq.symm
        _ ≤ Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d y) :=
            mul_le_mul (Real.sqrt_le_sqrt hax') (Real.sqrt_le_sqrt hay') (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
    have h3 : (∑ l ∈ range L, posUl G d 0 l x y) * (1 + Ce)⁻¹ ≤ greenFn G d x y :=
      (mul_le_mul_of_nonneg_left hc hS0).trans h2
    calc ∑ l ∈ range L, posUl G d 0 l x y
        = (∑ l ∈ range L, posUl G d 0 l x y) * (1 + Ce)⁻¹ * (1 + Ce) := by field_simp
      _ ≤ greenFn G d x y * (1 + Ce) := mul_le_mul_of_nonneg_right h3 hpos.le
      _ = (1 + Ce) * greenFn G d x y := mul_comm _ _
  refine ⟨fun x y => summable_of_sum_range_le (fun l => hnn x y l) (hoff x y), fun x y => ?_,
    fun x => ?_⟩
  · show ∑' l, posUl G d 0 l x y ≤ (1 + Ce) * greenFn G d x y
    exact Real.tsum_le_of_sum_range_le (fun l => hnn x y l) (hoff x y)
  · show ∑' l, posUl G d 0 l x x ≤ 1 + SCPos0.posE G d x
    exact Real.tsum_le_of_sum_range_le (fun l => hnn x x l) (hdiag x)

end CritFPTAS.SCPositive
