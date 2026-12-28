import CritFPTAS.WalksT2Defs
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# WALKS-15, part (T2): the proved helpers of the node skeleton, in a sorry-free module

This module is a **verbatim copy** of lines 26–290 of the frozen skeleton `WalksT2Nodes.lean`
(sha256 `81cdc176…`): every declaration there before the section "The open nodes", with the same
names, statements and proofs, and nothing else. It exists so that the node proof files of the
parallel round (`w15bN_*.lean`) and the assembly `w15bFinal.lean` can use these helpers without
importing the three `sorry`s of `WalksT2Nodes.lean` (LOCAL_WORKFLOW §1: the root import closure
must be sorry-free).

**Never import this module together with `WalksT2Nodes.lean`** (duplicate names). At integration,
`WalksT2Nodes.lean` is retired: its helpers are here, its three frozen statements and
`t2_n25_dart` are restated verbatim (and proved) in `w15bFinal.lean`, and `WalksT2.lean` imports
`w15bFinal` in place of `WalksT2Nodes` (one import line; coordinator). Design report:
`reports/WALKS15-design.md` §8.

Contents: `supPref` facts, `vertE_le_stopE_sup`, `vertE_nonneg`, `vertE_mono`, `unifE_mono`,
`unifE_add`, `unifE_smul`, `unifE_le_of_vertE_le`, `vertE_le_card_mul_unifE`, `liveWt_reverse`,
`reverse_mem_liveSet`, `unifE_reverse` (NREV), `t2_chord` (NCHORD), `dyadic_hardy` (NHARDY).
-/

namespace CritFPTAS
namespace Walks

open Finset

/-! ### `supPref` -/

section suppref

variable {W : Type*}

lemma supPref_nonneg (F : List W → ℝ) : ∀ l, 0 ≤ supPref F l
  | [] => le_refl _
  | x :: l => le_max_of_le_right (supPref_nonneg F l)

lemma le_supPref (F : List W → ℝ) (x : W) (l : List W) : F (x :: l) ≤ supPref F (x :: l) :=
  le_max_left _ _

lemma supPref_append_le (F : List W → ℝ) (τ : List W) :
    ∀ e : List W, supPref F τ ≤ supPref F (e ++ τ)
  | [] => le_refl _
  | y :: e => le_max_of_le_right (supPref_append_le F τ e)

lemma supPref_mono (F : List W → ℝ) {τ l : List W} (h : τ <:+ l) :
    supPref F τ ≤ supPref F l := by
  obtain ⟨e, rfl⟩ := h
  exact supPref_append_le F τ e

/-- For a nonnegative functional the supremum over prefixes is attained at a nonempty suffix. -/
lemma supPref_attained {F : List W → ℝ} (hF : ∀ l, 0 ≤ F l) :
    ∀ l : List W, l ≠ [] → ∃ σ, σ <:+ l ∧ σ ≠ [] ∧ supPref F l = F σ
  | [], h => absurd rfl h
  | [x], _ => ⟨[x], List.suffix_refl _, by simp, by
      simp only [supPref]; exact max_eq_left (hF _)⟩
  | x :: y :: l, _ => by
    rcases le_total (supPref F (y :: l)) (F (x :: y :: l)) with h | h
    · exact ⟨x :: y :: l, List.suffix_refl _, by simp, by
        show max _ _ = _; exact max_eq_left h⟩
    · obtain ⟨σ, hs, hne, he⟩ := supPref_attained hF (y :: l) (by simp)
      exact ⟨σ, hs.trans (List.suffix_cons x _), hne, by
        show max _ _ = _; rw [max_eq_right h, he]⟩

end suppref

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-- **Fixed horizon versus the supremum over live prefixes**:
`E[1_{t<T} e^{cΦ(P_t)}] ≤ E e^{c sup_{s<T} Φ(P_s)}`. -/
theorem vertE_le_stopE_sup (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (t : ℕ)
    (Φ : List V → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    vertE G d a t (fun l => Real.exp (c * Φ l)) ≤
      stopE G d a (fun l => Real.exp (c * supPref Φ l)) := by
  refine le_trans ?_ (vertE_le_stopE hd hdeg a t _ (fun _ => (Real.exp_pos _).le)
    (fun τ l hs => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (supPref_mono Φ hs) hc)))
  unfold vertE
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' := (mem_liveSet G).1 (Finset.mem_filter.1 hl).1
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hl')
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_supPref Φ x l') hc)) (liveWt_nonneg d _)

lemma vertE_nonneg (a : V) (t : ℕ) {F : List V → ℝ} (hF : ∀ l, 0 ≤ F l) :
    0 ≤ vertE G d a t F :=
  Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (hF l)

lemma vertE_mono (a : V) (t : ℕ) {F F' : List V → ℝ}
    (h : ∀ l ∈ liveSet G a, F l ≤ F' l) : vertE G d a t F ≤ vertE G d a t F' := by
  unfold vertE
  exact Finset.sum_le_sum fun l hl =>
    mul_le_mul_of_nonneg_left (h l (Finset.mem_filter.1 hl).1) (liveWt_nonneg d l)

lemma unifE_mono (t : ℕ) {F F' : List V → ℝ} (h : ∀ a, ∀ l ∈ liveSet G a, F l ≤ F' l) :
    unifE G d t F ≤ unifE G d t F' := by
  unfold unifE
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => vertE_mono a t (h a))
    (by positivity)

lemma unifE_add (t : ℕ) (F F' : List V → ℝ) :
    unifE G d t (fun l => F l + F' l) = unifE G d t F + unifE G d t F' := by
  unfold unifE vertE
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma unifE_smul (t : ℕ) (k : ℝ) (F : List V → ℝ) :
    unifE G d t (fun l => k * F l) = k * unifE G d t F := by
  unfold unifE vertE
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Averaging a bound over the starts. -/
lemma unifE_le_of_vertE_le (t : ℕ) {F : List V → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a, vertE G d a t F ≤ K) : unifE G d t F ≤ K := by
  unfold unifE
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn]; simp [hK]
  · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    calc (Fintype.card V : ℝ)⁻¹ * ∑ a, vertE G d a t F ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _a : V, K :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)
      _ = K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn'.ne', one_mul]

/-- A fixed start costs at most the factor `n` against the uniform start. -/
lemma vertE_le_card_mul_unifE (a : V) (t : ℕ) {F : List V → ℝ} (hF : ∀ l, 0 ≤ F l) :
    vertE G d a t F ≤ (Fintype.card V : ℝ) * unifE G d t F := by
  unfold unifE
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact Finset.single_le_sum (f := fun a => vertE G d a t F)
    (fun b _ => vertE_nonneg b t hF) (Finset.mem_univ a)

/-! ### NREV: reversal invariance of the uniform-start law `ρ_t` -/

omit [Fintype V] [DecidableEq V] in
lemma liveWt_reverse (l : List V) : liveWt d l.reverse = liveWt d l := by
  unfold liveWt; rw [List.length_reverse]

lemma reverse_mem_liveSet {a : V} {l : List V} (hl : l ∈ liveSet G a) :
    l.reverse ∈ liveSet G (l.headD a) := by
  have hl' := (mem_liveSet G).1 hl
  have hne := live_ne_nil hl'
  rw [mem_liveSet]
  refine ⟨?_, List.nodup_reverse.2 hl'.2.1, List.isChain_reverse.2 (hl'.2.2.imp fun _ _ h => h.symm)⟩
  rw [List.getLast?_reverse]
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  rfl

/-- **NREV** (walks.md line 391: "Each path has the same mass, and the measure is invariant under
reversal"; used at line 457: "its reversed version under `ρ_t`"). For every functional `F`,
`E_{ρ_t}[1_{t<T} F(P_t)] = E_{ρ_t}[1_{t<T} F(reversed P_t)]`. -/
theorem unifE_reverse (t : ℕ) (F : List V → ℝ) :
    unifE G d t F = unifE G d t (fun l => F l.reverse) := by
  unfold unifE vertE
  congr 1
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun x => ⟨x.2.headD x.1, x.2.reverse⟩)
    (fun x => ⟨x.2.headD x.1, x.2.reverse⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
    exact ⟨reverse_mem_liveSet hx.1, by rw [List.length_reverse]; exact hx.2⟩
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
    exact ⟨reverse_mem_liveSet hx.1, by rw [List.length_reverse]; exact hx.2⟩
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx
    have hl := (mem_liveSet G).1 hx.1
    obtain ⟨y, l', hyl⟩ := List.exists_cons_of_ne_nil (live_ne_nil hl)
    have hlast : x.2.getLast? = some x.1 := hl.1
    ext
    · simp only
      rw [List.headD_eq_head?_getD, List.head?_reverse, hlast]; rfl
    · simp
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx
    have hl := (mem_liveSet G).1 hx.1
    have hlast : x.2.getLast? = some x.1 := hl.1
    ext
    · simp only
      rw [List.headD_eq_head?_getD, List.head?_reverse, hlast]; rfl
    · simp
  · intro x _
    simp only [List.reverse_reverse, liveWt_reverse]

/-! ### NCHORD: the scale-one charge (walks.md line 445) -/

/-- **NCHORD** (walks.md line 445: "At scale one the sum over `i` of the weights in either
direction has a uniformly bounded exponential moment. Indeed the newly added weight at `X_j` is
bounded by the conditional probability that the very next step is a repeat. The expected remaining
sum of these probabilities is at most one after every live prefix, giving the exponential moment as
in the opening paragraph."). -/
theorem t2_chord (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, stopE G d a (fun l => Real.exp (c * chordSum G d l)) ≤ K := by
  refine ⟨1 / 2, 2, by norm_num, fun V _ _ G _ hdeg a => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hf : ∀ σ : List V, 0 ≤ ((backs G σ).card : ℝ) / d := fun σ => by positivity
  have hM : ∀ τ ∈ liveSet G a, ∑ l ∈ sufCls G a τ, liveWt d l * (((backs G l).card : ℝ) / d) ≤
      1 * liveWt d τ := by
    intro τ hτ
    rw [one_mul]
    refine le_trans (Finset.sum_le_sum fun l hl => ?_)
      (sum_disp_ext_le hd1 hdeg a τ ((mem_liveSet G).1 hτ))
    rw [← mul_div_assoc]
    exact disp_ge_backs hd1 hdeg ((mem_liveSet G).1 (mem_sufCls.1 hl).1)
  have h := om_list_root hd1 a _ hf hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  unfold chordSum
  norm_num at h ⊢
  exact h

/-! ### NHARDY: the dyadic Hardy inequality (walks.md lines 452–456) -/

/-- **NHARDY** (walks.md lines 452–456: "For any sequence `u_s` on dyadic scales,
`Σ_r (1/r)(Σ_{s≤r} u_s)² ≤ (1-2^{-1/2})^{-2} Σ_s u_s²/s`"), with `r = 2^j`, `s = 2^k`, truncated to
`j < N`, and the constant `12` in place of `(1-2^{-1/2})^{-2} ≈ 11.66`. -/
theorem dyadic_hardy (u : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, (∑ k ∈ range (j + 1), u k) ^ 2 / (2 : ℝ) ^ j ≤
      12 * ∑ k ∈ range N, u k ^ 2 / (2 : ℝ) ^ k := by
  -- pointwise Cauchy–Schwarz with weights `(3/4)^{j-k}`
  have hpt : ∀ j : ℕ, (∑ k ∈ range (j + 1), u k) ^ 2 ≤
      4 * ∑ k ∈ range (j + 1), u k ^ 2 / ((3 : ℝ) / 4) ^ (j - k) := by
    intro j
    have hg : ∀ k ∈ range (j + 1), (0 : ℝ) < ((3 : ℝ) / 4) ^ (j - k) := fun k _ => by positivity
    have h1 := sq_sum_div_le_sum_sq_div (range (j + 1)) u hg
    have hS0 : (0 : ℝ) < ∑ k ∈ range (j + 1), ((3 : ℝ) / 4) ^ (j - k) :=
      Finset.sum_pos (fun k hk => hg k hk) ⟨0, by simp⟩
    have hS : ∑ k ∈ range (j + 1), ((3 : ℝ) / 4) ^ (j - k) ≤ 4 := by
      have e := Finset.sum_range_reflect (fun m => ((3 : ℝ) / 4) ^ m) (j + 1)
      simp only [Nat.add_sub_cancel] at e
      rw [e, Finset.range_eq_Ico]
      have := geom_sum_Ico_le_of_lt_one (x := (3 : ℝ) / 4) (m := 0) (n := j + 1)
        (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
    rw [div_le_iff₀ hS0] at h1
    have h2 : 0 ≤ ∑ k ∈ range (j + 1), u k ^ 2 / ((3 : ℝ) / 4) ^ (j - k) :=
      Finset.sum_nonneg fun k hk => div_nonneg (sq_nonneg _) (hg k hk).le
    nlinarith
  calc ∑ j ∈ range N, (∑ k ∈ range (j + 1), u k) ^ 2 / (2 : ℝ) ^ j
      ≤ ∑ j ∈ range N,
          4 * (∑ k ∈ range (j + 1), u k ^ 2 / ((3 : ℝ) / 4) ^ (j - k)) / (2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hpt j) (by positivity)
    _ = 4 * ∑ j ∈ range N, ∑ k ∈ range (j + 1),
          u k ^ 2 / ((3 : ℝ) / 4) ^ (j - k) / (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc, Finset.sum_div]
    _ = 4 * ∑ k ∈ range N, ∑ j ∈ Ico k N,
          u k ^ 2 / ((3 : ℝ) / 4) ^ (j - k) / (2 : ℝ) ^ j := by
        congr 1
        exact Finset.sum_comm' fun j k => by
          simp only [Finset.mem_range, Finset.mem_Ico]; omega
    _ ≤ 4 * ∑ k ∈ range N, 3 * (u k ^ 2 / (2 : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
        rw [Finset.sum_Ico_eq_sum_range]
        have e : ∀ m : ℕ, u k ^ 2 / ((3 : ℝ) / 4) ^ (k + m - k) / (2 : ℝ) ^ (k + m) =
            u k ^ 2 / (2 : ℝ) ^ k * ((2 : ℝ) / 3) ^ m := by
          intro m
          rw [show k + m - k = m by omega, pow_add]
          have h23 : ((2 : ℝ) / 3) ^ m * ((3 : ℝ) / 4) ^ m * (2 : ℝ) ^ m = 1 := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have h3 : (0 : ℝ) < ((3 : ℝ) / 4) ^ m := by positivity
          have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          field_simp
          nlinarith [h23]
        rw [Finset.sum_congr rfl fun m _ => e m, ← Finset.mul_sum]
        have hg := geom_sum_Ico_le_of_lt_one (x := (2 : ℝ) / 3) (m := 0) (n := N - k)
          (by norm_num) (by norm_num)
        rw [← Finset.range_eq_Ico] at hg
        have h0 : 0 ≤ u k ^ 2 / (2 : ℝ) ^ k := by positivity
        norm_num at hg
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left hg h0
    _ = 12 * ∑ k ∈ range N, u k ^ 2 / (2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]; ring

end helpers

end Walks
end CritFPTAS
