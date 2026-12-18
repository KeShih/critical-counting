import CriticalCounting.Walks.Prop31.Geom.PathBound
import CriticalCounting.HardCore.Walk.Entropy

/-!
# Walks paper, Lemma 5.2, the hazard bound (eq:hazard), forward and reversed

Paper (§5, proof of Lemma 5.2):

> For later use let `r_i(w)` be the conditional probability of death or a repeated vertex within
> `w` steps from the prefix through `i`. Retain the incoming dart at every positive index. At the
> initial site one may allow every first step at cost `O_Δ(1)`. Except on mass `e^{-2L⁴}`,
>   `Σ_i r_i(w) ⪯ w`.                                                              (eq:hazard)
> Indeed in one residue class modulo `w`, survival through the completed windows times
> `exp(Σ r_i(w))` has expectation at most one, since `(1-p)e^p ≤ 1`. Charge the last incomplete
> window directly. Union over residues, lengths and integer windows up to `O_Δ(n)`, using the
> trivial bound for larger windows. The estimate holds also for the reversed word by symmetry of
> `d^{-|π|}` and summing over possible reverse starts. We can make the exceptional masses here
> and in Lemma 5.1 at most `e^{-c₀L⁴}` for any fixed `c₀` by increasing the polynomials.

## Objects

* `hz G d p w = r(p, w)`: for a state `p` (simple path, head first), the probability that the raw
  walk from `p` dies or repeats a vertex (of `p` or of itself) within `w` steps:
  `1 - Σ_{l ∈ ext w p} runW p l`. The incoming dart is retained (`p` has length `≥ 2` at positive
  indices); a loose start `[x]` allows every first step.
* `stAt q l i = l.drop (t - i)`: the state (prefix through `X_i`) at depth `i ≤ t = depth q l`.
* `hzSum G d q w l = Σ_{i ≤ t} r(stAt q l i, w)`: the forward hazard sum of the final word.
* `hzRevSum G d q w l = Σ_{j ≤ t} r((word q l).drop (t - j), w)`: the hazard sum of the reversed
  word `X_t, …, X_0`, each reversed prefix being a state of the raw walk started (loose) at `X_t`.

## Results

* `Zk_le` (the supermartingale): in one residue class, `E[1_{survive} exp(Σ_{completed} r)] ≤ 1`.
* `hazard_w`: for `w ≥ 1`, `β ≥ 0`: `Pr[Σ_i r_i(w) > w(β+1)] ≤ w n e^{-β}`.
* `hazard`: **(eq:hazard)**: for every `c₀ ≥ 0` and `L ≥ 2 + log(n+2)`, except on mass
  `e^{-c₀L⁴}`, `Σ_i r_i(w) ≤ (c₀+4) L⁴ w` simultaneously for all `w ≥ 1`.
* `hazard_rev_w`, `hazard_rev`: the same for the reversed word (mass `(d+1)/d · w n³ e^{-β}`,
  resp. `e^{-c₀L⁴}` with threshold `(c₀+7) L⁴ w`; in `HazardRev.lean`).

## Deviations

* Unions are over residues `ρ < w`, numbers `k < n` of completed windows, and `w ≤ n`; for
  `w > n` the bound is trivial (`Σ_i r_i ≤ t + 1 ≤ n`).
* Reversal: the reversed word's prefix probabilities are those of the raw walk started loose at
  `X_t`; its stopped mass is compared with the forward walk by `runW ≤ d^{-t} ≤ (d+1)/d · runW_rev`
  and summed over the possible reverse starts and lengths (`n²` factor).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Geom

open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Window failure probabilities -/

variable (G d) in
/-- `r(p, w)`: probability that the raw walk from the state `p` dies or repeats within `w` steps. -/
def hz (p : List V) (w : ℕ) : ℝ := 1 - ∑ l ∈ ext G w p, runW d p l

/-- The raw mass of the `t`-step simple extensions is at most one. -/
lemma mass_ext_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {p : List V}
    (hp : p ∈ SP G) (t : ℕ) : ∑ l ∈ ext G t p, runW d p l ≤ 1 := by
  have h := rawMass_le_runProb (d := d) hd hdeg hp t (fun _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial)
  have h1 : runProb G d p (fun _ => True) = 1 := by
    rw [runProb_eq_runExp]; simpa using runExp_const (d := d) hp 1
  rw [h1, rawMass] at h
  simpa using h

lemma hz_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {p : List V} (hp : p ∈ SP G)
    (w : ℕ) : 0 ≤ hz G d p w :=
  sub_nonneg.2 (mass_ext_le_one hd hdeg hp w)

lemma hz_le_one (hd : 1 ≤ d) (p : List V) (w : ℕ) : hz G d p w ≤ 1 :=
  sub_le_self _ (sum_nonneg fun l _ => runW_nonneg hd p l)

/-! ### States along a word -/

/-- The state at depth `i` of the walk from `q` whose current state is `l`. -/
def stAt (q l : List V) (i : ℕ) : List V := l.drop (depth q l - i)

lemma stAt_mem_ext {q l : List V} {t i : ℕ} (hl : l ∈ ext G t q) (hi : i ≤ t) :
    stAt q l i ∈ ext G i q := by
  have h : l ∈ ext G (i + (t - i)) q := by rw [show i + (t - i) = t by omega]; exact hl
  rw [ext_add, mem_biUnion] at h
  obtain ⟨l₁, hl₁, hll₁⟩ := h
  unfold stAt
  rw [depth_of_mem_ext hl, drop_of_mem_ext hll₁]
  exact hl₁

variable (G d) in
/-- The forward hazard sum `Σ_{i ≤ t} r_i(w)` of the state `l` (final word) of the walk from `q`. -/
def hzSum (q : List V) (w : ℕ) (l : List V) : ℝ :=
  ∑ i ∈ range (depth q l + 1), hz G d (stAt q l i) w

variable (G d) in
/-- The hazard sum of the reversed word: `Σ_{j ≤ t} r((word q l).drop (t - j), w)`. -/
def hzRevSum (q : List V) (w : ℕ) (l : List V) : ℝ :=
  ∑ j ∈ range (depth q l + 1), hz G d ((word q l).drop (depth q l - j)) w

/-! ### The supermartingale in one residue class -/

lemma exp_mul_one_sub_le (h : ℝ) : exp h * (1 - h) ≤ 1 := by
  have h1 := add_one_le_exp (-h)
  have h2 : exp h * exp (-h) = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos h]

/-- **The supermartingale.** In the residue class `ρ` modulo `w`, survival to depth `ρ + k w`
times `exp` of the window probabilities of the `k` completed windows has expectation `≤ 1`. -/
theorem Zk_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    (ρ w : ℕ) (k : ℕ) :
    ∑ l ∈ ext G (ρ + k * w) q, runW d q l *
      exp (∑ j ∈ range k, hz G d (l.drop ((k - j) * w)) w) ≤ 1 := by
  induction k with
  | zero => simpa using mass_ext_le_one hd hdeg hq ρ
  | succ k ih =>
    rw [show ρ + (k + 1) * w = (ρ + k * w) + w by ring, ext_add,
      sum_biUnion (ext_pairwiseDisjoint w _)]
    refine le_trans (sum_le_sum fun l₁ hl₁ => ?_) ih
    have hl₁SP := mem_SP_of_mem_ext hq hl₁
    have hterm : ∀ l ∈ ext G w l₁, runW d q l *
        exp (∑ j ∈ range (k + 1), hz G d (l.drop ((k + 1 - j) * w)) w) =
        runW d q l₁ * exp (∑ j ∈ range k, hz G d (l₁.drop ((k - j) * w)) w) *
          exp (hz G d l₁ w) * runW d l₁ l := by
      intro l hl
      have hdrop : l.drop w = l₁ := drop_of_mem_ext hl
      rw [runW_trans hl₁ hl, sum_range_succ, exp_add]
      have hsum : ∑ j ∈ range k, hz G d (l.drop ((k + 1 - j) * w)) w =
          ∑ j ∈ range k, hz G d (l₁.drop ((k - j) * w)) w := by
        refine sum_congr rfl fun j hj => ?_
        have hjk := mem_range.1 hj
        rw [show (k + 1 - j) * w = w + (k - j) * w by
          rw [show k + 1 - j = (k - j) + 1 by omega]; ring, ← List.drop_drop, hdrop]
      rw [hsum, show (k + 1 - k) * w = w by simp, hdrop]
      ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have hmass : ∑ l ∈ ext G w l₁, runW d l₁ l = 1 - hz G d l₁ w := by unfold hz; ring
    rw [hmass, mul_assoc]
    have h1 := exp_mul_one_sub_le (hz G d l₁ w)
    have h0 : 0 ≤ runW d q l₁ * exp (∑ j ∈ range k, hz G d (l₁.drop ((k - j) * w)) w) :=
      mul_nonneg (runW_nonneg hd q l₁) (exp_pos _).le
    calc runW d q l₁ * exp (∑ j ∈ range k, hz G d (l₁.drop ((k - j) * w)) w) *
          (exp (hz G d l₁ w) * (1 - hz G d l₁ w))
        ≤ runW d q l₁ * exp (∑ j ∈ range k, hz G d (l₁.drop ((k - j) * w)) w) * 1 :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := mul_one _

/-- The event `E_{ρ,k}`: depth `≥ ρ + k w` and the first `k` windows of class `ρ` carry total
failure probability `> β`. -/
theorem classEvent_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq : q ∈ SP G) (ρ w k : ℕ) (β : ℝ) :
    runProb G d q (fun l => ρ + k * w ≤ depth q l ∧
      β < ∑ j ∈ range k, hz G d (stAt q l (ρ + j * w)) w) ≤ exp (-β) := by
  set a := ρ + k * w with ha_def
  have hidx : ∀ j < k, ∀ D : ℕ, a ≤ D → D - a + (k - j) * w = D - (ρ + j * w) := by
    intro j hj D hD
    have h1 : j * w ≤ k * w := Nat.mul_le_mul_right _ hj.le
    have h2 : (k - j) * w = k * w - j * w := Nat.sub_mul _ _ _
    omega
  let Q : List V → Prop := fun l₁ => β < ∑ j ∈ range k, hz G d (l₁.drop ((k - j) * w)) w
  have hmono := runProb_mono hd hdeg hq
    (A := fun l => a ≤ depth q l ∧ β < ∑ j ∈ range k, hz G d (stAt q l (ρ + j * w)) w)
    (B := fun l => a ≤ depth q l ∧ Q (l.drop (depth q l - a))) (fun t l hl ⟨ha, hs⟩ => by
      refine ⟨ha, ?_⟩
      show β < ∑ j ∈ range k, hz G d ((l.drop (depth q l - a)).drop ((k - j) * w)) w
      convert hs using 2 with j hj
      have hjk := mem_range.1 hj
      unfold stAt
      rw [List.drop_drop, hidx j hjk _ ha])
  refine hmono.trans ?_
  rw [runProb_prefix hq a Q, rawMass]
  calc ∑ l ∈ ext G a q, (if Q l then runW d q l else 0)
      ≤ ∑ l ∈ ext G a q, exp (-β) *
          (runW d q l * exp (∑ j ∈ range k, hz G d (l.drop ((k - j) * w)) w)) := by
        refine sum_le_sum fun l _ => ?_
        have hw := runW_nonneg hd q l
        split_ifs with hQ
        · rw [← mul_assoc, mul_comm (exp (-β)), mul_assoc, ← exp_add]
          refine le_mul_of_one_le_right hw (one_le_exp ?_)
          have : β < _ := hQ
          linarith
        · positivity
    _ = exp (-β) * ∑ l ∈ ext G a q, runW d q l *
          exp (∑ j ∈ range k, hz G d (l.drop ((k - j) * w)) w) := by rw [mul_sum]
    _ ≤ exp (-β) * 1 := mul_le_mul_of_nonneg_left (Zk_le hd hdeg hq ρ w k) (exp_pos _).le
    _ = exp (-β) := mul_one _

/-! ### The hazard bound for one window length -/

lemma hzSum_split (hd : 1 ≤ d) {q l : List V} {w : ℕ} (hw : 1 ≤ w) :
    hzSum G d q w l ≤ ∑ ρ ∈ range w, ∑ j ∈ range (Entropy.nWin w (depth q l) ρ),
      hz G d (stAt q l (ρ + j * w)) w + w := by
  set t := depth q l
  unfold hzSum
  rw [← Entropy.sum_windows_eq hw t (fun i => hz G d (stAt q l i) w)]
  have hsplit : range (t + 1) = range (t + 1 - w) ∪ Ico (t + 1 - w) (t + 1) := by
    rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  rw [hsplit, sum_union (by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _)]
  refine add_le_add le_rfl ?_
  calc ∑ i ∈ Ico (t + 1 - w) (t + 1), hz G d (stAt q l i) w
      ≤ ∑ _i ∈ Ico (t + 1 - w) (t + 1), (1 : ℝ) := sum_le_sum fun i _ => hz_le_one hd _ _
    _ = ((t + 1) - (t + 1 - w) : ℕ) := by simp
    _ ≤ w := by exact_mod_cast (show (t + 1) - (t + 1 - w) ≤ w by omega)

/-- **(eq:hazard) for one window length**: `Pr[Σ_i r_i(w) > w(β+1)] ≤ w n e^{-β}`. -/
theorem hazard_w (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {w : ℕ} (hw : 1 ≤ w) {β : ℝ} (hβ : 0 ≤ β) :
    runProb G d q (fun l => (w : ℝ) * (β + 1) < hzSum G d q w l) ≤
      w * Fintype.card V * exp (-β) := by
  have hcover := runProb_finset_union hd hdeg hq (range w ×ˢ range (Fintype.card V))
    (fun ρk l => ρk.1 + ρk.2 * w ≤ depth q l ∧
      β < ∑ j ∈ range ρk.2, hz G d (stAt q l (ρk.1 + j * w)) w)
    (fun l => (w : ℝ) * (β + 1) < hzSum G d q w l) ?_
  · refine hcover.trans ?_
    calc ∑ ρk ∈ range w ×ˢ range (Fintype.card V), runProb G d q (fun l =>
            ρk.1 + ρk.2 * w ≤ depth q l ∧
              β < ∑ j ∈ range ρk.2, hz G d (stAt q l (ρk.1 + j * w)) w)
        ≤ ∑ _ρk ∈ range w ×ˢ range (Fintype.card V), exp (-β) :=
          sum_le_sum fun ρk _ => classEvent_le hd hdeg hq ρk.1 w ρk.2 β
      _ = w * Fintype.card V * exp (-β) := by
          rw [sum_const, card_product, card_range, card_range, nsmul_eq_mul]; push_cast; ring
  · intro t l hl hbig
    have ht := depth_of_mem_ext hl
    have hlSP := mem_SP_of_mem_ext hq hl
    have htn : t < Fintype.card V := by
      have h1 := length_of_mem_ext hl
      have h2 := (mem_SP.1 hlSP).2.1.length_le_card
      have h3 := List.length_pos_of_ne_nil (ne_nil_of_mem_SP hq)
      omega
    have hsp := hzSum_split (G := G) hd (q := q) (l := l) hw
    have hcl : (w : ℝ) * β < ∑ ρ ∈ range w, ∑ j ∈ range (Entropy.nWin w (depth q l) ρ),
        hz G d (stAt q l (ρ + j * w)) w := by nlinarith
    have hcl' : ∑ _ρ ∈ range w, β < ∑ ρ ∈ range w, ∑ j ∈ range (Entropy.nWin w (depth q l) ρ),
        hz G d (stAt q l (ρ + j * w)) w := by
      rw [sum_const, card_range, nsmul_eq_mul]; exact hcl
    obtain ⟨ρ, hρ, hρβ⟩ := exists_lt_of_sum_lt hcl'
    set k := Entropy.nWin w t ρ with hk
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [ht, ← hk, this] at hρβ
      simp at hρβ; linarith
    have hkd : ρ + k * w ≤ t := by
      have := (Entropy.mem_class_iff hw (T := t) (r := ρ) (i := k - 1)).1 (by omega)
      have e : (k - 1) * w + w = k * w := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
      omega
    have hkn : k < Fintype.card V := by
      have : k ≤ k * w := Nat.le_mul_of_pos_right k hw
      omega
    refine ⟨(ρ, k), mem_product.2 ⟨hρ, mem_range.2 hkn⟩, ?_, ?_⟩
    · show ρ + k * w ≤ depth q l; rw [ht]; exact hkd
    · show β < ∑ j ∈ range k, hz G d (stAt q l (ρ + j * w)) w
      rw [ht] at hρβ; exact hρβ

/-! ### All window lengths at once -/

lemma depth_lt_card {q l : List V} (hq : q ∈ SP G) {t : ℕ} (hl : l ∈ ext G t q) :
    depth q l < Fintype.card V := by
  have h1 := length_of_mem_ext hl
  have h2 := (mem_SP.1 (mem_SP_of_mem_ext hq hl)).2.1.length_le_card
  have h3 := List.length_pos_of_ne_nil (ne_nil_of_mem_SP hq)
  rw [depth_of_mem_ext hl]
  omega

/-- The trivial bound: `Σ_{i ≤ t} r_i(w) ≤ t + 1 ≤ n`. -/
lemma hzSum_le_card (hd : 1 ≤ d) {q l : List V} (hq : q ∈ SP G) {t : ℕ} (hl : l ∈ ext G t q)
    (w : ℕ) : hzSum G d q w l ≤ Fintype.card V := by
  unfold hzSum
  calc ∑ i ∈ range (depth q l + 1), hz G d (stAt q l i) w
      ≤ ∑ _i ∈ range (depth q l + 1), (1 : ℝ) := sum_le_sum fun i _ => hz_le_one hd _ _
    _ = ((depth q l + 1 : ℕ) : ℝ) := by simp
    _ ≤ Fintype.card V := by exact_mod_cast (depth_lt_card hq hl)

/-- `n^k e^{-kL} ≤ 1` for `L ≥ 2 + log(n+2)`. -/
lemma pow_mul_exp_le {L : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (k : ℕ) :
    (Fintype.card V : ℝ) ^ k * exp (-(k * L)) ≤ 1 := by
  have hn := card_le_exp_L hL
  have hk : (Fintype.card V : ℝ) ^ k ≤ exp (k * L) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn k
  calc (Fintype.card V : ℝ) ^ k * exp (-(k * L)) ≤ exp (k * L) * exp (-(k * L)) :=
        mul_le_mul_of_nonneg_right hk (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

/-- The threshold envelope: for `L ≥ 2`, `w(c₀L⁴ + aL + 1) ≤ (c₀ + a + 1) L⁴ w`. -/
lemma thr_le {L c₀ a : ℝ} (hL : 2 ≤ L) (ha : 0 ≤ a) (w : ℕ) :
    (w : ℝ) * (c₀ * L ^ 4 + a * L + 1) ≤ (c₀ + a + 1) * L ^ 4 * w := by
  have hL4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : (1 : ℝ) ≤ L ^ 4 := le_trans (by linarith) hL4
  have : c₀ * L ^ 4 + a * L + 1 ≤ (c₀ + a + 1) * L ^ 4 := by nlinarith
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  nlinarith

/-- **(eq:hazard)**: for every `c₀ ≥ 0` and `L ≥ 2 + log(n+2)`, from every simple start, except on
mass `e^{-c₀L⁴}`: `Σ_i r_i(w) ≤ (c₀ + 4) L⁴ w` for all `w ≥ 1` simultaneously. -/
theorem hazard (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq : q ∈ SP G)
    {L c₀ : ℝ} (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀) :
    runProb G d q (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 4) * L ^ 4 * w < hzSum G d q w l) ≤
      exp (-(c₀ * L ^ 4)) := by
  have hL2 := two_le_L hL
  set n := Fintype.card V
  set β := c₀ * L ^ 4 + 3 * L with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hcover := runProb_finset_union hd hdeg hq (Ico 1 n)
    (fun w l => (w : ℝ) * (β + 1) < hzSum G d q w l)
    (fun l => ∃ w : ℕ, 1 ≤ w ∧ (c₀ + 4) * L ^ 4 * w < hzSum G d q w l) ?_
  · refine hcover.trans ?_
    calc ∑ w ∈ Ico 1 n, runProb G d q (fun l => (w : ℝ) * (β + 1) < hzSum G d q w l)
        ≤ ∑ w ∈ Ico 1 n, (w : ℝ) * n * exp (-β) :=
          sum_le_sum fun w hw => hazard_w hd hdeg hq (mem_Ico.1 hw).1 hβ0
      _ ≤ ∑ _w ∈ Ico 1 n, (n : ℝ) * n * exp (-β) := by
          refine sum_le_sum fun w hw => ?_
          have : (w : ℝ) ≤ n := by exact_mod_cast (mem_Ico.1 hw).2.le
          gcongr
      _ ≤ (n : ℝ) * ((n : ℝ) * n * exp (-β)) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (show (Ico 1 n).card ≤ n by simp)
      _ = exp (-(c₀ * L ^ 4)) * ((n : ℝ) ^ 3 * exp (-((3 : ℕ) * L))) := by
          rw [hβ, neg_add, exp_add]; push_cast; ring
      _ ≤ exp (-(c₀ * L ^ 4)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          exact pow_mul_exp_le hL 3
      _ = _ := mul_one _
  · intro t l hl ⟨w, hw, hbig⟩
    have hle := hzSum_le_card hd hq hl w
    have hL4 : (1 : ℝ) ≤ (c₀ + 4) * L ^ 4 := by
      have : (16 : ℝ) ≤ L ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
      nlinarith
    have hwn : w < n := by
      have : (w : ℝ) < n := by
        have hw' : (w : ℝ) ≤ (c₀ + 4) * L ^ 4 * w :=
          le_mul_of_one_le_left (Nat.cast_nonneg w) hL4
        linarith
      exact_mod_cast this
    refine ⟨w, mem_Ico.2 ⟨hw, hwn⟩, ?_⟩
    have h1 := thr_le (c₀ := c₀) hL2 (by norm_num : (0 : ℝ) ≤ 3) w
    rw [show c₀ + 3 + 1 = c₀ + 4 by ring] at h1
    show (w : ℝ) * (β + 1) < hzSum G d q w l
    rw [hβ]
    exact lt_of_le_of_lt h1 hbig

end CriticalCounting.Walks.Prop31.Geom
