import CriticalCounting.Walks.Prop31.Transport.Hilb
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Transport/Seq: pathwise (deterministic) lemmas for Lemma 7.1

Lane L4 of the Prop 3.1 campaign (paper `critical-counting-walks.tex`, §7, proof of Lemma 7.1):

> `J(X) ≤ C₀ γ² log²(H+2)(‖X₀‖² + 𝒱(X))`. Pad to a power of two. Express `X_j` as `X_0` plus the
> increments over the left halves whose right halves contain `j`. …
> On each interval `[s,t]` of a partition let `W_j = ∏_{s≤i<j} K̄_i` and set `R_j = W_j Z_s` …
> Also `𝒱(R) ≲ 𝒱(Z) + D_*`. Indeed the step function of interval starts has variation at most
> `𝒱(Z)`. The deviations from it are coordinatewise monotone in magnitude within intervals and
> reset to zero, giving variation at most `4 D_*`.

Everything here concerns one fixed path: sequences `x : ℕ → (ι → ℂ)` and diagonal factors
`κ : ℕ → ι → ℝ` with `0 ≤ κ ≤ 1`.

* `cross_sum_le`, `cross_sum_le'`: along a monotone sequence of indices, each index is the left
  (right) end of at most one strict increase.
* `dyadic_sq_le`: `D(x_j)² ≤ (K+1)(D(x_0)² + ∑_{k<K} D(x_{p_k j} − x_{p_{k+1} j})²)`, `p_k j = ⌊j/2^k⌋2^k`.
* partitions: `ix π n j` (index of the interval containing `j`), `st π n j = π (ix π n j)`.
* `Wq κ a j = ∏_{a≤i<j} κ_i`; `qf_telescope`: `∑_{a≤j<b} (1−κ_j²) W_{a,j}² = 1 − W_{a,b}²`.
* `dev_var`: the deviation `Y_j = (W_{s(j),j} − 1) x_{s(j)}` has
  `∑_l ‖Y_{τ(l+1)} − Y_{τ l}‖² ≤ 5 ∑_l q_{1−W^{(l)}²}(x_{π l})` (paper: `4 D_*`; deviation D1).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Transport

/-! ### Cross sums along monotone sequences -/

lemma cross_sum_le {a : ℕ → ℕ} (ha : Monotone a) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (N : ℕ) :
    ∑ l ∈ range N, (if a l < a (l + 1) then f (a l) else 0) ≤ ∑ k ∈ range (a N), f k := by
  induction N with
  | zero => simp only [range_zero, sum_empty]; exact sum_nonneg fun k _ => hf k
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have : ∑ k ∈ range (a N), f k + f (a N) ≤ ∑ k ∈ range (a (N + 1)), f k := by
        rw [← sum_range_succ]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          (fun k _ _ => hf k)
      linarith
    · rw [add_zero]
      exact ih.trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (ha (Nat.le_succ N)))
        (fun k _ _ => hf k))

lemma cross_sum_le' {a : ℕ → ℕ} (ha : Monotone a) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (N : ℕ) :
    ∑ l ∈ range N, (if a l < a (l + 1) then f (a (l + 1)) else 0) ≤
      ∑ k ∈ range (a N + 1), f k := by
  induction N with
  | zero => simp only [range_zero, sum_empty]; exact sum_nonneg fun k _ => hf k
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have : ∑ k ∈ range (a N + 1), f k + f (a (N + 1)) ≤ ∑ k ∈ range (a (N + 1) + 1), f k := by
        rw [add_comm, ← sum_insert (show a (N + 1) ∉ range (a N + 1) by rw [mem_range]; omega)]
        exact sum_le_sum_of_subset_of_nonneg (by
          intro k hk; simp only [mem_insert, mem_range] at hk ⊢; omega) (fun k _ _ => hf k)
      linarith
    · rw [add_zero]
      exact ih.trans (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (by have := ha (show N ≤ N + 1 by omega); omega))
        (fun k _ _ => hf k))

/-! ### Dyadic decomposition -/

variable {ι : Type*} [Fintype ι]

lemma sem_sum_le {E : Type*} [AddCommGroup E] [Module ℂ E] (D : Seminorm ℂ E) (u : ℕ → E)
    (K : ℕ) : D (∑ k ∈ range K, u k) ≤ ∑ k ∈ range K, D (u k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (map_add_le_add D _ _).trans (by linarith)

lemma dyadic_tel (x : ℕ → ι → ℂ) (K j : ℕ) (hj : j < 2 ^ K) :
    x j = x 0 + ∑ k ∈ range K, (x (j / 2 ^ k * 2 ^ k) - x (j / 2 ^ (k + 1) * 2 ^ (k + 1))) := by
  rw [sum_range_sub' (fun k => x (j / 2 ^ k * 2 ^ k))]
  simp [Nat.div_eq_of_lt hj]

lemma dyadic_sq_le (D : Seminorm ℂ (ι → ℂ)) (x : ℕ → ι → ℂ) (K j : ℕ) (hj : j < 2 ^ K) :
    D (x j) ^ 2 ≤ (K + 1) * (D (x 0) ^ 2 +
      ∑ k ∈ range K, D (x (j / 2 ^ k * 2 ^ k) - x (j / 2 ^ (k + 1) * 2 ^ (k + 1))) ^ 2) := by
  set a : ℕ → ℝ := fun k => D (x (j / 2 ^ k * 2 ^ k) - x (j / 2 ^ (k + 1) * 2 ^ (k + 1)))
  have h1 : D (x j) ≤ D (x 0) + ∑ k ∈ range K, a k := by
    rw [dyadic_tel x K j hj]
    have := sem_sum_le D (fun k => x (j / 2 ^ k * 2 ^ k) - x (j / 2 ^ (k + 1) * 2 ^ (k + 1))) K
    exact (map_add_le_add D _ _).trans (by linarith)
  have h2 : (D (x 0) + ∑ k ∈ range K, a k) ^ 2 ≤ (K + 1) * (D (x 0) ^ 2 + ∑ k ∈ range K, a k ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := range (K + 1))
      (f := fun i => if i = 0 then D (x 0) else a (i - 1))
    rw [sum_range_succ', sum_range_succ'] at this
    simp only [card_range, Nat.cast_add, Nat.cast_one, if_true, Nat.add_sub_cancel,
      Nat.succ_ne_zero, if_false] at this
    linarith
  have h0 : 0 ≤ D (x j) := apply_nonneg _ _
  calc D (x j) ^ 2 ≤ (D (x 0) + ∑ k ∈ range K, a k) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

/-- The scale-`k` increment `x_{p_k j} − x_{p_{k+1} j}` vanishes unless `⌊j/2^k⌋` is odd. -/
lemma dyadic_cell (j k : ℕ) :
    j / 2 ^ (k + 1) * 2 ^ (k + 1) = (j / 2 ^ k - (j / 2 ^ k) % 2) * 2 ^ k := by
  have h1 : j / 2 ^ (k + 1) = j / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h1, pow_succ', ← mul_assoc]
  congr 1
  generalize j / 2 ^ k = m
  omega

/-! ### Partitions -/

/-- Index of the partition interval containing time `j`. -/
def ix (π : ℕ → ℕ) (n j : ℕ) : ℕ := Nat.findGreatest (fun l => π l ≤ j) n

/-- Start of the partition interval containing time `j`. -/
def st (π : ℕ → ℕ) (n j : ℕ) : ℕ := π (ix π n j)

section part
variable {π : ℕ → ℕ} {n : ℕ} (hmono : Monotone π) (h0 : π 0 = 0) (hn : π n = n)
include hmono h0 hn

lemma ix_le (j : ℕ) : ix π n j ≤ n := Nat.findGreatest_le n

lemma st_le (j : ℕ) : st π n j ≤ j := by
  unfold st ix
  exact Nat.findGreatest_spec (P := fun l => π l ≤ j) (m := 0) (Nat.zero_le n) (by simp [h0])

lemma lt_next (j : ℕ) (hj : ix π n j < n) : j < π (ix π n j + 1) := by
  by_contra hc; push Not at hc
  have := Nat.le_findGreatest (P := fun l => π l ≤ j) (show ix π n j + 1 ≤ n by omega) hc
  unfold ix at this; omega

lemma ix_mono : Monotone (ix π n) := fun j j' hjj' =>
  Nat.findGreatest_mono (fun l hl => le_trans hl hjj') le_rfl

lemma st_mono : Monotone (st π n) := fun j j' hjj' => hmono (ix_mono hmono h0 hn hjj')

lemma ix_of_ge {j : ℕ} (hj : n ≤ j) : ix π n j = n :=
  le_antisymm (ix_le hmono h0 hn j) (Nat.le_findGreatest le_rfl (by rw [hn]; exact hj))

lemma ix_of_mem {l j : ℕ} (hl : l < n) (h1 : π l ≤ j) (h2 : j < π (l + 1)) : ix π n j = l := by
  have ha : l ≤ ix π n j := Nat.le_findGreatest hl.le h1
  have hb : ix π n j < l + 1 := by
    by_contra hc; push Not at hc
    have := hmono hc
    have := st_le hmono h0 hn j
    unfold st at this; omega
  omega

lemma st_zero : st π n 0 = 0 := by have := st_le hmono h0 hn 0; omega

lemma st_n : st π n n = n := by unfold st; rw [ix_of_ge hmono h0 hn le_rfl, hn]

lemma ix_eq_n_imp {j : ℕ} (hjn : j ≤ n) (h : ix π n j = n) : j = n := by
  have := st_le hmono h0 hn j; unfold st at this; rw [h, hn] at this; omega

end part

/-! ### Products of diagonal factors -/

/-- `W_{a,j} = ∏_{a ≤ i < j} κ_i` (pointwise). -/
def Wq (κ : ℕ → ι → ℝ) (a j : ℕ) : ι → ℝ := fun x => ∏ i ∈ Ico a j, κ i x

lemma Wq_self (κ : ℕ → ι → ℝ) (a : ℕ) : Wq κ a a = 1 := by ext x; simp [Wq]

lemma Wq_succ (κ : ℕ → ι → ℝ) {a j : ℕ} (h : a ≤ j) (x : ι) :
    Wq κ a (j + 1) x = Wq κ a j x * κ j x := by
  simp only [Wq]; rw [prod_Ico_succ_top h]

lemma Wq_split (κ : ℕ → ι → ℝ) {a j j' : ℕ} (h1 : a ≤ j) (h2 : j ≤ j') (x : ι) :
    Wq κ a j' x = Wq κ a j x * Wq κ j j' x := by
  simp only [Wq]; rw [prod_Ico_consecutive _ h1 h2]

variable {κ : ℕ → ι → ℝ}

lemma Wq_nonneg {a j : ℕ} (hκ : ∀ i, a ≤ i → i < j → ∀ x, 0 ≤ κ i x) (x : ι) :
    0 ≤ Wq κ a j x :=
  prod_nonneg fun i hi => by rw [mem_Ico] at hi; exact hκ i hi.1 hi.2 x

lemma Wq_le_one {a j : ℕ} (hκ : ∀ i, a ≤ i → i < j → ∀ x, 0 ≤ κ i x ∧ κ i x ≤ 1) (x : ι) :
    Wq κ a j x ≤ 1 :=
  prod_le_one₀ (fun i hi => by rw [mem_Ico] at hi; exact (hκ i hi.1 hi.2 x).1)
    fun i hi => by rw [mem_Ico] at hi; exact (hκ i hi.1 hi.2 x).2

lemma Wq_anti {a j j' : ℕ} (h1 : a ≤ j) (h2 : j ≤ j')
    (hκ : ∀ i, a ≤ i → i < j' → ∀ x, 0 ≤ κ i x ∧ κ i x ≤ 1) (x : ι) :
    Wq κ a j' x ≤ Wq κ a j x := by
  rw [Wq_split κ h1 h2]
  have := Wq_nonneg (κ := κ) (a := a) (j := j) (fun i hi hi' x => (hκ i hi (by omega) x).1) x
  have := Wq_le_one (κ := κ) (a := j) (j := j') (fun i hi hi' x => hκ i (by omega) hi' x) x
  nlinarith

/-- Telescoping of the squared products: `∑_{a≤j<b} (1 − κ_j²) W_{a,j}² = 1 − W_{a,b}²`. -/
lemma sq_telescope (κ : ℕ → ι → ℝ) {a b : ℕ} (hab : a ≤ b) (x : ι) :
    ∑ j ∈ Ico a b, (1 - κ j x ^ 2) * Wq κ a j x ^ 2 = 1 - Wq κ a b x ^ 2 := by
  induction b, hab using Nat.le_induction with
  | base => simp [Wq]
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih, Wq_succ κ hab]; ring

lemma qf_telescope (w : ι → ℝ) (κ : ℕ → ι → ℝ) {a b : ℕ} (hab : a ≤ b) (u : ι → ℂ) :
    ∑ j ∈ Ico a b, qf w (fun x => (1 - κ j x ^ 2) * Wq κ a j x ^ 2) u =
      qf w (fun x => 1 - Wq κ a b x ^ 2) u := by
  rw [← qf_sum]
  congr 1; ext x; simp only [Finset.sum_apply]; exact sq_telescope κ hab x

/-! ### Variation of the deviations -/

section dev
variable {w : ι → ℝ} {π : ℕ → ℕ} {n : ℕ} (x : ℕ → ι → ℂ)

/-- The deviation `Y_j = (W_{s(j), j} − 1) x_{s(j)}`. -/
def Yq (κ : ℕ → ι → ℝ) (π : ℕ → ℕ) (n : ℕ) (x : ℕ → ι → ℂ) (j : ℕ) : ι → ℂ :=
  dg (Wq κ (st π n j) j - 1) (x (st π n j))

/-- The interval losses `μ_l = q_{1 − W^{(l)}²}(x_{π l})`. -/
def muq (w : ι → ℝ) (κ : ℕ → ι → ℝ) (π : ℕ → ℕ) (x : ℕ → ι → ℂ) (l : ℕ) : ℝ :=
  qf w (fun y => 1 - Wq κ (π l) (π (l + 1)) y ^ 2) (x (π l))

variable (hw : ∀ y, 0 ≤ w y) (hmono : Monotone π) (h0 : π 0 = 0) (hn : π n = n)
  (hκ : ∀ i, i < n → ∀ y, 0 ≤ κ i y ∧ κ i y ≤ 1)
include hw hmono h0 hn hκ

lemma muq_nonneg (l : ℕ) (hl : l < n) : 0 ≤ muq w κ π x l := by
  refine qf_nonneg hw (fun y => ?_) _
  have hle : π (l + 1) ≤ n := by rw [← hn]; exact hmono (by omega)
  have h1 := Wq_nonneg (κ := κ) (a := π l) (j := π (l + 1))
    (fun i _ hi y => (hκ i (by omega) y).1) y
  have h2 := Wq_le_one (κ := κ) (a := π l) (j := π (l + 1))
    (fun i _ hi y => hκ i (by omega) y) y
  nlinarith

/-- `μ'_k = μ_k` for `k < n`, `0` otherwise. -/
def muq' (w : ι → ℝ) (κ : ℕ → ι → ℝ) (π : ℕ → ℕ) (n : ℕ) (x : ℕ → ι → ℂ) (k : ℕ) : ℝ :=
  if k < n then muq w κ π x k else 0

lemma muq'_nonneg (k : ℕ) : 0 ≤ muq' w κ π n x k := by
  unfold muq'; split_ifs with h
  · exact muq_nonneg x hw hmono h0 hn hκ k h
  · exact le_rfl

lemma Yq_bound {j : ℕ} (hj : j ≤ n) : nsq w (Yq κ π n x j) ≤ muq' w κ π n x (ix π n j) := by
  unfold Yq muq' muq st
  split_ifs with hl
  · set l := ix π n j
    have hs : π l ≤ j := st_le hmono h0 hn j
    have hnext : j < π (l + 1) := lt_next hmono h0 hn j hl
    have hle : π (l + 1) ≤ n := by rw [← hn]; exact hmono (by omega)
    rw [nsq_dg]
    refine qf_mono hw (fun y => ?_) _
    have hW1 := Wq_nonneg (κ := κ) (a := π l) (j := π (l + 1))
      (fun i _ hi y => (hκ i (by omega) y).1) y
    have hW2 := Wq_anti (κ := κ) hs hnext.le (fun i _ hi y => hκ i (by omega) y) y
    have hW3 := Wq_le_one (κ := κ) (a := π l) (j := j) (fun i _ hi y => hκ i (by omega) y) y
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    nlinarith
  · have hjn : j = n := ix_eq_n_imp hmono h0 hn hj (le_antisymm (ix_le hmono h0 hn j) (by omega))
    have : ix π n j = n := le_antisymm (ix_le hmono h0 hn j) (by omega)
    rw [this, hn, hjn, Wq_self, sub_self]
    simp [nsq, dg]

lemma Yq_same {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ n) (hix : ix π n j = ix π n j') :
    nsq w (Yq κ π n x j' - Yq κ π n x j) ≤ nsq w (Yq κ π n x j') - nsq w (Yq κ π n x j) := by
  have hst : st π n j = st π n j' := by unfold st; rw [hix]
  unfold Yq; rw [← hst]
  set s := st π n j
  have hs : s ≤ j := st_le hmono h0 hn j
  rw [← dg_sub_left, nsq_dg, nsq_dg, nsq_dg, ← qf_sub]
  refine qf_mono hw (fun y => ?_) _
  have hW1 := Wq_nonneg (κ := κ) (a := s) (j := j') (fun i _ hi y => (hκ i (by omega) y).1) y
  have hW2 := Wq_anti (κ := κ) hs hjj' (fun i _ hi y => hκ i (by omega) y) y
  have hW3 := Wq_le_one (κ := κ) (a := s) (j := j) (fun i _ hi y => hκ i (by omega) y) y
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
  nlinarith

lemma Yq_step {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ n) :
    nsq w (Yq κ π n x j' - Yq κ π n x j) ≤ (nsq w (Yq κ π n x j') - nsq w (Yq κ π n x j)) +
      (if ix π n j < ix π n j' then
        muq' w κ π n x (ix π n j') + 3 * muq' w κ π n x (ix π n j) else 0) := by
  have hmon := ix_mono hmono h0 hn hjj'
  split_ifs with hlt
  · have h1 := nsq_sub_le hw (Yq κ π n x j') (Yq κ π n x j)
    have h2 := Yq_bound x hw hmono h0 hn hκ hj'
    have h3 := Yq_bound x hw hmono h0 hn hκ (hjj'.trans hj')
    linarith
  · have : ix π n j = ix π n j' := le_antisymm hmon (not_lt.mp hlt)
    have := Yq_same x hw hmono h0 hn hκ hjj' hj' this
    linarith

/-- **Variation of the deviations** (paper: `𝒱(R − step) ≤ 4 D_*`; here `5`). -/
lemma dev_var {τ : ℕ → ℕ} (hτ : Monotone τ) {N : ℕ} (hτn : ∀ l, l ≤ N → τ l ≤ n) :
    ∑ l ∈ range N, nsq w (Yq κ π n x (τ (l + 1)) - Yq κ π n x (τ l)) ≤
      5 * ∑ l ∈ range n, muq w κ π x l := by
  have hstep : ∀ l ∈ range N, nsq w (Yq κ π n x (τ (l + 1)) - Yq κ π n x (τ l)) ≤
      (nsq w (Yq κ π n x (τ (l + 1))) - nsq w (Yq κ π n x (τ l))) +
      ((if ix π n (τ l) < ix π n (τ (l + 1)) then muq' w κ π n x (ix π n (τ (l + 1))) else 0) +
       3 * (if ix π n (τ l) < ix π n (τ (l + 1)) then muq' w κ π n x (ix π n (τ l)) else 0)) := by
    intro l hl
    rw [mem_range] at hl
    have := Yq_step x hw hmono h0 hn hκ (hτ (Nat.le_succ l)) (hτn (l + 1) (by omega))
    split_ifs at this ⊢ <;> linarith
  have hsum := sum_le_sum hstep
  rw [sum_add_distrib, sum_add_distrib, sum_range_sub (fun l => nsq w (Yq κ π n x (τ l))),
    ← mul_sum] at hsum
  have ha : Monotone (fun l => ix π n (τ l)) := fun a b hab => ix_mono hmono h0 hn (hτ hab)
  have hf := muq'_nonneg x hw hmono h0 hn hκ
  have c1 := cross_sum_le ha hf N
  have c2 := cross_sum_le' ha hf N
  have htot : ∑ k ∈ range (n + 1), muq' w κ π n x k = ∑ l ∈ range n, muq w κ π x l := by
    rw [sum_range_succ]; simp only [muq', lt_irrefl, if_false, add_zero]
    exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk)]
  have hix : ∀ l, ix π n (τ l) ≤ n := fun l => ix_le hmono h0 hn _
  have e1 : ∑ k ∈ range (ix π n (τ N)), muq' w κ π n x k ≤ ∑ l ∈ range n, muq w κ π x l := by
    rw [← htot]; exact sum_le_sum_of_subset_of_nonneg
      (range_subset_range.mpr (by have := hix N; omega)) fun k _ _ => hf k
  have e2 : ∑ k ∈ range (ix π n (τ N) + 1), muq' w κ π n x k ≤ ∑ l ∈ range n, muq w κ π x l := by
    rw [← htot]; exact sum_le_sum_of_subset_of_nonneg
      (range_subset_range.mpr (by have := hix N; omega)) fun k _ _ => hf k
  have e3 : nsq w (Yq κ π n x (τ N)) ≤ ∑ l ∈ range n, muq w κ π x l := by
    refine (Yq_bound x hw hmono h0 hn hκ (hτn N le_rfl)).trans ?_
    rw [← htot]; exact single_le_sum (fun k _ => hf k) (mem_range.mpr (by have := hix N; omega))
  have e4 : 0 ≤ nsq w (Yq κ π n x (τ 0)) := nsq_nonneg hw _
  linarith

end dev

end CriticalCounting.Walks.Prop31.Transport
