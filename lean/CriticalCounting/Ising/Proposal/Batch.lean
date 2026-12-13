import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive batch proposals with a binary counter (§1.4)

This is an alternative to the rounded logarithm construction. For a batch
row of mass D, choose the batch with its normalized weight. Independently,
conditionally on this row, increment a counter with probability D−1. The
counter does not affect the next row. Thus the multiplier 2^increment has
first moment D and second moment 3D−2. The proof below works directly with
finite sums and allows rows to depend on the previously placed children.

Use the outer factor 2^K and terminal acceptance 2^count / 2^K through
count K, with one absorbing reject state K+1. The mass this loses is at most
2^(-K) ∏ (1+4T) on a list of sites with child masses bounded by T ≤ 1/8.
The construction needs no random oracle and no numerical logarithm. This file
does not evaluate a graph tape or bound the total error over component shapes.

Integration notes (review). This replaces the paper's rounded-logarithm counter (§1.4:
base `1 + 1/|V(G̃)|`, rounded-up counts, `O(nK)` cap) by one Bernoulli bit per site with
`P(J = 1) = D − 1`, valid since `1 ≤ D ≤ (1 − T)^{−1} ≤ 2`; restoration is exact, the state
count is `(m+1)(K+1)+1`, and the discarded mass is `≤ 2^{−K} exp(4ΣT)` (better by a factor
`e` than the log-counter bound `tilted_of_square`). Not yet done: realizing `run` as a
stochastic kernel of an Appendix A Markov tree (`Integration/Tapes/MarkovTree.lean`)
interleaved with the walk tape, the bit bounds of its rational entries, and the bridge from
`omitted_exp` to `RetainedBudget.Tilted` (it needs the child-mass majorization `w ≤ T` and
`T ≤ 1/8` on the stability ball). `Valid.small` assumes `T ≤ 1/8`; `T ≤ 1/4` would suffice.

Contributed through the Dot helper handoff budget-and-cost-20261213; rechecked here.
-/

open Finset
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Proposal.Batch

variable {𝕜 α : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The next batch of length a after i children have already been placed.
The table w may be extended by zeros outside the m prescribed children. -/
def weight (w : ℕ → 𝕜) (i a : ℕ) : 𝕜 :=
  ∏ j ∈ range a, w (i + j)

def row (m : ℕ) (w : ℕ → 𝕜) (i : ℕ) : 𝕜 :=
  ∑ a ∈ range (m - i + 1), weight w i a

def offer (m : ℕ) (w : ℕ → 𝕜) (i a : ℕ) : 𝕜 :=
  weight w i a / row m w i

lemma weight_nonneg {w : ℕ → 𝕜} (hw : ∀ j, 0 ≤ w j) (i a : ℕ) :
    0 ≤ weight w i a :=
  prod_nonneg (fun _ _ => hw _)

lemma one_le_row {w : ℕ → 𝕜} (hw : ∀ j, 0 ≤ w j) (m i : ℕ) :
    1 ≤ row m w i := by
  have h := single_le_sum (s := range (m - i + 1)) (f := weight w i)
    (fun a _ => weight_nonneg hw i a) (mem_range.mpr (Nat.succ_pos (m - i)))
  simpa only [weight, range_zero, prod_empty, row] using h

lemma row_le {w : ℕ → 𝕜} {t : 𝕜} (hw : ∀ j, 0 ≤ w j ∧ w j ≤ t)
    (ht : t < 1) (m i : ℕ) :
    row m w i ≤ (1 - t)⁻¹ := by
  calc
    row m w i ≤ ∑ a ∈ range (m - i + 1), t ^ a := by
      refine sum_le_sum fun a _ => ?_
      simpa only [weight, prod_const, card_range] using
        (prod_le_prod (s := range a) (f := fun j => w (i + j)) (g := fun _ => t)
          (fun j _ => (hw (i + j)).1) (fun j _ => (hw (i + j)).2))
    _ ≤ (1 - t)⁻¹ := by
      rw [← one_div, le_div_iff₀ (sub_pos.mpr ht), geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg ((hw 0).1.trans (hw 0).2) _)

/-- A probability row on exactly the available batch lengths. -/
theorem offer_law {w : ℕ → 𝕜} (hw : ∀ j, 0 ≤ w j) (m i : ℕ) :
    (∀ a, 0 ≤ offer m w i a) ∧ ∑ a ∈ range (m - i + 1), offer m w i a = 1 := by
  have hd : 0 < row m w i := zero_lt_one.trans_le (one_le_row hw m i)
  refine ⟨fun a => div_nonneg (weight_nonneg hw i a) hd.le, ?_⟩
  simp only [offer, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hd.ne'

/-- One uniform envelope for the prescribed child masses at a site. -/
structure Valid (w : ℕ → 𝕜) (t : 𝕜) : Prop where
  small : t ≤ 1 / 8
  entries : ∀ j, 0 ≤ w j ∧ w j ≤ t

lemma Valid.nn {w : ℕ → 𝕜} {t : 𝕜} (h : Valid w t) (j : ℕ) : 0 ≤ w j :=
  (h.entries j).1

lemma Valid.nonneg {w : ℕ → 𝕜} {t : 𝕜} (h : Valid w t) : 0 ≤ t :=
  (h.entries 0).1.trans (h.entries 0).2

/-- The actual row admits both valid Bernoulli probabilities and the
second-moment bound. This holds for every history i. -/
lemma Valid.bounds {w : ℕ → 𝕜} {t : 𝕜} (h : Valid w t) (m i : ℕ) :
    1 ≤ row m w i ∧ row m w i ≤ 2 ∧ 3 * row m w i - 2 ≤ 1 + 4 * t := by
  have ht := h.small
  have h0 := h.nonneg
  have ht' : 0 < 1 - t := by linarith
  have hd := row_le h.entries (by linarith) m i
  have hup : (1 - t)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ ht']
    linarith
  have h3 : 3 * (1 - t)⁻¹ ≤ 3 + 4 * t := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht']
    nlinarith [mul_nonneg h0 (show 0 ≤ 1 - 4 * t by linarith)]
  exact ⟨one_le_row h.nn m i, hd.trans hup, by linarith⟩

/-- Given the row, use increment zero with probability 2−D and
increment one with probability D−1. -/
def blend (D x y : 𝕜) : 𝕜 := (2 - D) * x + (D - 1) * y

theorem joint_law {w : ℕ → 𝕜} {t : 𝕜} (h : Valid w t) (m i : ℕ) :
    (∀ a, 0 ≤ offer m w i a * (2 - row m w i) ∧
      0 ≤ offer m w i a * (row m w i - 1)) ∧
    ∑ a ∈ range (m - i + 1),
      (offer m w i a * (2 - row m w i) + offer m w i a * (row m w i - 1)) = 1 := by
  obtain ⟨hl, hu, _⟩ := h.bounds m i
  obtain ⟨hn, hs⟩ := offer_law h.nn m i
  refine ⟨fun a => ⟨mul_nonneg (hn a) (sub_nonneg.mpr hu),
    mul_nonneg (hn a) (sub_nonneg.mpr hl)⟩, Eq.trans ?_ hs⟩
  exact sum_congr rfl fun a _ => by ring

lemma blend_mono {D x y x' y' : 𝕜} (hl : 1 ≤ D) (hu : D ≤ 2)
    (hx : x ≤ x') (hy : y ≤ y') : blend D x y ≤ blend D x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl))

/-- The target sum over consecutive placements, before normalizing.
To require exactly m children, take f i = 1 if i=m and 0 otherwise. -/
def raw (m : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → 𝕜) : List α → ℕ → 𝕜
  | [], i => f i
  | x :: xs, i =>
    ∑ a ∈ range (m - i + 1), weight (w x) i a * raw m w f xs (i + a)

/-- An uncapped finite sweep, for moment calculations. At site x only
the child coordinate i, not the counter h, controls the distribution. -/
def sweep (m : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → ℕ → 𝕜) :
    List α → ℕ → ℕ → 𝕜
  | [], i, h => f i h
  | x :: xs, i, h =>
    ∑ a ∈ range (m - i + 1), offer m (w x) i a * blend (row m (w x) i)
      (sweep m w f xs (i + a) h) (sweep m w f xs (i + a) (h + 1))

variable {w : α → ℕ → 𝕜} {T : α → 𝕜} {xs : List α}

lemma sweep_const (hw : ∀ x ∈ xs, Valid (w x) (T x)) (m : ℕ) (c : 𝕜) (i h : ℕ) :
    sweep m w (fun _ _ => c) xs i h = c := by
  induction xs generalizing i h with
  | nil => rfl
  | cons x xs ih =>
    have hx := hw x List.mem_cons_self
    have hs := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    have hb : blend (row m (w x) i) c c = c := by unfold blend; ring
    simp only [sweep, hs, hb, ← sum_mul, (offer_law hx.nn m i).2, one_mul]

lemma sweep_mono (hw : ∀ x ∈ xs, Valid (w x) (T x)) (m : ℕ)
    {f g : ℕ → ℕ → 𝕜} (hfg : ∀ i h, f i h ≤ g i h) (i h : ℕ) :
    sweep m w f xs i h ≤ sweep m w g xs i h := by
  induction xs generalizing i h with
  | nil => exact hfg i h
  | cons x xs ih =>
    have hx := hw x List.mem_cons_self
    have hs := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    obtain ⟨hl, hu, _⟩ := hx.bounds m i
    simp only [sweep]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (blend_mono hl hu (hs _ _) (hs _ _)) ((offer_law hx.nn m i).1 a)

lemma sweep_linear (m : ℕ) (w : α → ℕ → 𝕜) (f g : ℕ → ℕ → 𝕜)
    (A B : 𝕜) (xs : List α) (i h : ℕ) :
    sweep m w (fun j k => A * f j k - B * g j k) xs i h =
      A * sweep m w f xs i h - B * sweep m w g xs i h := by
  induction xs generalizing i h with
  | nil => rfl
  | cons x xs ih =>
    simp only [sweep]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [ih, ih]
    unfold blend
    ring

lemma sweep_scale (m : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → ℕ → 𝕜)
    (A : 𝕜) (xs : List α) (i h : ℕ) :
    sweep m w (fun j k => A * f j k) xs i h = A * sweep m w f xs i h := by
  simpa only [zero_mul, sub_zero] using sweep_linear m w f f A 0 xs i h

/-- Exact restoration before truncation: `sweep (2^k f) = 2^h · raw` (aggregate form of
"the conditional first moment of the multiplier is D"). -/
theorem first_moment (hw : ∀ x ∈ xs, Valid (w x) (T x)) (m : ℕ)
    (f : ℕ → 𝕜) (i h : ℕ) :
    sweep m w (fun j k => 2 ^ k * f j) xs i h = 2 ^ h * raw m w f xs i := by
  induction xs generalizing i h with
  | nil => rfl
  | cons x xs ih =>
    have hx := hw x List.mem_cons_self
    have hs := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    have hd : row m (w x) i ≠ 0 := (zero_lt_one.trans_le (one_le_row hx.nn m i)).ne'
    rw [sweep, raw, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hs, hs, pow_succ, offer, blend]
    field_simp
    ring

/-- Conditional second moment 3D−2 ≤ 1+4T. The product bound is valid
even when the row denominators change with all past batch sizes. -/
theorem second_moment (hw : ∀ x ∈ xs, Valid (w x) (T x)) (m i h : ℕ) :
    sweep m w (fun _ k => (4 : 𝕜) ^ k) xs i h ≤
      4 ^ h * (xs.map fun x => 1 + 4 * T x).prod := by
  induction xs generalizing i h with
  | nil => simp [sweep]
  | cons x xs ih =>
    have hx := hw x List.mem_cons_self
    have hs := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    obtain ⟨hl, hu, hb⟩ := hx.bounds m i
    obtain ⟨hn, hsum⟩ := offer_law hx.nn m i
    let G := (xs.map fun v => 1 + 4 * T v).prod
    have hG : 0 ≤ G := by
      refine List.prod_nonneg fun z hz => ?_
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      have := (hw v (List.mem_cons_of_mem _ hv)).nonneg
      positivity
    rw [sweep, List.map_cons, List.prod_cons]
    calc
      _ ≤ ∑ a ∈ range (m - i + 1), offer m (w x) i a *
          blend (row m (w x) i) (4 ^ h * G) (4 ^ (h + 1) * G) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (blend_mono hl hu (hs _ _) (hs _ _)) (hn a)
      _ = 4 ^ h * ((3 * row m (w x) i - 2) * G) := by
        rw [← sum_mul, hsum, one_mul, blend, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hG)
        (by positivity)

/-- The terminal test on the uncapped calculation. -/
def accept (K : ℕ) (f : ℕ → 𝕜) (i h : ℕ) : 𝕜 :=
  if h ≤ K then (2 : 𝕜) ^ h / 2 ^ K * f i else 0

lemma accept_bounds (K : ℕ) {f : ℕ → 𝕜} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (i h : ℕ) :
    0 ≤ accept K f i h ∧ accept K f i h ≤ 1 := by
  unfold accept
  split_ifs with hh
  · have hp : (0 : 𝕜) < 2 ^ K := by positivity
    have hl : (0 : 𝕜) ≤ 2 ^ h / 2 ^ K := by positivity
    have hu : (2 : 𝕜) ^ h / 2 ^ K ≤ 1 :=
      (div_le_one hp).mpr (pow_le_pow_right₀ (by norm_num) hh)
    exact ⟨mul_nonneg hl (hf i).1, (mul_le_of_le_one_right hl (hf i).2).trans hu⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma accept_lower {K h : ℕ} (hh : h ≤ K) {f : ℕ → 𝕜} {i : ℕ} (hf : f i = 1) :
    1 / (2 : 𝕜) ^ K ≤ accept K f i h := by
  rw [accept, if_pos hh, hf, mul_one]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)

lemma sweep_reject (m K : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → 𝕜)
    (xs : List α) (i h : ℕ) (hh : K < h) : sweep m w (accept K f) xs i h = 0 := by
  induction xs generalizing i h with
  | nil => simp [sweep, accept, not_le.mpr hh]
  | cons x xs ih =>
    rw [sweep]
    refine sum_eq_zero fun a _ => ?_
    rw [ih (i + a) h hh, ih (i + a) (h + 1) (by omega)]
    simp [blend]

/-- A consumed-child count and a counter, or one absorbing reject state. -/
abbrev State (m K : ℕ) := Option (Fin (m + 1) × Fin (K + 1))

lemma state_card (m K : ℕ) :
    Fintype.card (State m K) = (m + 1) * (K + 1) + 1 := by
  simp [State, Fintype.card_prod]

def encode (m K i h : ℕ) : State m K :=
  if hi : i ≤ m then
    if hh : h ≤ K then some (⟨i, Nat.lt_succ_of_le hi⟩, ⟨h, Nat.lt_succ_of_le hh⟩)
    else none
  else none

/-- Finite state realization. Both children of the local binary choice use
the same next child index, and the same row D drives both choices. -/
def run (m K : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → 𝕜) :
    List α → State m K → 𝕜
  | [], none => 0
  | [], some (i, h) => (2 : 𝕜) ^ h.val / 2 ^ K * f i.val
  | _ :: _, none => 0
  | x :: xs, some (i, h) =>
    ∑ a ∈ range (m - i.val + 1), offer m (w x) i.val a * blend (row m (w x) i.val)
      (run m K w f xs (encode m K (i.val + a) h.val))
      (run m K w f xs (encode m K (i.val + a) (h.val + 1)))

/-- Identifying all overflow nodes with a single reject state is exact. -/
theorem run_eq (m K : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → 𝕜)
    (xs : List α) (i h : ℕ) (hi : i ≤ m) :
    run m K w f xs (encode m K i h) = sweep m w (accept K f) xs i h := by
  induction xs generalizing i h with
  | nil =>
    by_cases hh : h ≤ K <;> simp [run, encode, sweep, accept, hi, hh]
  | cons x xs ih =>
    by_cases hh : h ≤ K
    · rw [encode, dif_pos hi, dif_pos hh, run, sweep]
      refine sum_congr rfl fun a ha => ?_
      have hai : i + a ≤ m := by rw [mem_range] at ha; omega
      rw [ih (i + a) h hai, ih (i + a) (h + 1) hai]
    · rw [encode, dif_pos hi, dif_neg hh, run,
        sweep_reject m K w f (x :: xs) i h (lt_of_not_ge hh)]

def proposal (m K : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → 𝕜) (xs : List α) : 𝕜 :=
  run m K w f xs (encode m K 0 0)

theorem proposal_bounds (hw : ∀ x ∈ xs, Valid (w x) (T x)) (m K : ℕ)
    {f : ℕ → 𝕜} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ proposal m K w f xs ∧ proposal m K w f xs ≤ 1 := by
  rw [proposal, run_eq _ _ _ _ _ _ _ (Nat.zero_le _)]
  exact ⟨(sweep_const hw m 0 0 0).symm.le.trans
    (sweep_mono hw m (fun i h => (accept_bounds K hf i h).1) 0 0),
    (sweep_mono hw m (fun i h => (accept_bounds K hf i h).2) 0 0).trans
      (sweep_const hw m 1 0 0).le⟩

/-- At overflow the first moment is dominated by 2^(-K) times
the second moment; through K the restoration has no loss. -/
lemma terminal_loss (K : ℕ) {f : ℕ → 𝕜} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (i h : ℕ) :
    0 ≤ 2 ^ h * f i - 2 ^ K * accept K f i h ∧
    2 ^ h * f i - 2 ^ K * accept K f i h ≤ 1 / (2 : 𝕜) ^ K * 4 ^ h := by
  unfold accept
  split_ifs with hh
  · have hz : 2 ^ h * f i - 2 ^ K * ((2 : 𝕜) ^ h / 2 ^ K * f i) = 0 := by
      field_simp
      ring
    rw [hz]
    exact ⟨le_rfl, by positivity⟩
  · rw [mul_zero, sub_zero]
    refine ⟨mul_nonneg (by positivity) (hf i).1, ?_⟩
    refine (mul_le_of_le_one_right (by positivity) (hf i).2).trans ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : 𝕜) < 2 ^ K),
      show (4 : 𝕜) = 2 * 2 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hh)) (by positivity)

/-- Missing unnormalized mass after multiplying by the known restoring factor. -/
def omitted (m K : ℕ) (w : α → ℕ → 𝕜) (f : ℕ → 𝕜) (xs : List α) : 𝕜 :=
  raw m w f xs 0 - 2 ^ K * proposal m K w f xs

/-- Exact ordered-field bound. This theorem applies directly to rational inputs. -/
theorem omitted_bound (hw : ∀ x ∈ xs, Valid (w x) (T x)) (m K : ℕ)
    {f : ℕ → 𝕜} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ omitted m K w f xs ∧
      omitted m K w f xs ≤ 1 / 2 ^ K * (xs.map fun x => 1 + 4 * T x).prod := by
  let loss := fun i h => (2 : 𝕜) ^ h * f i - 2 ^ K * accept K f i h
  have he : sweep m w loss xs 0 0 = omitted m K w f xs := by
    have he' := sweep_linear m w (fun j k => 2 ^ k * f j) (accept K f)
      1 (2 ^ K) xs 0 0
    rw [first_moment hw m f 0 0, pow_zero] at he'
    simpa only [one_mul, loss, omitted, proposal, run_eq m K w f xs 0 0 (Nat.zero_le _)] using he'
  rw [← he]
  constructor
  · exact (sweep_const hw m 0 0 0).symm.le.trans
      (sweep_mono hw m (fun i h => (terminal_loss K hf i h).1) 0 0)
  · calc
      _ ≤ sweep m w (fun _ h => 1 / (2 : 𝕜) ^ K * 4 ^ h) xs 0 0 :=
        sweep_mono hw m (fun i h => (terminal_loss K hf i h).2) 0 0
      _ = 1 / (2 : 𝕜) ^ K * sweep m w (fun _ h => 4 ^ h) xs 0 0 :=
        sweep_scale m w (fun _ h => (4 : 𝕜) ^ h) _ _ _ _
      _ ≤ _ := by
        have h2 := second_moment hw m 0 0
        rw [pow_zero, one_mul] at h2
        exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The loss on one list of sites, `≤ 2^{−K} exp(Σ_{x ∈ xs} 4T x)`. To feed the 4T walk-norm
tilt (`RetainedBudget.tilted_of_bernoulli`, which uses `load (4T) c` over all darts of a
cycle) one still needs `Σ_{x ∈ sites c} ≤ load` (via `Trees.load_eq_sites`, `T ≥ 0`). No upper
bound on the length of the site list is needed. -/
theorem omitted_exp {w : α → ℕ → ℝ} {T : α → ℝ} (hw : ∀ x ∈ xs, Valid (w x) (T x))
    (m K : ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ omitted m K w f xs ∧
    omitted m K w f xs ≤ 1 / 2 ^ K * Real.exp ((xs.map fun x => 4 * T x).sum) := by
  obtain ⟨hn, hu⟩ := omitted_bound hw m K hf
  refine ⟨hn, hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  clear hn hu
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h0 := (hw x List.mem_cons_self).nonneg
    have hs := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Real.exp_add]
    have he : 1 + 4 * T x ≤ Real.exp (4 * T x) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 + 4 * T x)).trans
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)

end CriticalCounting.Ising.Proposal.Batch
