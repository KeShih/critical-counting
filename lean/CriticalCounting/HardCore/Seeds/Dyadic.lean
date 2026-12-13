import CriticalCounting.HardCore.Seeds.Kernel
import CriticalCounting.HardCore.Seeds.Quantile
import CriticalCounting.HardCore.Seeds.Product
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Dyadic midpoint seeds generate a Markov path

Paper, §2 ("Forecast estimate"): "For each time `t` generate the nominal path by independent
seeds: pad by deterministic stays to a power of two, draw the endpoint, then recursively draw
midpoints given interval endpoints. Quantile partitions refined over all possible endpoint pairs
give polynomial-size rational alphabets by Markov transition powers."
Appendix E ("Independent midpoint coordinates"): "For each `t ≤ H` pad the nominal path by
deterministic nonemitting stays to a power of two. Draw its terminal state, then recursively draw
each midpoint given the two endpoints, using independent quantile seeds. Conditional midpoint
probabilities are products of the two half-transition probabilities divided by the full
transition probability. Refine the unit-interval partitions over all possible endpoint pairs,
taking arbitrary values on impossible pairs. ... Given the path the seeds are independent, each
subject to one quantile restriction. At `t = 0` no randomness is needed."

This file does the construction for an arbitrary finite time-inhomogeneous chain with step
kernels `Q i` on `α`, started at `x0`, on the time window `[0, 2^m]`.

## Seeds

The seed positions are `c = 1, …, 2^m`; seed index `j : Fin (2^m)` sits at position `j + 1`.
Position `2^m` carries the endpoint seed; every other position `c` is the midpoint of exactly
one dyadic interval `[c − 2^v, c + 2^v]`, `v = padicValNat 2 c`.

* `condLaw Q a r (y, z) x = K_a^{2^r}(y, x) K_{a+2^r}^{2^r}(x, z) / K_a^{2^{r+1}}(y, z)`: the
  conditional law of the midpoint of `[a, a + 2^{r+1}]` given its endpoints (point mass at `y` on
  impossible pairs).
* `fam c`: the family of laws used at position `c`, indexed by endpoint pairs (the endpoint law
  `K_0^{2^m}(x0, ·)` at `c = 2^m`).
* `SAlph j`: the seed alphabet of index `j` — the atoms of the common refinement of the quantile
  partitions of `fam (j + 1) (y, z)` over **all** endpoint pairs `(y, z)` (`Quantile.lean`);
  `seedLaw j`: atom lengths.  `SeedVec = ∀ j, SAlph j`, with the product law
  `pmass seedLaw` (`Product.lean`).
* `dec c y z b`: quantile decoding of the seed `b` at position `c` given the endpoints `y, z`.
* `fill`: the recursive midpoint decoder on `[a, a + 2^r]`; `decodePath σ`: draw the endpoint
  `X_{2^m}` from its seed, then fill `[0, 2^m]` from `X_0 = x0`.

## Main results

* `bridge_law`: for an aligned dyadic window, the decoded bridge has the law of the chain
  conditioned on its endpoints: `K(y, z) · P(bridge = p) = [p a = y, p b = z] ∏ Q`.
* `seed_path_law` (**pushforward theorem**): the pushforward of the product seed law under
  `decodePath` is the path law of the chain:
  `P_σ(X_i = p_i ∀ i ≤ 2^m) = [p_0 = x0] ∏_{i<2^m} Q_i(p_i, p_{i+1})`.
* `pathW_decodePath_pos`: every seed vector decodes to a path of positive probability.
* `seed_prefix_law`: if the steps after time `t ≤ 2^m` are deterministic stays, the decoded
  path on `[0, t]` has the law of the first `t` steps of the chain (padding is invisible).

## Deviations

* Seeds are atoms of a refined partition of `[0, 1)` named by their left endpoints (a finite
  alphabet with real probabilities); the paper's alphabets are rational and of polynomial size,
  which is not formalized.  The order of states used for quantiles is the fixed enumeration
  `Fintype.equivFin α`.
* On impossible endpoint pairs the midpoint law is the point mass at the left endpoint (the paper
  allows arbitrary values).
-/

noncomputable section

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Seeds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Indicator algebra -/

lemma ind_of_iff2 {P A B : Prop} [Decidable P] [Decidable A] [Decidable B] (h : P ↔ A ∧ B) :
    (if P then (1 : ℝ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [h, hA, hB]

lemma ind_of_iff3 {P A B C : Prop} [Decidable P] [Decidable A] [Decidable B] [Decidable C]
    (h : P ↔ A ∧ B ∧ C) :
    (if P then (1 : ℝ) else 0)
      = (if A then 1 else 0) * ((if B then 1 else 0) * (if C then 1 else 0)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [h, hA, hB, hC]

/-! ### The recursive midpoint decoder -/

/-- `fill D u a r y z`: the path on `[a, a + 2^r]` with endpoints `y, z`, whose midpoints are
decoded recursively by `D c y' z' (u c)` from the seed value `u c` at the midpoint `c`. -/
def fill (D : ℕ → α → α → ℝ → α) (u : ℕ → ℝ) : ℕ → ℕ → α → α → ℕ → α
  | a, 0, y, z => fun i => if i ≤ a then y else z
  | a, r + 1, y, z => fun i =>
      if i ≤ a + 2 ^ r then fill D u a r y (D (a + 2 ^ r) y z (u (a + 2 ^ r))) i
      else fill D u (a + 2 ^ r) r (D (a + 2 ^ r) y z (u (a + 2 ^ r))) z i

section Fill

variable (D : ℕ → α → α → ℝ → α)

lemma fill_zero (u : ℕ → ℝ) (a : ℕ) (y z : α) (i : ℕ) :
    fill D u a 0 y z i = if i ≤ a then y else z := rfl

lemma fill_succ (u : ℕ → ℝ) (a r : ℕ) (y z : α) (i : ℕ) :
    fill D u a (r + 1) y z i =
      if i ≤ a + 2 ^ r then fill D u a r y (D (a + 2 ^ r) y z (u (a + 2 ^ r))) i
      else fill D u (a + 2 ^ r) r (D (a + 2 ^ r) y z (u (a + 2 ^ r))) z i := rfl

lemma fill_left (u : ℕ → ℝ) (r : ℕ) : ∀ (a : ℕ) (y z : α), fill D u a r y z a = y := by
  induction r with
  | zero => intro a y z; simp [fill_zero]
  | succ r ih =>
    intro a y z
    rw [fill_succ, if_pos (Nat.le_add_right a _)]
    exact ih a _ _

lemma fill_right (u : ℕ → ℝ) (r : ℕ) : ∀ (a : ℕ) (y z : α), fill D u a r y z (a + 2 ^ r) = z := by
  induction r with
  | zero => intro a y z; simp [fill_zero]
  | succ r ih =>
    intro a y z
    have hp : 0 < 2 ^ r := by positivity
    have h2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    rw [fill_succ, if_neg (by omega), show a + 2 ^ (r + 1) = a + 2 ^ r + 2 ^ r by omega]
    exact ih (a + 2 ^ r) _ _

/-- The decoder on `[a, a + 2^r]` reads only the seeds strictly inside the window. -/
lemma fill_congr {u u' : ℕ → ℝ} (r : ℕ) : ∀ (a : ℕ) (y z : α),
    (∀ j, a < j → j < a + 2 ^ r → u j = u' j) → fill D u a r y z = fill D u' a r y z := by
  induction r with
  | zero => intro a y z _; rfl
  | succ r ih =>
    intro a y z h
    have hp : 0 < 2 ^ r := by positivity
    have h2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    have hc : u (a + 2 ^ r) = u' (a + 2 ^ r) := h _ (by omega) (by omega)
    funext i
    rw [fill_succ, fill_succ, hc,
      ih a y _ (fun j h1 h3 => h j h1 (by omega)),
      ih (a + 2 ^ r) _ z (fun j h1 h3 => h j (by omega) (by omega))]

/-- Splitting the event "the decoded bridge equals `p`" at the midpoint. -/
lemma fill_succ_iff (u : ℕ → ℝ) (a r : ℕ) (y z : α) (p : ℕ → α) :
    (∀ i ≤ 2 ^ (r + 1), fill D u a (r + 1) y z (a + i) = p (a + i)) ↔
      (D (a + 2 ^ r) y z (u (a + 2 ^ r)) = p (a + 2 ^ r) ∧
      (∀ i ≤ 2 ^ r, fill D u a r y (p (a + 2 ^ r)) (a + i) = p (a + i)) ∧
      (∀ i ≤ 2 ^ r, fill D u (a + 2 ^ r) r (p (a + 2 ^ r)) z (a + 2 ^ r + i)
        = p (a + 2 ^ r + i))) := by
  have hp : 0 < 2 ^ r := by positivity
  have h2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
  constructor
  · intro H
    have hxc : D (a + 2 ^ r) y z (u (a + 2 ^ r)) = p (a + 2 ^ r) := by
      have := H (2 ^ r) (by omega)
      rw [fill_succ, if_pos le_rfl, fill_right] at this
      exact this
    refine ⟨hxc, ?_, ?_⟩
    · intro i hi
      have := H i (by omega)
      rw [fill_succ, if_pos (by omega), hxc] at this
      exact this
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [add_zero, fill_left]
      · have := H (2 ^ r + i) (by omega)
        rw [fill_succ, if_neg (by omega), hxc, ← Nat.add_assoc] at this
        exact this
  · rintro ⟨hxc, hL, hR⟩ i hi
    rw [fill_succ, hxc]
    by_cases hic : a + i ≤ a + 2 ^ r
    · rw [if_pos hic]; exact hL i (by omega)
    · rw [if_neg hic]
      have := hR (i - 2 ^ r) (by omega)
      rw [show a + 2 ^ r + (i - 2 ^ r) = a + i by omega] at this
      exact this

end Fill

/-! ### The seed construction -/

section Construction

variable (Q : ℕ → α → α → ℝ) (x0 : α) (m : ℕ)

/-- The law of the midpoint of `[a, a + 2^{r+1}]` given the endpoints `(y, z)`:
`K_a^{2^r}(y, x) K_{a+2^r}^{2^r}(x, z) / K_a^{2^{r+1}}(y, z)` (point mass at `y` on impossible
pairs). -/
def condLaw (a r : ℕ) (yz : α × α) (x : α) : ℝ :=
  if kprod Q a (2 ^ (r + 1)) yz.1 yz.2 = 0 then (if x = yz.1 then 1 else 0)
  else kprod Q a (2 ^ r) yz.1 x * kprod Q (a + 2 ^ r) (2 ^ r) x yz.2
    / kprod Q a (2 ^ (r + 1)) yz.1 yz.2

/-- The family of laws (indexed by endpoint pairs) used at seed position `c`: the endpoint law
at `c = 2^m`, otherwise the midpoint law of the dyadic interval `[c − 2^v, c + 2^v]`,
`v = padicValNat 2 c`. -/
def fam (c : ℕ) : α × α → α → ℝ :=
  if c = 2 ^ m then fun _ x => kprod Q 0 (2 ^ m) x0 x
  else condLaw Q (c - 2 ^ padicValNat 2 c) (padicValNat 2 c)

/-- `fam` transported to the ordered state space `Fin |α|`. -/
def famF (c : ℕ) (yz : α × α) (k : Fin (Fintype.card α)) : ℝ :=
  fam Q x0 m c yz ((Fintype.equivFin α).symm k)

/-- Quantile decoding at position `c` given the endpoints `y, z`. -/
def dec (c : ℕ) (y z : α) (b : ℝ) : α :=
  (Fintype.equivFin α).symm (qdec (famF Q x0 m c (y, z)) (Fintype.equivFin α y) b)

/-- The seed alphabet of index `j` (position `j + 1`): the atoms of the quantile partitions of
`fam (j+1) (y, z)` refined over all endpoint pairs `(y, z)`. -/
abbrev SAlph (j : Fin (2 ^ m)) : Type := {b : ℝ // b ∈ atoms (famF Q x0 m (j.val + 1))}

/-- The law of the seed of index `j`: atom lengths. -/
def seedLaw (j : Fin (2 ^ m)) (b : SAlph Q x0 m j) : ℝ := atomLen (famF Q x0 m (j.val + 1)) b.1

/-- Seed vectors. -/
abbrev SeedVec : Type := ∀ j : Fin (2 ^ m), SAlph Q x0 m j

/-- The seed value (atom left endpoint) at position `c` (`0` outside `[1, 2^m]`). -/
def seedVal (σ : SeedVec Q x0 m) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < 2 ^ m then (σ ⟨k, h⟩).1 else 0

/-- **The decoded path**: draw the endpoint `X_{2^m}` from its seed, then recursively draw the
midpoints given the interval endpoints. -/
def decodePath (σ : SeedVec Q x0 m) : ℕ → α :=
  fill (dec Q x0 m) (seedVal Q x0 m σ) 0 m x0 (dec Q x0 m (2 ^ m) x0 x0 (seedVal Q x0 m σ (2 ^ m)))

end Construction

/-! ### Properties of the laws -/

section Props

variable {Q : ℕ → α → α → ℝ} (hQ : ∀ i x y, 0 ≤ Q i x y) (hQ1 : ∀ i x, ∑ y, Q i x y = 1)
  (x0 : α) (m : ℕ)
include hQ

lemma condLaw_nonneg (a r : ℕ) (yz : α × α) (x : α) : 0 ≤ condLaw Q a r yz x := by
  unfold condLaw
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (mul_nonneg (kprod_nonneg hQ _ _ _ _) (kprod_nonneg hQ _ _ _ _))
      (kprod_nonneg hQ _ _ _ _)

lemma kprod_two_pow_succ (a r : ℕ) (y z : α) :
    kprod Q a (2 ^ (r + 1)) y z = ∑ x, kprod Q a (2 ^ r) y x * kprod Q (a + 2 ^ r) (2 ^ r) x z := by
  rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by rw [pow_succ]; ring, kprod_add]

lemma sum_condLaw (a r : ℕ) (yz : α × α) : ∑ x, condLaw Q a r yz x = 1 := by
  unfold condLaw
  split_ifs with h
  · simp
  · rw [← Finset.sum_div, ← kprod_two_pow_succ hQ, div_self h]

/-- **Conditional midpoint probability** times the full transition probability is the product of
the two half-transition probabilities (also on impossible pairs). -/
lemma kprod_mul_condLaw (a r : ℕ) (y z x : α) :
    kprod Q a (2 ^ (r + 1)) y z * condLaw Q a r (y, z) x
      = kprod Q a (2 ^ r) y x * kprod Q (a + 2 ^ r) (2 ^ r) x z := by
  unfold condLaw
  dsimp only
  by_cases h : kprod Q a (2 ^ (r + 1)) y z = 0
  · rw [if_pos h, h, zero_mul]
    have hsum := kprod_two_pow_succ hQ a r y z
    rw [h] at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      mul_nonneg (kprod_nonneg hQ a (2 ^ r) y x) (kprod_nonneg hQ (a + 2 ^ r) (2 ^ r) x z))).mp
      hsum.symm x (mem_univ x)
    exact this.symm
  · rw [if_neg h]
    field_simp

lemma fam_nonneg (c : ℕ) (yz : α × α) (x : α) : 0 ≤ fam Q x0 m c yz x := by
  unfold fam
  split_ifs
  · exact kprod_nonneg hQ _ _ _ _
  · exact condLaw_nonneg hQ _ _ _ _

include hQ1 in
lemma sum_fam (c : ℕ) (yz : α × α) : ∑ x, fam Q x0 m c yz x = 1 := by
  unfold fam
  split_ifs
  · exact sum_kprod hQ1 _ _ _
  · exact sum_condLaw hQ _ _ _

lemma famF_nonneg (c : ℕ) (yz : α × α) (k : Fin (Fintype.card α)) :
    0 ≤ famF Q x0 m c yz k := fam_nonneg hQ x0 m c yz _

include hQ1 in
lemma sum_famF (c : ℕ) (yz : α × α) : ∑ k, famF Q x0 m c yz k = 1 := by
  unfold famF
  rw [Equiv.sum_comp (Fintype.equivFin α).symm (fam Q x0 m c yz)]
  exact sum_fam hQ hQ1 x0 m c yz

omit hQ in
lemma fam_top : fam Q x0 m (2 ^ m) = fun _ x => kprod Q 0 (2 ^ m) x0 x := by
  unfold fam; rw [if_pos rfl]

omit hQ in
lemma padicValNat_two_aligned {a r : ℕ} (ha : 2 ^ (r + 1) ∣ a) : padicValNat 2 (a + 2 ^ r) = r := by
  obtain ⟨k, rfl⟩ := ha
  have h1 : 2 ^ (r + 1) * k + 2 ^ r = 2 ^ r * (2 * k + 1) := by rw [pow_succ]; ring
  rw [h1, padicValNat_base_pow_mul (by norm_num) (by omega) r]
  have h0 : padicValNat 2 (2 * k + 1) = 0 := by
    simp [padicValNat, Nat.maxPowDvdDiv_of_not_dvd (show ¬ 2 ∣ 2 * k + 1 by omega)]
  rw [h0, zero_add]

omit hQ in
/-- At the midpoint of an aligned dyadic interval the family is the midpoint law. -/
lemma fam_mid {a r : ℕ} (ha : 2 ^ (r + 1) ∣ a) (hm : a + 2 ^ (r + 1) ≤ 2 ^ m) :
    fam Q x0 m (a + 2 ^ r) = condLaw Q a r := by
  have hp : 0 < 2 ^ r := by positivity
  have h2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
  unfold fam
  rw [if_neg (by omega), padicValNat_two_aligned ha, show a + 2 ^ r - 2 ^ r = a by omega]

omit hQ in
lemma seedLaw_pos (j : Fin (2 ^ m)) (b : SAlph Q x0 m j) : 0 < seedLaw Q x0 m j b :=
  atomLen_pos _ b.2

omit hQ in
lemma sum_seedLaw (j : Fin (2 ^ m)) : ∑ b, seedLaw Q x0 m j b = 1 := by
  unfold seedLaw
  rw [Finset.sum_coe_sort (atoms (famF Q x0 m (j.val + 1)))
    (fun b => atomLen (famF Q x0 m (j.val + 1)) b)]
  exact sum_atomLen _

omit hQ in
lemma seedVal_congr {σ σ' : SeedVec Q x0 m} {c : ℕ}
    (h : ∀ j : Fin (2 ^ m), j.val + 1 = c → σ j = σ' j) :
    seedVal Q x0 m σ c = seedVal Q x0 m σ' c := by
  cases c with
  | zero => rfl
  | succ k =>
    simp only [seedVal]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ rfl]
    · rfl

include hQ1 in
/-- The one-seed marginal: the seed at position `c` decodes to `x` with probability
`fam c (y, z) x` (quantile mass, `Quantile.lean`). -/
lemma pexp_dec (j : Fin (2 ^ m)) {c : ℕ} (hc : j.val + 1 = c) (y z x : α) :
    pexp (seedLaw Q x0 m)
        (fun σ => if dec Q x0 m c y z (seedVal Q x0 m σ c) = x then (1 : ℝ) else 0)
      = fam Q x0 m c (y, z) x := by
  subst hc
  have hval : ∀ σ : SeedVec Q x0 m, seedVal Q x0 m σ (j.val + 1) = (σ j).1 := by
    intro σ
    simp only [seedVal, dif_pos j.isLt]
  simp_rw [hval]
  rw [pexp_coord (sum_seedLaw x0 m) j
    (fun b => if dec Q x0 m (j.val + 1) y z b.1 = x then (1 : ℝ) else 0)]
  simp only [seedLaw]
  rw [Finset.sum_coe_sort (atoms (famF Q x0 m (j.val + 1)))
    (fun b => atomLen (famF Q x0 m (j.val + 1)) b
      * (if dec Q x0 m (j.val + 1) y z b = x then (1 : ℝ) else 0))]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hiff : ∀ b, dec Q x0 m (j.val + 1) y z b = x
      ↔ qdec (famF Q x0 m (j.val + 1) (y, z)) (Fintype.equivFin α y) b = Fintype.equivFin α x := by
    intro b
    unfold dec
    exact Equiv.symm_apply_eq _
  simp_rw [hiff]
  rw [sum_atomLen_qdec (famF_nonneg hQ x0 m (j.val + 1)) (sum_famF hQ hQ1 x0 m (j.val + 1))]
  simp [famF]

omit hQ in
/-- The bridge indicator reads only seeds strictly inside its window. -/
lemma bridge_dependsOn (a r : ℕ) (y z : α) (p : ℕ → α) (S : Set (Fin (2 ^ m)))
    (hS : ∀ j : Fin (2 ^ m), a < j.val + 1 → j.val + 1 < a + 2 ^ r → j ∈ S) :
    DependsOn (fun σ : SeedVec Q x0 m =>
      if ∀ i ≤ 2 ^ r, fill (dec Q x0 m) (seedVal Q x0 m σ) a r y z (a + i) = p (a + i)
      then (1 : ℝ) else 0) S := by
  intro σ σ' h
  have hf : fill (dec Q x0 m) (seedVal Q x0 m σ) a r y z
      = fill (dec Q x0 m) (seedVal Q x0 m σ') a r y z :=
    fill_congr _ r a y z fun c h1 h2 =>
      seedVal_congr x0 m fun j hj => h j (hS j (by omega) (by omega))
  simp only [hf]

include hQ1 in
/-- **Bridge law**: on an aligned dyadic window `[a, a + 2^r] ⊆ [0, 2^m]`, the decoded bridge
with endpoints `y, z` has the law of the chain conditioned on its endpoints. -/
theorem bridge_law (r : ℕ) : ∀ (a : ℕ) (y z : α) (p : ℕ → α), 2 ^ r ∣ a → a + 2 ^ r ≤ 2 ^ m →
    kprod Q a (2 ^ r) y z * pexp (seedLaw Q x0 m)
        (fun σ => if ∀ i ≤ 2 ^ r,
            fill (dec Q x0 m) (seedVal Q x0 m σ) a r y z (a + i) = p (a + i) then 1 else 0)
      = (if p a = y ∧ p (a + 2 ^ r) = z then 1 else 0) * pathW Q a (2 ^ r) p := by
  have hμ1 := sum_seedLaw (Q := Q) x0 m
  induction r with
  | zero =>
    intro a y z p _ _
    have hev : ∀ σ : SeedVec Q x0 m, (∀ i ≤ 2 ^ 0,
        fill (dec Q x0 m) (seedVal Q x0 m σ) a 0 y z (a + i) = p (a + i))
          ↔ (p a = y ∧ p (a + 1) = z) := by
      intro σ
      constructor
      · intro H
        have h0 := H 0 (by norm_num)
        have h1 := H 1 (by norm_num)
        simp only [fill_zero, add_zero, le_refl, if_true] at h0
        simp only [fill_zero, show ¬ (a + 1 ≤ a) by omega, if_false] at h1
        exact ⟨h0.symm, h1.symm⟩
      · rintro ⟨h0, h1⟩ i hi
        rw [pow_zero] at hi
        interval_cases i
        · simp [fill_zero, h0]
        · simp [fill_zero, h1]
    simp_rw [hev]
    rw [pexp_const hμ1, pow_zero, kprod_one,
      show pathW Q a 1 p = Q a (p a) (p (a + 1)) by simp [pathW_succ, pathW_zero]]
    by_cases h : p a = y ∧ p (a + 1) = z
    · rw [if_pos h, h.1, h.2]; ring
    · rw [if_neg h]; ring
  | succ r ih =>
    intro a y z p ha hm
    have hp : 0 < 2 ^ r := by positivity
    have h2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
    have har : 2 ^ r ∣ a := (pow_dvd_pow 2 (Nat.le_succ r)).trans ha
    have har' : 2 ^ r ∣ a + 2 ^ r := Nat.dvd_add har dvd_rfl
    set D := dec Q x0 m
    set c := a + 2 ^ r with hc
    -- the three factors
    set f0 : SeedVec Q x0 m → ℝ :=
      fun σ => if D c y z (seedVal Q x0 m σ c) = p c then 1 else 0 with hf0
    set fL : SeedVec Q x0 m → ℝ := fun σ => if ∀ i ≤ 2 ^ r,
      fill D (seedVal Q x0 m σ) a r y (p c) (a + i) = p (a + i) then 1 else 0 with hfL
    set fR : SeedVec Q x0 m → ℝ := fun σ => if ∀ i ≤ 2 ^ r,
      fill D (seedVal Q x0 m σ) c r (p c) z (c + i) = p (c + i) then 1 else 0 with hfR
    have hfun : (fun σ : SeedVec Q x0 m => if ∀ i ≤ 2 ^ (r + 1),
        fill D (seedVal Q x0 m σ) a (r + 1) y z (a + i) = p (a + i) then (1 : ℝ) else 0)
        = fun σ => f0 σ * (fL σ * fR σ) := by
      funext σ
      exact ind_of_iff3 (fill_succ_iff D (seedVal Q x0 m σ) a r y z p)
    -- dependence sets
    have hdep0 : DependsOn f0 {j : Fin (2 ^ m) | j.val + 1 = c} := by
      intro σ σ' h
      simp only [hf0]
      rw [seedVal_congr x0 m fun j hj => h j hj]
    have hdepL : DependsOn fL {j : Fin (2 ^ m) | a < j.val + 1 ∧ j.val + 1 < c} :=
      bridge_dependsOn x0 m a r y (p c) p _ fun j h1 h3 => ⟨h1, h3⟩
    have hdepR : DependsOn fR {j : Fin (2 ^ m) | ¬ (a < j.val + 1 ∧ j.val + 1 < c)} :=
      bridge_dependsOn x0 m c r (p c) z p _ fun j h1 h3 => by
        show ¬ (a < j.val + 1 ∧ j.val + 1 < c); omega
    have hdepLR : DependsOn (fun σ => fL σ * fR σ) {j : Fin (2 ^ m) | ¬ (j.val + 1 = c)} := by
      intro σ σ' h
      have e1 : fL σ = fL σ' := bridge_dependsOn x0 m a r y (p c) p
        {j : Fin (2 ^ m) | ¬ (j.val + 1 = c)} (fun j h1 h3 => by
          show ¬ (j.val + 1 = c); omega) h
      have e2 : fR σ = fR σ' := bridge_dependsOn x0 m c r (p c) z p
        {j : Fin (2 ^ m) | ¬ (j.val + 1 = c)} (fun j h1 h3 => by
          show ¬ (j.val + 1 = c); omega) h
      simp only [e1, e2]
    rw [hfun, pexp_mul_of_dependsOn hμ1 (fun j : Fin (2 ^ m) => j.val + 1 = c) hdep0 hdepLR,
      pexp_mul_of_dependsOn hμ1 (fun j : Fin (2 ^ m) => a < j.val + 1 ∧ j.val + 1 < c)
        hdepL hdepR]
    -- the midpoint factor
    have hc0 : (⟨c - 1, by omega⟩ : Fin (2 ^ m)).val + 1 = c := by simp; omega
    have hmid : pexp (seedLaw Q x0 m) f0 = condLaw Q a r (y, z) (p c) := by
      rw [hf0, pexp_dec hQ hQ1 x0 m ⟨c - 1, by omega⟩ hc0, hc, fam_mid x0 m ha hm]
    rw [hmid]
    have hL := ih a y (p c) p har (by omega)
    have hR := ih c (p c) z p har' (by omega)
    have hK := kprod_mul_condLaw hQ a r y z (p c)
    calc kprod Q a (2 ^ (r + 1)) y z
          * (condLaw Q a r (y, z) (p c) * (pexp (seedLaw Q x0 m) fL * pexp (seedLaw Q x0 m) fR))
        = (kprod Q a (2 ^ (r + 1)) y z * condLaw Q a r (y, z) (p c))
          * pexp (seedLaw Q x0 m) fL * pexp (seedLaw Q x0 m) fR := by ring
      _ = (kprod Q a (2 ^ r) y (p c) * pexp (seedLaw Q x0 m) fL)
          * (kprod Q c (2 ^ r) (p c) z * pexp (seedLaw Q x0 m) fR) := by rw [hK, ← hc]; ring
      _ = ((if p a = y ∧ p c = p c then 1 else 0) * pathW Q a (2 ^ r) p)
          * ((if p c = p c ∧ p (c + 2 ^ r) = z then 1 else 0) * pathW Q c (2 ^ r) p) := by
          rw [hL, hR]
      _ = (if p a = y ∧ p (a + 2 ^ (r + 1)) = z then 1 else 0) * pathW Q a (2 ^ (r + 1)) p := by
          rw [show a + 2 ^ (r + 1) = c + 2 ^ r by omega,
            show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by omega, pathW_add, ← hc]
          by_cases h1 : p a = y <;> by_cases h3 : p (c + 2 ^ r) = z <;> simp [h1, h3]

include hQ1 in
/-- **Pushforward theorem.** The product seed law pushed forward under `decodePath` is the path
law of the chain on `[0, 2^m]`. -/
theorem seed_path_law (p : ℕ → α) :
    pexp (seedLaw Q x0 m)
        (fun σ => if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i then (1 : ℝ) else 0)
      = (if p 0 = x0 then 1 else 0) * pathW Q 0 (2 ^ m) p := by
  have hμ1 := sum_seedLaw (Q := Q) x0 m
  have hp : 0 < 2 ^ m := by positivity
  set fT : SeedVec Q x0 m → ℝ :=
    fun σ => if dec Q x0 m (2 ^ m) x0 x0 (seedVal Q x0 m σ (2 ^ m)) = p (2 ^ m) then 1 else 0 with hfT
  set fB : SeedVec Q x0 m → ℝ := fun σ => if ∀ i ≤ 2 ^ m,
      fill (dec Q x0 m) (seedVal Q x0 m σ) 0 m x0 (p (2 ^ m)) (0 + i) = p (0 + i) then 1 else 0 with hfB
  have hfun : (fun σ : SeedVec Q x0 m =>
      if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i then (1 : ℝ) else 0)
      = fun σ => fT σ * fB σ := by
    funext σ
    refine ind_of_iff2 ?_
    unfold decodePath
    constructor
    · intro H
      have hT : dec Q x0 m (2 ^ m) x0 x0 (seedVal Q x0 m σ (2 ^ m)) = p (2 ^ m) := by
        have := H (2 ^ m) le_rfl
        rw [show 2 ^ m = 0 + 2 ^ m by omega, fill_right] at this
        rwa [zero_add] at this
      refine ⟨hT, fun i hi => ?_⟩
      rw [zero_add, ← hT]
      exact H i hi
    · rintro ⟨hT, H⟩ i hi
      rw [hT]
      simpa using H i hi
  have hdepT : DependsOn fT {j : Fin (2 ^ m) | j.val + 1 = 2 ^ m} := by
    intro σ σ' h
    simp only [hfT]
    rw [seedVal_congr x0 m fun j hj => h j hj]
  have hdepB : DependsOn fB {j : Fin (2 ^ m) | ¬ (j.val + 1 = 2 ^ m)} :=
    bridge_dependsOn x0 m 0 m x0 (p (2 ^ m)) p _ fun j h1 h3 => by
      show ¬ (j.val + 1 = 2 ^ m); omega
  rw [hfun, pexp_mul_of_dependsOn hμ1 (fun j : Fin (2 ^ m) => j.val + 1 = 2 ^ m) hdepT hdepB]
  have hT : pexp (seedLaw Q x0 m) fT = kprod Q 0 (2 ^ m) x0 (p (2 ^ m)) := by
    rw [hfT, pexp_dec hQ hQ1 x0 m ⟨2 ^ m - 1, by omega⟩ (by simp; omega), fam_top]
  rw [hT, bridge_law hQ hQ1 x0 m m 0 x0 (p (2 ^ m)) p (dvd_zero _) (by omega)]
  simp

include hQ1 in
/-- Every seed vector decodes to a path of positive probability. -/
theorem pathW_decodePath_pos (σ : SeedVec Q x0 m) :
    0 < pathW Q 0 (2 ^ m) (decodePath Q x0 m σ) := by
  have h := seed_path_law hQ hQ1 x0 m (decodePath Q x0 m σ)
  have h0 : decodePath Q x0 m σ 0 = x0 := fill_left _ _ m 0 _ _
  rw [if_pos h0, one_mul] at h
  rw [← h]
  have hpos : 0 < pmass (seedLaw Q x0 m) σ := pmass_pos (seedLaw_pos x0 m) σ
  unfold pexp
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun σ' => pmass (seedLaw Q x0 m) σ' *
    (if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ' i = decodePath Q x0 m σ i then (1 : ℝ) else 0))
    (fun σ' _ => mul_nonneg (pmass_nonneg (fun j b => (seedLaw_pos x0 m j b).le) σ')
      (by split_ifs <;> norm_num)) (mem_univ σ))
  simp only [implies_true, if_true, mul_one]
  exact hpos

include hQ1 in
/-- **Deterministic stays are invisible.** If every step from time `t ≤ 2^m` on is a stay, the
decoded path on `[0, t]` has the law of the first `t` steps of the chain. -/
theorem seed_prefix_law {t : ℕ} (ht : t ≤ 2 ^ m)
    (hstay : ∀ i, t ≤ i → ∀ x y, Q i x y = if x = y then 1 else 0) (p : ℕ → α) :
    pexp (seedLaw Q x0 m)
        (fun σ => if ∀ i ≤ t, decodePath Q x0 m σ i = p i then (1 : ℝ) else 0)
      = (if p 0 = x0 then 1 else 0) * pathW Q 0 t p := by
  -- decoded paths are constant after `t`
  have hconst : ∀ σ : SeedVec Q x0 m, ∀ k, t + k ≤ 2 ^ m →
      decodePath Q x0 m σ (t + k) = decodePath Q x0 m σ t := by
    intro σ k
    have hpos := pathW_decodePath_pos hQ hQ1 x0 m σ
    have hfac : ∀ i < 2 ^ m, Q i (decodePath Q x0 m σ i) (decodePath Q x0 m σ (i + 1)) ≠ 0 := by
      intro i hi
      have := Finset.prod_ne_zero_iff.mp (ne_of_gt hpos) i (mem_range.mpr hi)
      simpa using this
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 := hfac (t + k) (by omega)
      rw [hstay (t + k) (by omega)] at h1
      have h2 : decodePath Q x0 m σ (t + k) = decodePath Q x0 m σ (t + k + 1) := by
        by_contra hne; exact h1 (if_neg hne)
      rw [← Nat.add_assoc, ← h2, ih (by omega)]
  set p' : ℕ → α := fun i => p (min i t) with hp'
  have hfun : (fun σ : SeedVec Q x0 m =>
      if ∀ i ≤ t, decodePath Q x0 m σ i = p i then (1 : ℝ) else 0)
      = fun σ => if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p' i then (1 : ℝ) else 0 := by
    funext σ
    have hiff : (∀ i ≤ t, decodePath Q x0 m σ i = p i)
        ↔ (∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p' i) := by
      constructor
      · intro H i hi
        by_cases hit : i ≤ t
        · rw [hp']; simp only [min_eq_left hit]; exact H i hit
        · have := hconst σ (i - t) (by omega)
          rw [show t + (i - t) = i by omega] at this
          rw [this, hp']
          simp only [min_eq_right (show t ≤ i by omega)]
          exact H t le_rfl
      · intro H i hi
        have := H i (by omega)
        rw [this, hp']; simp only [min_eq_left hi]
    simp only [hiff]
  rw [hfun, seed_path_law hQ hQ1 x0 m p']
  have h0 : p' 0 = p 0 := by simp [hp']
  rw [h0, show 2 ^ m = t + (2 ^ m - t) by omega, pathW_add]
  have hA : pathW Q 0 t p' = pathW Q 0 t p := by
    unfold pathW
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [hp', zero_add, min_eq_left hi'.le, min_eq_left (show i + 1 ≤ t by omega)]
  have hB : pathW Q (0 + t) (2 ^ m - t) p' = 1 := by
    unfold pathW
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hstay _ (by omega)]
    simp only [hp', min_eq_right (show t ≤ 0 + t + i by omega),
      min_eq_right (show t ≤ 0 + t + i + 1 by omega), if_true]
  rw [hA, hB, mul_one]

end Props

end CriticalCounting.Seeds
