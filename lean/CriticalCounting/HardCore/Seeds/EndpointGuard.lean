import CriticalCounting.HardCore.Seeds.Dyadic

/-!
# Small transition kernels under the original seed law

For a fixed interval [a,a+k] in the padded time axis, the sampled
kernel entry is below ξ with probability at most |α| ξ. The law of
the actual endpoints is obtained by summing full-path cylinders.
Nothing is conditioned on a positive prefix or a positive endpoint.

Integration notes (review). Status: exact and sound. small_kernel: for any finite α, any time-dependent stochastic kernel Q ≥ 0, a start o and a+k ≤ 2^b (k = 0 and padded intervals allowed), P_{seedLaw Q o b}(kprod Q a k (X_a) (X_{a+k}) < ξ) ≤ |α|·ξ for every ξ ≥ 0. This is the paper's 'state count × threshold before the endpoint is revealed' (Appendix E, step 13). The proof divides by nothing and is derived from seed_path_law alone. The event is the exact complement of ScreenedCells' hK (ξ ≤ cellKernel). Instantiation (NOT written): Q = P.padQ t, o = rootDart s, b = padExp t, a = origin r j, k = 2^(r+1). Then a+k ≤ 2^b by r : Fin b, and the bound becomes P_{nomSeedLaw}(cellKernel P s t r σ j < ξ) ≤ (|V|(d+1)+1)·ξ. A union over the cells r ≤ 2t cells then pays the endpoint-transition discard of a tag-level screen E (E c ≡ False, BranchMixed.false_tag) per level. That E, the union and the disc_r entry are not stated. The bound is a probability: the squared-error cost needs BranchMixed's 4M² factor. This closes, modulo that short glue, the 'state count × threshold' item recorded open in ScreenedCells (hK) and the endpoint-transition item in BranchMixed/RejectedTags. Still open: the low-pass discard (w_c ξ, hpass), nominalHigh, the joint multi-cell density, the profile/score bounds and the sum into discard_r. The private prefix-marginal lemmas overlap Seeds.seed_prefix_law, but they do not need its stay hypothesis. No cost model. README needs an E row. Contributed through the Dot handoff resumed-forecast-20261213/hc-endpoint-guard (source identical to the packet; the packet suggested Forecast/, placed in Seeds/).

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-endpoint-guard (sha256 91590e49...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.Seeds.EndpointGuard

open Finset
open scoped Classical

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Fintype Ω]
  (w : Ω → ℝ) (X : Ω → ℕ → α) (Q : ℕ → α → α → ℝ) (o : α)

private def restrictSum (n : ℕ) (p : ℕ → α) (F : Ω → ℝ) : ℝ :=
  ∑ ω, if ∀ i ≤ n, X ω i = p i then w ω * F ω else 0

private def prefixWeight (n : ℕ) (p : ℕ → α) : ℝ :=
  (if p 0 = o then 1 else 0) * pathW Q 0 n p

private def put (n : ℕ) (p : ℕ → α) (y : α) (i : ℕ) : α :=
  if i = n+1 then y else p i

private lemma split_sum (n : ℕ) (p : ℕ → α) (F : Ω → ℝ) :
    restrictSum w X n p F = ∑ y, restrictSum w X (n+1) (put n p y) F := by
  unfold restrictSum
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  have he (y : α) : (∀ i ≤ n+1, X ω i = put n p y i) ↔
      (∀ i ≤ n, X ω i = p i) ∧ X ω (n+1) = y := by
    constructor
    · intro h
      constructor
      · intro i hi
        have hu := h i (by omega)
        rw [put, if_neg (by omega : i ≠ n+1)] at hu
        exact hu
      · simpa [put] using h (n+1) le_rfl
    · rintro ⟨h,h'⟩ i hi
      by_cases hb : i = n+1
      · simpa [put, hb] using h'
      · simpa [put, hb] using h i (by omega)
  by_cases h : (∀ i ≤ n, X ω i = p i)
  · rw [if_pos h, sum_eq_single (X ω (n+1))]
    · rw [if_pos ((he _).mpr ⟨h,rfl⟩)]
    · intro y _ hy
      exact if_neg (fun e => hy ((he _).mp e).2.symm)
    · simp
  · rw [if_neg h]
    exact (sum_eq_zero fun y _ => if_neg (fun e => h ((he y).mp e).1)).symm

private lemma weight_next (n : ℕ) (p : ℕ → α) (y : α) :
    prefixWeight Q o (n+1) (put n p y) =
      prefixWeight Q o n p * Q n (p n) y := by
  have he : pathW Q 0 n (put n p y) = pathW Q 0 n p := by
    unfold pathW
    refine prod_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    simp only [put, zero_add, if_neg (by omega : i ≠ n+1),
      if_neg (by omega : i+1 ≠ n+1)]
  unfold prefixWeight
  rw [pathW_succ, he]
  simp [put]

variable {w X Q o} {N : ℕ}

private lemma all_prefixes (h1 : ∀ n x, ∑ y, Q n x y = 1)
    (hfull : ∀ p, restrictSum w X N p (fun _ => 1) = prefixWeight Q o N p)
    {n : ℕ} (hn : n ≤ N) :
    ∀ p, restrictSum w X n p (fun _ => 1) = prefixWeight Q o n p := by
  induction hn using Nat.decreasingInduction with
  | self => exact hfull
  | of_succ n _ ih =>
    intro p
    rw [split_sum]
    simp only [ih, weight_next, ← mul_sum, h1, mul_one]

private lemma terminal (h1 : ∀ n x, ∑ y, Q n x y = 1)
    (hfull : ∀ p, restrictSum w X N p (fun _ => 1) = prefixWeight Q o N p)
    (f : α → ℝ) (k n : ℕ) (hn : n+k ≤ N) (p : ℕ → α) :
    restrictSum w X n p (fun ω => f (X ω (n+k))) =
      prefixWeight Q o n p * ∑ y, kprod Q n k (p n) y * f y := by
  induction k generalizing n p with
  | zero =>
    have hz : (∑ y, kprod Q n 0 (p n) y * f y) = f (p n) := by simp [kprod_zero, ite_mul]
    rw [hz, Nat.add_zero]
    rw [← all_prefixes h1 hfull (by omega : n ≤ N)]
    unfold restrictSum
    rw [sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : ∀ i ≤ n, X ω i = p i
    · simp [h]
    · simp [h]
  | succ k ih =>
    have hk : n + (k+1) = n+1+k := by omega
    rw [split_sum, hk]
    have hr (y : α) : kprod Q n (k+1) (p n) y =
        ∑ z, Q n (p n) z * kprod Q (n+1) k z y := by
      rw [Nat.add_comm k 1, kprod_add]
      simp only [kprod_one]
    simp_rw [hr, sum_mul]
    conv_rhs => rw [sum_comm, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [ih (n+1) (by omega), weight_next]
    simp only [show put n p z (n+1) = z by simp [put], mul_assoc, ← mul_sum]

private lemma descend (a : ℕ) (F : Ω → ℝ) (B : ℝ)
    (h : ∀ p, restrictSum w X a p F ≤ restrictSum w X a p (fun _ => 1) * B)
    {n : ℕ} (hn : n ≤ a) :
    ∀ p, restrictSum w X n p F ≤ restrictSum w X n p (fun _ => 1) * B := by
  induction hn using Nat.decreasingInduction with
  | self => exact h
  | of_succ n _ ih =>
    intro p
    rw [split_sum, split_sum w X n p (fun _ => 1), sum_mul]
    exact sum_le_sum fun _ _ => ih _

private lemma small (hQ : ∀ i x y, 0 ≤ Q i x y)
    (h1 : ∀ i x, ∑ y, Q i x y = 1) (hstart : ∀ ω, X ω 0 = o)
    (hfull : ∀ p, restrictSum w X N p (fun _ => 1) = prefixWeight Q o N p)
    {a k : ℕ} (ha : a+k ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∑ ω, w ω * (if kprod Q a k (X ω a) (X ω (a+k)) < ξ then 1 else 0)) ≤
      Fintype.card α * ξ := by
  let F := fun ω => if kprod Q a k (X ω a) (X ω (a+k)) < ξ then (1:ℝ) else 0
  have hbound (p : ℕ → α) : restrictSum w X a p F ≤
      restrictSum w X a p (fun _ => 1) * (Fintype.card α * ξ) := by
    let g := fun z => if kprod Q a k (p a) z < ξ then (1:ℝ) else 0
    have he : restrictSum w X a p F = restrictSum w X a p (fun ω => g (X ω (a+k))) := by
      unfold restrictSum
      refine sum_congr rfl fun ω _ => ?_
      by_cases hp : ∀ i ≤ a, X ω i = p i
      · simp only [F, g, hp a le_rfl]
      · simp only [hp, if_false]
    rw [he, terminal h1 hfull g k a ha, all_prefixes h1 hfull (by omega : a ≤ N)]
    have hp : 0 ≤ prefixWeight Q o a p := by
      unfold prefixWeight
      exact mul_nonneg (by split <;> norm_num) (pathW_nonneg hQ _ _ _)
    refine mul_le_mul_of_nonneg_left ?_ hp
    calc
      _ ≤ ∑ _ : α, ξ := by
        refine sum_le_sum fun y _ => ?_
        unfold g
        split
        · rename_i h; simpa using h.le
        · simpa using hξ
      _ = _ := by simp
  have hroot := descend a F (Fintype.card α * ξ) hbound (Nat.zero_le _) (fun _ => o)
  rw [all_prefixes h1 hfull (Nat.zero_le _)] at hroot
  simpa [restrictSum, prefixWeight, pathW_zero, hstart, F] using hroot

/-- A single low-mass endpoint occurrence in the actual dyadic law,
including padded stays and intervals of length zero. -/
theorem small_kernel (hQ : ∀ i x y, 0 ≤ Q i x y)
    (h1 : ∀ i x, ∑ y, Q i x y = 1) (o : α) (b : ℕ)
    {a k : ℕ} (ha : a+k ≤ 2^b) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    pexp (seedLaw Q o b) (fun σ =>
      if kprod Q a k (decodePath Q o b σ a) (decodePath Q o b σ (a+k)) < ξ
        then 1 else 0) ≤ Fintype.card α * ξ := by
  refine small (w := pmass (seedLaw Q o b)) (X := decodePath Q o b)
    (o := o) hQ h1 ?_ ?_ ha hξ
  · intro σ
    unfold decodePath
    rw [fill_left]
  · intro p
    have ht := seed_path_law hQ h1 o b p
    simpa only [restrictSum, prefixWeight, pexp, mul_ite, mul_one, mul_zero] using ht

end CriticalCounting.Seeds.EndpointGuard
