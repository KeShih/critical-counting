import CriticalCounting.HardCore.Forecast.PositiveStack
import CriticalCounting.HardCore.Forecast.RawRowTrial

/-!
# Empty-spike projection of a physical column (D.3 → E)

The input is an integrated estimate on the plus column at the empty
unit vector. It includes **all** outputs up to order k, for every external
word, including a fresh word of a type already active in the output.
Projection onto size-k outputs omitting that type takes place only after
integration. The output is (I) of order q=k+1 with the exact factor α²/q².

This does not prove the physical column estimate (U14). The start, prior
and raw child map must be the same on its two sides. No survival or
chronological conditioning is allowed in the raw charge.

Integration notes (review). Scope: a graph-free, exact formalisation of the final step of the paper's proof of (I) (Appendix E). The physical column estimate (U14) is applied to the plus lift at the empty unit vector, only outputs T of size q−1 not containing the external index are kept, and each q-set is counted q times, with c_q²/c_{q−1}² = α²/q. For any finite product law μ (nonnegative, normalised) and Compatible f, Z (equality needed only on positive-mass atoms, and only for j ∉ T): top_row_le gives (k+1)²·PositiveStack.top μ α (k+1) f ≤ α²·columnCost μ α k Z. Here columnCost = Σ_j E_{a~μ_j} energy(plus c (Z j a) δ_∅) over |A| ≤ k. It is U14's ∫‖Z u‖² dχ at u = δ_∅ with dχ = Σ_j Pr_j, and it includes fresh words of types already active. raw_top is the prefix-summed form Σ_p d^{-|p|} top_{k+1}(Y_p) ≤ α²W/(k+1)² under the uncut uniform-slot raw child map, matching the paper's Σ_p P(p) form of (I). root_top and root_union give the root term only. For that conclusion n = 0 suffices, and then the statement is top_row_le at s, so the trial form adds nothing at the root. compatible_union discharges Compatible for unionField/unionChange with any deterministic prior inside F. This closes the 'U14 ⇒ (I)' projection step of the order induction, abstractly. Intended use, not yet written in Lean: with J = erasures P s t r (rep c), μ = passing P s t r E c, q = k−1 and F(U) = stAngle(kill U st), probe J (some st) is definitionally unionField J F. root_union then yields PhysicalRoots.RootCap with W = α²K, discarding 1/k², from a grade-(k−1) column bound K at that restarted root. Still open: the column bound hcol (U14 at δ_∅) at every required start, prior and score level, with K = L^{O(1)} independent of m and monotone in α (columnCost is nondecreasing in α, so choosing α last is not circular). Proving it is the physical D.3 argument: the order induction (I) at lower orders for the lifted stack, (U13), (H1)–(H2), (U15)–(U19) and the prefix-density telescope. This file derives no full forecast inequality, does not derive U14, and makes no end-to-end claim. There is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-raw-spike (sha256 099c09dc...; lint fixes: one <;>, two omit lines); rechecked here.
-/

noncomputable section

open Finset

namespace CriticalCounting.ForecastSwap.RawSpike

open Seeds Triangular RawRowTrial

variable {m k d : ℕ} {Ω : Fin m → Type*} {α W : ℝ} {S : Type*}

abbrev External (Ω : Fin m → Type*) := ∀ j, Ω j → Vertex Ω

/-- A marked type is omitted from the live output indices. -/
def retained (k : ℕ) (j : Fin m) :=
  ((univ : Finset (Fin m)).powersetCard k).filter fun T => j ∉ T

/-- Each (k+1)-set occurs once for each of its k+1 elements. No
restriction k<m is needed; the empty cases are literal empty sums. -/
theorem designated_count (k : ℕ) (X : Finset (Fin m) → ℝ) :
    ∑ j, ∑ T ∈ retained k j, X (insert j T) =
      ((k : ℝ)+1) * ∑ Q ∈ (univ : Finset (Fin m)).powersetCard (k+1), X Q := by
  let U := (univ : Finset (Fin m)).powersetCard (k+1)
  calc
    _ = ∑ j, ∑ Q ∈ U.filter (fun Q => j ∈ Q), X Q := by
      refine sum_congr rfl fun j _ => ?_
      refine sum_nbij' (fun T => insert j T) (fun Q => Q.erase j) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨ht,hj⟩ := mem_filter.1 hT
        exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by
          rw [card_insert_of_notMem hj, (mem_powersetCard.1 ht).2]⟩, mem_insert_self _ _⟩
      · intro Q hQ
        obtain ⟨hQ,hj⟩ := mem_filter.1 hQ
        exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by
          rw [card_erase_of_mem hj, (mem_powersetCard.1 hQ).2, Nat.add_sub_cancel]⟩,
          notMem_erase _ _⟩
      · intro T hT; exact erase_insert (mem_filter.1 hT).2
      · intro Q hQ; exact insert_erase (mem_filter.1 hQ).2
      · intro _ _; rfl
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun Q hQ => ?_
      have he : (univ.filter fun j => j ∈ Q) = Q := by ext; simp
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, (mem_powersetCard.1 hQ).2]
      rw [Nat.cast_add, Nat.cast_one]

/-- The second factor 1/(k+1) is furnished by the squared weight. -/
theorem weight_shift (α : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * weight α (k+1)^2 = α^2 * weight α k^2 := by
  rw [weight_sq, weight_sq, Nat.factorial_succ, pow_succ]
  push_cast
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  field_simp
  ring

variable [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ} {f : Vertex Ω} {Z : External Ω}

/-- Compatibility is needed only on supported latent/fresh draws, and
only when j is absent from T. This is not a restriction on which
components of the externally tested column are included in the cost. -/
def Compatible (μ : ∀ i, Ω i → ℝ) (f : Vertex Ω) (Z : External Ω) : Prop :=
  ∀ (j : Fin m) (z x : Vec Ω), 0 < pmass μ z → 0 < pmass μ x →
    ∀ T : Finset (Fin m), j ∉ T →
      Z j (z j) T x = f (insert j T) (keep {j} z x) - f T (keep {j} z x)

/-- The full plus-column energy, summed rather than averaged over types. -/
def columnCost (μ : ∀ i, Ω i → ℝ) (α : ℝ) (k : ℕ) (Z : External Ω) : ℝ :=
  ∑ j, ∑ a, μ j a *
    energy μ (PositiveStack.cuts m k) (plus (weight α) (Z j a) (spike Ω))

omit [∀ i, Fintype (Ω i)] in
private lemma designated_diff (hc : Compatible μ f Z)
    {j : Fin m} {T : Finset (Fin m)} (hj : j ∉ T)
    {z x : Vec Ω} (hz : 0 < pmass μ z) (hx : 0 < pmass μ x) :
    diff (Z j (z j)) T ∅ x = diff f (insert j T) ∅ (keep {j} z x) := by
  rw [diff_insert f hj]
  unfold diff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun I hI => ?_
  have hi := notMem_mono (mem_powerset.1 hI) hj
  simp only [insert_union, empty_union, hc j z x hz hx I hi, mul_sub]

/-- Replace the designated latent coordinate by an independent replica.
Coordinates of all other types keep their original product law. -/
theorem designated_energy (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hc : Compatible μ f Z) (α : ℝ) {j : Fin m} {T : Finset (Fin m)}
    (hT : T ∈ retained k j) :
    pexp μ (fun y => (weight α k * diff f (insert j T) ∅ y)^2) =
      ∑ a, μ j a * pexp μ (fun x => (plus (weight α) (Z j a) (spike Ω) T x)^2) := by
  obtain ⟨ht,hj⟩ := mem_filter.1 hT
  have hk := (mem_powersetCard.1 ht).2
  let X := fun y => (weight α k * diff f (insert j T) ∅ y)^2
  let B := fun a => pexp μ (fun x => (plus (weight α) (Z j a) (spike Ω) T x)^2)
  calc
    _ = pexp μ (fun z => fresh μ {j} z X) := (fresh_law h1 {j} X).symm
    _ = pexp μ (fun z => B (z j)) := by
      unfold B fresh pexp
      refine sum_congr rfl fun z _ => ?_
      rcases (pmass_nonneg hμ z).eq_or_lt with hz | hz
      · rw [← hz, zero_mul, zero_mul]
      refine congrArg (pmass μ z * ·) (sum_congr rfl fun x _ => ?_)
      rcases (pmass_nonneg hμ x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      simp only [X, plus_spike, hk, designated_diff hc hj hz hx]
    _ = _ := pexp_coord h1 j B

/-- Throw away the other outputs only now, by nonnegativity. -/
theorem projection_le (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hc : Compatible μ f Z) (α : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * (∑ Q ∈ (univ : Finset (Fin m)).powersetCard (k+1),
      pexp μ (fun y => (weight α k * diff f Q ∅ y)^2)) ≤ columnCost μ α k Z := by
  rw [← designated_count]
  unfold columnCost
  refine sum_le_sum fun j _ => ?_
  calc
    _ = ∑ T ∈ retained k j, ∑ a, μ j a *
        pexp μ (fun x => (plus (weight α) (Z j a) (spike Ω) T x)^2) :=
          sum_congr rfl fun T hT => designated_energy hμ h1 hc α hT
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hμ j a)
      unfold energy total
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro T hT
        exact mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 (mem_filter.1 hT).1).2.le⟩
      · intro T _ _
        exact sum_nonneg fun x _ => mul_nonneg (pmass_nonneg hμ x) (sq_nonneg _)

/-- A single raw row, before summing any prefixes. -/
theorem top_row_le (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hc : Compatible μ f Z) (α : ℝ) (k : ℕ) :
    ((k:ℝ)+1)^2 * PositiveStack.top μ α (k+1) f ≤ α^2 * columnCost μ α k Z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (projection_le hμ h1 hc α k) (sq_nonneg α))
  apply le_of_eq
  unfold PositiveStack.top pexp
  simp only [mul_sum]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun y _ => ?_
  rw [mul_pow, mul_pow]
  calc
    _ = (((k:ℝ)+1) * weight α (k+1)^2) *
      (((k:ℝ)+1) * pmass μ y * diff f Q ∅ y ^ 2) := by ring
    _ = _ := by rw [weight_shift]; ring

private lemma raw_scalar (child : S → Fin d → S) (r : ℝ) (g : S → ℝ)
    (n : ℕ) (s : S) :
    raw child (fun t => r * g t) n s = r * raw child g n s := by
  induction n generalizing s with
  | zero => simp [raw]
  | succ n ih => simp only [raw, ih, AngularLoss.slotAvg_mul, mul_add]

/-- Integrated (U14) at the empty spike implies the exact raw (I)
at order k+1. Zero-order output and m<k+1 need no exceptions. -/
theorem raw_top (child : S → Fin d → S)
    (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    {Y : S → Vertex Ω} {E : S → External Ω} (hc : ∀ t, Compatible μ (Y t) (E t))
    {n : ℕ} {s : S}
    (hcol : raw child (fun t => columnCost μ α k (E t)) n s ≤ W) :
    raw child (fun t => PositiveStack.top μ α (k+1) (Y t)) n s ≤
      α^2 * W / ((k:ℝ)+1)^2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcol (sq_nonneg α))
  rw [← raw_scalar, ← raw_scalar]
  exact raw_mono child (fun t => top_row_le hμ h1 (hc t) α k) n s

/-- Pass to the tested root, of raw mass one. The premise must hold
with that very root as the start; n+1 ensures the root was included. -/
theorem root_top (child : S → Fin d → S)
    (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    {Y : S → Vertex Ω} {E : S → External Ω} (hc : ∀ t, Compatible μ (Y t) (E t))
    {n : ℕ} {s : S}
    (hcol : raw child (fun t => columnCost μ α k (E t)) (n+1) s ≤ W) :
    PositiveStack.top μ α (k+1) (Y s) ≤ α^2 * W / ((k:ℝ)+1)^2 := by
  refine root_bound child ?_ n s (raw_top child hμ h1 hc hcol)
  intro t
  exact sum_nonneg fun _ _ => sum_nonneg fun y _ =>
    mul_nonneg (pmass_nonneg hμ y) (sq_nonneg _)

section Erasure

variable {β : Type*} [DecidableEq β]

/-- A symbol reading only the union of activated latent emissions. The
function F may already include an arbitrary deterministic prior. -/
def unionField (J : ∀ j, Ω j → Finset β) (F : Finset β → ℝ) : Vertex Ω :=
  fun T x => F (T.biUnion fun i => J i (x i))

/-- Adding a genuinely fresh emission, including when j ∈ T. -/
def unionChange (J : ∀ j, Ω j → Finset β) (F : Finset β → ℝ) : External Ω :=
  fun j a T x => F (J j a ∪ T.biUnion (fun i => J i (x i))) - unionField J F T x

omit [∀ i, Fintype (Ω i)] in
theorem compatible_union (μ : ∀ i, Ω i → ℝ) (J : ∀ j, Ω j → Finset β)
    (F : Finset β → ℝ) : Compatible μ (unionField J F) (unionChange J F) := by
  intro j z x _ _ T hj
  have he : T.biUnion (fun i => J i (keep {j} z x i)) =
      T.biUnion (fun i => J i (x i)) := by
    refine biUnion_congr rfl fun i hi => ?_
    have h : i ≠ j := by rintro rfl; exact hj hi
    simp [keep, h]
  simp only [unionChange, unionField, biUnion_insert, he]
  simp [keep]

/-- Actual fixed-prior erasure fields, without any compatibility premise. -/
theorem root_union (child : S → Fin d → S)
    (hμ : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (J : ∀ j, Ω j → Finset β) (F : S → Finset β → ℝ) {n : ℕ} {s : S}
    (hcol : raw child (fun t => columnCost μ α k (unionChange J (F t))) (n+1) s ≤ W) :
    PositiveStack.top μ α (k+1) (unionField J (F s)) ≤ α^2 * W / ((k:ℝ)+1)^2 :=
  root_top child hμ h1 (fun t => compatible_union μ J (F t)) hcol

end Erasure

end CriticalCounting.ForecastSwap.RawSpike
