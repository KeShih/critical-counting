import CriticalCounting.Walks.Ising.Lists

/-!
# Walks/Ising/Gram: the Gram matrix of signed lists in `L²(µ_h)` (§2.1, "Compression")

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1.

> **Compression.** Let `µ_h` be the law of the set consisting of `x` and the first `h−1` arrivals
> of the raw `Q`-walk starting on `b₀`. Count that dart as the first arrival when one is needed.
> Allow repeats and keep only surviving prefixes, without renormalizing. Each list has norm at
> most one in `L²(µ_h)` with Euclidean dart coordinates. For an inner product only matching darts
> contribute. Their common head must be hit and all earlier heads in both lists avoided.
> Subtract two ordinary Markov probabilities of avoidance, one with the common head also
> forbidden. Multiply by the two signs. Thus the Gram matrix in Lemma 1.1 is computable.

## Definitions (computable, over any commutative ring; the algorithm uses `ℚ`)

* `avoidAux N H k a`: the raw mass of `k` more turns from the dart `a` whose new heads all avoid
  `H` (a dynamic program over darts).
* `avoidMass N x b₀ h H = µ_h({S : S ∩ H = ∅})`: `0` for `h = 0`, `[x ∉ H]` for `h = 1`, and
  `[x, head b₀ ∉ H] · avoidAux N H (h−2) b₀` for `h ≥ 2`.
* `terms N seen L`: the items of `L` with the set of heads strictly before them.
* `gram N x b₀ h L₁ L₂ = ∑_{items (a,s,H₁) of L₁} ∑_{items (a',t,H₂) of L₂} [a = a'] s t
  (avoidMass (H₁ ∪ H₂) − avoidMass (H₁ ∪ H₂ ∪ {head a}))`.

## Main results

* `avoidMass_eq`: `avoidMass N x b₀ h H = ∑_S µ_h(S) [Disjoint S H]` (real networks).
* `gram_eq`: `gram N x b₀ h L₁ L₂ = ∑_S µ_h(S) ∑_e ans N L₁ S e · ans N L₂ S e` (real networks).
* `cast_gram`: for a rational network, the cast of `gram N …` is `gram (N.map (↑)) …`;
  `cast_gram_eq` combines the two.
* `setLaw_nonneg`, `sum_setLaw_le_one`: `µ_h` is a sub-probability law (for `Q ≥ 0` and row sums
  at most one).
* The dynamic program, tabulated: `avoidTab` stores the avoidance vector of every step over a list
  `ds` of all darts; `fetch_avoidTab`, `avoidMassDP_eq`, `gramDP_eq` (`gramDP = gram` when every
  dart is in `ds`).

## Deviations

* The Gram formula sums over all pairs of *positions* with the same dart (not only over first
  occurrences): a position preceded by an item with the same head contributes zero automatically,
  so no "first occurrences retained" hypothesis is needed.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

namespace Lists

variable {V D 𝕜 : Type*} [DecidableEq V] [Fintype D] [DecidableEq D]

/-! ### Definitions -/

section Defs

variable [CommRing 𝕜]

/-- The raw mass of `k` more turns from the dart `a` with every new head outside `H`. -/
def avoidAux (N : TurnNet V D 𝕜) (H : Finset V) : ℕ → D → 𝕜
  | 0, _ => 1
  | k + 1, a => ∑ b, N.Q a b * (if N.head b ∈ H then 0 else avoidAux N H k b)

/-- `µ_h({S : S ∩ H = ∅})`, the mass of the sets avoiding `H`. -/
def avoidMass (N : TurnNet V D 𝕜) (x : V) (b₀ : D) : ℕ → Finset V → 𝕜
  | 0, _ => 0
  | 1, H => if x ∈ H then 0 else 1
  | k + 2, H => if x ∈ H ∨ N.head b₀ ∈ H then 0 else avoidAux N H k b₀

/-- The sign `±1` in a ring. -/
def sgnK (σ : Bool) : 𝕜 := if σ then 1 else -1

/-- The items of a list together with the set of heads strictly before them (starting from
`seen`). -/
def terms (N : TurnNet V D 𝕜) : Finset V → SList D → List (D × Bool × Finset V)
  | _, [] => []
  | seen, (a, σ) :: L => (a, σ, seen) :: terms N (insert (N.head a) seen) L

/-- The contribution of a pair of positions. -/
def gramTerm (N : TurnNet V D 𝕜) (x : V) (b₀ : D) (h : ℕ) (t₁ t₂ : D × Bool × Finset V) : 𝕜 :=
  if t₁.1 = t₂.1 then
    sgnK t₁.2.1 * sgnK t₂.2.1 * (avoidMass N x b₀ h (t₁.2.2 ∪ t₂.2.2) -
      avoidMass N x b₀ h (insert (N.head t₁.1) (t₁.2.2 ∪ t₂.2.2)))
  else 0

/-- **The Gram matrix** of two signed lists in `L²(µ_h)` (Euclidean dart coordinates). -/
def gram (N : TurnNet V D 𝕜) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) : 𝕜 :=
  ((terms N ∅ L₁).map fun t₁ => ((terms N ∅ L₂).map fun t₂ => gramTerm N x b₀ h t₁ t₂).sum).sum

/-! #### The tabulated dynamic program

`avoidAux` is the specification; evaluated naively it branches over all darts at every step.
`avoidTab` stores the avoidance vector after each step as an association list over a list `ds`
of all darts, so step `k + 1` reads step `k` from the stored list (`O(k · |D|²)` arithmetic
operations for `k` steps). -/

/-- Look up the value stored for the dart `a` (first match), `dflt` if absent. -/
def fetch {α : Type*} (dflt : α) : List (D × α) → D → α
  | [], _ => dflt
  | (b, y) :: T, a => if a = b then y else fetch dflt T a

/-- The avoidance vectors of `avoidAux`, stored over the darts `ds`. -/
def avoidTab (N : TurnNet V D 𝕜) (H : Finset V) (ds : List D) : ℕ → List (D × 𝕜)
  | 0 => ds.map fun a => (a, 1)
  | k + 1 =>
    let T := avoidTab N H ds k
    ds.map fun a => (a, ∑ b, N.Q a b * (if N.head b ∈ H then 0 else fetch 0 T b))

/-- `avoidMass` computed with the stored dynamic program. -/
def avoidMassDP (N : TurnNet V D 𝕜) (ds : List D) (x : V) (b₀ : D) : ℕ → Finset V → 𝕜
  | 0, _ => 0
  | 1, H => if x ∈ H then 0 else 1
  | k + 2, H => if x ∈ H ∨ N.head b₀ ∈ H then 0 else fetch 0 (avoidTab N H ds k) b₀

/-- `gram` computed with the stored dynamic program. -/
def gramDP (N : TurnNet V D 𝕜) (ds : List D) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) : 𝕜 :=
  ((terms N ∅ L₁).map fun t₁ => ((terms N ∅ L₂).map fun t₂ =>
    if t₁.1 = t₂.1 then
      sgnK t₁.2.1 * sgnK t₂.2.1 * (avoidMassDP N ds x b₀ h (t₁.2.2 ∪ t₂.2.2) -
        avoidMassDP N ds x b₀ h (insert (N.head t₁.1) (t₁.2.2 ∪ t₂.2.2)))
    else 0).sum).sum

theorem fetch_map {α : Type*} (dflt : α) (ds : List D) (g : D → α) {a : D} (ha : a ∈ ds) :
    fetch dflt (ds.map fun b => (b, g b)) a = g a := by
  induction ds with
  | nil => simp at ha
  | cons b ds ih =>
    simp only [List.map_cons, fetch]
    split_ifs with hab
    · rw [hab]
    · exact ih ((List.mem_cons.1 ha).resolve_left hab)

theorem fetch_avoidTab (N : TurnNet V D 𝕜) (H : Finset V) {ds : List D} (hds : ∀ b, b ∈ ds)
    (k : ℕ) (a : D) : fetch 0 (avoidTab N H ds k) a = avoidAux N H k a := by
  induction k generalizing a with
  | zero => simp only [avoidTab, avoidAux]; exact fetch_map _ ds (fun _ => (1 : 𝕜)) (hds a)
  | succ k ih =>
    simp only [avoidTab, avoidAux]
    rw [fetch_map _ ds _ (hds a)]
    simp only [ih]

theorem avoidMassDP_eq (N : TurnNet V D 𝕜) {ds : List D} (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D)
    (h : ℕ) (H : Finset V) : avoidMassDP N ds x b₀ h H = avoidMass N x b₀ h H := by
  match h with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => simp only [avoidMassDP, avoidMass, fetch_avoidTab N H hds]

/-- The tabulated Gram matrix equals the specification `gram`. -/
theorem gramDP_eq (N : TurnNet V D 𝕜) {ds : List D} (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D)
    (h : ℕ) (L₁ L₂ : SList D) : gramDP N ds x b₀ h L₁ L₂ = gram N x b₀ h L₁ L₂ := by
  simp only [gramDP, gram, gramTerm, avoidMassDP_eq N hds]

end Defs

/-! ### Casting a rational network -/

section Cast

lemma cast_avoidAux (N : TurnNet V D ℚ) (H : Finset V) (k : ℕ) (a : D) :
    ((avoidAux N H k a : ℚ) : ℝ) = avoidAux (N.map ((↑) : ℚ → ℝ)) H k a := by
  induction k generalizing a with
  | zero => simp [avoidAux]
  | succ k ih =>
    simp only [avoidAux, Rat.cast_sum, Rat.cast_mul, TurnNet.map_Q, TurnNet.map_head]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    by_cases hb : N.head b ∈ H <;> simp [hb, ih]

lemma cast_avoidMass (N : TurnNet V D ℚ) (x : V) (b₀ : D) (h : ℕ) (H : Finset V) :
    ((avoidMass N x b₀ h H : ℚ) : ℝ) = avoidMass (N.map ((↑) : ℚ → ℝ)) x b₀ h H := by
  match h with
  | 0 => simp [avoidMass]
  | 1 => simp only [avoidMass]; split_ifs <;> simp
  | k + 2 =>
    simp only [avoidMass, TurnNet.map_head]
    by_cases hc : x ∈ H ∨ N.head b₀ ∈ H
    · simp only [hc, if_true, Rat.cast_zero]
    · simp only [hc, if_false]
      exact cast_avoidAux N H k b₀

lemma terms_map {𝕜' : Type*} (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') (seen : Finset V) (L : SList D) :
    terms (N.map f) seen L = terms N seen L := by
  induction L generalizing seen with
  | nil => rfl
  | cons p L ih => obtain ⟨a, σ⟩ := p; simp only [terms, TurnNet.map_head, ih]

lemma cast_sgnK (σ : Bool) : ((sgnK σ : ℚ) : ℝ) = sgnK σ := by cases σ <;> simp [sgnK]

lemma cast_gram (N : TurnNet V D ℚ) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) :
    ((gram N x b₀ h L₁ L₂ : ℚ) : ℝ) = gram (N.map ((↑) : ℚ → ℝ)) x b₀ h L₁ L₂ := by
  simp only [gram, Rat.cast_list_sum, List.map_map, terms_map]
  congr 1
  refine List.map_congr_left fun t₁ _ => ?_
  simp only [Function.comp_apply, Rat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t₂ _ => ?_
  simp only [Function.comp_apply, gramTerm, TurnNet.map_head]
  split_ifs
  · simp [cast_sgnK, cast_avoidMass]
  · simp

end Cast

/-! ### Avoidance masses of `µ_h` -/

section Real

variable [Fintype V]

lemma sum_setLawAux_disjoint (N : TurnNet V D ℝ) (H : Finset V) (k : ℕ) :
    ∀ (a : D) (S : Finset V),
      ∑ S', N.setLawAux k a S S' * (if Disjoint S' H then 1 else 0) =
        if Disjoint S H then avoidAux N H k a else 0 := by
  induction k with
  | zero =>
    intro a S
    simp only [TurnNet.setLawAux, avoidAux, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' univ S]
    simp
  | succ k ih =>
    intro a S
    simp only [TurnNet.setLawAux]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, Finset.disjoint_insert_left]
    split_ifs with hS
    · simp only [avoidAux]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : N.head b ∈ H <;> simp [hb, hS]
    · refine Finset.sum_eq_zero fun b _ => ?_
      simp [hS]

/-- `avoidMass` is the `µ_h`-mass of the sets avoiding `H`. -/
theorem avoidMass_eq (N : TurnNet V D ℝ) (x : V) (b₀ : D) (h : ℕ) (H : Finset V) :
    avoidMass N x b₀ h H = ∑ S, N.setLaw x b₀ h S * (if Disjoint S H then 1 else 0) := by
  match h with
  | 0 => simp [avoidMass, TurnNet.setLaw]
  | 1 =>
    simp only [avoidMass, TurnNet.setLaw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.disjoint_singleton_left]
    by_cases hx : x ∈ H <;> simp [hx]
  | k + 2 =>
    simp only [avoidMass, TurnNet.setLaw]
    rw [sum_setLawAux_disjoint]
    have : Disjoint ({x, N.head b₀} : Finset V) H ↔ x ∉ H ∧ N.head b₀ ∉ H := by
      simp [Finset.disjoint_insert_left]
    by_cases h1 : x ∈ H <;> by_cases h2 : N.head b₀ ∈ H <;> simp [h1, h2, this]

lemma setLawAux_nonneg (N : TurnNet V D ℝ) (hQ : ∀ a b, 0 ≤ N.Q a b) (k : ℕ) :
    ∀ (a : D) (S S' : Finset V), 0 ≤ N.setLawAux k a S S' := by
  induction k with
  | zero => intro a S S'; simp only [TurnNet.setLawAux]; split_ifs <;> norm_num
  | succ k ih =>
    intro a S S'
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hQ a b) (ih _ _ _)

lemma setLaw_nonneg (N : TurnNet V D ℝ) (hQ : ∀ a b, 0 ≤ N.Q a b) (x : V) (b₀ : D) (h : ℕ)
    (S : Finset V) : 0 ≤ N.setLaw x b₀ h S := by
  match h with
  | 0 => simp [TurnNet.setLaw]
  | 1 => simp only [TurnNet.setLaw]; split_ifs <;> norm_num
  | k + 2 => exact setLawAux_nonneg N hQ k _ _ _

lemma avoidAux_le_one (N : TurnNet V D ℝ) (hQ : ∀ a b, 0 ≤ N.Q a b)
    (hrow : ∀ a, ∑ b, N.Q a b ≤ 1) (H : Finset V) (k : ℕ) :
    ∀ a, 0 ≤ avoidAux N H k a ∧ avoidAux N H k a ≤ 1 := by
  induction k with
  | zero => intro a; simp [avoidAux]
  | succ k ih =>
    intro a
    simp only [avoidAux]
    constructor
    · exact Finset.sum_nonneg fun b _ => mul_nonneg (hQ a b) (by split_ifs <;> simp [ih b])
    · refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hrow a)
      refine mul_le_of_le_one_right (hQ a b) ?_
      split_ifs
      · norm_num
      · exact (ih b).2

/-- `µ_h` is a sub-probability law. -/
theorem sum_setLaw_le_one (N : TurnNet V D ℝ) (hQ : ∀ a b, 0 ≤ N.Q a b)
    (hrow : ∀ a, ∑ b, N.Q a b ≤ 1) (x : V) (b₀ : D) (h : ℕ) :
    ∑ S, N.setLaw x b₀ h S ≤ 1 := by
  have := avoidMass_eq N x b₀ h ∅
  simp only [Finset.disjoint_empty_right, if_true, mul_one] at this
  rw [← this]
  match h with
  | 0 => simp [avoidMass]
  | 1 => simp [avoidMass]
  | k + 2 => simpa [avoidMass] using (avoidAux_le_one N hQ hrow ∅ k b₀).2

/-! ### The Gram identity -/

lemma list_sum_apply {α : Type*} (l : List α) (f : α → D → ℝ) (e : D) :
    (l.map f).sum e = (l.map fun t => f t e).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih]

lemma fsum_list_sum {α ι : Type*} [Fintype ι] (l : List α) (f : α → ι → ℝ) :
    ∑ i, (l.map fun t => f t i).sum = (l.map fun t => ∑ i, f t i).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [Finset.sum_add_distrib, ih]

lemma list_sum_mul_list_sum {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → ℝ) (g : β → ℝ) :
    (l₁.map f).sum * (l₂.map g).sum =
      (l₁.map fun t₁ => (l₂.map fun t₂ => f t₁ * g t₂).sum).sum := by
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun t₁ _ => ?_
  rw [List.sum_map_mul_left]

/-- The indicator expansion of an answer: an item answers iff its head is hit and all earlier
heads are avoided. -/
lemma terms_ans (N : TurnNet V D ℝ) (L : SList D) (S : Finset V) :
    ∀ seen : Finset V,
      ((terms N seen L).map fun t =>
          if N.head t.1 ∈ S ∧ Disjoint S t.2.2 then sgn t.2.1 • Pi.single t.1 (1 : ℝ) else 0).sum
        = if Disjoint S seen then ans N L S else 0 := by
  induction L with
  | nil => intro seen; simp [terms]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    intro seen
    simp only [terms, List.map_cons, List.sum_cons, ih, Finset.disjoint_insert_right, ans_cons]
    by_cases h1 : N.head a ∈ S <;> by_cases h2 : Disjoint S seen <;> simp [h1, h2]

lemma ans_eq_terms (N : TurnNet V D ℝ) (L : SList D) (S : Finset V) :
    ans N L S = ((terms N ∅ L).map fun t =>
      if N.head t.1 ∈ S ∧ Disjoint S t.2.2 then sgn t.2.1 • Pi.single t.1 (1 : ℝ) else 0).sum := by
  rw [terms_ans]; simp

lemma sum_single_mul_single (a₁ a₂ : D) (c₁ c₂ : ℝ) :
    ∑ e, (c₁ • Pi.single a₁ (1 : ℝ) : D → ℝ) e * (c₂ • Pi.single a₂ (1 : ℝ) : D → ℝ) e =
      if a₁ = a₂ then c₁ * c₂ else 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : e = a₂ <;> by_cases h2 : e = a₁ <;> simp_all

/-- The `µ_h`-mass of the sets hitting `y` and avoiding `H`. -/
lemma sum_setLaw_hit_avoid (N : TurnNet V D ℝ) (x : V) (b₀ : D) (h : ℕ) (y : V)
    (H : Finset V) :
    ∑ S, N.setLaw x b₀ h S * (if y ∈ S ∧ Disjoint S H then 1 else 0) =
      avoidMass N x b₀ h H - avoidMass N x b₀ h (insert y H) := by
  rw [avoidMass_eq, avoidMass_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_sub]
  congr 1
  simp only [Finset.disjoint_insert_right]
  by_cases h1 : y ∈ S <;> by_cases h2 : Disjoint S H <;> simp [h1, h2]

/-- The indicator term of one position. -/
def phi (N : TurnNet V D ℝ) (S : Finset V) (t : D × Bool × Finset V) : D → ℝ :=
  if N.head t.1 ∈ S ∧ Disjoint S t.2.2 then sgn t.2.1 • Pi.single t.1 (1 : ℝ) else 0

lemma sum_phi_mul_phi (N : TurnNet V D ℝ) (S : Finset V) (t₁ t₂ : D × Bool × Finset V) :
    ∑ e, phi N S t₁ e * phi N S t₂ e =
      if t₁.1 = t₂.1 ∧ (N.head t₁.1 ∈ S ∧ Disjoint S (t₁.2.2 ∪ t₂.2.2)) then
        sgn t₁.2.1 * sgn t₂.2.1 else 0 := by
  by_cases c₁ : N.head t₁.1 ∈ S ∧ Disjoint S t₁.2.2
  · by_cases c₂ : N.head t₂.1 ∈ S ∧ Disjoint S t₂.2.2
    · simp only [phi, if_pos c₁, if_pos c₂]
      rw [sum_single_mul_single]
      have : Disjoint S (t₁.2.2 ∪ t₂.2.2) := Finset.disjoint_union_right.2 ⟨c₁.2, c₂.2⟩
      by_cases he : t₁.1 = t₂.1 <;> simp [he, c₁.1, c₂.1, this]
    · have h0 : ∀ e, phi N S t₂ e = 0 := fun e => by simp [phi, c₂]
      simp only [h0, mul_zero, Finset.sum_const_zero]
      rw [if_neg]
      rintro ⟨he, hS, hd⟩
      exact c₂ ⟨he ▸ hS, (Finset.disjoint_union_right.1 hd).2⟩
  · have h0 : ∀ e, phi N S t₁ e = 0 := fun e => by simp [phi, c₁]
    simp only [h0, zero_mul, Finset.sum_const_zero]
    rw [if_neg]
    rintro ⟨_, hS, hd⟩
    exact c₁ ⟨hS, (Finset.disjoint_union_right.1 hd).1⟩

lemma sgnK_real (σ : Bool) : (sgnK σ : ℝ) = sgn σ := rfl

/-- **The Gram identity**: `gram` is the `L²(µ_h)` inner product of the answers. -/
theorem gram_eq (N : TurnNet V D ℝ) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) :
    gram N x b₀ h L₁ L₂ = ∑ S, N.setLaw x b₀ h S * ∑ e, ans N L₁ S e * ans N L₂ S e := by
  -- pointwise expansion of the inner product of two answers
  have hpt : ∀ S, ∑ e, ans N L₁ S e * ans N L₂ S e =
      ((terms N ∅ L₁).map fun t₁ => ((terms N ∅ L₂).map fun t₂ =>
        if t₁.1 = t₂.1 ∧ (N.head t₁.1 ∈ S ∧ Disjoint S (t₁.2.2 ∪ t₂.2.2)) then
          sgn t₁.2.1 * sgn t₂.2.1 else 0).sum).sum := by
    intro S
    have e1 : ∀ L, ans N L S = ((terms N ∅ L).map fun t => phi N S t).sum :=
      fun L => ans_eq_terms N L S
    simp only [e1, list_sum_apply]
    simp_rw [list_sum_mul_list_sum]
    rw [fsum_list_sum]
    congr 1
    refine List.map_congr_left fun t₁ _ => ?_
    rw [fsum_list_sum]
    congr 1
    refine List.map_congr_left fun t₂ _ => ?_
    exact sum_phi_mul_phi N S t₁ t₂
  simp_rw [hpt, ← List.sum_map_mul_left]
  rw [fsum_list_sum]
  unfold gram
  congr 1
  refine List.map_congr_left fun t₁ _ => ?_
  rw [fsum_list_sum]
  congr 1
  refine List.map_congr_left fun t₂ _ => ?_
  rw [gramTerm, ← sum_setLaw_hit_avoid]
  split_ifs with he
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [he, true_and, sgnK_real]
    split_ifs <;> ring
  · simp [he]

/-- The Gram identity for a rational network, cast to `ℝ`. -/
theorem cast_gram_eq (N : TurnNet V D ℚ) (x : V) (b₀ : D) (h : ℕ) (L₁ L₂ : SList D) :
    ((gram N x b₀ h L₁ L₂ : ℚ) : ℝ) = ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
      ∑ e, ans N L₁ S e * ans N L₂ S e := by
  simp only [cast_gram, gram_eq, ans_map]

end Real

end Lists

end CriticalCounting.Walks.Ising
