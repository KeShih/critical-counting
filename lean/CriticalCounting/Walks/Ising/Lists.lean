import CriticalCounting.Walks.Ising.Net
import Mathlib.Tactic.Module

/-!
# Walks/Ising/Lists: signed lists and their mixtures (§2.1, "A table of signed lists")

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1.

> A table indexed by `S` would be exponential. Instead store an ordered list of signed darts. Its
> answer to `S` is `s e_a` for the first item `(a,s)` whose head belongs to `S`, or zero if there
> is none. Here `s = ±1`. Keep only the first occurrence of each head. A mixture of lists
> represents its average answer, of `ℓ¹` norm at most one for every set.
> …
> 1. … To multiply any list by `r_a`, give mass `|r_a|` to the list with signs multiplied by
>    `sgn r_a` and the remaining mass to the empty list. Omit zero-mass choices.
> 2. … At each iteration pair a list for `F_b` at level `h+1` with a list from the preceding
>    iterate, using product weights. Keep the first list up to but excluding the first arrival at
>    `v`, or all of it if absent. If that arrival is `(c,s)`, append the second list with its signs
>    multiplied by `−s` on a fraction `Q_cb` of the pair's mass. On the rest append nothing.
>    Retain first occurrences and compress to `M` lists.
> 3. Mix the final lists for `U_ab` with weights `Q_ab`, putting leftover mass on the empty list.
>    Prepend `(a,+1)` even to that empty list, retain first occurrences and multiply by `r_a` as
>    above. This gives `F_a`.
>
> For `v ∉ S` the first list in step 2 decides whether the exit into `S+v` is into `S`, a failed
> return, or a possible retry. Product weights implement the multiplication in (2.4).

This file contains the list operations of steps 1–3 (everything except the compression, which is
in `Walks/Ising/Table.lean`) and their exact semantics.

## Definitions (all computable, rational weights)

* `SList D = List (D × Bool)` (`true` is the sign `+1`), `Mix D = List (ℚ × SList D)`.
* `ans N L S : D → ℝ`: the answer of a list; `mans N m S = ∑ (w : ℝ) • ans N L S` for a mixture.
* `retain N L`: keep the first occurrence of each head; `prune m`: omit zero-mass entries;
  `signL σ L`: multiply all signs by `sgn σ`; `mulR r m`: multiply by `r` (step 1);
  `spliceOne`, `splice N a b m₁ m₂`: the pair-splice of step 2 (before compression);
  `assemble N ds a U`: step 3; `top N a`: step 1.

## Main results

* `ans_retain`, `mans_prune`, `mans_mulR` (`= r • mans`), `l1_mans_le` (`≤ ∑ |w|`).
* `mans_splice`: for `head a ∉ S`, with `v = head a`,
  `mans (splice N a b m₁ m₂) S = (mass m₂) • P_S (mans m₁ (S+v)) −
     retryR N a b (mans m₁ (S+v)) • mans m₂ S`,
  where `retryR N a b f = ∑_{c ≠ a, head c = v} Q_cb f_c` (bilinear in the two mixtures).
* `mans_assemble`: step 3 gives exactly the `Assembled` shape
  (`r_a e_a` if `head a ∈ S`, else `r_a ∑_b Q_ab mans (U b) S`).
* `IsProb` (nonnegative weights of total mass one) is preserved by all operations under the
  validity hypotheses (`isProb_mulR`, `isProb_splice`, `isProb_assemble`).

## Deviations

* **Product weights merged.** For a pair `(L₁, L₂)` whose first list has a retry, the paper's
  product weights give mass `w₁ w₂ (1 − Q_cb)` to the truncated first list for every `L₂`; we merge
  these into one entry of mass `w₁ · mass(m₂) · (1 − Q_cb)` (same answer, fewer entries). Pairs
  without a retry (no arrival at `v`, or arrival on `a` itself) give one entry of mass
  `w₁ · mass(m₂)`.
* **Arrival on `a`.** If the first arrival at `v` is on the arrival dart `a` itself, nothing is
  appended (the retry sum of (2.4) runs over `c ≠ a`; see the note in `Net.lean`).
* **Retry coefficient.** The splice semantics is stated with `retryR`, which sums only over darts
  `c ≠ a` with `head c = head a`. Under `Valid` and `Q_ab ≠ 0` this equals the sum over all
  `c ≠ a` used by `contStar` (`Table.sum_erase_eq_retryR` in `Walks/Ising/TableError.lean`).
* The leftover mass of step 3 is `1 − (mass of the mixed lists)` (the paper: `1 − ∑_b Q_ab`;
  equal when every `U_ab` mixture has mass one), and the leftover of `mulR` is
  `(mass of the input)(1 − |r|)` (the paper: `1 − |r_a|`, same for mass one); this makes the
  answer identities unconditional.
* Step 3 sums over a list `ds` of darts (deduplicated); `mans_assemble` assumes every dart is in
  `ds`. Turns with `Q_ab = 0` are skipped.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

/-- A signed list: items `(dart, sign)`, `true` meaning `+1`. -/
abbrev SList (D : Type*) := List (D × Bool)

/-- A finite mixture of signed lists with rational weights. -/
abbrev Mix (D : Type*) := List (ℚ × SList D)

namespace Lists

/-- The sign `±1` of a Boolean (`true ↦ 1`). -/
def sgn (σ : Bool) : ℝ := if σ then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl
@[simp] lemma sgn_not (σ : Bool) : sgn (!σ) = -sgn σ := by cases σ <;> simp [sgn]
lemma sgn_mul_self (σ : Bool) : sgn σ * sgn σ = 1 := by cases σ <;> simp [sgn]
lemma abs_sgn (σ : Bool) : |sgn σ| = 1 := by cases σ <;> simp [sgn]

variable {V D 𝕜 𝕜' : Type*} [DecidableEq V] [DecidableEq D]

/-! ### Answers -/

/-- The answer of a signed list to the set `S`: `s e_a` for the first item `(a, s)` with
`head a ∈ S`, zero if there is none. -/
def ans (N : TurnNet V D 𝕜) : SList D → Finset V → D → ℝ
  | [], _ => 0
  | (a, σ) :: L, S => if N.head a ∈ S then sgn σ • Pi.single a 1 else ans N L S

@[simp] lemma ans_nil (N : TurnNet V D 𝕜) (S : Finset V) : ans N [] S = 0 := rfl

lemma ans_cons (N : TurnNet V D 𝕜) (a : D) (σ : Bool) (L : SList D) (S : Finset V) :
    ans N ((a, σ) :: L) S = if N.head a ∈ S then sgn σ • Pi.single a 1 else ans N L S := rfl

lemma ans_map (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') (L : SList D) (S : Finset V) :
    ans (N.map f) L S = ans N L S := by
  induction L with
  | nil => rfl
  | cons p L ih => obtain ⟨a, σ⟩ := p; simp only [ans_cons, TurnNet.map_head, ih]

/-- The answer is zero or a signed coordinate vector of a dart with head in `S`. -/
lemma ans_shape (N : TurnNet V D 𝕜) (L : SList D) (S : Finset V) :
    ans N L S = 0 ∨ ∃ e σ, N.head e ∈ S ∧ ans N L S = sgn σ • Pi.single e 1 := by
  induction L with
  | nil => exact Or.inl rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    rw [ans_cons]
    split_ifs with h
    · exact Or.inr ⟨a, σ, h, rfl⟩
    · exact ih

lemma ans_apply_eq_zero (N : TurnNet V D 𝕜) (L : SList D) (S : Finset V) (e : D)
    (he : N.head e ∉ S) : ans N L S e = 0 := by
  rcases ans_shape N L S with h | ⟨e', σ, he', h⟩
  · simp [h]
  · rw [h]
    have : e ≠ e' := fun h => he (h ▸ he')
    simp [this]

/-- Appending after a prefix with no head in `S`. -/
lemma ans_append_of_forall (N : TurnNet V D 𝕜) (P X : SList D) (S : Finset V)
    (hP : ∀ p ∈ P, N.head p.1 ∉ S) : ans N (P ++ X) S = ans N X S := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨a, σ⟩ := p
    rw [List.cons_append, ans_cons, if_neg (hP _ List.mem_cons_self)]
    exact ih fun q hq => hP q (List.mem_cons_of_mem _ hq)

lemma ans_eq_zero_of_forall (N : TurnNet V D 𝕜) (P : SList D) (S : Finset V)
    (hP : ∀ p ∈ P, N.head p.1 ∉ S) : ans N P S = 0 := by
  simpa using ans_append_of_forall N P [] S hP

/-- Appending after a prefix that hits `S`. -/
lemma ans_append_of_exists (N : TurnNet V D 𝕜) (P X : SList D) (S : Finset V)
    (hP : ∃ p ∈ P, N.head p.1 ∈ S) : ans N (P ++ X) S = ans N P S := by
  induction P with
  | nil => simp at hP
  | cons p P ih =>
    obtain ⟨a, σ⟩ := p
    rw [List.cons_append, ans_cons, ans_cons]
    split_ifs with h
    · rfl
    · apply ih
      obtain ⟨q, hq, hqS⟩ := hP
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hqS h
      · exact ⟨q, hq, hqS⟩

/-- A list whose heads avoid `v` answers `S + v` as it answers `S`. -/
lemma ans_insert_of_forall (N : TurnNet V D 𝕜) (P : SList D) (S : Finset V) (v : V)
    (hP : ∀ p ∈ P, N.head p.1 ≠ v) : ans N P (insert v S) = ans N P S := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨a, σ⟩ := p
    rw [ans_cons, ans_cons, ih fun q hq => hP q (List.mem_cons_of_mem _ hq)]
    have : N.head a ≠ v := hP _ List.mem_cons_self
    simp [Finset.mem_insert, this]

/-! ### Signs -/

/-- Multiply all signs by `sgn σ`. -/
def signL (σ : Bool) (L : SList D) : SList D := if σ then L else L.map fun p => (p.1, !p.2)

lemma ans_signL (N : TurnNet V D 𝕜) (σ : Bool) (L : SList D) (S : Finset V) :
    ans N (signL σ L) S = sgn σ • ans N L S := by
  cases σ
  · simp only [signL, Bool.false_eq_true, ↓reduceIte, sgn_false, neg_smul, one_smul]
    induction L with
    | nil => simp
    | cons p L ih =>
      obtain ⟨a, τ⟩ := p
      simp only [List.map_cons, ans_cons, sgn_not, ih]
      split_ifs <;> simp
  · simp [signL]

/-! ### Retaining first occurrences -/

/-- Keep the first occurrence of each head, skipping heads in `seen`. -/
def retainAux (N : TurnNet V D 𝕜) : List V → SList D → SList D
  | _, [] => []
  | seen, (a, σ) :: L =>
    if N.head a ∈ seen then retainAux N seen L else (a, σ) :: retainAux N (N.head a :: seen) L

/-- Keep only the first occurrence of each head. -/
def retain (N : TurnNet V D 𝕜) (L : SList D) : SList D := retainAux N [] L

lemma ans_retainAux (N : TurnNet V D 𝕜) (L : SList D) (S : Finset V) :
    ∀ seen : List V, (∀ y ∈ seen, y ∉ S) → ans N (retainAux N seen L) S = ans N L S := by
  induction L with
  | nil => intro _ _; rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    intro seen hseen
    simp only [retainAux]
    split_ifs with h
    · rw [ih seen hseen, ans_cons, if_neg (hseen _ h)]
    · rw [ans_cons, ans_cons]
      split_ifs with hS
      · rfl
      · exact ih _ fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hS
          · exact hseen y hy

@[simp] lemma ans_retain (N : TurnNet V D 𝕜) (L : SList D) (S : Finset V) :
    ans N (retain N L) S = ans N L S :=
  ans_retainAux N L S [] (by simp)

/-! ### Mixtures -/

/-- The answer of a mixture: `∑ w • ans`. -/
def mans (N : TurnNet V D 𝕜) (m : Mix D) (S : Finset V) : D → ℝ :=
  (m.map fun p => (p.1 : ℝ) • ans N p.2 S).sum

/-- The total mass of a mixture. -/
def mass (m : Mix D) : ℚ := (m.map Prod.fst).sum

/-- Nonnegative weights of total mass one. -/
def IsProb (m : Mix D) : Prop := (∀ p ∈ m, 0 ≤ p.1) ∧ mass m = 1

@[simp] lemma mans_nil (N : TurnNet V D 𝕜) (S : Finset V) : mans N ([] : Mix D) S = 0 := rfl

lemma mans_cons (N : TurnNet V D 𝕜) (p : ℚ × SList D) (m : Mix D) (S : Finset V) :
    mans N (p :: m) S = (p.1 : ℝ) • ans N p.2 S + mans N m S := by
  simp [mans]

lemma mans_append (N : TurnNet V D 𝕜) (m m' : Mix D) (S : Finset V) :
    mans N (m ++ m') S = mans N m S + mans N m' S := by
  simp [mans]

lemma mans_map (N : TurnNet V D 𝕜) (f : 𝕜 → 𝕜') (m : Mix D) (S : Finset V) :
    mans (N.map f) m S = mans N m S := by
  simp [mans, ans_map]

@[simp] lemma mass_nil : mass ([] : Mix D) = 0 := rfl
lemma mass_cons (p : ℚ × SList D) (m : Mix D) : mass (p :: m) = p.1 + mass m := by
  simp [mass]
lemma mass_append (m m' : Mix D) : mass (m ++ m') = mass m + mass m' := by simp [mass]

lemma mans_flatMap {α : Type*} (N : TurnNet V D 𝕜) (l : List α) (f : α → Mix D)
    (S : Finset V) : mans N (l.flatMap f) S = (l.map fun x => mans N (f x) S).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, mans_append, ih]

lemma mass_flatMap {α : Type*} (l : List α) (f : α → Mix D) :
    mass (l.flatMap f) = (l.map fun x => mass (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, mass_append, ih]

/-- Applying an answer-preserving operation to every list. -/
lemma mans_map_snd (N : TurnNet V D 𝕜) (g : SList D → SList D) (m : Mix D) (S : Finset V)
    (hg : ∀ L, ans N (g L) S = ans N L S) :
    mans N (m.map fun p => (p.1, g p.2)) S = mans N m S := by
  simp [mans, List.map_map, Function.comp_def, hg]

/-- Variant of `mans_map_snd` with the hypothesis as the last argument. -/
lemma mans_map_snd' (N : TurnNet V D 𝕜) (g : SList D → SList D) (m : Mix D) (S : Finset V) :
    (∀ L, ans N (g L) S = ans N L S) → mans N (m.map fun p => (p.1, g p.2)) S = mans N m S :=
  mans_map_snd N g m S

lemma mass_map_snd (g : SList D → SList D) (m : Mix D) :
    mass (m.map fun p => (p.1, g p.2)) = mass m := by
  simp [mass, List.map_map, Function.comp_def]

lemma mans_smul (N : TurnNet V D 𝕜) (c : ℚ) (m : Mix D) (S : Finset V) :
    mans N (m.map fun p => (c * p.1, p.2)) S = (c : ℝ) • mans N m S := by
  induction m with
  | nil => simp
  | cons p m ih => simp only [List.map_cons, mans_cons, ih, smul_add, smul_smul, Rat.cast_mul]

lemma mass_smul (c : ℚ) (m : Mix D) : mass (m.map fun p => (c * p.1, p.2)) = c * mass m := by
  induction m with
  | nil => simp
  | cons p m ih => simp only [List.map_cons, mass_cons, ih, mul_add]

/-! ### Omitting zero-mass entries -/

/-- Omit zero-mass entries. -/
def prune (m : Mix D) : Mix D := m.filter fun p => p.1 ≠ 0

lemma mans_prune (N : TurnNet V D 𝕜) (m : Mix D) (S : Finset V) :
    mans N (prune m) S = mans N m S := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    rw [mans_cons, ← ih]
    by_cases h : p.1 = 0
    · simp [prune, h]
    · simp [prune, h, mans_cons]

lemma mass_prune (m : Mix D) : mass (prune m) = mass m := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    rw [mass_cons, ← ih]
    by_cases h : p.1 = 0
    · simp [prune, h]
    · simp [prune, h, mass_cons]

lemma mem_prune {m : Mix D} {p : ℚ × SList D} (h : p ∈ prune m) : p ∈ m :=
  (List.mem_filter.1 h).1

lemma isProb_prune {m : Mix D} (h : IsProb m) : IsProb (prune m) :=
  ⟨fun p hp => h.1 p (mem_prune hp), by rw [mass_prune]; exact h.2⟩

/-! ### Multiplying by `r` (step 1) -/

/-- Multiply a mixture by `r`: each list keeps mass `w|r|` with signs multiplied by `sgn r`,
the remaining mass goes to the empty list; zero-mass entries are omitted. -/
def mulR (r : ℚ) (m : Mix D) : Mix D :=
  prune ((mass m * (1 - |r|), []) :: m.map fun p => (p.1 * |r|, signL (decide (0 ≤ r)) p.2))

lemma mans_mulR (N : TurnNet V D 𝕜) (r : ℚ) (m : Mix D) (S : Finset V) :
    mans N (mulR r m) S = (r : ℝ) • mans N m S := by
  rw [mulR, mans_prune, mans_cons]
  simp only [ans_nil, smul_zero, zero_add]
  have key : ((|r| : ℚ) : ℝ) * sgn (decide (0 ≤ r)) = r := by
    by_cases h : 0 ≤ r
    · simp [h, abs_of_nonneg h]
    · push Not at h
      simp [h.not_ge, abs_of_neg h]
  induction m with
  | nil => simp
  | cons p m ih =>
    simp only [List.map_cons, mans_cons, ih, ans_signL, smul_add, smul_smul, Rat.cast_mul]
    congr 1
    rw [← key]
    ring_nf

lemma mass_mulR (r : ℚ) (m : Mix D) : mass (mulR r m) = mass m := by
  rw [mulR, mass_prune, mass_cons]
  have : mass (m.map fun p => (p.1 * |r|, signL (decide (0 ≤ r)) p.2)) = mass m * |r| := by
    induction m with
    | nil => simp
    | cons p m ih => simp only [List.map_cons, mass_cons, ih, add_mul]
  rw [this]
  ring

lemma isProb_mulR {r : ℚ} {m : Mix D} (hr : |r| ≤ 1) (h : IsProb m) : IsProb (mulR r m) := by
  refine ⟨fun p hp => ?_, by rw [mass_mulR]; exact h.2⟩
  have hp' := mem_prune hp
  rcases List.mem_cons.1 hp' with rfl | hp'
  · simp only [h.2, one_mul]; linarith
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
    exact mul_nonneg (h.1 q hq) (abs_nonneg r)

/-! ### `ℓ¹` bounds -/

section L1

variable [Fintype D]

lemma l1_ans_le (N : TurnNet V D 𝕜) (L : SList D) (S : Finset V) :
    TurnNet.l1 (ans N L S) ≤ 1 := by
  rcases ans_shape N L S with h | ⟨e, σ, _, h⟩
  · simp [h, TurnNet.l1]
  · rw [h, TurnNet.l1]
    have : ∀ x, |(sgn σ • Pi.single e (1 : ℝ) : D → ℝ) x| = if x = e then 1 else 0 := by
      intro x
      by_cases hx : x = e
      · subst hx; simp [abs_sgn]
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_ite_eq' univ e]
    simp

lemma sum_sq_ans_le (N : TurnNet V D 𝕜) (L : SList D) (S : Finset V) :
    ∑ e, ans N L S e ^ 2 ≤ 1 := by
  rcases ans_shape N L S with h | ⟨e, σ, _, h⟩
  · simp [h]
  · rw [h]
    have : ∀ x, ((sgn σ • Pi.single e (1 : ℝ) : D → ℝ) x) ^ 2 = if x = e then 1 else 0 := by
      intro x
      by_cases hx : x = e
      · subst hx; simp [sq, sgn_mul_self]
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_ite_eq' univ e]
    simp

lemma l1_add_le (f g : D → ℝ) : TurnNet.l1 (f + g) ≤ TurnNet.l1 f + TurnNet.l1 g := by
  simp only [TurnNet.l1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => abs_add_le _ _

lemma l1_smul (c : ℝ) (f : D → ℝ) : TurnNet.l1 (c • f) = |c| * TurnNet.l1 f := by
  simp [TurnNet.l1, abs_mul, Finset.mul_sum]

lemma l1_nonneg (f : D → ℝ) : 0 ≤ TurnNet.l1 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1_neg (f : D → ℝ) : TurnNet.l1 (-f) = TurnNet.l1 f := by
  simp [TurnNet.l1]

lemma l1_sub_comm (f g : D → ℝ) : TurnNet.l1 (f - g) = TurnNet.l1 (g - f) := by
  rw [← neg_sub, l1_neg]

/-- The `ℓ¹` norm of a mixture's answer is at most its total absolute mass. -/
lemma l1_mans_le (N : TurnNet V D 𝕜) (m : Mix D) (S : Finset V) :
    TurnNet.l1 (mans N m S) ≤ (m.map fun p => |(p.1 : ℝ)|).sum := by
  induction m with
  | nil => simp [TurnNet.l1]
  | cons p m ih =>
    rw [mans_cons, List.map_cons, List.sum_cons]
    refine (l1_add_le _ _).trans (add_le_add ?_ ih)
    rw [l1_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) (l1_ans_le N p.2 S)

lemma l1_mans_le_one (N : TurnNet V D 𝕜) {m : Mix D} (h : IsProb m) (S : Finset V) :
    TurnNet.l1 (mans N m S) ≤ 1 := by
  refine (l1_mans_le N m S).trans (le_of_eq ?_)
  have : (m.map fun p => |(p.1 : ℝ)|) = m.map fun p => ((p.1 : ℚ) : ℝ) := by
    refine List.map_congr_left fun p hp => ?_
    exact abs_of_nonneg (by exact_mod_cast h.1 p hp)
  rw [this]
  have h2 := h.2
  simp only [mass] at h2
  have : ((m.map Prod.fst).sum : ℝ) = 1 := by exact_mod_cast h2
  rw [Rat.cast_list_sum, List.map_map] at this
  exact this

end L1

/-! ### The pair-splice of step 2 -/

/-- Cut a list at the first item whose head is `v`: the prefix before it, and the item. -/
def cutAt (N : TurnNet V D 𝕜) (v : V) : SList D → SList D × Option (D × Bool)
  | [] => ([], none)
  | (c, σ) :: L =>
    if N.head c = v then ([], some (c, σ)) else ((c, σ) :: (cutAt N v L).1, (cutAt N v L).2)

lemma cutAt_prefix (N : TurnNet V D 𝕜) (v : V) (L : SList D) :
    ∀ p ∈ (cutAt N v L).1, N.head p.1 ≠ v := by
  induction L with
  | nil => simp [cutAt]
  | cons q L ih =>
    obtain ⟨c, σ⟩ := q
    simp only [cutAt]
    split_ifs with h
    · simp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h
      · exact ih p hp

lemma cutAt_none (N : TurnNet V D 𝕜) (v : V) (L : SList D) (h : (cutAt N v L).2 = none) :
    (cutAt N v L).1 = L := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    obtain ⟨c, σ⟩ := q
    by_cases hc : N.head c = v
    · simp [cutAt, hc] at h
    · simp only [cutAt, hc, if_false] at h ⊢
      rw [ih h]

lemma cutAt_some (N : TurnNet V D 𝕜) (v : V) (L : SList D) (c : D) (σ : Bool)
    (h : (cutAt N v L).2 = some (c, σ)) :
    N.head c = v ∧ ∃ R, L = (cutAt N v L).1 ++ (c, σ) :: R := by
  induction L with
  | nil => simp [cutAt] at h
  | cons q L ih =>
    obtain ⟨c', σ'⟩ := q
    simp only [cutAt] at h ⊢
    split_ifs at h ⊢ with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, L, rfl⟩
    · obtain ⟨h1, R, hR⟩ := ih h
      exact ⟨h1, R, by rw [List.cons_append, ← hR]⟩

/-- The retry coefficient `∑_{c ≠ a, head c = head a} Q_cb f_c`. -/
def retryR [Fintype D] (N : TurnNet V D ℚ) (a b : D) (f : D → ℝ) : ℝ :=
  ∑ c ∈ (univ.erase a).filter (fun c => N.head c = N.head a), (N.Q c b : ℝ) * f c

/-- The splice of one weighted first list `p = (w₁, L₁)` against the mixture `m₂` of mass `W₂`
(the paper's product weights, with the non-retry part merged). -/
def spliceOne (N : TurnNet V D ℚ) (a b : D) (W₂ : ℚ) (m₂ : Mix D) (p : ℚ × SList D) : Mix D :=
  match (cutAt N (N.head a) p.2).2 with
  | some (c, σ) =>
    if c = a then [(p.1 * W₂, (cutAt N (N.head a) p.2).1)]
    else (p.1 * W₂ * (1 - N.Q c b), (cutAt N (N.head a) p.2).1) ::
      m₂.map fun q => (p.1 * q.1 * N.Q c b, (cutAt N (N.head a) p.2).1 ++ signL (!σ) q.2)
  | none => [(p.1 * W₂, (cutAt N (N.head a) p.2).1)]

/-- **Step 2, one iteration before compression.** Pair the mixture `m₁` (for `F_b` at level
`h+1`) with the preceding iterate `m₂`, splice, retain first occurrences, omit zero masses. -/
def splice (N : TurnNet V D ℚ) (a b : D) (m₁ m₂ : Mix D) : Mix D :=
  prune ((m₁.flatMap (spliceOne N a b (mass m₂) m₂)).map fun p => (p.1, retain N p.2))

section SpliceSemantics

variable [Fintype D]

lemma retryR_add (N : TurnNet V D ℚ) (a b : D) (f g : D → ℝ) :
    retryR N a b (f + g) = retryR N a b f + retryR N a b g := by
  simp [retryR, mul_add, Finset.sum_add_distrib]

lemma retryR_smul (N : TurnNet V D ℚ) (a b : D) (c : ℝ) (f : D → ℝ) :
    retryR N a b (c • f) = c * retryR N a b f := by
  simp [retryR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma retryR_zero (N : TurnNet V D ℚ) (a b : D) : retryR N a b 0 = 0 := by simp [retryR]

/-- The retry coefficient of a signed coordinate vector at a dart `c ≠ a` with head `v`. -/
lemma retryR_single (N : TurnNet V D ℚ) (a b c : D) (σ : Bool) (hc : N.head c = N.head a) :
    retryR N a b (sgn σ • Pi.single c 1) = if c = a then 0 else (N.Q c b : ℝ) * sgn σ := by
  unfold retryR
  split_ifs with hca
  · refine Finset.sum_eq_zero fun x hx => ?_
    have : x ≠ c := by
      rw [hca]; exact (Finset.mem_erase.1 (Finset.mem_filter.1 hx).1).1
    simp [this]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hca, mem_univ _⟩, hc⟩) h

/-- The retry coefficient vanishes on vectors supported on heads in `S ∌ head a`. -/
lemma retryR_eq_zero_of_support (N : TurnNet V D ℚ) (a b : D) (S : Finset V) (f : D → ℝ)
    (hv : N.head a ∉ S) (hf : ∀ e, N.head e ∉ S → f e = 0) : retryR N a b f = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  have : N.head c = N.head a := (Finset.mem_filter.1 hc).2
  rw [hf c (by rw [this]; exact hv), mul_zero]

lemma projS_add (N : TurnNet V D ℝ) (S : Finset V) (f g : D → ℝ) :
    N.projS S (f + g) = N.projS S f + N.projS S g := by
  funext e; simp only [TurnNet.projS, Pi.add_apply]; split_ifs <;> simp

lemma projS_smul (N : TurnNet V D ℝ) (S : Finset V) (c : ℝ) (f : D → ℝ) :
    N.projS S (c • f) = c • N.projS S f := by
  funext e; simp only [TurnNet.projS, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma projS_zero (N : TurnNet V D ℝ) (S : Finset V) : N.projS S 0 = 0 := by
  funext e; simp [TurnNet.projS]

lemma projS_of_support (N : TurnNet V D ℝ) (S : Finset V) (f : D → ℝ)
    (hf : ∀ e, N.head e ∉ S → f e = 0) : N.projS S f = f := by
  funext e; simp only [TurnNet.projS]; split_ifs with h
  · rfl
  · exact (hf e h).symm

lemma projS_single_of_notMem (N : TurnNet V D ℝ) (S : Finset V) (c : D) (σ : Bool)
    (hc : N.head c ∉ S) : N.projS S (sgn σ • Pi.single c 1) = 0 := by
  funext e
  simp only [TurnNet.projS, Pi.zero_apply]
  split_ifs with h
  · have : e ≠ c := fun he => hc (he ▸ h)
    simp [this]
  · rfl

lemma list_sum_map_smul_const {α : Type*} (l : List α) (f : α → ℝ) (x : D → ℝ) :
    (l.map fun q => f q • x).sum = (l.map f).sum • x := by
  induction l with
  | nil => simp
  | cons q l ih => simp [ih, add_smul]

lemma list_sum_map_mul_smul {α : Type*} (l : List α) (f : α → ℝ) (g : α → D → ℝ) (k : ℝ) :
    (l.map fun q => (f q * k) • g q).sum = k • (l.map fun q => f q • g q).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, smul_add, smul_smul,
      mul_comm (f q) k]

lemma mans_map_mulQ (N : TurnNet V D 𝕜) (w Q : ℚ) (X : ℚ × SList D → SList D) (m : Mix D)
    (S : Finset V) :
    mans N (m.map fun q => (w * q.1 * Q, X q)) S =
      ((w : ℝ) * (Q : ℝ)) • (m.map fun q => (q.1 : ℝ) • ans N (X q) S).sum := by
  induction m with
  | nil => simp
  | cons q m ih =>
    simp only [List.map_cons, mans_cons, ih, List.sum_cons, smul_add, smul_smul, Rat.cast_mul]
    congr 2
    ring

/-- Semantics of one spliced first list. -/
lemma mans_spliceOne (N : TurnNet V D ℚ) (a b : D) (m₂ : Mix D) (p : ℚ × SList D)
    (S : Finset V) (hv : N.head a ∉ S) :
    mans N (spliceOne N a b (mass m₂) m₂ p) S =
      (p.1 : ℝ) • (((mass m₂ : ℚ) : ℝ) •
          (N.map ((↑) : ℚ → ℝ)).projS S (ans N p.2 (insert (N.head a) S)) -
        retryR N a b (ans N p.2 (insert (N.head a) S)) • mans N m₂ S) := by
  obtain ⟨w₁, L₁⟩ := p
  unfold spliceOne
  dsimp only
  set v := N.head a with hvdef
  set P := (cutAt N v L₁).1 with hP
  have hPv : ∀ q ∈ P, N.head q.1 ≠ v := cutAt_prefix N v L₁
  have hPS : ans N P (insert v S) = ans N P S := ans_insert_of_forall N P S v hPv
  -- the answer of `P` to `S` is supported on heads in `S`
  have hsuppP : ∀ e, N.head e ∉ S → ans N P S e = 0 := fun e he => ans_apply_eq_zero N P S e he
  have hprojP : (N.map ((↑) : ℚ → ℝ)).projS S (ans N P S) = ans N P S :=
    projS_of_support _ S _ (by simpa using hsuppP)
  have hretP : retryR N a b (ans N P S) = 0 := retryR_eq_zero_of_support N a b S _ hv hsuppP
  have hm2 : ∀ f : D → ℝ, (m₂.map fun q : ℚ × SList D => (q.1 : ℝ) • f).sum =
      ((mass m₂ : ℚ) : ℝ) • f := by
    intro f
    rw [list_sum_map_smul_const, mass, Rat.cast_list_sum, List.map_map]
    rfl
  rcases ho : (cutAt N v L₁).2 with _ | ⟨c, σ⟩
  · -- no arrival at `v`
    have hL : P = L₁ := cutAt_none N v L₁ ho
    have h1 : ans N L₁ (insert v S) = ans N P S := by rw [← hPS, hL]
    dsimp only
    rw [h1, hprojP, hretP, zero_smul, sub_zero, smul_smul, mans_cons, mans_nil, add_zero,
      Rat.cast_mul]
  · obtain ⟨hcv, R, hR⟩ := cutAt_some N v L₁ c σ ho
    rw [← hP] at hR
    dsimp only
    by_cases hhit : ∃ q ∈ P, N.head q.1 ∈ S
    · -- the prefix already hits `S`
      have h1 : ans N L₁ (insert v S) = ans N P S := by
        rw [hR, ans_append_of_exists N P _ _ (by
          obtain ⟨q, hq, hqS⟩ := hhit; exact ⟨q, hq, Finset.mem_insert_of_mem hqS⟩), hPS]
      rw [h1, hprojP, hretP, zero_smul, sub_zero]
      split_ifs with hca
      · simp only [mans_cons, mans_nil, add_zero, Rat.cast_mul, smul_smul]
      · rw [mans_cons, mans_map_mulQ]
        have : ∀ q : ℚ × SList D, ans N (P ++ signL (!σ) q.2) S = ans N P S :=
          fun q => ans_append_of_exists N P _ S hhit
        simp only [this]
        rw [hm2]
        simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, smul_smul]
        rw [← add_smul]
        congr 1; ring
    · -- the first hit of `S + v` is the arrival `(c, σ)` at `v`
      push Not at hhit
      have h1 : ans N L₁ (insert v S) = sgn σ • Pi.single c 1 := by
        rw [hR, ans_append_of_forall N P _ _ (fun q hq => by
          simp only [Finset.mem_insert, not_or]; exact ⟨hPv q hq, hhit q hq⟩), ans_cons,
          if_pos (by rw [hcv]; exact Finset.mem_insert_self _ _)]
      have hP0 : ans N P S = 0 := ans_eq_zero_of_forall N P S hhit
      have hcS : N.head c ∉ S := by rw [hcv]; exact hv
      rw [h1, projS_single_of_notMem _ S c σ (by simpa using hcS), smul_zero, zero_sub,
        retryR_single N a b c σ hcv]
      split_ifs with hca
      · simp [mans_cons, hP0]
      · rw [mans_cons, hP0, smul_zero, zero_add, mans_map_mulQ]
        have : ∀ q : ℚ × SList D, ans N (P ++ signL (!σ) q.2) S = -sgn σ • ans N q.2 S := by
          intro q
          rw [ans_append_of_forall N P _ S hhit, ans_signL, sgn_not]
        simp only [this, smul_smul]
        have hm3 : (m₂.map fun q : ℚ × SList D => ((q.1 : ℝ) * -sgn σ) • ans N q.2 S).sum =
            (-sgn σ) • mans N m₂ S := by
          rw [mans, list_sum_map_mul_smul]
        rw [hm3]
        module

/-- **Semantics of the pair-splice** (for `head a ∉ S`, `v = head a`):
`mans (splice m₁ m₂) S = mass(m₂) • P_S (mans m₁ (S+v)) − retryR (mans m₁ (S+v)) • mans m₂ S`. -/
theorem mans_splice (N : TurnNet V D ℚ) (a b : D) (m₁ m₂ : Mix D) (S : Finset V)
    (hv : N.head a ∉ S) :
    mans N (splice N a b m₁ m₂) S =
      ((mass m₂ : ℚ) : ℝ) • (N.map ((↑) : ℚ → ℝ)).projS S (mans N m₁ (insert (N.head a) S)) -
        retryR N a b (mans N m₁ (insert (N.head a) S)) • mans N m₂ S := by
  rw [splice, mans_prune, mans_map_snd N _ _ S (fun L => ans_retain N L S), mans_flatMap]
  induction m₁ with
  | nil => simp [projS_zero, retryR_zero]
  | cons p m₁ ih =>
    rw [List.map_cons, List.sum_cons, ih, mans_spliceOne N a b m₂ p S hv, mans_cons,
      projS_add, projS_smul, retryR_add, retryR_smul]
    module

lemma mass_map_mulQ (w Q : ℚ) (X : ℚ × SList D → SList D) (m : Mix D) :
    mass (m.map fun q => (w * q.1 * Q, X q)) = w * mass m * Q := by
  induction m with
  | nil => simp
  | cons q m ih => simp only [List.map_cons, mass_cons, ih]; ring

lemma mass_spliceOne (N : TurnNet V D ℚ) (a b : D) (m₂ : Mix D) (p : ℚ × SList D) :
    mass (spliceOne N a b (mass m₂) m₂ p) = p.1 * mass m₂ := by
  unfold spliceOne
  rcases (cutAt N (N.head a) p.2).2 with _ | ⟨c, σ⟩
  · simp [mass_cons]
  · simp only
    split_ifs
    · simp [mass_cons]
    · rw [mass_cons, mass_map_mulQ]
      ring

lemma mass_splice (N : TurnNet V D ℚ) (a b : D) (m₁ m₂ : Mix D) :
    mass (splice N a b m₁ m₂) = mass m₁ * mass m₂ := by
  rw [splice, mass_prune, mass_map_snd, mass_flatMap]
  induction m₁ with
  | nil => simp
  | cons p m₁ ih => rw [List.map_cons, List.sum_cons, ih, mass_spliceOne, mass_cons, add_mul]

/-- The splice keeps nonnegative weights when `0 ≤ Q_cb ≤ 1` for the possible retries. -/
lemma splice_nonneg (N : TurnNet V D ℚ) (a b : D) {m₁ m₂ : Mix D}
    (h₁ : ∀ p ∈ m₁, 0 ≤ p.1) (h₂ : ∀ p ∈ m₂, 0 ≤ p.1)
    (hQ : ∀ c, c ≠ a → N.head c = N.head a → 0 ≤ N.Q c b ∧ N.Q c b ≤ 1) :
    ∀ p ∈ splice N a b m₁ m₂, 0 ≤ p.1 := by
  have hW : 0 ≤ mass m₂ := by
    unfold mass
    exact List.sum_nonneg fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact h₂ q hq
  intro p hp
  have hp := mem_prune hp
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
  obtain ⟨p₁, hp₁, hp'⟩ := List.mem_flatMap.1 hp'
  have hw₁ := h₁ p₁ hp₁
  simp only
  unfold spliceOne at hp'
  rcases ho : (cutAt N (N.head a) p₁.2).2 with _ | ⟨c, σ⟩
  · rw [ho] at hp'
    simp only [List.mem_singleton] at hp'
    rw [hp']; exact mul_nonneg hw₁ hW
  · rw [ho] at hp'
    simp only at hp'
    split_ifs at hp' with hca
    · simp only [List.mem_singleton] at hp'
      rw [hp']; exact mul_nonneg hw₁ hW
    · have hcv := (cutAt_some N (N.head a) p₁.2 c σ ho).1
      obtain ⟨hQ0, hQ1⟩ := hQ c hca hcv
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact mul_nonneg (mul_nonneg hw₁ hW) (by linarith)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
        exact mul_nonneg (mul_nonneg hw₁ (h₂ q hq)) hQ0

lemma isProb_splice (N : TurnNet V D ℚ) (a b : D) {m₁ m₂ : Mix D}
    (h₁ : IsProb m₁) (h₂ : IsProb m₂)
    (hQ : ∀ c, c ≠ a → N.head c = N.head a → 0 ≤ N.Q c b ∧ N.Q c b ≤ 1) :
    IsProb (splice N a b m₁ m₂) :=
  ⟨splice_nonneg N a b h₁.1 h₂.1 hQ, by rw [mass_splice, h₁.2, h₂.2, one_mul]⟩

end SpliceSemantics

/-! ### Steps 1 and 3 -/

/-- The body of step 3: the lists for `U_ab` with weights `Q_ab`, over the darts `b` of the
(deduplicated) list `ds` with `Q_ab ≠ 0`. -/
def mixU (N : TurnNet V D ℚ) (ds : List D) (a : D) (U : D → Mix D) : Mix D :=
  ds.dedup.flatMap fun b => if N.Q a b = 0 then [] else (U b).map fun p => (N.Q a b * p.1, p.2)

/-- **Step 3.** Mix the lists for `U_ab` with weights `Q_ab`, the leftover mass on the empty list;
prepend `(a,+1)` to every list (also the empty one), retain first occurrences, multiply by
`r_a`. -/
def assemble (N : TurnNet V D ℚ) (ds : List D) (a : D) (U : D → Mix D) : Mix D :=
  mulR (N.r a) (((1 - mass (mixU N ds a U), []) :: mixU N ds a U).map
    fun p => (p.1, retain N ((a, true) :: p.2)))

/-- **Step 1.** The singleton `(a,+1)` multiplied by `r_a`. -/
def top (N : TurnNet V D ℚ) (a : D) : Mix D := mulR (N.r a) [(1, [(a, true)])]

section Assemble

variable [Fintype D]

lemma sum_dedup_eq_univ {M : Type*} [AddCommMonoid M] (ds : List D) (hds : ∀ b, b ∈ ds)
    (g : D → M) : (ds.dedup.map g).sum = ∑ b, g b := by
  rw [← List.sum_toFinset g (List.nodup_dedup ds)]
  congr 1
  ext b
  simp [List.mem_dedup, hds b]

lemma mans_mixU (N : TurnNet V D ℚ) (ds : List D) (hds : ∀ b, b ∈ ds) (a : D)
    (U : D → Mix D) (S : Finset V) :
    mans N (mixU N ds a U) S = ∑ b, (N.Q a b : ℝ) • mans N (U b) S := by
  rw [mixU, mans_flatMap, ← sum_dedup_eq_univ ds hds]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  split_ifs with h
  · simp [h]
  · exact mans_smul N _ _ S

lemma mass_mixU (N : TurnNet V D ℚ) (ds : List D) (hds : ∀ b, b ∈ ds) (a : D)
    (U : D → Mix D) : mass (mixU N ds a U) = ∑ b, N.Q a b * mass (U b) := by
  rw [mixU, mass_flatMap, ← sum_dedup_eq_univ ds hds]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  split_ifs with h
  · simp [h]
  · exact mass_smul _ _

lemma ans_retain_cons_self (N : TurnNet V D ℚ) (a : D) (L : SList D) (S : Finset V) :
    ans N (retain N ((a, true) :: L)) S =
      if N.head a ∈ S then Pi.single a 1 else ans N L S := by
  rw [ans_retain, ans_cons]
  simp

/-- **Semantics of step 3**: exactly the shape of (2.3). -/
theorem mans_assemble (N : TurnNet V D ℚ) (ds : List D) (hds : ∀ b, b ∈ ds) (a : D)
    (U : D → Mix D) (S : Finset V) :
    mans N (assemble N ds a U) S =
      if N.head a ∈ S then (N.r a : ℝ) • Pi.single a 1
      else (N.r a : ℝ) • ∑ b, (N.Q a b : ℝ) • mans N (U b) S := by
  rw [assemble, mans_mulR]
  split_ifs with h
  · congr 1
    have : ∀ m : Mix D, mans N (m.map fun p => (p.1, retain N ((a, true) :: p.2))) S =
        ((mass m : ℚ) : ℝ) • Pi.single a 1 := by
      intro m
      simp only [mans, List.map_map, Function.comp_def, ans_retain_cons_self, if_pos h]
      rw [list_sum_map_smul_const, mass, Rat.cast_list_sum, List.map_map]
      rfl
    rw [this, mass_cons]
    simp
  · congr 1
    rw [mans_map_snd N (fun L => retain N ((a, true) :: L)) _ S (fun L => by
        rw [ans_retain_cons_self, if_neg h]), mans_cons, ans_nil, smul_zero, zero_add,
      mans_mixU N ds hds]

lemma isProb_assemble (N : TurnNet V D ℚ) (ds : List D) (hds : ∀ b, b ∈ ds) (a : D)
    (U : D → Mix D) (hQ0 : ∀ b, 0 ≤ N.Q a b) (hrow : ∑ b, N.Q a b ≤ 1) (hr : |N.r a| ≤ 1)
    (hU : ∀ b, N.Q a b ≠ 0 → IsProb (U b)) : IsProb (assemble N ds a U) := by
  have hmass : mass (mixU N ds a U) ≤ 1 := by
    rw [mass_mixU N ds hds]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) hrow
    by_cases hb : N.Q a b = 0
    · simp [hb]
    · rw [(hU b hb).2, mul_one]
  have hnn : ∀ p ∈ mixU N ds a U, 0 ≤ p.1 := by
    intro p hp
    obtain ⟨b, _, hp⟩ := List.mem_flatMap.1 hp
    split_ifs at hp with hb
    · simp at hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact mul_nonneg (hQ0 b) ((hU b hb).1 q hq)
  refine isProb_mulR hr ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only; linarith
    · exact hnn q hq
  · rw [mass_map_snd (fun L => retain N ((a, true) :: L)), mass_cons]
    ring

lemma mans_top (N : TurnNet V D ℚ) (a : D) (S : Finset V) :
    mans N (top N a) S = if N.head a ∈ S then (N.r a : ℝ) • Pi.single a 1 else 0 := by
  rw [top, mans_mulR, mans_cons, mans_nil, add_zero, ans_cons, ans_nil]
  split_ifs <;> simp

lemma isProb_top (N : TurnNet V D ℚ) (a : D) (hr : |N.r a| ≤ 1) : IsProb (top N a) :=
  isProb_mulR hr ⟨by simp, by simp [mass]⟩

end Assemble

end Lists

end CriticalCounting.Walks.Ising
