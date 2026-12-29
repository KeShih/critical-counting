import CriticalCounting.Walks.HardCore.SampleGram

/-!
# Walks/HardCore/SampleFactor: test products are coordinates of the prefix vectors

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample" (`paper/critical-counting-walks.tex` l. 253 and l. 270):

> Put `k = 4l`. A product of up to four tests checks specified darts at up to `k` positions of the
> path, with possible extra tests on the last dart and the availability of a subset `I` of its
> outgoing slots. Indeed a pulled cylinder checks that its specified extension is live even if the
> new position is unrestricted.

> For any test product including liveness, take `R` to be its prescribed prefix positions. The
> untested conditions involve only the current dart and suffix. These include all conflicts
> caused by departures at or after `s`, since the slot order is fixed independently of deletions.
> Thus the product is a single coordinate of the indicated vector times a common function of the
> suffix of modulus at most one.

## Formalization

Fix a depth `s`, a suffix length `r` with `s + r = t`, and a dart `β`.  A function
`G : Word d t → ℝ` *factors with order `n`* (`Fac P s0 h β n G`) if there are a pattern `c` at
depth `s` of order `≤ n`, a slot set `I` and a suffix function `g` with `|g| ≤ 1` such that for
every live prefix `w` of length `s` ending at `β` (alive set `S`) and every suffix `ω`,

  `liveR(w ω) · G(w ω) = cyl c w · indW S β I ω · g ω`.

* `live_mul_cyl`: a cylinder at any depth `T = s + R` splits into its prefix pattern
  (`preP c`), the walk indicator `A(D_P)` of the suffix (`walkS`), and a function of the suffix
  alone (liveness of the suffix with nothing erased before it, and the specified suffix darts);
  this is where "the slot order is fixed independently of deletions" is used (`runF_eq_mask_univ`).
* `fac_cyl`, `fac_pull`: every test factors with order `l` (a pulled cylinder through slot `i`
  uses `I = {i}`); `Fac.mul`: products factor (orders add; conflicting patterns give `0`);
  `fac_test4`: a product of four tests factors with order `4 l = k`.
* **`sufE_eq_inner`**: if `G` factors with order `≤ k` then there is a vector `u` with `‖u‖ ≤ 1`
  such that for every prefix `w` ending at `β` (or dead),
  `E_ω[liveR(w ω) G(w ω)] = √J₀ ⟪vec w, u⟫` (the vector of `SampleGram.lean`).

## Deviations

* The "common function of the suffix" is `liveR(run from β with nothing erased) · 1[suffix darts
  as specified]`, which takes values in `{0, 1}`.
* Products of four tests include the liveness indicator of the full word (`liveR`), as in the
  paper ("any test product including liveness"); the samples `µ_t` and `ν_t` live on live words.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

/-- The liveness indicator of an optional state. -/
noncomputable def liveR {α : Type*} (o : Option α) : ℝ := if o.isSome then 1 else 0

lemma liveR_mul_self {α : Type*} (o : Option α) : liveR o * liveR o = liveR o := by
  unfold liveR; split_ifs <;> norm_num

lemma liveR_nonneg {α : Type*} (o : Option α) : 0 ≤ liveR o := by
  unfold liveR; split_ifs <;> norm_num

lemma liveR_le_one {α : Type*} (o : Option α) : liveR o ≤ 1 := by
  unfold liveR; split_ifs <;> norm_num

/-- The prefix part of a pattern at depth `T ≥ s`. -/
def preP {s T : ℕ} (hsT : s ≤ T) (c : Pat V d T) : Pat V d s :=
  fun j => c (Fin.castLE (by omega) j)

variable (P : PortNumbering G d)

/-- The specified darts of `c` after position `s` are those of the suffix run from `β` with
nothing erased. -/
def sufOK (β : Dart V d) {s R T : ℕ} (h : s + R = T) (c : Pat V d T) (ω : Word d R) : Prop :=
  ∀ j : Fin (T + 1), s < (j : ℕ) → (c j).isSome →
    c j = Hist.dart P (univSt β) ω ⟨(j : ℕ) - s, by have := j.isLt; omega⟩

noncomputable instance (β : Dart V d) {s R T : ℕ} (h : s + R = T) (c : Pat V d T)
    (ω : Word d R) : Decidable (sufOK P β h c ω) := by
  unfold sufOK; infer_instance

/-- Along a live run, darts do not depend on the erasures made before the run. -/
lemma dart_eq_univ {st : HState V d} {r : ℕ} {ω : Word d r} (hl : (P.runF st r ω).isSome)
    (j : Fin (r + 1)) : Hist.dart P st ω j = Hist.dart P (univSt (st.x, st.inc)) ω j := by
  have hj := Hist.isSome_pre P st ω j (Nat.lt_succ_iff.mp j.isLt) hl
  unfold Hist.dart
  rw [runF_eq_mask_univ P st j] at hj ⊢
  obtain ⟨o, h1⟩ : ∃ o, P.runF (univSt (st.x, st.inc)) j (pre ω j (Nat.lt_succ_iff.mp j.isLt))
      = o := ⟨_, rfl⟩
  rcases o with _ | st''
  · simp [h1] at hj
  · simp only [h1, Option.bind_some] at hj ⊢
    split_ifs at hj ⊢
    · simp [maskS]
    · simp at hj

/-- **A cylinder splits** into its prefix pattern, the walk indicator of the suffix against the
alive set of the prefix, and a function of the suffix and the current dart alone. -/
theorem live_mul_cyl (s0 : HState V d) {s R T : ℕ} (h : s + R = T) (c : Pat V d T)
    {w : Word d s} {st : HState V d} (hw : P.runF s0 s w = some st) (ω : Word d R) :
    liveR (P.runF s0 T (cat w ω h)) * cyl P s0 c (cat w ω h)
      = cyl P s0 (preP (by omega) c) w * liveR (walkS P st.S (st.x, st.inc) R ω)
        * (liveR (P.runF (univSt (st.x, st.inc)) R ω)
          * (if sufOK P (st.x, st.inc) h c ω then 1 else 0)) := by
  have hcat : P.runF s0 T (cat w ω h) = P.runF st R ω := by
    rw [runF_cat, hw, Option.bind_some]
  rw [hcat]
  by_cases hl : (P.runF st R ω).isSome
  · have hl' := (isSome_runF_iff P st R ω).mp hl
    simp only [liveR, hl, hl'.1, hl'.2, if_true, one_mul, mul_one]
    have hd1 : ∀ (j : Fin (T + 1)) (hj : (j : ℕ) ≤ s),
        Hist.dart P s0 (cat w ω h) j = Hist.dart P s0 w ⟨j, by omega⟩ :=
      fun j hj => dart_cat_of_le P s0 w ω h j hj
    have hd2 : ∀ j : Fin (T + 1), s ≤ (j : ℕ) →
        Hist.dart P s0 (cat w ω h) j
          = Hist.dart P (univSt (st.x, st.inc)) ω ⟨(j : ℕ) - s, by have := j.isLt; omega⟩ := by
      intro j hj
      rw [dart_cat_of_ge P s0 w ω h j hj, hw, Option.bind_some, dart_eq_univ P hl]
    have key : Compat P s0 c (cat w ω h) ↔
        Compat P s0 (preP (by omega) c) w ∧ sufOK P (st.x, st.inc) h c ω := by
      constructor
      · intro hc
        refine ⟨fun j' hj' => ?_, fun j hsj hj => ?_⟩
        · have e := hc (Fin.castLE (by omega) j') hj'
          rw [hd1 _ (by simp; omega)] at e
          exact e
        · rw [hc j hj, hd2 j hsj.le]
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjs : (j : ℕ) ≤ s
        · have e := h1 ⟨j, by omega⟩ (by
            have : (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (s + 1)) : Fin (T + 1)) = j :=
              Fin.ext rfl
            simpa [preP, this] using hj)
          have : (Fin.castLE (by omega) (⟨j, by omega⟩ : Fin (s + 1)) : Fin (T + 1)) = j :=
            Fin.ext rfl
          simp only [preP, this] at e
          rw [e, hd1 j hjs]
        · rw [h2 j (by omega) hj, hd2 j (by omega)]
    unfold cyl
    by_cases hc : Compat P s0 c (cat w ω h)
    · rw [if_pos hc, if_pos (key.mp hc).1, if_pos (key.mp hc).2, one_mul]
    · rw [if_neg hc]
      by_cases h1 : Compat P s0 (preP (by omega) c) w
      · rw [if_pos h1, if_neg fun h2 => hc (key.mpr ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  · have hn : ¬((P.runF (univSt (st.x, st.inc)) R ω).isSome
        ∧ (walkS P st.S (st.x, st.inc) R ω).isSome) :=
      fun h' => hl ((isSome_runF_iff P st R ω).mpr h')
    simp only [liveR, hl, Bool.false_eq_true, if_false, zero_mul]
    by_cases h1 : (P.runF (univSt (st.x, st.inc)) R ω).isSome
    · have h2 : ¬(walkS P st.S (st.x, st.inc) R ω).isSome = true := fun h2 => hn ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

/-! ### Indicators -/

lemma indW_empty (S : Finset V) (a : Dart V d) {r : ℕ} (ω : Word d r) :
    indW P S a ∅ ω = liveR (walkS P S a r ω) := by
  unfold indW liveR
  rcases walkS P S a r ω with _ | e <;> simp

lemma indW_single (S : Finset V) (a : Dart V d) {r : ℕ} (i : Fin d) (ω : Word d r) :
    indW P S a {i} ω = liveR (walkS P S a (r + 1) (Fin.snoc ω i)) := by
  unfold indW liveR
  rw [walkS_snoc]
  rcases walkS P S a r ω with _ | e
  · simp
  · simp only [Option.elim_some, Option.bind_some, mem_singleton, forall_eq]

lemma indW_union (S : Finset V) (a : Dart V d) {r : ℕ} (I₁ I₂ : Finset (Fin d))
    (ω : Word d r) : indW P S a I₁ ω * indW P S a I₂ ω = indW P S a (I₁ ∪ I₂) ω := by
  unfold indW
  rcases walkS P S a r ω with _ | e
  · simp
  · simp only [Option.elim_some, mem_union]
    by_cases h1 : ∀ i ∈ I₁, (stepS P S i e).isSome = true
    · by_cases h2 : ∀ i ∈ I₂, (stepS P S i e).isSome = true
      · rw [if_pos h1, if_pos h2, if_pos (fun i hi => hi.elim (h1 i) (h2 i)), one_mul]
      · rw [if_neg h2, if_neg (show ¬∀ i, i ∈ I₁ ∨ i ∈ I₂ → (stepS P S i e).isSome = true from
          fun h => h2 fun i hi => h i (Or.inr hi)), mul_zero]
    · rw [if_neg h1, if_neg (show ¬∀ i, i ∈ I₁ ∨ i ∈ I₂ → (stepS P S i e).isSome = true from
          fun h => h1 fun i hi => h i (Or.inl hi)), zero_mul]

/-! ### Factorizations -/

/-- `G` factors at depth `s` through the dart `β` with order `n`. -/
def Fac (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (β : Dart V d) (n : ℕ)
    (G : Word d t → ℝ) : Prop :=
  ∃ (c : Pat V d s) (I : Finset (Fin d)) (g : Word d r → ℝ), order c ≤ n ∧ (∀ ω, |g ω| ≤ 1) ∧
    ∀ (w : Word d s) (st : HState V d), P.runF s0 s w = some st → (st.x, st.inc) = β →
      ∀ ω, liveR (P.runF s0 t (cat w ω h)) * G (cat w ω h) = cyl P s0 c w * indW P st.S β I ω * g ω

variable {P}

lemma Fac.mono {s0 : HState V d} {s r t : ℕ} {h : s + r = t} {β : Dart V d} {n n' : ℕ}
    {G : Word d t → ℝ} (hG : Fac P s0 h β n G) (hn : n ≤ n') : Fac P s0 h β n' G := by
  obtain ⟨c, I, g, hc, hg, hG⟩ := hG
  exact ⟨c, I, g, hc.trans hn, hg, hG⟩

/-- Merge two patterns (the first one wins on conflicts). -/
def patOr {α : Type*} {n : ℕ} (c₁ c₂ : Fin n → Option α) : Fin n → Option α :=
  fun j => (c₁ j).or (c₂ j)

lemma order_patOr_le {α : Type*} {n : ℕ} (c₁ c₂ : Fin n → Option α) :
    order (patOr c₁ c₂) ≤ order c₁ + order c₂ := by
  unfold order
  refine (card_le_card ?_).trans (card_union_le ({j | (c₁ j).isSome} : Finset (Fin n))
    ({j | (c₂ j).isSome} : Finset (Fin n)))
  intro j hj
  rw [mem_filter] at hj
  rw [mem_union, mem_filter, mem_filter]
  have := hj.2
  unfold patOr at this
  rcases h : c₁ j with _ | x
  · rw [h] at this; exact Or.inr ⟨mem_univ _, by simpa using this⟩
  · exact Or.inl ⟨mem_univ _, by simp⟩

variable (P)

lemma cyl_mul_cyl_of_compat (s0 : HState V d) {s : ℕ} (c₁ c₂ : Pat V d s)
    (hc : ∀ j, (c₁ j).isSome → (c₂ j).isSome → c₁ j = c₂ j) (w : Word d s) :
    cyl P s0 c₁ w * cyl P s0 c₂ w = cyl P s0 (patOr c₁ c₂) w := by
  have key : Compat P s0 (patOr c₁ c₂) w ↔ Compat P s0 c₁ w ∧ Compat P s0 c₂ w := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := h j (by simp only [patOr]; rcases h1 : c₁ j with _ | x <;> simp_all)
        simp only [patOr] at this
        rcases h1 : c₁ j with _ | x
        · simp [h1] at hj
        · rw [h1] at this; simpa [h1] using this
      · rcases h1 : c₁ j with _ | x
        · have := h j (by simp [patOr, h1, hj])
          simpa [patOr, h1] using this
        · have e := hc j (by simp [h1]) hj
          have := h j (by simp [patOr, h1])
          rw [← e, h1]
          simpa [patOr, h1] using this
    · rintro ⟨h1, h2⟩ j hj
      simp only [patOr] at hj ⊢
      rcases e : c₁ j with _ | x
      · rw [e] at hj
        simp only [Option.none_or] at hj ⊢
        exact h2 j hj
      · simp only [Option.some_or]
        rw [← e]
        exact h1 j (by simp [e])
  unfold cyl
  by_cases h1 : Compat P s0 c₁ w <;> by_cases h2 : Compat P s0 c₂ w <;> simp [h1, h2, key]

lemma cyl_mul_cyl_of_conflict (s0 : HState V d) {s : ℕ} (c₁ c₂ : Pat V d s)
    (hc : ¬∀ j, (c₁ j).isSome → (c₂ j).isSome → c₁ j = c₂ j) (w : Word d s) :
    cyl P s0 c₁ w * cyl P s0 c₂ w = 0 := by
  push Not at hc
  obtain ⟨j, h1, h2, h3⟩ := hc
  unfold cyl
  by_cases e1 : Compat P s0 c₁ w
  · by_cases e2 : Compat P s0 c₂ w
    · exact absurd ((e1 j h1).trans (e2 j h2).symm) h3
    · simp [e2]
  · simp [e1]

variable {P}

/-- Products of factoring functions factor (orders add). -/
theorem Fac.mul {s0 : HState V d} {s r t : ℕ} {h : s + r = t} {β : Dart V d} {n₁ n₂ : ℕ}
    {G₁ G₂ : Word d t → ℝ} (h₁ : Fac P s0 h β n₁ G₁) (h₂ : Fac P s0 h β n₂ G₂) :
    Fac P s0 h β (n₁ + n₂) (fun x => G₁ x * G₂ x) := by
  obtain ⟨c₁, I₁, g₁, hc₁, hg₁, hG₁⟩ := h₁
  obtain ⟨c₂, I₂, g₂, hc₂, hg₂, hG₂⟩ := h₂
  have split : ∀ (w : Word d s) (ω : Word d r),
      liveR (P.runF s0 t (cat w ω h)) * (G₁ (cat w ω h) * G₂ (cat w ω h))
        = (liveR (P.runF s0 t (cat w ω h)) * G₁ (cat w ω h))
          * (liveR (P.runF s0 t (cat w ω h)) * G₂ (cat w ω h)) := by
    intro w ω
    have := liveR_mul_self (P.runF s0 t (cat w ω h))
    calc _ = (liveR (P.runF s0 t (cat w ω h)) * liveR (P.runF s0 t (cat w ω h)))
          * (G₁ (cat w ω h) * G₂ (cat w ω h)) := by rw [this]
      _ = _ := by ring
  by_cases hc : ∀ j, (c₁ j).isSome → (c₂ j).isSome → c₁ j = c₂ j
  · refine ⟨patOr c₁ c₂, I₁ ∪ I₂, fun ω => g₁ ω * g₂ ω, ?_, ?_, ?_⟩
    · exact (order_patOr_le c₁ c₂).trans (add_le_add hc₁ hc₂)
    · intro ω
      rw [abs_mul]
      exact mul_le_one₀ (hg₁ ω) (abs_nonneg _) (hg₂ ω)
    · intro w st hw hβ ω
      rw [split, hG₁ w st hw hβ ω, hG₂ w st hw hβ ω, ← cyl_mul_cyl_of_compat P s0 c₁ c₂ hc w,
        ← indW_union]
      ring
  · refine ⟨patEmpty, ∅, fun _ => 0, by simp, fun _ => by simp, ?_⟩
    intro w st hw hβ ω
    rw [split, hG₁ w st hw hβ ω, hG₂ w st hw hβ ω]
    have := cyl_mul_cyl_of_conflict P s0 c₁ c₂ hc w
    calc cyl P s0 c₁ w * indW P st.S β I₁ ω * g₁ ω * (cyl P s0 c₂ w * indW P st.S β I₂ ω * g₂ ω)
        = (cyl P s0 c₁ w * cyl P s0 c₂ w) * (indW P st.S β I₁ ω * g₁ ω
            * (indW P st.S β I₂ ω * g₂ ω)) := by ring
      _ = _ := by rw [this]; ring

variable (P)

lemma order_preP_le {s T : ℕ} (hsT : s ≤ T) (c : Pat V d T) : order (preP hsT c) ≤ order c := by
  unfold order preP
  apply card_le_card_of_injOn (fun j : Fin (s + 1) => (Fin.castLE (by omega) j : Fin (T + 1)))
  · intro j hj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
    exact hj
  · intro a _ b _ hab
    exact Fin.castLE_injective _ hab

/-- A cylinder test factors. -/
theorem fac_cyl (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (β : Dart V d) {l : ℕ}
    (c : Pat V d t) (hc : order c ≤ l) : Fac P s0 h β l (cyl P s0 c) := by
  refine ⟨preP (by omega) c, ∅, fun ω => liveR (P.runF (univSt β) r ω)
    * (if sufOK P β h c ω then 1 else 0), (order_preP_le _ c).trans hc, ?_, ?_⟩
  · intro ω
    rw [abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · rw [abs_of_nonneg (liveR_nonneg _)]; exact liveR_le_one _
    · split_ifs <;> simp
  · intro w st hw hβ ω
    rw [live_mul_cyl P s0 h c hw ω, indW_empty, hβ]

/-- A pulled cylinder test factors, with slot set `{i}`. -/
theorem fac_pull (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (β : Dart V d) {l : ℕ}
    (i : Fin d) (c : Pat V d (t + 1)) (hc : order c ≤ l) :
    Fac P s0 h β l (Hist.pull P s0 i (cyl P s0 c)) := by
  have h' : s + (r + 1) = t + 1 := by omega
  refine ⟨preP (by omega) c, {i}, fun ω => liveR (P.runF (univSt β) (r + 1) (Fin.snoc ω i))
    * (if sufOK P β h' c (Fin.snoc ω i) then 1 else 0), (order_preP_le _ c).trans hc, ?_, ?_⟩
  · intro ω
    rw [abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · rw [abs_of_nonneg (liveR_nonneg _)]; exact liveR_le_one _
    · split_ifs <;> simp
  · intro w st hw hβ ω
    have e1 : liveR (P.runF s0 t (cat w ω h)) * Hist.pull P s0 i (cyl P s0 c) (cat w ω h)
        = liveR (P.runF s0 (t + 1) (cat w (Fin.snoc ω i : Word d (r + 1)) h'))
          * cyl P s0 c (cat w (Fin.snoc ω i : Word d (r + 1)) h') := by
      unfold Hist.pull
      rw [snoc_cat]
      by_cases hc1 : (P.runF s0 (t + 1) (cat w (Fin.snoc ω i : Word d (r + 1)) h')).isSome
      · have hc0 : (P.runF s0 t (cat w ω h)).isSome := by
          apply Hist.isSome_of_snoc P s0 (i := i)
          rwa [snoc_cat]
        simp only [liveR, hc1, hc0, if_true, one_mul]
      · simp only [liveR, hc1, Bool.false_eq_true, if_false, mul_zero, zero_mul]
    rw [e1, live_mul_cyl P s0 h' c hw (Fin.snoc ω i : Word d (r + 1)), indW_single, hβ]

/-- Every test factors with order `l`. -/
theorem fac_testVal (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (β : Dart V d) {l : ℕ} :
    ∀ x : Test V d t l, Fac P s0 h β l (testVal P s0 x)
  | Sum.inl c => fac_cyl P s0 h β c.1 c.2
  | Sum.inr ic => fac_pull P s0 h β ic.1 ic.2.1 ic.2.2

/-- **A product of four tests factors with order `4 l`.** -/
theorem fac_test4 (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (β : Dart V d) {l : ℕ}
    (a b a' b' : Test V d t l) :
    Fac P s0 h β (4 * l) (fun x => testVal P s0 a x * testVal P s0 b x
      * (testVal P s0 a' x * testVal P s0 b' x)) := by
  have := ((fac_testVal P s0 h β a).mul (fac_testVal P s0 h β b)).mul
    ((fac_testVal P s0 h β a').mul (fac_testVal P s0 h β b'))
  exact this.mono (by omega)

/-- **A factoring function is a coordinate functional of the prefix vectors**: its suffix
expectation (including liveness) is `√J₀ ⟪vec w, u⟫` with `‖u‖ ≤ 1`, for every prefix `w` that is
dead or ends at `β`. -/
theorem sufE_eq_inner (s0 : HState V d) {s r t : ℕ} (h : s + r = t) (β : Dart V d) {k n : ℕ}
    (hn : n ≤ k) {G : Word d t → ℝ} (hG : Fac P s0 h β n G) {J0 : ℝ} (hJ : 0 < J0) :
    ∃ u : EuclideanSpace ℝ (Idx V d s r), ‖u‖ ≤ 1 ∧ ∀ w : Word d s,
      (∀ st, P.runF s0 s w = some st → (st.x, st.inc) = β) →
        sufE h (fun x => liveR (P.runF s0 t x) * G x) w = √J0 * ⟪vec P s0 k J0 β r w, u⟫ := by
  obtain ⟨c, I, g, hc, hg, hG⟩ := hG
  refine ⟨uvec r c I g, norm_uvec_le c I g hg, fun w hw => ?_⟩
  rcases hw' : P.runF s0 s w with _ | st
  · rw [vec_of_none P s0 k J0 β r hw', inner_zero_left, mul_zero]
    unfold sufE
    refine sum_eq_zero fun ω _ => ?_
    dsimp only
    rw [runF_cat, hw']
    simp [liveR]
  · have hβ := hw st hw'
    rw [inner_vec_uvec P s0 k hJ β r hw' c (hc.trans hn) I g]
    unfold sufE
    refine sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [hG w st hw' hβ ω]

end Sample

end CriticalCounting.Walks.HardCore
