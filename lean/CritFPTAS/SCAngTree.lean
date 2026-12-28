import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# SC-ANG, part 1: weighted word trees (ANG-POWER / PSH, generic layer)

Shared spin-core nodes **ANG-POWER** and **PSH** of `reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3,
in the generality of an abstract rooted tree whose nodes are root-first words over a finite
alphabet `α` (a node `γ = [i₁, …, iₖ]` is reached from the root by the slots `i₁, …, iₖ`).

Sources (quoted in the docstrings below):
* `paper/parts/exterior.tex`, Lemma `descend`: "Under the nominal stopped walk with uniform choices,
  `Ŵ^{ρ₊}` has bounded expectation at any stopping time. Its running maximum before stopping, with
  exponent any fixed positive `b < ρ₊` on `Ŵ`, has bounded expectation." Proof: "After one step
  `Ŵ^{ρ₊}`, set to zero upon failure, is a nonnegative supermartingale by (raised). The first step
  and the change of its nominal normalization cost bounded factors. The stopping bound and the first
  crossing argument imply the moment assertions, and Hölder at first entrance gives (firstholder)."
* `proof/clocks.md` §2: "the product of the inflated weights in (C5) has bounded `p_*`-moment at
  every fixed length and stopping time by iteration. Its maximum has bounded moments of every
  smaller positive order, by the first crossing bound."
* G3 check M1 (PSH): "Take any finite tree with branching ≤ d, activities ≤ λ_c, any assignment, and
  a prefix-free set S. Then Σ_{γ∈S} ∏_{t<|γ|} a_t ≤ C·(Σ_{γ∈S} d^{−|γ|})^{1−1/b}. Proof: iterate C5⁺
  to get Σ_S ∏ d^{b−1}a^b ≤ 1, then apply Hölder."
* `proof/cuts.md` (P7) / `proof/arms.md` (A5): "at an internal update the squared displacement is
  at most `1/d` times the sum of the child squared displacements … bounds its total by a constant
  times the square root of the stopped nominal mass."

## Conventions
* `μ γ i ≥ 0` is the nominal (walk) probability of slot `i` at node `γ` (node-dependent, so a root
  with `d+1` slots and noninitial rows with `d` slots fit the same frame); `∑ᵢ μ γ i ≤ 1`.
* `w γ i ≥ 0` is the (possibly inflated) angular weight of the edge `γ → γ ++ [i]`; a failed or
  unavailable slot has weight `0`.
* The **row condition** with exponent `b` is `∑ᵢ μ γ i · (w γ i)^b ≤ 1` at every noninitial node
  and `≤ K` at the root (the bounded root factor of the sources). For hard-core descents it is the
  (C5) inequality of `SCAngC5T` (instance in `SCAngHC`).
* `pathW ν γ = ∏ ν (prefix) (letter)` along `γ`; `maxW w γ = max_{τ prefix of γ} pathW w τ`
  (characterised by `pathW_le_maxW` and `maxW_le`).

## Contents (all proved here; no hypotheses beyond the displayed ones)
* `stopSum_le` (STOP-SUM): substochastic rows ⇒ `∑_{σ∈S} pathW ν σ ≤ K` for every finite prefix-free
  `S` ("bounded expectation at any stopping time").
* `superMean_le` (TREE-SUPER): a function below its `ν`-mean off a prefix-free set is bounded at the
  root by its stopped `ν`-sum (the RMS form of the "√ stopped mass" bound).
* `psh` / `psh_uniform` (PSH).
* `cross_le` (first crossing bound) and `maxMoment_le` (maximal moments of every order `p < b`).
-/

noncomputable section

open Finset

namespace CritFPTAS.SCAng

variable {α : Type*}

/-! ### Words, path products and running maxima -/

/-- The node function seen from child `i` of the root: `shift f i δ = f (i :: δ)`. -/
def shift {β : Type*} (f : List α → β) (i : α) : List α → β := fun δ => f (i :: δ)

@[simp] lemma shift_apply {β : Type*} (f : List α → β) (i : α) (δ : List α) :
    shift f i δ = f (i :: δ) := rfl

/-- Product of node-dependent edge weights along a root-first word:
`pathW ν [i₁, …, iₖ] = ν [] i₁ · ν [i₁] i₂ ⋯ ν [i₁, …, iₖ₋₁] iₖ`. -/
def pathW : (List α → α → ℝ) → List α → ℝ
  | _, [] => 1
  | ν, i :: γ => ν [] i * pathW (shift ν i) γ

/-- Running maximum of the path product over the prefixes of a word (including the empty prefix,
whose product is `1`). See `pathW_le_maxW` and `maxW_le`. -/
def maxW : (List α → α → ℝ) → List α → ℝ
  | _, [] => 1
  | w, i :: γ => max 1 (w [] i * maxW (shift w i) γ)

/-- A finite set of words is prefix-free (its cylinders are disjoint): the stopped nodes of a
stopping rule. -/
def PrefixFree (S : Finset (List α)) : Prop := ∀ a ∈ S, ∀ b ∈ S, a <+: b → a = b

@[simp] lemma pathW_nil (ν : List α → α → ℝ) : pathW ν [] = 1 := rfl

@[simp] lemma pathW_cons (ν : List α → α → ℝ) (i : α) (γ : List α) :
    pathW ν (i :: γ) = ν [] i * pathW (shift ν i) γ := rfl

@[simp] lemma maxW_nil (w : List α → α → ℝ) : maxW w [] = 1 := rfl

@[simp] lemma maxW_cons (w : List α → α → ℝ) (i : α) (γ : List α) :
    maxW w (i :: γ) = max 1 (w [] i * maxW (shift w i) γ) := rfl

lemma pathW_nonneg {ν : List α → α → ℝ} (h : ∀ γ i, 0 ≤ ν γ i) (γ : List α) : 0 ≤ pathW ν γ := by
  induction γ generalizing ν with
  | nil => simp
  | cons i γ ih => exact mul_nonneg (h [] i) (ih fun δ j => h (i :: δ) j)

/-- Appending one letter multiplies by the weight of the last edge. -/
lemma pathW_append_single (ν : List α → α → ℝ) (γ : List α) (j : α) :
    pathW ν (γ ++ [j]) = pathW ν γ * ν γ j := by
  induction γ generalizing ν with
  | nil => simp [pathW]
  | cons i γ ih =>
    simp only [List.cons_append, pathW_cons, ih (shift ν i), shift_apply]
    ring

lemma pathW_mul (μ w : List α → α → ℝ) (γ : List α) :
    pathW μ γ * pathW w γ = pathW (fun δ j => μ δ j * w δ j) γ := by
  induction γ generalizing μ w with
  | nil => simp
  | cons i γ ih =>
    simp only [pathW_cons]
    rw [show shift (fun δ j => μ δ j * w δ j) i = fun δ j => shift μ i δ j * shift w i δ j from rfl,
      ← ih (shift μ i) (shift w i)]
    ring

lemma pathW_rpow {w : List α → α → ℝ} (hw : ∀ γ i, 0 ≤ w γ i) (b : ℝ) (γ : List α) :
    pathW w γ ^ b = pathW (fun δ j => w δ j ^ b) γ := by
  induction γ generalizing w with
  | nil => simp
  | cons i γ ih =>
    simp only [pathW_cons]
    rw [Real.mul_rpow (hw [] i) (pathW_nonneg (ν := shift w i) (fun δ j => hw (i :: δ) j) γ),
      ih (w := shift w i) (fun δ j => hw (i :: δ) j)]
    rfl

lemma pathW_const (c : ℝ) (γ : List α) : pathW (fun _ _ => c) γ = c ^ γ.length := by
  induction γ with
  | nil => simp
  | cons i γ ih =>
    simp only [pathW_cons, List.length_cons, pow_succ]
    rw [show shift (fun (_ : List α) (_ : α) => c) i = fun _ _ => c from rfl, ih]
    ring

lemma one_le_maxW (w : List α → α → ℝ) (γ : List α) : 1 ≤ maxW w γ := by
  cases γ with
  | nil => simp
  | cons i γ => exact le_max_left _ _

lemma maxW_nonneg (w : List α → α → ℝ) (γ : List α) : 0 ≤ maxW w γ :=
  le_trans zero_le_one (one_le_maxW w γ)

/-- Every prefix product is at most the running maximum. -/
lemma pathW_le_maxW {w : List α → α → ℝ} (hw : ∀ γ i, 0 ≤ w γ i) {τ γ : List α}
    (h : τ <+: γ) : pathW w τ ≤ maxW w γ := by
  induction γ generalizing w τ with
  | nil =>
    rw [List.prefix_nil.1 h]; simp
  | cons i γ ih =>
    cases τ with
    | nil => simpa using one_le_maxW w (i :: γ)
    | cons j τ =>
      obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      simp only [pathW_cons, maxW_cons]
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (ih (w := shift w j) (fun δ k => hw (j :: δ) k) h') (hw [] j)

/-- The running maximum is the least upper bound of the prefix products. -/
lemma maxW_le {w : List α → α → ℝ} (hw : ∀ γ i, 0 ≤ w γ i) {γ : List α} {M : ℝ}
    (h : ∀ τ, τ <+: γ → pathW w τ ≤ M) : maxW w γ ≤ M := by
  induction γ generalizing w M with
  | nil => simpa using h [] (List.prefix_refl _)
  | cons i γ ih =>
    have h1 : (1 : ℝ) ≤ M := by simpa using h [] List.nil_prefix
    simp only [maxW_cons]
    refine max_le h1 ?_
    rcases (hw [] i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · have hM : maxW (shift w i) γ ≤ M / w [] i := by
        refine ih (w := shift w i) (fun δ k => hw (i :: δ) k) fun τ hτ => ?_
        rw [le_div_iff₀ hpos]
        have := h (i :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩)
        simp only [pathW_cons] at this
        linarith
      calc w [] i * maxW (shift w i) γ ≤ w [] i * (M / w [] i) :=
            mul_le_mul_of_nonneg_left hM hpos.le
        _ = M := by field_simp

/-! ### First-letter decomposition of a finite set of words -/

section Decomp

variable [Fintype α] [DecidableEq α]

/-- The words of `S` that start with `i`, with `i` removed. -/
def sub (S : Finset (List α)) (i : α) : Finset (List α) :=
  (S.filter fun σ => σ.head? = some i).image List.tail

lemma mem_sub {S : Finset (List α)} {i : α} {τ : List α} : τ ∈ sub S i ↔ i :: τ ∈ S := by
  simp only [sub, mem_image, mem_filter]
  constructor
  · rintro ⟨σ, ⟨hσ, hh⟩, rfl⟩
    cases σ with
    | nil => simp at hh
    | cons g σ =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [hh] at hσ; simpa using hσ
  · intro h
    exact ⟨i :: τ, ⟨h, rfl⟩, rfl⟩

lemma sum_split {S : Finset (List α)} (h0 : [] ∉ S) (F : List α → ℝ) :
    ∑ σ ∈ S, F σ = ∑ i, ∑ τ ∈ sub S i, F (i :: τ) := by
  rw [← sum_fiberwise_of_maps_to (g := List.head?) (t := univ) (fun _ _ => mem_univ _),
    Fintype.sum_option]
  have hnone : ∑ σ ∈ S with σ.head? = none, F σ = 0 := by
    refine sum_eq_zero fun σ hσ => ?_
    rw [mem_filter, List.head?_eq_none_iff] at hσ
    exact absurd (hσ.2 ▸ hσ.1) h0
  rw [hnone, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [sub, sum_image]
  · refine sum_congr rfl fun σ hσ => ?_
    rw [mem_filter] at hσ
    cases σ with
    | nil => simp at hσ
    | cons g σ =>
      simp only [List.head?_cons, Option.some.injEq] at hσ
      rw [hσ.2, List.tail_cons]
  · intro σ₁ h₁ σ₂ h₂ he
    rw [coe_filter, Set.mem_ofPred_eq] at h₁ h₂
    cases σ₁ with
    | nil => simp at h₁
    | cons g₁ σ₁ =>
      cases σ₂ with
      | nil => simp at h₂
      | cons g₂ σ₂ =>
        simp only [List.head?_cons, Option.some.injEq] at h₁ h₂
        simp only [List.tail_cons] at he
        rw [h₁.2, h₂.2, he]

lemma sub_prefixFree {S : Finset (List α)} (hS : PrefixFree S) (i : α) : PrefixFree (sub S i) :=
  fun a ha b hb hab => List.cons_injective
    (hS _ (mem_sub.1 ha) _ (mem_sub.1 hb) (List.cons_prefix_cons.2 ⟨rfl, hab⟩))

lemma sub_length {S : Finset (List α)} {N : ℕ} (h : ∀ σ ∈ S, σ.length ≤ N + 1) (i : α) :
    ∀ τ ∈ sub S i, τ.length ≤ N := fun τ hτ => by
  have := h _ (mem_sub.1 hτ); simp at this; omega

lemma eq_singleton_nil {S : Finset (List α)} (hS : PrefixFree S) (h0 : [] ∈ S) : S = {[]} :=
  eq_singleton_iff_unique_mem.2 ⟨h0, fun σ hσ => (hS [] h0 σ hσ List.nil_prefix).symm⟩

end Decomp

/-! ### STOP-SUM: substochastic trees and prefix-free sets -/

section StopSum

variable [Fintype α] [DecidableEq α]

theorem stopSum_le_one : ∀ (N : ℕ) (ν : List α → α → ℝ), (∀ γ i, 0 ≤ ν γ i) →
    (∀ γ, ∑ i, ν γ i ≤ 1) → ∀ S : Finset (List α), PrefixFree S → (∀ σ ∈ S, σ.length ≤ N) →
      ∑ σ ∈ S, pathW ν σ ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro ν _ _ S hS hlen
    by_cases h0 : ([] : List α) ∈ S
    · rw [eq_singleton_nil hS h0]; simp
    · have : S = ∅ := eq_empty_of_forall_notMem fun σ hσ => h0 (by
        have h' : σ = [] := List.eq_nil_of_length_eq_zero (by have := hlen σ hσ; omega)
        rw [h'] at hσ; exact hσ)
      rw [this]; simp
  | succ N ih =>
    intro ν hν0 hν1 S hS hlen
    by_cases h0 : ([] : List α) ∈ S
    · rw [eq_singleton_nil hS h0]; simp
    rw [sum_split h0]
    calc ∑ i, ∑ τ ∈ sub S i, pathW ν (i :: τ)
        = ∑ i, ν [] i * ∑ τ ∈ sub S i, pathW (shift ν i) τ := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]; rfl
      _ ≤ ∑ i, ν [] i * 1 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hν0 [] i)
          exact ih (shift ν i) (fun δ j => hν0 _ j) (fun δ => hν1 _) (sub S i)
            (sub_prefixFree hS i) (sub_length hlen i)
      _ ≤ 1 := by simpa using hν1 []

/-- **STOP-SUM** (bounded stopped moments; exterior.tex Lemma `descend`, "bounded expectation at any
stopping time"). If the rows of `ν ≥ 0` sum to at most `1` at every noninitial node and to at most
`K ≥ 1` at the root, then every finite prefix-free set of nodes has total `ν`-path weight at most
`K`. -/
theorem stopSum_le (ν : List α → α → ℝ) (hν0 : ∀ γ i, 0 ≤ ν γ i) {K : ℝ} (hK : 1 ≤ K)
    (hroot : ∑ i, ν [] i ≤ K) (hrow : ∀ γ, γ ≠ [] → ∑ i, ν γ i ≤ 1)
    (S : Finset (List α)) (hS : PrefixFree S) : ∑ σ ∈ S, pathW ν σ ≤ K := by
  by_cases h0 : ([] : List α) ∈ S
  · rw [eq_singleton_nil hS h0]; simpa using hK
  rw [sum_split h0]
  set N := S.sup List.length
  have hlen : ∀ σ ∈ S, σ.length ≤ N + 1 := fun σ hσ =>
    le_trans (le_sup (f := List.length) hσ) (Nat.le_succ _)
  calc ∑ i, ∑ τ ∈ sub S i, pathW ν (i :: τ)
      = ∑ i, ν [] i * ∑ τ ∈ sub S i, pathW (shift ν i) τ := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]; rfl
    _ ≤ ∑ i, ν [] i * 1 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hν0 [] i)
        exact stopSum_le_one N (shift ν i) (fun δ j => hν0 _ j)
          (fun δ => hrow _ (List.cons_ne_nil _ _)) (sub S i) (sub_prefixFree hS i)
          (sub_length hlen i)
    _ ≤ K := by simpa using hroot

/-- **STOP-SUM, weight form**: with nominal probabilities `μ` and angular weights `w` satisfying the
row condition with exponent `b`, the `b`-th power of the path product has stopped expectation at
most `K` (the source's "`Ŵ^{ρ₊}` has bounded expectation at any stopping time"). -/
theorem stopMoment_le (μ w : List α → α → ℝ) (hμ0 : ∀ γ i, 0 ≤ μ γ i) (hw0 : ∀ γ i, 0 ≤ w γ i)
    {b K : ℝ} (hK : 1 ≤ K) (hroot : ∑ i, μ [] i * w [] i ^ b ≤ K)
    (hrow : ∀ γ, γ ≠ [] → ∑ i, μ γ i * w γ i ^ b ≤ 1)
    (S : Finset (List α)) (hS : PrefixFree S) :
    ∑ σ ∈ S, pathW μ σ * pathW w σ ^ b ≤ K := by
  have e : ∀ σ, pathW μ σ * pathW w σ ^ b = pathW (fun δ j => μ δ j * w δ j ^ b) σ := fun σ => by
    rw [pathW_rpow hw0, pathW_mul]
  simp only [e]
  exact stopSum_le _ (fun γ i => mul_nonneg (hμ0 γ i) (Real.rpow_nonneg (hw0 γ i) b)) hK hroot
    hrow S hS

end StopSum

/-! ### TREE-SUPER: stopped super-mean-value bound -/

section Super

variable [Fintype α] [DecidableEq α]

/-- **TREE-SUPER** (`cuts.md` (P7), `arms.md` (A5): "at an internal update the squared displacement
is at most `1/d` times the sum of the child squared displacements … bounds its total by a constant
times the square root of the stopped nominal mass"). Let `S` be a finite prefix-free set of nodes of
depth `≤ R` (the first discrepancies). If `f` is at most its `ν`-mean at every node of depth `< R`
with no prefix in `S`, and `f ≤ 0` at the depth-`R` nodes with no prefix in `S`, then
`f [] ≤ ∑_{σ∈S} pathW ν σ · f σ`. -/
theorem superMean_le : ∀ (R : ℕ) (ν : List α → α → ℝ) (f : List α → ℝ) (S : Finset (List α)),
    (∀ γ i, 0 ≤ ν γ i) → PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
    (∀ γ, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → f γ ≤ ∑ i, ν γ i * f (γ ++ [i])) →
    (∀ γ, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → f γ ≤ 0) →
      f [] ≤ ∑ σ ∈ S, pathW ν σ * f σ := by
  intro R
  induction R with
  | zero =>
    intro ν f S _ hS hlen _ hleaf
    by_cases h0 : ([] : List α) ∈ S
    · rw [eq_singleton_nil hS h0]; simp
    · have hS0 : S = ∅ := eq_empty_of_forall_notMem fun σ hσ => h0 (by
        have h' : σ = [] := List.eq_nil_of_length_eq_zero (by have := hlen σ hσ; omega)
        rw [h'] at hσ; exact hσ)
      rw [hS0, sum_empty]
      refine hleaf [] rfl fun σ hσ => ?_
      rw [hS0] at hσ; simp at hσ
  | succ R ih =>
    intro ν f S hν0 hS hlen hrow hleaf
    by_cases h0 : ([] : List α) ∈ S
    · rw [eq_singleton_nil hS h0]; simp
    have hnot : ∀ σ ∈ S, ¬ σ <+: ([] : List α) := fun σ hσ hp => h0 (List.prefix_nil.1 hp ▸ hσ)
    have hstep := hrow [] (by simp) hnot
    -- children
    have hchild : ∀ i, f [i] ≤ ∑ τ ∈ sub S i, pathW (shift ν i) τ * f (i :: τ) := by
      intro i
      have hpre : ∀ (δ : List α), (∀ τ ∈ sub S i, ¬ τ <+: δ) → ∀ σ ∈ S, ¬ σ <+: i :: δ := by
        intro δ hδ σ hσ hp
        cases σ with
        | nil => exact h0 hσ
        | cons g σ =>
          obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
          exact hδ σ (mem_sub.2 hσ) hp'
      have := ih (shift ν i) (shift f i) (sub S i) (fun δ j => hν0 _ j) (sub_prefixFree hS i)
        (sub_length hlen i)
        (fun δ hδ hδS => by
          have := hrow (i :: δ) (by simp; omega) (hpre δ hδS)
          simpa [shift] using this)
        (fun δ hδ hδS => hleaf (i :: δ) (by simp [hδ]) (hpre δ hδS))
      simpa [shift] using this
    calc f [] ≤ ∑ i, ν [] i * f ([] ++ [i]) := hstep
      _ ≤ ∑ i, ν [] i * ∑ τ ∈ sub S i, pathW (shift ν i) τ * f (i :: τ) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by simpa using hchild i) (hν0 [] i)
      _ = ∑ σ ∈ S, pathW ν σ * f σ := by
          rw [sum_split h0]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun τ _ => ?_
          simp only [pathW_cons]; ring

end Super

/-! ### PSH: the powered route-sum bound -/

section PSH

variable [Fintype α] [DecidableEq α]

/-- **PSH** (G3 check M1; exterior.tex (firstholder), "Hölder at first entrance"). Under the row
condition with exponent `b ≥ 1` (root factor `K`), for every finite prefix-free set `S` of nodes,
`∑_{σ∈S} pathW μ σ · pathW w σ ≤ K^{1/b} · (∑_{σ∈S} pathW μ σ)^{1 - 1/b}`. -/
theorem psh (μ w : List α → α → ℝ) (hμ0 : ∀ γ i, 0 ≤ μ γ i) (hw0 : ∀ γ i, 0 ≤ w γ i)
    {b K : ℝ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hroot : ∑ i, μ [] i * w [] i ^ b ≤ K)
    (hrow : ∀ γ, γ ≠ [] → ∑ i, μ γ i * w γ i ^ b ≤ 1)
    (S : Finset (List α)) (hS : PrefixFree S) :
    ∑ σ ∈ S, pathW μ σ * pathW w σ ≤ K ^ b⁻¹ * (∑ σ ∈ S, pathW μ σ) ^ (1 - b⁻¹) := by
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg S hb (pathW μ) (pathW w)
    (pathW_nonneg hμ0) (pathW_nonneg hw0)
  have hM := stopMoment_le μ w hμ0 hw0 hK hroot hrow S hS
  have hM0 : 0 ≤ ∑ σ ∈ S, pathW μ σ * pathW w σ ^ b :=
    sum_nonneg fun σ _ => mul_nonneg (pathW_nonneg hμ0 σ) (Real.rpow_nonneg (pathW_nonneg hw0 σ) b)
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 (by linarith)
  have h2 : (∑ σ ∈ S, pathW μ σ * pathW w σ ^ b) ^ b⁻¹ ≤ K ^ b⁻¹ :=
    Real.rpow_le_rpow hM0 hM hb0
  have h1 : 0 ≤ (∑ σ ∈ S, pathW μ σ) ^ (1 - b⁻¹) :=
    Real.rpow_nonneg (sum_nonneg fun σ _ => pathW_nonneg hμ0 σ) _
  calc ∑ σ ∈ S, pathW μ σ * pathW w σ
      ≤ (∑ σ ∈ S, pathW μ σ) ^ (1 - b⁻¹) * (∑ σ ∈ S, pathW μ σ * pathW w σ ^ b) ^ b⁻¹ := hH
    _ ≤ (∑ σ ∈ S, pathW μ σ) ^ (1 - b⁻¹) * K ^ b⁻¹ := mul_le_mul_of_nonneg_left h2 h1
    _ = K ^ b⁻¹ * (∑ σ ∈ S, pathW μ σ) ^ (1 - b⁻¹) := mul_comm _ _

/-- **PSH, source form** (G3 check M1): for edge factors `a ≥ 0` on a tree with nominal weight
`d^{-|γ|}`, if `d⁻¹ ∑ᵢ (d·a γ i)^b ≤ 1` at every noninitial node (the (C5) row inequality with
`w = d·a`) and `≤ K` at the root, then for every finite prefix-free set `S`,
`∑_{γ∈S} ∏ a ≤ K^{1/b} (∑_{γ∈S} d^{-|γ|})^{1-1/b}`. -/
theorem psh_uniform (a : List α → α → ℝ) (ha : ∀ γ i, 0 ≤ a γ i) {d b K : ℝ} (hd : 0 < d)
    (hb : 1 ≤ b) (hK : 1 ≤ K) (hroot : d⁻¹ * ∑ i, (d * a [] i) ^ b ≤ K)
    (hrow : ∀ γ, γ ≠ [] → d⁻¹ * ∑ i, (d * a γ i) ^ b ≤ 1)
    (S : Finset (List α)) (hS : PrefixFree S) :
    ∑ γ ∈ S, pathW a γ ≤ K ^ b⁻¹ * (∑ γ ∈ S, d⁻¹ ^ γ.length) ^ (1 - b⁻¹) := by
  have h := psh (fun _ _ => d⁻¹) (fun γ i => d * a γ i) (fun _ _ => (inv_pos.2 hd).le)
    (fun γ i => mul_nonneg hd.le (ha γ i)) hb hK (by rw [← mul_sum]; exact hroot)
    (fun γ hγ => by rw [← mul_sum]; exact hrow γ hγ) S hS
  have e1 : ∀ γ, pathW (fun _ _ => d⁻¹) γ * pathW (fun γ i => d * a γ i) γ = pathW a γ := by
    intro γ
    rw [pathW_mul]
    congr 1
    funext δ j
    field_simp
  rw [sum_congr rfl fun γ _ => e1 γ] at h
  simpa only [pathW_const] using h

end PSH

/-! ### Fixed-length walks: total mass, first crossing, maximal moments -/

section Walks

variable [Fintype α]

lemma sum_ofFn_succ (T : ℕ) (F : List α → ℝ) :
    ∑ f : Fin (T + 1) → α, F (List.ofFn f) = ∑ i, ∑ g : Fin T → α, F (i :: List.ofFn g) := by
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

/-- Total nominal mass of the walks of length `T` is at most one. -/
theorem mass_le_one : ∀ (T : ℕ) (μ : List α → α → ℝ), (∀ γ i, 0 ≤ μ γ i) →
    (∀ γ, ∑ i, μ γ i ≤ 1) → ∑ f : Fin T → α, pathW μ (List.ofFn f) ≤ 1 := by
  intro T
  induction T with
  | zero => intro μ _ _; simp
  | succ T ih =>
    intro μ hμ0 hμ1
    rw [sum_ofFn_succ]
    calc ∑ i, ∑ g : Fin T → α, pathW μ (i :: List.ofFn g)
        = ∑ i, μ [] i * ∑ g : Fin T → α, pathW (shift μ i) (List.ofFn g) := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]; rfl
      _ ≤ ∑ i, μ [] i * 1 := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih _ (fun δ j => hμ0 _ j) (fun δ => hμ1 _)) (hμ0 [] i)
      _ ≤ 1 := by simpa using hμ1 []

/-- **First crossing bound** (clocks.md §2 / exterior.tex Lemma `descend`), started at `c ≥ 0`:
under the row condition with exponent `b > 0` (root factor `K ≥ 1`) and substochastic nominal rows,
the nominal mass of the length-`T` walks whose running maximum of `c · pathW w` reaches `y > 0` is
at most `K (c/y)^b`. -/
theorem cross_le : ∀ (T : ℕ) (μ w : List α → α → ℝ), (∀ γ i, 0 ≤ μ γ i) →
    (∀ γ, ∑ i, μ γ i ≤ 1) → (∀ γ i, 0 ≤ w γ i) → ∀ {b K : ℝ}, 0 < b → 1 ≤ K →
    (∑ i, μ [] i * w [] i ^ b ≤ K) → (∀ γ, γ ≠ [] → ∑ i, μ γ i * w γ i ^ b ≤ 1) →
    ∀ {c y : ℝ}, 0 ≤ c → 0 < y →
      ∑ f : Fin T → α, pathW μ (List.ofFn f) * (if y ≤ c * maxW w (List.ofFn f) then 1 else 0)
        ≤ K * (c / y) ^ b := by
  intro T
  induction T with
  | zero =>
    intro μ w _ _ _ b K hb hK _ _ c y hc hy
    simp only [Finset.univ_unique, List.ofFn_zero, pathW_nil, maxW_nil, mul_one, one_mul,
      sum_singleton]
    split_ifs with h
    · have : 1 ≤ c / y := by rw [le_div_iff₀ hy]; linarith
      have := Real.one_le_rpow this hb.le
      nlinarith
    · exact mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg hc hy.le) b)
  | succ T ih =>
    intro μ w hμ0 hμ1 hw0 b K hb hK hroot hrow c y hc hy
    by_cases hyc : y ≤ c
    · calc ∑ f : Fin (T + 1) → α, pathW μ (List.ofFn f) *
              (if y ≤ c * maxW w (List.ofFn f) then 1 else 0)
          ≤ ∑ f : Fin (T + 1) → α, pathW μ (List.ofFn f) :=
            sum_le_sum fun f _ => by
              have := pathW_nonneg hμ0 (List.ofFn f)
              split_ifs <;> nlinarith
        _ ≤ 1 := mass_le_one _ μ hμ0 hμ1
        _ ≤ K * (c / y) ^ b := by
            have : 1 ≤ c / y := by rw [le_div_iff₀ hy]; linarith
            have := Real.one_le_rpow this hb.le
            nlinarith
    push Not at hyc
    rw [sum_ofFn_succ T (fun γ => pathW μ γ * (if y ≤ c * maxW w γ then 1 else 0))]
    have hterm : ∀ i, ∑ g : Fin T → α, pathW μ (i :: List.ofFn g) *
        (if y ≤ c * maxW w (i :: List.ofFn g) then 1 else 0) ≤
        μ [] i * (1 * ((c * w [] i) / y) ^ b) := by
      intro i
      have hind : ∀ g : Fin T → α, (if y ≤ c * maxW w (i :: List.ofFn g) then (1 : ℝ) else 0) =
          (if y ≤ (c * w [] i) * maxW (shift w i) (List.ofFn g) then 1 else 0) := by
        intro g
        have hiff : y ≤ c * maxW w (i :: List.ofFn g) ↔
            y ≤ (c * w [] i) * maxW (shift w i) (List.ofFn g) := by
          rw [maxW_cons, mul_max_of_nonneg _ _ hc, mul_one, ← mul_assoc, le_max_iff]
          constructor
          · rintro (h | h)
            · linarith
            · exact h
          · exact fun h => Or.inr h
        exact if_congr hiff rfl rfl
      calc ∑ g : Fin T → α, pathW μ (i :: List.ofFn g) *
            (if y ≤ c * maxW w (i :: List.ofFn g) then 1 else 0)
          = μ [] i * ∑ g : Fin T → α, pathW (shift μ i) (List.ofFn g) *
              (if y ≤ (c * w [] i) * maxW (shift w i) (List.ofFn g) then 1 else 0) := by
            rw [mul_sum]
            refine sum_congr rfl fun g _ => ?_
            rw [hind g, pathW_cons]; ring
        _ ≤ μ [] i * (1 * ((c * w [] i) / y) ^ b) := by
            refine mul_le_mul_of_nonneg_left ?_ (hμ0 [] i)
            exact ih (shift μ i) (shift w i) (fun δ j => hμ0 _ j) (fun δ => hμ1 _)
              (fun δ j => hw0 _ j) hb le_rfl (hrow _ (List.cons_ne_nil _ _))
              (fun δ _ => hrow _ (List.cons_ne_nil _ _)) (mul_nonneg hc (hw0 [] i)) hy
    calc ∑ i, ∑ g : Fin T → α, pathW μ (i :: List.ofFn g) *
          (if y ≤ c * maxW w (i :: List.ofFn g) then 1 else 0)
        ≤ ∑ i, μ [] i * (1 * ((c * w [] i) / y) ^ b) := sum_le_sum fun i _ => hterm i
      _ = (c / y) ^ b * ∑ i, μ [] i * w [] i ^ b := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [one_mul, mul_div_right_comm, Real.mul_rpow (div_nonneg hc hy.le) (hw0 [] i)]
          ring
      _ ≤ (c / y) ^ b * K :=
          mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg (div_nonneg hc hy.le) b)
      _ = K * (c / y) ^ b := mul_comm _ _

/-- Discrete layer cake: for `1 ≤ M < 2^J` and `p ≥ 0`,
`M^p ≤ 2^p ∑_{j<J} (2^j)^p 1{2^j ≤ M}`. -/
lemma layer_cake {p : ℝ} (hp : 0 ≤ p) : ∀ (J : ℕ) {M : ℝ}, 1 ≤ M → M < 2 ^ J →
    M ^ p ≤ 2 ^ p * ∑ j ∈ range J, ((2 : ℝ) ^ j) ^ p * (if (2 : ℝ) ^ j ≤ M then 1 else 0) := by
  intro J
  induction J with
  | zero => intro M h1 h2; simp at h2; linarith
  | succ J ih =>
    intro M h1 h2
    have hnn : ∀ j, 0 ≤ ((2 : ℝ) ^ j) ^ p * (if (2 : ℝ) ^ j ≤ M then 1 else 0) := fun j => by
      have := Real.rpow_nonneg (pow_nonneg (zero_le_two (α := ℝ)) j) p
      split_ifs <;> nlinarith
    have h2p : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg zero_le_two p
    rw [sum_range_succ]
    by_cases hJ : M < 2 ^ J
    · have := ih h1 hJ
      nlinarith [hnn J]
    · push Not at hJ
      rw [if_pos hJ, mul_one]
      have hsum : 0 ≤ ∑ j ∈ range J, ((2 : ℝ) ^ j) ^ p * (if (2 : ℝ) ^ j ≤ M then 1 else 0) :=
        sum_nonneg fun j _ => hnn j
      have hMp : M ^ p ≤ ((2 : ℝ) ^ (J + 1)) ^ p :=
        Real.rpow_le_rpow (by linarith) h2.le hp
      have e : ((2 : ℝ) ^ (J + 1)) ^ p = 2 ^ p * ((2 : ℝ) ^ J) ^ p := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]; ring
      rw [e] at hMp
      nlinarith

/-- The maximal-moment constant `2^p K / (1 - 2^{p-b})`. -/
def maxMomentC (K b p : ℝ) : ℝ := 2 ^ p * K / (1 - 2 ^ (p - b))

/-- **Maximal moments** (ANG-POWER; clocks.md §2 "Its maximum has bounded moments of every smaller
positive order, by the first crossing bound"; exterior.tex Lemma `descend`). Under the row condition
with exponent `b` (root factor `K ≥ 1`) and substochastic nominal rows, for every `0 < p < b` and
every length `T`, the `p`-th moment of the running maximum of the angular product over the nominal
walk is at most `maxMomentC K b p`.
Stopping and failure (v2 docstring note, statement review P3): encode a stopped or failed walk by
stochastic nominal rows (`∑ᵢ μ γ i = 1`) that continue after the stop with zero weights `w = 0`, so
that the running maximum is frozen at the stop; a walk killed through missing `μ`-mass drops out of
the length-`T` sum and its maximum is lost. -/
theorem maxMoment_le (μ w : List α → α → ℝ) (hμ0 : ∀ γ i, 0 ≤ μ γ i)
    (hμ1 : ∀ γ, ∑ i, μ γ i ≤ 1) (hw0 : ∀ γ i, 0 ≤ w γ i) {b K p : ℝ} (hp : 0 < p) (hpb : p < b)
    (hK : 1 ≤ K) (hroot : ∑ i, μ [] i * w [] i ^ b ≤ K)
    (hrow : ∀ γ, γ ≠ [] → ∑ i, μ γ i * w γ i ^ b ≤ 1) (T : ℕ) :
    ∑ f : Fin T → α, pathW μ (List.ofFn f) * maxW w (List.ofFn f) ^ p ≤ maxMomentC K b p := by
  have hb : 0 < b := lt_trans hp hpb
  -- a common dyadic ceiling for the finitely many walks
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (∑ f : Fin T → α, maxW w (List.ofFn f))
    (one_lt_two (α := ℝ))
  have hMJ : ∀ f : Fin T → α, maxW w (List.ofFn f) < 2 ^ J := fun f =>
    lt_of_le_of_lt (single_le_sum (f := fun f => maxW w (List.ofFn f))
      (fun f _ => maxW_nonneg w _) (mem_univ f)) hJ
  set r : ℝ := (2 : ℝ) ^ (p - b) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hcross : ∀ j : ℕ, ∑ f : Fin T → α, pathW μ (List.ofFn f) *
      (if (2 : ℝ) ^ j ≤ maxW w (List.ofFn f) then 1 else 0) ≤ K * (1 / 2 ^ j) ^ b := by
    intro j
    have := cross_le T μ w hμ0 hμ1 hw0 hb hK hroot hrow (c := 1) (y := 2 ^ j) zero_le_one
      (by positivity)
    simpa using this
  have hterm : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ p * (K * (1 / 2 ^ j) ^ b) = K * r ^ j := by
    intro j
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    rw [one_div, Real.inv_rpow h2j.le, ← Real.rpow_neg h2j.le]
    rw [show ((2 : ℝ) ^ j) ^ p * (K * ((2 : ℝ) ^ j) ^ (-b)) =
        K * (((2 : ℝ) ^ j) ^ p * ((2 : ℝ) ^ j) ^ (-b)) by ring, ← Real.rpow_add h2j]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), hr,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  have hgeom : ∑ j ∈ range J, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne J, ← neg_sub 1 (r ^ J), ← neg_sub 1 r, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le J]) (by linarith)
  have h2p : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg zero_le_two p
  have hlc : ∀ f : Fin T → α, pathW μ (List.ofFn f) * maxW w (List.ofFn f) ^ p ≤
      ∑ j ∈ range J, 2 ^ p * (((2 : ℝ) ^ j) ^ p * (pathW μ (List.ofFn f) *
        (if (2 : ℝ) ^ j ≤ maxW w (List.ofFn f) then 1 else 0))) := by
    intro f
    have h := layer_cake hp.le J (one_le_maxW w (List.ofFn f)) (hMJ f)
    have hm := pathW_nonneg hμ0 (List.ofFn f)
    calc pathW μ (List.ofFn f) * maxW w (List.ofFn f) ^ p
        ≤ pathW μ (List.ofFn f) * (2 ^ p * ∑ j ∈ range J, ((2 : ℝ) ^ j) ^ p *
            (if (2 : ℝ) ^ j ≤ maxW w (List.ofFn f) then 1 else 0)) :=
          mul_le_mul_of_nonneg_left h hm
      _ = _ := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
  calc ∑ f : Fin T → α, pathW μ (List.ofFn f) * maxW w (List.ofFn f) ^ p
      ≤ ∑ f : Fin T → α, ∑ j ∈ range J, 2 ^ p * (((2 : ℝ) ^ j) ^ p * (pathW μ (List.ofFn f) *
          (if (2 : ℝ) ^ j ≤ maxW w (List.ofFn f) then 1 else 0))) := sum_le_sum fun f _ => hlc f
    _ = ∑ j ∈ range J, 2 ^ p * (((2 : ℝ) ^ j) ^ p * ∑ f : Fin T → α, pathW μ (List.ofFn f) *
          (if (2 : ℝ) ^ j ≤ maxW w (List.ofFn f) then 1 else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, mul_sum]
    _ ≤ ∑ j ∈ range J, 2 ^ p * (((2 : ℝ) ^ j) ^ p * (K * (1 / 2 ^ j) ^ b)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcross j)
          (Real.rpow_nonneg (by positivity) p)) h2p
    _ = 2 ^ p * K * ∑ j ∈ range J, r ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [hterm j]; ring
    _ ≤ 2 ^ p * K * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg h2p (by linarith))
    _ = maxMomentC K b p := by
        unfold maxMomentC; rw [← hr]; ring

end Walks

end CritFPTAS.SCAng
