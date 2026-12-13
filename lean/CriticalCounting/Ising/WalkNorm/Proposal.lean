import CriticalCounting.Ising.WalkNorm.Epoch
import CriticalCounting.Ising.Proposal.Words
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.Rotate

/-!
# The proposal walk as a `Chain`, oriented cycles of the residual, and `r_R`

This file instantiates the abstract killed walk of `CriticalCounting.Ising.WalkNorm.Epoch` with
the nonbacktracking proposal of Section 1.1 of *Critical Ising and Hard-Core Counting: compact
self-contained proof*, and defines the cycle function of Section 1.3:

> For a nonnegative vertex function `R`, let `M(R)` be the supremum, over loose starts and
> incoming darts, of the expected sum of `R` before the first repeated vertex or kill in the
> proposal above. Write `r_R(x) = ∑_{C ∋ x} w(C) exp(∑_{v ∈ C} R(v))`.

## Definitions

* `propChain H pf ps hΔ hinj U`: the walk on the darts of the port expansion `X = H.expand Δ pf ps`
  in the residual `U`; from a loose start `x` the first dart has law `rootLaw` (`w(f)h(f)/3`), from
  an incoming dart `e` the next dart has law `proposal` (`w(f)h(f)/h(e)` on present forward
  nonbacktracking darts), the rest is killed.  Valid starts: loose starts at ports of `U` and
  present darts.
* `Link f g`: `g` continues `f` without backtracking (`tail g = head f`, `g ≠ rev f`).
* `IsOCyc U x c`: the word `c = [c₁, …, c_L]` of present darts is an *oriented simple cycle rooted
  at `x`*: consecutive darts link, the last links to the first (closing, nonbacktracking), the
  last dart enters `x`, and the heads of `c₁, …, c_L` are distinct (they are the `L` vertices of the
  cycle, `x` being the last).  `OCyc U x` is the finite set of these words.
* `wexp R c = w(c) · exp(∑_{v ∈ C} R(v))` with `w(c) = ∏ w(c_i)` (`wordWeight`).
* `rR U R x = (1/2) ∑_{c ∈ OCyc U x} wexp R c`: every simple cycle of the residual through `x` is
  traversed from `x` in exactly two orientations, so this is the paper's
  `r_R(x) = ∑_{C ∋ x} w(C) exp(∑_{v∈C} R(v))`.

## Main results

* `pathProb_inr`, `pathProb_inl`: the chain's word probabilities are `wordProb`/`rootWordProb`.
* `inv_three_d_mul_le_pathProb`: following an oriented cycle from a position at its root (first
  dart not the reverse of the incoming dart) has probability at least `w(c)/(3d)`.
* `pathProb_le`: every word has probability at most `d · w(word)`.
* `IsOCyc.rotate`, `IsOCyc.reverse`, `wexp_rotate`, `wexp_reverse`: re-rooting and reversing
  oriented cycles.
* `prefSum_le`: along any nonbacktracking word `fs` (port expansion, `Δ ≥ 3`),
  `∑_{j=1}^{|fs|} w(f₁ ⋯ f_j) ≤ d + (d+1)/(d−1)` (internal runs have length at most `d`, by
  `hNum_link`).

## Deviations

* `r_R` is written as half the sum over oriented rooted cycle words (the bijection with
  unoriented cycles, two orientations per cycle, is not formalized).  For a multigraph `H` with
  parallel edges, 2-cycles are included, consistent with "connected even subgraphs".
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.WalkNorm

open CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}

section Chain

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

/-- **The proposal of Section 1.1 as a killed walk on darts** of the port expansion, in the
residual `U`. -/
def propChain (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (U : Finset (V × Fin Δ)) : Chain (XDart V E Δ) (V × Fin Δ) where
  head := dartHead (H.expand Δ pf ps)
  law := Sum.elim (rootLaw H pf ps U) (proposal H pf ps U)
  valid := Sum.elim (· ∈ U) (Present H pf ps U)
  law_nonneg := by
    rintro (x | e) f
    · exact rootLaw_nonneg H pf ps hΔ U x f
    · exact proposal_nonneg H pf ps hΔ U e f
  sum_law_le := by
    rintro (x | e)
    · exact rootLaw_sum_le H pf ps hΔ hinj U x
    · exact row_sum_le H pf ps hΔ hinj U e
  valid_step := by
    rintro (x | e) f hf
    · simp only [Sum.elim_inl, rootLaw] at hf
      split_ifs at hf with h
      · exact h.2
      · exact absurd rfl hf
    · simp only [Sum.elim_inr, proposal] at hf
      split_ifs at hf with h
      · exact h.2.2
      · exact absurd rfl hf

variable (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U

@[simp] lemma propChain_head : (K).head = dartHead (H.expand Δ pf ps) := rfl

@[simp] lemma propChain_law_inl (x : V × Fin Δ) : (K).law (Sum.inl x) = rootLaw H pf ps U x := rfl

@[simp] lemma propChain_law_inr (e : XDart V E Δ) :
    (K).law (Sum.inr e) = proposal H pf ps U e := rfl

@[simp] lemma propChain_valid_inl (x : V × Fin Δ) : (K).valid (Sum.inl x) ↔ x ∈ U := Iff.rfl

@[simp] lemma propChain_valid_inr (e : XDart V E Δ) :
    (K).valid (Sum.inr e) ↔ Present H pf ps U e := Iff.rfl

lemma pathProb_inr (e : XDart V E Δ) (fs : List (XDart V E Δ)) :
    (K).pathProb (Sum.inr e) fs = wordProb H pf ps U e fs := by
  induction fs generalizing e with
  | nil => rfl
  | cons f fs ih => simp [Chain.pathProb, wordProb, ih]

lemma pathProb_inl (x : V × Fin Δ) (fs : List (XDart V E Δ)) :
    (K).pathProb (Sum.inl x) fs = rootWordProb H pf ps U x fs := by
  cases fs with
  | nil => rfl
  | cons f fs => simp [Chain.pathProb, rootWordProb, pathProb_inr]

end Chain

/-! ### Darts: reversal and links -/

section Links

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

@[simp] lemma rev_rev (f : XDart V E Δ) : rev (rev f) = f := by
  obtain ⟨e, b⟩ := f; simp [rev]

lemma rev_injective : Function.Injective (rev : XDart V E Δ → XDart V E Δ) :=
  fun a b h => by rw [← rev_rev a, h, rev_rev]

@[simp] lemma dartTail_rev (f : XDart V E Δ) :
    dartTail (H.expand Δ pf ps) (rev f) = dartHead (H.expand Δ pf ps) f := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

@[simp] lemma dartHead_rev (f : XDart V E Δ) :
    dartHead (H.expand Δ pf ps) (rev f) = dartTail (H.expand Δ pf ps) f := by
  obtain ⟨e, _ | _⟩ := f <;> rfl

@[simp] lemma w_rev (f : XDart V E Δ) : w (rev f) = w f := by
  obtain ⟨_ | _, b⟩ := f <;> rfl

lemma present_rev {U : Finset (V × Fin Δ)} {f : XDart V E Δ} :
    Present H pf ps U (rev f) ↔ Present H pf ps U f := by
  simp [Present, and_comm]

/-- `g` continues `f` without backtracking (presence not required). -/
def Link (f g : XDart V E Δ) : Prop :=
  dartTail (H.expand Δ pf ps) g = dartHead (H.expand Δ pf ps) f ∧ g ≠ rev f

lemma link_rev_iff (f g : XDart V E Δ) : Link H pf ps (rev g) (rev f) ↔ Link H pf ps f g := by
  simp only [Link, dartTail_rev, dartHead_rev, rev_rev]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun h => h2 h.symm⟩

lemma step_iff_link {U : Finset (V × Fin Δ)} {e f : XDart V E Δ} :
    Step H pf ps U e f ↔ Link H pf ps e f ∧ Present H pf ps U f := by
  simp [Step, Link, and_assoc]

/-- A chain of links of present darts is a word. -/
lemma isWord_of_chain {U : Finset (V × Fin Δ)} :
    ∀ (e : XDart V E Δ) (fs : List (XDart V E Δ)), (e :: fs).IsChain (Link H pf ps) →
      (∀ f ∈ fs, Present H pf ps U f) → IsWord H pf ps U e fs
  | _, [], _, _ => trivial
  | e, f :: fs, hc, hp => by
    rw [List.isChain_cons_cons] at hc
    exact ⟨step_iff_link H pf ps |>.mpr ⟨hc.1, hp f List.mem_cons_self⟩,
      isWord_of_chain f fs hc.2 fun g hg => hp g (List.mem_cons_of_mem _ hg)⟩

/-- An invalid word has probability `0`. -/
lemma wordProb_eq_zero_of_not_isWord {U : Finset (V × Fin Δ)} :
    ∀ (e : XDart V E Δ) (fs : List (XDart V E Δ)), ¬ IsWord H pf ps U e fs →
      wordProb H pf ps U e fs = 0
  | _, [], h => absurd trivial h
  | e, f :: fs, h => by
    rw [wordProb]
    by_cases hs : Step H pf ps U e f
    · rw [wordProb_eq_zero_of_not_isWord f fs fun hw => h ⟨hs, hw⟩, mul_zero]
    · rw [proposal, if_neg hs, zero_mul]

/-- Every word from a dart has probability at most `d` times its weight. -/
lemma wordProb_le (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e : XDart V E Δ)
    (fs : List (XDart V E Δ)) : wordProb H pf ps U e fs ≤ dR Δ * wordWeight fs := by
  by_cases hw : IsWord H pf ps U e fs
  · exact (wordProb_bounds H pf ps hΔ U e fs hw).2
  · rw [wordProb_eq_zero_of_not_isWord H pf ps e fs hw]
    exact mul_nonneg (dR_pos hΔ).le (wordWeight_nonneg hΔ fs)

/-- Every word from a loose root has probability at most its weight. -/
lemma rootWordProb_le (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
    (fs : List (XDart V E Δ)) : rootWordProb H pf ps U x fs ≤ wordWeight fs := by
  cases fs with
  | nil => simp [rootWordProb, wordWeight]
  | cons f fs =>
    by_cases hr : IsRootWord H pf ps U x (f :: fs)
    · rw [rootWordProb_eq H pf ps hΔ U x f fs hr]
      have hh := h_le_one hΔ ((f :: fs).getLast (List.cons_ne_nil f fs))
      have hW := wordWeight_nonneg hΔ (f :: fs)
      nlinarith
    · rw [rootWordProb]
      have : rootLaw H pf ps U x f * wordProb H pf ps U f fs = 0 := by
        by_cases h1 : dartTail (H.expand Δ pf ps) f = x ∧ Present H pf ps U f
        · rw [wordProb_eq_zero_of_not_isWord H pf ps f fs (fun hw => hr ⟨h1, hw⟩), mul_zero]
        · rw [rootLaw, if_neg h1, zero_mul]
      rw [this]
      exact wordWeight_nonneg hΔ _

end Links

/-! ### Oriented cycles -/

section Cycles

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

/-- An oriented simple cycle of the residual `U` rooted at `x`, as a word of darts. -/
structure IsOCyc (U : Finset (V × Fin Δ)) (x : V × Fin Δ) (c : List (XDart V E Δ)) : Prop where
  ne_nil : c ≠ []
  present : ∀ f ∈ c, Present H pf ps U f
  chain : Cycle.Chain (Link H pf ps) (c : Cycle (XDart V E Δ))
  root : ∀ l ∈ c.getLast?, dartHead (H.expand Δ pf ps) l = x
  nodup : (c.map (dartHead (H.expand Δ pf ps))).Nodup

open Classical in
/-- The finite set of oriented simple cycles of the residual `U` rooted at `x`. -/
def OCyc (U : Finset (V × Fin Δ)) (x : V × Fin Δ) : Finset (List (XDart V E Δ)) :=
  (words (XDart V E Δ) (Fintype.card (V × Fin Δ))).filter (IsOCyc H pf ps U x)

/-- `w(C) exp(∑_{v ∈ C} R(v))` for an oriented cycle word. -/
def wexp (R : V × Fin Δ → ℝ) (c : List (XDart V E Δ)) : ℝ :=
  wordWeight c * Real.exp ((c.map fun f => R (dartHead (H.expand Δ pf ps) f)).sum)

/-- **The cycle function `r_R`** of Section 1.3: half the sum over oriented rooted cycle words
(each simple cycle through `x` has two orientations from `x`). -/
def rR (U : Finset (V × Fin Δ)) (R : V × Fin Δ → ℝ) (x : V × Fin Δ) : ℝ :=
  (1 / 2) * ∑ c ∈ OCyc H pf ps U x, wexp H pf ps R c

lemma wexp_nonneg (hΔ : 2 ≤ Δ) (R : V × Fin Δ → ℝ) (c : List (XDart V E Δ)) :
    0 ≤ wexp H pf ps R c :=
  mul_nonneg (wordWeight_nonneg hΔ c) (Real.exp_pos _).le

lemma rR_nonneg (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (R : V × Fin Δ → ℝ) (x : V × Fin Δ) :
    0 ≤ rR H pf ps U R x :=
  mul_nonneg (by norm_num) (sum_nonneg fun c _ => wexp_nonneg H pf ps hΔ R c)

lemma length_le_of_isOCyc {U : Finset (V × Fin Δ)} {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U x c) : c.length ≤ Fintype.card (V × Fin Δ) := by
  have := hc.nodup.length_le_card
  simpa using this

lemma mem_OCyc {U : Finset (V × Fin Δ)} {x : V × Fin Δ} {c : List (XDart V E Δ)} :
    c ∈ OCyc H pf ps U x ↔ IsOCyc H pf ps U x c := by
  classical
  simp only [OCyc, mem_filter, mem_words, and_iff_right_iff_imp]
  exact length_le_of_isOCyc H pf ps

variable {H pf ps}

namespace IsOCyc

variable {U : Finset (V × Fin Δ)} {x : V × Fin Δ} {c : List (XDart V E Δ)}

/-- The closed chain: the last dart, followed by the cycle. -/
lemma chain_getLast (hc : IsOCyc H pf ps U x c) :
    (c.getLast hc.ne_nil :: c).IsChain (Link H pf ps) :=
  (Cycle.chain_ne_nil _ hc.ne_nil).mp hc.chain

lemma chain' (hc : IsOCyc H pf ps U x c) : c.IsChain (Link H pf ps) :=
  hc.chain_getLast.tail

lemma head_getLast (hc : IsOCyc H pf ps U x c) :
    dartHead (H.expand Δ pf ps) (c.getLast hc.ne_nil) = x :=
  hc.root _ (List.getLast?_eq_some_getLast hc.ne_nil)

lemma link_last_first (hc : IsOCyc H pf ps U x c) :
    Link H pf ps (c.getLast hc.ne_nil) (c.head hc.ne_nil) := by
  have h := hc.chain_getLast
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  exact (List.isChain_cons_cons.mp h).1

/-- The first dart of a cycle rooted at `x` leaves `x`. -/
lemma tail_head (hc : IsOCyc H pf ps U x c) :
    dartTail (H.expand Δ pf ps) (c.head hc.ne_nil) = x := by
  rw [hc.link_last_first.1, hc.head_getLast]

/-- Re-rooting: the rotation of an oriented cycle by `k` is an oriented cycle rooted at the head
of its new last dart. -/
lemma rotate (hc : IsOCyc H pf ps U x c) (k : ℕ) :
    ∀ l ∈ (c.rotate k).getLast?,
      IsOCyc H pf ps U (dartHead (H.expand Δ pf ps) l) (c.rotate k) := by
  intro l hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Ne, List.rotate_eq_nil_iff]; exact hc.ne_nil
  · intro f hf; exact hc.present f (List.mem_rotate.mp hf)
  · have : ((c.rotate k : List _) : Cycle (XDart V E Δ)) = (c : Cycle _) :=
      (Cycle.coe_eq_coe.mpr ⟨k, rfl⟩).symm
    rw [this]; exact hc.chain
  · intro l' hl'
    rw [hl] at hl'
    cases hl'
    rfl
  · rw [List.map_rotate, List.nodup_rotate]; exact hc.nodup

/-- The tails of a closed chain are the heads, rotated. -/
lemma map_tail_perm (hc : IsOCyc H pf ps U x c) :
    (c.map (dartTail (H.expand Δ pf ps))).Perm (c.map (dartHead (H.expand Δ pf ps))) := by
  have key : ∀ (g : XDart V E Δ) (m : List (XDart V E Δ)), (g :: m).IsChain (Link H pf ps) →
      m.map (dartTail (H.expand Δ pf ps)) = (g :: m).dropLast.map (dartHead (H.expand Δ pf ps)) := by
    intro g m
    induction m generalizing g with
    | nil => intro; simp
    | cons g' m ih =>
      intro hch
      rw [List.isChain_cons_cons] at hch
      rw [List.map_cons, ih g' hch.2, hch.1.1]
      simp
  have h := key _ _ hc.chain_getLast
  rw [h]
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  -- `dropLast (last :: a :: l) = last :: dropLast (a :: l)`
  rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil a l), List.map_cons]
  conv_rhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil a l), List.map_append]
  simp only [List.map_cons, List.map_nil]
  exact List.perm_append_singleton _ _ |>.symm

/-- Reversal: reversing the darts of an oriented cycle gives an oriented cycle with the same
root. -/
lemma reverse (hc : IsOCyc H pf ps U x c) : IsOCyc H pf ps U x ((c.map rev).reverse) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hc.ne_nil
  · intro f hf
    simp only [List.mem_reverse, List.mem_map] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact (present_rev H pf ps).mpr (hc.present g hg)
  · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
    have hs : List.IsChain (Link H pf ps) (a :: (l ++ [a])) :=
      (Cycle.chain_coe_cons _ a l).mp hc.chain
    have e1 : ((((a :: l).map rev).reverse : List (XDart V E Δ)) : Cycle (XDart V E Δ)) =
        ((rev a :: (l.map rev).reverse : List (XDart V E Δ)) : Cycle (XDart V E Δ)) := by
      rw [List.map_cons, List.reverse_cons]
      exact (Cycle.coe_cons_eq_coe_append _ _).symm
    rw [e1, Cycle.chain_coe_cons]
    have e2 : rev a :: ((l.map rev).reverse ++ [rev a]) =
        ((a :: (l ++ [a])).map rev).reverse := by simp
    rw [e2, List.isChain_reverse, List.isChain_map]
    exact hs.imp fun f g hfg => (link_rev_iff H pf ps f g).mpr hfg
  · intro l hl
    have hne := hc.ne_nil
    obtain ⟨a, m, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.map_cons, List.reverse_cons, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.mem_def, Option.some.injEq] at hl
    subst hl
    rw [dartHead_rev]
    exact hc.tail_head
  · rw [List.map_reverse, List.nodup_reverse, List.map_map]
    have : (dartHead (H.expand Δ pf ps) ∘ rev) = dartTail (H.expand Δ pf ps) := by
      funext f; simp
    rw [this]
    exact hc.map_tail_perm.nodup_iff.mpr hc.nodup

end IsOCyc

variable (H pf ps)

lemma wordWeight_rotate (c : List (XDart V E Δ)) (k : ℕ) :
    wordWeight (c.rotate k) = wordWeight c := by
  unfold wordWeight
  exact ((List.rotate_perm c k).map w).prod_eq

lemma wexp_rotate (R : V × Fin Δ → ℝ) (c : List (XDart V E Δ)) (k : ℕ) :
    wexp H pf ps R (c.rotate k) = wexp H pf ps R c := by
  unfold wexp
  rw [wordWeight_rotate, ((List.rotate_perm c k).map _).sum_eq]

lemma wexp_reverse {U : Finset (V × Fin Δ)} {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U x c) (R : V × Fin Δ → ℝ) :
    wexp H pf ps R ((c.map rev).reverse) = wexp H pf ps R c := by
  unfold wexp wordWeight
  rw [List.map_reverse, List.prod_reverse, List.map_map, List.map_reverse, List.sum_reverse,
    List.map_map]
  have h1 : (w ∘ rev : XDart V E Δ → ℝ) = w := by funext f; simp
  have h2 : ((fun f => R (dartHead (H.expand Δ pf ps) f)) ∘ rev : XDart V E Δ → ℝ) =
      R ∘ dartTail (H.expand Δ pf ps) := by funext f; simp
  rw [h1, h2]
  congr 2
  rw [← List.map_map, (hc.map_tail_perm.map R).sum_eq, List.map_map]
  rfl

end Cycles

/-! ### Following a cycle, and the cost of runs -/

section Follow

instance : DecidablePred (IsExt : XDart V E Δ → Prop) :=
  fun f => inferInstanceAs (Decidable (f.1.isRight = true))

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (hΔ : 2 ≤ Δ)
  (hinj : Function.Injective (H.endPort pf ps)) (U : Finset (V × Fin Δ))

local notation "K" => propChain H pf ps hΔ hinj U

/-- The first dart of `c` is a legal continuation of the position `q` (no backtracking along the
incoming dart). -/
def Followable (q : (V × Fin Δ) ⊕ XDart V E Δ) (c : List (XDart V E Δ)) : Prop :=
  ∀ e, q = Sum.inr e → ∀ f ∈ c.head?, f ≠ rev e

/-- **Following an oriented cycle** rooted at the current vertex, from a position whose incoming
dart (if any) is not reversed by the first dart, has probability at least `w(c)/(3d)`. -/
theorem inv_three_d_mul_le_pathProb {x : V × Fin Δ} {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U x c) {q : (V × Fin Δ) ⊕ XDart V E Δ} (hq : (K).vert q = x)
    (hf : Followable q c) : wordWeight c / (3 * dR Δ) ≤ (K).pathProb q c := by
  have hd := dR_pos hΔ
  have hW := wordWeight_nonneg hΔ c
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  have hpres : ∀ f ∈ l, Present H pf ps U f := fun f hf => hc.present f (List.mem_cons_of_mem _ hf)
  rcases q with y | e
  · rw [pathProb_inl]
    have hy : y = x := hq
    subst hy
    have hroot : IsRootWord H pf ps U y (a :: l) :=
      ⟨⟨hc.tail_head, hc.present a List.mem_cons_self⟩,
        isWord_of_chain H pf ps a l hc.chain' hpres⟩
    obtain ⟨r, hr1, _, hr⟩ := rootWordProb_ratio H pf ps hΔ U y a l hroot
    rw [hr]
    calc wordWeight (a :: l) / (3 * dR Δ) = wordWeight (a :: l) * (1 / (3 * dR Δ)) := by ring
      _ ≤ wordWeight (a :: l) * r := mul_le_mul_of_nonneg_left hr1 hW
  · rw [pathProb_inr]
    have hx : dartHead (H.expand Δ pf ps) e = x := hq
    have hlink : Link H pf ps e a := ⟨by rw [hx]; exact hc.tail_head, hf e rfl a rfl⟩
    have hw : IsWord H pf ps U e (a :: l) :=
      isWord_of_chain H pf ps e (a :: l) (List.isChain_cons_cons.mpr ⟨hlink, hc.chain'⟩)
        (fun f hf => hc.present f hf)
    have := (wordProb_bounds H pf ps hΔ U e (a :: l) hw).1
    calc wordWeight (a :: l) / (3 * dR Δ) ≤ wordWeight (a :: l) / dR Δ := by
          apply div_le_div_of_nonneg_left hW hd; linarith
      _ ≤ _ := this

/-- Every word has probability at most `d` times its weight. -/
lemma pathProb_le (q : (V × Fin Δ) ⊕ XDart V E Δ) (fs : List (XDart V E Δ)) :
    (K).pathProb q fs ≤ dR Δ * wordWeight fs := by
  rcases q with y | e
  · rw [pathProb_inl]
    have := rootWordProb_le H pf ps hΔ U y fs
    have h1 := one_le_dR hΔ
    have hW := wordWeight_nonneg hΔ fs
    nlinarith
  · rw [pathProb_inr]; exact wordProb_le H pf ps hΔ U e fs

/-! #### Internal runs -/

/-- Along a nonbacktracking link of two internal darts, `hNum` (the number of ports remaining in
the direction of travel) drops by one. -/
lemma hNum_link {f g : XDart V E Δ} (hf : ¬ IsExt f) (hg : ¬ IsExt g)
    (hl : Link H pf ps f g) : hNum g + 1 = hNum f := by
  obtain ⟨p | e, b⟩ := f
  swap; · simp [IsExt] at hf
  obtain ⟨q | e', b'⟩ := g
  swap; · simp [IsExt] at hg
  obtain ⟨h1, h2⟩ := hl
  have hp := p.2.isLt
  have hq := q.2.isLt
  cases b <;> cases b'
  · -- down, down: `(v, p+1) → (v, p)`, then `(v, q+1) → (v, q)` with `q + 1 = p`
    simp only [tail_down, head_down] at h1
    have := congrArg (fun y => (y.2 : ℕ)) h1
    simp only [portHi, portLo] at this
    simp only [hNum]; omega
  · -- down then up: the up dart leaves `(v, p)`, i.e. it is the reverse
    exfalso
    simp only [tail_up, head_down] at h1
    exact h2 (by rw [portLo_injective h1]; rfl)
  · exfalso
    simp only [tail_down, head_up] at h1
    exact h2 (by rw [portHi_injective h1]; rfl)
  · simp only [tail_up, head_up] at h1
    have := congrArg (fun y => (y.2 : ℕ)) h1
    simp only [portHi, portLo] at this
    simp only [hNum]; omega

/-- `prefSum fs = ∑_{j=1}^{|fs|} w(f₁ ⋯ f_j)`. -/
def prefSum : List (XDart V E Δ) → ℝ
  | [] => 0
  | f :: fs => w f * (1 + prefSum fs)

lemma prefSum_eq_sum (fs : List (XDart V E Δ)) :
    prefSum fs = ∑ j ∈ Finset.range fs.length, wordWeight (fs.take (j + 1)) := by
  induction fs with
  | nil => simp [prefSum]
  | cons f fs ih =>
    rw [List.length_cons, Finset.sum_range_succ' (fun j => wordWeight ((f :: fs).take (j + 1)))]
    have h1 : ∀ j, wordWeight ((f :: fs).take (j + 1 + 1)) = w f * wordWeight (fs.take (j + 1)) := by
      intro j; simp [wordWeight, List.take_succ_cons]
    have h0 : wordWeight ((f :: fs).take (0 + 1)) = w f := by simp [wordWeight]
    simp only [h1, h0]
    rw [prefSum, ih, mul_add, mul_one, Finset.mul_sum, add_comm]

/-- The constant `(d + 1)/(d − 1)`: the bound for `prefSum` from an external dart. -/
def sExt (Δ : ℕ) : ℝ := (dR Δ + 1) / (dR Δ - 1)

/-- **Runs are short.** Along a nonbacktracking word starting with an external dart,
`prefSum ≤ (d+1)/(d−1)`; starting with an internal dart `g`, `prefSum ≤ hNum g + (d+1)/(d−1)`. -/
lemma prefSum_le_aux (hΔ3 : 3 ≤ Δ) :
    ∀ (g : XDart V E Δ) (fs : List (XDart V E Δ)), (g :: fs).IsChain (Link H pf ps) →
      prefSum (g :: fs) ≤ (if IsExt g then 0 else (hNum g : ℝ)) + sExt Δ := by
  have hd2 : (2 : ℝ) ≤ dR Δ := by unfold dR; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have hd1 : 0 < dR Δ - 1 := by linarith
  have hs0 : 0 ≤ sExt Δ := div_nonneg (by linarith) hd1.le
  have hsfix : (1 + dR Δ + sExt Δ) / dR Δ = sExt Δ := by
    unfold sExt; field_simp; ring
  have hΔ2 : 2 ≤ Δ := by omega
  intro g fs
  induction fs generalizing g with
  | nil =>
    intro _
    by_cases hg : IsExt g
    · rw [if_pos hg, prefSum, prefSum, w_of_isExt hg, zero_add, add_zero, mul_one]
      calc 1 / dR Δ ≤ (1 + dR Δ + sExt Δ) / dR Δ := by
            apply div_le_div_of_nonneg_right _ (by linarith); linarith
        _ = sExt Δ := hsfix
    · rw [if_neg hg, prefSum, prefSum, w_of_not_isExt hg, add_zero, mul_one]
      have : (1 : ℝ) ≤ hNum g := by exact_mod_cast one_le_hNum hΔ2 g
      linarith
  | cons g' fs ih =>
    intro hch
    rw [List.isChain_cons_cons] at hch
    have ih' := ih g' hch.2
    have hNg' : ((if IsExt g' then 0 else (hNum g' : ℝ))) ≤ dR Δ := by
      split_ifs
      · linarith
      · unfold dR; exact_mod_cast hNum_le g'
    by_cases hg : IsExt g
    · rw [if_pos hg, zero_add, prefSum, w_of_isExt hg]
      calc 1 / dR Δ * (1 + prefSum (g' :: fs)) ≤ 1 / dR Δ * (1 + dR Δ + sExt Δ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ = (1 + dR Δ + sExt Δ) / dR Δ := by ring
        _ = sExt Δ := hsfix
    · rw [if_neg hg, prefSum, w_of_not_isExt hg, one_mul]
      by_cases hg' : IsExt g'
      · rw [if_pos hg', zero_add] at ih'
        have : (1 : ℝ) ≤ hNum g := by exact_mod_cast one_le_hNum hΔ2 g
        linarith
      · rw [if_neg hg'] at ih'
        have := hNum_link H pf ps hg hg' hch.1
        have h' : (hNum g' : ℝ) + 1 = hNum g := by exact_mod_cast this
        linarith

/-- **The geometric bound for runs along a fixed word**: for every nonbacktracking word,
`∑_{j=1}^{|fs|} w(f₁ ⋯ f_j) ≤ d + (d+1)/(d−1)`. -/
theorem prefSum_le (hΔ3 : 3 ≤ Δ) (fs : List (XDart V E Δ)) (hch : fs.IsChain (Link H pf ps)) :
    prefSum fs ≤ dR Δ + sExt Δ := by
  have hd2 : (2 : ℝ) ≤ dR Δ := by unfold dR; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have hs0 : 0 ≤ sExt Δ := div_nonneg (by linarith) (by linarith)
  cases fs with
  | nil => simp [prefSum]; linarith
  | cons g fs =>
    have := prefSum_le_aux H pf ps hΔ3 g fs hch
    have hNg : ((if IsExt g then 0 else (hNum g : ℝ))) ≤ dR Δ := by
      split_ifs
      · linarith
      · unfold dR; exact_mod_cast hNum_le g
    linarith

end Follow

end CriticalCounting.Ising.WalkNorm
