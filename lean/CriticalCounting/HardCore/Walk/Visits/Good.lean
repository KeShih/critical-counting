import CriticalCounting.HardCore.Walk.Visits.Kraft

/-!
# Restricted visits: surviving continuations and their masses (Appendix C.1)

Paper, Appendix C.1:

> The number of vertices of any fixed `m`-set visited before the first repeat has tail
> `C e^{−c k²/m}` at `k`. [...] The law conditioned on survival to `k`, of mass `p > 0`, has
> relative entropy `log(1/p)` against the raw law.

For a simple path `q` (head first) and a vertex set `S`, `Good G S n q` is the set of simple
extensions of `q` whose current end lies in `S` and which contain exactly `n` more vertices of
`S` than `q`: the paths along which the walk continued from `q` visits `n` new vertices of `S`
before its first repeat, stopped at the `n`-th. Its weight `gm G S d n q` (each step `1/d`) is
the raw survival mass "`n` more vertices of `S`" from `q` (missing slots kill, as in the paper).

## Main results

* `Good_anti`, `gm_le_one`: the surviving set is an antichain, so its mass is at most one.
* `Good_succ`, `gm_succ`: decomposition at the first new vertex of `S`:
  `gm (n + 1) q = Σ_{c ∈ Good 1 q} d^{−(|c| − |q|)} gm n c` (the "letters" of the traced walk
  are the excursions `c` from one visit of `S` to the next).
* `exists_suffix_countP`: a discrete intermediate value lemma for counts along suffixes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### Heads -/

/-- The current end (head) of a list lies in `A`. -/
def HeadIn (A : Finset V) : List V → Prop
  | [] => False
  | y :: _ => y ∈ A

instance (A : Finset V) : DecidablePred (HeadIn A) := fun l => by
  cases l <;> unfold HeadIn <;> infer_instance

@[simp] lemma headIn_nil (A : Finset V) : ¬ HeadIn A ([] : List V) := fun h => h

@[simp] lemma headIn_cons (A : Finset V) (y : V) (l : List V) : HeadIn A (y :: l) ↔ y ∈ A :=
  Iff.rfl

lemma HeadIn.mono {A B : Finset V} (h : A ⊆ B) : ∀ {l : List V}, HeadIn A l → HeadIn B l
  | [], h' => h'
  | _ :: _, h' => h h'

/-! ### Counts along suffixes -/

/-- A proper extension whose head lies in `S` has strictly more vertices of `S`. -/
lemma countP_lt_of_suffix (S : Finset V) {c c' : List V} (h : c <:+ c') (hne : c ≠ c')
    (hS : HeadIn S c') : c.countP (· ∈ S) < c'.countP (· ∈ S) := by
  obtain ⟨e, rfl⟩ := h
  cases e with
  | nil => exact absurd rfl hne
  | cons y e' =>
    simp only [List.cons_append, headIn_cons] at hS
    rw [List.cons_append, List.countP_cons_of_pos (by simpa using hS), List.countP_append]
    omega

/-- **Discrete intermediate values.** If `γ` contains at least `k ≥ 1` vertices of `S`, some
suffix of `γ` contains exactly `k` of them and has its head in `S`. -/
lemma exists_suffix_countP (S : Finset V) :
    ∀ (γ : List V) (k : ℕ), 1 ≤ k → k ≤ γ.countP (· ∈ S) →
      ∃ c, c <:+ γ ∧ c.countP (· ∈ S) = k ∧ HeadIn S c
  | [], k, hk, hle => by simp at hle; omega
  | y :: γ, k, hk, hle => by
    by_cases h : k ≤ γ.countP (· ∈ S)
    · obtain ⟨c, hc, hck, hS⟩ := exists_suffix_countP S γ k hk h
      exact ⟨c, hc.trans (List.suffix_cons _ _), hck, hS⟩
    · have hy : y ∈ S := by
        by_contra hy
        rw [List.countP_cons_of_neg (by simpa using hy)] at hle
        exact h hle
      refine ⟨y :: γ, List.suffix_refl _, ?_, hy⟩
      rw [List.countP_cons_of_pos (by simpa using hy)] at hle ⊢
      omega

lemma countP_le_of_suffix (S : Finset V) {c c' : List V} (h : c <:+ c') :
    c.countP (· ∈ S) ≤ c'.countP (· ∈ S) :=
  h.sublist.countP_le

/-! ### All simple extensions -/

/-- All duplicate-free lists. -/
def nodupLists : Finset (List V) :=
  (univ : Finset {l : List V // l.Nodup}).map (Function.Embedding.subtype _)

lemma mem_nodupLists {l : List V} : l ∈ nodupLists ↔ l.Nodup := by
  simp [nodupLists]

variable (G) in
/-- All simple extensions of `q`. -/
def allExt (q : List V) : Finset (List V) := nodupLists.filter (SExt G q)

lemma mem_allExt {q π : List V} : π ∈ allExt G q ↔ SExt G q π := by
  simp only [allExt, mem_filter, mem_nodupLists]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

/-! ### Surviving continuations -/

variable (G) in
/-- Simple extensions of `q` ending in `S` with exactly `n` more vertices of `S` than `q`. -/
def Good (S : Finset V) (n : ℕ) (q : List V) : Finset (List V) :=
  (allExt G q).filter (fun γ => HeadIn S γ ∧ γ.countP (· ∈ S) = q.countP (· ∈ S) + n)

variable (G) (d) in
/-- The raw mass of `Good G S n q` relative to `q`. -/
def gm (S : Finset V) (n : ℕ) (q : List V) : ℝ := ∑ γ ∈ Good G S n q, wt d q γ

lemma mem_Good {S : Finset V} {n : ℕ} {q γ : List V} :
    γ ∈ Good G S n q ↔
      SExt G q γ ∧ HeadIn S γ ∧ γ.countP (· ∈ S) = q.countP (· ∈ S) + n := by
  simp [Good, mem_allExt]

lemma Good_anti (S : Finset V) (n : ℕ) (q : List V) : IsAnti (Good G S n q) := by
  intro π hπ π' hπ' hle
  by_contra hne
  rw [mem_Good] at hπ hπ'
  have := countP_lt_of_suffix S hle hne hπ'.2.1
  omega

lemma gm_nonneg (S : Finset V) (n : ℕ) (q : List V) : 0 ≤ gm G d S n q :=
  sum_nonneg fun _ _ => wt_nonneg _ _

/-- **The survival mass is at most one.** -/
lemma gm_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (n : ℕ)
    {q : List V} (hq2 : 2 ≤ q.length) : gm G d S n q ≤ 1 :=
  kraft hd hdeg hq2 _ (fun _ hγ => (mem_Good.1 hγ).1) (Good_anti S n q)

lemma length_lt_of_mem_Good_succ {S : Finset V} {n : ℕ} {q c : List V}
    (h : c ∈ Good G S (n + 1) q) : q.length < c.length := by
  rw [mem_Good] at h
  rcases Nat.lt_or_ge q.length c.length with h' | h'
  · exact h'
  · have := h.1.1.eq_of_length (le_antisymm h.1.1.length_le h')
    subst this
    omega

/-- With no new step, the only surviving continuation is `q` itself. -/
lemma gm_zero {S : Finset V} {q : List V} (hq : q.Nodup) (hqc : q.IsChain G.Adj)
    (hS : HeadIn S q) : gm G d S 0 q = 1 := by
  have : Good G S 0 q = {q} := by
    ext γ
    rw [mem_Good, mem_singleton]
    constructor
    · rintro ⟨hs, hh, hc⟩
      by_contra hne
      have := countP_lt_of_suffix S hs.1 (Ne.symm hne) hh
      omega
    · rintro rfl
      exact ⟨⟨List.suffix_refl _, hq, hqc⟩, hS, rfl⟩
  rw [gm, this, sum_singleton, wt_self]

/-- **Decomposition at the first new vertex of `S`.** -/
lemma Good_succ (S : Finset V) (n : ℕ) (q : List V) :
    Good G S (n + 1) q = (Good G S 1 q).biUnion (Good G S n) := by
  ext γ
  rw [mem_biUnion]
  constructor
  · intro hγ
    rw [mem_Good] at hγ
    obtain ⟨hs, hh, hcnt⟩ := hγ
    obtain ⟨c, hcγ, hcc, hcS⟩ :=
      exists_suffix_countP S γ (q.countP (· ∈ S) + 1) (by omega) (by omega)
    have hqc : q <:+ c := by
      rcases List.suffix_or_suffix_of_suffix hs.1 hcγ with h | h
      · exact h
      · have := countP_le_of_suffix S h
        omega
    refine ⟨c, mem_Good.2 ⟨hs.of_suffix hqc hcγ, hcS, hcc⟩, mem_Good.2 ⟨⟨hcγ, hs.2⟩, hh, ?_⟩⟩
    omega
  · rintro ⟨c, hc, hγ⟩
    rw [mem_Good] at hc hγ ⊢
    exact ⟨hγ.1.trans hc.1.1, hγ.2.1, by omega⟩

lemma Good_pairwiseDisjoint (S : Finset V) (n : ℕ) (q : List V) :
    ((Good G S 1 q : Finset (List V)) : Set (List V)).PairwiseDisjoint (Good G S n) := by
  intro c hc c' hc' hne
  rw [Function.onFun, disjoint_left]
  intro γ hγ hγ'
  rw [mem_coe, mem_Good] at hc hc'
  rw [mem_Good] at hγ hγ'
  rcases List.suffix_or_suffix_of_suffix hγ.1.1 hγ'.1.1 with h | h
  · have := countP_lt_of_suffix S h hne hc'.2.1
    omega
  · have := countP_lt_of_suffix S h (Ne.symm hne) hc.2.1
    omega

/-- **The mass recursion** `gm (n + 1) q = Σ_{c ∈ Good 1 q} d^{−(|c| − |q|)} gm n c`. -/
lemma gm_succ (S : Finset V) (n : ℕ) (q : List V) :
    gm G d S (n + 1) q = ∑ c ∈ Good G S 1 q, wt d q c * gm G d S n c := by
  rw [gm, Good_succ, sum_biUnion (Good_pairwiseDisjoint S n q)]
  refine sum_congr rfl fun c hc => ?_
  rw [gm, mul_sum]
  refine sum_congr rfl fun γ hγ => ?_
  rw [mem_Good] at hc hγ
  exact wt_mul hc.1.1.length_le hγ.1.1.length_le

end CriticalCounting.HardCore.Walk.Visits
