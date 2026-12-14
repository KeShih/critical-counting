import CriticalCounting.Walks.Ising.Net

/-!
# Walks/Ising/RatioPaths: the path expansion of the first-hit numerator (abstract)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, proof of
Lemma 2.1 (`paper/critical-counting-walks.tex`, lines ~118–133):

> Expand `F_b(S+v)` using (2.3) and the solved form of (2.4) until the first hit of `S+v`.
> Ending on `c` selects each simple cycle `C` through `v` once, in the direction starting on `b`.
> At every intervening vertex the preceding vertices have joined the frozen set. The reciprocal
> divisors therefore telescope by induction to `Z_{D−V(C)}/Z_{D−v}`.

This file sets up, for an arbitrary turn network `N` and an arbitrary function `Zf` on vertex sets
(later the even-subgraph sums `Z_D` of the port expansion), the **numerator**
`num Zf D a e = Z_D · [F_a(S)]_e` (`D` the complement of `S`) by the recursion obtained from
(2.3)–(2.4) once every divisor is replaced by `Z_D / Z_{D−v}`, and proves its expansion over
simple dart paths:
`num Zf D a e = ∑_{π} wt(π) Z_{D − V(π)}`, the sum over the dart paths `π = (a = π₀, …, π_k = e)`
with allowed turns (`Q ≠ 0`), pairwise distinct heads, all heads but the last in `D` and the last
head outside `D`; `wt(π) = ∏ r_{π_i} ∏ Q_{π_i π_{i+1}}` and `V(π)` the set of heads.

## Definitions

* `qprod π = ∏ Q_{π_i π_{i+1}}`, `pathWt π = (∏ r_{π_i}) · qprod π`, `heads π`.
* `num Zf D a e`: `[head a ∉ D] [a = e] r_a Z_D + [head a ∈ D] [head e ∉ D] r_a ∑_b Q_ab num Zf (D−head a) b e`.
* `paths D a e`: the finite set of such paths, defined by the same recursion.

## Main results

* `mem_paths`: membership in `paths D a e` is the list predicate above.
* `num_eq_sum_paths`: the path expansion of `num`.
* `num_eq_zero_of`: `num Zf D b e ≠ 0` only if `e = b` or `tail e ∈ D` (when allowed turns
  continue at the head), so `[F_b(S+v)]_a = 0` when `tail a ∈ S`.

## Deviations

* The set `V(π)` is the set of **all** heads of `π`, including the last one (which lies outside
  `D`), so `D − V(π)` is the paper's `D − V(π)` with `V(π)` the internal vertices.
* Paths are lists of darts; "simple" means pairwise distinct heads.  The turns are those with
  `Q ≠ 0` (no separate nonreversing condition).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The product of the turn weights along a list of darts. -/
def qprod (N : TurnNet V D ℝ) : List D → ℝ
  | a :: b :: l => N.Q a b * qprod N (b :: l)
  | _ => 1

/-- The weight `wt(π) = ∏ r ∏ Q` of a dart path. -/
def pathWt (N : TurnNet V D ℝ) (π : List D) : ℝ := (π.map N.r).prod * N.qprod π

/-- The set of heads of a dart path. -/
def heads (N : TurnNet V D ℝ) (π : List D) : Finset V := (π.map N.head).toFinset

/-- The numerator `Z_D [F_a(S)]_e` (with `D` the complement of `S`), by the recursion of
(2.3)–(2.4) in which every divisor is `Z_D / Z_{D−v}`. -/
def num (N : TurnNet V D ℝ) (Zf : Finset V → ℝ) (U : Finset V) (a e : D) : ℝ :=
  if _h : N.head a ∈ U then
    if N.head e ∈ U then 0 else N.r a * ∑ b, N.Q a b * num N Zf (U.erase (N.head a)) b e
  else if a = e then N.r a * Zf U else 0
termination_by U.card
decreasing_by exact card_erase_lt_of_mem _h

/-- The simple dart paths from `a` to `e` with all heads but the last in `U`. -/
def paths (N : TurnNet V D ℝ) (U : Finset V) (a e : D) : Finset (List D) :=
  if h : N.head a ∈ U then
    if N.head e ∈ U then ∅ else
      (univ.filter fun b => N.Q a b ≠ 0).biUnion fun b =>
        (paths N (U.erase (N.head a)) b e).image (List.cons a)
  else if a = e then {[a]} else ∅
termination_by U.card
decreasing_by exact card_erase_lt_of_mem h

variable (N : TurnNet V D ℝ) (Zf : Finset V → ℝ)

lemma num_of_notMem {U : Finset V} {a : D} (h : N.head a ∉ U) (e : D) :
    N.num Zf U a e = if a = e then N.r a * Zf U else 0 := by
  rw [num, dif_neg h]

lemma num_of_mem {U : Finset V} {a : D} (h : N.head a ∈ U) (e : D) :
    N.num Zf U a e =
      if N.head e ∈ U then 0 else N.r a * ∑ b, N.Q a b * N.num Zf (U.erase (N.head a)) b e := by
  rw [num, dif_pos h]

lemma paths_of_notMem {U : Finset V} {a : D} (h : N.head a ∉ U) (e : D) :
    N.paths U a e = if a = e then {[a]} else ∅ := by
  rw [paths, dif_neg h]

lemma paths_of_mem {U : Finset V} {a : D} (h : N.head a ∈ U) (e : D) :
    N.paths U a e = if N.head e ∈ U then ∅ else
      (univ.filter fun b => N.Q a b ≠ 0).biUnion fun b =>
        (N.paths (U.erase (N.head a)) b e).image (List.cons a) := by
  rw [paths, dif_pos h]

/-- The list predicate defining a simple dart path from `a` to `e` exiting `U` at the end. -/
def IsPath (U : Finset V) (a e : D) (π : List D) : Prop :=
  π.head? = some a ∧ π.getLast? = some e ∧ π.IsChain (fun x y => N.Q x y ≠ 0) ∧
    (π.map N.head).Nodup ∧ (∀ f ∈ π, f ≠ e → N.head f ∈ U) ∧ N.head e ∉ U

/-- **Membership in `paths`.** -/
theorem mem_paths (U : Finset V) (a e : D) (π : List D) :
    π ∈ N.paths U a e ↔ N.IsPath U a e π := by
  by_cases ha : N.head a ∈ U
  · rw [paths_of_mem N ha]
    by_cases he : N.head e ∈ U
    · rw [if_pos he]
      simp only [notMem_empty, false_iff]
      exact fun h => h.2.2.2.2.2 he
    rw [if_neg he]
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨b, hab, π', hπ', rfl⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mem_paths (U.erase (N.head a)) b e π').1 hπ'
      obtain ⟨m, rfl⟩ : ∃ m, π' = b :: m := by
        cases π' with
        | nil => simp at h1
        | cons x m => simp only [List.head?_cons, Option.some.injEq] at h1; exact ⟨m, by rw [h1]⟩
      refine ⟨rfl, by rwa [List.getLast?_cons_cons], List.isChain_cons_cons.2 ⟨hab, h3⟩, ?_, ?_, he⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, h4⟩
        obtain ⟨f, hf, hfa⟩ := List.mem_map.1 hm
        by_cases hfe : f = e
        · subst hfe
          exact he (hfa ▸ ha)
        · exact (mem_erase.1 (h5 f hf hfe)).1 hfa
      · intro f hf hfe
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ha
        · exact mem_of_mem_erase (h5 f hf hfe)
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨m, rfl⟩ : ∃ m, π = a :: m := by
        cases π with
        | nil => simp at h1
        | cons x m => simp only [List.head?_cons, Option.some.injEq] at h1; exact ⟨m, by rw [h1]⟩
      cases m with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h2
        exact absurd (h2 ▸ ha) he
      | cons b m =>
        rw [List.isChain_cons_cons] at h3
        rw [List.map_cons, List.nodup_cons] at h4
        refine ⟨b, h3.1, b :: m, (mem_paths (U.erase (N.head a)) b e (b :: m)).2
          ⟨rfl, by rwa [List.getLast?_cons_cons] at h2, h3.2, h4.2, ?_, ?_⟩, rfl⟩
        · intro f hf hfe
          refine mem_erase.2 ⟨fun hfa => h4.1 ?_, h5 f (List.mem_cons_of_mem _ hf) hfe⟩
          exact List.mem_map.2 ⟨f, hf, hfa⟩
        · exact fun h => h6 (mem_of_mem_erase h)
  · rw [paths_of_notMem N ha]
    by_cases hae : a = e
    · subst hae
      rw [if_pos rfl, mem_singleton]
      constructor
      · rintro rfl
        refine ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _, ?_, ha⟩
        intro f hf hfe
        exact absurd (List.mem_singleton.1 hf) hfe
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        obtain ⟨m, rfl⟩ : ∃ m, π = a :: m := by
          cases π with
          | nil => simp at h1
          | cons x m => simp only [List.head?_cons, Option.some.injEq] at h1; exact ⟨m, by rw [h1]⟩
        cases m with
        | nil => rfl
        | cons b m =>
          exfalso
          rw [List.map_cons, List.nodup_cons] at h4
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil b m),
            Option.some.injEq] at h2
          exact h4.1 (List.mem_map.2 ⟨_, List.getLast_mem _, congrArg N.head h2⟩)
    · rw [if_neg hae]
      simp only [notMem_empty, false_iff]
      rintro ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨m, rfl⟩ : ∃ m, π = a :: m := by
        cases π with
        | nil => simp at h1
        | cons x m => simp only [List.head?_cons, Option.some.injEq] at h1; exact ⟨m, by rw [h1]⟩
      exact ha (h5 a List.mem_cons_self hae)
termination_by U.card
decreasing_by all_goals exact card_erase_lt_of_mem ha

lemma head_of_mem_paths {U : Finset V} {a e : D} {π : List D} (h : π ∈ N.paths U a e) :
    ∃ m, π = a :: m := by
  have h1 := ((N.mem_paths U a e π).1 h).1
  cases π with
  | nil => simp at h1
  | cons x m => simp only [List.head?_cons, Option.some.injEq] at h1; exact ⟨m, by rw [h1]⟩

lemma pathWt_cons_cons (a b : D) (m : List D) :
    N.pathWt (a :: b :: m) = N.r a * N.Q a b * N.pathWt (b :: m) := by
  simp only [pathWt, qprod, List.map_cons, List.prod_cons]
  ring

lemma heads_cons (a : D) (m : List D) : N.heads (a :: m) = insert (N.head a) (N.heads m) := by
  simp [heads]

/-- **Path expansion of the numerator.** -/
theorem num_eq_sum_paths (U : Finset V) (a e : D) :
    N.num Zf U a e = ∑ π ∈ N.paths U a e, N.pathWt π * Zf (U \ N.heads π) := by
  by_cases ha : N.head a ∈ U
  · rw [num_of_mem N Zf ha, paths_of_mem N ha]
    by_cases he : N.head e ∈ U
    · rw [if_pos he, if_pos he, sum_empty]
    rw [if_neg he, if_neg he, sum_biUnion]
    · rw [mul_sum]
      rw [← sum_filter_add_sum_filter_not univ (fun b => N.Q a b ≠ 0)]
      have h0 : ∑ b ∈ univ.filter (fun b => ¬ N.Q a b ≠ 0),
          N.r a * (N.Q a b * N.num Zf (U.erase (N.head a)) b e) = 0 := by
        refine sum_eq_zero fun b hb => ?_
        rw [mem_filter, not_not] at hb
        rw [hb.2, zero_mul, mul_zero]
      rw [h0, add_zero]
      refine sum_congr rfl fun b _ => ?_
      rw [num_eq_sum_paths (U.erase (N.head a)) b e, mul_sum, mul_sum,
        sum_image (fun x _ y _ h => List.cons_injective h)]
      refine sum_congr rfl fun π hπ => ?_
      obtain ⟨m, rfl⟩ := N.head_of_mem_paths hπ
      rw [pathWt_cons_cons, heads_cons N a (b :: m)]
      have hs : U \ insert (N.head a) (N.heads (b :: m)) = U.erase (N.head a) \ N.heads (b :: m) := by
        ext y
        simp only [mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [hs]
      ring
    · intro b _ b' _ hbb'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro π h1 h2
      obtain ⟨π1, hπ1, rfl⟩ := mem_image.1 h1
      obtain ⟨π2, hπ2, h⟩ := mem_image.1 h2
      obtain ⟨m1, rfl⟩ := N.head_of_mem_paths hπ1
      obtain ⟨m2, rfl⟩ := N.head_of_mem_paths hπ2
      simp only [List.cons.injEq] at h
      exact hbb' h.2.1.symm
  · rw [num_of_notMem N Zf ha, paths_of_notMem N ha]
    by_cases hae : a = e
    · subst hae
      rw [if_pos rfl, if_pos rfl, sum_singleton]
      simp [pathWt, qprod, heads, sdiff_singleton_eq_erase, erase_eq_of_notMem ha]
    · rw [if_neg hae, if_neg hae, sum_empty]
termination_by U.card
decreasing_by exact card_erase_lt_of_mem ha

/-- **Support of the numerator.** If allowed turns continue at the head of the arrival dart,
`num Zf U b e ≠ 0` forces `e = b` or `tail e ∈ U`. -/
theorem num_eq_zero_of (hsupp : ∀ a b, N.Q a b ≠ 0 → N.tail b = N.head a) (U : Finset V)
    (b e : D) (h1 : e ≠ b) (h2 : N.tail e ∉ U) : N.num Zf U b e = 0 := by
  by_cases hb : N.head b ∈ U
  · rw [num_of_mem N Zf hb]
    split_ifs with he
    · rfl
    refine mul_eq_zero_of_right _ (sum_eq_zero fun b' _ => ?_)
    by_cases hq : N.Q b b' = 0
    · rw [hq, zero_mul]
    by_cases heb' : e = b'
    · subst heb'
      exact absurd (hsupp b e hq ▸ hb) h2
    rw [num_eq_zero_of hsupp (U.erase (N.head b)) b' e heb' (fun h => h2 (mem_of_mem_erase h)),
      mul_zero]
  · rw [num_of_notMem N Zf hb, if_neg (Ne.symm h1)]
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hb

end TurnNet

end CriticalCounting.Walks.Ising
