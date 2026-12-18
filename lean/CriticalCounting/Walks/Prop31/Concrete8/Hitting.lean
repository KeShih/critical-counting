import CriticalCounting.Walks.Prop31.Concrete8.Prob

/-!
# Concrete8/Hitting: hitting probabilities on the query tree are bounded by residual Green entries

Lane L15. Paper §8 and blueprint B3 **S8.13 (hitting martingales; ROUTINE)**:

> (a) `s_j(p) := P_p(the raw continuation reaches z_j before any vertex of D^{(j)})` … and
> `s_j(∅) ≤ h_j`: a path reaching `z_j` first is a simple path `y → z_j` in `V ∖ D^{(j)}` of raw
> probability `≤ d^{-|π|}`, distinct such paths being disjoint events.
> (b) For an index set `K`: `s(K)(p) := P_p(reach a vertex of N_K)` … `s(K)(p) ≤ Σ_{z ∈ N_K} G(v_p, z)`
> (continuations from `p` are simple paths from `v_p`; union bound).

Rows are list words run from a start `st` (`Glue.runL`); the event is L15's `Hit P st T B`
(past included: some live row has its vertex in `T` and no live row up to it has its vertex in
`B`). If no strict prefix of `y` has met `T ∪ B`, only the continuation from the state `sy` reached
by `y` matters; its rows `y x'` (for `x'` live from `sy`) have the vertex lists `vlist P sy k x'`
of L9's prefix tree, which are simple paths from `sy.x` (L9 `vlist_mem_SP`), distinct for
distinct words (L9 `vlist_inj`, `PortInj`), of weight `d^{-k}`.

## Main statements
* `cp_hit_le`: `cp n (Hit P st T B) y ≤ Σ_{z ∈ T} G_{V∖B}(v_y, z)` (`Join.resG G d (univ \ B)`).
  With `T = {z_j}`, `B = D^{(j)}`, `y = []`: `s_j(root) ≤ h_j` (S8.13(a)); with `B = ∅`
  (`resG_univ`): `s(K)(y) ≤ Σ_{z ∈ N_K} G(v_y, z)` (S8.13(b)).
* `cp_hit_dead`: from a dead row whose prefixes have not met `T ∪ B` the hitting probability is `0`.
* Helpers: `rowV_append`, `rowV_append_none`, `take_append_ge`, `vlist_rows` (every vertex of the
  vertex list of a live word is the vertex of one of its rows).

## Deviations
None (`P.Good st` is not needed).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Glue Transport

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Rows after a prefix -/

lemma rowV_append {st sy : HState V d} {y : List (Fin d)} (hy : runL P st y = some sy)
    (l : List (Fin d)) : rowV P st (y ++ l) = rowV P sy l := by
  simp [rowV, runL_append, hy]

lemma rowV_append_none {st : HState V d} {y : List (Fin d)} (hy : runL P st y = none)
    (l : List (Fin d)) : rowV P st (y ++ l) = none := by
  simp [rowV, runL_append, hy]

lemma vIn_append {st sy : HState V d} {y : List (Fin d)} (hy : runL P st y = some sy)
    (B : Finset V) (l : List (Fin d)) : VIn P st B (y ++ l) ↔ VIn P sy B l := by
  simp only [VIn, rowV_append P hy]

lemma take_append_ge {y x : List (Fin d)} {k : ℕ} (hk : y.length ≤ k) :
    (y ++ x).take k = y ++ x.take (k - y.length) := by
  rw [List.take_append, List.take_of_length_le hk]

lemma ofFn_take_init {t j : ℕ} (w : Fin (t + 1) → Fin d) (hj : j ≤ t) :
    (List.ofFn w).take j = (List.ofFn (Fin.init w)).take j := by
  have e : List.ofFn w = List.ofFn (Fin.init w) ++ [w (Fin.last t)] := by
    rw [List.ofFn_succ', List.concat_eq_append]; rfl
  rw [e, List.take_append_of_le_length (by simp; omega)]

/-- Every vertex of the vertex list of a live word is the vertex of one of its rows. -/
lemma vlist_rows {s : HState V d} : ∀ {t : ℕ} {w : Fin t → Fin d}, Join.Live P s t w →
    ∀ v ∈ Join.vlist P s t w, ∃ j ≤ t, rowV P s ((List.ofFn w).take j) = some v
  | 0, w, _ => by
    intro v hv
    simp only [Join.vlist, List.mem_singleton] at hv
    exact ⟨0, le_rfl, by simp [rowV, hv]⟩
  | t + 1, w, h => by
    intro v hv
    rw [Join.vlist_succ] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨t + 1, le_rfl, ?_⟩
      rw [List.take_of_length_le (by simp)]
      simp only [rowV, runL_ofFn P s (t + 1) w, Join.runF_eq_some_stOf h, Option.map_some]
    · obtain ⟨j, hj, hr⟩ := vlist_rows (Join.live_init h) v hv
      exact ⟨j, by omega, by rw [ofFn_take_init w hj]; exact hr⟩

/-! ### The hitting bound -/

/-- The continuation word `l` (from the state `s`) hits `T`, and no row up to it meets `B`. -/
def HitW (s : HState V d) (T B : Finset V) (l : List (Fin d)) : Prop :=
  VIn P s T l ∧ ∀ k' ≤ l.length, ¬ VIn P s B (l.take k')

/-- **S8.13(a,b)**: the probability that the continuation from `y` hits `T` before `B` is at most
`Σ_{z ∈ T} G_{V∖B}(v_y, z)`, if no strict prefix of `y` has met `T ∪ B`. -/
theorem cp_hit_le [NeZero d] (hinj : PortInj P) {st sy : HState V d} {n : ℕ} {y : List (Fin d)}
    {T B : Finset V}
    (hpre : ∀ k < y.length, ¬ VIn P st T (y.take k) ∧ ¬ VIn P st B (y.take k))
    (hy : runL P st y = some sy) :
    cp n (Hit P st T B) y ≤ ∑ z ∈ T, Join.resG G d (univ \ B) sy.x z := by
  have h1 : cp n (Hit P st T B) y ≤ ∑ k ∈ range (n - y.length + 1),
      ((d : ℝ) ^ k)⁻¹ * ((univ.filter fun x' : Fin k → Fin d =>
        HitW P sy T B (List.ofFn x')).card : ℝ) := by
    refine cp_le_prefix (B := fun _ l => HitW P sy T B l) fun x _ hH => ?_
    obtain ⟨k, hk, hT, hB⟩ := hH
    by_cases hky : k < y.length
    · exfalso
      rw [List.take_append_of_le_length hky.le] at hT
      exact (hpre k hky).1 hT
    push Not at hky
    have hk0 : k - y.length ≤ x.length := by simp at hk; omega
    refine ⟨k - y.length, hk0, ?_, fun k' hk' => ?_⟩
    · rw [take_append_ge hky, vIn_append P hy] at hT; exact hT
    · rw [List.length_take, min_eq_left hk0] at hk'
      rw [List.take_take, min_eq_left hk']
      have := hB (y.length + k') (by omega)
      rwa [take_append_ge (by omega), Nat.add_sub_cancel_left, vIn_append P hy] at this
  refine h1.trans ?_
  -- the words of each length, then the sigma set
  let A : (k : ℕ) → Finset (Fin k → Fin d) :=
    fun k => univ.filter fun x' : Fin k → Fin d => HitW P sy T B (List.ofFn x')
  have hlive : ∀ k (x' : Fin k → Fin d), x' ∈ A k →
      Join.Live P sy k x' ∧ (Join.stOf P sy k x').x ∈ T := by
    intro k x' hx
    obtain ⟨⟨v, hv, hvT⟩, -⟩ := (mem_filter.mp hx).2
    simp only [rowV, runL_ofFn P sy k x'] at hv
    obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hv
    have hL : Join.Live P sy k x' := by unfold Join.Live; rw [hs']; rfl
    refine ⟨hL, ?_⟩
    have := Join.runF_eq_some_stOf hL
    rw [hs'] at this
    cases this
    exact hvT
  have hwt : ∀ k (x' : Fin k → Fin d), HardCore.Geometry.wt d (Join.vlist P sy k x') =
      ((d : ℝ) ^ k)⁻¹ := by
    intro k x'; simp [HardCore.Geometry.wt, Join.length_vlist]
  have e1 : ∑ k ∈ range (n - y.length + 1), ((d : ℝ) ^ k)⁻¹ * ((A k).card : ℝ) =
      ∑ q ∈ (range (n - y.length + 1)).sigma A,
        HardCore.Geometry.wt d (Join.vlist P sy q.1 q.2) := by
    rw [sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    simp only [hwt, sum_const, nsmul_eq_mul]
    ring
  rw [e1]
  have hinjOn : Set.InjOn (fun q : Σ k, Fin k → Fin d => Join.vlist P sy q.1 q.2)
      ((range (n - y.length + 1)).sigma A) := by
    rintro ⟨k₁, x₁⟩ h₁ ⟨k₂, x₂⟩ h₂ he
    simp only at he
    have hk : k₁ = k₂ := by
      have := congrArg List.length he
      rw [Join.length_vlist, Join.length_vlist] at this
      omega
    subst hk
    have hx := Join.vlist_inj hinj (hlive k₁ x₁ (mem_sigma.mp h₁).2).1
      (hlive k₁ x₂ (mem_sigma.mp h₂).2).1 he
    rw [hx]
  rw [← sum_image (f := HardCore.Geometry.wt d) hinjOn]
  have hsub : ((range (n - y.length + 1)).sigma A).image
      (fun q : Σ k, Fin k → Fin d => Join.vlist P sy q.1 q.2) ⊆
      T.biUnion fun z => Join.pathsIn G (univ \ B) sy.x z := by
    intro l hl
    obtain ⟨⟨k, x'⟩, hq, rfl⟩ := mem_image.mp hl
    have hx' := (mem_sigma.mp hq).2
    obtain ⟨hL, hT⟩ := hlive k x' hx'
    refine mem_biUnion.mpr ⟨_, hT, Join.mem_pathsIn.mpr ⟨Join.vlist_mem_SP hL,
      Join.vlist_getLast k x', Join.vlist_head k x', fun u hu => ?_⟩⟩
    obtain ⟨j, hj, hr⟩ := vlist_rows P hL u hu
    refine mem_sdiff.mpr ⟨mem_univ _, fun huB => ?_⟩
    have hBc := (mem_filter.mp hx').2.2 j (by simpa using hj)
    exact hBc ⟨u, hr, huB⟩
  have hdisj : (T : Set V).PairwiseDisjoint fun z => Join.pathsIn G (univ \ B) sy.x z := by
    intro z₁ _ z₂ _ hz
    refine Finset.disjoint_left.mpr fun l h₁ h₂ => hz ?_
    have a := (Join.mem_pathsIn.mp h₁).2.2.1
    have b := (Join.mem_pathsIn.mp h₂).2.2.1
    rw [a] at b; exact Option.some.inj b
  calc ∑ l ∈ ((range (n - y.length + 1)).sigma A).image
        (fun q : Σ k, Fin k → Fin d => Join.vlist P sy q.1 q.2), HardCore.Geometry.wt d l
      ≤ ∑ l ∈ T.biUnion (fun z => Join.pathsIn G (univ \ B) sy.x z),
          HardCore.Geometry.wt d l :=
        sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => HardCore.Geometry.wt_nonneg d l
    _ = ∑ z ∈ T, Join.resG G d (univ \ B) sy.x z := by
        rw [sum_biUnion hdisj]; rfl

/-- From a dead row (whose prefixes have not met `T`) the hitting probability is `0`. -/
theorem cp_hit_dead [NeZero d] {st : HState V d} {n : ℕ} {y : List (Fin d)} {T B : Finset V}
    (hpre : ∀ k < y.length, ¬ VIn P st T (y.take k)) (hy : runL P st y = none) :
    cp n (Hit P st T B) y = 0 := by
  refine cp_of_none fun x hH => ?_
  obtain ⟨k, hk, hT, -⟩ := hH
  by_cases hky : k < y.length
  · rw [List.take_append_of_le_length hky.le] at hT
    exact hpre k hky hT
  · push Not at hky
    rw [take_append_ge hky] at hT
    obtain ⟨v, hv, -⟩ := hT
    rw [rowV_append_none P hy] at hv
    exact absurd hv (by simp)

end CriticalCounting.Walks.Prop31.Concrete8
