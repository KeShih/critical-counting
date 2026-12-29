import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [A4L-HIT] `a4l_hit`: proof (`N.a4l_hit_proof`, the frozen type `A4LHitStmt d`)

arms.md:72–77: "Write `L_v^0` for the first-hit weight in (O1). Then `L_v^0 ≤ C L̃_v` … Take the
first hit `z` of `W` along the route. Until then it is a forest path through a highest ancestor `u`.
All possible continuations to `D` in squared weights cost at most `C h_z` by counting `C d^l`
choices at length `l`"; and the counting bound `L_v^0 ≤ C d^{−dist_H(v,D)}` (report §11.3 [A4-L]).
Frozen statement: `A4LHitStmt` (`SCArmsDefsPlan.lean:283`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a4l_hit`
(`SCArmsSubNodes.lean:49`). May assume: none. Constant: `C = 3`.

**Proof.**
* *Counting* (`a4l_hit_tail`): if every `x ∈ S` is reachable from `v` at distance `≥ m₀`, then
  `Σ_{x∈S} d^{−2 dist(v,x)} ≤ 3 d^{−m₀}`. Each `x` has a shortest path, a live prefix of the stopped
  walk from `v` (`Walks.liveSet`) of length `dist(v,x)+1`, distinct `x` giving distinct prefixes; at
  each length `n` the live prefixes have total weight `survLen ≤ 1` (`Walks.survLen_le_one`, the Kraft
  bound), and `d^{−2(n−1)} ≤ (3/2) d^{−(n−1)} π(l)` (`a4l_hit_key`); sum the geometric series.
* *Second conjunct*: the counting bound from `v` with `m₀ = dist(v,D)`; `v ∈ D` gives `L0 = 1 ≤ 3`.
* *First conjunct, `v ∈ D`*: `L0 = 1` and `L̃_v ≥ L_v ≥ h_v = 1` (needs `D ⊆ W`).
* *First conjunct, `v ∉ D`* (`a4l_hit_decomp`): for `x ∈ B_v` take the shortest path `l` of
  `IsFirstVis` and its first vertex `z ∈ W` (`Walks.first_hit`; `x ∈ D ⊆ W`). Before `z` every edge is
  a forest edge (`a4l_hit_forest_step`: an `H`-edge with a rooted endpoint outside `W` is not a chord),
  so the prefix `v … z` is a nodup forest path, hence goes up `k` steps to `u = armAt v k` and then
  down `m` steps to `z` (`a4l_hit_tree_path`), `z` a descendant of `u` at offset `m`. The suffix
  `z … x` gives `dist(z,x) ≤ |suffix|`, so `dist(v,x) ≥ k + m + dist(z,x)`. Summing over the
  decompositions (`a4l_hit_tau`) and applying the counting bound from `z` with `m₀ = dist(z,D)`
  (`= C h_z`), then `d^{−2k} ≤ d^{−k}`, gives `L0 ≤ 3 L̃_v`.

Imports only the sorry-free `SCArmsDefsPlan` (which brings `SCObsDefs` and the root `Walks*`
modules). Helpers are prefixed `a4l_hit_`. Reused: `Walks.first_hit`, `Walks.mem_pl`,
`Walks.mem_liveSet`, `Walks.liveWt`, `Walks.survLen`, `Walks.survLen_le_one`, `Walks.liveWt_nonneg`
(root `WalksCycleA`/`WalksModel`/`WalksPaths`); Mathlib `SimpleGraph.Reachable.exists_path_of_dist`,
`Reachable.coe_dist_eq_edist`, `Walk.ofSupport`, `Walk.length_ofSupport`, `SimpleGraph.dist_le`,
`edist_ne_top_iff_reachable`, `Finset.sum_fiberwise_of_maps_to`, `sum_geometric_two_le`,
`List.IsChain.prefix/suffix`. The depth facts are adapted (re-proved, a few lines) from
`SCForest.N.core_of_f10_aux.depth_of_mem`/`rooted_of_adj` (`SCForestCoreBase.lean`, an upstream proof
module that is not imported here, §4c), in the form used by `SCArmsN_geo_desc.lean`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest SCObs Walks

section a4l_hit_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-! ### Depth and arm facts -/

lemma a4l_hit_rooted_of_adj {x y : V} (h : H.Adj x y) (hy : Rooted H X y) : Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

/-- A vertex with a parent: the parent is a neighbour one level closer to `X`, and the vertex is
a rooted non-root. -/
lemma a4l_hit_par_some (hpar : IsBFSForest H X par) {c u : V} (h : par c = some u) :
    H.Adj c u ∧ depth H X u + 1 = depth H X c ∧ Rooted H X c ∧ c ∉ X := by
  by_cases hc : Rooted H X c ∧ c ∉ X
  · obtain ⟨y, hy, hadj, hd⟩ := (hpar c).1 hc
    rw [h, Option.some.injEq] at hy
    subst hy
    exact ⟨hadj, hd, hc⟩
  · have : c ∈ X ∨ ¬ Rooted H X c := by tauto
    rw [(hpar c).2 this] at h
    exact absurd h (by simp)

@[simp] lemma a4l_hit_armAt_zero (x : V) : armAt H X par x 0 = x := by
  simp [armAt]

lemma a4l_hit_armAt_succ_of_par (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y)
    (k : ℕ) : armAt H X par x (k + 1) = armAt H X par y k := by
  obtain ⟨-, hd, -, -⟩ := a4l_hit_par_some hpar h
  unfold armAt
  rw [← hd, show min (k + 1) (depth H X y + 1) = min k (depth H X y) + 1 by omega,
    Function.iterate_succ_apply]
  simp only [h, Option.getD_some]

lemma a4l_hit_armAt_succ_down {z : V} {m : ℕ} (hm : m + 1 ≤ depth H X z) :
    armAt H X par z (m + 1) = (par (armAt H X par z m)).getD (armAt H X par z m) := by
  unfold armAt
  rw [min_eq_left hm, min_eq_left (by omega : m ≤ depth H X z), Function.iterate_succ_apply']

/-! ### Forest paths go up, then down -/

/-- **A nodup forest path goes up to an ancestor, then down.** For a nodup list from `a` to `z`
whose consecutive vertices are parent–child pairs, there are `k, m` (`k + m + 1` vertices) with
`u = armAt a k` the `k`-th ancestor of `a` and `z` a descendant of `u` at offset `m`
(`armAt z m = u`). The last clause (the second vertex is the parent when `k > 0`) carries the
induction: a down step can never be followed by an up step in a nodup list. -/
lemma a4l_hit_tree_path (hpar : IsBFSForest H X par) :
    ∀ (l : List V) (a z : V), l.head? = some a → l.getLast? = some z → l.Nodup →
      l.IsChain (fun a b => par a = some b ∨ par b = some a) → Rooted H X a →
      ∃ k m : ℕ, k + m + 1 = l.length ∧ k ≤ depth H X a ∧
        depth H X (armAt H X par a k) + k = depth H X a ∧
        depth H X z = depth H X (armAt H X par a k) + m ∧
        armAt H X par z m = armAt H X par a k ∧ Rooted H X z ∧
        (0 < k → l.tail.head? = par a)
  | [], a, z, h, _, _, _, _ => by simp at h
  | [b], a, z, ha, hz, _, _, hr => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst ha; subst hz
    exact ⟨0, 0, rfl, Nat.zero_le _, by simp, by simp, by simp, hr, by simp⟩
  | a' :: b :: t, a, z, ha, hz, hnd, hch, hr => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hab, hch'⟩ := hch
    have hz' : (b :: t).getLast? = some z := by
      rw [List.getLast?_cons_cons] at hz; exact hz
    have hnd' := List.nodup_cons.1 hnd
    rcases hab with hup | hdown
    · -- an up step `a' → b = par a'`
      obtain ⟨hadj, hd, -, -⟩ := a4l_hit_par_some hpar hup
      have hrb : Rooted H X b := a4l_hit_rooted_of_adj hadj.symm hr
      obtain ⟨k, m, hlen, hk, hdu, hdz, harm, hrz, -⟩ :=
        a4l_hit_tree_path hpar (b :: t) b z rfl hz' hnd'.2 hch' hrb
      have e : armAt H X par a' (k + 1) = armAt H X par b k :=
        a4l_hit_armAt_succ_of_par hpar hup k
      refine ⟨k + 1, m, ?_, ?_, ?_, ?_, ?_, hrz, ?_⟩
      · simp only [List.length_cons] at hlen ⊢; omega
      · omega
      · rw [e]; omega
      · rw [e]; exact hdz
      · rw [e]; exact harm
      · intro _; simp [hup]
    · -- a down step `a' = par b → b`; then the rest goes down only
      obtain ⟨-, hd, hrb, -⟩ := a4l_hit_par_some hpar hdown
      obtain ⟨k, m, hlen, -, -, hdz, harm, hrz, hsec⟩ :=
        a4l_hit_tree_path hpar (b :: t) b z rfl hz' hnd'.2 hch' hrb
      have hk0 : k = 0 := by
        by_contra hk0
        have h2 := hsec (Nat.pos_of_ne_zero hk0)
        rw [hdown, List.tail_cons] at h2
        exact hnd'.1 (List.mem_cons_of_mem _ (List.mem_of_mem_head? h2))
      subst hk0
      rw [a4l_hit_armAt_zero] at hdz harm
      refine ⟨0, m + 1, ?_, Nat.zero_le _, by simp, ?_, ?_, hrz, by simp⟩
      · simp only [List.length_cons] at hlen ⊢; omega
      · rw [a4l_hit_armAt_zero]; omega
      · rw [a4l_hit_armAt_zero, a4l_hit_armAt_succ_down (by omega), harm, hdown]
        rfl

/-! ### Edges outside the chord endpoints are forest edges -/

/-- An `H`-edge with a rooted endpoint `a ∉ W` is a forest edge: otherwise it is a chord
(`IsChord`: an edge in a rooted component outside the forest) and `a ∈ W`. -/
lemma a4l_hit_forest_step {a b : V} (h : H.Adj a b) (hr : Rooted H X a)
    (ha : a ∉ chordEnds H X par) : par a = some b ∨ par b = some a := by
  classical
  by_contra hne
  push Not at hne
  apply ha
  have hch : s(a, b) ∈ chords H X par := by
    unfold chords
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    unfold IsChord
    refine ⟨(mem_edgeSet H).2 h, ?_, ?_⟩
    · intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hr
      · exact a4l_hit_rooted_of_adj h.symm hr
    · rintro ⟨x, y, he, hxy⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne.1 hxy
      · exact hne.2 hxy
  unfold chordEnds
  rw [mem_filter]
  exact ⟨mem_univ _, s(a, b), hch, Sym2.mem_mk_left a b⟩

/-- A chain of `H`-edges starting at a rooted vertex whose vertices before the last are outside
`W` is a forest path. -/
lemma a4l_hit_chain_forest :
    ∀ (A : List V) (z a : V), (A ++ [z]).head? = some a → Rooted H X a →
      (A ++ [z]).IsChain H.Adj → (∀ b ∈ A, b ∉ chordEnds H X par) →
      (A ++ [z]).IsChain (fun a b => par a = some b ∨ par b = some a)
  | [], z, _, _, _, _, _ => List.isChain_singleton z
  | c :: A', z, a, ha, hr, hch, hW => by
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ha hch ⊢
    subst ha
    obtain ⟨b, t, hbt⟩ : ∃ b t, A' ++ [z] = b :: t := List.exists_cons_of_ne_nil (by simp)
    rw [hbt] at hch ⊢
    rw [List.isChain_cons_cons] at hch ⊢
    have hab := a4l_hit_forest_step hch.1 hr (hW c (by simp))
    have hrb : Rooted H X b := a4l_hit_rooted_of_adj hch.1.symm hr
    refine ⟨hab, ?_⟩
    have := a4l_hit_chain_forest A' z b (by rw [hbt]; rfl) hrb (by rw [hbt]; exact hch.2)
      (fun x hx => hW x (by simp [hx]))
    rwa [hbt] at this

/-- A chain list from `a` to `b` is a walk of length `|l| − 1`. -/
lemma a4l_hit_walk_of_list {l : List V} {a b : V} (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hch : l.IsChain H.Adj) :
    ∃ p : H.Walk a b, p.length = l.length - 1 := by
  have hne : l ≠ [] := by rintro rfl; simp at ha
  have h1 : l.head hne = a := by
    rw [List.head?_eq_some_head hne] at ha; simpa using ha
  have h2 : l.getLast hne = b := by
    rw [List.getLast?_eq_some_getLast hne] at hb; simpa using hb
  exact ⟨(Walk.ofSupport l hne hch).copy h1 h2, by rw [Walk.length_copy, Walk.length_ofSupport]⟩

/-! ### Distances and `h_z` -/

lemma a4l_hit_setEDist_mem {v : V} {D : Finset V} (hv : v ∈ D) : setEDist H v D = 0 :=
  le_antisymm ((Finset.inf_le hv).trans (le_of_eq (SimpleGraph.edist_self))) zero_le

lemma a4l_hit_setEDist_le {v x : V} {D : Finset V} (hx : x ∈ D) : setEDist H v D ≤ H.edist v x :=
  Finset.inf_le hx

lemma a4l_hit_expDistWt_log {d : ℕ} (hd0 : (0 : ℝ) < d) (v : V) (B : Finset V)
    (h : setEDist H v B ≠ ⊤) :
    expDistWt H (Real.log d) v B = ((d : ℝ)⁻¹) ^ (setEDist H v B).toNat := by
  unfold expDistWt
  rw [if_neg h, show -Real.log d * ((setEDist H v B).toNat : ℝ) =
      ((setEDist H v B).toNat : ℝ) * (-Real.log d) by ring, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log hd0]

lemma a4l_hit_hWt_nonneg (d : ℕ) (D : Finset V) (z : V) : 0 ≤ hWt H X d par D z := by
  unfold hWt expDistWt
  split_ifs
  · exact le_rfl
  · exact le_of_lt (Real.exp_pos _)
  · exact le_rfl

open Classical in
/-- The descendants `z` of `u` (the summation set of `lSub`, verbatim). -/
noncomputable def a4l_hit_desc (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (u : V) :
    Finset V :=
  univ.filter (fun z => Rooted H X z ∧ depth H X u ≤ depth H X z ∧
      armAt H X par z (depth H X z - depth H X u) = u)

lemma a4l_hit_lSub_eq (d : ℕ) (D : Finset V) (u : V) :
    lSub H X d par D u = ∑ z ∈ a4l_hit_desc H X par u,
      ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z := rfl

lemma a4l_hit_mem_desc {u z : V} : z ∈ a4l_hit_desc H X par u ↔
    Rooted H X z ∧ depth H X u ≤ depth H X z ∧
      armAt H X par z (depth H X z - depth H X u) = u := by
  classical
  unfold a4l_hit_desc
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma a4l_hit_lSub_nonneg {d : ℕ} (D : Finset V) (u : V) : 0 ≤ lSub H X d par D u := by
  rw [a4l_hit_lSub_eq]
  exact sum_nonneg fun z _ => mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
    (a4l_hit_hWt_nonneg d D z)

/-! ### Counting: `Σ_{x∈S} d^{−2 dist(v,x)} ≤ 3 d^{−m₀}` -/

/-- `d^{−2(n−1)} ≤ (3/2) d^{−(n−1)} π(l)` for a nonempty list of length `n` (`d ≥ 2`). -/
lemma a4l_hit_key {d : ℕ} (hd : 2 ≤ d) (l : List V) (hl : l ≠ []) :
    ((d : ℝ)⁻¹) ^ (2 * (l.length - 1)) ≤
      3 / 2 * ((d : ℝ)⁻¹) ^ (l.length - 1) * liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 1 ≤ l.length := List.length_pos_iff.2 hl
  have hqd : (d : ℝ)⁻¹ ≤ 3 / 2 * ((d : ℝ) + 1)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hd0 (by positivity)]
    linarith
  unfold liveWt
  split_ifs with h1
  · rw [show l.length - 1 = 0 by omega]; norm_num
  · obtain ⟨e, he⟩ : ∃ e, l.length = e + 2 := ⟨l.length - 2, by omega⟩
    rw [he, show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega]
    have h0 : 0 ≤ ((d : ℝ)⁻¹) ^ (e + 1) * ((d : ℝ)⁻¹) ^ e := by positivity
    calc ((d : ℝ)⁻¹) ^ (2 * (e + 1))
        = ((d : ℝ)⁻¹) ^ (e + 1) * ((d : ℝ)⁻¹) ^ e * (d : ℝ)⁻¹ := by ring
      _ ≤ ((d : ℝ)⁻¹) ^ (e + 1) * ((d : ℝ)⁻¹) ^ e * (3 / 2 * ((d : ℝ) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left hqd h0
      _ = 3 / 2 * ((d : ℝ)⁻¹) ^ (e + 1) * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ e) := by ring

/-- **The counting bound** ("by counting `C d^l` choices at length `l`"; `≤ (d+1)d^{l−1}` vertices
at distance `l`): if every `x ∈ S` is reachable from `v` at distance at least `m₀`, then
`Σ_{x∈S} d^{−2 dist(v,x)} ≤ 3 d^{−m₀}`. -/
lemma a4l_hit_tail [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (v : V) (m₀ : ℕ) (S : Finset V) (hS : ∀ x ∈ S, H.Reachable v x ∧ m₀ ≤ H.dist v x) :
    ∑ x ∈ S, ((d : ℝ)⁻¹) ^ (2 * H.dist v x) ≤ 3 * ((d : ℝ)⁻¹) ^ m₀ := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hq2 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2d
  have geom : ∀ N, ∑ j ∈ range N, ((d : ℝ)⁻¹) ^ j ≤ 2 := fun N =>
    le_trans (sum_le_sum fun j _ => pow_le_pow_left₀ hq0 hq2 j) (sum_geometric_two_le N)
  -- a shortest path for each `x`, as a live prefix from `v` with head `x`
  have hpath : ∀ x ∈ S, ∃ l, l ∈ liveSet H v ∧ l.head? = some x ∧ l.length = H.dist v x + 1 := by
    intro x hx
    obtain ⟨p, hp, hlen⟩ := (hS x hx).1.symm.exists_path_of_dist
    refine ⟨p.support, (mem_liveSet H).2 ⟨?_, hp.support_nodup, p.isChain_adj_support⟩, ?_, ?_⟩
    · rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]
    · rw [List.head?_eq_some_head p.support_ne_nil, Walk.head_support]
    · rw [Walk.length_support, hlen, dist_comm]
  choose! φ hφL hφh hφl using hpath
  have hinj : Set.InjOn φ S := by
    intro x hx y hy hxy
    have h := hφh x hx
    rw [hxy, hφh y hy] at h
    exact (Option.some.inj h).symm
  have hsub : S.image φ ⊆ (liveSet H v).filter (fun l => m₀ + 1 ≤ l.length) := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    refine mem_filter.2 ⟨hφL x hx, ?_⟩
    rw [hφl x hx]; have := (hS x hx).2; omega
  have hmaps : ∀ l ∈ (liveSet H v).filter (fun l => m₀ + 1 ≤ l.length),
      l.length - 1 - m₀ ∈ range (Fintype.card V + 1) := by
    intro l hl
    have := ((mem_liveSet H).1 (mem_filter.1 hl).1).2.1.length_le_card
    exact mem_range.2 (by omega)
  calc ∑ x ∈ S, ((d : ℝ)⁻¹) ^ (2 * H.dist v x)
      = ∑ x ∈ S, ((d : ℝ)⁻¹) ^ (2 * ((φ x).length - 1)) :=
        sum_congr rfl fun x hx => by rw [hφl x hx, Nat.add_sub_cancel]
    _ = ∑ l ∈ S.image φ, ((d : ℝ)⁻¹) ^ (2 * (l.length - 1)) := (sum_image (f := fun l => ((d : ℝ)⁻¹) ^ (2 * (l.length - 1))) hinj).symm
    _ ≤ ∑ l ∈ (liveSet H v).filter (fun l => m₀ + 1 ≤ l.length),
          ((d : ℝ)⁻¹) ^ (2 * (l.length - 1)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq0 _
    _ = ∑ j ∈ range (Fintype.card V + 1),
          ∑ l ∈ ((liveSet H v).filter (fun l => m₀ + 1 ≤ l.length)).filter
            (fun l => l.length - 1 - m₀ = j), ((d : ℝ)⁻¹) ^ (2 * (l.length - 1)) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ range (Fintype.card V + 1), 3 / 2 * ((d : ℝ)⁻¹) ^ (m₀ + j) := by
        apply sum_le_sum
        intro j _
        calc ∑ l ∈ ((liveSet H v).filter (fun l => m₀ + 1 ≤ l.length)).filter
                (fun l => l.length - 1 - m₀ = j), ((d : ℝ)⁻¹) ^ (2 * (l.length - 1))
            ≤ ∑ l ∈ ((liveSet H v).filter (fun l => m₀ + 1 ≤ l.length)).filter
                (fun l => l.length - 1 - m₀ = j),
                3 / 2 * ((d : ℝ)⁻¹) ^ (m₀ + j) * liveWt d l := by
              apply sum_le_sum
              intro l hl
              rw [mem_filter, mem_filter] at hl
              have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
              have e : l.length - 1 = m₀ + j := by omega
              have := a4l_hit_key hd l hne
              rw [e] at this
              rw [e]
              exact this
          _ ≤ ∑ l ∈ (liveSet H v).filter (fun l => l.length = m₀ + 1 + j),
                3 / 2 * ((d : ℝ)⁻¹) ^ (m₀ + j) * liveWt d l := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro l hl
                rw [mem_filter, mem_filter] at hl
                exact mem_filter.2 ⟨hl.1.1, by omega⟩
              · intro l _ _
                exact mul_nonneg (by positivity) (liveWt_nonneg d l)
          _ = 3 / 2 * ((d : ℝ)⁻¹) ^ (m₀ + j) * survLen H d v (m₀ + 1 + j) := by
              rw [survLen, mul_sum]
          _ ≤ 3 / 2 * ((d : ℝ)⁻¹) ^ (m₀ + j) * 1 :=
              mul_le_mul_of_nonneg_left (survLen_le_one (by omega) hdeg v _) (by positivity)
          _ = 3 / 2 * ((d : ℝ)⁻¹) ^ (m₀ + j) := mul_one _
    _ = 3 / 2 * ((d : ℝ)⁻¹) ^ m₀ * ∑ j ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [pow_add]; ring
    _ ≤ 3 / 2 * ((d : ℝ)⁻¹) ^ m₀ * 2 :=
        mul_le_mul_of_nonneg_left (geom _) (by positivity)
    _ = 3 * ((d : ℝ)⁻¹) ^ m₀ := by ring

/-! ### The first-hit decomposition -/

/-- **First hit of `W`.** For `x ∈ B_v` (`IsFirstVis`): the first chord endpoint `z` on the
shortest path is a descendant of the ancestor `u = armAt v k` at offset `m = r(z) − r(u)`, with
`dist(v,x) ≥ k + m + dist(z,x)` and `z` reachable to `x`. -/
lemma a4l_hit_decomp [DecidableRel H.Adj] (hpar : IsBFSForest H X par) {D : Finset V}
    (hDW : D ⊆ chordEnds H X par) {v x : V} (hv : Rooted H X v) (hxD : x ∈ D)
    (hfv : IsFirstVis H D v x) :
    ∃ k ∈ range (depth H X v + 1), ∃ z ∈ a4l_hit_desc H X par (armAt H X par v k),
      z ∈ chordEnds H X par ∧ H.Reachable z x ∧
      k + (depth H X z - depth H X (armAt H X par v k)) + H.dist z x ≤ H.dist v x := by
  obtain ⟨-, l, hl, hlen, -⟩ := hfv
  obtain ⟨hh, hlast, hnd, hch⟩ := mem_pl.1 hl
  have hxW : x ∈ chordEnds H X par := hDW hxD
  have hxl : x ∈ l := List.mem_of_getLast? hlast
  obtain ⟨A, z, B, hAB, hzW, hA⟩ :=
    first_hit (chordEnds H X par).toList ⟨x, hxl, mem_toList.2 hxW⟩
  rw [mem_toList] at hzW
  have hA' : ∀ b ∈ A, b ∉ chordEnds H X par := fun b hb h => hA b hb (mem_toList.2 h)
  subst hAB
  -- the prefix `v … z` is a forest path
  have hpre : (A ++ [z]) <+: (A ++ z :: B) := ⟨B, by simp⟩
  have hch1 : (A ++ [z]).IsChain H.Adj := hch.prefix hpre
  have hnd1 : (A ++ [z]).Nodup := hnd.sublist hpre.sublist
  have hh1 : (A ++ [z]).head? = some v := by
    rcases A with _ | ⟨c, A'⟩
    · simpa using hh
    · simpa using hh
  have hlast1 : (A ++ [z]).getLast? = some z := by simp
  have hF := a4l_hit_chain_forest A z v hh1 hv hch1 hA'
  obtain ⟨k, m, hkm, hk, -, hdz, harm, hrz, -⟩ :=
    a4l_hit_tree_path hpar (A ++ [z]) v z hh1 hlast1 hnd1 hF hv
  -- the suffix `z … x` is a walk
  have hsuf : (z :: B) <:+ (A ++ z :: B) := List.suffix_append A (z :: B)
  have hch2 : (z :: B).IsChain H.Adj := hch.suffix hsuf
  have hlast2 : (z :: B).getLast? = some x := by
    rw [← hlast, List.getLast?_append_of_ne_nil A (List.cons_ne_nil z B)]
  obtain ⟨p, hp⟩ := a4l_hit_walk_of_list (rfl : (z :: B).head? = some z) hlast2 hch2
  have hdist : H.dist z x ≤ B.length := by
    have := dist_le p
    simp only [List.length_cons, Nat.add_sub_cancel] at hp
    omega
  refine ⟨k, mem_range.2 (by omega), z, ?_, hzW, p.reachable, ?_⟩
  · rw [a4l_hit_mem_desc]
    refine ⟨hrz, by omega, ?_⟩
    rw [show depth H X z - depth H X (armAt H X par v k) = m by omega]
    exact harm
  · have e1 : (A ++ [z]).length = A.length + 1 := by simp
    have e2 : (A ++ z :: B).length = A.length + B.length + 1 := by simp; omega
    rw [e1] at hkm
    rw [e2] at hlen
    omega

open Classical in
/-- The weight of a decomposition `(k, z)` of a first visit `x`:
`d^{−2k} d^{−2(r(z)−r(u))} d^{−2 dist(z,x)}` when `(k, z)` is a valid decomposition. -/
noncomputable def a4l_hit_tau (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (d : ℕ)
    (v x : V) (k : ℕ) (z : V) : ℝ :=
  if z ∈ chordEnds H X par ∧ H.Reachable z x ∧
      k + (depth H X z - depth H X (armAt H X par v k)) + H.dist z x ≤ H.dist v x then
    ((d : ℝ)⁻¹) ^ (2 * k) * ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
      ((d : ℝ)⁻¹) ^ (2 * H.dist z x)
  else 0

lemma a4l_hit_tau_nonneg (d : ℕ) (v x : V) (k : ℕ) (z : V) :
    0 ≤ a4l_hit_tau H X par d v x k z := by
  have hq0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  unfold a4l_hit_tau
  split_ifs
  · positivity
  · exact le_rfl

/-- **`L_v^0 ≤ 3 L̃_v` off `D`** (the first conjunct for `v ∉ D`), stated for any set `S` of first
visits. -/
lemma a4l_hit_main [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {D : Finset V} (hDW : D ⊆ chordEnds H X par) {v : V}
    (hv : Rooted H X v) (S : Finset V) (hS : ∀ x ∈ S, x ∈ D ∧ IsFirstVis H D v x) :
    ∑ x ∈ S, ((d : ℝ)⁻¹) ^ (2 * H.dist v x) ≤ 3 * lTil H X d par D v := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hq1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  -- each first visit is dominated by one of its decompositions
  have h1 : ∀ x ∈ S, ((d : ℝ)⁻¹) ^ (2 * H.dist v x) ≤
      ∑ k ∈ range (depth H X v + 1), ∑ z ∈ a4l_hit_desc H X par (armAt H X par v k),
        a4l_hit_tau H X par d v x k z := by
    intro x hx
    obtain ⟨hxD, hfv⟩ := hS x hx
    obtain ⟨k, hk, z, hz, hzW, hr, hle⟩ := a4l_hit_decomp hpar hDW hv hxD hfv
    calc ((d : ℝ)⁻¹) ^ (2 * H.dist v x) ≤ a4l_hit_tau H X par d v x k z := by
          unfold a4l_hit_tau
          rw [if_pos ⟨hzW, hr, hle⟩, ← pow_add, ← pow_add]
          exact pow_le_pow_of_le_one hq0 hq1 (by omega)
      _ ≤ ∑ z' ∈ a4l_hit_desc H X par (armAt H X par v k), a4l_hit_tau H X par d v x k z' :=
          single_le_sum (fun z' _ => a4l_hit_tau_nonneg d v x k z') hz
      _ ≤ ∑ k' ∈ range (depth H X v + 1), ∑ z' ∈ a4l_hit_desc H X par (armAt H X par v k'),
            a4l_hit_tau H X par d v x k' z' :=
          single_le_sum (f := fun k' => ∑ z' ∈ a4l_hit_desc H X par (armAt H X par v k'),
            a4l_hit_tau H X par d v x k' z')
            (fun k' _ => sum_nonneg fun z' _ => a4l_hit_tau_nonneg d v x k' z') hk
  -- the continuations from `z` cost `3 h_z`
  have h4 : ∀ k z, ∑ x ∈ S, a4l_hit_tau H X par d v x k z ≤
      ((d : ℝ)⁻¹) ^ (2 * k) * ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
        (3 * hWt H X d par D z) := by
    intro k z
    unfold a4l_hit_tau
    rw [← sum_filter, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hz : z ∈ chordEnds H X par ∧ setEDist H z D ≠ ⊤
    · have hw : hWt H X d par D z = ((d : ℝ)⁻¹) ^ (setEDist H z D).toNat := by
        unfold hWt
        rw [if_pos hz.1, a4l_hit_expDistWt_log hd0 z D hz.2]
      rw [hw]
      apply a4l_hit_tail hd hdeg z
      intro x hx
      rw [mem_filter] at hx
      obtain ⟨hxS, -, hr, -⟩ := hx
      refine ⟨hr, ?_⟩
      apply ENat.toNat_le_of_le_natCast
      rw [hr.coe_dist_eq_edist]
      exact a4l_hit_setEDist_le (hS x hxS).1
    · rw [sum_eq_zero]
      · have := a4l_hit_hWt_nonneg (H := H) (X := X) (par := par) d D z
        linarith
      · intro x hx
        rw [mem_filter] at hx
        obtain ⟨hxS, hzW, hr, -⟩ := hx
        exact absurd ⟨hzW, ne_top_of_le_ne_top (edist_ne_top_iff_reachable.2 hr)
          (a4l_hit_setEDist_le (hS x hxS).1)⟩ hz
  calc ∑ x ∈ S, ((d : ℝ)⁻¹) ^ (2 * H.dist v x)
      ≤ ∑ x ∈ S, ∑ k ∈ range (depth H X v + 1), ∑ z ∈ a4l_hit_desc H X par (armAt H X par v k),
          a4l_hit_tau H X par d v x k z := sum_le_sum h1
    _ = ∑ k ∈ range (depth H X v + 1), ∑ z ∈ a4l_hit_desc H X par (armAt H X par v k),
          ∑ x ∈ S, a4l_hit_tau H X par d v x k z := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_comm
    _ ≤ ∑ k ∈ range (depth H X v + 1), ∑ z ∈ a4l_hit_desc H X par (armAt H X par v k),
          ((d : ℝ)⁻¹) ^ (2 * k) *
            ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
            (3 * hWt H X d par D z) :=
        sum_le_sum fun k _ => sum_le_sum fun z _ => h4 k z
    _ ≤ ∑ k ∈ range (depth H X v + 1), 3 * (((d : ℝ)⁻¹) ^ k *
          lSub H X d par D (armAt H X par v k)) := by
        apply sum_le_sum
        intro k _
        rw [a4l_hit_lSub_eq, mul_sum, mul_sum]
        apply sum_le_sum
        intro z _
        have hk2 : ((d : ℝ)⁻¹) ^ (2 * k) ≤ ((d : ℝ)⁻¹) ^ k := pow_le_pow_of_le_one hq0 hq1 (by omega)
        have hm0 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
            hWt H X d par D z := mul_nonneg (pow_nonneg hq0 _) (a4l_hit_hWt_nonneg d D z)
        calc ((d : ℝ)⁻¹) ^ (2 * k) *
              ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
              (3 * hWt H X d par D z)
            = 3 * (((d : ℝ)⁻¹) ^ (2 * k) *
              (((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
                hWt H X d par D z)) := by ring
          _ ≤ 3 * (((d : ℝ)⁻¹) ^ k *
              (((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X (armAt H X par v k))) *
                hWt H X d par D z)) := by gcongr
    _ = 3 * lTil H X d par D v := by
        rw [← mul_sum]
        rfl

/-- `L̃_v ≥ 1` at `v ∈ D` (`h_v = 1` since `D ⊆ W`). -/
lemma a4l_hit_one_le_lTil {d : ℕ} (hd0 : (0 : ℝ) < d) {D : Finset V}
    (hDW : D ⊆ chordEnds H X par) {v : V} (hv : Rooted H X v) (hvD : v ∈ D) :
    1 ≤ lTil H X d par D v := by
  have hq0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hw : hWt H X d par D v = 1 := by
    have h0 := a4l_hit_setEDist_mem (H := H) hvD
    unfold hWt
    rw [if_pos (hDW hvD), a4l_hit_expDistWt_log hd0 v D (by rw [h0]; simp), h0]
    simp
  have hmem : v ∈ a4l_hit_desc H X par v := a4l_hit_mem_desc.2 ⟨hv, le_rfl, by simp⟩
  have hlS : 1 ≤ lSub H X d par D v := by
    rw [a4l_hit_lSub_eq]
    calc (1 : ℝ) = ((d : ℝ)⁻¹) ^ (2 * (depth H X v - depth H X v)) * hWt H X d par D v := by
          simp [hw]
      _ ≤ _ := single_le_sum (f := fun z => ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X v)) *
            hWt H X d par D z)
          (fun z _ => mul_nonneg (pow_nonneg hq0 _) (a4l_hit_hWt_nonneg d D z)) hmem
  calc (1 : ℝ) ≤ lSub H X d par D v := hlS
    _ = ((d : ℝ)⁻¹) ^ 0 * lSub H X d par D (armAt H X par v 0) := by simp
    _ ≤ lTil H X d par D v := by
        unfold lTil
        exact single_le_sum (f := fun k => ((d : ℝ)⁻¹) ^ k * lSub H X d par D (armAt H X par v k))
          (fun k _ => mul_nonneg (pow_nonneg hq0 _) (a4l_hit_lSub_nonneg D _))
          (mem_range.2 (Nat.succ_pos _))

end a4l_hit_helpers

/-- **[A4L-HIT] proved** (the frozen type `A4LHitStmt d`, `SCArmsDefsPlan.lean:283`), with `C = 3`.
arms.md:74–77: "`L_v^0 ≤ C L̃_v` … Take the first hit `z` of `W` along the route. Until then it is
a forest path through a highest ancestor `u`. All possible continuations to `D` in squared weights
cost at most `C h_z` by counting `C d^l` choices at length `l`"; second conjunct: the counting
bound `L_v^0 ≤ C d^{−dist_H(v,D)}` (report §11.3 [A4-L]). -/
theorem a4l_hit_proof {d : ℕ} (hd : 2 ≤ d) : A4LHitStmt d := by
  refine ⟨3, by norm_num, ?_⟩
  intro V _ _ H _ X par hdeg hpar D hDW v hv
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨?_, ?_⟩
  · unfold L0
    split_ifs with hvD
    · have h1 := a4l_hit_one_le_lTil hd0 hDW hv hvD
      linarith
    · exact a4l_hit_main hd hdeg hpar hDW hv _ (fun x hx => mem_filter.1 hx)
  · intro _
    unfold L0
    split_ifs with hvD
    · rw [a4l_hit_setEDist_mem hvD]
      norm_num
    · apply a4l_hit_tail hd hdeg v
      intro x hx
      obtain ⟨hxD, hfv⟩ := mem_filter.1 hx
      obtain ⟨-, l, hl, -, -⟩ := hfv
      obtain ⟨hh, hlast, -, hch⟩ := mem_pl.1 hl
      obtain ⟨p, -⟩ := a4l_hit_walk_of_list hh hlast hch
      have hr : H.Reachable v x := p.reachable
      refine ⟨hr, ?_⟩
      apply ENat.toNat_le_of_le_natCast
      rw [hr.coe_dist_eq_edist]
      exact a4l_hit_setEDist_le hxD

/-- `a4l_hit` under the plan's node-file name (`PlanSigs.lean`; type verbatim the frozen
statement). -/
theorem a4l_hit {d : ℕ} (hd : 2 ≤ d) : A4LHitStmt d :=
  a4l_hit_proof hd

end N
end SCArms
end CritFPTAS
