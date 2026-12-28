import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [F-SAME] `same_charged` (obligation `scforest`)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:172` (v2),
`theorem CritFPTAS.SCForest.same_charged {d : ℕ} (hd : 2 ≤ d) : SameStmt d`.
Node-file convention (report §11.2): namespace `CritFPTAS.SCForest.N`, main theorem `same_charged`
with the frozen binders and conclusion verbatim and the `may_assume` hypotheses
`(H_cond_path_mass : RouteMassStmt d) (H_ear_traj : EarTrajStmt d)` appended (signature copied
from `scratch/scforest/plan/PlanSigs.lean`). `same_charged_proof` is the same theorem under the
name requested by the round-1 task.

Source (forest.md §1, third paragraph): "For a chord within the tree of one root follow a route
from its assigned pivot to an endpoint `x`, cross to `y` and follow the parents back to the first
repeat. If this is at index `a` of this route and the length is `m`, then `a+m=r(x)+r(y)+3`. This
also holds when starting in one tree and returning to the same pivot from a different tree, with
`a=0`. … The mass `d^{-m}` times `d^{-a}` therefore pays a fixed multiple of the desired
`d^{-2min(r(x),r(y))}`. The first family of forecasts above and summation with `d^{-a}` pay for all
these chords together, uniformly over the forest."

## Proof

* **Routes (deterministic).** For an oriented same-owner chord `(x, y)` of the exterior forest at
  the prefix `l = P_t`, with owning pivot `v_j = asg (treeRoot x)`:
  the base `B = [x, par x, …, root x] ++ P_j` (the arm of `x`, then the prefix of `v_j`), the chain
  `c q = par^q y` for `q ≤ r(y)` and `c (r(y)+1) = v_j`, `k` the first index with `c k ∈ B`
  (`Nat.find`), and the failing extension `σ = [c (k-1), …, c 0] ++ B`, `z = c k`. Then `σ` is a
  live list of `G[S]` extending `P_j`, `z ∈ σ` is a repeat at the head (`same_charged_route_spec`)
  and `(|σ| - j) + (pivIdx σ z - j) = r(x) + r(y) + 3 ≤ 2 r_e + 4`. For fixed `j` the map
  `(x, y) ↦ (σ, z)` is injective (`same_charged_route_inj`): the first consecutive pair of `σ` that
  is not a parent step is `(y, x)` (`same_charged_brk`).
* **Forecasts.** `Y_j = Σ_{a < n'} d^{-a} 1{I = j + a}` has `Σ_j Y_j ≤ 2` on every word
  (`lagI_count`, `sum_geometric_two_le`), so `fcast_unifRem` gives the cost norm `2` and
  `isCharge_of_unifRem` the charge `Z = 1 + Σ_{s < N, live} fcast n' Y s`. [EAR-TRAJ] (ii) at
  every `j ≤ t` and every `a` bounds the route masses by `fcast n' (lagIInd P a) j`, at the horizon
  `n' = N + |V| + 1` (R-3). The current departure `j = t` is paid by `fcast ≤ 1`.
* Hence `sameW ≤ d⁴ Σ_{j ≤ t} fcast n' Y j (P_j) ≤ d⁴ Z`.

`H_cond_path_mass` is not used ([EAR-TRAJ] already contains the route mass).

Reuse: `SCGreen.fcast`, `fcast_unifRem`, `fcast_nonneg`, `lagIInd`, `lagI_count`,
`barePath_wpre`, `barePath_wpre_tail`, `barePath_wpre_self`, `barePath_wpre_tail_live`,
`bare_path_mass_spec`, `preVal`, `wpre`; `SCForest.isCharge_of_unifRem`; `s1_condE_sum`,
`s1_condE_smul`, `s1_condE_mono`, `s1_condE_const`; `cumSum`; `Walks.liveSet`, `Walks.IsLive`,
`Walks.mem_liveSet`; the depth bookkeeping of `SCForestCharge.exists_parent`; Mathlib
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_image`, `Finset.single_le_sum`, `Nat.find`,
`List.isChain_append`, `List.nodup_append`, `List.idxOf_append_of_notMem`,
`List.idxOf_append_of_mem`, `List.getElem_idxOf`, `List.drop_eq_getElem_cons`,
`sum_geometric_two_le`, `SimpleGraph.Walk.eq_of_length_eq_zero`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

/-! ## Depths and parents in a breadth-first forest (generic graph) -/

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- A root has depth `0`. -/
lemma same_charged_depth_mem {x : V} (hx : x ∈ X) : depth H X x = 0 := by
  have : depth H X x ≤ 0 := Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩
  omega

/-- A rooted vertex of depth `0` is a root. -/
lemma same_charged_mem_of_depth {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  obtain ⟨i, hi, p, hp⟩ := Nat.sInf_mem hne
  have hp0 : p.length = 0 := hp.trans h0
  rw [Walk.eq_of_length_eq_zero hp0]
  exact hi

/-- Depths of adjacent vertices differ by at most one. -/
lemma same_charged_depth_le_of_adj {x y : V} (hxy : H.Adj x y) (hy : Rooted H X y) :
    depth H X x ≤ depth H X y + 1 := by
  obtain ⟨i₀, hi₀, hr⟩ := hy
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk y i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  obtain ⟨i, hi, q, hq⟩ := Nat.sInf_mem hne
  have : (Walk.cons hxy q).length = depth H X y + 1 := by
    simp only [Walk.length_cons]; rw [hq]; rfl
  exact Nat.sInf_le ⟨i, hi, _, this⟩

/-- Rootedness passes along edges. -/
lemma same_charged_rooted_of_adj {x y : V} (hxy : H.Adj x y) (hy : Rooted H X y) :
    Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- The parent step (`treeRoot` iterates it `r(x)` times). -/
def same_charged_up (par : V → Option V) : V → V := fun y => (par y).getD y

variable {H X}

/-- One parent step from a rooted vertex of positive depth. -/
lemma same_charged_step {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) (h0 : 0 < depth H X v) :
    par v = some (same_charged_up par v) ∧ H.Adj v (same_charged_up par v) ∧
      depth H X (same_charged_up par v) + 1 = depth H X v ∧
      Rooted H X (same_charged_up par v) := by
  have hvX : v ∉ X := fun h => by
    rw [same_charged_depth_mem H X h] at h0; exact lt_irrefl 0 h0
  obtain ⟨p, hp, hadj, hdp⟩ := (hpar v).1 ⟨hv, hvX⟩
  have hu : same_charged_up par v = p := by simp [same_charged_up, hp]
  rw [hu]
  exact ⟨hp, hadj, hdp, same_charged_rooted_of_adj H X hadj.symm hv⟩

/-- Iterated parents: rooted, with depth decreasing by one per step. -/
lemma same_charged_iter {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) : ∀ q, q ≤ depth H X v →
      Rooted H X ((same_charged_up par)^[q] v) ∧
        depth H X ((same_charged_up par)^[q] v) + q = depth H X v
  | 0, _ => ⟨hv, by simp⟩
  | q + 1, hq => by
    obtain ⟨h1, h2⟩ := same_charged_iter hpar hv q (by omega)
    obtain ⟨-, -, h3, h4⟩ := same_charged_step hpar h1 (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨h4, by omega⟩

/-- Below the root, consecutive iterated parents are parent edges. -/
lemma same_charged_iter_step {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) {q : ℕ} (hq : q < depth H X v) :
    par ((same_charged_up par)^[q] v) = some ((same_charged_up par)^[q + 1] v) ∧
      H.Adj ((same_charged_up par)^[q] v) ((same_charged_up par)^[q + 1] v) := by
  obtain ⟨h1, h2⟩ := same_charged_iter hpar hv q hq.le
  obtain ⟨h3, h4, -, -⟩ := same_charged_step hpar h1 (by omega)
  rw [Function.iterate_succ_apply']
  exact ⟨h3, h4⟩

/-- `treeRoot` is the `r(v)`-fold parent. -/
lemma same_charged_treeRoot_eq (par : V → Option V) (v : V) :
    treeRoot H X par v = (same_charged_up par)^[depth H X v] v := rfl

/-- The root of the tree of a rooted vertex is a root. -/
lemma same_charged_root_mem {par : V → Option V} (hpar : IsBFSForest H X par) {v : V}
    (hv : Rooted H X v) : treeRoot H X par v ∈ X := by
  obtain ⟨h1, h2⟩ := same_charged_iter hpar hv (depth H X v) le_rfl
  rw [same_charged_treeRoot_eq]
  exact same_charged_mem_of_depth H X h1 (by omega)

/-- The facts read off a chord `s(x, y)`. -/
lemma same_charged_chord {par : V → Option V} {x y : V} (he : s(x, y) ∈ chords H X par) :
    H.Adj x y ∧ Rooted H X x ∧ Rooted H X y ∧ par x ≠ some y ∧ par y ≠ some x := by
  classical
  unfold chords at he
  obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 he).2
  refine ⟨h1, h2 x (Sym2.mem_mk_left x y), h2 y (Sym2.mem_mk_right x y),
    fun hp => h3 ⟨x, y, rfl, hp⟩, fun hp => h3 ⟨y, x, Sym2.eq_swap, hp⟩⟩

/-- Same owner, read on an orientation. -/
lemma same_charged_owner {par : V → Option V} {asg : V → V} {x y : V}
    (h : SameOwner H X par asg s(x, y)) :
    asg (treeRoot H X par y) = asg (treeRoot H X par x) := by
  obtain ⟨x', y', he, hc⟩ := h
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hc with hc | hc
    · rw [hc]
    · exact hc.symm
  · rcases hc with hc | hc
    · rw [hc]
    · exact hc

end graph

/-! ## The exterior graph at a prefix path -/

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)

/-- A rooted exterior vertex is off the path (spine vertices are isolated in `H` and not roots). -/
lemma same_charged_rooted_not_mem {x : V} (hx : Rooted (exH P l) (exX P l) x) :
    x ∉ l.toFinset := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hx
  cases p with
  | nil => exact (Finset.mem_filter.1 hi).2.1
  | cons h _ => exact h.2.1

/-- Exterior edges are edges of `G[S]`. -/
lemma same_charged_ext_adj {a b : V} (h : (exH P l).Adj a b) : P.GS.Adj a b := h.1

end ext


/-! ## Lists along parent chains -/

section lists

variable {V : Type*} [DecidableEq V]

/-- The arm `[v, f v, …, f^n v]` (newest first: `v` is the newest vertex of the route). -/
def same_charged_arm (f : V → V) : ℕ → V → List V
  | 0, v => [v]
  | n + 1, v => v :: same_charged_arm f n (f v)

lemma same_charged_arm_length (f : V → V) : ∀ n v, (same_charged_arm f n v).length = n + 1
  | 0, _ => rfl
  | n + 1, v => by simp [same_charged_arm, same_charged_arm_length f n]

lemma same_charged_arm_cons (f : V → V) : ∀ n v, ∃ rest, same_charged_arm f n v = v :: rest
  | 0, _ => ⟨[], rfl⟩
  | _ + 1, _ => ⟨_, rfl⟩

lemma same_charged_arm_head (f : V → V) (n : ℕ) (v : V) : (same_charged_arm f n v).head? = some v := by
  obtain ⟨rest, h⟩ := same_charged_arm_cons f n v
  rw [h]; rfl

lemma same_charged_mem_arm (f : V → V) : ∀ n v u, u ∈ same_charged_arm f n v → ∃ q ≤ n, f^[q] v = u
  | 0, v, u, h => ⟨0, le_rfl, by simp [same_charged_arm] at h; simp [h]⟩
  | n + 1, v, u, h => by
    simp only [same_charged_arm, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := same_charged_mem_arm f n (f v) u h
      exact ⟨q + 1, by omega, by rw [Function.iterate_succ_apply]⟩

lemma same_charged_arm_getLast (f : V → V) : ∀ n v,
    (same_charged_arm f n v).getLast? = some (f^[n] v)
  | 0, _ => rfl
  | n + 1, v => by
    obtain ⟨rest, hr⟩ := same_charged_arm_cons f n (f v)
    show (v :: same_charged_arm f n (f v)).getLast? = _
    rw [hr, List.getLast?_cons_cons, ← hr, same_charged_arm_getLast f n (f v),
      Function.iterate_succ_apply]

/-- `[c (m-1), …, c 0]`: the part of the route after the crossing, newest first. -/
def same_charged_upL (c : ℕ → V) : ℕ → List V
  | 0 => []
  | m + 1 => c m :: same_charged_upL c m

lemma same_charged_upL_length (c : ℕ → V) : ∀ m, (same_charged_upL c m).length = m
  | 0 => rfl
  | m + 1 => by simp [same_charged_upL, same_charged_upL_length c m]

lemma same_charged_mem_upL (c : ℕ → V) : ∀ m u, u ∈ same_charged_upL c m ↔ ∃ q < m, c q = u
  | 0, u => by simp [same_charged_upL]
  | m + 1, u => by
    simp only [same_charged_upL, List.mem_cons, same_charged_mem_upL c m u]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨q, by omega, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl
      · exact Or.inr ⟨q, h, rfl⟩
      · exact Or.inl rfl

lemma same_charged_upL_chain (c : ℕ → V) (R : V → V → Prop) : ∀ m,
    (∀ q, q + 1 < m → R (c (q + 1)) (c q)) → (same_charged_upL c m).IsChain R
  | 0, _ => List.IsChain.nil
  | 1, _ => List.IsChain.singleton _
  | m + 2, h => by
    show (c (m + 1) :: c m :: same_charged_upL c m).IsChain R
    rw [List.isChain_cons_cons]
    exact ⟨h m (by omega), same_charged_upL_chain c R (m + 1) (fun q hq => h q (by omega))⟩

lemma same_charged_upL_nodup (c : ℕ → V) : ∀ m,
    (∀ q q', q < m → q' < m → c q = c q' → q = q') → (same_charged_upL c m).Nodup
  | 0, _ => List.nodup_nil
  | m + 1, h => by
    refine List.nodup_cons.2 ⟨fun hm => ?_,
      same_charged_upL_nodup c m (fun q q' hq hq' => h q q' (by omega) (by omega))⟩
    obtain ⟨q, hq, hcq⟩ := (same_charged_mem_upL c m _).1 hm
    have := h q m (by omega) (by omega) hcq
    omega

lemma same_charged_upL_getLast (c : ℕ → V) : ∀ m,
    (same_charged_upL c (m + 1)).getLast? = some (c 0)
  | 0 => rfl
  | m + 1 => by
    show (c (m + 1) :: c m :: same_charged_upL c m).getLast? = _
    rw [List.getLast?_cons_cons]
    exact same_charged_upL_getLast c m

lemma same_charged_upL_get_last (c : ℕ → V) : ∀ m (L : List V),
    (same_charged_upL c (m + 1) ++ L)[m]? = some (c 0)
  | 0, _ => rfl
  | m + 1, L => by
    show (c (m + 1) :: (same_charged_upL c (m + 1) ++ L))[m + 1]? = some (c 0)
    rw [List.getElem?_cons_succ]
    exact same_charged_upL_get_last c m L

lemma same_charged_upL_get_after (c : ℕ → V) : ∀ m (L : List V),
    (same_charged_upL c m ++ L)[m]? = L[0]?
  | 0, _ => rfl
  | m + 1, L => by
    show (c m :: (same_charged_upL c m ++ L))[m + 1]? = L[0]?
    rw [List.getElem?_cons_succ]
    exact same_charged_upL_get_after c m L

/-- The index of the first consecutive pair `(a, b)` of a list (newest first) that is **not** a
parent step `par b = some a`. On a route `[c (m), …, c 0, x, …]` it is `m` (`same_charged_brk_upL`):
the pair `(y, x) = (c 0, x)` is the chord. -/
def same_charged_brk (par : V → Option V) : List V → ℕ
  | a :: b :: rest => if par b = some a then same_charged_brk par (b :: rest) + 1 else 0
  | _ => 0

lemma same_charged_brk_upL (par : V → Option V) (c : ℕ → V) (x : V) (rest : List V)
    (hx : par x ≠ some (c 0)) : ∀ m, (∀ q, q < m → par (c q) = some (c (q + 1))) →
      same_charged_brk par (same_charged_upL c (m + 1) ++ x :: rest) = m
  | 0, _ => by
    show same_charged_brk par (c 0 :: x :: rest) = 0
    simp [same_charged_brk, hx]
  | m + 1, h => by
    show same_charged_brk par (c (m + 1) :: c m :: (same_charged_upL c m ++ x :: rest)) = m + 1
    rw [same_charged_brk, if_pos (h m (by omega))]
    have := same_charged_brk_upL par c x rest hx m (fun q hq => h q (by omega))
    simp only [same_charged_upL, List.cons_append] at this
    omega

/-- **The route determines the chord.** -/
lemma same_charged_upL_inj (par : V → Option V) {c c' : ℕ → V} {m m' : ℕ} {x x' : V}
    {rest rest' : List V} (hx : par x ≠ some (c 0)) (hc : ∀ q, q < m → par (c q) = some (c (q + 1)))
    (hx' : par x' ≠ some (c' 0)) (hc' : ∀ q, q < m' → par (c' q) = some (c' (q + 1)))
    (h : same_charged_upL c (m + 1) ++ x :: rest = same_charged_upL c' (m' + 1) ++ x' :: rest') :
    c 0 = c' 0 ∧ x = x' := by
  have h1 := same_charged_brk_upL par c x rest hx m hc
  have h2 := same_charged_brk_upL par c' x' rest' hx' m' hc'
  rw [h] at h1
  obtain rfl : m = m' := h1.symm.trans h2
  have e1 := same_charged_upL_get_last c m (x :: rest)
  have e2 := same_charged_upL_get_last c' m (x' :: rest')
  rw [h] at e1
  have f1 := same_charged_upL_get_after c (m + 1) (x :: rest)
  have f2 := same_charged_upL_get_after c' (m + 1) (x' :: rest')
  rw [h] at f1
  refine ⟨Option.some.inj (e1.symm.trans e2), ?_⟩
  have := f1.symm.trans f2
  simpa using this

end lists


/-! ## Arms in a breadth-first forest -/

section arm

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}

/-- The arm of a rooted vertex `v` of depth `n`: rooted vertices of depth `≤ n`, distinct, joined
by parent edges, with `idxOf u + r(u) = n`. -/
lemma same_charged_arm_facts {par : V → Option V} (hpar : IsBFSForest H X par) : ∀ n v,
    Rooted H X v → depth H X v = n →
    (∀ u ∈ same_charged_arm (same_charged_up par) n v, Rooted H X u ∧ depth H X u ≤ n) ∧
    (same_charged_arm (same_charged_up par) n v).Nodup ∧
    (same_charged_arm (same_charged_up par) n v).IsChain H.Adj ∧
    (∀ u ∈ same_charged_arm (same_charged_up par) n v,
      (same_charged_arm (same_charged_up par) n v).idxOf u + depth H X u = n)
  | 0, v, hv, h0 => by
    refine ⟨fun u hu => ?_, List.nodup_singleton v, List.IsChain.singleton v, fun u hu => ?_⟩
    · simp only [same_charged_arm, List.mem_singleton] at hu
      subst hu; exact ⟨hv, by omega⟩
    · simp only [same_charged_arm, List.mem_singleton] at hu
      subst hu; simp [same_charged_arm, h0]
  | n + 1, v, hv, hn => by
    obtain ⟨-, hadj, hdep, hrt⟩ := same_charged_step hpar hv (by omega)
    obtain ⟨ih1, ih2, ih3, ih4⟩ :=
      same_charged_arm_facts hpar n (same_charged_up par v) hrt (by omega)
    have hnot : v ∉ same_charged_arm (same_charged_up par) n (same_charged_up par v) := fun hm => by
      have := (ih1 v hm).2; omega
    refine ⟨fun u hu => ?_, List.nodup_cons.2 ⟨hnot, ih2⟩, ?_, fun u hu => ?_⟩
    · simp only [same_charged_arm, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨hv, by omega⟩
      · exact ⟨(ih1 u hu).1, by have := (ih1 u hu).2; omega⟩
    · show (v :: same_charged_arm (same_charged_up par) n (same_charged_up par v)).IsChain H.Adj
      rw [List.isChain_cons]
      refine ⟨fun b hb => ?_, ih3⟩
      rw [same_charged_arm_head] at hb
      obtain rfl : same_charged_up par v = b := Option.some.inj (Option.mem_def.1 hb)
      exact hadj
    · show (v :: same_charged_arm (same_charged_up par) n (same_charged_up par v)).idxOf u + _ = _
      simp only [same_charged_arm, List.mem_cons] at hu
      rcases hu with rfl | hu
      · rw [List.idxOf_cons_self]; omega
      · have hne : v ≠ u := fun h => hnot (h ▸ hu)
        rw [List.idxOf_cons_ne _ hne]
        have := ih4 u hu; omega

end arm

/-! ## Routes of same-owner chords (deterministic) -/

section route

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (l : List V)
  (par : V → Option V) (asg : V → V)

/-- The owning pivot `v_j` of `x`: the assigned pivot of the root of its tree. -/
noncomputable def same_charged_own (x : V) : V := asg (treeRoot (exH P l) (exX P l) par x)

/-- `j`: the chronological index of the owning pivot of `x`. -/
noncomputable def same_charged_j (x : V) : ℕ := pivIdx l (same_charged_own P l par asg x)

/-- The base of the route of a chord at `x`: the arm `[x, par x, …, root]` followed by the prefix
`P_j = [v_j, …, v_0]` of the owning pivot. -/
noncomputable def same_charged_base (x : V) : List V :=
  same_charged_arm (same_charged_up par) (depth (exH P l) (exX P l) x) x ++
    l.drop (l.idxOf (same_charged_own P l par asg x))

/-- The chain from `y`: its parents up to the root of its tree, then the owning pivot. -/
noncomputable def same_charged_chain (y : V) (q : ℕ) : V :=
  if q ≤ depth (exH P l) (exX P l) y then (same_charged_up par)^[q] y
  else same_charged_own P l par asg y

open Classical in
/-- `k`: the first index at which the chain from `y` meets the base of `x` (the first repeat). -/
noncomputable def same_charged_k (x y : V) : ℕ :=
  if h : ∃ q, same_charged_chain P l par asg y q ∈ same_charged_base P l par asg x then Nat.find h
  else 0

/-- **The failing extension of the oriented chord `(x, y)`**: `σ = [c (k-1), …, c 0] ++ base`
(the route `v_j, root, …, x, y = c 0, …, c (k-1)` written newest first), with repeat `z = c k`. -/
noncomputable def same_charged_route (p : V × V) : List V × V :=
  (same_charged_upL (same_charged_chain P l par asg p.2) (same_charged_k P l par asg p.1 p.2) ++
      same_charged_base P l par asg p.1,
    same_charged_chain P l par asg p.2 (same_charged_k P l par asg p.1 p.2))

variable {P l par asg}

/-- The chain from a rooted `y`: parents (rooted, off the path, depths decreasing) up to the root,
then the owning pivot; consecutive entries are `G[S]`-adjacent, and below the root they are parent
steps. -/
lemma same_charged_chain_facts (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) {y : V}
    (hy : Rooted (exH P l) (exX P l) y) :
    (∀ q ≤ depth (exH P l) (exX P l) y,
      same_charged_chain P l par asg y q = (same_charged_up par)^[q] y ∧
      Rooted (exH P l) (exX P l) (same_charged_chain P l par asg y q) ∧
      depth (exH P l) (exX P l) (same_charged_chain P l par asg y q) + q =
        depth (exH P l) (exX P l) y ∧
      same_charged_chain P l par asg y q ∉ l.toFinset ∧
      P.GS.Adj (same_charged_chain P l par asg y q) (same_charged_chain P l par asg y (q + 1))) ∧
    same_charged_chain P l par asg y (depth (exH P l) (exX P l) y + 1) =
      same_charged_own P l par asg y ∧
    (∀ q < depth (exH P l) (exX P l) y,
      par (same_charged_chain P l par asg y q) = some (same_charged_chain P l par asg y (q + 1))) := by
  have hlow : ∀ q ≤ depth (exH P l) (exX P l) y,
      same_charged_chain P l par asg y q = (same_charged_up par)^[q] y := fun q hq => if_pos hq
  have htop : same_charged_chain P l par asg y (depth (exH P l) (exX P l) y + 1) =
      same_charged_own P l par asg y := if_neg (by omega)
  refine ⟨fun q hq => ?_, htop, fun q hq => ?_⟩
  · obtain ⟨h1, h2⟩ := same_charged_iter hpar hy q hq
    rw [hlow q hq]
    refine ⟨rfl, h1, h2, same_charged_rooted_not_mem P l h1, ?_⟩
    rcases Nat.lt_or_ge q (depth (exH P l) (exX P l) y) with hlt | hge
    · rw [hlow (q + 1) hlt]
      exact same_charged_ext_adj P l (same_charged_iter_step hpar hy hlt).2
    · have hq' : q = depth (exH P l) (exX P l) y := le_antisymm hq hge
      rw [show q + 1 = depth (exH P l) (exX P l) y + 1 by omega, htop, hq']
      exact (hasg _ (same_charged_root_mem hpar hy)).2.symm
  · rw [hlow q hq.le, hlow (q + 1) hq]
    exact (same_charged_iter_step hpar hy hq).1

/-- The owning pivot of a rooted `x` is on the path. -/
lemma same_charged_own_mem (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) {x : V}
    (hx : Rooted (exH P l) (exX P l) x) : same_charged_own P l par asg x ∈ l :=
  List.mem_toFinset.1 (hasg _ (same_charged_root_mem hpar hx)).1

/-- The prefix `P_j` of a pivot `v ∈ l` starts with `v`. -/
lemma same_charged_drop_idxOf {v : V} (hv : v ∈ l) :
    l.drop (l.idxOf v) = v :: l.drop (l.idxOf v + 1) := by
  have hidx := List.idxOf_lt_length_of_mem hv
  rw [List.drop_eq_getElem_cons hidx, List.getElem_idxOf hidx]

/-- **The first repeat** `k`: `1 ≤ k ≤ r(y) + 1`, `c k` lies in the base, `c q` does not for
`q < k`. -/
lemma same_charged_k_facts (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) {x y : V}
    (hc : s(x, y) ∈ chords (exH P l) (exX P l) par)
    (hso : SameOwner (exH P l) (exX P l) par asg s(x, y)) :
    1 ≤ same_charged_k P l par asg x y ∧
    same_charged_k P l par asg x y ≤ depth (exH P l) (exX P l) y + 1 ∧
    same_charged_chain P l par asg y (same_charged_k P l par asg x y) ∈
      same_charged_base P l par asg x ∧
    ∀ q < same_charged_k P l par asg x y,
      same_charged_chain P l par asg y q ∉ same_charged_base P l par asg x := by
  obtain ⟨hxy, hxR, hyR, hpx, -⟩ := same_charged_chord hc
  obtain ⟨hlowF, htop, -⟩ := same_charged_chain_facts hpar hasg hyR
  have hown : same_charged_own P l par asg y = same_charged_own P l par asg x :=
    same_charged_owner hso
  have hvl := same_charged_own_mem hpar hasg hxR
  have hvP : same_charged_own P l par asg x ∈
      l.drop (l.idxOf (same_charged_own P l par asg x)) := by
    rw [same_charged_drop_idxOf hvl]; exact List.mem_cons_self
  have hex : ∃ q, same_charged_chain P l par asg y q ∈ same_charged_base P l par asg x :=
    ⟨_, by rw [htop, hown]; exact List.mem_append_right _ hvP⟩
  have hy_nb : y ∉ same_charged_base P l par asg x := by
    intro hm
    rcases List.mem_append.1 hm with hA | hP
    · obtain ⟨q, hq, hqy⟩ := same_charged_mem_arm _ _ _ _ hA
      obtain ⟨h1, h2⟩ := same_charged_iter hpar hxR q hq
      rw [hqy] at h1 h2
      have hle := same_charged_depth_le_of_adj _ _ hxy hyR
      rcases q with _ | _ | q
      · rw [Function.iterate_zero_apply] at hqy
        subst hqy
        exact SimpleGraph.irrefl _ hxy
      · have h3 := (same_charged_iter_step hpar hxR (q := 0) (by omega)).1
        rw [hqy, Function.iterate_zero_apply] at h3
        exact hpx h3
      · omega
    · exact same_charged_rooted_not_mem P l hyR (List.mem_toFinset.2 (List.mem_of_mem_drop hP))
  unfold same_charged_k
  rw [dif_pos hex]
  refine ⟨?_, Nat.find_min' hex (by rw [htop, hown]; exact List.mem_append_right _ hvP),
    Nat.find_spec hex, fun q hq => Nat.find_min hex hq⟩
  by_contra h0
  have h1 := Nat.find_spec hex
  rw [show Nat.find hex = 0 by omega, (hlowF 0 (Nat.zero_le _)).1, Function.iterate_zero_apply]
    at h1
  exact hy_nb h1


/-- **The route of a same-owner chord is a failing extension** (forest.md §1 ¶3): `σ` is a live
list of `G[S]` from the root extending `P_j`, `z ∈ σ` is adjacent to the head of `σ` and is not its
predecessor, and the mass exponent `|σ| - j` plus the lag `a = pivIdx σ z - j` is
`r(x) + r(y) + 3 ≤ 2 r_e + 4`. -/
theorem same_charged_route_spec (hl : IsLive P.GS P.root l)
    (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) {x y : V}
    (hc : s(x, y) ∈ chords (exH P l) (exX P l) par)
    (hso : SameOwner (exH P l) (exX P l) par asg s(x, y)) :
    ∀ σz : List V × V, same_charged_route P l par asg (x, y) = σz →
      σz.1 ∈ liveSet P.GS P.root ∧
      l.drop (l.length - 1 - same_charged_j P l par asg x) <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
      (∀ v, σz.1.head? = some v → P.GS.Adj v σz.2) ∧ σz.1.tail.head? ≠ some σz.2 ∧
      same_charged_j P l par asg x ≤ pivIdx σz.1 σz.2 ∧
      (σz.1.length - same_charged_j P l par asg x) +
          (pivIdx σz.1 σz.2 - same_charged_j P l par asg x) ≤
        2 * edgeDepth (exH P l) (exX P l) s(x, y) + 4 := by
  intro σz hσz
  obtain ⟨hxy, hxR, hyR, hpx, hpy⟩ := same_charged_chord hc
  obtain ⟨hk1, hk2, hk3, hk4⟩ := same_charged_k_facts hpar hasg hc hso
  obtain ⟨hlowF, htop, hparc⟩ := same_charged_chain_facts hpar hasg hyR
  have hown : same_charged_own P l par asg y = same_charged_own P l par asg x :=
    same_charged_owner hso
  have hvl := same_charged_own_mem hpar hasg hxR
  have hidx := List.idxOf_lt_length_of_mem hvl
  obtain ⟨hA_mem, hA_nd, hA_ch, hA_idx⟩ :=
    same_charged_arm_facts hpar (depth (exH P l) (exX P l) x) x hxR rfl
  have hdxy := same_charged_depth_le_of_adj _ _ hxy hyR
  have hdyx := same_charged_depth_le_of_adj _ _ hxy.symm hxR
  have hroot := same_charged_root_mem hpar hxR
  -- names
  set k := same_charged_k P l par asg x y with hkdef
  set c := same_charged_chain P l par asg y with hcdef
  set v := same_charged_own P l par asg x with hvdef
  set A := same_charged_arm (same_charged_up par) (depth (exH P l) (exX P l) x) x with hAdef
  set Pj := l.drop (l.idxOf v) with hPjdef
  have hbase : same_charged_base P l par asg x = A ++ Pj := rfl
  rw [hbase] at hk3 hk4
  have hroute : same_charged_route P l par asg (x, y) = (same_charged_upL c k ++ (A ++ Pj), c k) :=
    rfl
  rw [hroute] at hσz
  subst hσz
  dsimp only
  -- the prefix `P_j`
  have hPj_cons : Pj = v :: l.drop (l.idxOf v + 1) := same_charged_drop_idxOf hvl
  have hPj_vs : ∀ u ∈ Pj, u ∈ l.toFinset := fun u hu =>
    List.mem_toFinset.2 (List.mem_of_mem_drop hu)
  have hPj_nd : Pj.Nodup := hl.2.1.sublist (List.drop_sublist _ _)
  have hPj_ch : Pj.IsChain P.GS.Adj := hl.2.2.suffix (List.drop_suffix _ _)
  have hPj_last : Pj.getLast? = some P.root := by
    rw [hPjdef, List.getLast?_drop, if_neg (by omega)]; exact hl.1
  have hPj_len : Pj.length = l.length - l.idxOf v := List.length_drop
  have hPj_idx : Pj.idxOf v = 0 := by rw [hPj_cons]; exact List.idxOf_cons_self
  -- the arm
  have hA_len : A.length = depth (exH P l) (exX P l) x + 1 := same_charged_arm_length _ _ _
  have hA_head : A.head? = some x := same_charged_arm_head _ _ _
  have hA_last : A.getLast? = some (treeRoot (exH P l) (exX P l) par x) :=
    same_charged_arm_getLast _ _ _
  have hA_out : ∀ u ∈ A, u ∉ l.toFinset := fun u hu =>
    same_charged_rooted_not_mem P l (hA_mem u hu).1
  have hxA : x ∈ A := by
    obtain ⟨r, hr⟩ := same_charged_arm_cons (same_charged_up par) (depth (exH P l) (exX P l) x) x
    rw [hAdef, hr]; exact List.mem_cons_self
  -- the base
  have hB_nd : (A ++ Pj).Nodup :=
    List.nodup_append.2 ⟨hA_nd, hPj_nd, fun a ha b hb hab => hA_out a ha (hab ▸ hPj_vs b hb)⟩
  have hB_ch : (A ++ Pj).IsChain P.GS.Adj := by
    refine List.isChain_append.2 ⟨hA_ch.imp fun a b h => same_charged_ext_adj P l h, hPj_ch,
      fun a ha b hb => ?_⟩
    rw [hA_last] at ha
    rw [hPj_cons] at hb
    obtain rfl := Option.some.inj (Option.mem_def.1 ha)
    obtain rfl := Option.some.inj (Option.mem_def.1 hb)
    exact (hasg _ hroot).2.symm
  -- the chain part `U`
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hU_out : ∀ u ∈ same_charged_upL c k, u ∉ A ++ Pj := fun u hu => by
    obtain ⟨q, hq, rfl⟩ := (same_charged_mem_upL c k u).1 hu
    exact hk4 q hq
  have hU_nd : (same_charged_upL c k).Nodup := by
    refine same_charged_upL_nodup c k fun q q' hq hq' he => ?_
    have h1 := (hlowF q (by omega)).2.2.1
    have h2 := (hlowF q' (by omega)).2.2.1
    rw [he] at h1
    omega
  have hU_ch : (same_charged_upL c k).IsChain P.GS.Adj :=
    same_charged_upL_chain c _ k fun q hq => ((hlowF q (by omega)).2.2.2.2).symm
  have hc0 : c 0 = y := by rw [(hlowF 0 (Nat.zero_le _)).1, Function.iterate_zero_apply]
  have hU_last : (same_charged_upL c k).getLast? = some y := by
    rw [hk', same_charged_upL_getLast, hc0]
  have hU_len : (same_charged_upL c k).length = k := same_charged_upL_length c k
  have hz_nU : c k ∉ same_charged_upL c k := fun h => hU_out _ h hk3
  -- `σ` is live
  have hlive : IsLive P.GS P.root (same_charged_upL c k ++ (A ++ Pj)) := by
    refine ⟨?_, List.nodup_append.2 ⟨hU_nd, hB_nd, fun a ha b hb hab => hU_out a ha (hab ▸ hb)⟩,
      List.isChain_append.2 ⟨hU_ch, hB_ch, fun a ha b hb => ?_⟩⟩
    · rw [List.getLast?_append, List.getLast?_append, hPj_last]; rfl
    · rw [hU_last] at ha
      rw [List.head?_append, hA_head] at hb
      obtain rfl := Option.some.inj (Option.mem_def.1 ha)
      obtain rfl := Option.some.inj (Option.mem_def.1 hb)
      exact same_charged_ext_adj P l hxy.symm
  -- `j`
  have hj : same_charged_j P l par asg x = l.length - 1 - l.idxOf v := rfl
  have hidx_lt : l.idxOf v < l.length := hidx
  -- the index of `z`
  have hσidx : (same_charged_upL c k ++ (A ++ Pj)).idxOf (c k) = k + (A ++ Pj).idxOf (c k) := by
    rw [List.idxOf_append_of_notMem hz_nU, hU_len]
  have hσlen : (same_charged_upL c k ++ (A ++ Pj)).length =
      k + (depth (exH P l) (exX P l) x + 1 + (l.length - l.idxOf v)) := by
    simp only [List.length_append, hU_len, hA_len, hPj_len]
  have he : edgeDepth (exH P l) (exX P l) s(x, y) =
      min (depth (exH P l) (exX P l) x) (depth (exH P l) (exX P l) y) := rfl
  refine ⟨(Walks.mem_liveSet P.GS).2 hlive, ?_, List.mem_append_right _ hk3, ?_, ?_, ?_⟩
  · -- suffix
    rw [hj, show l.length - 1 - (l.length - 1 - l.idxOf v) = l.idxOf v by omega, ← hPjdef,
      ← List.append_assoc]
    exact List.suffix_append _ _
  · -- head adjacency
    intro u hu
    rw [hk', show same_charged_upL c (k' + 1) = c k' :: same_charged_upL c k' from rfl,
      List.cons_append, List.head?_cons] at hu
    obtain rfl := Option.some.inj hu
    rw [hk']
    exact (hlowF k' (by omega)).2.2.2.2
  · -- the repeat is not the predecessor
    rw [hk', show same_charged_upL c (k' + 1) = c k' :: same_charged_upL c k' from rfl,
      List.cons_append, List.tail_cons]
    rcases k' with _ | k''
    · -- `k = 1`: the predecessor is `x`
      rw [show same_charged_upL c 0 = [] from rfl, List.nil_append, List.head?_append, hA_head]
      intro hx1
      have hx1' : x = c (0 + 1) := Option.some.inj hx1
      rcases Nat.lt_or_ge 0 (depth (exH P l) (exX P l) y) with hpos | hzero
      · have := hparc 0 hpos
        rw [hc0, ← hx1'] at this
        exact hpy this
      · have hd0 : depth (exH P l) (exX P l) y = 0 := by omega
        have : c (0 + 1) = v := by rw [show 0 + 1 = depth (exH P l) (exX P l) y + 1 by omega, htop,
          hown]
        rw [this] at hx1'
        exact hA_out x hxA (hx1' ▸ List.mem_toFinset.2 hvl)
    · -- `k ≥ 2`: the predecessor is `c (k - 2)`
      rw [show same_charged_upL c (k'' + 1) = c k'' :: same_charged_upL c k'' from rfl,
        List.cons_append, List.head?_cons]
      intro hx1
      have hx1' : c k'' = c (k'' + 1 + 1) := Option.some.inj hx1
      rcases Nat.lt_or_ge (k'' + 1) (depth (exH P l) (exX P l) y) with hlt | hge
      · have h1 := (hlowF k'' (by omega)).2.2.1
        have h2 := (hlowF (k'' + 1 + 1) (by omega)).2.2.1
        rw [← hx1'] at h2
        omega
      · have : c (k'' + 1 + 1) = v := by
          rw [show k'' + 1 + 1 = depth (exH P l) (exX P l) y + 1 by omega, htop, hown]
        rw [this] at hx1'
        exact (hlowF k'' (by omega)).2.2.2.1 (hx1' ▸ List.mem_toFinset.2 hvl)
  · -- the exponent bound
    unfold pivIdx
    rw [hσidx, hσlen, hj, he]
    by_cases hzA : c k ∈ A
    · rw [List.idxOf_append_of_mem hzA]
      have hia := hA_idx (c k) hzA
      have hky : k ≤ depth (exH P l) (exX P l) y := by
        by_contra hky
        have : c k = v := by
          rw [show k = depth (exH P l) (exX P l) y + 1 by omega, htop, hown]
        exact hA_out _ hzA (this ▸ List.mem_toFinset.2 hvl)
      have hdz := (hlowF k hky).2.2.1
      rcases le_total (depth (exH P l) (exX P l) x) (depth (exH P l) (exX P l) y) with h | h
      · rw [min_eq_left h]; constructor <;> omega
      · rw [min_eq_right h]; constructor <;> omega
    · have hzP : c k ∈ Pj := (List.mem_append.1 hk3).resolve_left hzA
      have hkv : k = depth (exH P l) (exX P l) y + 1 := by
        by_contra hkv
        exact (hlowF k (by omega)).2.2.2.1 (hPj_vs _ hzP)
      have hzv : c k = v := by rw [hkv, htop, hown]
      rw [List.idxOf_append_of_notMem hzA, hA_len, hzv, hPj_idx]
      rcases le_total (depth (exH P l) (exX P l) x) (depth (exH P l) (exX P l) y) with h | h
      · rw [min_eq_left h]; constructor <;> omega
      · rw [min_eq_right h]; constructor <;> omega

/-- **For fixed `j` the route determines the oriented chord** ("the crossing is determined up to
one by the route and `a`"). -/
theorem same_charged_route_inj (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) {x y x' y' : V}
    (hc : s(x, y) ∈ chords (exH P l) (exX P l) par)
    (hso : SameOwner (exH P l) (exX P l) par asg s(x, y))
    (hc' : s(x', y') ∈ chords (exH P l) (exX P l) par)
    (hso' : SameOwner (exH P l) (exX P l) par asg s(x', y'))
    (hj : same_charged_j P l par asg x = same_charged_j P l par asg x')
    (h : same_charged_route P l par asg (x, y) = same_charged_route P l par asg (x', y')) :
    (x, y) = (x', y') := by
  obtain ⟨-, hxR, hyR, hpx, -⟩ := same_charged_chord hc
  obtain ⟨-, hxR', hyR', hpx', -⟩ := same_charged_chord hc'
  obtain ⟨hk1, hk2, -, -⟩ := same_charged_k_facts hpar hasg hc hso
  obtain ⟨hk1', hk2', -, -⟩ := same_charged_k_facts hpar hasg hc' hso'
  obtain ⟨hlowF, -, hparc⟩ := same_charged_chain_facts hpar hasg hyR
  obtain ⟨hlowF', -, hparc'⟩ := same_charged_chain_facts hpar hasg hyR'
  have hidx := List.idxOf_lt_length_of_mem (same_charged_own_mem hpar hasg hxR)
  have hidx' := List.idxOf_lt_length_of_mem (same_charged_own_mem hpar hasg hxR')
  have hi : l.idxOf (same_charged_own P l par asg x) = l.idxOf (same_charged_own P l par asg x') := by
    unfold same_charged_j pivIdx at hj; omega
  have h1 := congrArg Prod.fst h
  simp only [same_charged_route, same_charged_base] at h1
  rw [hi, ← List.append_assoc, ← List.append_assoc] at h1
  have h2 := List.append_cancel_right h1
  obtain ⟨m, hm⟩ : ∃ m, same_charged_k P l par asg x y = m + 1 := ⟨_, (Nat.sub_add_cancel hk1).symm⟩
  obtain ⟨m', hm'⟩ : ∃ m', same_charged_k P l par asg x' y' = m' + 1 :=
    ⟨_, (Nat.sub_add_cancel hk1').symm⟩
  obtain ⟨rest, hrest⟩ := same_charged_arm_cons (same_charged_up par) (depth (exH P l) (exX P l) x) x
  obtain ⟨rest', hrest'⟩ :=
    same_charged_arm_cons (same_charged_up par) (depth (exH P l) (exX P l) x') x'
  rw [hm, hm', hrest, hrest'] at h2
  have hc0 : same_charged_chain P l par asg y 0 = y := by
    rw [(hlowF 0 (Nat.zero_le _)).1, Function.iterate_zero_apply]
  have hc0' : same_charged_chain P l par asg y' 0 = y' := by
    rw [(hlowF' 0 (Nat.zero_le _)).1, Function.iterate_zero_apply]
  obtain ⟨hy, hx⟩ := same_charged_upL_inj par (by rw [hc0]; exact hpx)
    (fun q hq => hparc q (by omega)) (by rw [hc0']; exact hpx') (fun q hq => hparc' q (by omega)) h2
  rw [hc0, hc0'] at hy
  rw [hx, hy]

end route


/-! ## The forecast family and prefix bookkeeping -/

section prob

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The forecast family `Y_j = Σ_{a < n'} d^{-a} 1{I = j + a}` (forest.md §1, "The first family of
forecasts above and summation with `d^{-a}`"). -/
noncomputable def same_charged_Y (P : DirectedProblem V d) (n' : ℕ) : ℕ → Fn d :=
  fun j t w => ∑ a ∈ range n', ((d : ℝ)⁻¹) ^ a * lagIInd P a j t w

lemma same_charged_lagI_nonneg (P : DirectedProblem V d) (a j t : ℕ) (w : Word d t) :
    0 ≤ lagIInd P a j t w := by
  unfold lagIInd
  split
  · split_ifs <;> norm_num
  · exact le_rfl

/-- At a fixed departure, at most one lag `a` has `I = j + a`. -/
lemma same_charged_lagI_sum_le (P : DirectedProblem V d) (n' j t : ℕ) (w : Word d t) :
    ∑ a ∈ range n', lagIInd P a j t w ≤ 1 := by
  unfold lagIInd
  rcases h : bareFail P w with _ | ⟨T, _ | i⟩
  · simp
  · simp
  · simp only
    rw [Finset.sum_boole]
    have hc : ((range n').filter (fun a => i = j + a)).card ≤ 1 :=
      Finset.card_le_one.2 fun x hx y hy => by
        simp only [Finset.mem_filter] at hx hy
        omega
    exact_mod_cast hc

lemma same_charged_inv_le (hd : 2 ≤ d) : (d : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)

lemma same_charged_Y_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) (n' j t : ℕ) (w : Word d t) :
    0 ≤ same_charged_Y P n' j t w :=
  Finset.sum_nonneg fun a _ => mul_nonneg (by positivity) (same_charged_lagI_nonneg P a j t w)

lemma same_charged_Y_le_one (hd : 2 ≤ d) (P : DirectedProblem V d) (n' j t : ℕ) (w : Word d t) :
    same_charged_Y P n' j t w ≤ 1 := by
  unfold same_charged_Y
  have hinv : (d : ℝ)⁻¹ ≤ 1 := (same_charged_inv_le hd).trans (by norm_num)
  calc ∑ a ∈ range n', ((d : ℝ)⁻¹) ^ a * lagIInd P a j t w
      ≤ ∑ a ∈ range n', lagIInd P a j t w :=
        Finset.sum_le_sum fun a _ => mul_le_of_le_one_left (same_charged_lagI_nonneg P a j t w)
          (pow_le_one₀ (by positivity) hinv)
    _ ≤ 1 := same_charged_lagI_sum_le P n' j t w

/-- **`Σ_j Y_j ≤ 2` on every word** (`lagI_count`: each lag occurs at most once). -/
lemma same_charged_Y_sum (hd : 2 ≤ d) (P : DirectedProblem V d) (n' : ℕ) (w : Word d n') :
    ∑ s ∈ range n', same_charged_Y P n' s n' w ≤ 2 := by
  unfold same_charged_Y
  rw [Finset.sum_comm]
  calc ∑ a ∈ range n', ∑ s ∈ range n', ((d : ℝ)⁻¹) ^ a * lagIInd P a s n' w
      = ∑ a ∈ range n', ((d : ℝ)⁻¹) ^ a * ∑ s ∈ range n', lagIInd P a s n' w :=
        Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ range n', (1 / (2 : ℝ)) ^ a := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : ((d : ℝ)⁻¹) ^ a ≤ (1 / 2 : ℝ) ^ a :=
          pow_le_pow_left₀ (by positivity) (same_charged_inv_le hd) a
        calc ((d : ℝ)⁻¹) ^ a * ∑ s ∈ range n', lagIInd P a s n' w ≤ ((d : ℝ)⁻¹) ^ a * 1 :=
              mul_le_mul_of_nonneg_left (lagI_count P a n' w) (by positivity)
          _ ≤ (1 / 2 : ℝ) ^ a := by rw [mul_one]; exact h1
    _ ≤ 2 := sum_geometric_two_le n'

/-- The forecast of `Y_j` is the `d^{-a}`-weighted sum of the lag forecasts. -/
lemma same_charged_fcast_Y (P : DirectedProblem V d) (n' : ℕ) {j : ℕ} (hj : j < n')
    (u : Word d j) :
    fcast n' (same_charged_Y P n') j u =
      ∑ a ∈ range n', ((d : ℝ)⁻¹) ^ a * fcast n' (lagIInd P a) j u := by
  unfold fcast
  simp only [if_pos hj]
  calc condE (same_charged_Y P n' j) (n' - j) j u
      = ∑ a ∈ range n', condE (fun t w => ((d : ℝ)⁻¹) ^ a * lagIInd P a j t w) (n' - j) j u :=
        s1_condE_sum _ _ _ _ _
    _ = _ := Finset.sum_congr rfl fun a _ => s1_condE_smul _ _ _ _ _

/-- The forecast at one departure is at most `1` (the current departure `t` is paid by this). -/
lemma same_charged_fcast_le_one (hd : 2 ≤ d) (P : DirectedProblem V d) (n' s : ℕ)
    (u : Word d s) : fcast n' (same_charged_Y P n') s u ≤ 1 := by
  unfold fcast
  split_ifs
  · calc condE (same_charged_Y P n' s) (n' - s) s u ≤ condE (fun _ _ => (1 : ℝ)) (n' - s) s u :=
          s1_condE_mono 0 (fun t _ w => same_charged_Y_le_one hd P n' s t w) _ _ _ (Nat.zero_le _)
      _ = 1 := s1_condE_const hd 1 _ _ _
  · norm_num

/-- Prefixes of prefixes. -/
lemma same_charged_wpre_wpre {N t j : ℕ} (w : Word d N) (ht : t ≤ N) (hj : j ≤ t) :
    wpre (wpre w t ht) j hj = wpre w j (hj.trans ht) := by
  funext i
  simp only [wpre]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- Prefixes of bare-live words are bare-live. -/
lemma same_charged_wpre_live (P : DirectedProblem V d) : ∀ (t : ℕ) (u : Word d t),
    (P.bareRun u).isSome = true → ∀ j (hj : j ≤ t), (P.bareRun (wpre u j hj)).isSome = true
  | 0, u, hu, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [barePath_wpre_self u hj]; exact hu
  | t + 1, u, hu, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [barePath_wpre_tail u j hj (by omega)]
      exact same_charged_wpre_live P t (Fin.tail u) (barePath_wpre_tail_live P u hu) j (by omega)
    · obtain rfl : j = t + 1 := by omega
      rw [barePath_wpre_self u hj]; exact hu

open Classical in
/-- `Σ_{j < t} a(P_j) ≤ Σ_{s < N, P_s live} a(P_s)` at a live prefix `P_t`, `t ≤ N` (`a ≥ 0`). -/
lemma same_charged_cumSum_ge (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) (a : Fn d)
    (ha : ∀ t w, 0 ≤ a t w) : ∀ (N : ℕ) (w : Word d N) (t : ℕ) (ht : t ≤ N),
      live t (wpre w t ht) → ∑ j ∈ range t, preVal a w j ≤ cumSum live a N w
  | 0, w, t, ht, _ => by
    obtain rfl : t = 0 := by omega
    simp [cumSum]
  | N + 1, w, t, ht, hlive => by
    have hpre : ∀ j, j ≤ N → preVal a w j = preVal a (Fin.tail w) j := fun j hj => by
      unfold preVal
      rw [dif_pos (by omega : j ≤ N + 1), dif_pos hj, barePath_wpre_tail w j (by omega) hj]
    have hcs : cumSum live a (N + 1) w = cumSum live a N (Fin.tail w) +
        if live N (Fin.tail w) then a N (Fin.tail w) else 0 := rfl
    have hnn : 0 ≤ (if live N (Fin.tail w) then a N (Fin.tail w) else 0) := by
      split_ifs
      · exact ha _ _
      · exact le_rfl
    rcases Nat.lt_or_ge t (N + 1) with hlt | hge
    · have ht' : t ≤ N := by omega
      rw [Finset.sum_congr rfl fun j hj => hpre j (by have := Finset.mem_range.1 hj; omega)]
      have ih := same_charged_cumSum_ge live hclosed a ha N (Fin.tail w) t ht'
        (by rwa [← barePath_wpre_tail w t ht ht'])
      rw [hcs]; linarith
    · obtain rfl : t = N + 1 := by omega
      rw [barePath_wpre_self w ht] at hlive
      have hlive' : live N (Fin.tail w) := hclosed N (Fin.tail w) (w 0) (by rwa [s1_ext_self])
      rw [Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj => hpre j (by have := Finset.mem_range.1 hj; omega)]
      have ih := same_charged_cumSum_ge live hclosed a ha N (Fin.tail w) N le_rfl
        (by rwa [barePath_wpre_self])
      have hN : preVal a w N = a N (Fin.tail w) := by
        unfold preVal
        rw [dif_pos (by omega), barePath_wpre_tail w N (by omega) le_rfl, barePath_wpre_self]
      rw [hcs, if_pos hlive', hN]; linarith

end prob

/-! ## Summation -/

/-- Unordered chords are dominated by oriented pairs (every edge has a representative). -/
lemma same_charged_sum_sym2 {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V))
    (F : Sym2 V → ℝ) (hF : ∀ e, 0 ≤ F e) :
    ∑ e ∈ E, F e ≤ ∑ p ∈ (univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ E),
      F s(p.1, p.2) := by
  refine le_of_le_of_eq ?_ (Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
    (t := E) (fun p hp => (Finset.mem_filter.1 hp).2) _)
  refine Finset.sum_le_sum fun e he => ?_
  revert he
  refine Sym2.ind (fun a b he => ?_) e
  have hmem : (a, b) ∈ ((univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ E)).filter
      (fun p => s(p.1, p.2) = s(a, b)) := by
    simpa using he
  exact Finset.single_le_sum (f := fun p : V × V => F s(p.1, p.2)) (fun p _ => hF _) hmem

/-- `d^{-2r} ≤ d⁴ d^{-A} d^{-B}` when `A + B ≤ 2r + 4`. -/
lemma same_charged_pow_bound {d : ℕ} (hd : 2 ≤ d) {A B r : ℕ} (h : A + B ≤ 2 * r + 4) :
    ((d : ℝ)⁻¹) ^ (2 * r) ≤ (d : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ A * ((d : ℝ)⁻¹) ^ B) := by
  have hd0 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hinv : (d : ℝ)⁻¹ ≤ 1 := (same_charged_inv_le hd).trans (by norm_num)
  rw [← pow_add]
  have h1 : ((d : ℝ)⁻¹) ^ (2 * r + 4) ≤ ((d : ℝ)⁻¹) ^ (A + B) :=
    pow_le_pow_of_le_one (by positivity) hinv h
  have h4 : (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ 4 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  calc ((d : ℝ)⁻¹) ^ (2 * r) = (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (2 * r + 4) := by
        rw [pow_add]
        calc ((d : ℝ)⁻¹) ^ (2 * r) = ((d : ℝ)⁻¹) ^ (2 * r) * ((d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ 4) := by
              rw [h4, mul_one]
          _ = _ := by ring
    _ ≤ (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (A + B) := mul_le_mul_of_nonneg_left h1 (by positivity)


/-! ## One departure: [EAR-TRAJ] (ii) summed with `d^{-a}` -/

/-- At a bare-live history `u` of length `j`, distinct failing extensions with lags `a < n'` and
lengths `≤ n'` have `Σ d^{-(|σ|-j)} d^{-a} ≤ fcast n' Y j u` ([EAR-TRAJ] (ii) at every lag `a`). -/
lemma same_charged_perj {d : ℕ} (H_ear_traj : EarTrajStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (R : Finset (List V × V))
    (hR : ∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
        (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2)
    (n' : ℕ) (hj : j < n')
    (hR2 : ∀ σz ∈ R, j ≤ pivIdx σz.1 σz.2 ∧ pivIdx σz.1 σz.2 < n' ∧ σz.1.length ≤ n') :
    ∑ σz ∈ R, ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j) ≤
      fcast n' (same_charged_Y P n') j u := by
  have E := (H_ear_traj P u hu R hR).2
  rw [same_charged_fcast_Y P n' hj u]
  refine le_of_eq_of_le (Finset.sum_fiberwise_of_maps_to
    (g := fun σz : List V × V => pivIdx σz.1 σz.2 - j) (t := range n')
    (fun σz hσz => Finset.mem_range.2 (by have := hR2 σz hσz; omega))
    (fun σz => ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j))).symm ?_
  refine Finset.sum_le_sum fun a _ => ?_
  have hfil : R.filter (fun σz => pivIdx σz.1 σz.2 - j = a) =
      R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ n') := by
    refine Finset.filter_congr fun σz hσz => ?_
    have := hR2 σz hσz
    constructor
    · intro h; exact ⟨by omega, this.2.2⟩
    · intro h; omega
  rw [hfil]
  calc ∑ σz ∈ R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ n'),
        ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j)
      = ((d : ℝ)⁻¹) ^ a * ∑ σz ∈ R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ n'),
          ((d : ℝ)⁻¹) ^ (σz.1.length - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σz hσz => ?_
        have := (Finset.mem_filter.1 hσz).2.1
        rw [show pivIdx σz.1 σz.2 - j = a by omega]; ring
    _ ≤ ((d : ℝ)⁻¹) ^ a * fcast n' (lagIInd P a) j u :=
        mul_le_mul_of_nonneg_left (E a n') (by positivity)

/-! ## One prefix -/

/-- **The same-owner chords at one prefix** (forest.md §1 ¶3): over oriented same-owner chords,
`Σ d^{-2r_e} ≤ d⁴ Σ_{j ≤ t} fcast n' Y j (P_j)`. -/
theorem same_charged_bound {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) {V : Type}
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {N : ℕ} (w : Word d N) (t : ℕ)
    (ht : t ≤ N) (hlive : P.bareLiveP t (wpre w t ht)) (l : List V)
    (hlw : barePath P (wpre w t ht) = l) (par : V → Option V) (asg : V → V)
    (hpar : IsBFSForest (exH P l) (exX P l) par)
    (hasg : IsAssignment P.GS l.toFinset (exX P l) asg) (n' : ℕ) (hn' : N < n')
    (hnV : Fintype.card V ≤ n') (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ chords (exH P l) (exX P l) par ∧ SameOwner (exH P l) (exX P l) par asg e) :
    ∑ p ∈ (univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ E),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) ≤
      (d : ℝ) ^ 4 * ∑ j ∈ range (t + 1), preVal (fcast n' (same_charged_Y P n')) w j := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨hl, hlen, -⟩ := bare_path_mass_spec P (wpre w t ht) bs hbs
  rw [hlw] at hl hlen
  set OC := (univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ E) with hOC
  have hOCmem : ∀ p ∈ OC, s(p.1, p.2) ∈ chords (exH P l) (exX P l) par ∧
      SameOwner (exH P l) (exX P l) par asg s(p.1, p.2) := fun p hp =>
    hE _ (Finset.mem_filter.1 hp).2
  have hjle : ∀ p ∈ OC, same_charged_j P l par asg p.1 ∈ range (t + 1) := fun p _ => by
    refine Finset.mem_range.2 ?_
    unfold same_charged_j pivIdx
    omega
  refine le_of_eq_of_le (Finset.sum_fiberwise_of_maps_to hjle
    (fun p => ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)))).symm ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hjN : j ≤ N := hjt.trans ht
  have hu : (P.bareRun (wpre w j hjN)).isSome = true := by
    have := same_charged_wpre_live P t (wpre w t ht) hlive j hjt
    rwa [same_charged_wpre_wpre] at this
  have hbp : barePath P (wpre w j hjN) = l.drop (l.length - 1 - j) := by
    have := barePath_wpre P (wpre w t ht) hlive j hjt
    rw [same_charged_wpre_wpre, hlw] at this
    rw [this, hlen]; rfl
  set OCj := OC.filter (fun p => same_charged_j P l par asg p.1 = j) with hOCj
  have hspec : ∀ p ∈ OCj, _ := fun p hp =>
    same_charged_route_spec hl hpar hasg (hOCmem p (Finset.mem_filter.1 hp).1).1
      (hOCmem p (Finset.mem_filter.1 hp).1).2 (same_charged_route P l par asg p) rfl
  have hjp : ∀ p ∈ OCj, same_charged_j P l par asg p.1 = j := fun p hp => (Finset.mem_filter.1 hp).2
  have hinj : Set.InjOn (same_charged_route P l par asg) OCj := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.1 hp
    have hq' := Finset.mem_coe.1 hq
    have := same_charged_route_inj hpar hasg (hOCmem p (Finset.mem_filter.1 hp').1).1
      (hOCmem p (Finset.mem_filter.1 hp').1).2 (hOCmem q (Finset.mem_filter.1 hq').1).1
      (hOCmem q (Finset.mem_filter.1 hq').1).2 ((hjp p hp').trans (hjp q hq').symm) hpq
    exact this
  calc ∑ p ∈ OCj, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2))
      ≤ ∑ p ∈ OCj, (d : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ ((same_charged_route P l par asg p).1.length - j) *
          ((d : ℝ)⁻¹) ^ (pivIdx (same_charged_route P l par asg p).1
            (same_charged_route P l par asg p).2 - j)) := by
        refine Finset.sum_le_sum fun p hp => same_charged_pow_bound hd ?_
        have h := (hspec p hp).2.2.2.2.2.2
        rw [hjp p hp] at h
        exact h
    _ = (d : ℝ) ^ 4 * ∑ σz ∈ OCj.image (same_charged_route P l par asg),
          ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j) := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (d : ℝ) ^ 4 * fcast n' (same_charged_Y P n') j (wpre w j hjN) := by
        refine mul_le_mul_of_nonneg_left (same_charged_perj H_ear_traj P (wpre w j hjN) hu _
          (fun σz hσz => ?_) n' (by omega) (fun σz hσz => ?_)) (by positivity)
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσz
          obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hspec p hp
          rw [hjp p hp] at h2
          exact ⟨h1, hbp ▸ h2, h3, h4, h5⟩
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hσz
          obtain ⟨h1, -, h3, -, -, h6, -⟩ := hspec p hp
          rw [hjp p hp] at h6
          have hlenV := ((Walks.mem_liveSet P.GS).1 h1).2.1.length_le_card
          have hpos := List.length_pos_of_mem h3
          refine ⟨h6, ?_, by omega⟩
          unfold pivIdx
          omega
    _ = (d : ℝ) ^ 4 * preVal (fcast n' (same_charged_Y P n')) w j := by
        unfold preVal; rw [dif_pos hjN]

/-- **One prefix** (forest.md §1 ¶3): `sameW ≤ d⁴ Σ_{j ≤ t} fcast n' Y j (P_j)`. -/
theorem same_charged_prefix_le {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) {V : Type}
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {N : ℕ} (w : Word d N) (t : ℕ)
    (ht : t ≤ N) (hlive : P.bareLiveP t (wpre w t ht)) (par : V → Option V) (asg : V → V)
    (hpar : IsBFSForest (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) par)
    (hasg : IsAssignment P.GS (barePath P (wpre w t ht)).toFinset
      (exX P (barePath P (wpre w t ht))) asg) (n' : ℕ) (hn' : N < n')
    (hnV : Fintype.card V ≤ n') :
    sameW (exH P (barePath P (wpre w t ht))) (exX P (barePath P (wpre w t ht))) d par asg ≤
      (d : ℝ) ^ 4 * ∑ j ∈ range (t + 1), preVal (fcast n' (same_charged_Y P n')) w j := by
  classical
  unfold sameW
  exact (same_charged_sum_sym2 _ _ (fun e => by positivity)).trans
    (same_charged_bound hd H_ear_traj P w t ht hlive _ rfl par asg hpar hasg n' hn' hnV _
      (fun e he => Finset.mem_filter.1 he))

/-! ## The node -/

set_option linter.unusedVariables false in
/-- **[F-SAME] Same-owner chords** (forest.md §1, third paragraph; frozen statement
`SCForestNodes.lean:172`, with the `may_assume` hypotheses of the plan): "For a chord within the
tree of one root follow a route from its assigned pivot to an endpoint `x`, cross to `y` and follow
the parents back to the first repeat. If this is at index `a` of this route and the length is `m`,
then `a+m=r(x)+r(y)+3`. This also holds when starting in one tree and returning to the same pivot
from a different tree, with `a=0`. … The mass `d^{-m}` times `d^{-a}` therefore pays a fixed
multiple of the desired `d^{-2min(r(x),r(y))}`. The first family of forecasts above and summation
with `d^{-a}` pay for all these chords together, uniformly over the forest." Constants:
`c = 1/4`, `C₁ = 1 + 1/(4 log 2)`, `C₂ = d⁴`; charge `Z = 1 + Σ_{s < N, live} fcast n' Y s` at
`n' = N + |V| + 1`. -/
theorem same_charged {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) : SameStmt d := by
  unfold SameStmt Charged
  refine ⟨1 / (2 * 2), 1 + 1 / (2 * 2 * Real.log 2), (d : ℝ) ^ 4, by norm_num, by positivity, ?_⟩
  intro V _ _ P n hn N
  have hY0 : ∀ s t (w : Word d t), 0 ≤ same_charged_Y P (N + Fintype.card V + 1) s t w :=
    fun s t w => same_charged_Y_nonneg hd P _ s t w
  have hF0 : ∀ t (w : Word d t), 0 ≤ fcast (N + Fintype.card V + 1)
      (same_charged_Y P (N + Fintype.card V + 1)) t w :=
    fun t w => fcast_nonneg _ _ hY0 t w
  have hU : UnifRem P.bareLiveP (fcast (N + Fintype.card V + 1)
      (same_charged_Y P (N + Fintype.card V + 1))) 2 :=
    fcast_unifRem hd P.bareLiveP _ _ hY0 (by norm_num) (same_charged_Y_sum hd P _)
  refine ⟨fun w => 1 + cumSum P.bareLiveP (fcast (N + Fintype.card V + 1)
      (same_charged_Y P (N + Fintype.card V + 1))) N w,
    isCharge_of_unifRem P _ hF0 (by norm_num) hU N n, ?_⟩
  intro w t ht hlive a ha h _
  obtain ⟨hpar, hasg⟩ := ha
  have h1 := same_charged_prefix_le hd H_ear_traj P w t ht hlive a.1 a.2 hpar hasg
    (N + Fintype.card V + 1) (by omega) (by omega)
  have h2 := same_charged_cumSum_ge P.bareLiveP P.bareLive_closed _ hF0 N w t ht hlive
  have h3 := same_charged_fcast_le_one hd P (N + Fintype.card V + 1) t (wpre w t ht)
  have h4 : preVal (fcast (N + Fintype.card V + 1) (same_charged_Y P (N + Fintype.card V + 1)))
      w t = fcast (N + Fintype.card V + 1) (same_charged_Y P (N + Fintype.card V + 1)) t
        (wpre w t ht) := by
    unfold preVal; rw [dif_pos ht]
  rw [Finset.sum_range_succ, h4] at h1
  have hd4 : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
  show sameW _ _ d a.1 a.2 ≤ _
  calc _ ≤ _ := h1
    _ ≤ (d : ℝ) ^ 4 * (cumSum P.bareLiveP (fcast (N + Fintype.card V + 1)
          (same_charged_Y P (N + Fintype.card V + 1))) N w + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hd4
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- `same_charged` under the name requested by the round-1 task (identical type). -/
theorem same_charged_proof {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) : SameStmt d :=
  same_charged hd H_cond_path_mass H_ear_traj

end N
end SCForest
end CritFPTAS
