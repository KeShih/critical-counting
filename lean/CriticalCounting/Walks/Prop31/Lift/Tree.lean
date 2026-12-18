import CriticalCounting.Walks.Prop31.Lift.Inst

/-!
# Walks Prop 3.1, lane L6: prefix-tree counts (blueprint B2 S6.9)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 497 and 495):

> Use the tree of internally legal prefixes. [...] The squared perturbations summed over prefixes
> with weights `P(p)` cost at most `C α² b(s̄)`.

Blueprint B2 S6.9 (ROUTINE): for a directed start `st` at `x` and `z ∈ V`,
`Σ_{p ∈ Tree(st), v_p = z} P(p) ≤ G(x, z)` (`G` = path matrix of the current graph `G[S_*]`).
*Proof*: the vertex sequence of a live prefix is a vertex-simple path in `G[S_*]` (L5's
`simpleAlive_of_live`, L3's `nomW_spec`); with `PortInj`, distinct words give distinct paths
(L3's `nomW_inj`); each contributes `d^{-t}` to `G_t(x, z)`.

## Main statements

* `card_end_le`: `#{w ∈ Word d t : v_w = z} ≤ #{simple paths of length t from x to z in G[S_*]}`.
* **`tree_count`**: `Σ_{p ∈ prefTree P st} [v_p = z] μ(p) ≤ green (onSet G S_*) d x z`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The vertex sequence of a live prefix, as an element of the nominal chain. -/
lemma live_chain {Sst : Finset V} {st : HState V d} {u : V} (hst : DirStart P Sst st u) {t : ℕ}
    {w : Word d t} {z : V} (hz : (P.runF st t w).map HState.x = some z) :
    ∃ s, Geom.nomW P st.x st.inc u t w = some s ∧ s.1.1 = z ∧
      Geom.SimpleAlive P st.x st.inc u (insert u st.S) t w := by
  obtain ⟨⟨hx, hpred⟩, hq, -⟩ := hst
  have huS : u ∉ st.S := hpred u hq
  have hsome' : (P.runF st t w).isSome := by
    rcases h : P.runF st t w with _ | s'
    · rw [h] at hz; cases hz
    · rfl
  have hsome : (P.runF ⟨st.S, st.x, st.inc⟩ t w).isSome := hsome'
  have hL := (runF_isSome_iff P st.S st.x st.inc w).1 hsome
  have hrun := runF_of_live P hL
  have hz' : (P.runF ⟨st.S, st.x, st.inc⟩ t w).map HState.x = some z := hz
  rw [hrun, Option.map_map] at hz'
  obtain ⟨y, hy, hyz⟩ := Option.map_eq_some_iff.mp hz'
  obtain ⟨l, hnom, -⟩ := nomW_drt P st.x st.inc u hq t w y hy
  exact ⟨(y, l), hnom, hyz, (simpleAlive_of_live P hq hx huS hL).1⟩

/-- **Live prefixes ending at `z` inject into simple paths from `x` to `z` in `G[S_*]`.** -/
theorem card_end_le (hinj : PortInj P) {Sst : Finset V} {st : HState V d} {u : V}
    (hst : DirStart P Sst st u) (z : V) (t : ℕ) :
    (univ.filter fun w : Word d t => (P.runF st t w).map HState.x = some z).card
      ≤ ((spaths (Geom.onSet G Sst) t st.x).filter (fun l => l.head? = some z)).card := by
  have hx := hst.1.1
  have hq := hst.2.1
  have hSsub : st.S ⊆ Sst := by rw [hst.2.2]; exact erase_subset u Sst
  -- the shape of the chain of a live prefix ending at `z`
  have shape : ∀ w : Word d t, (P.runF st t w).map HState.x = some z →
      ∃ a : List V, Geom.nomPath P st.x st.inc u t w = a ++ [st.x, u] ∧ a.length = t ∧
        (a ++ [st.x]).Nodup ∧ (a ++ [st.x, u]).IsChain G.Adj ∧ (∀ v ∈ a, v ∈ st.S) ∧
        (a ++ [st.x]).head? = some z := by
    intro w hw
    obtain ⟨s, hnom, hsz, hSA⟩ := live_chain P hst hw
    have hpath : Geom.nomPath P st.x st.inc u t w = s.2 := by simp [Geom.nomPath, hnom]
    obtain ⟨hlen, hsuf, hc, hhead⟩ := Geom.nomW_spec hq t w s hnom
    obtain ⟨a, ha⟩ := hsuf
    have hal : a.length = t := by rw [← ha] at hlen; simp at hlen; omega
    have hnd : s.2.Nodup := hpath ▸ hSA.2.1
    have htake : ∀ v ∈ s.2.take t, v ∈ insert u st.S := hpath ▸ hSA.2.2
    rw [← ha] at hnd htake hc hhead
    refine ⟨a, by rw [hpath, ← ha], hal, ?_, hc, ?_, ?_⟩
    · exact hnd.sublist (by simp)
    · intro v hv
      have h1 := htake v (by rw [List.take_left' hal]; exact hv)
      rcases mem_insert.mp h1 with rfl | h2
      · exfalso
        have := List.nodup_append.mp hnd
        exact this.2.2 v hv v (by simp) rfl
      · exact h2
    · cases a with
      | nil => simp at hhead ⊢; rw [← hsz, hhead]
      | cons b a' => simp at hhead ⊢; rw [← hsz, hhead]
  refine card_le_card_of_injOn (fun w => (Geom.nomPath P st.x st.inc u t w).dropLast)
    (fun w hw => ?_) (fun w hw w' hw' he => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
    obtain ⟨a, hpath, hal, hnd, hc, hS, hhead⟩ := shape w hw
    simp only [coe_filter, Set.mem_ofPred_eq]
    rw [hpath, show a ++ [st.x, u] = (a ++ [st.x]) ++ [u] by simp, List.dropLast_concat]
    refine ⟨?_, hhead⟩
    rw [mem_spaths]
    refine ⟨by simp [hal], List.suffix_append _ _, hnd, ?_⟩
    have hc' : (a ++ [st.x]).IsChain G.Adj := by
      have := hc.dropLast
      rwa [show a ++ [st.x, u] = (a ++ [st.x]) ++ [u] by simp, List.dropLast_concat] at this
    refine hc'.imp_of_mem_imp fun v v' hv hv' hvv' => ⟨hvv', ?_, ?_⟩
    · rcases List.mem_append.mp hv with h | h
      · exact hSsub (hS v h)
      · rw [List.mem_singleton.mp h]; exact hSsub hx
    · rcases List.mem_append.mp hv' with h | h
      · exact hSsub (hS v' h)
      · rw [List.mem_singleton.mp h]; exact hSsub hx
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
    obtain ⟨s, hnom, -, -⟩ := live_chain P hst hw
    obtain ⟨s', hnom', -, -⟩ := live_chain P hst hw'
    obtain ⟨a, hpath, -⟩ := shape w hw
    obtain ⟨a', hpath', -⟩ := shape w' hw'
    have e1 : Geom.nomPath P st.x st.inc u t w = s.2 := by simp [Geom.nomPath, hnom]
    have e2 : Geom.nomPath P st.x st.inc u t w' = s'.2 := by simp [Geom.nomPath, hnom']
    have he' : Geom.nomPath P st.x st.inc u t w = Geom.nomPath P st.x st.inc u t w' := by
      simp only at he
      rw [hpath, hpath', show a ++ [st.x, u] = (a ++ [st.x]) ++ [u] by simp,
        show a' ++ [st.x, u] = (a' ++ [st.x]) ++ [u] by simp, List.dropLast_concat,
        List.dropLast_concat] at he
      rw [hpath, hpath', show a ++ [st.x, u] = (a ++ [st.x]) ++ [u] by simp,
        show a' ++ [st.x, u] = (a' ++ [st.x]) ++ [u] by simp, he]
    exact (Geom.nomW_inj hinj t w w' s s' hnom hnom' (e1.symm.trans (he'.trans e2))).1

/-- **B2 S6.9**: `Σ_{p ∈ Tree(st), v_p = z} P(p) ≤ G(x, z)` in the current graph `G[S_*]`. -/
theorem tree_count (hinj : PortInj P) {Sst : Finset V} {st : HState V d} {u : V}
    (hst : DirStart P Sst st u) (z : V) :
    ∑ p ∈ prefTree P st, (if (P.runF st p.1 p.2).map HState.x = some z
        then Hist.mu P st p.1 p.2 else 0) ≤ green (Geom.onSet G Sst) d st.x z := by
  rw [prefTree, sum_sigma]
  have hJ : ∀ t, ∑ w ∈ univ.filter (fun w : Word d t => (P.runF st t w).isSome),
      (if (P.runF st t w).map HState.x = some z then Hist.mu P st t w else 0)
      ≤ greenJ (Geom.onSet G Sst) d t st.x z := by
    intro t
    have e1 : ∑ w ∈ univ.filter (fun w : Word d t => (P.runF st t w).isSome),
        (if (P.runF st t w).map HState.x = some z then Hist.mu P st t w else 0)
        = ((univ.filter fun w : Word d t => (P.runF st t w).map HState.x = some z).card : ℝ)
          * ((d : ℝ) ^ t)⁻¹ := by
      rw [← sum_filter, filter_filter, card_eq_sum_ones, Nat.cast_sum, sum_mul]
      refine sum_congr ?_ fun w hw => ?_
      · ext w; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩
          rcases h' : P.runF st t w with _ | s'
          · rw [h'] at h; cases h
          · rfl
      · simp only [mem_filter, mem_univ, true_and] at hw
        have hs : (P.runF st t w).isSome := by
          rcases h' : P.runF st t w with _ | s'
          · rw [h'] at hw; cases hw
          · rfl
        rw [Hist.mu, if_pos hs, inv_pow]; simp
    have e2 : greenJ (Geom.onSet G Sst) d t st.x z
        = (((spaths (Geom.onSet G Sst) t st.x).filter (fun l => l.head? = some z)).card : ℝ)
          * ((d : ℝ) ^ t)⁻¹ := by
      rw [greenJ, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_end_le P hinj hst z t)
      (by positivity)
  have hcard : st.S.card ≤ Fintype.card V := card_le_univ _
  calc ∑ t ∈ range (st.S.card + 1), ∑ w ∈ univ.filter (fun w : Word d t => (P.runF st t w).isSome),
        (if (P.runF st t w).map HState.x = some z then Hist.mu P st t w else 0)
      ≤ ∑ t ∈ range (st.S.card + 1), greenJ (Geom.onSet G Sst) d t st.x z :=
        sum_le_sum fun t _ => hJ t
    _ ≤ ∑ t ∈ range (Fintype.card V + 1), greenJ (Geom.onSet G Sst) d t st.x z :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun t _ _ => greenJ_nonneg _ _ _
    _ = green (Geom.onSet G Sst) d st.x z := by
        rw [sum_range_succ, greenJ_eq_zero_of_card_le le_rfl, add_zero, green]

end CriticalCounting.Walks.Prop31.Lift
