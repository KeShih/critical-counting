import CritFPTAS.SCClkSibMajDefs

/-!
# SIB-MAJ `presc_bulk`, part TREE: the level structure of a `BallTree` (sorry-free helper)

In a graph `H` whose ball of radius `D` about `x` is a tree (`SM.BallTree H x D`), with
`δ = H.edist x`: every vertex at level `j+1 ≤ D` has a neighbour at level `j` (`pb_par_ex`), and
only one (`pb_par_uniq`); no edge joins two vertices of the same level `≤ D` (`pb_no_level`); a vertex
at level `j < D` of degree `d+1` has exactly `d+1` (`j = 0`) or `d` (`j ≥ 1`) neighbours at level
`j+1` (`pb_card_children`). Used to build the ball isomorphism of SIBMAJ-design.md §4 PRESC-BULK
("compare with an arbitrary bulk instance").

Reused: Mathlib `SimpleGraph.Walk.IsPath.exists_isCycle_sublist_of_ne`, `Walk.bypass`,
`Walk.length_takeUntil_lt_length`, `SimpleGraph.exists_walk_of_edist_eq_coe`,
`SimpleGraph.edist_triangle`; the proof pattern of `ballTree_path_unique`
(`SCClkSibMajN_presc_urow.lean:183`, private there).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS.SCClkSib.SM.PB

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {x : V}

theorem pb_adj_le {u v : V} (h : H.Adj u v) : H.edist x v ≤ H.edist x u + 1 := by
  calc H.edist x v ≤ H.edist x u + H.edist u v := SimpleGraph.edist_triangle
    _ = H.edist x u + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.2 h]

theorem pb_supp_le {v w : V} (P : H.Walk x v) (hw : w ∈ P.support) :
    H.edist x w ≤ (P.length : ℕ∞) :=
  (H.edist_le (P.takeUntil w hw)).trans (by exact_mod_cast P.length_takeUntil_le_length hw)

theorem pb_supp_lt {v w : V} (P : H.Walk x v) (hw : w ∈ P.support) (hne : w ≠ v) :
    H.edist x w < (P.length : ℕ∞) :=
  lt_of_le_of_lt (H.edist_le (P.takeUntil w hw))
    (by exact_mod_cast Walk.length_takeUntil_lt_length hw hne)

theorem pb_geo {v : V} {j : ℕ} (h : H.edist x v = j) :
    ∃ P : H.Walk x v, P.IsPath ∧ P.length = j := by
  classical
  obtain ⟨P, hP⟩ := exists_walk_of_edist_eq_coe h
  refine ⟨P.bypass, P.bypass_isPath, le_antisymm (hP ▸ P.length_bypass_le_length) ?_⟩
  have := H.edist_le P.bypass
  rw [h] at this; exact_mod_cast this

/-- Two paths from the centre whose vertices stay in the ball coincide. -/
theorem pb_uniq {D : ℕ} (hbt : BallTree H x D) {v : V} {P Q : H.Walk x v} (hP : P.IsPath)
    (hQ : Q.IsPath) (hPs : ∀ w ∈ P.support, H.edist x w ≤ D)
    (hQs : ∀ w ∈ Q.support, H.edist x w ≤ D) : P = Q := by
  by_contra hne
  obtain ⟨u, _, _, c, hc, hsub⟩ := hP.exists_isCycle_sublist_of_ne hQ hne
  obtain ⟨w, hw, hdist⟩ := hbt u c hc
  have hmem := hsub.subset hw
  rw [List.mem_append] at hmem
  rcases hmem with h | h
  · exact not_lt_of_ge (hPs w h) hdist
  · exact not_lt_of_ge (hQs w (List.mem_reverse.1 (List.mem_of_mem_tail h))) hdist

/-- Extend a geodesic by one edge to a vertex one level further out. -/
theorem pb_ext {p v : V} {j : ℕ} (P : H.Walk x p) (hP : P.IsPath) (hPl : P.length = j)
    (hpv : H.Adj p v) (hv : H.edist x v = (j + 1 : ℕ)) :
    ((Walk.cons hpv.symm P.reverse).reverse).IsPath ∧
      ∀ w ∈ ((Walk.cons hpv.symm P.reverse).reverse).support, H.edist x w ≤ (j + 1 : ℕ) := by
  have hvP : v ∉ P.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    intro hm
    have := pb_supp_le P hm
    rw [hv, hPl] at this
    exact absurd (ENat.natCast_le_natCast.1 this) (by omega)
  refine ⟨(hP.reverse.cons hvP).reverse, fun w hw => ?_⟩
  rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hw
  rcases hw with rfl | hw
  · rw [hv]
  · rw [Walk.support_reverse, List.mem_reverse] at hw
    refine (pb_supp_le P hw).trans ?_
    rw [hPl]; exact_mod_cast (by omega : j ≤ j + 1)

theorem pb_par_ex {v : V} {j : ℕ} (h : H.edist x v = (j + 1 : ℕ)) :
    ∃ p, H.Adj p v ∧ H.edist x p = j := by
  obtain ⟨P, -, hPl⟩ := pb_geo h
  cases hR : P.reverse with
  | nil =>
    have := congrArg Walk.length hR
    rw [Walk.length_reverse, hPl] at this; simp at this
  | cons hadj q =>
    rename_i p
    have hql : q.length = j := by
      have := congrArg Walk.length hR
      rw [Walk.length_reverse, hPl, Walk.length_cons] at this; omega
    refine ⟨p, hadj.symm, le_antisymm ?_ ?_⟩
    · have := H.edist_le q.reverse
      rwa [Walk.length_reverse, hql] at this
    · have h2 := pb_adj_le (x := x) hadj.symm
      rw [h] at h2
      induction hE : H.edist x p using ENat.recTopCoe with
      | top => exact le_top
      | coe t =>
        rw [hE] at h2
        have : j + 1 ≤ t + 1 := by exact_mod_cast h2
        exact_mod_cast (by omega : j ≤ t)

theorem pb_par_uniq {D : ℕ} (hbt : BallTree H x D) {v p p' : V} {j : ℕ} (hjD : j + 1 ≤ D)
    (hv : H.edist x v = (j + 1 : ℕ)) (hp : H.Adj p v) (hp' : H.Adj p' v)
    (hpj : H.edist x p = j) (hpj' : H.edist x p' = j) : p = p' := by
  obtain ⟨P, hP, hPl⟩ := pb_geo hpj
  obtain ⟨P', hP', hPl'⟩ := pb_geo hpj'
  obtain ⟨h1, h1s⟩ := pb_ext P hP hPl hp hv
  obtain ⟨h2, h2s⟩ := pb_ext P' hP' hPl' hp' hv
  have hD : ((j + 1 : ℕ) : ℕ∞) ≤ D := by exact_mod_cast hjD
  have heq := pb_uniq hbt h1 h2 (fun w hw => (h1s w hw).trans hD) (fun w hw => (h2s w hw).trans hD)
  have := congrArg (fun W => W.reverse.getVert 1) heq
  simpa [Walk.reverse_reverse, Walk.getVert_cons_succ] using this

theorem pb_no_level {D : ℕ} (hbt : BallTree H x D) {u v : V} {j : ℕ} (hjD : j ≤ D)
    (huv : H.Adj u v) (hu : H.edist x u = j) (hv : H.edist x v = j) : False := by
  cases j with
  | zero =>
    have h1 : x = u := (SimpleGraph.edist_eq_zero_iff).1 (by exact_mod_cast hu)
    have h2 : x = v := (SimpleGraph.edist_eq_zero_iff).1 (by exact_mod_cast hv)
    subst h1; subst h2; exact H.loopless.irrefl _ huv
  | succ i =>
    obtain ⟨P, hP, hPl⟩ := pb_geo hu
    obtain ⟨Q, hQ, hQl⟩ := pb_geo hv
    have hne : v ≠ u := (H.ne_of_adj huv).symm
    have hvP : v ∉ P.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      intro hm
      have := pb_supp_lt P hm hne
      rw [hv, hPl] at this
      exact lt_irrefl _ this
    have hW : ((Walk.cons huv.symm P.reverse).reverse).IsPath := (hP.reverse.cons hvP).reverse
    have hD : ((i + 1 : ℕ) : ℕ∞) ≤ D := by exact_mod_cast hjD
    have hWs : ∀ w ∈ ((Walk.cons huv.symm P.reverse).reverse).support, H.edist x w ≤ D := by
      intro w hw
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [hv]; exact hD
      · rw [Walk.support_reverse, List.mem_reverse] at hw
        exact (pb_supp_le P hw).trans (by rw [hPl]; exact hD)
    have heq := pb_uniq hbt hW hQ hWs (fun w hw => (pb_supp_le Q hw).trans (by rw [hQl]; exact hD))
    have := congrArg Walk.length heq
    rw [Walk.length_reverse, Walk.length_cons, Walk.length_reverse, hPl, hQl] at this
    omega

/-- Neighbours of a level-`j` vertex lie at levels `j-1, j, j+1`. -/
theorem pb_nbr_level {u v : V} {j : ℕ} (huv : H.Adj u v) (hu : H.edist x u = j) :
    ∃ t : ℕ, H.edist x v = t ∧ t ≤ j + 1 ∧ j ≤ t + 1 := by
  have h1 := pb_adj_le (x := x) huv
  have h2 := pb_adj_le (x := x) huv.symm
  rw [hu] at h1 h2
  induction hE : H.edist x v using ENat.recTopCoe with
  | top => rw [hE] at h1; exact absurd h1 (by simp)
  | coe t =>
    rw [hE] at h1 h2
    exact ⟨t, rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩

open Classical in
/-- The children of `y` (neighbours one level further out). -/
def pbCh (H : SimpleGraph V) (x : V) (j : ℕ) (y : V) : Finset V :=
  univ.filter (fun v => H.Adj y v ∧ H.edist x v = (j + 1 : ℕ))

theorem pb_card_children [DecidableRel H.Adj] {D d : ℕ} (hbt : BallTree H x D) {y : V} {j : ℕ} (hjD : j + 1 ≤ D)
    (hy : H.edist x y = j) (hdeg : H.degree y = d + 1) :
    (pbCh H x j y).card = if j = 0 then d + 1 else d := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := H.neighborFinset y)
    (fun v => H.edist x v = (j + 1 : ℕ))
  rw [H.card_neighborFinset_eq_degree, hdeg] at hsplit
  have hch : (H.neighborFinset y).filter (fun v => H.edist x v = (j + 1 : ℕ)) = pbCh H x j y := by
    ext v; simp [pbCh, SimpleGraph.mem_neighborFinset]
  rw [hch] at hsplit
  cases j with
  | zero =>
    have h0 : (H.neighborFinset y).filter (fun v => ¬ H.edist x v = ((0 + 1 : ℕ) : ℕ∞)) = ∅ := by
      ext v
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, notMem_empty, iff_false, not_and,
        not_not]
      intro hv
      obtain ⟨t, ht, ht1, -⟩ := pb_nbr_level hv hy
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · exact (pb_no_level hbt (by omega) hv hy ht).elim
      · exact ht
    rw [h0, card_empty] at hsplit
    simp; omega
  | succ i =>
    obtain ⟨p, hp, hpi⟩ := pb_par_ex hy
    have h1 : (H.neighborFinset y).filter (fun v => ¬ H.edist x v = ((i + 1 + 1 : ℕ) : ℕ∞)) =
        {p} := by
      ext v
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hv, hne⟩
        obtain ⟨t, ht, ht1, ht2⟩ := pb_nbr_level hv hy
        rcases (by omega : t = i ∨ t = i + 1 ∨ t = i + 2) with rfl | rfl | rfl
        · exact pb_par_uniq hbt (by omega) hy hv.symm hp ht hpi
        · exact (pb_no_level hbt (by omega) hv hy ht).elim
        · exact (hne ht).elim
      · rintro rfl
        refine ⟨hp.symm, fun h => ?_⟩
        rw [hpi] at h
        have := ENat.natCast_inj.1 h
        omega
    rw [h1, card_singleton] at hsplit
    simp; omega

end CritFPTAS.SCClkSib.SM.PB
