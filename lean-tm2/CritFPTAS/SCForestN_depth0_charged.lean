import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [DEPTH0] `depth0_charged` (obligation `scforest`)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean:244` (v2), theorem
`CritFPTAS.SCForest.depth0_charged (hd : 2 ≤ d) : Depth0Stmt d`. Proved here, plan convention
(report §11.2), as `CritFPTAS.SCForest.N.depth0_charged` with the two `may_assume` hypotheses
`H_cond_path_mass : RouteMassStmt d` (unused) and `H_ear_traj : EarTrajStmt d`, and restated as
`CritFPTAS.SCForest.depth0_charged_proof` with the one hypothesis it needs, `H_ear_traj`.

Source (forest.md §3: "These arguments include chords at depth zero"; §4: "remove the depth-zero
chords … using the short-lag … estimates").

## Proof

Fix a bare-live prefix `l = P_t = [v_t, …, v_0]` and a breadth-first forest `par` of `G[S]` from
`V(l)`. A depth-zero chord `e` of the full tree has an endpoint `y = v_b` on the spine
(`depth0_mem_of_depth_zero`). Two cases (`depth0_cover_ord`):

* **spine–spine** `e = v_a v_b`: as `e` is not a spine edge, `|a − b| ≥ 2`. With `j = max(a, b)`,
  `(P_j, v_{min(a,b)})` is a failing extension at lag `m = 0` (`P_j` itself, length `j + 1`), and
  `e = s(head, z)` (`depth0Dec1`).
* **spine–exterior** `e = x v_b`, `x ∉ V(l)`: `x` has depth `1`, so its parent is a pivot `v_k`,
  and `k ≠ b` because `e` is not a forest edge. With `j = max(b, k)`, `(x :: P_j, v_{min(b,k)})` is a
  failing extension at lag `m = 1` (length `j + 2`), and `e` is `s(x, z)` (`depth0Dec1`) or
  `s(x, v_j)` (`depth0Dec2`): multiplicity at most two.

So the depth-zero chords are covered by the two images of `T = ⋃_{j ≤ t} T_j`, where `T_j`
(`depth0T`) is the set of failing extensions from `P_j` at lag `0` or `1` (`depth0_card_le`:
`#depth0 ≤ 2 Σ_{j ≤ t} #T_j`). [EAR-TRAJ] (i) at `m = 0, 1` gives
`#T_j ≤ d·Pr(T = j+1 | 𝓕_j) + d²·Pr(T = j+2 | 𝓕_j)` (`depth0_T_card_le`). The departures `j < t`
are summed into `cumSum` (`depth0_cumSum_eq`), whose exponential moments are bounded by
`bare_lagT_unifRem` (norm `1`) and `isCharge_of_unifRem`; the current departure `j = t` costs at
most `d + d²` because the forecasts are probabilities (`depth0_lagT_le_one`). The charge is
`Z = (1 + Σ_j bareLagT 0) + (1 + Σ_j bareLagT 1)` (`isCharge_add`) and `C₂ = 2d²`.

Reuse: `SCGreen.bare_lagT_unifRem`, `SCForest.isCharge_of_unifRem`, `SCForest.isCharge_add`,
`SCGreen.bare_path_mass_spec`, `SCGreen.barePath_wpre`, `SCGreen.barePath_wpre_tail`,
`SCGreen.barePath_wpre_self`, `SCGreen.barePath_wpre_tail_live`,
`SCGreen.class_supermart_wpre_wpre`, `DirectedProblem.bareSurv_bounds`,
`DirectedProblem.bareSurv_dead`, `DeletionTree.am_avgL_mono`, `Walks.mem_liveSet`; the list helper
`depth0_live_suffix` is a copy of `N.cond_path_mass_live_suffix` (an open node's file, not
importable).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen DeletionTree

/-! ### Depth facts for breadth-first forests -/

section depthFacts

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- A rooted vertex of depth zero is a root. -/
theorem depth0_mem_of_depth_zero {y : V} (hy : Rooted H X y) (h0 : depth H X y = 0) : y ∈ X := by
  obtain ⟨i₀, hi₀, hr⟩ := hy
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk y i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  obtain ⟨i, hi, p, hp⟩ := Nat.sInf_mem hne
  have hp0 : p.length = 0 := by rw [hp]; exact h0
  rw [Walk.eq_of_length_eq_zero hp0]
  exact hi

/-- A neighbour of a root has depth at most one. -/
theorem depth0_depth_le_one {x y : V} (hxy : H.Adj x y) (hy : y ∈ X) : depth H X x ≤ 1 :=
  Nat.sInf_le ⟨y, hy, Walk.cons hxy Walk.nil, rfl⟩

/-- A neighbour of a rooted vertex is rooted. -/
theorem depth0_rooted_of_adj {x p : V} (hx : Rooted H X x) (hxp : H.Adj x p) : Rooted H X p := by
  obtain ⟨i, hi, r⟩ := hx
  exact ⟨i, hi, hxp.symm.reachable.trans r⟩

end depthFacts

/-! ### List helpers -/

section lists

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonempty suffix of a live list is live (copy of `N.cond_path_mass_live_suffix`). -/
theorem depth0_live_suffix {G : SimpleGraph V} [DecidableRel G.Adj] {a : V}
    {l σ : List V} (hσ : IsLive G a σ) (hs : l <:+ σ) (hl : l ≠ []) : IsLive G a l := by
  obtain ⟨q, rfl⟩ := hs
  refine ⟨?_, List.Nodup.sublist (List.sublist_append_right q l) hσ.2.1,
    hσ.2.2.right_of_append⟩
  have h1 := hσ.1
  rw [List.getLast?_append] at h1
  cases hx : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hx) hl
  | some x =>
    rw [hx, Option.some_or] at h1
    exact h1

/-- Two distinct members of a list sit at two indices `q < r`. -/
theorem depth0_two_idx {l : List V} {u₁ u₂ : V} (h₁ : u₁ ∈ l) (h₂ : u₂ ∈ l) (hne : u₁ ≠ u₂) :
    ∃ q r : ℕ, ∃ hq : q < r, ∃ hr : r < l.length,
      (l[q]'(hq.trans hr) = u₁ ∧ l[r] = u₂) ∨ (l[q]'(hq.trans hr) = u₂ ∧ l[r] = u₁) := by
  obtain ⟨i₁, hi₁, e₁⟩ := List.mem_iff_getElem.1 h₁
  obtain ⟨i₂, hi₂, e₂⟩ := List.mem_iff_getElem.1 h₂
  rcases lt_trichotomy i₁ i₂ with h | h | h
  · exact ⟨i₁, i₂, h, hi₂, Or.inl ⟨e₁, e₂⟩⟩
  · subst h
    exact absurd (e₁.symm.trans e₂) hne
  · exact ⟨i₂, i₁, h, hi₁, Or.inr ⟨e₂, e₁⟩⟩

/-- For `q < r < |l|`, the entry `l[r]` lies in `l.drop (q + 1)`. -/
theorem depth0_mem_drop {l : List V} {q r : ℕ} (hqr : q < r) (hr : r < l.length) :
    l[r] ∈ l.drop (q + 1) := by
  rw [List.mem_iff_getElem]
  refine ⟨r - (q + 1), by rw [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop]
  congr 1
  omega

end lists

/-! ### Failing extensions at lag `0` or `1`, and the two decodings -/

section ext

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The failing extensions `(σ, z)` from the prefix `P_j = l.drop (t - j)` of `l = P_t` at lag `0`
(`|σ| = j + 1`) or lag `1` (`|σ| = j + 2`): `σ` is live from `a`, extends `P_j`, and `z ∈ σ` is a
neighbour of the head of `σ` other than its predecessor (the hypotheses of `EarTrajStmt`). -/
noncomputable def depth0T (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (l : List V)
    (t j : ℕ) : Finset (List V × V) :=
  ((liveSet G a) ×ˢ (univ : Finset V)).filter (fun σz => l.drop (t - j) <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
    (∀ x, σz.1.head? = some x → G.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2 ∧
    (σz.1.length = j + 1 ∨ σz.1.length = j + 2))

theorem depth0_mem_T {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {l : List V} {t j : ℕ}
    {σ : List V} {z : V} :
    (σ, z) ∈ depth0T G a l t j ↔ σ ∈ liveSet G a ∧ l.drop (t - j) <:+ σ ∧ z ∈ σ ∧
      (∀ x, σ.head? = some x → G.Adj x z) ∧ σ.tail.head? ≠ some z ∧
      (σ.length = j + 1 ∨ σ.length = j + 2) := by
  unfold depth0T
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩

/-- The chord from the head of `σ` to `z`. -/
def depth0Dec1 : List V × V → Sym2 V
  | (x :: _, z) => s(x, z)
  | ([], z) => s(z, z)

/-- The chord from the head of `σ` to its second vertex. -/
def depth0Dec2 : List V × V → Sym2 V
  | (x :: y :: _, _) => s(x, y)
  | (_, z) => s(z, z)

end ext

/-! ### The cover of the depth-zero chords -/

section cover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Ordered cover.** A non-forest, non-spine edge `x y` with `y` on the spine and `x` rooted is
decoded from a failing extension at lag `0` (`x` on the spine) or lag `1` (`x` off the spine). -/
theorem depth0_cover_ord (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {l : List V} {t : ℕ}
    (hl : IsLive G a l) (hlen : l.length = t + 1) {par : V → Option V}
    (hpar : IsBFSForest G l.toFinset par) {x y : V} (hxy : G.Adj x y)
    (hRx : Rooted G l.toFinset x) (hF : ¬ IsForestEdge par s(x, y))
    (hsp : ¬ IsSpineEdge l s(x, y)) (hy : y ∈ l) :
    ∃ j ∈ range (t + 1), ∃ σz ∈ depth0T G a l t j,
      s(x, y) = depth0Dec1 σz ∨ s(x, y) = depth0Dec2 σz := by
  have hnd : l.Nodup := hl.2.1
  by_cases hx : x ∈ l
  · -- spine–spine: the failing extension `(P_j, v_i)` at lag `0`
    obtain ⟨q, r, hqr, hr, hqr'⟩ := depth0_two_idx hx hy (G.ne_of_adj hxy)
    have hq : q < l.length := hqr.trans hr
    have hdrop : l.drop q = l[q] :: l.drop (q + 1) := List.drop_eq_getElem_cons hq
    have hadj : G.Adj l[q] l[r] := by
      rcases hqr' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hxy
      · rw [e1, e2]; exact hxy.symm
    have hrmem := depth0_mem_drop hqr hr
    refine ⟨t - q, by rw [Finset.mem_range]; omega, (l.drop q, l[r]), ?_, Or.inl ?_⟩
    · rw [depth0_mem_T]
      refine ⟨?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
      · rw [mem_liveSet]
        exact depth0_live_suffix hl (List.drop_suffix q l)
          (by rw [hdrop]; exact List.cons_ne_nil _ _)
      · rw [show t - (t - q) = q by omega]
      · rw [hdrop]; exact List.mem_cons_of_mem _ hrmem
      · intro v hv
        rw [hdrop, List.head?_cons, Option.some.injEq] at hv
        rw [← hv]; exact hadj
      · rw [hdrop, List.tail_cons, List.head?_drop]
        intro h
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
        have h3 : q + 1 = r := hnd.getElem_inj_iff.1 h2
        apply hsp
        refine ⟨l[q], l[r], ?_, ?_⟩
        · rcases hqr' with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2]
          · rw [e1, e2, Sym2.eq_swap]
        · have hd2 : l.drop q = [l[q], l[r]] ++ l.drop (r + 1) := by
            rw [hdrop, List.drop_eq_getElem_cons h1]
            subst h3
            rfl
          exact (List.prefix_append _ _).isInfix.trans
            (by rw [← hd2]; exact (List.drop_suffix q l).isInfix)
      · rw [List.length_drop]; omega
    · rw [hdrop]
      show s(x, y) = s(l[q], l[r])
      rcases hqr' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, Sym2.eq_swap]
  · -- spine–exterior: the failing extension `(x :: P_j, v_{i'})` at lag `1`
    have hxX : x ∉ l.toFinset := by rwa [List.mem_toFinset]
    obtain ⟨p, hpx, hxp, hdp⟩ := (hpar x).1 ⟨hRx, hxX⟩
    have hd1 := depth0_depth_le_one G l.toFinset hxy (List.mem_toFinset.2 hy)
    have hp0 : depth G l.toFinset p = 0 := by omega
    have hpl : p ∈ l := List.mem_toFinset.1
      (depth0_mem_of_depth_zero G l.toFinset (depth0_rooted_of_adj G l.toFinset hRx hxp) hp0)
    have hpy : p ≠ y := by
      intro hpy'
      exact hF ⟨x, y, rfl, hpy' ▸ hpx⟩
    obtain ⟨q, r, hqr, hr, hqr'⟩ := depth0_two_idx hpl hy hpy
    have hq : q < l.length := hqr.trans hr
    have hdrop : l.drop q = l[q] :: l.drop (q + 1) := List.drop_eq_getElem_cons hq
    have hxq : G.Adj x l[q] := by
      rcases hqr' with ⟨e1, -⟩ | ⟨e1, -⟩
      · rw [e1]; exact hxp
      · rw [e1]; exact hxy
    have hxr : G.Adj x l[r] := by
      rcases hqr' with ⟨-, e2⟩ | ⟨-, e2⟩
      · rw [e2]; exact hxy
      · rw [e2]; exact hxp
    have hrmem := depth0_mem_drop hqr hr
    have hld : IsLive G a (l.drop q) := depth0_live_suffix hl (List.drop_suffix q l)
      (by rw [hdrop]; exact List.cons_ne_nil _ _)
    refine ⟨t - q, by rw [Finset.mem_range]; omega, (x :: l.drop q, l[r]), ?_, ?_⟩
    · rw [depth0_mem_T]
      refine ⟨?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩
      · rw [mem_liveSet]
        refine ⟨?_, ?_, ?_⟩
        · rw [hdrop, List.getLast?_cons_cons, ← hdrop]; exact hld.1
        · exact List.nodup_cons.2 ⟨fun hm => hx (List.mem_of_mem_drop hm), hld.2.1⟩
        · rw [hdrop, List.isChain_cons_cons, ← hdrop]; exact ⟨hxq, hld.2.2⟩
      · rw [show t - (t - q) = q by omega]; exact List.suffix_cons x _
      · rw [hdrop]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrmem)
      · intro v hv
        rw [List.head?_cons, Option.some.injEq] at hv
        rw [← hv]; exact hxr
      · rw [List.tail_cons, List.head?_drop, List.getElem?_eq_getElem hq, ne_eq,
          Option.some.injEq, hnd.getElem_inj_iff]
        omega
      · rw [List.length_cons, List.length_drop]; omega
    · rcases hqr' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        show s(x, y) = s(x, l[r])
        rw [e2]
      · right
        rw [hdrop]
        show s(x, y) = s(x, l[q])
        rw [e1]

/-- **Cover.** Every depth-zero chord of the full tree is decoded from a failing extension at lag `0`
or `1` from some prefix `P_j`, `j ≤ t`. -/
theorem depth0_cover (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {l : List V} {t : ℕ}
    (hl : IsLive G a l) (hlen : l.length = t + 1) {par : V → Option V}
    (hpar : IsBFSForest G l.toFinset par) (e : Sym2 V) :
    e ∈ fullChords G l par → edgeDepth G l.toFinset e = 0 →
    ∃ j ∈ range (t + 1), ∃ σz ∈ depth0T G a l t j, e = depth0Dec1 σz ∨ e = depth0Dec2 σz := by
  classical
  refine Sym2.ind (fun x y => ?_) e
  intro he h0
  have he' := he
  unfold fullChords chords at he'
  rw [Finset.mem_filter, Finset.mem_filter] at he'
  obtain ⟨⟨-, hE, hR, hF⟩, hsp⟩ := he'
  rw [SimpleGraph.mem_edgeSet] at hE
  have hRx := hR x (Sym2.mem_mk_left x y)
  have hRy := hR y (Sym2.mem_mk_right x y)
  have hmin : min (depth G l.toFinset x) (depth G l.toFinset y) = 0 := h0
  by_cases hy0 : depth G l.toFinset y = 0
  · exact depth0_cover_ord G hl hlen hpar hE hRx hF hsp
      (List.mem_toFinset.1 (depth0_mem_of_depth_zero G _ hRy hy0))
  · have hx0 : depth G l.toFinset x = 0 := by omega
    have hsw : s(x, y) = s(y, x) := Sym2.eq_swap
    rw [hsw] at hF hsp ⊢
    exact depth0_cover_ord G hl hlen hpar hE.symm hRy hF hsp
      (List.mem_toFinset.1 (depth0_mem_of_depth_zero G _ hRx hx0))

/-- **Counting.** A set of depth-zero chords has at most `2 Σ_{j ≤ t} #T_j` elements. -/
theorem depth0_card_le_of (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {l : List V} {t : ℕ}
    (hl : IsLive G a l) (hlen : l.length = t + 1) {par : V → Option V}
    (hpar : IsBFSForest G l.toFinset par) (D : Finset (Sym2 V))
    (hD : ∀ e ∈ D, e ∈ fullChords G l par ∧ edgeDepth G l.toFinset e = 0) :
    (D.card : ℝ) ≤ 2 * ∑ j ∈ range (t + 1), ((depth0T G a l t j).card : ℝ) := by
  set T := (range (t + 1)).biUnion (depth0T G a l t) with hT
  have hsub : D ⊆ T.image depth0Dec1 ∪ T.image depth0Dec2 := by
    intro e he
    obtain ⟨j, hj, σz, hσz, h⟩ := depth0_cover G hl hlen hpar e (hD e he).1 (hD e he).2
    have hT' : σz ∈ T := Finset.mem_biUnion.2 ⟨j, hj, hσz⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨σz, hT', h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨σz, hT', h.symm⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (T.image depth0Dec1) (T.image depth0Dec2)
  have h3 : (T.image depth0Dec1).card ≤ T.card := Finset.card_image_le
  have h4 : (T.image depth0Dec2).card ≤ T.card := Finset.card_image_le
  have h5 : T.card ≤ ∑ j ∈ range (t + 1), (depth0T G a l t j).card := Finset.card_biUnion_le
  have h6 : D.card ≤ 2 * ∑ j ∈ range (t + 1), (depth0T G a l t j).card := by omega
  have h7 : ((D.card : ℕ) : ℝ) ≤ ((2 * ∑ j ∈ range (t + 1), (depth0T G a l t j).card : ℕ) : ℝ) :=
    by exact_mod_cast h6
  push_cast at h7
  exact h7

/-- `depth0Count ≤ 2 Σ_{j ≤ t} #T_j`. -/
theorem depth0_card_le (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {l : List V} {t : ℕ}
    (hl : IsLive G a l) (hlen : l.length = t + 1) {par : V → Option V}
    (hpar : IsBFSForest G l.toFinset par) :
    depth0Count G l par ≤ 2 * ∑ j ∈ range (t + 1), ((depth0T G a l t j).card : ℝ) := by
  unfold depth0Count
  exact depth0_card_le_of G hl hlen hpar _ (fun e he => Finset.mem_filter.1 he)

end cover

/-! ### Bare-walk facts -/

section bare

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `S_{a+1} ≤ S_a`. -/
theorem depth0_surv_anti (hd : 2 ≤ d) :
    ∀ (a t : ℕ) (w : Word d t), P.bareSurv (a + 1) t w ≤ P.bareSurv a t w
  | 0, t, w => by
    by_cases hw : P.bareLiveP t w
    · have h1 : P.bareSurv 0 t w = 1 := by
        show P.bareInd t w = 1
        unfold DirectedProblem.bareInd
        rw [if_pos hw]
      rw [h1]
      exact (P.bareSurv_bounds hd 1 t w).2
    · rw [P.bareSurv_dead _ t w hw, P.bareSurv_dead _ t w hw]
  | a + 1, t, w => by
    show avgL (fun ℓ => P.bareSurv (a + 1) (t + 1) (ext w ℓ)) ≤
      avgL (fun ℓ => P.bareSurv a (t + 1) (ext w ℓ))
    exact am_avgL_mono (fun ℓ => depth0_surv_anti hd a (t + 1) (ext w ℓ))

theorem depth0_lagT_nonneg (hd : 2 ≤ d) (m : ℕ) : ∀ t (w : Word d t), 0 ≤ bareLagT P m t w :=
  fun t w => by
    have := depth0_surv_anti P hd m t w
    unfold bareLagT
    linarith

theorem depth0_lagT_le_one (hd : 2 ≤ d) (m t : ℕ) (w : Word d t) : bareLagT P m t w ≤ 1 := by
  have h1 := (P.bareSurv_bounds hd m t w).2
  have h2 := (P.bareSurv_bounds hd (m + 1) t w).1
  unfold bareLagT
  linarith

theorem depth0_lagT_dead (m t : ℕ) (w : Word d t) (hw : ¬ P.bareLiveP t w) :
    bareLagT P m t w = 0 := by
  unfold bareLagT
  rw [P.bareSurv_dead _ t w hw, P.bareSurv_dead _ t w hw, sub_zero]

/-- Prefixes of a bare-live word are bare-live. -/
theorem depth0_live_wpre :
    ∀ {N : ℕ} (w : Word d N), (P.bareRun w).isSome = true →
      ∀ (j : ℕ) (hj : j ≤ N), (P.bareRun (wpre w j hj)).isSome = true
  | 0, w, hw, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [barePath_wpre_self]
    exact hw
  | N + 1, w, hw, j, hj => by
    rcases Nat.lt_or_ge j (N + 1) with h | h
    · rw [barePath_wpre_tail w j hj (by omega)]
      exact depth0_live_wpre (Fin.tail w) (barePath_wpre_tail_live P w hw) j _
    · obtain rfl : j = N + 1 := by omega
      rw [barePath_wpre_self]
      exact hw

end bare

/-- `cumSum` of a charge vanishing off `live` is the sum of its values on the strict prefixes. -/
theorem depth0_cumSum_eq {d : ℕ} (live : LiveP d) (a : Fn d)
    (ha : ∀ t (w : Word d t), ¬ live t w → a t w = 0) :
    ∀ (N : ℕ) (w : Word d N), cumSum live a N w = ∑ s ∈ range N, preVal a w s
  | 0, w => by simp [cumSum]
  | N + 1, w => by
    rw [Finset.sum_range_succ]
    have ih := depth0_cumSum_eq live a ha N (Fin.tail w)
    have e1 : ∀ s ∈ range N, preVal a w s = preVal a (Fin.tail w) s := fun s hs => by
      have hs' : s ≤ N := le_of_lt (mem_range.1 hs)
      unfold preVal
      rw [dif_pos (show s ≤ N + 1 by omega), dif_pos hs', barePath_wpre_tail w s _ hs']
    have e2 : preVal a w N = a N (Fin.tail w) := by
      unfold preVal
      rw [dif_pos (show N ≤ N + 1 by omega), barePath_wpre_tail w N _ le_rfl, barePath_wpre_self]
    rw [Finset.sum_congr rfl e1, ← ih, e2]
    simp only [cumSum]
    split_ifs with h
    · rfl
    · rw [ha N _ h, add_zero]

/-! ### One departure: [EAR-TRAJ] at lags `0` and `1` -/

/-- **One departure.** From a bare-live history `u` at time `j` with bare path `P_j`, the failing
extensions at lags `0` and `1` number at most `d·Pr(T = j+1 | 𝓕_j) + d²·Pr(T = j+2 | 𝓕_j)`. -/
theorem depth0_T_card_le {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) {V : Type}
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) {l : List V} {t : ℕ}
    (hpath : barePath P u = l.drop (t - j)) :
    ((depth0T P.GS P.root l t j).card : ℝ) ≤
      d * bareLagT P 0 j u + (d : ℝ) ^ 2 * bareLagT P 1 j u := by
  set T := depth0T P.GS P.root l t j with hT
  have hR : ∀ σz ∈ T, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
      (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2 := by
    rintro ⟨σ, z⟩ h
    rw [hT, depth0_mem_T] at h
    rw [hpath]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  obtain ⟨hi, -⟩ := H_ear_traj P u hu T hR
  have e0 := hi 0
  have e1 := hi 1
  rw [Finset.sum_const, nsmul_eq_mul] at e0 e1
  have hsplit := Finset.card_filter_add_card_filter_not (s := T)
    (fun σz : List V × V => σz.1.length = j + 0 + 1)
  have hfilt : T.filter (fun σz : List V × V => ¬ σz.1.length = j + 0 + 1) =
      T.filter (fun σz : List V × V => σz.1.length = j + 1 + 1) := by
    refine Finset.filter_congr (fun σz hσz => ?_)
    obtain ⟨σ, z⟩ := σz
    rw [hT, depth0_mem_T] at hσz
    have hlen := hσz.2.2.2.2.2
    constructor
    · intro h; simp only at h ⊢; omega
    · intro h; simp only at h ⊢; omega
  rw [hfilt] at hsplit
  have hdpos : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  set c0 := (T.filter (fun σz : List V × V => σz.1.length = j + 0 + 1)).card
  set c1 := (T.filter (fun σz : List V × V => σz.1.length = j + 1 + 1)).card
  have k0 : (c0 : ℝ) ≤ d * bareLagT P 0 j u := by
    have h := mul_le_mul_of_nonneg_left e0 hdpos.le
    have : (d : ℝ) * ((c0 : ℝ) * ((d : ℝ)⁻¹) ^ (0 + 1)) = c0 := by
      rw [zero_add, pow_one]; field_simp
    linarith
  have k1 : (c1 : ℝ) ≤ (d : ℝ) ^ 2 * bareLagT P 1 j u := by
    have h := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2)
    have : (d : ℝ) ^ 2 * ((c1 : ℝ) * ((d : ℝ)⁻¹) ^ (1 + 1)) = c1 := by
      rw [show (1 : ℕ) + 1 = 2 from rfl, inv_pow]
      field_simp
    linarith
  have hc : (T.card : ℝ) = c0 + c1 := by
    rw [← hsplit]; push_cast; ring
  rw [hc]
  linarith

/-! ### The node -/

/-- **[DEPTH0] Depth-zero chords** from [EAR-TRAJ] alone. -/
theorem depth0_charged_of_ear {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) :
    Depth0Stmt d := by
  refine ⟨min (1 / (2 * 1)) (1 / (2 * 1)) / 2,
    max (1 + 1 / (2 * 1 * Real.log 2)) (1 + 1 / (2 * 1 * Real.log 2)), 2 * (d : ℝ) ^ 2,
    by norm_num, by positivity, ?_⟩
  intro V _ _ P n hn N
  have hZ0 := isCharge_of_unifRem P (bareLagT P 0) (depth0_lagT_nonneg P hd 0) one_pos
    (bare_lagT_unifRem P hd 0) N n
  have hZ1 := isCharge_of_unifRem P (bareLagT P 1) (depth0_lagT_nonneg P hd 1) one_pos
    (bare_lagT_unifRem P hd 1) N n
  refine ⟨_, isCharge_add (by norm_num) (by norm_num) hZ0 hZ1, ?_⟩
  intro w t ht hlive par hpar h _
  set cs0 := cumSum P.bareLiveP (bareLagT P 0) N w with hcs0
  set cs1 := cumSum P.bareLiveP (bareLagT P 1) N w with hcs1
  show depth0Count P.GS (barePath P (wpre w t ht)) par ≤
    2 * (d : ℝ) ^ 2 * 1 * ((1 + cs0) + (1 + cs1))
  have hlive' : (P.bareRun (wpre w t ht)).isSome = true := hlive
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hlive'
  obtain ⟨hL, hlen, -⟩ := bare_path_mass_spec P (wpre w t ht) bs hbs
  set l := barePath P (wpre w t ht) with hl
  have hcard := depth0_card_le P.GS hL hlen hpar
  -- one departure at a time
  have hj : ∀ j ∈ range (t + 1), ((depth0T P.GS P.root l t j).card : ℝ) ≤
      d * preVal (bareLagT P 0) w j + (d : ℝ) ^ 2 * preVal (bareLagT P 1) w j := by
    intro j hjr
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hjr)
    have hjN : j ≤ N := hjt.trans ht
    have hww := class_supermart_wpre_wpre w ht hjt
    have hu : (P.bareRun (wpre w j hjN)).isSome = true := by
      have := depth0_live_wpre P (wpre w t ht) hlive' j hjt
      rwa [hww] at this
    have hpath : barePath P (wpre w j hjN) = l.drop (t - j) := by
      have := barePath_wpre P (wpre w t ht) hlive' j hjt
      rwa [hww] at this
    unfold preVal
    rw [dif_pos hjN, dif_pos hjN]
    exact depth0_T_card_le hd H_ear_traj P (wpre w j hjN) hu hpath
  have hsum : ∑ j ∈ range (t + 1), ((depth0T P.GS P.root l t j).card : ℝ) ≤
      d * ∑ j ∈ range (t + 1), preVal (bareLagT P 0) w j +
        (d : ℝ) ^ 2 * ∑ j ∈ range (t + 1), preVal (bareLagT P 1) w j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hj
  -- the past departures are in `cumSum`, the current one is a probability
  have hpast : ∀ m : ℕ, ∑ j ∈ range (t + 1), preVal (bareLagT P m) w j ≤
      cumSum P.bareLiveP (bareLagT P m) N w + 1 := by
    intro m
    have hnn : ∀ s, 0 ≤ preVal (bareLagT P m) w s := fun s => by
      unfold preVal
      split_ifs
      · exact depth0_lagT_nonneg P hd m _ _
      · exact le_rfl
    rw [Finset.sum_range_succ,
      depth0_cumSum_eq P.bareLiveP (bareLagT P m) (depth0_lagT_dead P m) N w]
    have hsub : ∑ j ∈ range t, preVal (bareLagT P m) w j ≤
        ∑ j ∈ range N, preVal (bareLagT P m) w j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht)
        (fun s _ _ => hnn s)
    have hcur : preVal (bareLagT P m) w t ≤ 1 := by
      unfold preVal
      rw [dif_pos ht]
      exact depth0_lagT_le_one P hd m t _
    linarith
  have hp0 := hpast 0
  have hp1 := hpast 1
  have hcs0' : 0 ≤ cs0 := by linarith [hZ0.1 w]
  have hcs1' : 0 ≤ cs1 := by linarith [hZ1.1 w]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have k0 : (d : ℝ) * ∑ j ∈ range (t + 1), preVal (bareLagT P 0) w j ≤ (d : ℝ) ^ 2 * (cs0 + 1) :=
    (mul_le_mul_of_nonneg_left hp0 (by linarith)).trans
      (mul_le_mul_of_nonneg_right hdd (by linarith))
  have k1 : (d : ℝ) ^ 2 * ∑ j ∈ range (t + 1), preVal (bareLagT P 1) w j ≤
      (d : ℝ) ^ 2 * (cs1 + 1) := mul_le_mul_of_nonneg_left hp1 (by positivity)
  nlinarith

/-- **[DEPTH0] `depth0_charged`** (frozen `SCForestNodes.lean:244`, v2; plan signature, report
§11.2): the number of depth-zero chords of a full tree is charged. The hypothesis
`H_cond_path_mass` of the plan is not used. -/
theorem depth0_charged {d : ℕ} (hd : 2 ≤ d) (H_cond_path_mass : RouteMassStmt d)
    (H_ear_traj : EarTrajStmt d) : Depth0Stmt d :=
  depth0_charged_of_ear hd H_ear_traj

end N

/-- **[DEPTH0] Depth-zero chords** (forest.md §3: "These arguments include chords at depth zero";
§4: "remove the depth-zero chords … using the short-lag … estimates"). The frozen statement
`depth0_charged (hd : 2 ≤ d) : Depth0Stmt d` (`SCForestNodes.lean:244`, v2) from the frozen
[EAR-TRAJ] statement `EarTrajStmt d` (`may_assume`), the only one it needs. -/
theorem depth0_charged_proof {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) : Depth0Stmt d :=
  N.depth0_charged_of_ear hd H_ear_traj

end SCForest
end CritFPTAS
