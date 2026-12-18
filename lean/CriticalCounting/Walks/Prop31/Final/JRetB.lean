import CriticalCounting.Walks.Prop31.Final.JRetA

/-!
# Walks Prop 3.1, lane L18-J: the domination of the return integrand (I7(b), B4.3.5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.3, (eq:twohazards)):

> `q_p(y) ≤ Σ_{h<|Q|} d^{-h} r(ω.drop h)` [...] Both bounds in (eq:twohazards) are independent of
> the split at `v`. They can thus multiply the entire sum in (eq:sharing).

## Main statements
* **`dom_retM`**: for an outer prefix `p` with no stop up to `s` (`goodP`), a live continuation
  word `γ` and every residual path `π : v_p → y_s` (residual `S_p ∖ (D ∪ D_{<t} ∪ C_{<s})`), the
  return marker `r_s(γ) + q_p(y_s)` (L17 `retM`) is at most `phiR(g_γ, p·π)`; the joined word
  `g_γ^{tail,rev} ++ p·π` is simple because the continuation sites before `s` are erased by the
  continuation (hence not on `π`) and alive for `p` (hence not pivots of `p`); L14 `twohaz_free` and
  `pivs_eq` bound `q_p`.
* `Fret_nonneg_Wd`: `Fret(g_γ, ω) ≥ 0` on `Wd(x, y_s)` for every `γ` (also dead ones).
* `sum_phiR_le`: `Σ_{ω : x → y} d^{-|ω|} phiR(g, ω) ≤ Σ_{ω ∈ Wd} d^{-|ω|} Fret(g, ω)` for simple `g`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk
  CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {ρ : Anova.PW (fun j => Word d (ℓ j))} {c0 : Ctx V d (Supp ρ)}

/-- **The domination of the return marker by the joined-word weight.** -/
theorem dom_retM (hd : 2 ≤ d) {u₀ : V} (hdir : DirStart P Sst c0.st u₀) (W : ℕ) {j : Fin m}
    {χ : Word d (ℓ j)} {t : ℕ} (ht : t ∈ Tt P Sst σ ρ c0.D j χ) {s : ℕ} {γ : Word d s}
    {β' : Dart V d} (hβ : wDart P (σ j) χ t = some β') {s₁ : HState V d}
    (h₁ : P.runF (cstF P Sst σ c0.D j χ t) s γ = some s₁) {p : Pref d}
    (hp : p ∈ prefTree P c0.st) (hg : goodP P σ ρ c0 p j χ t s γ) {π : List V}
    (hπ : π ∈ Join.pathsIn G (Join.resSet P c0.st
      (c0.D ∪ emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ s) p) (Join.vx P c0.st p)
      (endV P (cstF P Sst σ c0.D j χ t) s γ)) :
    retM P Sst σ ρ c0 W p j χ t s γ ≤ phiR (H := Geom.onSet G Sst) (d := d) W
      (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) (Join.joinW P c0.st p π) := by
  have hd1 : 1 ≤ d := by omega
  have hdegH := Geom.onSet_degree (degree_le_of_portNumbering P) Sst
  set D₀ := c0.D ∪ emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ s with hD₀
  set y := endV P (cstF P Sst σ c0.D j χ t) s γ with hydef
  have hroot := (rootOK_of_mem_Tt P Sst σ ρ c0.D ht).1
  obtain ⟨hq, hqR⟩ := qf_spec P hroot
  have hcs : cst P Sst c0.D (σ j) χ t = ⟨(Sst \ c0.D) \ emit P (σ j) χ t, β'.1, β'.2⟩ :=
    cst_of_wDart P hβ
  have hq' : P.nbr β'.1 β'.2 = some (qfF P Sst σ c0.D j χ t) := by
    have h := hq; rw [hcs] at h; exact h
  have hqR' : qfF P Sst σ c0.D j χ t ∉ (Sst \ c0.D) \ emit P (σ j) χ t := by
    have h := hqR; rw [hcs] at h; exact h
  have ha : β'.1 ∈ (Sst \ c0.D) \ emit P (σ j) χ t := by
    have h := hroot.1; simp only [cstF] at h; rw [hcs] at h; exact h
  have hRS : (Sst \ c0.D) \ emit P (σ j) χ t ⊆ Sst :=
    fun z hz => (mem_sdiff.1 (mem_sdiff.1 hz).1).1
  have h₁' : P.runF ⟨(Sst \ c0.D) \ emit P (σ j) χ t, β'.1, β'.2⟩ s γ = some s₁ := by
    rw [← hcs]; exact h₁
  obtain ⟨e, hn, hl, hnd, hch, heS, hhead, -⟩ := live_data P ha hq' hqR' h₁'
  -- the continuation state
  have hgdef : gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ =
      eOf P β'.1 (qfF P Sst σ c0.D j χ t) β'.2 s γ ++ [β'.1] := by
    show eOf P (cst P Sst c0.D (σ j) χ t).x (qfF P Sst σ c0.D j χ t)
      (cst P Sst c0.D (σ j) χ t).inc s γ ++ [(cst P Sst c0.D (σ j) χ t).x] = _
    rw [hcs]
  have hgsp : eOf P β'.1 (qfF P Sst σ c0.D j χ t) β'.2 s γ ++ [β'.1] ∈
      spaths (Geom.onSet G Sst) s β'.1 := by
    rw [eOf_eq P hn hl]; exact probe_mem_spaths hRS ha hl hnd hch heS
  have hgSP := (mem_spaths_iff_SP.1 hgsp).1
  have hy : y = s₁.x := by
    show endV P (cst P Sst c0.D (σ j) χ t) s γ = s₁.x
    rw [hcs]
    simp only [endV, h₁', Option.map_some, Option.getD_some]
  -- the joined word
  have hl' := live_of_mem_prefTree P hp
  have hpt : p ∈ Join.tree P c0.st := by rw [← Concrete8.prefTree_eq_tree P hdir.1]; exact hp
  obtain ⟨hωp, -⟩ := Join.join_mem hpt hπ
  obtain ⟨hωSP, -, hωhead, -⟩ := Join.mem_pathsIn.1 hωp
  obtain ⟨-, hπlast, -, hπW⟩ := Join.mem_pathsIn.1 hπ
  obtain ⟨hωne, hωnd, hωch⟩ := mem_SP.1 hωSP
  have hstS : c0.st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  have hxS : c0.st.x ∈ Sst := hstS hdir.1.1
  have hωS : ∀ v ∈ Join.joinW P c0.st p π, v ∈ Sst := by
    intro v hv
    rw [Join.joinW, List.mem_append] at hv
    rcases hv with hv | hv
    · have := (mem_sdiff.1 (hπW v hv)).1
      exact hstS (Join.stOf_sub hl' this)
    · have := Concrete8.vlist_sub hl' v (List.mem_of_mem_tail hv)
      rcases mem_insert.1 this with rfl | h'
      · exact hxS
      · exact hstS h'
  have hωH : Join.joinW P c0.st p π ∈ SP (Geom.onSet G Sst) :=
    mem_SP.2 ⟨hωne, hωnd, Join.chain_onSet_of _ hωch hωS⟩
  -- simplicity of the full joined word
  have hgnd := (mem_SP.1 hgSP).2.1
  have hnodup : ((eOf P β'.1 (qfF P Sst σ c0.D j χ t) β'.2 s γ ++ [β'.1]).tail.reverse ++
      Join.joinW P c0.st p π).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.2 (hgnd.sublist (List.tail_sublist _)), hωnd,
      fun a ha' b hb hab => ?_⟩
    subst hab
    rw [List.mem_reverse] at ha'
    obtain ⟨i, hi, hvi⟩ := gtail_sites P ha hq' hqR' h₁' a ha'
    have hvi' : (drt P (wDart P (σ j) χ t) γ i).map Prod.fst = some a := by rw [hβ]; exact hvi
    have haD : a ∈ D₀ := mem_union_right _ (vtx_mem_erUp P hi hvi')
    have haP : a ∈ pSet P c0.st p := site_mem_pSet P hg hi.le hvi'
    rw [Join.joinW, List.mem_append] at hb
    rcases hb with hb | hb
    · exact (mem_sdiff.1 (hπW a hb)).2 haD
    · rw [pSet_eq_stOf P hl'] at haP
      exact Join.vlist_tail_not_mem hl' a hb haP
  -- (eq:twohazards)
  have hωeq : Join.joinW P c0.st p π =
      π.dropLast ++ Join.vx P c0.st p :: (Join.vlist P c0.st p.1 p.2).tail := by
    rw [Join.join_eq_dropLast_append hπlast, Join.vlist_tail p.1 p.2]; rfl
  have hhead' : (π.dropLast ++ Join.vx P c0.st p :: (Join.vlist P c0.st p.1 p.2).tail).head? =
      some y := by rw [← hωeq]; exact hωhead
  have htwo := twohaz_free hd1 hdegH (hωeq ▸ hωH) hhead' W
  rw [← hωeq] at htwo
  have hz0 := Geom.hz_nonneg hd1 hdegH hgSP W
  unfold retM phiR
  rw [if_pos hωH, hgdef, pPiv_eq P ρ c0 hl', pEnd_eq_vx P hl']
  rw [max_eq_left hz0]
  refine le_trans ?_ (le_max_left _ _)
  unfold Fret
  rw [if_pos hnodup]
  exact add_le_add le_rfl htwo

/-- `Fret(g_γ, ω) ≥ 0` on `Wd(x, y_s)` for every continuation word `γ`. -/
theorem Fret_nonneg_Wd (hd : 2 ≤ d) (W : ℕ) {j : Fin m} {χ : Word d (ℓ j)} {t : ℕ}
    (ht : t ∈ Tt P Sst σ ρ c0.D j χ) {s : ℕ} (γ : Word d s) :
    ∀ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
      0 ≤ Fret (Geom.onSet G Sst) d W (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω := by
  have hd1 : 1 ≤ d := by omega
  have hdegH := Geom.onSet_degree (degree_le_of_portNumbering P) Sst
  intro ω hω
  obtain ⟨jj, -, hjj⟩ := mem_biUnion.1 hω
  obtain ⟨hωsp, hωy⟩ := mem_filter.1 hjj
  have hωSP := (mem_spaths_iff_SP.1 hωsp).1
  set cs := cstF P Sst σ c0.D j χ t with hcsdef
  have hroot := (rootOK_of_mem_Tt P Sst σ ρ c0.D ht).1
  obtain ⟨hq, hqR⟩ := qf_spec P hroot
  have hRS := cst_S_subset P Sst c0.D (σ j) χ t
  have hgdef : gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ =
      eOf P cs.x (qfF P Sst σ c0.D j χ t) cs.inc s γ ++ [cs.x] := rfl
  rw [hgdef]
  by_cases hlive : (P.runF cs s γ).isSome
  · obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.1 hlive
    have h₁' : P.runF ⟨cs.S, cs.x, cs.inc⟩ s γ = some s₁ := h₁
    obtain ⟨e, hn, hl, hnd, hch, heS, -, -⟩ := live_data P hroot.1 hq hqR h₁'
    have hgsp : eOf P cs.x (qfF P Sst σ c0.D j χ t) cs.inc s γ ++ [cs.x] ∈
        spaths (Geom.onSet G Sst) s cs.x := by
      rw [eOf_eq P hn hl]; exact probe_mem_spaths hRS hroot.1 hl hnd hch heS
    exact Fret_nonneg hd hdegH W (mem_spaths_iff_SP.1 hgsp).1 hωSP
  · have hy : endV P cs s γ = cs.x := by
      simp only [endV, Option.not_isSome_iff_eq_none.1 hlive, Option.map_none, Option.getD_none]
    rw [hy] at hωy
    rcases hnw : Geom.nomW P cs.x cs.inc (qfF P Sst σ c0.D j χ t) s γ with _ | ⟨b, l⟩
    · have he : eOf P cs.x (qfF P Sst σ c0.D j χ t) cs.inc s γ = [] := by
        simp [eOf, Geom.nomPath, hnw]
      rw [he, List.nil_append]
      exact Fret_nonneg hd hdegH W
        (mem_SP.2 ⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩) hωSP
    · have hspec := (Geom.nomW_spec hq s γ (b, l) hnw).1
      have hs : s ≠ 0 := by
        rintro rfl
        exact hlive (by simp [PortNumbering.runF])
      have he : eOf P cs.x (qfF P Sst σ c0.D j χ t) cs.inc s γ = l.take s := by
        simp [eOf, Geom.nomPath, hnw]
      have hlen : (l.take s).length = s := by
        rw [List.length_take]; simp at hspec; omega
      unfold Fret
      rw [if_neg]
      intro hnd
      rw [he] at hnd
      rcases hlt : l.take s with _ | ⟨e0, e'⟩
      · rw [hlt] at hlen; simp at hlen; exact hs hlen.symm
      · rw [hlt] at hnd
        simp only [List.cons_append, List.tail_cons, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append] at hnd
        rw [List.nodup_cons] at hnd
        exact hnd.1 (List.mem_append_right _ (List.mem_of_mem_head? hωy))

/-- Joined-word weights summed over simple paths: bounded by the `Wd` sum of `Fret`. -/
theorem sum_phiR_le (hd : 2 ≤ d) (hdegH : ∀ v, (Geom.onSet G Sst).degree v ≤ d + 1) (W : ℕ)
    {g : List V} (hg : g ∈ SP (Geom.onSet G Sst)) (x y : V) :
    ∑ ω ∈ Join.pathsIn G univ x y, HardCore.Geometry.wt d ω *
        phiR (H := Geom.onSet G Sst) (d := d) W g ω ≤
      ∑ ω ∈ Wd (Geom.onSet G Sst) x y,
        ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W g ω := by
  have e1 : ∑ ω ∈ Join.pathsIn G univ x y, HardCore.Geometry.wt d ω *
      phiR (H := Geom.onSet G Sst) (d := d) W g ω =
      ∑ ω ∈ (Join.pathsIn G univ x y).filter (fun ω => ω ∈ SP (Geom.onSet G Sst)),
        ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W g ω := by
    rw [sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    unfold phiR
    split_ifs with h
    · rw [max_eq_left (Fret_nonneg hd hdegH W hg h)]; rfl
    · simp
  rw [e1]
  refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) (fun ω hω _ => ?_)
  · obtain ⟨hω1, hωH⟩ := mem_filter.1 hω
    obtain ⟨-, hlast, hhead, -⟩ := Join.mem_pathsIn.1 hω1
    obtain ⟨hne, hnd, -⟩ := mem_SP.1 hωH
    have hlen := hnd.length_le_card
    have hpos : 0 < ω.length := List.length_pos_of_ne_nil hne
    refine mem_biUnion.2 ⟨ω.length - 1, mem_range.2 (by omega), mem_filter.2 ⟨?_, hhead⟩⟩
    exact mem_spaths_iff_SP.2 ⟨hωH, by omega, hlast⟩
  · obtain ⟨jj, -, hjj⟩ := mem_biUnion.1 hω
    have hωSP := (mem_spaths_iff_SP.1 (mem_filter.1 hjj).1).1
    exact mul_nonneg (by positivity) (Fret_nonneg hd hdegH W hg hωSP)

end CriticalCounting.Walks.Prop31.Final
