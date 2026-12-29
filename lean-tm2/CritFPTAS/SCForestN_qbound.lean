import CritFPTAS.SCForestCoreBase

/-!
# SC-FOREST node [QBOUND] `qbound` (obligation `scforest`, round 2)

Frozen statement: `core_of_f10_aux.QBoundStmt d` (`lean/CritFPTAS/SCForestCoreBase.lean` l. 208,
sha256 `f376dfac6bc8310b0b4ca0d0b91d13ad3a3a2d5aa776f7114b7cd9d13888269e`); template
`SCForestSubNodes.lean` l. 96, `theorem qbound {d : ℕ} (hd : 2 ≤ d) : core_of_f10_aux.QBoundStmt d`.
No `may_assume` inputs. Design report `formalization/reports/SCFOREST-design.md` §15 and the round-1
plan in §12.x [F11-CORE].

Source (forest.md §4): "The set `D` is closed under taking old descendants off the spine … A changed
parent at `x≠u` occurs precisely at the top of a component of `D` in the old tree … `xy` was a
chord".

## Proof (deterministic; `L = v :: l`, `F = oforest L`, `D = Dset L u`, `w = edgeSign`, `a = -1/d`)

* `qbound_decomp` (any breadth-first forest): the forest edges `{x, par x}` inside `D` have
  `x ∈ D ∖ {u}` (the parent of `u` is a spine vertex) and weight `a^{2r(x)}` (`fe_edgeSign`), so they
  cancel their vertex terms and `Q = Σ_{chords ⊆ D} w − Σ_{tops} a^{2r(x)}`, the tops being the
  `x ∈ D ∖ {u}` with parent outside `D`.
* `qbound_top`: every `x ∈ D ∖ {u}` has a neighbour `c(x) ∈ D` one level closer to the spine (the
  next vertex of a geodesic to `V(l) ∪ {u}`, which ends at `u`). For a top, `s(x, c(x))` is a chord
  inside `D` (`qbound_cmem`) of weight `a^{2r(x)}`, and `x ↦ s(x, c(x))` is injective (depths).
  Hence `Q = Σ_{(chords ⊆ D) ∖ c(tops)} w`.
* `qbound_excl`: each remaining chord `e` lies in `Excl`. If an endpoint `z` is not owned by `v`,
  let `x'` be the first vertex of the arm of `z` whose parent leaves `D` (`qbound_exit`). If `x'` is a
  top, the chord `s(x', c(x')) ≠ e` obstructs `e`; if `x' = u` and `par u ≠ v`, the chord `s(u, v)`
  obstructs `e`; `par u = v` is impossible since then `z` would be owned (`arm_own`, `own_head`).
* `qbound`: `|Q| ≤ Σ |w| ≤ rraw` (`Finset.abs_sum_le_sum_abs`,
  `Finset.sum_le_sum_of_subset_of_nonneg`).

The hypothesis `2 ≤ d` of the frozen signature is not used.

## Reused (exact names)

`core_of_f10_aux.`: `Qv`, `Dset`, `Excl`, `rraw`, `Own`, `IsOwnForest`, `oforest`, `oforest_spec`,
`mem_Dset`, `stepFacts`, `mem_Rset`, `par_of_mem`, `fe`, `fe_eq`, `fe_injOn`, `fe_edgeSign`,
`image_sub`, `fullChords_eq`, `not_spine`, `depth_of_mem`, `mem_of_depth_zero`, `rooted_of_mem`,
`rooted_of_adj`, `depth_adj`, `arm_step`, `arm_end`, `arm_own`, `own_head`; `SCForest.exists_parent`,
`SCForest.fullChords`, `.chords`, `.IsChord`, `.Obstructed`, `.armAt`; Mathlib
`Finset.sum_inter_add_sum_sdiff`, `Finset.sum_sdiff`, `Finset.sum_image`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.abs_sum_le_sum_abs`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Set.InjOn.mono`, `Sym2.eq_iff`, `Sym2.mem_iff`,
`Sym2.mem_mk_left`, `Sym2.mem_mk_right`, `Sym2.out_fst_mem`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset SimpleGraph core_of_f10_aux

section qbound_aux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A sequence that starts in `D` and ends outside `D` has a first exit. -/
lemma qbound_exit {D : Finset V} (f : ℕ → V) :
    ∀ n, f 0 ∈ D → f n ∉ D → ∃ k < n, f k ∈ D ∧ f (k + 1) ∉ D
  | 0, h0, hn => absurd h0 hn
  | n + 1, h0, hn => by
    by_cases h : f n ∈ D
    · exact ⟨n, by omega, h, hn⟩
    · obtain ⟨k, hk, h1, h2⟩ := qbound_exit f n h0 h
      exact ⟨k, by omega, h1, h2⟩

variable {v u : V} {l : List V}

/-- `D` avoids the spine. -/
lemma qbound_D_not_spine {x : V} (hx : x ∈ Dset G (v :: l) u) : x ∉ (v :: l).toFinset := by
  intro h
  have := (mem_Dset.1 hx).2
  rw [depth_of_mem h] at this
  omega

lemma qbound_D_rset {x : V} (hx : x ∈ Dset G (v :: l) u) : x ∈ Rset G (v :: l) :=
  mem_Rset.2 ⟨(mem_Dset.1 hx).1, qbound_D_not_spine hx⟩

/-- `u` has depth `1`. -/
lemma qbound_depth_u (hu : u ∉ v :: l) (huv : G.Adj u v) :
    Rooted G (v :: l).toFinset u ∧ depth G (v :: l).toFinset u = 1 := by
  have hvX : v ∈ (v :: l).toFinset := by simp
  have hur : Rooted G (v :: l).toFinset u := rooted_of_adj huv (rooted_of_mem hvX)
  have huX : u ∉ (v :: l).toFinset := by rwa [List.mem_toFinset]
  have h1 := depth_adj huv (rooted_of_mem hvX)
  rw [depth_of_mem hvX] at h1
  have h2 : depth G (v :: l).toFinset u ≠ 0 := fun h0 => huX (mem_of_depth_zero hur h0)
  exact ⟨hur, by omega⟩

lemma qbound_u_mem (hu : u ∉ v :: l) (huv : G.Adj u v) : u ∈ Dset G (v :: l) u := by
  obtain ⟨hur, hdu⟩ := qbound_depth_u hu huv
  refine mem_Dset.2 ⟨hur, ?_⟩
  rw [depth_of_mem (X := (u :: v :: l).toFinset) (by simp), hdu]

/-- The parent of `u` lies on the spine. -/
lemma qbound_par_u {par : V → Option V} (hpar : IsBFSForest G (v :: l).toFinset par)
    (hu : u ∉ v :: l) (huv : G.Adj u v) {p : V} (hp : par u = some p) :
    p ∈ (v :: l).toFinset := by
  obtain ⟨hur, hdu⟩ := qbound_depth_u hu huv
  obtain ⟨y, hy, hadj, hdy⟩ := par_of_mem hpar (qbound_D_rset (qbound_u_mem hu huv))
  have hpy : p = y := Option.some.inj (hp.symm.trans hy)
  subst hpy
  exact mem_of_depth_zero (rooted_of_adj hadj.symm hur) (by omega)

/-- **A vertex of `D ∖ {u}` has a neighbour in `D` one level closer to the spine** (the next vertex
of a geodesic to `V(l) ∪ {u}`). -/
lemma qbound_top (huv : G.Adj u v) {x : V} (hx : x ∈ Dset G (v :: l) u) (hxu : x ≠ u) :
    ∃ y, G.Adj x y ∧ y ∈ Dset G (v :: l) u ∧
      depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x := by
  have F := stepFacts (l := l) huv
  obtain ⟨hxr, hxd⟩ := mem_Dset.1 hx
  have hxr' : Rooted G (u :: v :: l).toFinset x := (F.rooted x).2 hxr
  have hxX' : x ∉ (u :: v :: l).toFinset := by
    have := qbound_D_not_spine hx
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this ⊢
    tauto
  obtain ⟨y, hxy, hdy⟩ := exists_parent G _ hxr' hxX'
  have hyr : Rooted G (v :: l).toFinset y := rooted_of_adj hxy.symm hxr
  have h1 := F.ge y hyr
  have h2 := depth_adj hxy hyr
  exact ⟨y, hxy, mem_Dset.2 ⟨hyr, by omega⟩, by omega⟩

open Classical in
/-- **The defect of `D` through the tops** (forest.md §4: "A changed parent at `x≠u` occurs
precisely at the top of a component of `D` in the old tree"). For every breadth-first forest the
forest edges inside `D` cancel the vertex terms of their lower ends. -/
lemma qbound_decomp (hu : u ∉ v :: l) (huv : G.Adj u v) {par : V → Option V}
    (hpar : IsBFSForest G (v :: l).toFinset par) (d : ℕ) :
    Qv G d (v :: l) u =
      ∑ e ∈ (fullChords G (v :: l) par).filter (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u),
          edgeSign G (v :: l).toFinset d e -
        ∑ x ∈ ((Dset G (v :: l) u).erase u).filter
            (fun x => (par x).getD x ∉ Dset G (v :: l) u),
          (-(d : ℝ)⁻¹) ^ (2 * depth G (v :: l).toFinset x) := by
  have hsplit : ((Aset G (v :: l)).filter (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u)) ∩
      (Rset G (v :: l)).image (fe par) =
      (((Dset G (v :: l) u).erase u).filter
        (fun x => (par x).getD x ∈ Dset G (v :: l) u)).image (fe par) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨-, hP⟩, x, hxR, rfl⟩
      have hx : x ∈ Dset G (v :: l) u := hP x (by unfold fe; exact Sym2.mem_mk_left _ _)
      have hp : (par x).getD x ∈ Dset G (v :: l) u :=
        hP _ (by unfold fe; exact Sym2.mem_mk_right _ _)
      refine ⟨x, ⟨⟨fun hxu => ?_, hx⟩, hp⟩, rfl⟩
      rw [hxu] at hxR hp
      obtain ⟨y, hy, -, -⟩ := par_of_mem hpar hxR
      rw [hy, Option.getD_some] at hp
      exact qbound_D_not_spine hp (qbound_par_u hpar hu huv hy)
    · rintro ⟨x, ⟨⟨-, hx⟩, hp⟩, rfl⟩
      have hxR := qbound_D_rset hx
      refine ⟨⟨image_sub hpar (Finset.mem_image_of_mem _ hxR), ?_⟩, x, hxR, rfl⟩
      intro y hy
      unfold fe at hy
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact hx
      · exact hp
  have hsd : ((Aset G (v :: l)).filter (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u)) \
      (Rset G (v :: l)).image (fe par) =
      (fullChords G (v :: l) par).filter (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u) := by
    rw [fullChords_eq hpar]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hinj : Set.InjOn (fe par) ((((Dset G (v :: l) u).erase u).filter
      (fun x => (par x).getD x ∈ Dset G (v :: l) u) : Finset V) : Set V) :=
    (fe_injOn hpar).mono (Finset.coe_subset.2 fun x hx =>
      qbound_D_rset (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)))
  unfold Qv
  rw [← Finset.sum_inter_add_sum_sdiff _ ((Rset G (v :: l)).image (fe par)), hsplit, hsd,
    Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not ((Dset G (v :: l) u).erase u)
      (fun x => (par x).getD x ∈ Dset G (v :: l) u),
    Finset.sum_congr rfl fun x hx => fe_edgeSign hpar d
      (qbound_D_rset (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hx)))]
  ring

open Classical in
/-- For a top `x` and its neighbour `y = c(x)`, `s(x, y)` is a chord inside `D`. -/
lemma qbound_cmem {par : V → Option V} (hpar : IsBFSForest G (v :: l).toFinset par) {x y : V}
    (hx : x ∈ Dset G (v :: l) u) (hy : y ∈ Dset G (v :: l) u) (hxy : G.Adj x y)
    (hdy : depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x)
    (hpx : (par x).getD x ∉ Dset G (v :: l) u) :
    s(x, y) ∈ (fullChords G (v :: l) par).filter (fun e => ∀ z ∈ e, z ∈ Dset G (v :: l) u) := by
  have hxR := qbound_D_rset hx
  have hyR := qbound_D_rset hy
  simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨⟨(mem_edgeSet G).2 hxy, ?_, ?_⟩, not_spine _ (mem_Rset.1 hxR).2⟩, ?_⟩
  · intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact (mem_Rset.1 hxR).1
    · exact (mem_Rset.1 hyR).1
  · rintro ⟨a, b, hab, hpab⟩
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at hpab
      rw [hpab, Option.getD_some] at hpx
      exact hpx hy
    · rw [← h1, ← h2] at hpab
      obtain ⟨y', hy', -, hdy'⟩ := par_of_mem hpar hyR
      have hxy' : x = y' := Option.some.inj (hpab.symm.trans hy')
      subst hxy'
      omega
  · intro z hz
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hx
    · exact hy

open Classical in
/-- **Every chord inside `D` that is not the chord of a top is excluded** (forest.md §4: the
remaining chords of `D` are obstructed or have the owner `v_j` at both ends). -/
lemma qbound_excl (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj) (hu : u ∉ v :: l)
    (huv : G.Adj u v) (c : V → V)
    (hc : ∀ x, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x (c x) ∧ c x ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset (c x) + 1 = depth G (v :: l).toFinset x)
    {e : Sym2 V}
    (he : e ∈ (fullChords G (v :: l) (oforest G (v :: l))).filter
      (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u))
    (hne : e ∉ (((Dset G (v :: l) u).erase u).filter
      (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u)).image (fun x => s(x, c x))) :
    e ∈ Excl G (v :: l) u := by
  have hF : IsOwnForest G (v :: l) (oforest G (v :: l)) := oforest_spec hC
  have hpar := hF.1
  rw [Finset.mem_filter] at he
  obtain ⟨hfc, hsub⟩ := he
  unfold Excl
  rw [Finset.mem_filter]
  refine ⟨hfc, ⟨e.out.1, Sym2.out_fst_mem e, hsub _ (Sym2.out_fst_mem e)⟩, ?_⟩
  by_cases hall : ∀ x ∈ e, Own G (v :: l) x
  · exact Or.inr hall
  left
  push Not at hall
  obtain ⟨z, hze, hzo⟩ := hall
  have hzD := hsub z hze
  have hzr : Rooted G (v :: l).toFinset z := (mem_Dset.1 hzD).1
  obtain ⟨k, hk, hkD, hk1⟩ := qbound_exit (D := Dset G (v :: l) u)
    (fun k => armAt G (v :: l).toFinset (oforest G (v :: l)) z k) (depth G (v :: l).toFinset z)
    (by simpa [armAt] using hzD) (fun h => qbound_D_not_spine h (arm_end hpar hzr))
  obtain ⟨hstep, -⟩ := arm_step hpar hzr hk
  refine ⟨z, hze, k, hk.le, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, armAt G (v :: l).toFinset (oforest G (v :: l)) z (k + 1) = p := ⟨_, rfl⟩
  rw [hp] at hstep hk1
  by_cases hxu : armAt G (v :: l).toFinset (oforest G (v :: l)) z k = u
  · -- the arm of `z` leaves `D` at `u`
    rw [hxu] at hstep
    by_cases hpv : p = v
    · exfalso
      have hOu : Own G (v :: l) u :=
        (hF.2 u p hstep).2 (by rw [hpv]; exact own_head hN hC)
      have hOk : Own G (v :: l) (armAt G (v :: l).toFinset (oforest G (v :: l)) z k) := by
        rw [hxu]; exact hOu
      exact hzo ((arm_own hF hzr k hk.le).1 hOk)
    · have hvX : v ∈ (v :: l).toFinset := by simp
      have huX : u ∉ (v :: l).toFinset := by rwa [List.mem_toFinset]
      refine ⟨s(u, v), ?_, ?_, ?_⟩
      · simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨(mem_edgeSet G).2 huv, ?_, ?_⟩, not_spine _ huX⟩
        · intro y hy
          rcases Sym2.mem_iff.1 hy with rfl | rfl
          · exact rooted_of_adj huv (rooted_of_mem hvX)
          · exact rooted_of_mem hvX
        · rintro ⟨a, b, hab, hpab⟩
          rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2] at hpab
            exact hpv (Option.some.inj (hstep.symm.trans hpab))
          · rw [← h1, ← h2, (hpar v).2 (Or.inl hvX)] at hpab
            exact absurd hpab (by simp)
      · intro hev
        have hvD : v ∈ Dset G (v :: l) u := hsub v (by rw [← hev]; exact Sym2.mem_mk_right u v)
        exact qbound_D_not_spine hvD hvX
      · rw [hxu]; exact Sym2.mem_mk_left u v
  · -- the arm of `z` leaves `D` at a top
    obtain ⟨hadj, hcD, hcd⟩ := hc _ hkD hxu
    have hpx : (oforest G (v :: l) (armAt G (v :: l).toFinset (oforest G (v :: l)) z k)).getD
        (armAt G (v :: l).toFinset (oforest G (v :: l)) z k) ∉ Dset G (v :: l) u := by
      rw [hstep, Option.getD_some]; exact hk1
    refine ⟨s(armAt G (v :: l).toFinset (oforest G (v :: l)) z k,
        c (armAt G (v :: l).toFinset (oforest G (v :: l)) z k)),
      (Finset.mem_filter.1 (qbound_cmem hpar hkD hcD hadj hcd hpx)).1, ?_,
      Sym2.mem_mk_left _ _⟩
    intro heq
    apply hne
    rw [← heq]
    refine Finset.mem_image.2 ⟨_, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨hxu, hkD⟩, hpx⟩

end qbound_aux

set_option linter.unusedVariables false in
/-- **[QBOUND]** forest.md §4: "The set `D` is closed under taking old descendants off the spine …
A changed parent at `x≠u` occurs precisely at the top of a component of `D` in the old tree … `xy`
was a chord". -/
theorem qbound {d : ℕ} (hd : 2 ≤ d) : core_of_f10_aux.QBoundStmt d := by
  intro V _ _ G v u l hN hC hu huv
  classical
  have hpar : IsBFSForest G (v :: l).toFinset (oforest G (v :: l)) := (oforest_spec hC).1
  have hex : ∀ x, ∃ y, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x y ∧ y ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x := fun x => by
    by_cases h : x ∈ Dset G (v :: l) u ∧ x ≠ u
    · obtain ⟨y, hy⟩ := qbound_top huv h.1 h.2
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hex
  have hT : ∀ x ∈ ((Dset G (v :: l) u).erase u).filter
      (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u),
      G.Adj x (c x) ∧ c x ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset (c x) + 1 = depth G (v :: l).toFinset x ∧
        x ∈ Dset G (v :: l) u ∧ (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_erase] at hx
    obtain ⟨⟨hxu, hxD⟩, hpx⟩ := hx
    obtain ⟨h1, h2, h3⟩ := hc x hxD hxu
    exact ⟨h1, h2, h3, hxD, hpx⟩
  have hsubC : (((Dset G (v :: l) u).erase u).filter
      (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u)).image (fun x => s(x, c x)) ⊆
      (fullChords G (v :: l) (oforest G (v :: l))).filter
        (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h3, h4, h5⟩ := hT x hx
    exact qbound_cmem hpar h4 h2 h1 h3 h5
  have hinj : Set.InjOn (fun x => s(x, c x)) ((((Dset G (v :: l) u).erase u).filter
      (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u) : Finset V) : Set V) := by
    intro x hx x' hx' hxx
    obtain ⟨-, -, hdx, -, -⟩ := hT x (Finset.mem_coe.1 hx)
    obtain ⟨-, -, hdx', -, -⟩ := hT x' (Finset.mem_coe.1 hx')
    rcases Sym2.eq_iff.1 hxx with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · rw [← h1] at hdx'
      rw [h2] at hdx
      omega
  have hw : ∀ x ∈ ((Dset G (v :: l) u).erase u).filter
      (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u),
      (-(d : ℝ)⁻¹) ^ (2 * depth G (v :: l).toFinset x) =
        edgeSign G (v :: l).toFinset d s(x, c x) := by
    intro x hx
    obtain ⟨-, -, hdx, -, -⟩ := hT x hx
    simp only [edgeSign, Sym2.lift_mk]
    congr 1
    omega
  have hQ : Qv G d (v :: l) u =
      ∑ e ∈ (fullChords G (v :: l) (oforest G (v :: l))).filter
          (fun e => ∀ x ∈ e, x ∈ Dset G (v :: l) u) \
        (((Dset G (v :: l) u).erase u).filter
          (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u)).image
            (fun x => s(x, c x)),
        edgeSign G (v :: l).toFinset d e := by
    rw [qbound_decomp hu huv hpar d, Finset.sum_congr rfl hw, ← Finset.sum_image hinj,
      ← Finset.sum_sdiff hsubC]
    ring
  rw [hQ]
  unfold rraw
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  intro e he
  rw [Finset.mem_sdiff] at he
  exact qbound_excl hN hC hu huv c hc he.1 he.2

end N

/-- The frozen statement of `qbound` under the name requested by the workflow. -/
theorem qbound_proof {d : ℕ} (hd : 2 ≤ d) : N.core_of_f10_aux.QBoundStmt d :=
  N.qbound hd

end SCForest
end CritFPTAS
