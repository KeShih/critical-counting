import CritFPTAS.SCForestCoreBase

/-!
# SC-FOREST node [MBOUND] `mbound` (obligation `scforest`, round 2)

Frozen statement: `core_of_f10_aux.MBoundStmt d` (`lean/CritFPTAS/SCForestCoreBase.lean` l. 216,
sha256 `f376dfac6bc8310b0b4ca0d0b91d13ad3a3a2d5aa776f7114b7cd9d13888269e`); template
`SCForestSubNodes.lean` l. 102 (sha256
`ac747d4fbbfc063a11bbe95ee6d9942e58638e28529c6d425ef6a3fedb24cd8b`),
`theorem mbound {d : ℕ} (hd : 2 ≤ d) : core_of_f10_aux.MBoundStmt d`. No `may_assume` inputs.
Design report `formalization/reports/SCFOREST-design.md` §15 and the round-1 plan in §12.x
[F11-CORE].

Source ((F12), first line; forest.md §4): "These swaps and the unchanged chords give a bijection
between old and new chords … a nonexcluded affected chord … contributes to `B_j(u)` … a nonexcluded
swapped chord contributes to `B_j(u)`".

## Proof (deterministic; `L = v :: l`, `F = oforest L`, `D = Dset L u`, `w = edgeSign` at `L`)

* `One = {e ∈ A_{j+1} : |e ∩ D| = 1}` splits into its chords `One ∖ img` (`img` = the forest edges)
  and the forest edges `{x, par x}` with `x ∈ S` (`mbound_decomp`): since `D` is closed under
  children (`mbound_child`), such an edge has `x ∈ D`, `par x ∉ D`, and it is not `s(u, v)`; so `x`
  is a top (`x ≠ u`) or `x = u` with `par u ≠ v` (`mboundS`).
* `φ`: a chord ↦ itself; the forest edge at a top `x` ↦ the chord `s(x, c(x))` (`c(x)` = a
  neighbour in `D` one level closer to the spine, `mbound_top`); the forest edge at `u` ↦ `s(u, v)`
  (`mboundPsi`). `w ∘ φ = w` and `φ` is injective with disjoint pieces, so
  `oneSum = Σ_{Φ} w`, `Φ = φ(One)` (`mboundPhi`).
* `mbound_arm` (the arm analysis of [QBOUND]): for a chord `e` with an endpoint `z ∈ D`, follow the
  arm of `z` to its first vertex `x'` whose parent leaves `D`. Either another chord (`c(x')` or
  `s(u, v)`) obstructs `e`, or `e = c(x')`, or `e = s(u, v)` with `par u ≠ v`, or `par u = v`, `z`
  is owned by `v` and the arm of `z` passes `u` at depth `1`.
* `mbound_left`: `Φ ∖ B_j(u) ⊆ Excl`; `mbound_right`: `B_j(u) ∖ Φ ⊆ Excl`.
* `mbound`: `|oneSum − Bv| = |Σ_{Φ∖B} w − Σ_{B∖Φ} w| ≤ 2·rraw`.

The hypothesis `2 ≤ d` of the frozen signature is not used.

## Reused (exact names)

Copied (node files may not import each other) from the [QBOUND] node file
`SCForestN_qbound.lean` with the prefix `mbound_`: `qbound_exit`, `qbound_D_not_spine`,
`qbound_D_rset`, `qbound_depth_u`, `qbound_u_mem`, `qbound_par_u`, `qbound_top`, `qbound_cmem`
(conclusion weakened to `fullChords` membership); the proof of `hA'` in `core_of_f10_aux.sstep`
(as `mbound_Aset_succ`). `core_of_f10_aux.`: `oneSum`, `Bv`, `IsFirst`, `Dset`, `Excl`, `rraw`,
`Own`, `IsOwnForest`, `oforest`, `oforest_spec`, `OneIn`, `oneIn_mk`, `mem_Dset`, `stepFacts`,
`mem_Rset`, `mem_Aset`, `Aset`, `Rset`, `spine_cons_cons`, `par_of_mem`, `mem_Rset_of_some`, `fe`,
`fe_eq`, `fe_injOn`, `fe_edgeSign`, `image_sub`, `fullChords_eq`, `not_spine`, `depth_of_mem`,
`mem_of_depth_zero`, `rooted_of_mem`, `rooted_of_adj`, `depth_adj`, `arm_spec`, `arm_step`,
`arm_end`, `arm_own`, `own_head`, `own_mem_head`; `SCForest.exists_parent`, `.fullChords`,
`.chords`, `.IsChord`, `.Obstructed`, `.armAt`; Mathlib `Finset.sum_sdiff_sub_sum_sdiff`,
`Finset.sum_inter_add_sum_sdiff`, `Finset.sum_union`, `Finset.sum_image`,
`Finset.abs_sum_le_sum_abs`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Set.InjOn.mono`,
`Sym2.eq_iff`, `Sym2.mem_iff`, `Sym2.eq_swap`, `Sym2.mem_mk_left`, `Sym2.mem_mk_right`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset SimpleGraph core_of_f10_aux

section mbound_defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The lower ends of the forest edges of `One = {e ∈ A_{j+1} : |e ∩ D| = 1}`: the tops of `D`
(`x ∈ D ∖ {u}` whose parent leaves `D`) and `u` when its parent is not `v`. -/
noncomputable def mboundS (G : SimpleGraph V) (v u : V) (l : List V) : Finset V :=
  (Dset G (v :: l) u).filter (fun x => (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u ∧
    ¬ (x = u ∧ (oforest G (v :: l) x).getD x = v))

/-- `φ` on the forest edges of `One`, indexed by the lower end: a top `x ↦ s(x, c x)`,
`u ↦ s(u, v)`. -/
def mboundPsi (c : V → V) (u v : V) (x : V) : Sym2 V := if x = u then s(u, v) else s(x, c x)

open Classical in
/-- `Φ = φ(One)`: the chords of `One` together with the images of its forest edges. -/
noncomputable def mboundPhi (G : SimpleGraph V) (v u : V) (l : List V) (c : V → V) :
    Finset (Sym2 V) :=
  ((Aset G (u :: v :: l)).filter (OneIn (Dset G (v :: l) u)) \
      (Rset G (v :: l)).image (fe (oforest G (v :: l)))) ∪
    (mboundS G v u l).image (mboundPsi c u v)

end mbound_defs

section mbound_aux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A sequence that starts in `D` and ends outside `D` has a first exit (copy of `qbound_exit`). -/
lemma mbound_exit {D : Finset V} (f : ℕ → V) :
    ∀ n, f 0 ∈ D → f n ∉ D → ∃ k < n, f k ∈ D ∧ f (k + 1) ∉ D
  | 0, h0, hn => absurd h0 hn
  | n + 1, h0, hn => by
    by_cases h : f n ∈ D
    · exact ⟨n, by omega, h, hn⟩
    · obtain ⟨k, hk, h1, h2⟩ := mbound_exit f n h0 h
      exact ⟨k, by omega, h1, h2⟩

variable {v u : V} {l : List V}

lemma mem_mboundS {x : V} : x ∈ mboundS G v u l ↔ x ∈ Dset G (v :: l) u ∧
    (oforest G (v :: l) x).getD x ∉ Dset G (v :: l) u ∧
      ¬ (x = u ∧ (oforest G (v :: l) x).getD x = v) := by
  unfold mboundS
  rw [Finset.mem_filter]

/-- `D` avoids the spine (copy of `qbound_D_not_spine`). -/
lemma mbound_D_not_spine {x : V} (hx : x ∈ Dset G (v :: l) u) : x ∉ (v :: l).toFinset := by
  intro h
  have := (mem_Dset.1 hx).2
  rw [depth_of_mem h] at this
  omega

lemma mbound_D_rset {x : V} (hx : x ∈ Dset G (v :: l) u) : x ∈ Rset G (v :: l) :=
  mem_Rset.2 ⟨(mem_Dset.1 hx).1, mbound_D_not_spine hx⟩

/-- `u` has depth `1` (copy of `qbound_depth_u`). -/
lemma mbound_depth_u (hu : u ∉ v :: l) (huv : G.Adj u v) :
    Rooted G (v :: l).toFinset u ∧ depth G (v :: l).toFinset u = 1 := by
  have hvX : v ∈ (v :: l).toFinset := by simp
  have hur : Rooted G (v :: l).toFinset u := rooted_of_adj huv (rooted_of_mem hvX)
  have huX : u ∉ (v :: l).toFinset := by rwa [List.mem_toFinset]
  have h1 := depth_adj huv (rooted_of_mem hvX)
  rw [depth_of_mem hvX] at h1
  have h2 : depth G (v :: l).toFinset u ≠ 0 := fun h0 => huX (mem_of_depth_zero hur h0)
  exact ⟨hur, by omega⟩

lemma mbound_u_mem (hu : u ∉ v :: l) (huv : G.Adj u v) : u ∈ Dset G (v :: l) u := by
  obtain ⟨hur, hdu⟩ := mbound_depth_u hu huv
  refine mem_Dset.2 ⟨hur, ?_⟩
  rw [depth_of_mem (X := (u :: v :: l).toFinset) (by simp), hdu]

/-- The parent of `u` lies on the spine (copy of `qbound_par_u`). -/
lemma mbound_par_u {par : V → Option V} (hpar : IsBFSForest G (v :: l).toFinset par)
    (hu : u ∉ v :: l) (huv : G.Adj u v) {p : V} (hp : par u = some p) :
    p ∈ (v :: l).toFinset := by
  obtain ⟨hur, hdu⟩ := mbound_depth_u hu huv
  obtain ⟨y, hy, hadj, hdy⟩ := par_of_mem hpar (mbound_D_rset (mbound_u_mem hu huv))
  have hpy : p = y := Option.some.inj (hp.symm.trans hy)
  subst hpy
  exact mem_of_depth_zero (rooted_of_adj hadj.symm hur) (by omega)

/-- A vertex of `D ∖ {u}` has a neighbour in `D` one level closer to the spine (copy of
`qbound_top`). -/
lemma mbound_top (huv : G.Adj u v) {x : V} (hx : x ∈ Dset G (v :: l) u) (hxu : x ≠ u) :
    ∃ y, G.Adj x y ∧ y ∈ Dset G (v :: l) u ∧
      depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x := by
  have F := stepFacts (l := l) huv
  obtain ⟨hxr, hxd⟩ := mem_Dset.1 hx
  have hxr' : Rooted G (u :: v :: l).toFinset x := (F.rooted x).2 hxr
  have hxX' : x ∉ (u :: v :: l).toFinset := by
    have := mbound_D_not_spine hx
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this ⊢
    tauto
  obtain ⟨y, hxy, hdy⟩ := exists_parent G _ hxr' hxX'
  have hyr : Rooted G (v :: l).toFinset y := rooted_of_adj hxy.symm hxr
  have h1 := F.ge y hyr
  have h2 := depth_adj hxy hyr
  exact ⟨y, hxy, mem_Dset.2 ⟨hyr, by omega⟩, by omega⟩

/-- For a top `x` and its neighbour `y = c(x)`, `s(x, y)` is a chord (copy of `qbound_cmem`). -/
lemma mbound_cmem {par : V → Option V} (hpar : IsBFSForest G (v :: l).toFinset par) {x y : V}
    (hx : x ∈ Dset G (v :: l) u) (hy : y ∈ Dset G (v :: l) u) (hxy : G.Adj x y)
    (hdy : depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x)
    (hpx : (par x).getD x ∉ Dset G (v :: l) u) :
    s(x, y) ∈ fullChords G (v :: l) par := by
  have hxR := mbound_D_rset hx
  have hyR := mbound_D_rset hy
  simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨(mem_edgeSet G).2 hxy, ?_, ?_⟩, not_spine _ (mem_Rset.1 hxR).2⟩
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

/-- **`D` is closed under children** (forest.md §4: "The set `D` is closed under taking old
descendants off the spine"). -/
lemma mbound_child (huv : G.Adj u v) {par : V → Option V}
    (hpar : IsBFSForest G (v :: l).toFinset par) {a b : V} (hab : par a = some b)
    (hb : b ∈ Dset G (v :: l) u) : a ∈ Dset G (v :: l) u := by
  have F := stepFacts (l := l) huv
  have haR := mem_Rset_of_some hpar hab
  obtain ⟨b', hb', hadj, hdb⟩ := par_of_mem hpar haR
  have hbb : b = b' := Option.some.inj (hab.symm.trans hb')
  subst hbb
  obtain ⟨hbr, hbd⟩ := mem_Dset.1 hb
  have har : Rooted G (v :: l).toFinset a := (mem_Rset.1 haR).1
  have hbr' : Rooted G (u :: v :: l).toFinset b := (F.rooted b).2 hbr
  have h1 := depth_adj (X := (u :: v :: l).toFinset) hadj hbr'
  have h2 := F.ge a har
  exact mem_Dset.2 ⟨har, by omega⟩

/-- If a vertex of the arm of `x` is in `D`, so is `x`. -/
lemma mbound_arm_D (huv : G.Adj u v) {par : V → Option V}
    (hpar : IsBFSForest G (v :: l).toFinset par) {x : V} (hx : Rooted G (v :: l).toFinset x) :
    ∀ k, k ≤ depth G (v :: l).toFinset x →
      armAt G (v :: l).toFinset par x k ∈ Dset G (v :: l) u → x ∈ Dset G (v :: l) u
  | 0, _, h => by simpa [armAt] using h
  | k + 1, hk, h => by
    obtain ⟨hs, -⟩ := arm_step hpar hx (k := k) (by omega)
    exact mbound_arm_D huv hpar hx k (by omega) (mbound_child huv hpar hs h)

/-- `s(u, v)` is a chord when the parent of `u` is not `v`. -/
lemma mbound_uv_chord (hu : u ∉ v :: l) (huv : G.Adj u v) {par : V → Option V}
    (hpar : IsBFSForest G (v :: l).toFinset par) (hpv : par u ≠ some v) :
    s(u, v) ∈ fullChords G (v :: l) par := by
  have hvX : v ∈ (v :: l).toFinset := by simp
  have huX : u ∉ (v :: l).toFinset := by rwa [List.mem_toFinset]
  simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨(mem_edgeSet G).2 huv, ?_, ?_⟩, not_spine _ huX⟩
  · intro y hy
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    · exact rooted_of_adj huv (rooted_of_mem hvX)
    · exact rooted_of_mem hvX
  · rintro ⟨a, b, hab, hpab⟩
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2] at hpab
      exact hpv hpab
    · rw [← h1, ← h2, (hpar v).2 (Or.inl hvX)] at hpab
      exact absurd hpab (by simp)

/-- `u` is owned by `v` exactly when its parent is `v`. -/
lemma mbound_own_u (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj) (hu : u ∉ v :: l)
    (huv : G.Adj u v) : Own G (v :: l) u ↔ oforest G (v :: l) u = some v := by
  have hF : IsOwnForest G (v :: l) (oforest G (v :: l)) := oforest_spec hC
  obtain ⟨p, hp, -, -⟩ := par_of_mem hF.1 (mbound_D_rset (mbound_u_mem hu huv))
  have hpX := mbound_par_u hF.1 hu huv hp
  constructor
  · intro h
    rw [hp, own_mem_head hN ((hF.2 u p hp).1 h) hpX]
  · intro h
    exact (hF.2 u v h).2 (own_head hN hC)

/-- `A_{j+1} = A_j ∖ {s(u, v)}` (the proof of `hA'` in `sstep`). -/
lemma mbound_Aset_succ (huv : G.Adj u v) :
    Aset G (u :: v :: l) = (Aset G (v :: l)).erase s(u, v) := by
  have F := stepFacts (l := l) huv
  ext e
  rw [Finset.mem_erase, mem_Aset, mem_Aset, spine_cons_cons]
  constructor
  · rintro ⟨he, hr, hs⟩
    exact ⟨fun h => hs (Or.inl h), he, fun x hx => (F.rooted x).1 (hr x hx),
      fun h => hs (Or.inr h)⟩
  · rintro ⟨hne, he, hr, hs⟩
    refine ⟨he, fun x hx => (F.rooted x).2 (hr x hx), ?_⟩
    rintro (h | h)
    · exact hne h
    · exact hs h

/-- A forest edge of an own forest has the same owner at both ends. -/
lemma mbound_not_fe {par : V → Option V} (hF : IsOwnForest G (v :: l) par) {x a b : V}
    (hx : x ∈ Rset G (v :: l)) (he : fe par x = s(a, b)) (ha : Own G (v :: l) a)
    (hb : ¬ Own G (v :: l) b) : False := by
  obtain ⟨p, hp, -, -⟩ := par_of_mem hF.1 hx
  rw [fe_eq hp] at he
  have h := hF.2 x p hp
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at h
    exact hb (h.1 ha)
  · rw [h1, h2] at h
    exact hb (h.2 ha)

/-- **The arm analysis** (forest.md §4; as in [QBOUND]). For a chord `e` with an endpoint `z ∈ D`,
let `x'` be the first vertex of the arm of `z` whose parent leaves `D`. Then another chord
obstructs `e`, or `e` is the chord `s(x', c x')` of the top `x'`, or `e = s(u, v)` with
`par u ≠ v`, or `par u = v`, `z` is owned by `v` and the arm of `z` passes `u` at depth `1`. -/
lemma mbound_arm (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj) (hu : u ∉ v :: l)
    (huv : G.Adj u v) (c : V → V)
    (hc : ∀ x, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x (c x) ∧ c x ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset (c x) + 1 = depth G (v :: l).toFinset x)
    {z : V} (hzD : z ∈ Dset G (v :: l) u) {e : Sym2 V} (hze : z ∈ e) :
    Obstructed G (v :: l) (oforest G (v :: l)) e ∨
      (∃ x', x' ∈ Dset G (v :: l) u ∧ x' ≠ u ∧
        (oforest G (v :: l) x').getD x' ∉ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset x' ≤ depth G (v :: l).toFinset z ∧ e = s(x', c x')) ∨
      (oforest G (v :: l) u ≠ some v ∧ e = s(u, v)) ∨
      (oforest G (v :: l) u = some v ∧ Own G (v :: l) z ∧
        armAt G (v :: l).toFinset (oforest G (v :: l)) z (depth G (v :: l).toFinset z - 1) =
          u) := by
  have hF : IsOwnForest G (v :: l) (oforest G (v :: l)) := oforest_spec hC
  have hpar := hF.1
  have hzr : Rooted G (v :: l).toFinset z := (mem_Dset.1 hzD).1
  obtain ⟨k, hk, hkD, hk1⟩ := mbound_exit (D := Dset G (v :: l) u)
    (fun k => armAt G (v :: l).toFinset (oforest G (v :: l)) z k) (depth G (v :: l).toFinset z)
    (by simpa [armAt] using hzD) (fun h => mbound_D_not_spine h (arm_end hpar hzr))
  obtain ⟨hstep, -⟩ := arm_step hpar hzr hk
  obtain ⟨-, -, hdk⟩ := arm_spec hpar hzr k hk.le
  obtain ⟨-, -, hdk1⟩ := arm_spec hpar hzr (k + 1) hk
  obtain ⟨p, hp⟩ : ∃ p, armAt G (v :: l).toFinset (oforest G (v :: l)) z (k + 1) = p := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', armAt G (v :: l).toFinset (oforest G (v :: l)) z k = x' := ⟨_, rfl⟩
  rw [hp] at hstep hk1 hdk1
  rw [hx'] at hstep hkD hdk
  have hobs : ∀ f ∈ fullChords G (v :: l) (oforest G (v :: l)), f ≠ e → x' ∈ f →
      Obstructed G (v :: l) (oforest G (v :: l)) e := fun f hf hfe hxf =>
    ⟨z, hze, k, hk.le, f, hf, hfe, by rw [hx']; exact hxf⟩
  by_cases hxu : x' = u
  · rw [hxu] at hstep
    by_cases hpv : p = v
    · rw [hpv] at hstep hdk1
      right; right; right
      have hOu : Own G (v :: l) u := (hF.2 u v hstep).2 (own_head hN hC)
      refine ⟨hstep, (arm_own hF hzr k hk.le).1 (by rw [hx', hxu]; exact hOu), ?_⟩
      rw [depth_of_mem (by simp : v ∈ (v :: l).toFinset)] at hdk1
      rw [show depth G (v :: l).toFinset z - 1 = k by omega, hx']
      exact hxu
    · have hpu : oforest G (v :: l) u ≠ some v := fun h =>
        hpv (Option.some.inj (hstep.symm.trans h))
      by_cases heq : e = s(u, v)
      · exact Or.inr (Or.inr (Or.inl ⟨hpu, heq⟩))
      · exact Or.inl (hobs _ (mbound_uv_chord hu huv hpar hpu) (Ne.symm heq)
          (by rw [hxu]; exact Sym2.mem_mk_left u v))
  · have hpx : (oforest G (v :: l) x').getD x' ∉ Dset G (v :: l) u := by
      rw [hstep, Option.getD_some]; exact hk1
    obtain ⟨hadj, hcD, hdc⟩ := hc x' hkD hxu
    have hf := mbound_cmem hpar hkD hcD hadj hdc hpx
    by_cases heq : e = s(x', c x')
    · exact Or.inr (Or.inl ⟨x', hkD, hxu, hpx, by omega, heq⟩)
    · exact Or.inl (hobs _ hf (Ne.symm heq) (Sym2.mem_mk_left _ _))

open Classical in
/-- **`oneSum = Σ_Φ w`** (forest.md §4: "These swaps and the unchanged chords give a bijection
between old and new chords"): the forest edges of `One` are replaced by their images under `φ`,
which have the same weight. -/
lemma mbound_decomp (hC : (v :: l).IsChain G.Adj) (hu : u ∉ v :: l) (huv : G.Adj u v)
    (c : V → V)
    (hc : ∀ x, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x (c x) ∧ c x ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset (c x) + 1 = depth G (v :: l).toFinset x) (d : ℕ) :
    oneSum G d (v :: l) u = ∑ e ∈ mboundPhi G v u l c, edgeSign G (v :: l).toFinset d e := by
  have hF : IsOwnForest G (v :: l) (oforest G (v :: l)) := oforest_spec hC
  have hpar := hF.1
  have hinter : (Aset G (u :: v :: l)).filter (OneIn (Dset G (v :: l) u)) ∩
      (Rset G (v :: l)).image (fe (oforest G (v :: l))) =
      (mboundS G v u l).image (fe (oforest G (v :: l))) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨heA, hone⟩, x, hxR, rfl⟩
      obtain ⟨p, hp, -, -⟩ := par_of_mem hpar hxR
      rw [fe_eq hp] at heA hone
      have hxp : x ∈ Dset G (v :: l) u ∧ p ∉ Dset G (v :: l) u := by
        rcases oneIn_mk.1 hone with h | ⟨hpD, hxD⟩
        · exact h
        · exact absurd (mbound_child huv hpar hp hpD) hxD
      refine ⟨x, mem_mboundS.2 ⟨hxp.1, by rw [hp, Option.getD_some]; exact hxp.2, ?_⟩, rfl⟩
      rw [hp, Option.getD_some]
      rintro ⟨h1, h2⟩
      rw [h1, h2, mbound_Aset_succ huv, Finset.mem_erase] at heA
      exact heA.1 rfl
    · rintro ⟨x, hxS, rfl⟩
      obtain ⟨hxD, hpD, hnuv⟩ := mem_mboundS.1 hxS
      have hxR := mbound_D_rset hxD
      obtain ⟨p, hp, -, -⟩ := par_of_mem hpar hxR
      rw [hp, Option.getD_some] at hpD hnuv
      refine ⟨⟨?_, ?_⟩, x, hxR, rfl⟩
      · have hA : fe (oforest G (v :: l)) x ∈ Aset G (v :: l) :=
          image_sub hpar (Finset.mem_image_of_mem _ hxR)
        rw [fe_eq hp] at hA
        rw [mbound_Aset_succ huv, Finset.mem_erase, fe_eq hp]
        refine ⟨fun h => ?_, hA⟩
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact hnuv ⟨h1, h2⟩
        · exact mbound_D_not_spine hxD (by rw [h1]; simp)
      · rw [fe_eq hp]; exact oneIn_mk.2 (Or.inl ⟨hxD, hpD⟩)
  have hinjfe : Set.InjOn (fe (oforest G (v :: l))) (mboundS G v u l : Set V) :=
    (fe_injOn hpar).mono (Finset.coe_subset.2 fun x hx => mbound_D_rset (mem_mboundS.1 hx).1)
  have hinjpsi : Set.InjOn (mboundPsi c u v) (mboundS G v u l : Set V) := by
    intro x hx x' hx' hxx
    have hxD := (mem_mboundS.1 (Finset.mem_coe.1 hx)).1
    have hxD' := (mem_mboundS.1 (Finset.mem_coe.1 hx')).1
    unfold mboundPsi at hxx
    by_cases hxu : x = u <;> by_cases hxu' : x' = u
    · rw [hxu, hxu']
    · exfalso
      rw [if_pos hxu, if_neg hxu'] at hxx
      obtain ⟨-, hcD, -⟩ := hc x' hxD' hxu'
      rcases Sym2.eq_iff.1 hxx with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact mbound_D_not_spine hcD (by rw [← h2]; simp)
      · exact mbound_D_not_spine hxD' (by rw [← h2]; simp)
    · exfalso
      rw [if_neg hxu, if_pos hxu'] at hxx
      obtain ⟨-, hcD, -⟩ := hc x hxD hxu
      rcases Sym2.eq_iff.1 hxx with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact mbound_D_not_spine hcD (by rw [h2]; simp)
      · exact mbound_D_not_spine hxD (by rw [h1]; simp)
    · rw [if_neg hxu, if_neg hxu'] at hxx
      obtain ⟨-, -, hd⟩ := hc x hxD hxu
      obtain ⟨-, -, hd'⟩ := hc x' hxD' hxu'
      rcases Sym2.eq_iff.1 hxx with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h1
      · rw [← h1] at hd'
        rw [h2] at hd
        omega
  have hsumS : ∑ e ∈ (mboundS G v u l).image (fe (oforest G (v :: l))),
      edgeSign G (v :: l).toFinset d e =
      ∑ e ∈ (mboundS G v u l).image (mboundPsi c u v), edgeSign G (v :: l).toFinset d e := by
    rw [Finset.sum_image hinjfe, Finset.sum_image hinjpsi]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxD := (mem_mboundS.1 hx).1
    rw [fe_edgeSign hpar d (mbound_D_rset hxD)]
    unfold mboundPsi
    by_cases hxu : x = u
    · rw [if_pos hxu, hxu]
      have h1 := (mbound_depth_u hu huv).2
      have h0 : depth G (v :: l).toFinset v = 0 := depth_of_mem (by simp)
      simp only [edgeSign, Sym2.lift_mk]
      congr 1
      omega
    · rw [if_neg hxu]
      obtain ⟨-, -, hdc⟩ := hc x hxD hxu
      simp only [edgeSign, Sym2.lift_mk]
      congr 1
      omega
  have hdisj : Disjoint ((Aset G (u :: v :: l)).filter (OneIn (Dset G (v :: l) u)) \
      (Rset G (v :: l)).image (fe (oforest G (v :: l))))
      ((mboundS G v u l).image (mboundPsi c u v)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_sdiff, Finset.mem_filter] at he1
    obtain ⟨⟨heA, hone⟩, -⟩ := he1
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 he2
    have hxD := (mem_mboundS.1 hxS).1
    unfold mboundPsi at heA hone
    by_cases hxu : x = u
    · rw [if_pos hxu, mbound_Aset_succ huv, Finset.mem_erase] at heA
      exact heA.1 rfl
    · rw [if_neg hxu] at hone
      obtain ⟨-, hcD, -⟩ := hc x hxD hxu
      rcases oneIn_mk.1 hone with ⟨-, h⟩ | ⟨-, h⟩
      · exact h hcD
      · exact h hxD
  unfold oneSum mboundPhi
  rw [Finset.sum_union hdisj, ← hsumS, ← hinter, add_comm, Finset.sum_inter_add_sum_sdiff]

open Classical in
/-- **`Φ ∖ B_j(u) ⊆ Excl`** (forest.md §4: "a nonexcluded affected chord … contributes to
`B_j(u)`"). -/
lemma mbound_left (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj) (hu : u ∉ v :: l)
    (huv : G.Adj u v) (c : V → V)
    (hc : ∀ x, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x (c x) ∧ c x ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset (c x) + 1 = depth G (v :: l).toFinset x)
    {e : Sym2 V} (he : e ∈ mboundPhi G v u l c)
    (hB : e ∉ (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u)) :
    e ∈ Excl G (v :: l) u := by
  have hF : IsOwnForest G (v :: l) (oforest G (v :: l)) := oforest_spec hC
  have hpar := hF.1
  unfold mboundPhi at he
  rcases Finset.mem_union.1 he with he | he
  · -- a chord of `One`
    rw [Finset.mem_sdiff, Finset.mem_filter] at he
    obtain ⟨⟨heA, hone⟩, himg⟩ := he
    rw [mbound_Aset_succ huv, Finset.mem_erase] at heA
    obtain ⟨hne, heA'⟩ := heA
    have hfc : e ∈ fullChords G (v :: l) (oforest G (v :: l)) := by
      rw [fullChords_eq hpar, Finset.mem_sdiff]; exact ⟨heA', himg⟩
    obtain ⟨x, y, rfl, hxD, hyD⟩ := hone
    unfold Excl
    rw [Finset.mem_filter]
    refine ⟨hfc, ⟨x, Sym2.mem_mk_left x y, hxD⟩, ?_⟩
    rcases mbound_arm hN hC hu huv c hc hxD (Sym2.mem_mk_left x y) with
      hob | ⟨x', hx'D, hx'u, -, -, heq⟩ | ⟨-, heq⟩ | ⟨-, hox, harm⟩
    · exact Or.inl hob
    · exfalso
      obtain ⟨-, hcD, -⟩ := hc x' hx'D hx'u
      rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hyD (by rw [h2]; exact hcD)
      · exact hyD (by rw [h2]; exact hx'D)
    · exact absurd heq hne
    · by_cases hoy : Own G (v :: l) y
      · right
        intro z hz
        rcases Sym2.mem_iff.1 hz with rfl | rfl
        · exact hox
        · exact hoy
      · exfalso
        apply hB
        rw [Finset.mem_filter]
        exact ⟨heA', x, y, rfl, hox, hoy, Or.inr ⟨mbound_D_not_spine hxD, harm⟩⟩
  · -- the image of a forest edge of `One`
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hxD, hpD, hnuv⟩ := mem_mboundS.1 hxS
    by_cases hxu : x = u
    · -- `φ{u, par u} = s(u, v)` lies in `B_j(u)`
      exfalso
      apply hB
      have hvX : v ∈ (v :: l).toFinset := by simp
      have huX : u ∉ (v :: l).toFinset := by rwa [List.mem_toFinset]
      rw [mboundPsi, if_pos hxu, Finset.mem_filter]
      refine ⟨?_, v, u, Sym2.eq_swap, own_head hN hC, ?_, Or.inl ⟨hvX, rfl⟩⟩
      · rw [mem_Aset]
        refine ⟨(mem_edgeSet G).2 huv, fun y hy => ?_, not_spine _ huX⟩
        rcases Sym2.mem_iff.1 hy with rfl | rfl
        · exact rooted_of_adj huv (rooted_of_mem hvX)
        · exact rooted_of_mem hvX
      · rw [mbound_own_u hN hC hu huv]
        intro h
        apply hnuv
        refine ⟨hxu, ?_⟩
        rw [hxu, h, Option.getD_some]
    · -- `φ{x, par x} = s(x, c x)` for a top `x`
      rw [mboundPsi, if_neg hxu] at hB ⊢
      obtain ⟨hadj, hcD, hdc⟩ := hc x hxD hxu
      have hfc := mbound_cmem hpar hxD hcD hadj hdc hpD
      unfold Excl
      rw [Finset.mem_filter]
      refine ⟨hfc, ⟨x, Sym2.mem_mk_left _ _, hxD⟩, ?_⟩
      rcases mbound_arm hN hC hu huv c hc hcD (Sym2.mem_mk_right _ _) with
        hob | ⟨x', hx'D, hx'u, -, hdx', heq⟩ | ⟨-, heq⟩ | ⟨-, hoc, harm⟩
      · exact Or.inl hob
      · exfalso
        obtain ⟨-, -, hdc'⟩ := hc x' hx'D hx'u
        rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, h2⟩
        · rw [← h1] at hdx'
          omega
        · rw [h2] at hdc
          rw [← h1] at hdc'
          omega
      · exfalso
        rcases Sym2.eq_iff.1 heq with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hxu h1
        · exact mbound_D_not_spine hxD (by rw [h1]; simp)
      · by_cases hox : Own G (v :: l) x
        · right
          intro z hz
          rcases Sym2.mem_iff.1 hz with rfl | rfl
          · exact hox
          · exact hoc
        · exfalso
          apply hB
          rw [Finset.mem_filter]
          have hA : s(x, c x) ∈ Aset G (v :: l) := by
            rw [fullChords_eq hpar, Finset.mem_sdiff] at hfc; exact hfc.1
          exact ⟨hA, c x, x, Sym2.eq_swap, hoc, hox, Or.inr ⟨mbound_D_not_spine hcD, harm⟩⟩

open Classical in
/-- **`B_j(u) ∖ Φ ⊆ Excl`** (forest.md §4: "a nonexcluded swapped chord contributes to
`B_j(u)`"). -/
lemma mbound_right (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj) (hu : u ∉ v :: l)
    (huv : G.Adj u v) (c : V → V)
    (hc : ∀ x, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x (c x) ∧ c x ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset (c x) + 1 = depth G (v :: l).toFinset x)
    {e : Sym2 V} (hB : e ∈ (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u))
    (he : e ∉ mboundPhi G v u l c) : e ∈ Excl G (v :: l) u := by
  have hF : IsOwnForest G (v :: l) (oforest G (v :: l)) := oforest_spec hC
  have hpar := hF.1
  rw [Finset.mem_filter] at hB
  obtain ⟨heA, x, y, rfl, hox, hoy, hcase⟩ := hB
  have himg : s(x, y) ∉ (Rset G (v :: l)).image (fe (oforest G (v :: l))) := by
    intro h
    obtain ⟨z, hzR, hz⟩ := Finset.mem_image.1 h
    exact mbound_not_fe hF hzR hz hox hoy
  have hfc : s(x, y) ∈ fullChords G (v :: l) (oforest G (v :: l)) := by
    rw [fullChords_eq hpar, Finset.mem_sdiff]; exact ⟨heA, himg⟩
  have hPhiS : ∀ z ∈ mboundS G v u l, mboundPsi c u v z ∈ mboundPhi G v u l c := fun z hz =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  rcases hcase with ⟨hxl, hyu⟩ | ⟨hxl, harm⟩
  · -- `e = s(v, u)` with `u` not owned: it is `φ{u, par u}`
    exfalso
    have hxv := own_mem_head hN hox hxl
    rw [hxv, hyu] at he
    rw [hyu] at hoy
    apply he
    have huD := mbound_u_mem hu huv
    obtain ⟨p, hp, -, -⟩ := par_of_mem hpar (mbound_D_rset huD)
    have huS : u ∈ mboundS G v u l := by
      refine mem_mboundS.2 ⟨huD, ?_, ?_⟩ <;> rw [hp, Option.getD_some]
      · exact fun h => mbound_D_not_spine h (mbound_par_u hpar hu huv hp)
      · rintro ⟨-, hpv⟩
        apply hoy
        rw [mbound_own_u hN hC hu huv, hp, hpv]
    have := hPhiS u huS
    rw [mboundPsi, if_pos rfl] at this
    rw [Sym2.eq_swap]
    exact this
  · -- the arm of the owned end `x` passes `u` at depth `1`
    have hxr : Rooted G (v :: l).toFinset x := (mem_Aset.1 heA).2.1 x (Sym2.mem_mk_left x y)
    have hdx : 1 ≤ depth G (v :: l).toFinset x := by
      by_contra h
      exact hxl (mem_of_depth_zero hxr (by omega))
    have hxD : x ∈ Dset G (v :: l) u :=
      mbound_arm_D huv hpar hxr (depth G (v :: l).toFinset x - 1) (by omega)
        (by rw [harm]; exact mbound_u_mem hu huv)
    have hOu : Own G (v :: l) u := by
      rw [← harm]; exact (arm_own hF hxr _ (by omega)).2 hox
    have hpu : oforest G (v :: l) u = some v := (mbound_own_u hN hC hu huv).1 hOu
    unfold Excl
    rw [Finset.mem_filter]
    refine ⟨hfc, ⟨x, Sym2.mem_mk_left x y, hxD⟩, ?_⟩
    by_cases hyD : y ∈ Dset G (v :: l) u
    · rcases mbound_arm hN hC hu huv c hc hyD (Sym2.mem_mk_right x y) with
        hob | ⟨x', hx'D, hx'u, hpx', -, heq⟩ | ⟨hne, -⟩ | ⟨-, hoy', -⟩
      · exact Or.inl hob
      · exfalso
        apply he
        have hx'S : x' ∈ mboundS G v u l := mem_mboundS.2 ⟨hx'D, hpx', fun h => hx'u h.1⟩
        have := hPhiS x' hx'S
        rw [mboundPsi, if_neg hx'u] at this
        rw [heq]
        exact this
      · exact absurd hpu hne
      · exact absurd hoy' hoy
    · exfalso
      apply he
      apply Finset.mem_union_left
      rw [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨⟨?_, oneIn_mk.2 (Or.inl ⟨hxD, hyD⟩)⟩, himg⟩
      rw [mbound_Aset_succ huv, Finset.mem_erase]
      refine ⟨fun h => ?_, heA⟩
      apply himg
      rw [h]
      exact Finset.mem_image.2 ⟨u, mbound_D_rset (mbound_u_mem hu huv), fe_eq hpu⟩

end mbound_aux

set_option linter.unusedVariables false in
/-- **[MBOUND]** (F12), first line. forest.md §4: "These swaps and the unchanged chords give a
bijection between old and new chords … a nonexcluded affected chord … contributes to `B_j(u)` … a
nonexcluded swapped chord contributes to `B_j(u)`". -/
theorem mbound {d : ℕ} (hd : 2 ≤ d) : core_of_f10_aux.MBoundStmt d := by
  intro V _ _ G v u l hN hC hu huv
  classical
  have hex : ∀ x, ∃ y, x ∈ Dset G (v :: l) u → x ≠ u →
      G.Adj x y ∧ y ∈ Dset G (v :: l) u ∧
        depth G (v :: l).toFinset y + 1 = depth G (v :: l).toFinset x := fun x => by
    by_cases h : x ∈ Dset G (v :: l) u ∧ x ≠ u
    · obtain ⟨y, hy⟩ := mbound_top huv h.1 h.2
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hex
  rw [mbound_decomp hC hu huv c hc d]
  unfold Bv
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  have h1 : ∑ e ∈ mboundPhi G v u l c \
        (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u),
        |edgeSign G (v :: l).toFinset d e| ≤ rraw G d (v :: l) u := by
    unfold rraw
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => abs_nonneg _)
    rw [Finset.mem_sdiff] at he
    exact mbound_left hN hC hu huv c hc he.1 he.2
  have h2 : ∑ e ∈ (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u) \
        mboundPhi G v u l c,
        |edgeSign G (v :: l).toFinset d e| ≤ rraw G d (v :: l) u := by
    unfold rraw
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => abs_nonneg _)
    rw [Finset.mem_sdiff] at he
    exact mbound_right hN hC hu huv c hc he.1 he.2
  have h1' := (Finset.abs_sum_le_sum_abs _ _).trans h1
  have h2' := (Finset.abs_sum_le_sum_abs _ _).trans h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (∑ e ∈ mboundPhi G v u l c \
        (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u),
        edgeSign G (v :: l).toFinset d e),
      le_abs_self (∑ e ∈ (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u) \
        mboundPhi G v u l c, edgeSign G (v :: l).toFinset d e)]
  · linarith [le_abs_self (∑ e ∈ mboundPhi G v u l c \
        (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u),
        edgeSign G (v :: l).toFinset d e),
      neg_abs_le (∑ e ∈ (Aset G (v :: l)).filter (IsFirst G (v :: l) (oforest G (v :: l)) u) \
        mboundPhi G v u l c, edgeSign G (v :: l).toFinset d e)]

end N

/-- The frozen statement of `mbound` under the name requested by the workflow. -/
theorem mbound_proof {d : ℕ} (hd : 2 ≤ d) : N.core_of_f10_aux.MBoundStmt d :=
  N.mbound hd

end SCForest
end CritFPTAS
