import CritFPTAS.CA1V2_P7K_S4_c_Flip

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: declared sets). An uncovered physical demand
avoids the declared sets of the other parts and of every preceding stretch

cover.md:30–32: "Require each scalar demand to draw one arrow at its tag to a **different**
declared set containing that tag. If there is no such set, the exact integral is zero". An
uncovered demand (`Uncov`) has no landing, so its tag lies in no face of a declaration it may
land in (`uncov_not_tag`, `D4.land`, CA1V2_D4.lean:563): the terminal declarations of the other
parts (their marks differ, `tmark_inj`) and the stretch declarations of all parts, including its
own (`D.str = true`). Concretely (`D4.rowFaces`, `D4.stretchFaces`, CA1V2_D4.lean:467–509):

* `other_fore`: `y ∉ N₁[v_k]` at every forecast pivot `k` of another part;
* `other_leg`: `y` avoids the balls of radius `D₀ = Dc − 1` around every prefix end of every leg
  of every output row of another part;
* `stretch_vertex`, `stretch_strSet`: `y` avoids the backbone `v_k` and `strSet D₀ v k (k+1)` for
  `k` in every preceding stretch.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Cover
variable {L : Plan d} {x : Instc d} {w : Word d x.t}

theorem physical_mem_set {S : Finset x.V} {y : x.V} :
    D4.physical y ∈ D4.physicalSet S ↔ y ∈ S := by
  unfold D4.physicalSet D4.physical
  constructor
  · intro h
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq, and_true] at hzy
    exact hzy ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨y, h, rfl⟩

/-- **An uncovered tag lies in no face of an admissible declaration.** -/
theorem uncov_not_tag {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {a : Key x.V}
    (hU : Uncov L x w e I q a) {D : D4.Declaration x.V} (hD : D ∈ decls L x w e)
    (hg : q.2.wd ≠ D.owner ∨ D.str = true) {f : D4.Face x.V} (hf : f ∈ D.faces) :
    a ∉ f.tags := fun ha => land_ne_none hg ⟨f, hf, ha⟩ (hU.2.2.2.2 D hD)

/-- The faces of the rows of another part. -/
theorem other_rowFace {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {a : Key x.V}
    (hU : Uncov L x w e I q a) {J : Part d x.t} (hJ : J ∈ e)
    (hwd : q.2.wd ≠ J.recd.base.tmark) {u : WWord d} (ht : D4.terminal J.hist = .wd u)
    {q' : D4.Inc d} (hq' : q' ∈ D4.rows J.recd) {f : D4.Face x.V}
    (hf : f ∈ D4.rowFaces L x w q') : a ∉ f.tags := by
  obtain ⟨D, hD, hDo, -, hDf⟩ := term_decl_mem (L := L) (w := w) ht J.recd
  refine uncov_not_tag hU (decl_mem_decls hJ hD) (.inl (hDo ▸ hwd)) ?_
  rw [hDf]
  exact face_terminal hq' hf

/-- **Forecast of another part**: `y ∉ N₁[v_k]` (CA1V2_D4.lean:476). -/
theorem other_fore {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L x w e I q (D4.physical y)) {J : Part d x.t} (hJ : J ∈ e)
    (hwd : q.2.wd ≠ J.recd.base.tmark) {u : WWord d} (ht : D4.terminal J.hist = .wd u)
    {q' : D4.Inc d} (hq' : q' ∈ D4.rows J.recd) (hc : q'.1.ch = .fore) :
    y ∉ SC.Cover.declBalls x.P.GS 1 [SCB25.bareVtx x.P w q'.1.pos] := by
  intro hy
  have hf : (⟨D4.physicalSet (SC.Cover.declBalls x.P.GS 1 [SCB25.bareVtx x.P w q'.1.pos]),
      q'.1.pos, false, false, some q'.2.rid, [vEnc (SCB25.bareVtx x.P w q'.1.pos)]⟩ : D4.Face x.V) ∈
      D4.rowFaces L x w q' := by
    unfold D4.rowFaces
    simp [hc, ConcreteC.vDec_vEnc]
  exact other_rowFace hU hJ hwd ht hq' hf (physical_mem_set.mpr hy)

/-- **Legs of an output row of another part**: `y` avoids the balls of radius `Dc − 1` around
the prefix ends (CA1V2_D4.lean:478). -/
theorem other_leg {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L x w e I q (D4.physical y)) {J : Part d x.t} (hJ : J ∈ e)
    (hwd : q.2.wd ≠ J.recd.base.tmark) {u : WWord d} (ht : D4.terminal J.hist = .wd u)
    {q' : D4.Inc d} (hq' : q' ∈ D4.rows J.recd) (hc : q'.1.ch ≠ .fore ∧ q'.1.ch ≠ .stop)
    {path : List x.V} (hpath : path.map vEnc ∈ q'.1.legs) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ path.length) :
    y ∉ SC.Cover.declBalls x.P.GS (L.block.Dc - 1) [(path.take k).getLast?.getD x.P.root] := by
  intro hy
  have hne : path.take k ≠ [] := by
    intro h0
    rcases List.take_eq_nil_iff.mp h0 with h | h
    · omega
    · simp [h] at hk2
      omega
  have hlast : (((path.map vEnc).take k).getLast?.map (vDec x.P)) = (path.take k).getLast? := by
    rw [← List.map_take, List.getLast?_map, Option.map_map]
    have : vDec x.P ∘ vEnc = id := funext fun v => ConcreteC.vDec_vEnc x.P v
    rw [this]
    simp
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hne (List.getLast?_eq_none_iff.mp h))
  have hf : (⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1) [v]),
      q'.1.pos, false, false, some q'.2.rid, (path.map vEnc).take k⟩ : D4.Face x.V) ∈
      D4.rowFaces L x w q' := by
    unfold D4.rowFaces
    have hrest : ∀ r : RowD, r = q'.1 → r.ch ≠ .fore → r.ch ≠ .stop →
        (⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1) [v]),
          q'.1.pos, false, false, some q'.2.rid, (path.map vEnc).take k⟩ : D4.Face x.V) ∈
        (r.legs.flatMap fun path =>
          (List.range' 1 path.length).map fun k =>
            (⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1)
                [((path.take k).getLast?.map (vDec x.P)).getD (SCB25.bareVtx x.P w r.pos)]),
              r.pos, false, false, some q'.2.rid, path.take k⟩ : D4.Face x.V)) := by
      intro r hr _ _
      subst hr
      refine List.mem_flatMap.mpr ⟨path.map vEnc, hpath, List.mem_map.mpr ⟨k, ?_, ?_⟩⟩
      · rw [List.mem_range'_1]
        simp only [List.length_map]
        omega
      · rw [hlast, hv]
        rfl
    rcases hch : q'.1.ch with _ | _ | _ | _ | _
    · exact absurd hch hc.1
    · exact absurd hch hc.2
    all_goals
      simp only [hch]
      exact List.mem_append_left _ (hrest q'.1 rfl (by rw [hch]; intro h; cases h)
        (by rw [hch]; intro h; cases h))
  rw [show (path.take k).getLast?.getD x.P.root = v by rw [hv]; rfl] at hy
  exact other_rowFace hU hJ hwd ht hq' hf (physical_mem_set.mpr hy)

/-- The stretch declaration of a part with a nonempty stretch (CA1V2_D4.lean:529). -/
theorem stretch_decl_mem {h : Replay d x.t} {I : IRec2 d} {i₁ : ℕ} {rest : List ℕ}
    (hs : I.base.strPiv = i₁ :: rest) :
    ∃ D ∈ D4.declarations L x w h I, D.str = true ∧
      D.faces = D4.stretchFaces L x w ((firstOfWord I.rx I.base.tmark).map (·.rid)) i₁
        I.base.tmark := by
  refine ⟨⟨I.base.tmark, Nat.pair I.base.tmark 0, decide (I.base.tkind = .wall), true,
    [0, i₁, I.base.tmark],
    D4.stretchFaces L x w ((firstOfWord I.rx I.base.tmark).map (·.rid)) i₁ I.base.tmark, ∅⟩,
    ?_, rfl, rfl⟩
  unfold D4.declarations
  simp only [hs]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- **Every preceding stretch**: `y` is no backbone vertex of the stretch. -/
theorem stretch_vertex {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L x w e I q (D4.physical y)) {J : Part d x.t} (hJ : J ∈ e) {i₁ : ℕ}
    {rest : List ℕ} (hs : J.recd.base.strPiv = i₁ :: rest) {k : ℕ} (hk1 : i₁ ≤ k)
    (hk2 : k ≤ J.recd.base.tmark) : y ≠ SCB25.bareVtx x.P w k := by
  obtain ⟨D, hD, hDs, hDf⟩ := stretch_decl_mem (L := L) (w := w) (h := J.hist) hs
  intro hy
  have hf : (⟨D4.physicalSet {SCB25.bareVtx x.P w k}, k, true, false,
      (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid), []⟩ : D4.Face x.V) ∈ D.faces := by
    rw [hDf]
    unfold D4.stretchFaces
    refine List.mem_append_left _ (List.mem_map.mpr ⟨k, ?_, rfl⟩)
    rw [List.mem_range'_1]
    omega
  exact uncov_not_tag hU (decl_mem_decls hJ hD) (.inr hDs) hf
    (physical_mem_set.mpr (by rw [hy]; exact Finset.mem_singleton_self _))

/-- **Every preceding stretch**: `y` avoids the side routes of the stretch. -/
theorem stretch_strSet {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L x w e I q (D4.physical y)) {J : Part d x.t} (hJ : J ∈ e) {i₁ : ℕ}
    {rest : List ℕ} (hs : J.recd.base.strPiv = i₁ :: rest) {k : ℕ} (hk1 : i₁ ≤ k)
    (hk2 : k < J.recd.base.tmark) :
    y ∉ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1) := by
  obtain ⟨D, hD, hDs, hDf⟩ := stretch_decl_mem (L := L) (w := w) (h := J.hist) hs
  intro hy
  have hf : (⟨D4.physicalSet (SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)),
      k, true, false, (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid), []⟩ : D4.Face x.V) ∈
      D.faces := by
    rw [hDf]
    unfold D4.stretchFaces
    refine List.mem_append_right _ (List.mem_map.mpr ⟨k, ?_, rfl⟩)
    rw [List.mem_range'_1]
    omega
  exact uncov_not_tag hU (decl_mem_decls hJ hD) (.inr hDs) hf (physical_mem_set.mpr hy)

/-- A union of consecutive stretch sets covers the stretch set of the union. -/
theorem strSet_sub {G : SimpleGraph x.V} [DecidableRel G.Adj] {D₀ : ℕ} {v : ℕ → x.V} {i j : ℕ}
    (hij : i < j) {y : x.V} (hy : y ∈ SC.Cover.strSet G D₀ v i j) :
    ∃ k, i ≤ k ∧ k < j ∧ y ∈ SC.Cover.strSet G D₀ v k (k + 1) := by
  unfold SC.Cover.strSet at hy ⊢
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    rw [List.mem_range'_1] at hk
    by_cases hkj : k < j
    · refine ⟨k, hk.1, hkj, Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)⟩
      exact List.mem_map.mpr ⟨k, by rw [List.mem_range'_1]; omega, rfl⟩
    · refine ⟨j - 1, by omega, by omega, Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)⟩
      refine List.mem_map.mpr ⟨k, ?_, rfl⟩
      rw [List.mem_range'_1]
      omega
  · obtain ⟨k, hk, hyk⟩ := Finset.mem_biUnion.mp hy
    rw [Finset.mem_Ico] at hk
    refine ⟨k, hk.1, hk.2, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, ?_, hyk⟩)⟩
    rw [Finset.mem_Ico]
    omega

end Cover

end CritFPTAS.CA1V2J.P7K.S4c
end
