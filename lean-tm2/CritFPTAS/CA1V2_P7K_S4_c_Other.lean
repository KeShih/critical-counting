import CritFPTAS.CA1V2_P7K_S4_c_Cover
import CritFPTAS.CA1V2_P7K_S4_c_Leaves
import CritFPTAS.CA1V2_P7_alt_agy_TreeLoc
import CritFPTAS.CA1V2_P7K_S4_a

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: the output rows of the other parts)

projection.md:122 (§4): "a coefficient with heat-bath site `z` and any tested terminal uses,
outside inactive pins, the issuing pivot and a fixed-width tree neighborhood of the route to `z`".
For an output row of another part every spin read by its heat-bath values (`heat_local`) is

* the issuing pivot, the node, its parent and its children: within distance one of the arm;
* a position of `SC.Proj.k3Nb`: within `Blast ≤ Dc − 1` of the arm (agy `k3Nb_in_declBalls`,
  CA1V2_P7_alt_agy_TreeLoc.lean:302);
* a pin of a promoted tree: inactive or adjacent to the heat-bath node (`leaves_inactive_forced`).

All of these avoid an active uncovered site `y`, which lies in no ball of radius `Dc − 1` around
the arm (`other_leg`). Hence the depth values of the row do not read `σ_y` (`other_out_depth`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Geo
variable (x : Instc d)

theorem mem_declBalls1 {r : ℕ} {c y : x.V} :
    y ∈ SC.Cover.declBalls x.P.GS r [c] ↔ x.P.GS.edist c y ≤ r := by
  unfold SC.Cover.declBalls
  simp [SCArms.N.geo_cnt_mem_ball]

theorem sigTD_insert {D : D8.SlotD x.V d} (σ : Finset x.V) {y : x.V} {γ : SC.Proj.Pos (d - 1)}
    (h : CompT11.layLab D.c γ ≠ some y) : D8.sigTD D (insert y σ) γ = D8.sigTD D σ γ := by
  unfold D8.sigTD SC.Proj.pullS
  cases hl : CompT11.layLab D.c γ with
  | none => rfl
  | some v =>
    have hv : v ≠ y := fun hv => h (by rw [hl, hv])
    simp [hv]

theorem shortAt_false {n : ℕ} (b : ℕ) : ∀ t : Probe2Layout.PTree n,
    SC.Proj.shortAt b t (fun _ => false) = t
  | .leaf => rfl
  | .node c => by
    simp only [SC.Proj.shortAt, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext i
    exact shortAt_false b (c i)

theorem stopRootsOK_false {n : ℕ} (L b : ℕ) (T0 : Probe2Layout.PTree n) :
    SCShort.StopRootsOK L b T0 (fun _ => false) := by
  intro r hr
  cases hr

/-- The arm of a node: the pivot, then the labels of the prefixes of the node. -/
theorem armOf_prefix {pre : x.V} {lab : SC.Proj.Pos (d - 1) → Option x.V} {z : SC.Proj.Pos (d - 1)}
    {A : List x.V} (hA : SCShort.armOf pre lab z = some A) :
    A.head? = some pre ∧ A.length = z.length + 2 ∧
      ∀ r, r <+: z → ∃ vr, lab r = some vr ∧ (A.take (r.length + 2)).getLast?.getD pre = vr := by
  unfold SCShort.armOf at hA
  dsimp only at hA
  cases hmap : ((List.range (z.length + 1)).map (fun k => lab (z.take k))).mapM id with
  | none => rw [hmap] at hA; simp at hA
  | some vs =>
    rw [hmap] at hA
    cases hA
    have hvs := S4.mapM_some hmap
    have hlen : vs.length = z.length + 1 := by
      have := congrArg List.length hvs
      simpa using this.symm
    refine ⟨rfl, by simp [hlen], fun r hr => ?_⟩
    have hrl : r.length ≤ z.length := hr.length_le
    have htake : z.take r.length = r := by
      obtain ⟨t, rfl⟩ := hr
      simp
    have hget : ((List.range (z.length + 1)).map (fun k => lab (z.take k)))[r.length]? =
        (vs.map some)[r.length]? := by rw [hvs]
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, htake,
      List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some] at hget
    refine ⟨vs[r.length]'(by omega), Option.some.inj hget, ?_⟩
    rw [List.getLast?_eq_getElem?, List.length_take_of_le (by simp; omega)]
    simp [List.getElem?_take_of_lt (by omega : r.length + 1 < r.length + 2),
      List.getElem?_eq_getElem (by omega : r.length < vs.length)]

/-- The arm data of a node whose arm is the main leg of a row. -/
theorem arm_main {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)} {r : RowD}
    (h : D8.arm x D z = some (D4.mainLeg r)) :
    ∃ A, SCShort.armOf D.u (CompT11.layLab D.c) z = some A ∧ A.map vEnc ∈ r.legs := by
  unfold D8.arm at h
  obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp h
  refine ⟨A, hA, ?_⟩
  obtain ⟨hhd, -, -⟩ := armOf_prefix x hA
  have hne : A ≠ [] := fun h0 => by simp [h0] at hhd
  unfold D4.mainLeg at hAe
  cases hl : r.legs with
  | nil =>
    rw [hl] at hAe
    simp at hAe
    exact absurd hAe hne
  | cons l ls =>
    rw [hl] at hAe
    simp only [List.head?_cons, Option.getD_some] at hAe
    rw [hAe]
    exact List.mem_cons_self

/-- A node of a layout of a slot comes from an active cut (CA1V2_D6.lean:440). -/
theorem slot_live (hd : 2 ≤ d) (w : Word d x.t) (hw : x.P.live w) (K : PhiConst2)
    (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d) {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.layout x K (D8.slot x w i n) s)) :
    ∃ j s₀ u₀, D6.physical x w i = some (j, s₀) ∧ D4.slotRoot x w j s₀ = some u₀ ∧
      x.P.GS.Adj (D6.vertex x w j) u₀ ∧ D6.weight x w i (some (j, s₀)) ≠ 1 ∧ 1 ≤ n ∧ j ≤ x.t := by
  have hzT0 : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) := by
    cases s with
    | none => exact hz
    | some sv => exact (P7.altAgy.allPos_shortAt_sub K.bblk sv.1 (D8.T0D (D8.slot x w i n))).1 hz
  have hS : ∀ T : SCCutsPre.Cut x.V d, T.S = ∅ →
      (D8.slot x w i n).c = D8.cutC x.P T → False := by
    intro T hT hc
    have hS0 : (D8.slot x w i n).c.S = ∅ := by rw [hc]; exact P7.altAgy.cutC_S_empty x hd hT
    have hleaf : D8.T0D (D8.slot x w i n) = Probe2Layout.PTree.leaf := by
      unfold D8.T0D CompT11.layT
      simp [CompT11.treeOf, hS0]
    rw [hleaf] at hzT0
    simp [SC.Proj.nodes] at hzT0
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n) := rfl
  cases hph : D6.physical x w i with
  | none =>
    exfalso
    rw [hph] at hDc
    exact hS _ (by simp [D6.cut, D6.pin, SCLevels.truncCut]) hDc
  | some a =>
    obtain ⟨j, s₀⟩ := a
    rw [hph] at hDc
    by_cases hW : D6.weight x w i (some (j, s₀)) = 1
    · exfalso
      exact hS _ (by simp [D6.cut, hW, D6.pin, SCLevels.truncCut]) hDc
    cases hroot : D4.slotRoot x w j s₀ with
    | none =>
      exfalso
      exact hW (by simp [D6.weight, hroot])
    | some u₀ =>
      have hn : 1 ≤ n := by
        by_contra hn0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hS _ (by simp [SCLevels.truncCut]) hDc
      have hjt : j ≤ x.t := by
        cases i with
        | inr q =>
          simp only [D6.physical, Option.some.injEq, Prod.mk.injEq] at hph
          rw [← hph.1]
          exact Nat.le_of_lt_succ q.1.isLt
        | inl q =>
          simp only [D6.physical, D6.request] at hph
          split_ifs at hph with h1
          all_goals first | (cases hph; done) | skip
          obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp hph
          split_ifs at hk
          all_goals first | (cases hk; done) | skip
          simp only [Option.some.injEq, Prod.mk.injEq] at hk
          omega
      have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
      have hvS : D6.vertex x w j ∈ x.P.S := hbare.1 j hjt
      have hadj : x.P.GS.Adj (D6.vertex x w j) u₀ := by
        unfold D4.slotRoot at hroot
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hroot
        obtain ⟨u', hu', hu⟩ := hroot
        split_ifs at hu with huS
        cases hu
        exact ⟨(x.P.slot_adj _ _ _ _ hu').1, hvS, huS⟩
      exact ⟨j, s₀, u₀, rfl, hroot, hadj, hW, hn, hjt⟩

theorem previous_facts (w : Word d x.t) (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) :
    (D6.previous x w j = none → D6.vertex x w j = x.P.root) ∧
      (∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j)) := by
  have hbare := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  refine ⟨fun h => ?_, fun v' h => ?_⟩
  · unfold D6.previous at h
    split_ifs at h with h0
    · subst h0
      exact SCB25.bareVtx_zero x.P w
  · unfold D6.previous at h
    split_ifs at h with h0
    obtain rfl := Option.some.inj h
    have := hbare.2.1 (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    exact this.1

/-- A dart with a nonzero promotion slope has a fractional promotion probability. -/
theorem hProm_frac_of_deriv {K : PhiConst2} (hK : K.Ok) (hK' : K.hProm = SC.Phi.N2.hStep)
    {t : ℝ} (h : deriv K.hProm (max 0 (min 1 t)) ≠ 0) : K.hProm t ≠ 0 ∧ K.hProm t ≠ 1 := by
  have hb : ∀ v, 0 ≤ K.hProm v ∧ K.hProm v ≤ 1 := hK.2.2.2.2.2.2.2.1
  have hcl : K.hProm (max 0 (min 1 t)) = K.hProm t := by rw [hK']; exact S4.hStep_clamp t
  refine ⟨fun h0 => h ?_, fun h1 => h ?_⟩
  · apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall fun v => by rw [hcl, h0]; exact (hb v).1
  · apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall fun v => by rw [hcl, h1]; exact (hb v).2

end Geo

/-! ## Heat-bath values of another part -/

section Heat
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- **The heat-bath values of an output row of another part do not read `σ_y`.** -/
theorem other_heat (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hw : x.P.live w)
    {i : D6.Index d x.t} {n : ℕ} {s : D8.Deform d}
    (hs : ∀ sp v, s = some (sp, v) →
      SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (D8.T0D (D8.slot x w i n)) sp)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) s))
    {r : RowD} (harm : D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r))
    {y : x.V} (σ : Finset x.V) (u : D8.Dart x → ℝ) (st0 : (D6.hidden x L p).toV2.St → Bool)
    (hact : y ∈ Hid2.act (D7.PS x) (D6.Grid L p x).hProm u)
    (hstat : Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u st0 ≠ 0)
    (hball : ∀ path : List x.V, path.map vEnc ∈ r.legs → ∀ k, 1 ≤ k → k ≤ path.length →
      y ∉ SC.Cover.declBalls x.P.GS ((D6.Grid L p x).Dc - 1) [(path.take k).getLast?.getD x.P.root])
    (pm' : D8.Dart x → Bool)
    (hpm' : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 →
      pm' q ≠ D6.promote x w (D6.statusOf x (D6.hidden x L p) st0) (D6.physical x w i) q.1 q.2 →
      (D6.Grid L p x).hProm (u q) ≠ 0 ∧ (D6.Grid L p x).hProm (u q) ≠ 1) (g : Option ℕ) :
    D8.heat x (D6.Grid L p x) (D8.slot x w i n) s
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) (insert y σ) g z pm' =
      D8.heat x (D6.Grid L p x) (D8.slot x w i n) s
        (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) σ g z pm' := by
  set K := D6.Grid L p x with hKdef
  set D := D8.slot x w i n with hDdef
  obtain ⟨j, s₀, u₀, hphys, hroot, hadj, hW, hn, hjt⟩ := slot_live x hd w hw K i n s hz
  obtain ⟨hDu, hcut, -, hbal, hreal⟩ := P7.altAgy.slot_geom x w hd i hphys hroot hadj hW hn
  obtain ⟨hpre, hpre_adj⟩ := previous_facts x w hw hjt
  obtain ⟨A, hA, hAl⟩ := arm_main x harm
  obtain ⟨hAh, hAlen, hApre⟩ := armOf_prefix x hA
  have hDc : 1 ≤ K.Dc - 1 := by
    have h1 := hK.cover
    have h2 : Probe2Layout.Blast K.Lblk K.bblk ≤ K.Blast := hK.2.2.1
    unfold Probe2Layout.Blast at h2
    omega
  -- the balls of the arm
  have hballA : ∀ k, 1 ≤ k → k ≤ A.length →
      y ∉ SC.Cover.declBalls x.P.GS (K.Dc - 1) [(A.take k).getLast?.getD D.u] := by
    intro k hk1 hk2 hy
    have hne : A.take k ≠ [] := by
      intro h0
      rcases List.take_eq_nil_iff.mp h0 with h | h
      · omega
      · simp [h] at hk2; omega
    have hgd : (A.take k).getLast?.getD D.u = (A.take k).getLast?.getD x.P.root := by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun h => hne (List.getLast?_eq_none_iff.mp h))
      rw [hv]; rfl
    exact hball A hAl k hk1 hk2 (hgd ▸ hy)
  have hnear : ∀ {c v : x.V} (k : ℕ), 1 ≤ k → k ≤ A.length → (A.take k).getLast?.getD D.u = c →
      x.P.GS.edist c v ≤ 1 → v ≠ y := by
    intro c v k hk1 hk2 hc hcv hvy
    apply hballA k hk1 hk2
    rw [hc, mem_declBalls1, ← hvy]
    exact hcv.trans (by exact_mod_cast hDc)
  have hnode : ∀ {r' : SC.Proj.Pos (d - 1)}, r' <+: z → ∀ v, CompT11.layLab D.c r' = some v →
      v ≠ y := by
    intro r' hr' v hv
    obtain ⟨vr, hvr, hget⟩ := hApre r' hr'
    rw [hv] at hvr
    obtain rfl := Option.some.inj hvr
    exact hnear (r'.length + 2) (by omega) (by have := hr'.length_le; omega) hget (by simp)
  have hlabz : ∃ vz, CompT11.layLab D.c z = some vz ∧
      (A.take (z.length + 2)).getLast?.getD D.u = vz := hApre z (List.prefix_refl z)
  obtain ⟨vz, hvz, hvzA⟩ := hlabz
  have hzT0 : z ∈ SC.Proj.nodes (D8.T0D D) := by
    cases s with
    | none => exact hz
    | some sv => exact (P7.altAgy.allPos_shortAt_sub K.bblk sv.1 (D8.T0D D)).1 hz
  have hyAdj : ∀ {v : x.V}, x.P.GS.Adj v vz → v ≠ y := by
    intro v hv
    refine hnear (z.length + 2) (by omega) (by omega) hvzA ?_
    exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hv.symm .nil) |>.trans (by simp)
  have hM1 : ∀ γ ∈ D8.terminals x K D s ∪ D8.terminals x K D none,
      (CompT11.layLab D.c γ).isSome := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h1 | h1 <;> exact (Finset.mem_filter.mp h1).2
  have hleaf : ∀ e : D8.Deform d, (e = s ∨ e = none) →
      ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x K D e)
        (stH x K D (D8.terminals x K D s) z pm')), CompT11.layLab D.c γ ≠ some y := by
    intro e he γ hγ hl
    have hM2 : D8.terminals x K D e ⊆ D8.terminals x K D s ∪ D8.terminals x K D none := by
      rcases he with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have := leaves_inactive_forced L p x w hphys hpre hpre_adj hcut e u st0 hstat (D8.zVD D z) pm'
      hpm' _ hM1 hM2 γ hγ y hl
    rcases this with h1 | h1
    · exact h1 hact
    · have hzv : D8.zVD D z = vz := by simp [D8.zVD, hvz]
      rw [hzv] at h1
      exact hyAdj h1 rfl
  refine heat_local x K D s _ g z pm' ?_ ?_ ?_ ?_
  · have hDuy : D.u ≠ y := by
      refine hnear (c := D.u) (v := D.u) 1 le_rfl (by omega) ?_ (by simp)
      cases A with
      | nil => simp at hAh
      | cons a A' =>
        simp only [List.head?_cons, Option.some.injEq] at hAh
        simp [hAh]
    simp [hDuy]
  · intro γ hγ
    refine sigTD_insert x σ ?_
    rcases hγ with hγ | hγ
    · exact hleaf s (.inl rfl) γ hγ
    · exact hleaf none (.inr rfl) γ hγ
  · intro hzA γ hγ
    refine sigTD_insert x σ ?_
    intro hl
    have hKL : 1 ≤ K.Lblk := hK.2.1
    have hBl : Probe2Layout.Blast K.Lblk K.bblk + 1 ≤ K.Dc :=
      (Nat.add_le_add_right hK.2.2.1 1).trans hK.cover
    cases s with
    | none =>
      have hT : SC.Proj.promAt (D8.layout x K D none) (stH x K D (D8.terminals x K D none) z pm') =
          SC.Proj.actT K.bblk (CompT11.layT D.c) (fun _ => false)
            (stH x K D (D8.terminals x K D none) z pm') := by
        unfold SC.Proj.actT
        rw [shortAt_false]
        rfl
      rw [hT] at hzA hγ
      obtain ⟨k, hk1, hk2, hk⟩ := P7.altAgy.k3Nb_in_declBalls x hKL hBl hcut hbal
        (stopRootsOK_false K.Lblk K.bblk _) hzA hA hγ hl
      exact hballA k hk1 hk2 hk
    | some sv =>
      obtain ⟨sp, v⟩ := sv
      obtain ⟨k, hk1, hk2, hk⟩ := P7.altAgy.k3Nb_in_declBalls x hKL hBl hcut hbal
        (hs sp v rfl) hzA hA hγ hl
      exact hballA k hk1 hk2 hk
  · refine ⟨sigTD_insert x σ fun hl => hnode (List.prefix_refl z) y hl rfl,
      fun hz0 => sigTD_insert x σ fun hl => hnode (List.dropLast_prefix z) y hl rfl,
      fun i' => sigTD_insert x σ fun hl => ?_⟩
    have := hreal.2.2.1 z hzT0 i' vz y hvz hl
    exact hyAdj this.symm rfl

end Heat

end CritFPTAS.CA1V2J.P7K.S4c
end
