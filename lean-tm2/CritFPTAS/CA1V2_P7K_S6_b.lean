import CritFPTAS.CA1V2_P7K_S6_b_Sum

/-!
# CA-1 v2, P7K, Step 6, piece 6b. `MenuProduct`

`menuProduct_proof : MenuProduct` (CA1V2_P7K_S6_I.lean). For every grouping of a residual
history the valid pre-placements (`pre`, each once) are, through their wired frame tuples, the
label-level pre-placements (`preL`, each once) times one variant (term and (B22) face) per row,
the forbidden windows tested row by row (`grouping_eq`):

* `sum_pre`, `sum_preL`: the two deduplicated lists are the images of the valid wired tuples
  (`SW`, `SWL`) under the injective `place`;
* the label map `W ↦ W.map labF` sends `SW` into `SWL` (`labW_mem`, `gen_lab`), and its fibre over
  a label tuple `WL` is in bijection (`rebW`, rows) with the duplicate-free product `Tl` of the
  window-filtered variant menus of the rows of `place WL` (`fibre_sum`; `variants_nodup`,
  `product_nodup`); signs, matrix factor, resolved slots, marks, obstacle clauses and deliveries
  are constant on the fibre, and the mean product is the product of the averaged variants
  (`meanProduct_lab`, via `P7K.S1.averagedRow_rec`);
* the product of the menu values `menuVal` over the rows expands into the sum over `Tl`
  (`prod_occ`, `menuVal_eq`, `prod_sum_dep`), and `condE` is additive over it
  (`condE_list_sum`, bounded measurable rows `P7K.averagedRow_bm`).

The stop links of `D4.stopped` carry the gap of their link; `variants` recovers it with
`D5.stopGap`, which is exact because the pivots of a block of a residual grouping are distinct
(`strPiv_nodup`, from `P7K.S3w.residual_blocks`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open P7.Regularity

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace MP

theorem not_isEmpty_iff {α : Type} (l : List α) : (!l.isEmpty) = true ↔ l ≠ [] := by
  cases l <;> simp

section Main
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The summand of `Kmat`. -/
def Gv (σ : Finset x.V) (js : List (Option ℕ)) (e : List (Part d x.t)) : ℂ :=
  if slotsOf x e = js then condMat L p x w σ e else 0

/-- The summand of `Psi menuVal`. -/
def Hv (σ : Finset x.V) (js : List (Option ℕ)) (e : List (Part d x.t)) : ℂ :=
  if slotsOf x e = js then
    (e.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x e) *
      condE σ (fun z => ∏ j : P7.Occ x e, menuVal L p x w (embed0 L p x z) e ((P7.ordered x e).get j))
  else 0

open Classical in
/-- The valid wired tuples of a grouping. -/
def SW (hs : List (Replay d x.t)) : Finset (List (D4.Frame d x.t)) :=
  ((genList L p x w hs).filter fun W =>
    decide (place L x w W ≠ [] ∧ validPre L x w (place L x w W))).toFinset

open Classical in
/-- The label-level wired tuples of a grouping passing the obstacle clauses. -/
def SWL (hs : List (Replay d x.t)) : Finset (List (D4.Frame d x.t)) :=
  ((genListL p x w hs).filter fun W =>
    decide (place L x w W ≠ [] ∧ ∀ P ∈ place L x w W, obsRest L x w P.recd)).toFinset

open Classical in
/-- The window-filtered variant tuples of the rows of a label placement. -/
def Tl (eL : List (Part d x.t)) : List (List (List (D4.Inc d))) :=
  D4.product (eL.map fun P => D4.product ((D4.rows P.recd).map fun q =>
    (variants L x w P.recd q).filter fun v =>
      decide (Disjoint (P7.Stretch.allMarks (permanents x.P w) eL) v.1.forbWin)))

theorem mem_SW {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} :
    W ∈ SW L p x w hs ↔ Gen L p x w hs W ∧ place L x w W ≠ [] ∧ validPre L x w (place L x w W) := by
  classical
  unfold SW
  rw [List.mem_toFinset, List.mem_filter, mem_genList, decide_eq_true_eq]

theorem mem_SWL {hs : List (Replay d x.t)} {W : List (D4.Frame d x.t)} :
    W ∈ SWL L p x w hs ↔ GenL p x w hs W ∧ place L x w W ≠ [] ∧
      ∀ P ∈ place L x w W, obsRest L x w P.recd := by
  classical
  unfold SWL
  rw [List.mem_toFinset, List.mem_filter, mem_genListL, decide_eq_true_eq]

theorem mem_pre {hs : List (Replay d x.t)} {e : List (Part d x.t)} :
    e ∈ pre L p x w hs ↔
      (∃ W, Gen L p x w hs W ∧ place L x w W = e) ∧ e ≠ [] ∧ validPre L x w e := by
  classical
  simp only [pre, List.mem_dedup, List.mem_filter, decoratePre_eq, List.mem_map, not_isEmpty_iff,
    decide_eq_true_eq, mem_genList, and_assoc]

theorem mem_preL {hs : List (Replay d x.t)} {e : List (Part d x.t)} :
    e ∈ preL L p x w hs ↔
      (∃ W, GenL p x w hs W ∧ place L x w W = e) ∧ e ≠ [] ∧ ∀ P ∈ e, obsRest L x w P.recd := by
  classical
  simp only [preL, List.mem_dedup, List.mem_filter, decorateL_eq, List.mem_map, not_isEmpty_iff,
    decide_eq_true_eq, mem_genListL, and_assoc]

theorem sum_pre (hs : List (Replay d x.t)) (G : List (Part d x.t) → ℂ) :
    ((pre L p x w hs).map G).sum = ∑ W ∈ SW L p x w hs, G (place L x w W) := by
  classical
  have hnd : (pre L p x w hs).Nodup := by unfold pre; exact List.nodup_dedup _
  have hfin : (pre L p x w hs).toFinset = (SW L p x w hs).image (place L x w) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_image, mem_pre, mem_SW]
    constructor
    · rintro ⟨⟨W, hW, rfl⟩, hne, hv⟩
      exact ⟨W, ⟨hW, hne, hv⟩, rfl⟩
    · rintro ⟨W, ⟨hW, hne, hv⟩, rfl⟩
      exact ⟨⟨W, hW, rfl⟩, hne, hv⟩
  rw [← List.sum_toFinset G hnd, hfin, Finset.sum_image]
  intro W hW W' hW' he
  have h1 := gen_props L p x w ((mem_SW L p x w).mp (Finset.mem_coe.mp hW)).1
  have h2 := gen_props L p x w ((mem_SW L p x w).mp (Finset.mem_coe.mp hW')).1
  exact place_inj L x w (fun F hF => (h1 F hF).1) (fun F hF => (h2 F hF).1) he

theorem sum_preL (hs : List (Replay d x.t)) (G : List (Part d x.t) → ℂ) :
    ((preL L p x w hs).map G).sum = ∑ W ∈ SWL L p x w hs, G (place L x w W) := by
  classical
  have hnd : (preL L p x w hs).Nodup := by unfold preL; exact List.nodup_dedup _
  have hfin : (preL L p x w hs).toFinset = (SWL L p x w hs).image (place L x w) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_image, mem_preL, mem_SWL]
    constructor
    · rintro ⟨⟨W, hW, rfl⟩, hne, hv⟩
      exact ⟨W, ⟨hW, hne, hv⟩, rfl⟩
    · rintro ⟨W, ⟨hW, hne, hv⟩, rfl⟩
      exact ⟨⟨W, hW, rfl⟩, hne, hv⟩
  rw [← List.sum_toFinset G hnd, hfin, Finset.sum_image]
  intro W hW W' hW' he
  have h1 := genL_props p x w ((mem_SWL L p x w).mp (Finset.mem_coe.mp hW)).1
  have h2 := genL_props p x w ((mem_SWL L p x w).mp (Finset.mem_coe.mp hW')).1
  exact place_inj L x w (fun F hF => (h1 F hF).1) (fun F hF => (h2 F hF).1) he

theorem place_ne_nil {W W' : List (D4.Frame d x.t)} (hl : W'.length = W.length)
    (h : place L x w W ≠ []) : place L x w W' ≠ [] := by
  intro h0
  apply h
  have h1 : (place L x w W').length = 0 := by rw [h0]; rfl
  have h2 : (place L x w W).length = 0 := by
    unfold place at h1 ⊢
    rw [List.length_map] at h1 ⊢
    omega
  exact List.eq_nil_of_length_eq_zero h2

theorem labW_mem {hs : List (Replay d x.t)}
    (hnd : ∀ h ∈ hs, ∀ s, (D4.skeleton p.R h s).strPiv.Nodup) {W : List (D4.Frame d x.t)}
    (hW : W ∈ SW L p x w hs) : W.map labF ∈ SWL L p x w hs := by
  obtain ⟨hg, hne, hv⟩ := (mem_SW L p x w).mp hW
  refine (mem_SWL L p x w).mpr ⟨(gen_lab L p x w hnd hg).1, place_ne_nil L x w (by simp) hne, ?_⟩
  rw [obsRest_lab]
  exact ((validPre_iff L x w _).mp hv).1

theorem mem_Tl {eL : List (Part d x.t)} {tt : List (List (D4.Inc d))} :
    tt ∈ Tl L x w eL ↔ List.Forall₂ (fun P ys => List.Forall₂ (fun q v =>
      v ∈ variants L x w P.recd q ∧
        Disjoint (P7.Stretch.allMarks (permanents x.P w) eL) v.1.forbWin) (D4.rows P.recd) ys) eL tt := by
  classical
  unfold Tl
  simp only [mem_product_map, List.mem_filter, decide_eq_true_eq]

theorem mem_Tl_place {WL : List (D4.Frame d x.t)} {tt : List (List (D4.Inc d))} :
    tt ∈ Tl L x w (place L x w WL) ↔ List.Forall₂ (fun F ys => List.Forall₂ (fun q v =>
      v ∈ variants L x w F.recd q ∧
        Disjoint (P7.Stretch.allMarks (permanents x.P w) (place L x w WL)) v.1.forbWin)
        (D4.rows F.recd) ys) WL tt := by
  rw [mem_Tl]
  show List.Forall₂ _ (WL.map _) tt ↔ _
  rw [List.forall₂_map_left_iff]
  rfl

/-- The menu product of a label placement as a sum over its variant tuples. -/
theorem menu_expand (eL : List (Part d x.t)) (η : Ω L p x) :
    ∏ j : P7.Occ x eL, menuVal L p x w η eL ((P7.ordered x eL).get j) =
      ((Tl L x w eL).map fun tt => (List.zipWith (fun P ys => (ys.map fun v =>
        P7.averagedRow L p x w η (P.recd, v) (P7.deliveries x w eL)).prod) eL tt).prod).sum := by
  classical
  rw [prod_occ]
  have hrow : ∀ P : Part d x.t,
      ((D4.rows P.recd).map fun q => menuVal L p x w η eL (P.recd, q)).prod =
        ((D4.product ((D4.rows P.recd).map fun q =>
          (variants L x w P.recd q).filter fun v =>
            decide (Disjoint (P7.Stretch.allMarks (permanents x.P w) eL) v.1.forbWin))).map
          fun ys => (ys.map fun v =>
            P7.averagedRow L p x w η (P.recd, v) (P7.deliveries x w eL)).prod).sum := by
    intro P
    rw [← prod_sum_nondep, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
    rw [Function.comp_apply, menuVal_eq]
  rw [List.map_congr_left fun P _ => hrow P, prod_sum_dep]
  rfl

end Main

section Fibre
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

open Classical in
/-- **The fibre of a label tuple.** -/
theorem fibre_sum (hd : 2 ≤ d) (hk : (D6.Grid L p x).Ok) (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm)
    (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk) (σ : Finset x.V) (js : List (Option ℕ))
    {hs : List (Replay d x.t)} (hnd : ∀ h ∈ hs, ∀ s, (D4.skeleton p.R h s).strPiv.Nodup)
    {WL : List (D4.Frame d x.t)} (hWL : WL ∈ SWL L p x w hs) :
    ∑ W ∈ (SW L p x w hs).filter (fun W => W.map labF = WL), Gv L p x w σ js (place L x w W) =
      Hv L p x w σ js (place L x w WL) := by
  classical
  obtain ⟨hgL, hneL, hobsL⟩ := (mem_SWL L p x w).mp hWL
  have hpL := genL_props p x w hgL
  set eL := place L x w WL with heL
  -- the summand of a variant tuple
  let Z : List (List (D4.Inc d)) → D6.Sample L p x → ℂ := fun tt z =>
    (List.zipWith (fun P ys => (ys.map fun v =>
      P7.averagedRow L p x w (embed0 L p x z) (P.recd, v) (P7.deliveries x w eL)).prod) eL tt).prod
  let Kv : List (List (D4.Inc d)) → ℂ := fun tt =>
    (eL.map (P7.cycleSign x)).prod * P7.Matrix.factor L p x (P7.matrixRows x eL) * condE σ (Z tt)
  -- variant tuples
  have hT : ∀ tt ∈ Tl L x w eL, List.Forall₂ (fun F ys => List.Forall₂ (fun q v =>
      v ∈ variants L x w F.recd q ∧
        Disjoint (P7.Stretch.allMarks (permanents x.P w) eL) v.1.forbWin)
        (D4.rows F.recd) ys) WL tt := fun tt htt => (mem_Tl_place L x w).mp htt
  have hTv : ∀ tt ∈ Tl L x w eL, List.Forall₂ (fun F ys => List.Forall₂
      (fun z y => y ∈ variants L x w F.recd z) (D4.rows F.recd) ys) WL tt :=
    fun tt htt => (hT tt htt).imp fun F ys h => h.imp fun q v h => h.1
  have hlen : ∀ tt ∈ Tl L x w eL, WL.length = tt.length := fun tt htt => (hT tt htt).length_eq
  -- value of a rebuilt tuple
  have hval : ∀ tt ∈ Tl L x w eL, Gv L p x w σ js (place L x w (rebW WL tt)) =
      if slotsOf x eL = js then Kv tt else 0 := by
    intro tt htt
    have hlab := lab_rebW L p x w hgL (hTv tt htt)
    unfold Gv
    rw [← slotsOf_lab, hlab]
    split_ifs
    · unfold condMat
      rw [← cycleSign_lab, ← factor_lab, hlab]
      refine congrArg _ (congrArg (condE σ) (funext fun z => ?_))
      rw [meanProduct_lab, hlab, rows_rebW x (hlen tt htt)]
    · rfl
  -- the bijection with the fibre
  have hleft : ∀ W ∈ (SW L p x w hs).filter (fun W => W.map labF = WL),
      rebW WL (W.map fun F => D4.rows F.recd) = W := by
    intro W hW
    obtain ⟨hW, hl⟩ := Finset.mem_filter.mp hW
    rw [← hl]
    exact rebW_lab L p x w ((mem_SW L p x w).mp hW).1
  have hfib : ∑ W ∈ (SW L p x w hs).filter (fun W => W.map labF = WL),
      Gv L p x w σ js (place L x w W) =
      ∑ tt ∈ (Tl L x w eL).toFinset, Gv L p x w σ js (place L x w (rebW WL tt)) := by
    refine Finset.sum_nbij' (fun W => W.map fun F => D4.rows F.recd) (fun tt => rebW WL tt)
      ?_ ?_ hleft ?_ ?_
    · intro W hW
      obtain ⟨hW, hl⟩ := Finset.mem_filter.mp hW
      obtain ⟨hg, -, hv⟩ := (mem_SW L p x w).mp hW
      have hform := gen_props L p x w hg
      have hwin := ((validPre_place L x w fun F hF => (hform F hF).2).mp hv).2
      have hvar := (gen_lab L p x w hnd hg).2
      rw [List.mem_toFinset, mem_Tl_place]
      subst hl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro F hF
      rw [rows_labF, List.forall₂_map_left_iff, List.forall₂_same]
      intro v hv'
      refine ⟨?_, ?_⟩
      · rw [variants_congr L x w (I := (labF F).recd) (J := F.recd) rfl]
        exact (hvar F hF v hv').1
      · rw [allMarks_lab]
        exact hwin F hF v hv'
    · intro tt htt
      rw [List.mem_toFinset] at htt
      have hg := gen_lift L p x w hnd hgL (hTv tt htt)
      have hlab := lab_rebW L p x w hgL (hTv tt htt)
      refine Finset.mem_filter.mpr ⟨(mem_SW L p x w).mpr ⟨hg, ?_, ?_⟩, hlab⟩
      · refine place_ne_nil L x w ?_ hneL
        simp [rebW, List.length_zipWith, hlen tt htt]
      · have hform := gen_props L p x w hg
        rw [validPre_place L x w fun F hF => (hform F hF).2]
        refine ⟨?_, ?_⟩
        · rw [← obsRest_lab, hlab]
          exact hobsL
        · intro F hF v hv
          rw [← allMarks_lab, hlab]
          have hmem : D4.rows F.recd ∈ tt := by
            rw [← rows_rebW x (hlen tt htt)]
            exact List.mem_map_of_mem hF
          obtain ⟨F0, -, hys⟩ := forall₂_mem_right (hT tt htt) hmem
          obtain ⟨q, -, hq⟩ := forall₂_mem_right hys hv
          exact hq.2
    · intro tt htt
      rw [List.mem_toFinset] at htt
      exact rows_rebW x (hlen tt htt)
    · intro W hW
      show _ = Gv L p x w σ js (place L x w (rebW WL (W.map fun F => D4.rows F.recd)))
      rw [hleft W hW]
  -- the menu side
  have hnodup : (Tl L x w eL).Nodup := by
    unfold Tl
    refine product_nodup fun l hl => ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hl
    refine product_nodup fun l' hl' => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl'
    refine (variants_nodup L x w P.recd ?_).filter _
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hP
    exact (hpL F hF).2.2 q hq
  rw [hfib, Finset.sum_congr rfl fun tt htt => hval tt (List.mem_toFinset.mp htt)]
  unfold Hv
  split_ifs with hs'
  · rw [List.sum_toFinset Kv hnodup]
    have hcond : condE σ (fun z => ∏ j : P7.Occ x eL,
        menuVal L p x w (embed0 L p x z) eL ((P7.ordered x eL).get j)) =
        ((Tl L x w eL).map fun tt => condE σ (Z tt)).sum := by
      rw [show (fun z => ∏ j : P7.Occ x eL,
          menuVal L p x w (embed0 L p x z) eL ((P7.ordered x eL).get j)) =
          fun z => ((Tl L x w eL).map fun tt => Z tt z).sum from
        funext fun z => menu_expand L p x w eL (embed0 L p x z)]
      exact condE_list_sum hd hk σ (Tl L x w eL) Z
        fun tt _ => zipProd_bm L p x w hh hd hL hb _ eL tt
    rw [hcond, ← List.sum_map_mul_left]
  · simp

/-- **One grouping.** -/
theorem grouping_eq (hd : 2 ≤ d) (hk : (D6.Grid L p x).Ok)
    (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm) (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)
    (σ : Finset x.V) (js : List (Option ℕ)) {hs : List (Replay d x.t)}
    (hnd : ∀ h ∈ hs, ∀ s, (D4.skeleton p.R h s).strPiv.Nodup) :
    ((pre L p x w hs).map (Gv L p x w σ js)).sum = ((preL L p x w hs).map (Hv L p x w σ js)).sum := by
  classical
  rw [sum_pre, sum_preL, ← Finset.sum_fiberwise_of_maps_to (g := fun W => W.map labF)
    (t := SWL L p x w hs) (fun W hW => labW_mem L p x w hnd hW)]
  exact Finset.sum_congr rfl fun WL hWL => fibre_sum L p x w hd hk hh hL hb σ js hnd hWL

end Fibre

end MP

section Proof
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **Piece 6b (`MenuProduct`).** -/
theorem menuProduct_proof : MenuProduct hd Q ε h p x := by
  intro hx w _ r hr σ _ js _
  have hk := (P6.grid hd Q ε h p x).2.1
  have h₁ : 1 ≤ (L₀).block.Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left _ _)
  have h₂ : 2 ≤ (L₀).block.bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  obtain ⟨_, _, _, _, _, _, hProm, _⟩ := N2.K0_ok
  have hR : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  unfold Kmat Psi
  refine congrArg List.sum (List.map_congr_left fun bs hbs => ?_)
  have hnd : ∀ h' ∈ bs.map (D4.restrictTo (L₀).block.g p.R r), ∀ s,
      (D4.skeleton p.R h' s).strPiv.Nodup := by
    intro h' hh' s
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh'
    exact MP.strPiv_nodup ((P7K.S3w.residual_blocks hd hR hg hr hbs).1 b hb) s
  exact MP.grouping_eq L₀ p x w hd hk (hProm 2) h₁ h₂ σ js hnd

end Proof

end CritFPTAS.CA1V2J.P7K.S6
end
