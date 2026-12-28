import CritFPTAS.CA1V2_P7_alt_agy_Cuts

/-!
# CA-1 v2, P7 (altAgy). Threshold lifts, leaf inactivity, `rowT = tv`, and Z4 at v = 1
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- Any threshold mask `B ⊆ roots L x a` with `stoppedProb L x a D B ≠ 0` is realized by an
admissible threshold function `θ` (`ThOK θ`) on the actual shortening weights `W`. -/
theorem exists_thOK_of_stoppedProb_ne_zero (hK : (D6.Grid L p x).Ok)
    (a : D8.Request x) (D : D8.Labels x) {B : D8.Mask d}
    (hB : B ⊆ D8.roots L x a) (hne : D8.stoppedProb L x a D B ≠ 0) :
    let W : SC.Proj.Pos (d - 1) → ℝ := fun z => ∑ j ∈ D, D8.massAt L x a z j
    let θ : SC.Proj.Pos (d - 1) → ℝ := fun z => if z ∈ B then 1 / 2 else 1
    SCShort.ThOK θ ∧
    (∀ z ∈ D8.roots L x a, (z ∈ B → 1 / 2 < W z) ∧ (z ∉ B → W z < 1)) ∧
    SCShort.stoppedFn L.block.Lblk L.block.bblk (T0D (D8.tree x a)) W θ = D8.stopped L x a B := by
  intro W θ
  classical
  have hth_supp : ∀ t, L.block.thDens t ≠ 0 → 1 / 2 ≤ t ∧ t ≤ 1 := hK.2.2.2.2.2.2.2.2.2.2.1
  have hth_int : ∫ t in Set.Icc (1 / 2 : ℝ) 1, L.block.thDens t = 1 := hK.2.2.2.2.2.2.2.2.2.2.2.1
  have hth_zero_le : ∀ m ≤ (1 / 2 : ℝ), SCShort.thCDF L.block.thDens m = 0 := by
    intro m hm
    unfold SCShort.thCDF
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hne_half : ∀ᵐ t ∂volume, t ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne_half] with t ht htm
    by_contra hnz
    have h1 := (hth_supp t hnz).1
    exact ht (le_antisymm (htm.trans hm) h1)
  have hth_one_ge : ∀ m : ℝ, 1 ≤ m → SCShort.thCDF L.block.thDens m = 1 := by
    intro m hm
    unfold SCShort.thCDF
    have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Iic m := fun t ht => ht.2.trans hm
    have hcompl : ∀ t ∈ Set.Iic m \ Set.Icc (1 / 2 : ℝ) 1, L.block.thDens t = 0 := by
      intro t ht
      by_contra hnz
      exact ht.2 (hth_supp t hnz)
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet hsub
      (ae_of_all _ fun t ht => hcompl t ht)).trans hth_int
  have hstrict : ∀ z ∈ D8.roots L x a, (z ∈ B → 1 / 2 < W z) ∧ (z ∉ B → W z < 1) := by
    intro z hz
    have hfac := Finset.prod_ne_zero_iff.mp hne z hz
    constructor
    · intro hzB
      rw [if_pos hzB] at hfac
      by_contra hle
      exact hfac (hth_zero_le (W z) (not_lt.mp hle))
    · intro hzB
      rw [if_neg hzB] at hfac
      by_contra hge
      have h1 := hth_one_ge (W z) (not_lt.mp hge)
      have hW : ∑ j ∈ D, D8.massAt L x a z j = W z := rfl
      simp [SCShort.thTail, hW, h1] at hfac
  have hTh : SCShort.ThOK θ := fun z => by
    unfold θ; split_ifs <;> constructor <;> norm_num
  refine ⟨hTh, hstrict, ?_⟩
  funext z
  unfold SCShort.stoppedFn D8.stopped
  have hset : SCShort.stopSet L.block.Lblk L.block.bblk (T0D (D8.tree x a)) W θ =
      SCShort.stopSet L.block.Lblk L.block.bblk (T0D (D8.tree x a))
        (fun z => if z ∈ B then 1 else 0) (fun _ => 1) := by
    unfold SCShort.stopSet
    refine Finset.filter_congr fun v hv => ?_
    have hv_roots : v ∈ D8.roots L x a := hv
    have hcmp : ∀ u ∈ D8.roots L x a, (W u < θ u ↔ (if u ∈ B then (1 : ℝ) else 0) < 1) ∧
        (θ u ≤ W u ↔ (1 : ℝ) ≤ (if u ∈ B then 1 else 0)) := by
      intro u hu
      obtain ⟨h1, h2⟩ := hstrict u hu
      by_cases huB : u ∈ B
      · simp only [θ, huB, if_true]
        have hgt := h1 huB
        exact ⟨by constructor <;> intro h <;> linarith, by constructor <;> intro _ <;> linarith⟩
      · simp only [θ, huB, if_false]
        have hlt := h2 huB
        exact ⟨by constructor <;> intro _ <;> linarith, by constructor <;> intro h <;> linarith⟩
    have hreach : SCShort.isReached L.block.Lblk L.block.bblk (T0D (D8.tree x a)) W θ v ↔
        SCShort.isReached L.block.Lblk L.block.bblk (T0D (D8.tree x a))
          (fun z => if z ∈ B then 1 else 0) (fun _ => 1) v := by
      unfold SCShort.isReached
      exact and_congr_right fun _ => forall_congr' fun u =>
        forall_congr' fun hu => forall_congr' fun _ => forall_congr' fun _ => (hcmp u hu).1
    rw [hreach, (hcmp v hv_roots).2]
  simp only [hset, SCShort.stoppedFn]

theorem stopRootsOK_stopped (a : D8.Request x) (B : D8.Mask d) :
    SCShort.StopRootsOK L.block.Lblk L.block.bblk (T0D (D8.tree x a)) (D8.stopped L x a B) := by
  classical
  intro r hr
  unfold D8.stopped SCShort.stoppedFn at hr
  have hmem := (mem_filter.mp (of_decide_eq_true hr)).1
  unfold SCShort.regRootsT0 at hmem
  obtain ⟨⟨r', k⟩, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  obtain ⟨hlay, hkreg⟩ := List.mem_filter.mp hk
  have : k = PieceKind.regular := by simpa using hkreg
  subst this
  exact hlay

/-- Every real leaf of `actT` (and of `promAt`) is inactive whenever `statusLaw > 0`, so under
`redrawK > 0` the redrawn configuration `σ'` agrees with `σ` on all real leaves of `actT`. -/
theorem inactive_leaves_of_status_pos (w : Word d x.t)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {i : D6.Index d x.t} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hcut : IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (e : D8.Deform d)
    (u : D8.Dart x → ℝ) (s : (D6.hidden x L p).toV2.St → Bool) (σ σ' : Finset x.V)
    (hstat : 0 < Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s)
    (hred : 0 < Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (D6.Grid L p x).hProm u) σ σ') :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let pm : D8.Dart x → Bool := fun q => D6.promote x w (D6.statusOf x (D6.hidden x L p) s)
      (D6.physical x w i) q.1 q.2
    let pins := D8.terminals x K D e
    let st := D8.marks x D (pins ∪ D8.terminals x K D none) pm
    let T := SC.Proj.promAt (D8.layout x K D e) st
    (∀ γ ∈ SC.Proj.leaves T, ∀ y, CompT11.layLab D.c γ = some y →
      y ∉ Hid2.act (D7.PS x) K.hProm u ∧ (y ∈ σ' ↔ y ∈ σ)) ∧
    SC.Proj.tv T (D8.sigTD D σ') [] = SC.Proj.tv T (D8.sigTD D σ) [] := by
  intro K D pm pins st T
  have hDu : D.u = D6.vertex x w j := by simp [D, D8.slot, hphys]
  have hkey_mem : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 →
      ∃ k : (D6.hidden x L p).toV2.St,
        (D6.hidden x L p).stOfD (D6.vertex x w j)
          ((D6.previous x w j).getD x.P.root, D6.vertex x w j) s₀ q = some k ∧
        (D6.hidden x L p).toV2.stDart k = q ∧
        pm q = s k := by
    intro q hq
    let raw : Hid3.StKey x.V d 1 :=
      (D6.vertex x w j, ((D6.previous x w j).getD x.P.root, D6.vertex x w j), s₀, q, 0)
    have hraw : raw ∈ D6.keys x := by
      unfold D6.keys
      refine mem_filter.mpr ⟨mem_univ _, rfl, ?_, hq⟩
      cases hp0 : D6.previous x w j with
      | none =>
        right
        simp only [raw, hp0, Option.getD_none]
        exact Prod.ext rfl (hpre hp0)
      | some v' =>
        left
        simp only [raw, hp0, Option.getD_some]
        exact hpre_adj v' hp0
    let k : (D6.hidden x L p).toV2.St := ⟨raw, hraw⟩
    have hstOf : (D6.hidden x L p).stOfD (D6.vertex x w j)
        ((D6.previous x w j).getD x.P.root, D6.vertex x w j) s₀ q = some k := by
      unfold Hid3.HidIdx3.stOfD
      exact dif_pos hraw
    refine ⟨k, hstOf, rfl, ?_⟩
    simp only [pm, D6.promote, hphys, D6.statusOf, hstOf]
  have hpm_ne0 : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → pm q = true → K.hProm (u q) ≠ 0 := by
    intro q hq hpm
    obtain ⟨k, _, hdart, hsk⟩ := hkey_mem q hq
    have hsk' : s k = true := hsk.symm.trans hpm
    have hne := Finset.prod_ne_zero_iff.mp (ne_of_gt hstat) k (mem_univ k)
    simpa [hsk', hdart] using hne
  have hpm_ne1 : ∀ q : D8.Dart x, x.P.G.Adj q.1 q.2 → pm q = false → K.hProm (u q) ≠ 1 := by
    intro q hq hpm
    obtain ⟨k, _, hdart, hsk⟩ := hkey_mem q hq
    have hsk' : s k = false := hsk.symm.trans hpm
    have hne := Finset.prod_ne_zero_iff.mp (ne_of_gt hstat) k (mem_univ k)
    simp only [hsk', Bool.false_eq_true, ↓reduceIte, hdart] at hne
    exact fun h1 => hne (by rw [h1, sub_self])
  have hred_eq : σ' \ Hid2.act (D7.PS x) K.hProm u = σ \ Hid2.act (D7.PS x) K.hProm u := by
    unfold Hid2.redrawK at hred
    split_ifs at hred with hc
    · exact hc.2
    · exact absurd hred (lt_irrefl 0)
  have hG_of_GS : ∀ {a b : x.V}, x.P.GS.Adj a b → x.P.G.Adj a b := fun h => h.1
  have promAt_leaf_cases : ∀ (t : PTree (d - 1)) (st' : SC.Proj.Pos (d - 1) → Bool)
      (γ : SC.Proj.Pos (d - 1)), γ ∈ SC.Proj.leaves (SC.Proj.promAt t st') →
      (γ ∈ SC.Proj.leaves t ∧ (γ ≠ [] → st' γ = false)) ∨
      (γ ∈ SC.Proj.nodes t ∧ ∃ k : Fin (d - 1 + 1),
        γ ++ [k] ∈ SC.Proj.leaves t ∧ st' (γ ++ [k]) = true) := by
    intro t
    induction t with
    | leaf =>
      intro st' γ hγ
      obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
      exact Or.inl ⟨CompT11.N.mem_leaves_leaf_t11.mpr rfl, fun h => absurd rfl h⟩
    | node c ih =>
      intro st' γ hγ
      simp only [SC.Proj.promAt] at hγ
      split_ifs at hγ with hex
      · obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
        obtain ⟨k, hlf, hstk⟩ := hex
        have hck : c k = leaf := by cases h : c k <;> simp [h, SC.Proj.isLeaf] at hlf ⊢
        refine Or.inr ⟨CompT11.nil_mem_nodes_node_t11 c, k, ?_, hstk⟩
        exact CompT11.N.mem_leaves_node_t11.mpr ⟨k, [], rfl, by rw [hck]; exact CompT11.N.mem_leaves_leaf_t11.mpr rfl⟩
      · obtain ⟨j, γ', rfl, hγ'⟩ := CompT11.N.mem_leaves_node_t11.mp hγ
        rcases ih j (fun δ => st' (j :: δ)) γ' hγ' with ⟨hL, hstF⟩ | ⟨hN, k, hLk, hstk⟩
        · refine Or.inl ⟨CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ', rfl, hL⟩, fun _ => ?_⟩
          cases γ' with
          | nil =>
            have hcj : c j = leaf := by
              cases h : c j with
              | leaf => rfl
              | node c' =>
                rw [h] at hL
                obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hL
                cases hc
            by_contra htrue
            have hst' : st' [j] = true := by cases h : st' [j] <;> simp_all
            exact hex ⟨j, by rw [hcj]; rfl, hst'⟩
          | cons k' γ'' => exact hstF (by simp)
        · exact Or.inr ⟨(CompT11.mem_nodes_cons_t11 j γ').mpr hN, k,
            CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ' ++ [k], rfl, hLk⟩, hstk⟩
  have hlayout_ne_leaf : D8.layout x K D e ≠ leaf := by
    have hrootS : ([] : List (Fin (d - 1 + 1 + 1))) ∈ D.c.S := hcut.root_mem
    have hT0 : T0D D ≠ leaf := by
      unfold T0D CompT11.layT
      simp [CompT11.treeOf, hrootS]
    cases e with
    | none => exact hT0
    | some sv =>
      unfold D8.layout
      cases ht : T0D D with
      | leaf => exact absurd ht hT0
      | node c =>
        simp only [SC.Proj.shortAt]
        split_ifs
        · simp [PTree.cap]
        · simp
  have hnil_not_leaf : ([] : SC.Proj.Pos (d - 1)) ∉ SC.Proj.leaves (D8.layout x K D e) := by
    cases h : D8.layout x K D e with
    | leaf => exact absurd h hlayout_ne_leaf
    | node c =>
      intro hm
      obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hm
      cases hc
  have hleaf_inact : ∀ γ ∈ SC.Proj.leaves T, ∀ y, CompT11.layLab D.c γ = some y →
      y ∉ Hid2.act (D7.PS x) K.hProm u ∧ (y ∈ σ' ↔ y ∈ σ) := by
    intro γ hγ y hy
    have hnot_act : y ∉ Hid2.act (D7.PS x) K.hProm u := by
      intro hact
      have hact' := (mem_filter.mp hact).2
      rcases promAt_leaf_cases (D8.layout x K D e) st γ hγ with ⟨hL, hstF⟩ | ⟨hN, k, hLk, hstk⟩
      · have hne : γ ≠ [] := fun h0 => hnil_not_leaf (h0 ▸ hL)
        have hst0 := hstF hne
        have hpin : γ ∈ pins := mem_filter.mpr ⟨hL, by simp [hy]⟩
        have hpm0 : pm (D8.occEdgeD D γ) = false := by
          simpa [st, D8.marks, hpin] using hst0
        have hpar_adjGS : x.P.GS.Adj y (D8.occEdgeD D γ).2 := by
          obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hy
          obtain ⟨α, i₀, hwa, rfl⟩ := wordOf_dropLast hne hwδ
          have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
          rw [List.dropLast_concat] at hadj_gs
          have hpar_lab : D8.zVD D γ.dropLast = D.c.lab α := by
            simp [D8.zVD, CompT11.layLab, hwa]
          have hocc2 : (D8.occEdgeD D γ).2 = D.c.lab α := by
            simp [D8.occEdgeD, hne, hpar_lab]
          rw [hocc2, ← hlabδ]
          exact hadj_gs.symm
        have hpar_adj : x.P.G.Adj y (D8.occEdgeD D γ).2 := hG_of_GS hpar_adjGS
        have hocc1 : (D8.occEdgeD D γ).1 = y := by simp [D8.occEdgeD, D8.zVD, hy]
        have hGadj : x.P.G.Adj (D8.occEdgeD D γ).1 (D8.occEdgeD D γ).2 := hocc1 ▸ hpar_adj
        have hne1 := hpm_ne1 (D8.occEdgeD D γ) hGadj hpm0
        have heq1 := (hact' (D8.occEdgeD D γ).2 hpar_adjGS).1
        have hpair : D8.occEdgeD D γ = (y, (D8.occEdgeD D γ).2) := Prod.ext hocc1 rfl
        rw [hpair] at hne1
        exact hne1 heq1
      · have hst_true : γ ++ [k] ∈ pins ∪ D8.terminals x K D none ∧
            pm (D8.occEdgeD D (γ ++ [k])) = true := by
          simpa [st, D8.marks, Bool.and_eq_true, decide_eq_true_eq] using hstk
        have hsome_k : (CompT11.layLab D.c (γ ++ [k])).isSome := by
          rcases mem_union.mp hst_true.1 with h1 | h2
          · exact (mem_filter.mp h1).2
          · exact (mem_filter.mp h2).2
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome_k
        have hocc : D8.occEdgeD D (γ ++ [k]) = (c, y) := by
          simp [D8.occEdgeD, D8.zVD, hc, hy]
        have hadj_cyGS : x.P.GS.Adj c y := by
          obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hc
          obtain ⟨α, i₀, hwa, rfl⟩ := wordOf_dropLast (by simp : γ ++ [k] ≠ []) hwδ
          rw [List.dropLast_concat] at hwa
          have hya : D.c.lab α = y := by
            simpa [CompT11.layLab, hwa] using hy
          have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
          rw [List.dropLast_concat, hya, hlabδ] at hadj_gs
          exact hadj_gs.symm
        have hadj_cy : x.P.G.Adj c y := hG_of_GS hadj_cyGS
        have hne0 := hpm_ne0 (c, y) hadj_cy (hocc ▸ hst_true.2)
        have heq0 := (hact' c hadj_cyGS.symm).2
        exact hne0 heq0
    refine ⟨hnot_act, ?_⟩
    have := Finset.ext_iff.mp hred_eq y
    simpa [mem_sdiff, hnot_act] using this
  refine ⟨hleaf_inact, ?_⟩
  have val_congr : ∀ (t : PTree (d - 1)) (a b : SC.Proj.Pos (d - 1) → ℝ),
      (∀ γ ∈ SC.Proj.leaves t, a γ = b γ) →
      SC.Proj.Bridge.val t a = SC.Proj.Bridge.val t b := by
    intro t
    induction t with
    | leaf =>
      intro a b h
      exact h [] (CompT11.N.mem_leaves_leaf_t11.mpr rfl)
    | node c ih =>
      intro a b h
      simp only [SC.Proj.Bridge.val]
      congr 1
      funext k
      exact ih k (fun δ => a (k :: δ)) (fun δ => b (k :: δ)) fun γ hγ =>
        h (k :: γ) (CompT11.N.mem_leaves_node_t11.mpr ⟨k, γ, rfl, hγ⟩)
  unfold SC.Proj.tv SC.Proj.Bridge.occ
  rw [PTree.sub_nil]
  refine val_congr T (SC.Proj.sp (D8.sigTD D σ')) (SC.Proj.sp (D8.sigTD D σ)) fun γ hγ => ?_
  unfold SC.Proj.sp D8.sigTD SC.Proj.pullS
  cases hlab : CompT11.layLab D.c γ with
  | none => rfl
  | some y =>
    simp [(hleaf_inact γ hγ y hlab).2]

/-- On `D8.slot x w i n` (when `weight ≠ 1`, `1 ≤ n`, `D.u ∉ σ`, `statusLaw > 0`, `redrawK > 0`),
`SCLevels.rowT` equals `SC.Proj.tv (promAt (T0D D) st) (sigTD D σ) []`. -/
theorem rowT_eq_tv (hd : 2 ≤ d) (w : Word d x.t)
    {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {i : D6.Index d x.t} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hw : D6.weight x w i (some (j, s₀)) ≠ 1) (hn : 1 ≤ n)
    (u : D8.Dart x → ℝ) (s : (D6.hidden x L p).toV2.St → Bool) (σ σ' : Finset x.V)
    (hσ' : σ' ∈ indepSets x.P.G x.P.S) (hDu_not : D6.vertex x w j ∉ σ)
    (hstat : 0 < Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s)
    (hred : 0 < Hid2.redrawK (D7.PS x) (Hid2.act (D7.PS x) (D6.Grid L p x).hProm u) σ σ') :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let st_raw := D6.statusOf x (D6.hidden x L p) s
    let pm : D8.Dart x → Bool := fun q => D6.promote x w st_raw (D6.physical x w i) q.1 q.2
    let st := D8.marks x D (D8.terminals x K D none) pm
    let rp := D6.actual x w L st_raw
    SCLevels.rowT x.P.GS (D6.vertex x w) rp.F i n (ConcreteD.bv σ') =
      SC.Proj.tv (SC.Proj.promAt (T0D D) st) (D8.sigTD D σ) [] := by
  intro K D st_raw pm st rp
  have hdeg : ∀ v : x.V, x.P.GS.degree v ≤ d - 1 + 1 + 1 := by
    intro v; have := x.P.GS_degree_le v; omega
  obtain ⟨hDu, hcutD, _, _, _⟩ := slot_geom x w hd i hphys hroot hadj hw hn
  obtain ⟨hleaf_inact, htv_eq⟩ := inactive_leaves_of_status_pos L p x w hphys hroot hadj
    hpre hpre_adj hcutD none u s σ σ' hstat hred
  have hst_union : D8.terminals x K D none ∪ D8.terminals x K D none = D8.terminals x K D none :=
    Finset.union_idempotent _
  simp only [D8.layout] at hleaf_inact htv_eq
  rw [Finset.union_idempotent] at hleaf_inact htv_eq
  change SC.Proj.tv (SC.Proj.promAt (T0D D) st) (D8.sigTD D σ') [] =
      SC.Proj.tv (SC.Proj.promAt (T0D D) st) (D8.sigTD D σ) [] at htv_eq
  rw [← htv_eq]
  have hcast_aux : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (T0 : Cut x.V m₁) (pm0 : x.V → x.V → Bool),
      SCLevels.fcCut x.P.GS m₁ D.u (SCLevels.promCut T0 pm0) (ConcreteD.bv σ') =
      SCLevels.fcCut x.P.GS m₂ D.u (SCLevels.promCut (cast (congrArg (Cut x.V) h) T0) pm0)
        (ConcreteD.bv σ') := by
    intro m₁ m₂ h; subst h; intros; rfl
  have hcast : ∀ (T0 : Cut x.V d) (pm0 : x.V → x.V → Bool),
      SCLevels.fcCut x.P.GS d D.u (SCLevels.promCut T0 pm0) (ConcreteD.bv σ') =
      SCLevels.fcCut x.P.GS (d - 1 + 1) D.u (SCLevels.promCut (D8.cutC x.P T0) pm0) (ConcreteD.bv σ') := by
    intro T0 pm0
    have heq : d = d - 1 + 1 := by omega
    unfold D8.cutC
    rw [dif_pos heq]
    exact hcast_aux heq T0 pm0
  have hrowT : SCLevels.rowT x.P.GS (D6.vertex x w) rp.F i n (ConcreteD.bv σ') =
      SCLevels.fcCut x.P.GS (d - 1 + 1) D.u (SCLevels.promCut D.c (fun a b => pm (a, b)))
        (ConcreteD.bv σ') := by
    have htreeU : SCLevels.treeU (rp.F.T i) (rp.F.y i) n =
        SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n := by
      simp [SCLevels.treeU, SCLevels.subCut, rp, D6.actual, D6.represent, D6.frame, hphys]
    have hapre : rp.F.apre (D6.vertex x w) i = D.u := by
      simp [SCLevels.LvRows.apre, rp, D6.actual, D6.represent, D6.frame, hphys, hDu.symm]; rfl
    have hDc : D.c = D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n) := by
      simp [D, D8.slot, hphys]
    unfold SCLevels.rowT SCLevels.treeP
    rw [hapre, htreeU, hcast, ← hDc]
    rfl
  rw [hrowT]
  obtain ⟨hlay_eq, hlab_eq⟩ := layT_promCut_eq hdeg (hDu ▸ hadj) hcutD (fun a b => pm (a, b))
  have hst_eq : (fun γ =>
      decide (γ ∈ SC.Proj.leaves (CompT11.layT D.c) ∧ (CompT11.layLab D.c γ).isSome) &&
        pm ((CompT11.layLab D.c γ).getD D.u,
          if γ = [] then D.u else (CompT11.layLab D.c γ.dropLast).getD D.u)) = st := by
    funext γ
    simp [st, D8.marks, D8.terminals, D8.layout, T0D, D8.occEdgeD, D8.zVD]
  rw [hst_eq] at hlay_eq hlab_eq
  set σ₀ := Function.update (ConcreteD.bv σ') D.u false
  have hσ₀_occ : SCProb.occSet σ₀ = σ'.erase D.u := by
    ext v
    rw [CompT11.mem_occSet_t11, mem_erase]
    by_cases hv : v = D.u
    · subst hv; simp [σ₀]
    · simp [σ₀, Function.update_of_ne hv, ConcreteD.bv, hv]
  have hσ₀_indep : IsIndep x.P.GS (SCProb.occSet σ₀) := by
    intro a ha b hb hab
    have ha' : a ∈ σ' := (mem_erase.mp (hσ₀_occ ▸ ha)).2
    have hb' : b ∈ σ' := (mem_erase.mp (hσ₀_occ ▸ hb)).2
    exact (mem_filter.mp hσ').2 a ha' b hb' hab.1
  have hμ_nonneg : ∀ τ : x.V → Bool, 0 ≤ SCCutsPre.muC x.P.GS (d - 1 + 1) τ := by
    intro τ
    have hlam : 0 < lamc (d - 1 + 1) := lamc_pos (by omega)
    have hw_nn : ∀ τ' : x.V → Bool, 0 ≤ SCProb.hcWeight x.P.GS (fun _ => lamc (d - 1 + 1)) τ' := by
      intro τ'; unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun _ _ => hlam.le
      · exact le_rfl
    exact div_nonneg (hw_nn τ) (Finset.sum_nonneg fun τ' _ => hw_nn τ')
  have hμ_pos : 0 < SCCutsPre.muC x.P.GS (d - 1 + 1) σ₀ := by
    have hlam : 0 < lamc (d - 1 + 1) := lamc_pos (by omega)
    unfold SCCutsPre.muC SCProb.hcMu
    have hwt_pos : 0 < SCProb.hcWeight x.P.GS (fun _ => lamc (d - 1 + 1)) σ₀ := by
      unfold SCProb.hcWeight
      rw [if_pos hσ₀_indep]
      exact Finset.prod_pos fun _ _ => hlam
    have hZ_pos : 0 < ∑ τ : x.V → Bool, SCProb.hcWeight x.P.GS (fun _ => lamc (d - 1 + 1)) τ := by
      refine Finset.sum_pos' (fun τ _ => by
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun _ _ => hlam.le
        · exact le_rfl) ⟨σ₀, mem_univ _, hwt_pos⟩
    exact div_pos hwt_pos hZ_pos
  have hfc_upd : SCLevels.fcCut x.P.GS (d - 1 + 1) D.u (SCLevels.promCut D.c (fun a b => pm (a, b)))
      (ConcreteD.bv σ') =
      SCLevels.fcCut x.P.GS (d - 1 + 1) D.u (SCLevels.promCut D.c (fun a b => pm (a, b))) σ₀ := by
    unfold SCLevels.fcCut
    simp [σ₀]
  rw [hfc_upd]
  by_cases hnil : ([] : List (Fin (d - 1 + 1 + 1))) ∈ SCLevels.promPar D.c (fun a b => pm (a, b))
  · obtain ⟨hS0, hP0⟩ := promCut_nil_of_mem hnil
    have hlay_leaf : CompT11.layT (SCLevels.promCut D.c (fun a b => pm (a, b))) = leaf := by
      unfold CompT11.layT
      simp [CompT11.treeOf, hS0]
    have hprom_leaf : SC.Proj.promAt (T0D D) st = leaf := hlay_eq.symm.trans hlay_leaf
    rw [hprom_leaf]
    have hbdry : SCCutsPre.bdry (d - 1 + 1) (SCLevels.promCut D.c (fun a b => pm (a, b))) = {u₀} := by
      unfold SCCutsPre.bdry
      rw [hP0, image_singleton]
      exact congrArg singleton hcutD.root_lab
    have hroot_mem : (SCLevels.promCut D.c (fun a b => pm (a, b))).lab [] ∈
        insert D.u (SCCutsPre.bdry (d - 1 + 1) (SCLevels.promCut D.c (fun a b => pm (a, b)))) := by
      rw [hbdry, show (SCLevels.promCut D.c (fun a b => pm (a, b))).lab [] = u₀ from hcutD.root_lab]
      simp
    have hfc_pin : SCLevels.fcCut x.P.GS (d - 1 + 1) D.u
        (SCLevels.promCut D.c (fun a b => pm (a, b))) σ₀ = if σ₀ u₀ then 1 else 0 := by
      unfold SCLevels.fcCut SCCutsPre.condE SCCutsPre.occB
      have hupd : Function.update σ₀ D.u false = σ₀ := by simp [σ₀]
      rw [hupd]
      set Bset := insert D.u (SCCutsPre.bdry (d - 1 + 1) (SCLevels.promCut D.c (fun a b => pm (a, b))))
      have hnum : (∑ τ : x.V → Bool, if ∀ z ∈ Bset, τ z = σ₀ z then
            SCCutsPre.muC x.P.GS (d - 1 + 1) τ *
              (if τ ((SCLevels.promCut D.c (fun a b => pm (a, b))).lab []) = true then 1 else 0)
            else 0) =
          (if σ₀ u₀ then 1 else 0) *
            ∑ τ : x.V → Bool, if ∀ z ∈ Bset, τ z = σ₀ z then
              SCCutsPre.muC x.P.GS (d - 1 + 1) τ else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : ∀ z ∈ Bset, τ z = σ₀ z
        · rw [if_pos hτ, if_pos hτ]
          have hτu := hτ _ hroot_mem
          rw [hτu, show (SCLevels.promCut D.c (fun a b => pm (a, b))).lab [] = u₀ from hcutD.root_lab]
          ring
        · simp [hτ]
      have hden_pos : 0 < ∑ τ : x.V → Bool, if ∀ z ∈ Bset, τ z = σ₀ z then
            SCCutsPre.muC x.P.GS (d - 1 + 1) τ else 0 := by
        refine Finset.sum_pos' (fun τ _ => by split_ifs; exact hμ_nonneg τ; exact le_rfl)
          ⟨σ₀, mem_univ _, by simp [hμ_pos]⟩
      rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']
    rw [hfc_pin]
    have hne : u₀ ≠ D.u := (hDu ▸ hadj).ne'
    have hlab_nil : CompT11.layLab D.c [] = some u₀ := by
      simp only [CompT11.layLab, CompT11.wordOf, Option.map_some]
      exact congrArg some hcutD.root_lab
    simp [σ₀, Function.update_of_ne hne, ConcreteD.bv, SC.Proj.tv, SC.Proj.Bridge.occ,
      SC.Proj.Bridge.val, SC.Proj.sp, D8.sigTD, SC.Proj.pullS, hlab_nil, SC.Proj.bv]
  · have hcutP := promCut_isCut hcutD (fun a b => pm (a, b)) hnil
    have hσ₀_u : σ₀ (D8.slot x w i n).u = false := by simp [σ₀, D]
    rw [CompT11.N.fcCut_eq_tv_proof (by omega) x.P.GS hdeg (hDu ▸ hadj) hcutP σ₀ hμ_pos
      hσ₀_u, hlay_eq, hσ₀_occ]
    have val_congr : ∀ (t : PTree (d - 1)) (a b : SC.Proj.Pos (d - 1) → ℝ),
        (∀ γ ∈ SC.Proj.leaves t, a γ = b γ) →
        SC.Proj.Bridge.val t a = SC.Proj.Bridge.val t b := by
      intro t
      induction t with
      | leaf => intro a b h; exact h [] (CompT11.N.mem_leaves_leaf_t11.mpr rfl)
      | node c ih =>
        intro a b h
        simp only [SC.Proj.Bridge.val]
        congr 1; funext k
        exact ih k (fun δ => a (k :: δ)) (fun δ => b (k :: δ)) fun γ hγ =>
          h (k :: γ) (CompT11.N.mem_leaves_node_t11.mpr ⟨k, γ, rfl, hγ⟩)
    unfold SC.Proj.tv SC.Proj.Bridge.occ
    rw [PTree.sub_nil, PTree.sub_nil]
    refine val_congr _ _ _ fun γ hγ => ?_
    unfold SC.Proj.sp D8.sigTD SC.Proj.pullS
    simp only [List.nil_append]
    rw [hlab_eq γ hγ]
    cases hlab : CompT11.layLab D.c γ with
    | none => rfl
    | some y =>
      by_cases hyu : y = D.u
      · subst hyu
        have hnotσ' : D.u ∉ σ' := by
          rw [(hleaf_inact γ hγ D.u hlab).2, hDu]
          exact hDu_not
        simp [mem_erase, hnotσ']
      · simp [mem_erase, hyu]

/-- Pointwise evaluation of `D8.atDepth` at `v = 1` for `.fore`, `.stop`, and `heat`:
collapses `(Z4)` directly to the real `(K3)`/`(K4)` quantities on `actT`. -/
theorem z4_eval_at_one (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    (w : Word d x.t) (I : IRec2 d) (i : D6.Index d x.t) {j : ℕ} {s₀ : Fin d} {u₀ : x.V} {n : ℕ}
    (hphys : D6.physical x w i = some (j, s₀))
    (hroot : D4.slotRoot x w j s₀ = some u₀)
    (hadj : x.P.GS.Adj (D6.vertex x w j) u₀)
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hn : D6.weight x w i (some (j, s₀)) ≠ 1 → 1 ≤ n)
    (η : Ω L p x) (hσ : η.1.1 ∈ indepSets x.P.G x.P.S) (hσ' : η.1.2.1 ∈ indepSets x.P.G x.P.S)
    (hstat : 0 < Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart
      (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1)
      (Hid2.status (D6.Grid L p x) (D6.hidden x L p).toV2 η.1))
    (hred : 0 < Hid2.redrawK (D7.PS x)
      (Hid2.act (D7.PS x) (D6.Grid L p x).hProm (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 η.1))
      η.1.1 η.1.2.1)
    (e : D8.Deform d)
    (he : ∀ sp v, e = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D (D8.slot x w i n)) sp) :
    let K := D6.Grid L p x
    let D := D8.slot x w i n
    let draw := D6.observed x L p η.1
    let rp := D6.actual x w L draw.status
    let pm := D8.status L p x w η i
    let pins := D8.terminals x K D e
    let st := D8.marks x D (pins ∪ D8.terminals x K D none) pm
    let sp : D8.Stops d := match e with | none => fun _ => false | some (s, _) => s
    let actTree := SC.Proj.actT K.bblk (T0D D) sp st
    let isReg := SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp
    (∀ r : RowD, r.ch = .fore → r.pos = j →
      D8.atDepth L p x w η I r i n e =
        if rp.stat i then ((SC.Words.yInc d (spinV η.1.1 (D6.vertex x w j)) (spinV η.1.1 u₀) : ℝ) : ℂ)
        else (((1 - spinV η.1.1 (D6.vertex x w j)) *
          (SCStops.pD d - SC.Proj.tv actTree (D8.sigTD D η.1.1) []) : ℝ) : ℂ)) ∧
    (∀ r : RowD, r.ch = .stop →
      D8.atDepth L p x w η I r i n e =
        if rp.stat i then 0
        else (SC.Proj.k4U K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap I.base r.pos)
          (T0D D) D.J (fun q => sp q = true) actTree isReg
          (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) : ℂ)) ∧
    (∀ (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (pm' : D8.Dart x → Bool),
      let st' := D8.marks x D (pins ∪ D8.terminals x K D none)
        (fun q => if q.2 = D8.zVD D z then false else pm' q)
      let act' := SC.Proj.actT K.bblk (T0D D) sp st'
      D8.heat x K D e pins η.1.1 g z pm' =
        ((match g with
          | none => SC.Proj.k3C K.Lblk act' isReg none (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) z
          | some g0 => SC.Proj.k4C K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
              (fun q => sp q = true) act' isReg (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) z) *
          SC.Proj.trD (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) z : ℝ)) := by
  intro K D draw rp pm pins st sp actTree isReg
  have hL : 1 ≤ K.Lblk := hK.2.1
  have hDu : D.u = D6.vertex x w j := by simp [D, D8.slot, hphys]
  have hstat_iff : rp.stat i = true ↔ D6.weight x w i (some (j, s₀)) = 1 := by
    simp [rp, D6.actual, D6.represent, hphys]
  have hyInc_indep : (1 - spinV η.1.1 (D6.vertex x w j)) *
      (SCStops.pD d - spinV η.1.1 u₀) =
      SC.Words.yInc d (spinV η.1.1 (D6.vertex x w j)) (spinV η.1.1 u₀) := by
    unfold SC.Words.yInc SCStops.pD spinV
    by_cases hv : D6.vertex x w j ∈ η.1.1
    · have hu : u₀ ∉ η.1.1 := fun hu => (mem_filter.mp hσ).2 _ hv _ hu hadj.1
      simp [hv, hu]
    · simp [hv]
  have hleaf_of_stat : rp.stat i = true → T0D D = leaf ∧ CompT11.layLab D.c [] = some u₀ := by
    intro hs
    have hw1 : D6.weight x w i (some (j, s₀)) = 1 := hstat_iff.mp hs
    have hT0 : SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n =
        ⟨∅, {[]}, fun _ => u₀⟩ := by
      simp [D6.cut, hw1, hroot, D6.pin, SCLevels.truncCut]
    have hDc : D.c = D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (some (j, s₀))) n) := by
      simp [D, D8.slot, hphys]
    have hS0 : D.c.S = ∅ := by rw [hDc]; exact cutC_S_empty x hd (by rw [hT0])
    have hlab0 : D.c.lab [] = u₀ := by rw [hDc, cutC_lab_nil x hd, hT0]
    refine ⟨?_, ?_⟩
    · unfold T0D CompT11.layT; simp [CompT11.treeOf, hS0]
    · simp [CompT11.layLab, CompT11.wordOf, hlab0]
  have hz4 : ∀ (sp0 : D8.Stops d) (st0 : D8.Stops d) (gap : ℕ) (σu : Bool)
      (τ : SC.Proj.Pos (d - 1) → Bool),
      SCShort.StopRootsOK K.Lblk K.bblk (T0D D) sp0 →
      (∀ ov, SCShort.OvOK K.Lblk K.bblk (T0D D) sp0 ov → ∀ v, SCShort.NotBelowOv ov v →
        SCShort.z4f K.Lblk K.bblk (T0D D) sp0 st0 ov τ 1 v =
          (SC.Proj.tf (SC.Proj.actT K.bblk (T0D D) sp0 st0) τ ov v : ℂ)) ∧
      (∀ ov, SCShort.OvOK K.Lblk K.bblk (T0D D) sp0 ov → ∀ z,
        SCShort.z4C K.Lblk K.bblk (T0D D) sp0 st0 ov σu τ 1 z =
          (SC.Proj.k3C K.Lblk (SC.Proj.actT K.bblk (T0D D) sp0 st0)
            (SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp0) ov σu τ z : ℂ)) ∧
      SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 gap (T0D D) D.J sp0 st0 σu τ 1 =
        (SC.Proj.k4U K.Lblk K.bblk K.Bbuf K.omegaK4 gap (T0D D) D.J (fun q => sp0 q = true)
          (SC.Proj.actT K.bblk (T0D D) sp0 st0)
          (SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp0) σu τ : ℂ) := by
    intro sp0 st0 gap σu τ hstop
    exact SCShort.z4_at_one (d - 1) (by omega)
      SC.Proj.k1_ofReal
      (fun hL' hb' T0 sp' hsp' st' => SC.Proj.layout_pieces_ok hL' hb' T0 sp' hsp' st')
      (fun {_ _ _} hL' {_ _ _ _ _} hc => SC.Proj.k4c_reach hL' hc)
      K.Lblk K.bblk K.Bbuf K.omegaK4 gap (T0D D) sp0 st0 D.J σu τ hL hb hstop
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Forecast row
    intro r hch hpos
    unfold D8.atDepth
    simp only [hch, hpos]
    by_cases hst_i : rp.stat i = true
    · rw [if_pos hst_i]
      have hdir : D6.atDepth x w L (D6.observed x L p η.1) i n = SCStops.pD d - spinV η.1.1 u₀ := by
        unfold D6.atDepth
        simp only [hphys]
        change (if rp.stat i = true then _ else _) = _
        rw [if_pos hst_i]
        simp [D6.direct, hroot, D6.observed, D6.draw, Hid2.drop, spinV]
        by_cases hu : u₀ ∈ η.1.1 <;> simp [hu]
      cases e with
      | none =>
        simp only [hdir, D8.vacancy, ← Complex.ofReal_mul, hyInc_indep]
      | some sv =>
        obtain ⟨sp0, v0⟩ := sv
        have hst_i' : (D6.actual x w L (D6.observed x L p η.1).status).stat i = true := hst_i
        simp only [hst_i', ↓reduceIte, hdir, D8.vacancy, ← Complex.ofReal_mul, hyInc_indep]
    · have hst_f : rp.stat i = false := Bool.eq_false_iff.mpr hst_i
      rw [if_neg hst_i]
      have hw_ne : D6.weight x w i (some (j, s₀)) ≠ 1 := fun h => hst_i (hstat_iff.mpr h)
      have hn1 : 1 ≤ n := hn hw_ne
      by_cases hv : D6.vertex x w j ∈ η.1.1
      · simp [D8.vacancy, spinV, hv]
      · obtain ⟨_, hcutD, _, _, _⟩ := slot_geom x w hd i hphys hroot hadj hw_ne hn1
        have hrowT : SCLevels.rowT x.P.GS (D6.vertex x w) rp.F i n (ConcreteD.bv draw.redraw) =
            SC.Proj.tv (SC.Proj.promAt (T0D D) (D8.marks x D (D8.terminals x K D none) pm))
              (D8.sigTD D η.1.1) [] :=
          rowT_eq_tv L p x hd w hphys hroot hadj hpre hpre_adj hw_ne hn1
            (Hid2.cube K (D6.hidden x L p).toV2 η.1)
            (Hid2.status K (D6.hidden x L p).toV2 η.1) η.1.1 η.1.2.1 hσ' hv hstat hred
        have hbase : D6.atDepth x w L draw i n =
            SCStops.pD d - SC.Proj.tv (SC.Proj.promAt (T0D D)
              (D8.marks x D (D8.terminals x K D none) pm)) (D8.sigTD D η.1.1) [] := by
          simp only [D6.atDepth, hphys]
          change (if rp.stat i = true then _ else _) = _
          rw [if_neg hst_i, hrowT]
        have hprom_eq : SC.Proj.promAt (T0D D) st =
            SC.Proj.promAt (T0D D) (D8.marks x D (D8.terminals x K D none) pm) := by
          have aux : ∀ (t : PTree (d - 1)) (s₁ s₂ : SC.Proj.Pos (d - 1) → Bool),
              (∀ γ ∈ SC.Proj.leaves t, s₁ γ = s₂ γ) → SC.Proj.promAt t s₁ = SC.Proj.promAt t s₂ := by
            intro t
            induction t with
            | leaf => intro _ _ _; rfl
            | node c ih =>
              intro s₁ s₂ h
              simp only [SC.Proj.promAt]
              have hleaf_eq : ∀ k : Fin (d - 1 + 1), SC.Proj.isLeaf (c k) = true → s₁ [k] = s₂ [k] := by
                intro k hk
                have hck : c k = leaf := by cases h' : c k <;> simp [h', SC.Proj.isLeaf] at hk ⊢
                exact h [k] (CompT11.N.mem_leaves_node_t11.mpr
                  ⟨k, [], rfl, by rw [hck]; exact CompT11.N.mem_leaves_leaf_t11.mpr rfl⟩)
              have hex : (∃ k, SC.Proj.isLeaf (c k) = true ∧ s₁ [k] = true) ↔
                  (∃ k, SC.Proj.isLeaf (c k) = true ∧ s₂ [k] = true) :=
                exists_congr fun k => and_congr_right fun hk => by rw [hleaf_eq k hk]
              by_cases h1 : ∃ k, SC.Proj.isLeaf (c k) = true ∧ s₁ [k] = true
              · rw [if_pos h1, if_pos (hex.mp h1)]
              · rw [if_neg h1, if_neg (mt hex.mpr h1)]
                congr 1; funext k
                exact ih k _ _ fun γ hγ => h (k :: γ) (CompT11.N.mem_leaves_node_t11.mpr ⟨k, γ, rfl, hγ⟩)
          refine aux (T0D D) _ _ fun γ hγ => ?_
          unfold st D8.marks
          congr 1
          rw [decide_eq_decide]
          by_cases hlab : (CompT11.layLab D.c γ).isSome
          · have horig : γ ∈ D8.terminals x K D none := mem_filter.mpr ⟨hγ, hlab⟩
            simp [horig]
          · have hnot1 : γ ∉ pins := fun h => hlab (mem_filter.mp h).2
            have hnot2 : γ ∉ D8.terminals x K D none := fun h => hlab (mem_filter.mp h).2
            simp [hnot1, hnot2]
        have htv_prom_red := (inactive_leaves_of_status_pos L p x w hphys hroot hadj hpre hpre_adj
          hcutD none (Hid2.cube K (D6.hidden x L p).toV2 η.1)
          (Hid2.status K (D6.hidden x L p).toV2 η.1) η.1.1 η.1.2.1 hstat hred).2
        have htv_act_red := (inactive_leaves_of_status_pos L p x w hphys hroot hadj hpre hpre_adj
          hcutD e (Hid2.cube K (D6.hidden x L p).toV2 η.1)
          (Hid2.status K (D6.hidden x L p).toV2 η.1) η.1.1 η.1.2.1 hstat hred).2
        cases e with
        | none =>
          have hact_eq : actTree = SC.Proj.promAt (T0D D) (D8.marks x D (D8.terminals x K D none) pm) := by
            simp only [actTree, sp, SC.Proj.actT, CompT11.shortAt_false_t11]
            exact hprom_eq
          change D8.vacancy L p x w η j * (D6.atDepth x w L draw i n : ℂ) = _
          rw [hbase, ← hact_eq, D8.vacancy, ← Complex.ofReal_mul]
        | some sv =>
          obtain ⟨sp0, v0⟩ := sv
          obtain ⟨rfl, hstop0⟩ := he sp0 v0 rfl
          have hact_eq : actTree = SC.Proj.actT K.bblk (T0D D) sp0 st := rfl
          have hz4f := (hz4 sp0 st 0 false (D8.sigTD D draw.redraw) hstop0).1
            none (fun _ _ h => nomatch h) [] (fun _ _ h => nomatch h)
          have hDO : SCShort.z4DO_f K.Lblk K.bblk (T0D D) sp0 st (D8.sigTD D draw.redraw) 1 =
              (SC.Proj.tv actTree (D8.sigTD D η.1.1) [] : ℂ) -
                (SC.Proj.tv (SC.Proj.promAt (T0D D) st) (D8.sigTD D η.1.1) [] : ℂ) := by
            unfold SCShort.z4DO_f
            rw [hz4f, ← hact_eq]
            simp only [SC.Proj.tf]
            have h1 : SC.Proj.tv actTree (D8.sigTD D draw.redraw) [] =
                SC.Proj.tv actTree (D8.sigTD D η.1.1) [] := htv_act_red
            have h2 : SC.Proj.tv (SC.Proj.promAt (T0D D) st) (D8.sigTD D draw.redraw) [] =
                SC.Proj.tv (SC.Proj.promAt (T0D D) st) (D8.sigTD D η.1.1) [] := by
              rw [hprom_eq]
              simp only [D8.layout, Finset.union_idempotent] at htv_prom_red
              exact htv_prom_red
            rw [h1, h2]
          change D8.vacancy L p x w η j * (if rp.stat i = true then (D6.atDepth x w L draw i n : ℂ)
            else (D6.atDepth x w L draw i n : ℂ) -
              SCShort.z4DO_f K.Lblk K.bblk (T0D D) sp0 st (D8.sigTD D draw.redraw) 1) = _
          rw [if_neg hst_i, hbase, ← hprom_eq, hDO, D8.vacancy]
          push_cast
          ring
  · -- (2) Stop row
    intro r hch
    unfold D8.atDepth
    simp only [hch]
    have hlink_eq : D8.link x K D e st draw.spin (D5.stopGap I.base r.pos) =
        (SC.Proj.k4U K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap I.base r.pos)
          (T0D D) D.J (fun q => sp q = true) actTree isReg
          (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) : ℂ) := by
      cases e with
      | none =>
        simp only [D8.link, SCShort.z4UOrig, actTree, isReg, sp, SC.Proj.actT,
          CompT11.shortAt_false_t11, Bool.false_eq_true, draw, D6.observed, D6.draw, Hid2.drop]
      | some sv =>
        obtain ⟨sp0, v0⟩ := sv
        obtain ⟨rfl, hstop0⟩ := he sp0 v0 rfl
        exact (hz4 sp0 st (D5.stopGap I.base r.pos) (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) hstop0).2.2
    rw [hlink_eq]
    by_cases hst_i : rp.stat i = true
    · rw [if_pos hst_i]
      obtain ⟨hT0_leaf, hlab0⟩ := hleaf_of_stat hst_i
      have hact_leaf : actTree = leaf := by
        simp [actTree, SC.Proj.actT, hT0_leaf, SC.Proj.shortAt, SC.Proj.promAt]
      unfold SC.Proj.k4U
      cases hc : SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 (D5.stopGap I.base r.pos)
          (T0D D) D.J (fun q => sp q = true) with
      | a =>
        rw [hact_leaf]
        have hvu : ¬ (D.u ∈ η.1.1 ∧ u₀ ∈ η.1.1) := fun ⟨h1, h2⟩ =>
          (mem_filter.mp hσ).2 _ h1 _ h2 (hDu ▸ hadj).1
        simp only [SC.Proj.tv, SC.Proj.Bridge.occ, PTree.sub_nil, SC.Proj.Bridge.val, SC.Proj.yT,
          SC.Proj.parS, ↓reduceIte, SC.Proj.sp, D8.sigTD, SC.Proj.pullS, hlab0, SC.Proj.bv]
        by_cases h1 : D.u ∈ η.1.1 <;> by_cases h2 : u₀ ∈ η.1.1 <;> simp_all
      | b => simp
      | d => simp
      | c =>
        exfalso
        obtain ⟨m, hm1, _, hreg⟩ := SC.Proj.k4c_reach hL hc
        have hreg0 : SC.Proj.isRegOf K.Lblk K.bblk (T0D D) sp [] = true := by
          simpa [SC.Proj.k4a, SC.Phi.K4.chainPath] using hreg 0 (by omega)
        rw [hT0_leaf] at hreg0
        unfold SC.Proj.isRegOf SC.Phi.Layout2.inheritLayout SC.Phi.Layout2.layoutT0
          SC.Phi.Layout2.layoutAux at hreg0
        simp [PTree.mx, SC.Phi.Layout2.blockKind, PTree.mn] at hreg0
    · rw [if_neg hst_i]
  · -- (3) Heat coefficient
    intro g z pm' st' act'
    unfold D8.heat
    cases e with
    | none =>
      have hact_eq : act' = SC.Proj.promAt (T0D D) st' := by
        simp [act', sp, SC.Proj.actT, CompT11.shortAt_false_t11]
      cases g <;>
        simp only [SCShort.z4KOrig, hact_eq, isReg, sp, st', Complex.ofReal_mul, Bool.false_eq_true]
    | some sv =>
      obtain ⟨sp0, v0⟩ := sv
      obtain ⟨rfl, hstop0⟩ := he sp0 v0 rfl
      have hz4C := (hz4 sp0 st' 0 (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) hstop0).2.1
      cases g with
      | none =>
        have h1 := hz4C none (fun _ _ h => nomatch h) z
        change SCShort.z4C K.Lblk K.bblk (T0D D) sp0 st' none (decide (D.u ∈ η.1.1))
          (D8.sigTD D η.1.1) 1 z * _ = _
        rw [h1]
        simp only [act', isReg, sp, Complex.ofReal_mul]
      | some g0 =>
        change SCShort.z4K K.Lblk K.bblk K.Bbuf K.omegaK4 (some g0) (T0D D) D.J sp0 st'
          (decide (D.u ∈ η.1.1)) (D8.sigTD D η.1.1) 1 z * _ = _
        simp only [SCShort.z4K, SC.Proj.k4C, act', isReg, sp]
        cases hc : SC.Phi.K4.k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g0 (T0D D) D.J
            (fun q => sp0 q = true) with
        | a => simp
        | b =>
          rw [hz4C none (fun _ _ h => nomatch h) z, Complex.ofReal_mul]
        | d =>
          rw [hz4C none (fun _ _ h => nomatch h) z, Complex.ofReal_mul]
        | c =>
          have hreach := SC.Proj.k4c_reach hL hc
          have hov : SCShort.OvOK K.Lblk K.bblk (T0D D) sp0
              (some (SC.Proj.k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J, SC.Proj.pN (d - 1))) := by
            intro a pa heq; cases heq; exact ⟨rfl, hreach⟩
          rw [hz4C _ hov z, Complex.ofReal_mul]

end CritFPTAS.CA1V2J.P7.altAgy
