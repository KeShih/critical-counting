import CritFPTAS.CA1V2_P16_alt_agy_SampleGood
import CritFPTAS.CA1V2_P15_Cuts
import CritFPTAS.CompT11N_fcCut_eq_tv

/-!
# CA-1 v2, P16 (`altAgy`). Exact Promotion Bridge (`tv_promAt_spin_eq_redraw` and `tv_promAt_eq_fcCut`)

On `SampleGood`, for every physical non-`stat` row `i` at truncation depth `1 ≤ r`:
1. **`physical_cut_adm`**: `D6.cut x w i (some a)` satisfies `IsCut`, `IsGeod`, `IsBal 4`, and
   `IsShortening` into `D6.forward`.
2. **`tv_promAt_spin_eq_redraw`**: every leaf of `promAt (T0D D) st` is inactive (`∉ act(u)`),
   so `sigTD D draw.spin = sigTD D draw.redraw` on all leaves of `promAt (T0D D) st`, and hence
   `tv (promAt (T0D D) st) (sigTD D draw.spin) y = tv (promAt (T0D D) st) (sigTD D draw.redraw) y`
   at every position `y`.
3. **`promAt_layT_eq_layT_promCut`** and **`tv_promAt_eq_fcCut`**: for every interior node
   `y ∈ nodes (promAt (T0D D) st)` with cut word `wy`,
   `tv (promAt (T0D D) st) (sigTD D draw.spin) y = SCLevels.fcCut x.P.GS (n+1) a_y (treeP T wy pm r) (bv draw.redraw)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi D4 P21 P16
open SC.Proj SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private lemma append_drop_of_prefix {α : Type*} {a b : List α} (h : a <+: b) :
    a ++ b.drop a.length = b := by
  obtain ⟨t, rfl⟩ := h; simp

/-! ## 1. Physical cut admissibility and `spin = redraw` on leaves of `promAt (T0D D) st` -/

section PhysicalCuts

/-- Admissibility (`IsCut`, `IsGeod`, `IsBal 4`, `IsShortening`) for any physical non-`stat` row. -/
theorem physical_cut_adm {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (i : D6.Index d x.t) (a : D6.Label d)
    (hphys : D6.physical x w i = some a)
    (hwgt : D6.weight x w i (some a) ≠ 1) :
    ∃ u : x.V,
      D4.slotRoot x w a.1 a.2 = some u ∧
      a.1 ≤ x.t ∧
      x.P.GS.Adj (D6.vertex x w a.1) u ∧
      IsCut x.P.GS d u (some (D6.vertex x w a.1)) (D6.cut x w i (some a)) ∧
      IsGeod d x.P.GS u (D6.cut x w i (some a)) ∧
      IsBal d (some (D6.vertex x w a.1)) 4 (D6.cut x w i (some a)) ∧
      IsShortening d (D6.cut x w i (some a)) (D6.forward x (D6.vertex x w a.1) u) := by
  have hu_ex : ∃ u, D4.slotRoot x w a.1 a.2 = some u := by
    cases hu : D4.slotRoot x w a.1 a.2 with
    | none => simp [D6.weight, hu] at hwgt
    | some u => exact ⟨u, rfl⟩
  obtain ⟨u, hu⟩ := hu_ex
  have ha_le : a.1 ≤ x.t := by
    cases i with
    | inr q =>
      have hqa : (q.1.val, q.2) = a := Option.some.inj hphys
      rw [← hqa]; exact Nat.le_of_lt_succ q.1.isLt
    | inl q =>
      change D6.request x w q = some a at hphys
      unfold D6.request at hphys
      dsimp only at hphys
      split_ifs at hphys with hcond
      · cases hk : D6.atFin d (q.2.2.2.val % (d + 2)) with
        | none => simp [hk] at hphys
        | some k =>
          simp only [hk, Option.bind_some] at hphys
          split_ifs at hphys
          · have hqa := Option.some.inj hphys
            rw [← hqa]; omega
  have hadj : x.P.GS.Adj (D6.vertex x w a.1) u := (P15.chosen_adj x ht w hw a u hu ha_le).1
  cases i with
  | inr q =>
    have hf := P15.forward hd x (D6.vertex x w a.1) u hadj
    have hcut_eq : D6.cut x w (.inr q) (some a) = D6.forward x (D6.vertex x w a.1) u := by
      simp [D6.cut, if_neg hwgt, D6.tree, hu]
    refine ⟨u, hu, ha_le, hadj, ?_, ?_, ?_, ?_⟩
    · rw [hcut_eq]; exact hf.cut
    · rw [hcut_eq]; exact hf.geod
    · rw [hcut_eq]; exact hf.bal
    · rw [hcut_eq]; exact ⟨Subset.rfl, subset_union_right, fun _ _ => rfl⟩
  | inl q =>
    have hw_lt : D6.weight x w (.inl q) (some a) < 1 := by
      apply lt_of_le_of_ne _ hwgt
      simp [D6.weight, hu]
    obtain ⟨hmc, hsh⟩ := P15.marked_cut hd x w q a u hu hadj hw_lt
    simp only [D6.tree, hu] at hsh
    exact ⟨u, hu, ha_le, hadj, hmc.cut, hmc.geod, hmc.bal, hsh⟩

/-- Structural characterization of leaves of `promAt T st`: every leaf is either a node of `T`
with a promoted leaf child, or a leaf of `T` which (when nonempty) is unpromoted (`st γ = false`). -/
lemma leaves_promAt_cases {n : ℕ} :
    ∀ (T : PTree n) (st : Pos n → Bool) (γ : Pos n),
      γ ∈ leaves (promAt T st) →
      (γ ∈ nodes T ∧ ∃ j : Fin (n + 1), γ ++ [j] ∈ leaves T ∧ st (γ ++ [j]) = true) ∨
      (γ ∈ leaves T ∧ (γ ≠ [] → st γ = false))
  | .leaf, _, γ, hγ => by
    simp only [promAt, leaves, mem_singleton] at hγ
    subst hγ
    exact Or.inr ⟨by simp [leaves], fun h => absurd rfl h⟩
  | .node c, st, γ, hγ => by
    unfold promAt at hγ
    by_cases hpr : ∃ i, isLeaf (c i) = true ∧ st [i] = true
    · rw [if_pos hpr] at hγ
      simp only [leaves, mem_singleton] at hγ
      subst hγ
      obtain ⟨i, hli, hsti⟩ := hpr
      refine Or.inl ⟨by simp [nodes], i, ?_, hsti⟩
      cases hci : c i with
      | leaf =>
        simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image]
        exact ⟨i, [], by simp [hci, leaves], rfl⟩
      | node _ => simp [hci, isLeaf] at hli
    · rw [if_neg hpr] at hγ
      simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image] at hγ
      obtain ⟨i, γ', hγ', rfl⟩ := hγ
      rcases leaves_promAt_cases (c i) (fun δ => st (i :: δ)) γ' hγ' with
        ⟨hn, j, hj, hst⟩ | ⟨hl, hst⟩
      · refine Or.inl ⟨?_, j, ?_, hst⟩
        · exact (mem_nodes_cons_t11 i γ').mpr hn
        · simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image]
          exact ⟨i, γ' ++ [j], hj, rfl⟩
      · refine Or.inr ⟨?_, fun _ => ?_⟩
        · simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image]
          exact ⟨i, γ', hl, rfl⟩
        · by_cases hγ'0 : γ' = []
          · subst hγ'0
            have hli : isLeaf (c i) = true := by
              cases hci : c i with
              | leaf => rfl
              | node c' =>
                rw [hci] at hl
                simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image] at hl
                obtain ⟨_, _, _, hc⟩ := hl
                exact (List.cons_ne_nil _ _ hc).elim
            cases hst' : st [i] with
            | false => rfl
            | true => exact (hpr ⟨i, hli, hst'⟩).elim
          · exact hst hγ'0

/-- `Bridge.val` depends only on the spin values at `leaves T`. -/
lemma val_congr_leaves {n : ℕ} :
    ∀ (T : PTree n) {f g : Pos n → ℝ},
      (∀ γ ∈ leaves T, f γ = g γ) → Bridge.val T f = Bridge.val T g
  | .leaf, f, g, h => h [] (by simp [leaves])
  | .node c, f, g, h => by
    simp only [Bridge.val]
    congr 1
    funext i
    refine val_congr_leaves (c i) fun δ hδ => h (i :: δ) ?_
    simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨i, δ, hδ, rfl⟩

/-- `Bridge.occ` (hence `SC.Proj.tv`) depends only on the spin values at `leaves T`. -/
lemma occ_congr_leaves {n : ℕ} :
    ∀ (T : PTree n) {f g : Pos n → ℝ},
      (∀ γ ∈ leaves T, f γ = g γ) → ∀ y : Pos n, Bridge.occ T f y = Bridge.occ T g y
  | .leaf, f, g, h, [] => by
    simp only [Bridge.occ, PTree.sub, List.nil_append]
    exact h [] (by simp [leaves])
  | .leaf, _, _, _, _ :: _ => by simp [Bridge.occ, PTree.sub]
  | .node c, f, g, h, [] => by
    simp only [Bridge.occ, PTree.sub, List.nil_append]
    exact val_congr_leaves (.node c) h
  | .node c, f, g, h, i :: y' => by
    simp only [Bridge.occ, PTree.sub, List.cons_append]
    exact occ_congr_leaves (c i) (fun δ hδ => h (i :: δ) (by
      simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image]
      exact ⟨i, δ, hδ, rfl⟩)) y'

/-- Membership of a status key in `D6.keys x` along any valid bare path and `G[S]` edge. -/
private lemma mem_D6_keys_of_bare {d : ℕ} (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (j : ℕ) (hj : j ≤ x.t) (k : Fin d) (z y : x.V) (hadj : x.P.GS.Adj z y) :
    ((D6.vertex x w j, ((D6.previous x w j).getD x.P.root, D6.vertex x w j), k, (z, y), 0) :
      Hid3.StKey x.V d 1) ∈ D6.keys x := by
  classical
  unfold D6.keys
  rw [mem_filter]
  refine ⟨mem_univ _, rfl, ?_, hadj.1⟩
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · right
    have h0 : D6.vertex x w 0 = x.P.root := SCB25.bareVtx_zero x.P w
    simp [D6.previous, h0]
  · left
    simp only [D6.previous, show j ≠ 0 by omega, ↓reduceIte, Option.getD_some]
    rw [D6.vertex_eq x w hw]
    have hbb := (SCLevelsN1518.bbOf_isBackbone x.P w hw).1 (j - 1) (by omega)
    have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
    rw [hsub] at hbb
    exact hbb.1

/-- On `SampleGood`, any `G[S]` edge `(z, y)` queried by `D6.promote` at a valid pivot forces the
target (`y` if promoted, `z` if unpromoted) outside the active set `𝒜(u)`. -/
lemma not_mem_act_of_promote {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (a : D6.Label d) (ha : a.1 ≤ x.t) (z y : x.V) (hadj : x.P.GS.Adj z y) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let X₀ := D6.hidden x L₀ p
    let A := Hid2.act (D7.PS x) K₀.hProm (Hid2.cube K₀ X₀.toV2 η)
    let pm := D6.promote x w (D6.observed x L₀ p η).status (some a)
    (pm z y = true → y ∉ A) ∧ (pm z y = false → z ∉ A) := by
  intro L₀ K₀ X₀ A pm
  have hK : K₀.Ok := P16.grid_ok hd Q ε h p x
  have h01 : ∀ t, 0 ≤ K₀.hProm t ∧ K₀.hProm t ≤ 1 := hK.2.2.2.2.2.2.2.1
  have hkey : ((D6.vertex x w a.1,
      ((D6.previous x w a.1).getD x.P.root, D6.vertex x w a.1), a.2, (z, y), 0) :
      Hid3.StKey x.V d 1) ∈ X₀.keys :=
    mem_D6_keys_of_bare x ht w hw a.1 ha a.2 z y hadj
  set key : X₀.toV2.St := ⟨(D6.vertex x w a.1,
      ((D6.previous x w a.1).getD x.P.root, D6.vertex x w a.1), a.2, (z, y), 0), hkey⟩
  have hst_eq : pm z y = η.2.2.1 key := by
    have hstD : X₀.stOfD (D6.vertex x w a.1)
        ((D6.previous x w a.1).getD x.P.root, D6.vertex x w a.1) a.2 (z, y) = some key := by
      unfold Hid3.HidIdx3.stOfD
      exact dif_pos hkey
    change (match X₀.stOfD (D6.vertex x w a.1)
        ((D6.previous x w a.1).getD x.P.root, D6.vertex x w a.1) a.2 (z, y) with
      | some k => η.2.2.1 k
      | none => false) = η.2.2.1 key
    rw [hstD]
  have hfac_pos : 0 < (if η.2.2.1 key then K₀.hProm (Hid2.cube K₀ X₀.toV2 η (z, y))
      else 1 - K₀.hProm (Hid2.cube K₀ X₀.toV2 η (z, y))) := by
    have hprod_pos : 0 < Hid2.statusLaw K₀.hProm X₀.toV2.stDart (Hid2.cube K₀ X₀.toV2 η) η.2.2.1 :=
      hgood.statusLaw_pos
    unfold Hid2.statusLaw at hprod_pos
    by_contra hle
    have hle0 : (if η.2.2.1 key then K₀.hProm (Hid2.cube K₀ X₀.toV2 η (z, y))
        else 1 - K₀.hProm (Hid2.cube K₀ X₀.toV2 η (z, y))) = 0 := by
      have hnn : 0 ≤ (if η.2.2.1 key then K₀.hProm (Hid2.cube K₀ X₀.toV2 η (z, y))
          else 1 - K₀.hProm (Hid2.cube K₀ X₀.toV2 η (z, y))) := by
        have := h01 (Hid2.cube K₀ X₀.toV2 η (z, y))
        split_ifs <;> linarith
      exact le_antisymm (le_of_not_gt hle) hnn
    have hzero : ∏ i : X₀.toV2.St,
        (if η.2.2.1 i then K₀.hProm (Hid2.cube K₀ X₀.toV2 η (X₀.toV2.stDart i))
         else 1 - K₀.hProm (Hid2.cube K₀ X₀.toV2 η (X₀.toV2.stDart i))) = 0 :=
      Finset.prod_eq_zero (mem_univ key) hle0
    linarith
  constructor
  · intro htrue hyA
    rw [hst_eq] at htrue
    rw [if_pos htrue] at hfac_pos
    have hact_yz := ((D7.mem_act_PS x K₀.hProm (Hid2.cube K₀ X₀.toV2 η) y).mp hyA) z hadj.symm
    linarith [hact_yz.2]
  · intro hfalse hzA
    rw [hst_eq] at hfalse
    rw [if_neg (by simp [hfalse])] at hfac_pos
    have hact_zy := ((D7.mem_act_PS x K₀.hProm (Hid2.cube K₀ X₀.toV2 η) z).mp hzA) y hadj
    linarith [hact_zy.1]

/-- On `SampleGood`, for every physical non-`stat` row `i` at truncation `1 ≤ r`, `draw.spin` and
`draw.redraw` agree on every leaf of `promAt (T0D D) st` — hence `tv` agrees at every position `y`. -/
theorem tv_promAt_spin_eq_redraw {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (ht : 1 ≤ x.t)
    (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a)
    (hwgt : D6.weight x w i (some a) ≠ 1)
    {r : ℕ} (hr : 1 ≤ r) (y : Pos n) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let draw := D6.observed x L₀ p η
    let D := D8.slot x w i r
    let pm : D8.Dart x → Bool := fun e => D6.promote x w draw.status (some a) e.1 e.2
    let st := D8.marks x D (D8.terminals x K₀ D none) pm
    tv (promAt (D8.T0D D) st) (D8.sigTD D draw.spin) y =
      tv (promAt (D8.T0D D) st) (D8.sigTD D draw.redraw) y := by
  intro L₀ K₀ draw D pm st
  obtain ⟨u, hu, ha_le, hadj, hcut, _, _, _⟩ :=
    physical_cut_adm hd x ht w hw i a hphys hwgt
  have hDc : D.c = truncCut (D6.cut x w i (some a)) r := by
    change D8.cutC x.P (truncCut (D6.cut x w i (D6.physical x w i)) r) = _
    rw [hphys]
    simp [D8.cutC]
  have hDu : D.u = D6.vertex x w a.1 := by
    change D6.vertex x w (((D6.physical x w i).map Prod.fst).getD i.st) = _
    rw [hphys]; rfl
  have hcut_r : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) D.c := by
    rw [hDc, P15.trunc_stop hcut (by omega : 0 < r)]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  have hreal : IsRealize x.P.GS (D6.vertex x w a.1) (D8.T0D D) (layLab D.c) :=
    CompT11.N.cut_realize_proof x.P.GS x.P.GS_degree_le hadj hcut_r
  unfold tv
  refine occ_congr_leaves (promAt (D8.T0D D) st) (fun γ hγ => ?_) y
  unfold sp D8.sigTD pullS
  cases hlab : layLab D.c γ with
  | none => rfl
  | some v =>
    have hv_not_act : v ∉ Hid2.act (D7.PS x) (D6.Grid (plan hd Q ε h) p x).hProm
        (Hid2.cube (D6.Grid (plan hd Q ε h) p x) (D6.hidden x (plan hd Q ε h) p).toV2 η) := by
      rcases leaves_promAt_cases (D8.T0D D) st γ hγ with
        ⟨hn, j, hj_leaf, hst_j⟩ | ⟨hl, hst_f⟩
      · have hst' : γ ++ [j] ∈ D8.terminals x K₀ D none ∧ pm (D8.occEdgeD D (γ ++ [j])) = true := by
          simpa [st, D8.marks] using hst_j
        have hlab_j_some : (layLab D.c (γ ++ [j])).isSome := (mem_filter.mp hst'.1).2
        obtain ⟨z, hlab_j⟩ := Option.isSome_iff_exists.mp hlab_j_some
        have hadj_vz : x.P.GS.Adj v z := hreal.2.2.1 γ hn j v z hlab hlab_j
        have hocc_j : D8.occEdgeD D (γ ++ [j]) = (z, v) := by
          unfold D8.occEdgeD
          simp [D8.zVD, hlab_j, hlab]
        rw [hocc_j] at hst'
        exact (not_mem_act_of_promote hd Q ε h p x ht w hw hgood a ha_le z v hadj_vz.symm).1 hst'.2
      · have hγ_ne : γ ≠ [] := by
          rintro rfl
          have hroot_node : ([] : Pos n) ∈ nodes (D8.T0D D) := by
            unfold D8.T0D layT
            simp only [treeOf, hcut_r.root_mem, ↓reduceIte]
            exact nil_mem_nodes_node_t11 _
          cases hT : D8.T0D D with
          | leaf => rw [hT] at hroot_node; exact not_mem_nodes_leaf_t11 [] hroot_node
          | node c =>
            rw [hT] at hl
            simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image] at hl
            obtain ⟨_, _, _, hc⟩ := hl
            exact List.cons_ne_nil _ _ hc
        have hst0 : st γ = false := hst_f hγ_ne
        have hterm : γ ∈ D8.terminals x K₀ D none :=
          mem_filter.mpr ⟨hl, by rw [hlab]; rfl⟩
        have hpm0 : pm (D8.occEdgeD D γ) = false := by
          simpa [st, D8.marks, hterm] using hst0
        have hsplit := List.dropLast_append_getLast hγ_ne
        have hpar_node : γ.dropLast ∈ nodes (D8.T0D D) := by
          have haux : ∀ (T : PTree n) (p : Pos n), p ∈ leaves T → p ≠ [] → p.dropLast ∈ nodes T := by
            intro T
            induction T with
            | leaf =>
              intro p hp hne
              simp only [leaves, mem_singleton] at hp
              exact (hne hp).elim
            | node c ih =>
              intro p hp hne
              simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image] at hp
              obtain ⟨j, p', hp', rfl⟩ := hp
              cases p' with
              | nil => exact nil_mem_nodes_node_t11 c
              | cons k p'' =>
                change j :: (k :: p'').dropLast ∈ nodes (node c)
                exact (mem_nodes_cons_t11 j _).mpr (ih j (k :: p'') hp' (List.cons_ne_nil _ _))
          exact haux (D8.T0D D) γ hl hγ_ne
        obtain ⟨z, hlab_par⟩ := Option.isSome_iff_exists.mp (hreal.1 γ.dropLast hpar_node)
        have hlab_step : layLab D.c (γ.dropLast ++ [γ.getLast hγ_ne]) = some v := by
          rw [hsplit]; exact hlab
        have hadj_zv : x.P.GS.Adj z v :=
          hreal.2.2.1 γ.dropLast hpar_node (γ.getLast hγ_ne) z v hlab_par hlab_step
        have hocc_γ : D8.occEdgeD D γ = (v, z) := by
          unfold D8.occEdgeD
          simp [D8.zVD, hlab, hγ_ne, hlab_par]
        rw [hocc_γ] at hpm0
        exact (not_mem_act_of_promote hd Q ε h p x ht w hw hgood a ha_le v z hadj_zv.symm).2 hpm0
    have hiff : v ∈ draw.spin ↔ v ∈ draw.redraw := by
      have hagree := hgood.agree_off_act
      have hmem := Finset.ext_iff.mp hagree v
      simp only [mem_sdiff, hv_not_act, not_false_eq_true, and_true] at hmem
      exact hmem.symm
    simp only [hiff]

end PhysicalCuts

/-! ## 2. Exact tree equality `promAt (layT T) st = layT (promCut T pm)` and `tv = fcCut` -/

section PromCutBridge

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma usedL_promCut_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {T : Cut V (n + 1)} (hcut : IsCut G (n + 1) u (some v) T)
    (pm : V → V → Bool) {γ : Wd (n + 1)} (hγ : γ ∈ (promCut T pm).S) :
    usedL (promCut T pm) γ = usedL T γ := by
  have hγ_no : ∀ q ∈ promPar T pm, ¬ q <+: γ := (mem_filter.mp hγ).2
  unfold usedL
  refine List.filter_congr fun i _ => ?_
  simp only [decide_eq_decide, mem_union]
  constructor
  · rintro (hS | hP)
    · exact Or.inl (mem_filter.mp hS).1
    · rcases mem_union.mp hP with h1 | h2
      · exact Or.inr (mem_filter.mp h1).1
      · exact Or.inl (P15.Certs.parent_mem hcut (mem_filter.mp h2).1)
  · rintro (hS | hP)
    · by_cases hex : ∃ q ∈ promPar T pm, q <+: γ ++ [i]
      · obtain ⟨q, hq, hpre⟩ := hex
        have hqeq : q = γ ++ [i] := by
          by_contra hne
          have hpre' : q <+: γ := by
            have := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre hne
            rwa [List.dropLast_concat] at this
          exact hγ_no q hq hpre'
        subst hqeq
        right
        refine mem_union_right _ (mem_filter.mpr ⟨hq, fun q' hq' hpre' => ?_⟩)
        by_contra hne
        have hpre'' : q' <+: γ := by
          have := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre' hne
          rwa [List.dropLast_concat] at this
        exact hγ_no q' hq' hpre''
      · push_neg at hex
        exact Or.inl (mem_filter.mpr ⟨hS, hex⟩)
    · right
      refine mem_union_left _ (mem_filter.mpr ⟨hP, fun q hq hpre => ?_⟩)
      have hne : q ≠ γ ++ [i] := fun he =>
        disjoint_left.mp hcut.disj (P15.Certs.parent_mem hcut (he ▸ hq)) hP
      have hpre' : q <+: γ := by
        have := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre hne
        rwa [List.dropLast_concat] at this
      exact hγ_no q hq hpre'

private lemma slotOf_promCut_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {T : Cut V (n + 1)} (hcut : IsCut G (n + 1) u (some v) T)
    (pm : V → V → Bool) {γ : Wd (n + 1)} (hγ : γ ∈ (promCut T pm).S) (j : Fin (n + 1)) :
    slotOf (promCut T pm) γ j = slotOf T γ j := by
  unfold slotOf; rw [usedL_promCut_eq hcut pm hγ]

/-- `treeOf` is independent of fuel above the maximum interior depth. -/
lemma treeOf_fuel_eq (T : Cut V (n + 1)) :
    ∀ (f₁ f₂ : ℕ) (γ : Wd (n + 1)),
      (∀ w ∈ T.S, γ <+: w → w.length < γ.length + f₁) →
      (∀ w ∈ T.S, γ <+: w → w.length < γ.length + f₂) →
      treeOf T f₁ γ = treeOf T f₂ γ
  | 0, _, γ, hf₁, _ => by
    have hnot : γ ∉ T.S := fun h => by have := hf₁ γ h (List.prefix_refl _); omega
    rw [treeOf_not_mem_t11 T hnot, treeOf_not_mem_t11 T hnot]
  | _, 0, γ, _, hf₂ => by
    have hnot : γ ∉ T.S := fun h => by have := hf₂ γ h (List.prefix_refl _); omega
    rw [treeOf_not_mem_t11 T hnot, treeOf_not_mem_t11 T hnot]
  | f₁ + 1, f₂ + 1, γ, hf₁, hf₂ => by
    by_cases hγ : γ ∈ T.S
    · simp only [treeOf, hγ, ↓reduceIte]
      congr 1; funext j
      cases hs : slotOf T γ j with
      | none => rfl
      | some i =>
        refine treeOf_fuel_eq T f₁ f₂ (γ ++ [i]) ?_ ?_
        · intro w hw hpre
          have := hf₁ w hw ((List.prefix_append γ [i]).trans hpre)
          simp only [List.length_append, List.length_singleton] at this ⊢; omega
        · intro w hw hpre
          have := hf₂ w hw ((List.prefix_append γ [i]).trans hpre)
          simp only [List.length_append, List.length_singleton] at this ⊢; omega
    · simp [treeOf, hγ]

private lemma mem_leaves_treeOf_iff (T : Cut V (n + 1)) :
    ∀ (f : ℕ) (γ : Wd (n + 1)) (p : Pos n),
      (∀ w ∈ T.S, γ <+: w → w.length < γ.length + f) →
      p ∈ leaves (treeOf T f γ) →
      ∀ δ, wordOf T γ p = some δ → δ ∉ T.S
  | 0, γ, p, hf, hp, δ, hw => by
    have hγ : γ ∉ T.S := fun h => by have := hf γ h (List.prefix_refl _); omega
    simp only [treeOf, leaves, mem_singleton] at hp
    subst hp
    cases hw; exact hγ
  | f + 1, γ, p, hf, hp, δ, hw => by
    by_cases hγ : γ ∈ T.S
    · simp only [treeOf, hγ, ↓reduceIte] at hp
      cases p with
      | nil =>
        simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image] at hp
        obtain ⟨_, _, _, hc⟩ := hp
        exact (List.cons_ne_nil _ _ hc).elim
      | cons j p' =>
        simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image, List.cons.injEq] at hp
        obtain ⟨j', q, hq, heq1, heq2⟩ := hp
        rw [heq1, heq2] at hq
        rw [wordOf_cons_t11] at hw
        cases hs : slotOf T γ j with
        | none => simp [hs] at hw
        | some i =>
          simp only [hs, Option.bind_some] at hw
          simp only [hs] at hq
          exact mem_leaves_treeOf_iff T f (γ ++ [i]) p' (fun w hws hpre => by
            have := hf w hws ((List.prefix_append γ [i]).trans hpre)
            simp only [List.length_append, List.length_singleton] at this ⊢; omega) hq δ hw
    · simp only [treeOf, hγ, ↓reduceIte, leaves, mem_singleton] at hp
      subst hp
      cases hw
      exact hγ

private lemma promAt_treeOf_eq_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z, G.degree z ≤ n + 1 + 1) {u v : V} {T : Cut V (n + 1)}
    (hvu : G.Adj v u) (hcut : IsCut G (n + 1) u (some v) T) (pm : V → V → Bool) :
    let st : Pos n → Bool := fun q =>
      decide (q ∈ leaves (layT T) ∧ (layLab T q).isSome) &&
      pm ((layLab T q).getD v) (if q = [] then v else (layLab T q.dropLast).getD v)
    ∀ (f : ℕ) (γ : Wd (n + 1)) (p : Pos n),
      wordOf T [] p = some γ →
      (∀ q ∈ promPar T pm, q <+: γ → q = γ) →
      (∀ w ∈ T.S, γ <+: w → w.length < γ.length + f) →
      promAt (treeOf T f γ) (fun δ => st (p ++ δ)) = treeOf (promCut T pm) f γ := by
  intro st f
  induction f with
  | zero =>
    intro γ p _ _ hf
    have hnot : γ ∉ T.S := fun h => by have := hf γ h (List.prefix_refl _); omega
    have hnotP : γ ∉ (promCut T pm).S := fun h => hnot (mem_filter.mp h).1
    rw [treeOf_not_mem_t11 T hnot, treeOf_not_mem_t11 _ hnotP]; rfl
  | succ f ih =>
    intro γ p hwp hno hf
    by_cases hγS : γ ∈ T.S
    · by_cases hγP : γ ∈ promPar T pm
      · have hnotS : γ ∉ (promCut T pm).S := fun h =>
          (mem_filter.mp h).2 γ hγP (List.prefix_refl _)
        rw [treeOf_not_mem_t11 _ hnotS]
        simp only [treeOf, hγS, ↓reduceIte, promAt]
        split_ifs with hif
        · rfl
        · exfalso; apply hif
          obtain ⟨δ, hδf, hδdrop⟩ := mem_image.mp hγP
          obtain ⟨hδP, hδne, hpm_δ⟩ := mem_filter.mp hδf
          set i := δ.getLast hδne
          have hδeq : γ ++ [i] = δ := by rw [← hδdrop]; exact List.dropLast_append_getLast hδne
          have hiU : i ∈ usedL T γ := (mem_usedL_t11 T).mpr (by rw [hδeq]; exact mem_union_right _ hδP)
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hiU
          have hle := CompT11.N.kids_le_proof G hdeg hvu hcut hγS
          let j : Fin (n + 1) := ⟨idx, by omega⟩
          have hsj : slotOf T γ j = some i := by
            unfold slotOf; rw [List.getElem?_eq_getElem hidx, hget]
          have hnotSi : γ ++ [i] ∉ T.S := by
            rw [hδeq]; exact disjoint_right.mp hcut.disj hδP
          refine ⟨j, ?_, ?_⟩
          · simp only [hsj, treeOf_not_mem_t11 T hnotSi f, isLeaf]
          · have hwpj : wordOf T [] (p ++ [j]) = some δ := by
              rw [CompT11.N.wordOf_append_t11, hwp, Option.bind_some, hsj, Option.map_some, hδeq]
            have hlab_pj : layLab T (p ++ [j]) = some (T.lab δ) := by simp [layLab, hwpj]
            have hlab_p : layLab T p = some (T.lab γ) := by simp [layLab, hwp]
            have hleaf_pj : p ++ [j] ∈ leaves (layT T) := by
              have hsub_aux : ∀ (F : ℕ) (γ0 : Wd (n + 1)) (q : Pos n),
                  (∀ w ∈ T.S, γ0 <+: w → w.length < γ0.length + F) →
                  wordOf T γ0 q = some γ → q ++ [j] ∈ leaves (treeOf T F γ0) := by
                intro F
                induction F with
                | zero =>
                  intro γ0 q hF hq
                  have := hF γ hγS (wordOf_spec_t11 T γ0 q γ hq).2.1
                  have hlen := (wordOf_spec_t11 T γ0 q γ hq).1
                  omega
                | succ F ihF =>
                  intro γ0 q hF hq
                  have hγ0S : γ0 ∈ T.S :=
                    SCCutsPre.prefix_mem_S hcut γ hγS γ0 (wordOf_spec_t11 T γ0 q γ hq).2.1
                  simp only [treeOf, hγ0S, ↓reduceIte]
                  cases q with
                  | nil =>
                    have hγ0eq : γ0 = γ := Option.some.inj hq
                    subst hγ0eq
                    simp only [List.nil_append, leaves, mem_biUnion, mem_univ, true_and, mem_image]
                    exact ⟨j, [], by simp [hsj, treeOf_not_mem_t11 T hnotSi F, leaves], rfl⟩
                  | cons k q' =>
                    rw [wordOf_cons_t11] at hq
                    cases hsk : slotOf T γ0 k with
                    | none => simp [hsk] at hq
                    | some i0 =>
                      simp only [hsk, Option.bind_some] at hq
                      simp only [List.cons_append, leaves, mem_biUnion, mem_univ, true_and, mem_image]
                      refine ⟨k, q' ++ [j], ?_, rfl⟩
                      simp only [hsk]
                      exact ihF (γ0 ++ [i0]) q' (fun w hws hpre => by
                        have := hF w hws ((List.prefix_append γ0 [i0]).trans hpre)
                        simp only [List.length_append, List.length_singleton] at this ⊢; omega) hq
              exact hsub_aux (T.S.sup List.length + 1) [] p
                (fun w hws _ => by simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hws))
                hwp
            have hlab_p : layLab T p = some (T.lab δ.dropLast) := by
              rw [hδdrop]; simp [layLab, hwp]
            have hne_pj : p ++ [j] ≠ [] := by simp
            simp only [st, hleaf_pj, hlab_pj, Option.isSome_some, and_self, decide_true,
              Bool.true_and, Option.getD_some, hne_pj, ↓reduceIte, List.dropLast_concat, hlab_p,
              hpm_δ]
      · have hγ_promS : γ ∈ (promCut T pm).S :=
          mem_filter.mpr ⟨hγS, fun q hq hpre => hγP ((hno q hq hpre) ▸ hq)⟩
        simp only [treeOf, hγS, hγ_promS, ↓reduceIte, promAt]
        split_ifs with hif
        · exfalso
          obtain ⟨j, hlj, hstj⟩ := hif
          simp only [st, Bool.and_eq_true, decide_eq_true_eq] at hstj
          obtain ⟨⟨_, hsome⟩, hpm_t⟩ := hstj
          have hwpj : wordOf T [] (p ++ [j]) = (slotOf T γ j).map (fun i => γ ++ [i]) := by
            rw [CompT11.N.wordOf_append_t11, hwp, Option.bind_some]
          cases hsj : slotOf T γ j with
          | none => simp [layLab, hwpj, hsj] at hsome
          | some i =>
            rw [hsj] at hlj hwpj
            have hnotSi : γ ++ [i] ∉ T.S := by
              intro hSi
              cases f with
              | zero =>
                have := hf (γ ++ [i]) hSi (List.prefix_append γ [i])
                simp only [List.length_append, List.length_singleton] at this; omega
              | succ f' =>
                simp [treeOf, hSi, isLeaf] at hlj
            have hPi : γ ++ [i] ∈ T.P :=
              (mem_union.mp (slotOf_mem_t11 T hsj)).resolve_left hnotSi
            have hlab_pj : layLab T (p ++ [j]) = some (T.lab (γ ++ [i])) := by
              simp [layLab, hwpj]
            have hlab_p : layLab T p = some (T.lab γ) := by simp [layLab, hwp]
            simp only [hlab_pj, Option.getD_some, List.append_ne_nil_of_right_ne_nil,
              List.cons_ne_nil, not_false_eq_true, ↓reduceIte, List.dropLast_concat, hlab_p] at hpm_t
            have hmemP : γ ∈ promPar T pm :=
              mem_image.mpr ⟨γ ++ [i], mem_filter.mpr ⟨hPi, by simp, by simpa using hpm_t⟩, by simp⟩
            exact hγP hmemP
        · congr 1; funext j
          rw [slotOf_promCut_eq hcut pm hγ_promS j]
          cases hsj : slotOf T γ j with
          | none => rfl
          | some i =>
            have hwpj : wordOf T [] (p ++ [j]) = some (γ ++ [i]) := by
              rw [CompT11.N.wordOf_append_t11, hwp, Option.bind_some, hsj, Option.map_some]
            have hno' : ∀ q ∈ promPar T pm, q <+: γ ++ [i] → q = γ ++ [i] := by
              intro q hq hpre
              by_contra hne
              have hpre' : q <+: γ := by
                have := SCCutsPre.N.cut_bal_aux.prefix_dropLast_of_ne hpre hne
                rwa [List.dropLast_concat] at this
              exact (mem_filter.mp hγ_promS).2 q hq hpre'
            have hf' : ∀ w ∈ T.S, γ ++ [i] <+: w → w.length < (γ ++ [i]).length + f := by
              intro w hws hpre
              have := hf w hws ((List.prefix_append γ [i]).trans hpre)
              simp only [List.length_append, List.length_singleton] at this ⊢; omega
            have hfun : (fun δ => st (p ++ j :: δ)) = (fun δ => st ((p ++ [j]) ++ δ)) := by
              funext δ; simp [List.append_assoc]
            rw [hfun]
            exact ih (γ ++ [i]) (p ++ [j]) hwpj hno' hf'
    · have hnotP : γ ∉ (promCut T pm).S := fun h => hγS (mem_filter.mp h).1
      rw [treeOf_not_mem_t11 T hγS, treeOf_not_mem_t11 _ hnotP]; rfl

/-- Exact tree identity `promAt (layT T) st = layT (promCut T pm)`. -/
theorem promAt_layT_eq_layT_promCut {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z, G.degree z ≤ n + 1 + 1) {u v : V} {T : Cut V (n + 1)}
    (hvu : G.Adj v u) (hcut : IsCut G (n + 1) u (some v) T) (pm : V → V → Bool) :
    let st : Pos n → Bool := fun q =>
      decide (q ∈ leaves (layT T) ∧ (layLab T q).isSome) &&
      pm ((layLab T q).getD v) (if q = [] then v else (layLab T q.dropLast).getD v)
    promAt (layT T) st = layT (promCut T pm) := by
  intro st
  have h1 := promAt_treeOf_eq_aux hdeg hvu hcut pm (T.S.sup List.length + 1) [] [] rfl
    (fun q _ hpre => List.prefix_nil.mp hpre)
    (fun w hws _ => by simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hws))
  simp only [List.nil_append] at h1
  unfold layT
  rw [h1]
  refine treeOf_fuel_eq (promCut T pm) _ _ [] ?_ ?_
  · intro w hw _
    have hws : w ∈ T.S := (mem_filter.mp hw).1
    simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hws)
  · intro w hw _
    simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw)

/-- `subCut (promCut T pm) wy = promCut (subCut T wy) pm` whenever `wy ∈ (promCut T pm).S`. -/
theorem subCut_promCut_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {T : Cut V (n + 1)} (hcut : IsCut G (n + 1) u (some v) T)
    (pm : V → V → Bool) {wy : Wd (n + 1)} (hwy : wy ∈ (promCut T pm).S) :
    subCut (promCut T pm) wy = promCut (subCut T wy) pm := by
  have hwyS : wy ∈ T.S := (mem_filter.mp hwy).1
  have hwy_no : ∀ q ∈ promPar T pm, ¬ q <+: wy := (mem_filter.mp hwy).2
  have hpar_iff : ∀ δ : Wd (n + 1), δ ∈ promPar (subCut T wy) pm ↔ wy ++ δ ∈ promPar T pm := by
    intro δ
    constructor
    · intro hδ
      obtain ⟨γ', hγ'f, rfl⟩ := mem_image.mp hδ
      obtain ⟨hγ'P, hγ'ne, hpm'⟩ := mem_filter.mp hγ'f
      obtain ⟨γ, hγf, hdrop⟩ := mem_image.mp hγ'P
      obtain ⟨hγP, hpre⟩ := mem_filter.mp hγf
      have hγeq : wy ++ γ' = γ := by rw [← hdrop]; exact append_drop_of_prefix hpre
      have hdl : (wy ++ γ').dropLast = wy ++ γ'.dropLast := by
        rw [List.dropLast_append_of_ne_nil hγ'ne]
      refine mem_image.mpr ⟨γ, mem_filter.mpr ⟨hγP, by rw [← hγeq]; simp [hγ'ne], ?_⟩, ?_⟩
      · rw [← hγeq, hdl]; exact hpm'
      · rw [← hγeq, hdl]
    · intro hδ
      obtain ⟨γ, hγf, hdrop⟩ := mem_image.mp hδ
      obtain ⟨hγP, hγne, hpm'⟩ := mem_filter.mp hγf
      have hpre_wy : wy <+: γ := (List.prefix_append wy δ).trans
        (hdrop ▸ SCCutsPre.N.cut_bal_aux.dropLast_prefix γ)
      set γ' := γ.drop wy.length
      have hγeq : wy ++ γ' = γ := append_drop_of_prefix hpre_wy
      have hγ'ne : γ' ≠ [] := by
        intro h0
        rw [h0, List.append_nil] at hγeq
        exact disjoint_left.mp hcut.disj hwyS (hγeq ▸ hγP)
      have hdl : wy ++ γ'.dropLast = wy ++ δ := by
        rw [← List.dropLast_append_of_ne_nil hγ'ne, hγeq, hdrop]
      have hdl' : γ'.dropLast = δ := List.append_cancel_left hdl
      refine mem_image.mpr ⟨γ', mem_filter.mpr ⟨mem_image.mpr ⟨γ, mem_filter.mpr ⟨hγP, hpre_wy⟩, rfl⟩,
        hγ'ne, ?_⟩, hdl'⟩
      change pm (T.lab (wy ++ γ')) (T.lab (wy ++ γ'.dropLast)) = true
      rw [hγeq, ← List.dropLast_append_of_ne_nil hγ'ne, hγeq]; exact hpm'
  have hpre_extend : ∀ {q δ : Wd (n + 1)}, q ∈ promPar T pm → q <+: wy ++ δ →
      ∃ q0 ∈ promPar (subCut T wy) pm, q = wy ++ q0 ∧ q0 <+: δ := by
    intro q δ hq hpre
    have hcases := List.prefix_or_prefix_of_prefix hpre (List.prefix_append wy δ)
    rcases hcases with hqw | hwq
    · exact (hwy_no q hq hqw).elim
    · refine ⟨q.drop wy.length, ?_, (append_drop_of_prefix hwq).symm, ?_⟩
      · exact (hpar_iff _).mpr (by rw [append_drop_of_prefix hwq]; exact hq)
      · obtain ⟨t, ht⟩ := hpre
        have ht' : wy ++ (q.drop wy.length ++ t) = wy ++ δ := by
          rw [← List.append_assoc, append_drop_of_prefix hwq, ht]
        exact ⟨t, List.append_cancel_left ht'⟩
  have hS : (subCut (promCut T pm) wy).S = (promCut (subCut T wy) pm).S := by
    ext δ
    change δ ∈ (((T.S.filter fun γ => ∀ q ∈ promPar T pm, ¬ q <+: γ).filter (wy <+: ·)).image
        (fun γ => γ.drop wy.length)) ↔
      δ ∈ ((T.S.filter (wy <+: ·)).image (fun γ => γ.drop wy.length)).filter
        (fun γ => ∀ q ∈ promPar (subCut T wy) pm, ¬ q <+: γ)
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨γ, ⟨⟨hγS, hno⟩, hpre⟩, rfl⟩
      refine ⟨⟨γ, ⟨hγS, hpre⟩, rfl⟩, fun q0 hq0 hqpre => ?_⟩
      have hqpre' : wy ++ q0 <+: γ := by
        rw [← append_drop_of_prefix hpre]
        obtain ⟨t, ht⟩ := hqpre; exact ⟨t, by rw [List.append_assoc, ht]⟩
      exact hno (wy ++ q0) ((hpar_iff q0).mp hq0) hqpre'
    · rintro ⟨⟨γ, ⟨hγS, hpre⟩, rfl⟩, hno⟩
      refine ⟨γ, ⟨⟨hγS, fun q hq hqpre => ?_⟩, hpre⟩, rfl⟩
      rw [← append_drop_of_prefix hpre] at hqpre
      obtain ⟨q0, hq0, _, hq0p⟩ := hpre_extend hq hqpre
      exact hno q0 hq0 hq0p
  have hP : (subCut (promCut T pm) wy).P = (promCut (subCut T wy) pm).P := by
    ext δ
    change δ ∈ (((T.P.filter (fun γ => ∀ q ∈ promPar T pm, ¬ q <+: γ) ∪
          (promPar T pm).filter (fun q => ∀ q' ∈ promPar T pm, q' <+: q → q' = q)).filter
          (wy <+: ·)).image (fun γ => γ.drop wy.length)) ↔
      δ ∈ (((T.P.filter (wy <+: ·)).image (fun γ => γ.drop wy.length)).filter
          (fun γ => ∀ q ∈ promPar (subCut T wy) pm, ¬ q <+: γ) ∪
        (promPar (subCut T wy) pm).filter
          (fun q => ∀ q' ∈ promPar (subCut T wy) pm, q' <+: q → q' = q))
    simp only [mem_image, mem_filter, mem_union]
    constructor
    · rintro ⟨γ, ⟨(⟨hγP, hno⟩ | ⟨hγpar, hmin⟩), hpre⟩, rfl⟩
      · left
        refine ⟨⟨γ, ⟨hγP, hpre⟩, rfl⟩, fun q0 hq0 hqpre => ?_⟩
        have hqpre' : wy ++ q0 <+: γ := by
          rw [← append_drop_of_prefix hpre]
          obtain ⟨t, ht⟩ := hqpre; exact ⟨t, by rw [List.append_assoc, ht]⟩
        exact hno (wy ++ q0) ((hpar_iff q0).mp hq0) hqpre'
      · right
        refine ⟨(hpar_iff _).mpr (by rw [append_drop_of_prefix hpre]; exact hγpar),
          fun q0 hq0 hqpre => ?_⟩
        have hqpre' : wy ++ q0 <+: γ := by
          rw [← append_drop_of_prefix hpre]
          obtain ⟨t, ht⟩ := hqpre; exact ⟨t, by rw [List.append_assoc, ht]⟩
        have heq := hmin (wy ++ q0) ((hpar_iff q0).mp hq0) hqpre'
        rw [← append_drop_of_prefix hpre] at heq
        exact List.append_cancel_left heq
    · rintro (⟨⟨γ, ⟨hγP, hpre⟩, rfl⟩, hno⟩ | ⟨hδpar, hmin⟩)
      · refine ⟨γ, ⟨Or.inl ⟨hγP, fun q hq hqpre => ?_⟩, hpre⟩, rfl⟩
        rw [← append_drop_of_prefix hpre] at hqpre
        obtain ⟨q0, hq0, _, hq0p⟩ := hpre_extend hq hqpre
        exact hno q0 hq0 hq0p
      · refine ⟨wy ++ δ, ⟨Or.inr ⟨(hpar_iff δ).mp hδpar, fun q hq hqpre => ?_⟩,
          List.prefix_append wy δ⟩, by simp⟩
        obtain ⟨q0, hq0, rfl, hq0p⟩ := hpre_extend hq hqpre
        rw [hmin q0 hq0 hq0p]
  exact congrArg₂ (fun s p => Cut.mk (d := n + 1) s p (fun δ => T.lab (wy ++ δ))) hS hP

/-- `usedL (subCut U wy) δ = usedL U (wy ++ δ)` for any cut `U` and `wy`. -/
private lemma usedL_subCut_eq (U : Cut V (n + 1)) {wy : Wd (n + 1)} (δ : Wd (n + 1)) :
    usedL (subCut U wy) δ = usedL U (wy ++ δ) := by
  unfold usedL
  refine List.filter_congr fun i _ => ?_
  rw [decide_eq_decide]
  simp only [subCut, mem_union, mem_image, mem_filter]
  constructor
  · rintro (⟨γ, ⟨hS, hpre⟩, hdrop⟩ | ⟨γ, ⟨hP, hpre⟩, hdrop⟩)
    · have hγ : wy ++ (δ ++ [i]) = γ := by rw [← hdrop]; exact append_drop_of_prefix hpre
      rw [← List.append_assoc] at hγ; left; rwa [hγ]
    · have hγ : wy ++ (δ ++ [i]) = γ := by rw [← hdrop]; exact append_drop_of_prefix hpre
      rw [← List.append_assoc] at hγ; right; rwa [hγ]
  · rintro (hS | hP)
    · left; exact ⟨wy ++ δ ++ [i], ⟨hS, by rw [List.append_assoc]; exact List.prefix_append _ _⟩,
        by rw [List.append_assoc]; simp⟩
    · right; exact ⟨wy ++ δ ++ [i], ⟨hP, by rw [List.append_assoc]; exact List.prefix_append _ _⟩,
        by rw [List.append_assoc]; simp⟩

private lemma wordOf_subCut_eq (U : Cut V (n + 1)) (wy : Wd (n + 1)) :
    ∀ (δ : Wd (n + 1)) (p : Pos n),
      wordOf U (wy ++ δ) p = (wordOf (subCut U wy) δ p).map (wy ++ ·)
  | _, [] => rfl
  | δ, j :: p => by
    rw [wordOf_cons_t11, wordOf_cons_t11]
    have hs : slotOf (subCut U wy) δ j = slotOf U (wy ++ δ) j := by
      unfold slotOf; rw [usedL_subCut_eq]
    rw [← hs]
    cases slotOf (subCut U wy) δ j with
    | none => rfl
    | some i =>
      simp only [Option.bind_some]
      rw [List.append_assoc]
      exact wordOf_subCut_eq U wy (δ ++ [i]) p

private lemma treeOf_subCut_eq (U : Cut V (n + 1)) (wy : Wd (n + 1)) :
    ∀ (f : ℕ) (δ : Wd (n + 1)),
      treeOf (subCut U wy) f δ = treeOf U f (wy ++ δ)
  | 0, _ => rfl
  | f + 1, δ => by
    have hmem : δ ∈ (subCut U wy).S ↔ wy ++ δ ∈ U.S := by
      simp only [subCut, mem_image, mem_filter]
      constructor
      · rintro ⟨γ, ⟨hS, hpre⟩, hdrop⟩
        have : wy ++ δ = γ := by rw [← hdrop]; exact append_drop_of_prefix hpre
        rwa [this]
      · intro hS
        exact ⟨wy ++ δ, ⟨hS, List.prefix_append wy δ⟩, by simp⟩
    simp only [treeOf, hmem]
    split_ifs with h
    · congr 1; funext j
      have hs : slotOf (subCut U wy) δ j = slotOf U (wy ++ δ) j := by
        unfold slotOf; rw [usedL_subCut_eq]
      rw [hs]
      cases slotOf U (wy ++ δ) j with
      | none => rfl
      | some i =>
        dsimp only
        rw [List.append_assoc]
        exact treeOf_subCut_eq U wy f (δ ++ [i])
    · rfl

/-- Subtree of `layT U` at any interior node `y` equals `layT (subCut U wy)`. -/
lemma layT_sub_eq_layT_subCut {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {U : Cut V (n + 1)} (hcut : IsCut G (n + 1) u (some v) U)
    {y : Pos n} {wy : Wd (n + 1)} (hwy : wy ∈ U.S) (hword : wordOf U [] y = some wy) :
    (layT U).sub y = some (layT (subCut U wy)) := by
  have haux : ∀ (f : ℕ) (γ0 : Wd (n + 1)) (q : Pos n),
      (∀ w ∈ U.S, γ0 <+: w → w.length < γ0.length + f) →
      wordOf U γ0 q = some wy →
      (treeOf U f γ0).sub q = some (treeOf U (f - q.length) wy) := by
    intro f
    induction f with
    | zero =>
      intro γ0 q hf hq
      have := hf wy hwy (wordOf_spec_t11 U γ0 q wy hq).2.1
      have hlen := (wordOf_spec_t11 U γ0 q wy hq).1
      omega
    | succ f ih =>
      intro γ0 q hf hq
      have hγ0S : γ0 ∈ U.S :=
        SCCutsPre.prefix_mem_S hcut wy hwy γ0 (wordOf_spec_t11 U γ0 q wy hq).2.1
      cases q with
      | nil =>
        have hγ0 : γ0 = wy := Option.some.inj hq
        subst hγ0; simp [PTree.sub]
      | cons j q' =>
        rw [wordOf_cons_t11] at hq
        cases hs : slotOf U γ0 j with
        | none => simp [hs] at hq
        | some i =>
          simp only [hs, Option.bind_some] at hq
          simp only [treeOf, hγ0S, ↓reduceIte, PTree.sub, hs, List.length_cons,
            Nat.succ_sub_succ_eq_sub]
          exact ih (γ0 ++ [i]) q' (fun w hws hpre => by
            have := hf w hws ((List.prefix_append γ0 [i]).trans hpre)
            simp only [List.length_append, List.length_singleton] at this ⊢; omega) hq
  have hsub := haux (U.S.sup List.length + 1) [] y
    (fun w hws _ => by simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hws)) hword
  unfold layT
  rw [hsub]
  congr 1
  have hnil : treeOf U (U.S.sup List.length + 1 - y.length) wy =
      treeOf (subCut U wy) (U.S.sup List.length + 1 - y.length) [] := by
    rw [treeOf_subCut_eq U wy _ [], List.append_nil]
  rw [hnil]
  refine treeOf_fuel_eq (subCut U wy) _ _ [] ?_ ?_
  · intro w hw _
    obtain ⟨γ, hγf, rfl⟩ := mem_image.mp hw
    obtain ⟨hγS, hpre⟩ := mem_filter.mp hγf
    have hle := Finset.le_sup (f := List.length) hγS
    have hwy_len : wy.length = y.length := by simpa using (wordOf_spec_t11 U [] y wy hword).1
    have hpre_len : wy.length ≤ γ.length := hpre.length_le
    simp only [List.length_drop, List.length_nil, zero_add]
    omega
  · intro w hw _
    simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw)

/-- `subCut U wy` is a valid forward cut rooted at `U.lab wy` with predecessor `a_y`. -/
lemma isCut_subCut {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {U : Cut V (n + 1)} (hvu : G.Adj v u) (hcut : IsCut G (n + 1) u (some v) U)
    {wy : Wd (n + 1)} (hwy : wy ∈ U.S) :
    let a_y := if wy = [] then v else U.lab wy.dropLast
    G.Adj a_y (U.lab wy) ∧ IsCut G (n + 1) (U.lab wy) (some a_y) (subCut U wy) := by
  intro a_y
  have hadj_ay : G.Adj a_y (U.lab wy) := by
    by_cases h0 : wy = []
    · subst h0; simp only [a_y, ↓reduceIte, hcut.root_lab]; exact hvu
    · simp only [a_y, h0, ↓reduceIte]; exact hcut.adj wy (mem_union_left _ hwy) h0
  have hS_iff : ∀ δ, δ ∈ (subCut U wy).S ↔ wy ++ δ ∈ U.S := fun δ => by
    simp only [subCut, mem_image, mem_filter]
    exact ⟨fun ⟨γ, ⟨hS, hp⟩, hd⟩ => by rwa [← append_drop_of_prefix hp, hd] at hS,
      fun hS => ⟨wy ++ δ, ⟨hS, List.prefix_append _ _⟩, by simp⟩⟩
  have hP_iff : ∀ δ, δ ∈ (subCut U wy).P ↔ wy ++ δ ∈ U.P := fun δ => by
    simp only [subCut, mem_image, mem_filter]
    exact ⟨fun ⟨γ, ⟨hP, hp⟩, hd⟩ => by rwa [← append_drop_of_prefix hp, hd] at hP,
      fun hP => ⟨wy ++ δ, ⟨hP, List.prefix_append _ _⟩, by simp⟩⟩
  have hSP_iff : ∀ δ, δ ∈ (subCut U wy).S ∪ (subCut U wy).P ↔ wy ++ δ ∈ U.S ∪ U.P := fun δ => by
    simp only [mem_union, hS_iff, hP_iff]
  refine ⟨hadj_ay, {
    root_mem := (hS_iff []).mpr (by simpa using hwy)
    root_lab := by simp [subCut]
    disj := disjoint_left.mpr fun δ hS hP =>
      disjoint_left.mp hcut.disj ((hS_iff δ).mp hS) ((hP_iff δ).mp hP)
    par_mem := fun δ hSP hne => (hS_iff _).mpr <| by
      rw [← List.dropLast_append_of_ne_nil hne]
      exact hcut.par_mem (wy ++ δ) ((hSP_iff δ).mp hSP) (by simp [hne])
    adj := fun δ hSP hne => by
      change G.Adj (U.lab (wy ++ δ.dropLast)) (U.lab (wy ++ δ))
      rw [← List.dropLast_append_of_ne_nil hne]
      exact hcut.adj (wy ++ δ) ((hSP_iff δ).mp hSP) (by simp [hne])
    inj := fun δ₁ h₁ δ₂ h₂ heq =>
      List.append_cancel_left (hcut.inj ((hS_iff δ₁).mp h₁) ((hS_iff δ₂).mp h₂) heq)
    bdry_out := fun δ hP δ' hS => hcut.bdry_out _ ((hP_iff δ).mp hP) _ ((hS_iff δ').mp hS)
    kids_inj := fun δ i j hi hj heq => by
      have hi' : (wy ++ δ) ++ [i] ∈ U.S ∪ U.P := by
        rw [List.append_assoc]; exact (hSP_iff _).mp hi
      have hj' : (wy ++ δ) ++ [j] ∈ U.S ∪ U.P := by
        rw [List.append_assoc]; exact (hSP_iff _).mp hj
      have heq' : U.lab ((wy ++ δ) ++ [i]) = U.lab ((wy ++ δ) ++ [j]) := by
        simpa [subCut, List.append_assoc] using heq
      exact hcut.kids_inj (wy ++ δ) i j hi' hj' heq'
    complete := fun δ hS z hz => by
      rcases hcut.complete (wy ++ δ) ((hS_iff δ).mp hS) z hz with ⟨hne, hzeq⟩ | ⟨h0, hpre⟩ | ⟨i, hi, hzi⟩
      · by_cases hδ : δ = []
        · subst hδ
          right; left
          refine ⟨rfl, ?_⟩
          simp only [List.append_nil] at hne hzeq
          simp only [a_y, hne, ↓reduceIte, hzeq]
        · left
          refine ⟨hδ, ?_⟩
          change z = U.lab (wy ++ δ.dropLast)
          rw [← List.dropLast_append_of_ne_nil hδ]; exact hzeq
      · have hwy0 : wy = [] := (List.append_eq_nil_iff.mp h0).1
        have hδ0 : δ = [] := (List.append_eq_nil_iff.mp h0).2
        right; left
        refine ⟨hδ0, ?_⟩
        simp only [a_y, hwy0, ↓reduceIte]
        exact hpre
      · right; right
        refine ⟨i, (hSP_iff _).mpr (by rwa [← List.append_assoc]), by simpa [subCut, List.append_assoc] using hzi⟩
    no_back := fun δ i hi => by
      have hi' : (wy ++ δ) ++ [i] ∈ U.S ∪ U.P := by
        rw [List.append_assoc]; exact (hSP_iff _).mp hi
      constructor
      · intro hδne
        change U.lab (wy ++ (δ ++ [i])) ≠ U.lab (wy ++ δ.dropLast)
        rw [← List.append_assoc, ← List.dropLast_append_of_ne_nil hδne]
        exact (hcut.no_back (wy ++ δ) i hi').1 (by simp [hδne])
      · intro hδ0
        subst hδ0
        by_cases hwy0 : wy = []
        · subst hwy0
          simp only [a_y, ↓reduceIte, subCut, List.nil_append]
          exact (hcut.no_back [] i hi').2 rfl
        · simp only [a_y, hwy0, ↓reduceIte, subCut, ne_eq, Option.some.injEq]
          exact ((hcut.no_back wy i (by simpa using hi')).1 hwy0).symm
    pre_out := fun a ha δ hS heq => by
      obtain rfl := Option.some.inj ha
      by_cases hwy0 : wy = []
      · subst hwy0
        simp only [a_y, ↓reduceIte] at heq
        exact hcut.pre_out v rfl δ (by simpa using (hS_iff δ).mp hS) heq
      · simp only [a_y, hwy0, ↓reduceIte] at heq
        have hparS : wy.dropLast ∈ U.S := hcut.par_mem wy (mem_union_left _ hwy) hwy0
        have heqW := hcut.inj ((hS_iff δ).mp hS) hparS heq
        have hlen := congrArg List.length heqW
        rw [List.length_append, List.length_dropLast] at hlen
        have := List.length_pos_iff.mpr hwy0
        omega
  }⟩

/-- Main exact bridge: on `SampleGood`, for any physical non-`stat` row `i` and truncation `1 ≤ r`,
at any interior node `y ∈ nodes (promAt (T0D D) st)` with cut word `wy`, `tv` of `draw.spin` equals
`SCLevels.fcCut` of `draw.redraw` on `treeP (D6.cut x w i (some a)) wy pm r`. -/
theorem tv_promAt_eq_fcCut {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (ht : 1 ≤ x.t)
    (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a)
    (hwgt : D6.weight x w i (some a) ≠ 1)
    {r : ℕ} (hr : 1 ≤ r)
    {y : Pos n} {wy : Wd (n + 1)}
    (hwy : wy ∈ (promCut (truncCut (D6.cut x w i (some a)) r)
      (D6.promote x w (D6.observed x (plan hd Q ε h) p η).status (some a))).S)
    (hword : wordOf (truncCut (D6.cut x w i (some a)) r) [] y = some wy) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let draw := D6.observed x L₀ p η
    let D := D8.slot x w i r
    let T := D6.cut x w i (some a)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st := D8.marks x D (D8.terminals x K₀ D none) pm
    let a_y := if wy = [] then D6.vertex x w a.1 else T.lab wy.dropLast
    tv (promAt (D8.T0D D) st) (D8.sigTD D draw.spin) y =
      SCLevels.fcCut x.P.GS (n + 1) a_y (SCLevels.treeP T wy pmFn r)
        (ConcreteD.bv draw.redraw) := by
  intro L₀ K₀ draw D T pmFn pm st a_y
  rw [tv_promAt_spin_eq_redraw hd Q ε h p x ht w hw hgood i a hphys hwgt hr y]
  obtain ⟨u, hu, ha_le, hadj, hcut, hgeod, _, _⟩ :=
    physical_cut_adm hd x ht w hw i a hphys hwgt
  have hDc : D.c = truncCut T r := by
    change D8.cutC x.P (truncCut (D6.cut x w i (D6.physical x w i)) r) = truncCut T r
    rw [hphys]; simp [D8.cutC, T]
  have hDu : D.u = D6.vertex x w a.1 := by
    change D6.vertex x w (((D6.physical x w i).map Prod.fst).getD i.st) = _
    rw [hphys]; rfl
  have hcut_r : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) (truncCut T r) := by
    rw [P15.trunc_stop hcut (by omega : 0 < r)]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut
  have hst_eq : st = fun q =>
      decide (q ∈ leaves (layT (truncCut T r)) ∧ (layLab (truncCut T r) q).isSome) &&
      pmFn ((layLab (truncCut T r) q).getD (D6.vertex x w a.1))
        (if q = [] then D6.vertex x w a.1 else (layLab (truncCut T r) q.dropLast).getD (D6.vertex x w a.1)) := by
    funext q
    simp only [st, D8.marks, D8.terminals, D8.layout, D8.T0D, D8.occEdgeD, D8.zVD, pm, hDc, hDu,
      mem_filter]
  have hprom_eq : promAt (D8.T0D D) st = layT (promCut (truncCut T r) pmFn) := by
    unfold D8.T0D
    rw [hDc, hst_eq]
    exact promAt_layT_eq_layT_promCut x.P.GS_degree_le hadj hcut_r pmFn
  have hroot_prom : [] ∈ (promCut (truncCut T r) pmFn).S := by
    refine mem_filter.mpr ⟨hcut_r.root_mem, fun q hq hpre => ?_⟩
    have hq0 : q = [] := List.prefix_nil.mp hpre
    subst hq0
    exact (mem_filter.mp hwy).2 [] hq List.nil_prefix
  have hcut_prom : IsCut x.P.GS (n + 1) u (some (D6.vertex x w a.1)) (promCut (truncCut T r) pmFn) := by
    rw [P15.Certs.prom_stop hcut_r hroot_prom]
    exact SCCutsPre.N.cut_ext_aux.stopAt_isCut hcut_r
  have hword_prom : wordOf (promCut (truncCut T r) pmFn) [] y = some wy := by
    have haux : ∀ (γ0 : Wd (n + 1)) (q : Pos n),
        wordOf (truncCut T r) γ0 q = some wy →
        wordOf (promCut (truncCut T r) pmFn) γ0 q = some wy := by
      intro γ0 q
      induction q generalizing γ0 with
      | nil => intro hq; exact hq
      | cons j q' ih =>
        intro hq
        have hpre : γ0 <+: wy := (wordOf_spec_t11 (truncCut T r) γ0 (j :: q') wy hq).2.1
        have hγ0_prom : γ0 ∈ (promCut (truncCut T r) pmFn).S :=
          SCCutsPre.prefix_mem_S hcut_prom wy hwy γ0 hpre
        rw [wordOf_cons_t11] at hq ⊢
        rw [slotOf_promCut_eq hcut_r pmFn hγ0_prom j]
        cases hs : slotOf (truncCut T r) γ0 j with
        | none => simp [hs] at hq
        | some idx =>
          simp only [hs, Option.bind_some] at hq ⊢
          exact ih (γ0 ++ [idx]) hq
    exact haux [] y hword
  set U := promCut (truncCut T r) pmFn
  have hsubU : subCut U wy = SCLevels.treeP T wy pmFn r :=
    subCut_promCut_eq hcut_r pmFn hwy
  have hlay_sub : (layT U).sub y = some (layT (subCut U wy)) :=
    layT_sub_eq_layT_subCut hcut_prom hwy hword_prom
  obtain ⟨hadj_ay, hcut_y⟩ := isCut_subCut hadj hcut_prom hwy
  have hay_eq : (if wy = [] then D6.vertex x w a.1 else U.lab wy.dropLast) = a_y := rfl
  rw [hay_eq] at hadj_ay hcut_y
  set σ₀ : x.V → Bool := ConcreteD.bv draw.redraw
  set σ' : x.V → Bool := Function.update σ₀ a_y false
  have hfc_eq : SCLevels.fcCut x.P.GS (n + 1) a_y (SCLevels.treeP T wy pmFn r) σ₀ =
      SCLevels.fcCut x.P.GS (n + 1) a_y (SCLevels.treeP T wy pmFn r) σ' := by
    unfold SCLevels.fcCut
    have hupd : Function.update σ' a_y false = Function.update σ₀ a_y false := by
      funext z; by_cases hz : z = a_y <;> simp [σ', hz]
    rw [hupd]
  have hσ'_pos : 0 < SCCutsPre.muC x.P.GS (n + 1) σ' := by
    unfold SCCutsPre.muC SCProb.hcMu
    refine div_pos ?_ (CompT11.N.hcZ_pos_t11 x.P.GS fun _ => (lamc_pos hd).le)
    unfold SCProb.hcWeight
    have hind : IsIndep x.P.GS (SCProb.occSet σ') := by
      have hind_orig : IsIndep x.P.G draw.redraw := (mem_filter.mp hgood.indep_redraw).2
      intro z₁ hz₁ z₂ hz₂ hadj12
      have h1 : z₁ ∈ draw.redraw := by
        have h1' := (mem_occSet_t11 σ' z₁).mp hz₁
        by_cases hza : z₁ = a_y
        · simp [σ', hza] at h1'
        · simp only [σ', Function.update_of_ne hza, σ₀, ConcreteD.bv, decide_eq_true_eq] at h1'
          exact h1'
      have h2 : z₂ ∈ draw.redraw := by
        have h2' := (mem_occSet_t11 σ' z₂).mp hz₂
        by_cases hza : z₂ = a_y
        · simp [σ', hza] at h2'
        · simp only [σ', Function.update_of_ne hza, σ₀, ConcreteD.bv, decide_eq_true_eq] at h2'
          exact h2'
      exact hind_orig z₁ h1 z₂ h2 hadj12.1
    rw [if_pos hind]
    exact Finset.prod_pos fun _ _ => lamc_pos hd
  have hσ'_ay : σ' a_y = false := by simp [σ']
  have hfc_tv := CompT11.N.fcCut_eq_tv_proof hd x.P.GS x.P.GS_degree_le hadj_ay
    (hsubU ▸ hcut_y) σ' hσ'_pos hσ'_ay
  rw [hfc_eq, hfc_tv, ← hsubU]
  rw [hprom_eq]
  change Bridge.occ (layT U) (sp (D8.sigTD D draw.redraw)) y =
    Bridge.occ (layT (subCut U wy)) (sp (pullS (layLab (subCut U wy)) (SCProb.occSet σ'))) []
  unfold Bridge.occ
  rw [hlay_sub, sub_nil]
  refine val_congr_leaves (layT (subCut U wy)) fun δ hδ => ?_
  unfold sp D8.sigTD pullS
  have hword_δ : wordOf (truncCut T r) [] (y ++ δ) = (wordOf (subCut U wy) [] δ).map (wy ++ ·) := by
    have h2 : ∀ (q : Pos n) (γ0 : Wd (n + 1)) (γ1 : Wd (n + 1)),
        wordOf (truncCut T r) γ0 q = some γ1 →
        ∀ (q' : Pos n), wordOf (truncCut T r) γ0 (q ++ q') = wordOf (truncCut T r) γ1 q' := by
      intro q
      induction q with
      | nil =>
        intro γ0 γ1 h1 q'
        have := Option.some.inj h1; subst this; rfl
      | cons j q1 ih =>
        intro γ0 γ1 h1 q'
        rw [List.cons_append, wordOf_cons_t11]
        rw [wordOf_cons_t11] at h1
        cases hs : slotOf (truncCut T r) γ0 j with
        | none => simp [hs] at h1
        | some idx =>
          simp only [hs, Option.bind_some] at h1 ⊢
          exact ih (γ0 ++ [idx]) γ1 h1 q'
    rw [h2 y [] wy hword δ, ← wordOf_subCut_eq U wy [] δ, List.append_nil]
    have haux_leaf : ∀ (f : ℕ) (γ0 : Wd (n + 1)) (q : Pos n),
        (∀ w ∈ U.S, γ0 <+: w → w.length < γ0.length + f) →
        q ∈ leaves (treeOf U f γ0) →
        wordOf (truncCut T r) γ0 q = wordOf U γ0 q := by
      intro f
      induction f with
      | zero =>
        intro γ0 q _ hq
        simp only [treeOf, leaves, mem_singleton] at hq
        subst hq; rfl
      | succ f ih =>
        intro γ0 q hf hq
        by_cases hγ0U : γ0 ∈ U.S
        · simp only [treeOf, hγ0U, ↓reduceIte] at hq
          cases q with
          | nil =>
            simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image] at hq
            obtain ⟨_, _, _, hc⟩ := hq
            exact (List.cons_ne_nil _ _ hc).elim
          | cons j q' =>
            simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image, List.cons.injEq] at hq
            obtain ⟨j', q'', hq'', heq1, heq2⟩ := hq
            rw [heq1, heq2] at hq''
            rw [wordOf_cons_t11, wordOf_cons_t11, ← slotOf_promCut_eq hcut_r pmFn hγ0U j]
            cases hs : slotOf U γ0 j with
            | none => rfl
            | some idx =>
              simp only [hs, Option.bind_some] at hq'' ⊢
              exact ih (γ0 ++ [idx]) q' (fun w hws hpre => by
                have := hf w hws ((List.prefix_append γ0 [idx]).trans hpre)
                simp only [List.length_append, List.length_singleton] at this ⊢; omega) hq''
        · simp only [treeOf, hγ0U, ↓reduceIte, leaves, mem_singleton] at hq
          subst hq; rfl
    have hδ' : δ ∈ leaves (treeOf U (U.S.sup List.length + 1) wy) := by
      have htr : treeOf (subCut U wy) (U.S.sup List.length + 1) [] = layT (subCut U wy) := by
        unfold layT
        refine treeOf_fuel_eq (subCut U wy) _ _ [] ?_ ?_
        · intro w hw _
          obtain ⟨γ, hγf, rfl⟩ := mem_image.mp hw
          have hle := Finset.le_sup (f := List.length) (mem_filter.mp hγf).1
          simp only [List.length_drop, List.length_nil, zero_add]; omega
        · intro w hw _
          simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw)
      rw [← htr, treeOf_subCut_eq U wy _ [], List.append_nil] at hδ
      exact hδ
    exact haux_leaf (U.S.sup List.length + 1) wy δ
      (fun w hws _ => by have := Finset.le_sup (f := List.length) hws; omega) hδ'
  have hlab_eq : layLab D.c (y ++ δ) = layLab (subCut U wy) δ := by
    unfold layLab
    rw [hDc, hword_δ]
    cases wordOf (subCut U wy) [] δ with
    | none => rfl
    | some wδ => rfl
  rw [hlab_eq, List.nil_append]
  cases hlv : layLab (subCut U wy) δ with
  | none => rfl
  | some v =>
    have hv_ne_ay : v ≠ a_y := by
      unfold layLab at hlv
      cases hwd : wordOf (subCut U wy) [] δ with
      | none => simp [hwd] at hlv
      | some wδ =>
        rw [hwd, Option.map_some, Option.some.injEq] at hlv
        have hnotS : wδ ∉ (subCut U wy).S :=
          mem_leaves_treeOf_iff (subCut U wy) ((subCut U wy).S.sup List.length + 1) [] δ
            (fun w hw _ => by simpa using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hw))
            hδ wδ hwd
        have hwδ_ne : wδ ≠ [] := fun h0 => hnotS (h0 ▸ hcut_y.root_mem)
        have hδ_ne : δ ≠ [] := fun h0 => hwδ_ne (by subst h0; exact (Option.some.inj hwd).symm)
        have hwδSP : wδ ∈ (subCut U wy).S ∪ (subCut U wy).P :=
          (wordOf_spec_t11 (subCut U wy) [] δ wδ hwd).2.2 hδ_ne
        have hSP_T : wy ++ wδ ∈ T.S ∪ T.P := by
          have h1 : wy ++ wδ ∈ U.S ∪ U.P := by
            rcases mem_union.mp hwδSP with hS | hP
            · obtain ⟨γ, hγf, hdrop⟩ := mem_image.mp hS
              have : wy ++ wδ = γ := by rw [← hdrop]; exact append_drop_of_prefix (mem_filter.mp hγf).2
              exact mem_union_left _ (this ▸ (mem_filter.mp hγf).1)
            · obtain ⟨γ, hγf, hdrop⟩ := mem_image.mp hP
              have : wy ++ wδ = γ := by rw [← hdrop]; exact append_drop_of_prefix (mem_filter.mp hγf).2
              exact mem_union_right _ (this ▸ (mem_filter.mp hγf).1)
          have hU_short : IsShortening (n + 1) U (truncCut T r) := by
            dsimp only [U]
            rw [P15.Certs.prom_stop hcut_r hroot_prom]
            exact ⟨SCCutsPre.N.cut_ext_aux.stopAt_S_sub, SCCutsPre.N.cut_ext_aux.stopAt_P_sub, fun _ _ => rfl⟩
          have hr_short : IsShortening (n + 1) (truncCut T r) T := by
            rw [P15.trunc_stop hcut (by omega : 0 < r)]
            exact ⟨SCCutsPre.N.cut_ext_aux.stopAt_S_sub, SCCutsPre.N.cut_ext_aux.stopAt_P_sub, fun _ _ => rfl⟩
          have htot := P15.shorter hU_short hr_short
          rcases mem_union.mp h1 with hS | hP
          · exact mem_union_left _ (htot.1 hS)
          · exact htot.2.1 hP
        have hv_eq : T.lab (wy ++ wδ) = v := hlv
        have hdist_v : x.P.GS.dist u v = (wy ++ wδ).length := by
          rw [← hv_eq]; exact hgeod (wy ++ wδ) hSP_T
        by_cases hwy0 : wy = []
        · subst hwy0
          simp only [a_y, ↓reduceIte]
          intro hv_eq_u
          have hdist_pre : x.P.GS.dist u (D6.vertex x w a.1) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
          rw [hv_eq_u, hdist_pre, List.nil_append] at hdist_v
          cases wδ with
          | nil => exact hwδ_ne rfl
          | cons k wδ' =>
            cases wδ' with
            | nil =>
              have hnb := (hcut.no_back [] k (by simpa using hSP_T)).2 rfl
              have hv_eq' : T.lab [k] = D6.vertex x w a.1 := by simpa using hv_eq.trans hv_eq_u
              exact hnb (congrArg some hv_eq'.symm)
            | cons _ _ => simp at hdist_v
        · simp only [a_y, hwy0, ↓reduceIte]
          intro hv_eq_par
          have hwy_T : wy ∈ T.S := (mem_filter.mp (mem_filter.mp hwy).1).1
          have hpar_T : wy.dropLast ∈ T.S := hcut.par_mem wy (mem_union_left _ hwy_T) hwy0
          have hdist_par : x.P.GS.dist u (T.lab wy.dropLast) = wy.dropLast.length :=
            hgeod wy.dropLast (mem_union_left _ hpar_T)
          rw [hv_eq_par, hdist_par, List.length_append, List.length_dropLast] at hdist_v
          have h1 := List.length_pos_iff.mpr hwy0
          have h2 := List.length_pos_iff.mpr hwδ_ne
          omega
    have hmem_iff : v ∈ SCProb.occSet σ' ↔ v ∈ draw.redraw := by
      rw [mem_occSet_t11]
      simp only [σ', Function.update_of_ne hv_ne_ay, σ₀, ConcreteD.bv, decide_eq_true_eq]
    simp [hmem_iff]

end PromCutBridge

end CritFPTAS.CA1V2J.P16.altAgy
end
