import CritFPTAS.CA1V2_P7K_S4_shape
import CritFPTAS.CA1V2_P7_alt_agy_Eval

/-!
# CA-1 v2, P7K, Step 4 (piece 4d, physical half). Tree facts at a heat-bath node

For a slot `D = D8.slot x w i n` whose layout has an interior node `z` labelled by the heat-bath
site `y`, with `y` active for the cube and the status table in the support of the status law:

* `slot_nondeg`, `slot_geom'`: the slot is a genuine cut (the degenerate `D6.pin` cuts and the
  zero truncation have no interior), so agy `slot_geom` applies (cut, balance, realization);
* `leaf_label_ne`: no pin of the actual tree `promAt (layout) st` is labelled `y`
  (projection.md:104: "an active terminal has all its occurrences promoted with certainty"; the
  forced absences of `D8.heat` concern the children of the node `z` only);
* `k3Nb_sub`: the declared spin arguments `SC.Proj.k3Nb` of the route coefficient lie in the
  interior of `T⁰` or among the pins of the actual tree (`PiecesOK`);
* `k3C_flip`: hence the coefficient `C_z` is unchanged when `σ_y` is flipped
  (projection.md:50, "It omits `σ_z`"), by the root `SC.Proj.k3_local` and `SC.Proj.k3C_omit`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4.DP
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-! ## 1. Generic slot-tree facts -/

section PTreeFacts
variable {n : ℕ}

/-- A layout tree with an interior node has the root word in its interior. -/
theorem nil_mem_S_of_mem_nodes {V : Type} [Fintype V] [DecidableEq V]
    {T : SCCutsPre.Cut V (n + 1)} {z : SC.Proj.Pos n}
    (hz : z ∈ SC.Proj.nodes (CompT11.layT T)) : ([] : List (Fin (n + 1 + 1))) ∈ T.S := by
  by_contra h
  unfold CompT11.layT at hz
  rw [CompT11.treeOf_not_mem_t11 T h] at hz
  exact CompT11.not_mem_nodes_leaf_t11 _ hz

/-- The leaves of a promoted tree: surviving leaves with a false status, or cut nodes with a
promoted leaf child (as in agy `inactive_leaves_of_status_pos`). -/
theorem promAt_leaf_cases : ∀ (t : PTree n) (st : SC.Proj.Pos n → Bool) (γ : SC.Proj.Pos n),
    γ ∈ SC.Proj.leaves (SC.Proj.promAt t st) →
      (γ ∈ SC.Proj.leaves t ∧ (γ ≠ [] → st γ = false)) ∨
      (γ ∈ SC.Proj.nodes t ∧ ∃ k : Fin (n + 1),
        γ ++ [k] ∈ SC.Proj.leaves t ∧ st (γ ++ [k]) = true) := by
  intro t
  induction t with
  | leaf =>
    intro st γ hγ
    obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
    exact Or.inl ⟨CompT11.N.mem_leaves_leaf_t11.mpr rfl, fun h => absurd rfl h⟩
  | node c ih =>
    intro st γ hγ
    simp only [SC.Proj.promAt] at hγ
    split_ifs at hγ with hex
    · obtain rfl := CompT11.N.mem_leaves_leaf_t11.mp hγ
      obtain ⟨k, hlf, hstk⟩ := hex
      have hck : c k = leaf := by cases h : c k <;> simp [h, SC.Proj.isLeaf] at hlf ⊢
      refine Or.inr ⟨CompT11.nil_mem_nodes_node_t11 c, k, ?_, hstk⟩
      exact CompT11.N.mem_leaves_node_t11.mpr
        ⟨k, [], rfl, by rw [hck]; exact CompT11.N.mem_leaves_leaf_t11.mpr rfl⟩
    · obtain ⟨j, γ', rfl, hγ'⟩ := CompT11.N.mem_leaves_node_t11.mp hγ
      rcases ih j (fun δ => st (j :: δ)) γ' hγ' with ⟨hL, hstF⟩ | ⟨hN, k, hLk, hstk⟩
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
          have hst' : st [j] = true := by cases h : st [j] <;> simp_all
          exact hex ⟨j, by rw [hcj]; rfl, hst'⟩
        | cons k' γ'' => exact hstF (by simp)
      · exact Or.inr ⟨(CompT11.mem_nodes_cons_t11 j γ').mpr hN, k,
          CompT11.N.mem_leaves_node_t11.mpr ⟨j, γ' ++ [k], rfl, hLk⟩, hstk⟩

/-- Positions shorter than the minimum pin depth are interior. -/
theorem mem_nodes_of_length_lt_mn : ∀ {s : PTree n} {u : SC.Proj.Pos n}, u.length < s.mn →
    u ∈ SC.Proj.nodes s
  | leaf, u, h => by simp at h
  | node c, [], _ => CompT11.nil_mem_nodes_node_t11 c
  | node c, i :: u, h => by
    rw [CompT11.mem_nodes_cons_t11]
    have h2 := PTree.mn_node_le c i
    simp only [List.length_cons] at h
    exact mem_nodes_of_length_lt_mn (by omega)

/-- Prefixes of interior positions are interior (as agy `nodes_of_prefix`). -/
theorem nodes_of_prefix {T : PTree n} {p q : SC.Proj.Pos n}
    (hpq : p <+: q) (hq : q ∈ SC.Proj.nodes T) : p ∈ SC.Proj.nodes T := by
  induction p generalizing T q with
  | nil =>
    cases T with
    | leaf => simp [SC.Proj.nodes] at hq
    | node c => exact CompT11.nil_mem_nodes_node_t11 c
  | cons a p ih =>
    cases q with
    | nil => cases List.eq_nil_of_prefix_nil hpq
    | cons b q' =>
      obtain ⟨rfl, hpq'⟩ := List.cons_prefix_cons.mp hpq
      cases T with
      | leaf => simp [SC.Proj.nodes] at hq
      | node c =>
        have hq' := (CompT11.mem_nodes_cons_t11 a q').mp hq
        exact (CompT11.mem_nodes_cons_t11 a p).mpr (ih hpq' hq')

/-- Interior positions of a subtree are interior positions of the tree. -/
theorem nodes_of_sub : ∀ {T s : PTree n} {r u : SC.Proj.Pos n}, T.sub r = some s →
    u ∈ SC.Proj.nodes s → r ++ u ∈ SC.Proj.nodes T
  | T, s, [], u, hs, hu => by
    rw [PTree.sub_nil] at hs
    cases hs
    simpa using hu
  | leaf, s, _ :: _, u, hs, _ => by simp [PTree.sub] at hs
  | node c, s, i :: r, u, hs, hu => by
    rw [PTree.sub_cons] at hs
    rw [List.cons_append, CompT11.mem_nodes_cons_t11]
    exact nodes_of_sub hs hu

/-- Pins of a subtree are pins of the tree. -/
theorem leaves_of_sub : ∀ {T s : PTree n} {r u : SC.Proj.Pos n}, T.sub r = some s →
    u ∈ SC.Proj.leaves s → r ++ u ∈ SC.Proj.leaves T
  | T, s, [], u, hs, hu => by
    rw [PTree.sub_nil] at hs
    cases hs
    simpa using hu
  | leaf, s, _ :: _, u, hs, _ => by simp [PTree.sub] at hs
  | node c, s, i :: r, u, hs, hu => by
    rw [PTree.sub_cons] at hs
    rw [List.cons_append]
    exact CompT11.N.mem_leaves_node_t11.mpr ⟨i, r ++ u, rfl, leaves_of_sub hs hu⟩

/-- **The declared spin arguments of `C_z`** (`SC.Proj.k3Nb`) lie in the interior of `T⁰` or among
the pins of the actual tree, when every regular root has a complete block (`PiecesOK`). -/
theorem k3Nb_sub {L : ℕ} {T0 T : PTree n} {isReg : SC.Proj.Pos n → Bool} {z : SC.Proj.Pos n}
    (hP : SC.Proj.PiecesOK L T isReg) (hz : z ∈ SC.Proj.nodes T)
    (hsub : SC.Proj.nodes T ⊆ SC.Proj.nodes T0) :
    ∀ q ∈ SC.Proj.k3Nb L T isReg z, q ∈ SC.Proj.nodes T0 ∨ q ∈ SC.Proj.leaves T := by
  have aux : ∀ (f : ℕ) (r q : SC.Proj.Pos n), q ∈ SC.Proj.expNb L T isReg f r z →
      q ∈ SC.Proj.nodes T0 ∨ q ∈ SC.Proj.leaves T := by
    intro f
    induction f with
    | zero => intro r q hq; simp [SC.Proj.expNb] at hq
    | succ f ih =>
      intro r q hq
      unfold SC.Proj.expNb at hq
      by_cases hrz : r <+: z
      · rw [if_pos hrz] at hq
        rcases mem_insert.mp hq with rfl | hq
        · exact Or.inl (hsub (nodes_of_prefix ((List.dropLast_prefix r).trans hrz) hz))
        · by_cases hreg : isReg r = true
          · rw [if_pos hreg] at hq
            rcases mem_union.mp hq with hblk | hrec
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp hblk
              obtain ⟨s, hs, hmn⟩ := hP r hreg
              have hul : u.length ≤ L := by
                rcases mem_union.mp hu with hu | hu
                · exact ((SC.Proj.mem_nodes_full L u).mp hu).le
                · exact ((SC.Proj.mem_leaves_full L u).mp hu).le
              exact Or.inl (hsub (nodes_of_sub hs (mem_nodes_of_length_lt_mn (by omega))))
            · split_ifs at hrec with hshort
              · simp at hrec
              · exact ih _ q hrec
          · rw [if_neg hreg] at hq
            cases hsr : T.sub r with
            | none => rw [hsr] at hq; simp at hq
            | some s =>
              rw [hsr] at hq
              obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
              rcases mem_union.mp hu with hu | hu
              · exact Or.inl (hsub (nodes_of_sub hsr hu))
              · exact Or.inr (leaves_of_sub hsr hu)
      · rw [if_neg hrz] at hq
        simp at hq
  intro q hq
  exact aux _ _ q hq

/-- **Omission of a flipped spin in `C_z`**: if two spin assignments differ only outside the
interior of `T⁰` and the pins of the actual tree, except at `z` itself, then `k3C` at `z` agrees
(root `SC.Proj.k3_local`, `SC.Proj.k3C_omit`). -/
theorem k3C_flip {L : ℕ} {T0 T : PTree n} {isReg : SC.Proj.Pos n → Bool}
    (ov : Option (SC.Proj.Pos n × ℝ)) (σu : Bool) {τ0 τ1 : SC.Proj.Pos n → Bool}
    {z : SC.Proj.Pos n} (hP : SC.Proj.PiecesOK L T isReg)
    (hsub : SC.Proj.nodes T ⊆ SC.Proj.nodes T0)
    (hdiff : ∀ γ, γ ≠ z → τ1 γ ≠ τ0 γ → γ ∉ SC.Proj.nodes T0 ∧ γ ∉ SC.Proj.leaves T) :
    SC.Proj.k3C L T isReg ov σu τ1 z = SC.Proj.k3C L T isReg ov σu τ0 z := by
  by_cases hz : z ∈ SC.Proj.nodes T
  · have hagree : ∀ γ, (γ ∈ SC.Proj.nodes T0 ∨ γ ∈ SC.Proj.leaves T) →
        τ1 γ = Function.update τ0 z (τ1 z) γ := by
      intro γ hγ
      by_cases hγz : γ = z
      · subst hγz; simp
      · rw [Function.update_of_ne hγz]
        by_contra hne
        obtain ⟨h1, h2⟩ := hdiff γ hγz hne
        rcases hγ with h | h
        · exact h1 h
        · exact h2 h
    rw [SC.Proj.k3_local L T isReg ov σu τ1 (Function.update τ0 z (τ1 z)) z
      (fun γ hγ => hagree γ (Or.inr hγ))
      (fun γ hγ => hagree γ (k3Nb_sub hP hz hsub γ hγ))]
    exact SC.Proj.k3C_omit L T isReg ov σu τ0 z hz (τ1 z)
  · unfold SC.Proj.k3C
    rw [if_neg hz, if_neg hz]

end PTreeFacts

/-! ## 2. Slot geometry -/

section Geom
variable (x : Instc d) (w : Word d x.t)

/-- A pin cut has no interior. -/
theorem pin_S (v : x.V) : (D6.pin x v : SCCutsPre.Cut x.V d).S = ∅ := rfl

/-- **Non-degenerate slots.** If the slot cut has the root in its interior, the slot is a real
side with a slot root, weight `≠ 1` and positive depth. -/
theorem slot_nondeg (hd : 2 ≤ d) {i : D6.Index d x.t} {n : ℕ}
    (hS : ([] : List (Fin (d - 1 + 1 + 1))) ∈ (D8.slot x w i n).c.S) :
    ∃ j s₀ u₀, D6.physical x w i = some (j, s₀) ∧ D4.slotRoot x w j s₀ = some u₀ ∧
      D6.weight x w i (some (j, s₀)) ≠ 1 ∧ 1 ≤ n := by
  have hc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n) := rfl
  have hne : (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n).S ≠ ∅ := by
    intro h0
    have h1 := P7.altAgy.cutC_S_empty x hd h0
    rw [hc, h1] at hS
    simp at hS
  obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [SCLevels.truncCut, mem_filter] at hγ
  obtain ⟨hγS, hγn⟩ := hγ
  have hn : 1 ≤ n := by omega
  cases hph : D6.physical x w i with
  | none =>
    rw [hph] at hγS
    simp [D6.cut, pin_S] at hγS
  | some a =>
    obtain ⟨j, s₀⟩ := a
    rw [hph] at hγS
    by_cases hW : D6.weight x w i (some (j, s₀)) = 1
    · simp [D6.cut, hW, pin_S] at hγS
    · cases hr : D4.slotRoot x w j s₀ with
      | none =>
        exact absurd (show D6.weight x w i (some (j, s₀)) = 1 by simp [D6.weight, hr]) hW
      | some u₀ => exact ⟨j, s₀, u₀, rfl, hr, hW, hn⟩

/-- The position of a physical label is on the path. -/
theorem physical_le {i : D6.Index d x.t} {j : ℕ} {s₀ : Fin d}
    (h : D6.physical x w i = some (j, s₀)) : j ≤ x.t := by
  cases i with
  | inl p =>
    change D6.request x w p = some (j, s₀) at h
    simp only [D6.request] at h
    split_ifs at h with hc
    · obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at hk
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hk)
      exact hc.1.le
  | inr q =>
    simp only [D6.physical, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Nat.lt_succ_iff.mp q.1.isLt

/-- On a live path, `D4.slotRoot x w j s₀ = some u₀` gives `x.P.GS.Adj (v j) u₀`
(as agy `slotRoot_adj`, CA1V2_P7_alt_agy_FilterGeom.lean:89). -/
theorem slotRoot_adj (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) {s₀ : Fin d} {u₀ : x.V}
    (hroot : D4.slotRoot x w j s₀ = some u₀) : x.P.GS.Adj (D6.vertex x w j) u₀ := by
  have hbare := (SC.KID.bare_path_simple x.P w).1 hw
  have hvS : D6.vertex x w j ∈ x.P.S := (SCB25.bare_path_props x.P w hbare).1 j hj
  unfold D4.slotRoot at hroot
  obtain ⟨y, hy, hif⟩ := Option.bind_eq_some_iff.mp hroot
  split_ifs at hif with hyS
  cases hif
  exact ⟨(x.P.slot_adj _ _ _ _ hy).1, hvS, hyS⟩

theorem pre_root (j : ℕ) : D6.previous x w j = none → D6.vertex x w j = x.P.root := by
  intro h
  unfold D6.previous at h
  split_ifs at h with hj
  subst hj
  exact SCB25.bareVtx_zero x.P w

theorem pre_adj (hw : x.P.live w) {j : ℕ} (hj : j ≤ x.t) :
    ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j) := by
  intro v' h
  unfold D6.previous at h
  split_ifs at h with hj0
  cases h
  have hbare := (SC.KID.bare_path_simple x.P w).1 hw
  have h1 := (SCB25.bare_path_props x.P w hbare).2.1 (j - 1) (by omega)
  have hj1 : j - 1 + 1 = j := by omega
  rw [hj1] at h1
  exact h1.1

/-- **The geometry of a slot with an interior node** (agy `slot_geom` with its hypotheses
discharged on a live path). -/
theorem slot_geom' (hd : 2 ≤ d) (hw : x.P.live w) {i : D6.Index d x.t} {n : ℕ}
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n))) :
    ∃ j s₀ u₀, D6.physical x w i = some (j, s₀) ∧
      (D6.previous x w j = none → D6.vertex x w j = x.P.root) ∧
      (∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j)) ∧
      x.P.GS.Adj (D8.slot x w i n).u u₀ ∧
      SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c ∧
      CompT11.IsRealize x.P.GS (D8.slot x w i n).u (D8.T0D (D8.slot x w i n))
        (CompT11.layLab (D8.slot x w i n).c) := by
  obtain ⟨j, s₀, u₀, hph, hr, hW, hn⟩ := slot_nondeg x w hd (nil_mem_S_of_mem_nodes hz)
  have hj := physical_le x w hph
  have hadj := slotRoot_adj x w hw hj hr
  obtain ⟨hDu, hcut, -, -, hreal⟩ := P7.altAgy.slot_geom x w hd i hph hr hadj hW hn
  exact ⟨j, s₀, u₀, hph, pre_root x w j, pre_adj x w hw hj, hDu ▸ hadj, hcut, hreal⟩

end Geom

/-! ## 3. No pin of the actual tree carries an active site -/

section Leaves
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- **No pin of the actual tree is labelled by an active site** (projection.md:104: "Every surviving
genuine terminal avoids `𝒜`, since an active terminal has all its occurrences promoted with
certainty"). The marks of `D8.heat` force absent the occurrences whose parent is the heat-bath site
`y` itself; those are children of the node labelled `y`, hence not labelled `y`. -/
theorem leaf_label_ne {i : D6.Index d x.t} {n : ℕ} {j : ℕ} {s₀ : Fin d} {u₀ : x.V}
    (hphys : D6.physical x w i = some (j, s₀))
    (hpre : D6.previous x w j = none → D6.vertex x w j = x.P.root)
    (hpre_adj : ∀ v', D6.previous x w j = some v' → x.P.G.Adj v' (D6.vertex x w j))
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some (D8.slot x w i n).u) (D8.slot x w i n).c)
    (e : D8.Deform d) (u : D8.Dart x → ℝ) (s : (D6.hidden x L p).toV2.St → Bool)
    (hstat : Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart u s ≠ 0)
    {y : x.V} (hy : y ∈ Hid2.act (D7.PS x) (D6.Grid L p x).hProm u) :
    ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x (D6.Grid L p x) (D8.slot x w i n) e)
        (D8.marks x (D8.slot x w i n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) e ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none)
          (fun q => if q.2 = y then false else
            D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (D6.physical x w i) q.1 q.2))),
      CompT11.layLab (D8.slot x w i n).c γ ≠ some y := by
  set K := D6.Grid L p x
  set D := D8.slot x w i n
  intro γ hγ hlab
  have hact := (D7.mem_act_PS x K.hProm u y).mp hy
  rcases promAt_leaf_cases _ _ γ hγ with ⟨hL, hstF⟩ | ⟨-, k, -, hstk⟩
  · -- a surviving pin labelled `y`: its occurrence is forced promoted
    have hlayout_ne_leaf : D8.layout x K D e ≠ leaf := by
      have hT0 : D8.T0D D ≠ leaf := by
        unfold D8.T0D CompT11.layT
        simp [CompT11.treeOf, hcut.root_mem]
      cases e with
      | none => exact hT0
      | some sv =>
        unfold D8.layout
        cases ht : D8.T0D D with
        | leaf => exact absurd ht hT0
        | node c =>
          simp only [SC.Proj.shortAt]
          split_ifs
          · simp [PTree.cap]
          · simp
    have hne : γ ≠ [] := by
      intro h0
      subst h0
      cases h : D8.layout x K D e with
      | leaf => exact hlayout_ne_leaf h
      | node c =>
        rw [h] at hL
        obtain ⟨_, _, hc, _⟩ := CompT11.N.mem_leaves_node_t11.mp hL
        cases hc
    have hst0 := hstF hne
    have hpin : γ ∈ D8.terminals x K D e := mem_filter.mpr ⟨hL, by simp [hlab]⟩
    -- the parent of `γ` is a `G[S]`-neighbour of `y`
    obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hlab
    obtain ⟨α, i₀, hwa, rfl⟩ := P7.altAgy.wordOf_dropLast hne hwδ
    have hadj_gs := hcut.adj (α ++ [i₀]) hδ (by simp)
    rw [List.dropLast_concat] at hadj_gs
    have hpar_lab : D8.zVD D γ.dropLast = D.c.lab α := by
      simp [D8.zVD, CompT11.layLab, hwa]
    have hzγ : D8.zVD D γ = y := by simp [D8.zVD, hlab]
    have hocc : D8.occEdgeD D γ = (y, D.c.lab α) := by
      unfold D8.occEdgeD
      rw [if_neg hne, hzγ, hpar_lab]
    have hadjGS : x.P.GS.Adj y (D.c.lab α) := by
      rw [← hlabδ]
      exact hadj_gs.symm
    have hne_y : D.c.lab α ≠ y := fun h => x.P.GS.irrefl (by rw [h] at hadjGS; exact hadjGS)
    have hpm0 : D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (D6.physical x w i)
        y (D.c.lab α) = false := by
      simpa [D8.marks, hpin, hocc, hne_y] using hst0
    rw [hphys] at hpm0
    obtain ⟨hdart, hkey⟩ := P7.altAgy.slotStKey_spec L p x w j s₀ (y, D.c.lab α) hpre hpre_adj
      hadjGS.1 s
    have hkey' : D6.promote x w (D6.statusOf x (D6.hidden x L p) s) (some (j, s₀)) y (D.c.lab α) =
        s (P7.altAgy.slotStKey L p x w j s₀ (y, D.c.lab α) hpre hpre_adj hadjGS.1) := hkey
    rw [hkey'] at hpm0
    have hfac := Finset.prod_ne_zero_iff.mp hstat
      (P7.altAgy.slotStKey L p x w j s₀ (y, D.c.lab α) hpre hpre_adj hadjGS.1) (mem_univ _)
    simp only [hpm0, Bool.false_eq_true, ↓reduceIte, hdart] at hfac
    exact hfac (by rw [(hact _ hadjGS).1, sub_self])
  · -- a cut node labelled `y`: its promoted child has parent `y`, which is forced absent
    have hzv : D8.zVD D γ = y := by simp [D8.zVD, hlab]
    have hocc2 : (D8.occEdgeD D (γ ++ [k])).2 = y := by
      simp [D8.occEdgeD, hzv]
    simp [D8.marks, hocc2] at hstk

end Leaves

end CritFPTAS.CA1V2J.P7K.S4.DP
end
