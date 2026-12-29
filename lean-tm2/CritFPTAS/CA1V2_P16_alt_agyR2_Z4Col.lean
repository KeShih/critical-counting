import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Edge

/-!
# CA-1 v2, P16 (`altAgyR2`). Concrete `.z4` Column/Row Kernel Sums, Unconditional `(Z10)` Bounds, and Depth-1 Bipartite `SiteFineCore` Domination

Builds directly on `Z4Edge` (`edgeMass`, `z8_edgeMass_le`, `z4EdgeW`, `z4PartW`) and
`Z4Env` (`z2_explicit_at_D0`, `mass_le_z1W`, `unitChange_all_z4_bounds`, `rho_le_caps_of_rhoN4`,
`allPos_slot_length_le`, `realizeInj_of_isCut`) to prove:

1. **Relative index parametrization (`RelKey`, `relKey`, `posOf`, `idxAt`) & uniform slot family
   (`slotGood`, `slotCap`, `slotTree`, `slotRealize`)**:
   Partitions `D6.Index d x.t` into relative keys `k : RelKey d` (a directional slot `s : Fin d`
   or a relative window `(len, off, role)`), each having at most ONE index at every backbone
   position `j ≤ x.t`, satisfying ALL four geometric hypotheses of `(Z2)` (`RealizeInj`, `capFi`,
   `capHi`, `length ≤ rho`).
2. **Simultaneous column & row sums of `edgeMass` / `z4EdgeW` (`bstarZ4_exists`,
   `z4EdgeW_col_and_row_of_bstar`)**:
   Constructs ONE `bstar : ℕ → ℝ` (covering ALL `j ≤ x.t`, with `∑_{j ≤ x.t} bstar j ^ 2 ≤
   C_Z2_D0 * zN5` and a normalized `altNamed.Paid1` vector `bZ4Ext`) such that for EVERY fixed
   `k : RelKey d` and EVERY emitted label set `D` covered by `Ostar ⊆ range (x.t + 1)`:
   - **Column sum** over all `j ∈ range (x.t + 1)`: `≤ C_z4Col * Ostar.card`,
   - **Row sum** at each `j ≤ x.t`: `≤ C_z4Row * bstar j`.
3. **Unconditional single-row `(Z10)` + uniform bounds (`active_z4_row_z10_bounds`)**:
   For ANY active `.z4` row `e` (independent of the delivery set `D`, mask `B`, complex point
   `v ∈ tube`, and `θ`), bounds the stopped-row factor simultaneously by:
   - the uniform constant `(d - 1) * Cz4All * dpow ((1 - epsZ8) * ℓ.m0)` (zero `bstar`),
   - the `(Z10)` split with exponential decay `exp (-tau2_Z10 * rho)`,
   - the `(Z10)` pure `bstar` bound `(d - 1) * C_Z10 * exp (-tau2_Z10 * rho) * bstar j`.
4. **Depth-1 bipartite `.z4` edge weight (`bipartiteZ4EdgeW`) & `rawExact_dom_validChoices_bipartite`**:
   Uses self-loops (`tgt.core.recd = e.1`) with the unconditional `(Z10)` bound on all `.O`/`.P`/`.wall`
   parts and on all non-first `.z4` rows of `.D` parts, and `z4EdgeW` ONLY on the first `.z4` row of
   `.D` parts. Since `.D` parts have `canonDeliveries = ∅`, EVERY cross-part `.z4` edge goes strictly
   `.D → emitter` (bipartite depth 1, out-degree ≤ 1 on `.D`, out-degree 0 on `.O`/`.P`/`.wall`),
   eliminating multi-hop `.z4` chains while preserving Conjunct 1 (`hdom`) of `SiteGas.SiteFineCore`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy altNamed
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Relative index keys and uniform `(T0, Rlab, rho)` slot family -/

section RelKeySlots

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

/-- Relative index key independent of absolute backbone position `j`:
either a directional slot `s : Fin d` (`.inl s`), or a window triple `(len, off, role)` (`.inr`). -/
abbrev RelKey (d : ℕ) := Fin d ⊕ (ℕ × ℕ × Fin (D0.roles d))

/-- Extract the relative key of a `D6.Index d x.t`. -/
def relKey : D6.Index d x.t → RelKey d
  | .inr (_, s) => .inl s
  | .inl (_, len, off, role) => .inr (len.val, off.val, role)

/-- Extract the issuing backbone position of a `D6.Index d x.t`. -/
def posOf : D6.Index d x.t → ℕ
  | .inr (j, _) => j.val
  | .inl (st, _, off, _) => st.val + off.val

/-- Unique inverse: recover the `D6.Index d x.t` at relative key `k` and backbone position `j`. -/
def idxAt (k : RelKey d) (j : ℕ) : Option (D6.Index d x.t) :=
  match k with
  | .inl s =>
    if hj : j < x.t + 1 then some (.inr (⟨j, hj⟩, s)) else none
  | .inr (len, off, role) =>
    if hcond : off ≤ j ∧ j - off < x.t + 1 ∧ len < x.t + 2 ∧ off < x.t + 3 then
      some (.inl (⟨j - off, hcond.2.1⟩, ⟨len, hcond.2.2.1⟩, ⟨off, hcond.2.2.2⟩, role))
    else none

lemma idxAt_relKey_posOf (idx : D6.Index d x.t) :
    idxAt x (relKey x idx) (posOf x idx) = some idx := by
  cases idx with
  | inr js =>
    rcases js with ⟨j, s⟩
    change (if hj : j.val < x.t + 1 then some (Sum.inr (⟨j.val, hj⟩, s)) else none) =
      (some (Sum.inr (j, s)) : Option (D6.Index d x.t))
    rw [dif_pos j.isLt]
  | inl w =>
    rcases w with ⟨st, len, off, role⟩
    have hcond : off.val ≤ st.val + off.val ∧ st.val + off.val - off.val < x.t + 1 ∧
        len.val < x.t + 2 ∧ off.val < x.t + 3 :=
      ⟨Nat.le_add_left _ _, by rw [Nat.add_sub_cancel]; exact st.isLt, len.isLt, off.isLt⟩
    change (if h : off.val ≤ st.val + off.val ∧ st.val + off.val - off.val < x.t + 1 ∧
        len.val < x.t + 2 ∧ off.val < x.t + 3 then
      some (Sum.inl (⟨st.val + off.val - off.val, h.2.1⟩, ⟨len.val, h.2.2.1⟩, ⟨off.val, h.2.2.2⟩, role))
      else none) = (some (Sum.inl (st, len, off, role)) : Option (D6.Index d x.t))
    rw [dif_pos hcond]
    simp only [Nat.add_sub_cancel, Fin.eta]

lemma d6_physical_pos_eq_posOf (w : Word d x.t) (idx : D6.Index d x.t) {j : ℕ} {s : Fin d}
    (hphys : D6.physical x w idx = some (j, s)) :
    posOf x idx = j ∧ j ≤ x.t := by
  cases idx with
  | inr js =>
    rcases js with ⟨j', s'⟩
    simp only [D6.physical, Option.some.injEq, Prod.mk.injEq] at hphys
    exact ⟨by simp [posOf, hphys.1], by rw [← hphys.1]; omega⟩
  | inl p' =>
    rcases p' with ⟨st, len, off, role⟩
    simp only [D6.physical, D6.request] at hphys
    split_ifs at hphys with hif
    · simp only [Option.bind_eq_some_iff] at hphys
      obtain ⟨k, _, hk⟩ := hphys
      split_ifs at hk with hks
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      exact ⟨by simp [posOf, hk.1], by rw [← hk.1]; omega⟩

lemma d6_actual_pos_eq_of_physical (w : Word d x.t) (st : D6.Status x)
    (idx : D6.Index d x.t) {j : ℕ} {s : Fin d}
    (hphys : D6.physical x w idx = some (j, s)) :
    (D6.actual x w L₀ st).F.pos idx = j := by
  simp [D6.actual, D6.represent, D6.frame, hphys]

/-- Predicate that relative key `k` yields a nontrivial realized cut at backbone position `j`. -/
def slotGood (w : Word d x.t) (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) : Prop :=
  ∃ idx s u,
    idxAt x k j = some idx ∧
    D6.physical x w idx = some (j, s) ∧
    D4.slotRoot x w j s = some u ∧
    D6.weight x w idx (some (j, s)) ≠ 1 ∧
    1 ≤ D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) idx

open Classical in
/-- Uniform truncation depth `slotCap` at relative key `k` and position `j`. -/
def slotCap (w : Word d x.t) (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) : ℕ :=
  if hg : slotGood hd Q ε h p x w η k j then
    D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) hg.choose
  else 0

open Classical in
/-- Uniform layout tree `slotTree` at relative key `k` and position `j`. -/
def slotTree (w : Word d x.t) (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) : PTree (d - 1) :=
  if hg : slotGood hd Q ε h p x w η k j then
    D8.T0D (D8.slot x w hg.choose (slotCap hd Q ε h p x w η k j))
  else PTree.leaf

/-- Trivial realization of `PTree.leaf` rooted at `v`. -/
private def leafRealize (v : x.V) : SC.Proj.Realize x.P.GS v (PTree.leaf : PTree (d - 1)) where
  lab := fun _ => none
  node_some := fun _ hN => by simp [SC.Proj.nodes] at hN
  root_adj := fun _ h => by cases h
  adj := fun _ hN => by simp [SC.Proj.nodes] at hN
  complete := fun _ hN => by simp [SC.Proj.nodes] at hN

open Classical in
/-- Uniform tree realization `slotRealize` at relative key `k` and position `j`. -/
def slotRealize (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) :
    SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w j) (slotTree hd Q ε h p x w η k j) :=
  if hg : slotGood hd Q ε h p x w η k j then
    have hT : D8.T0D (D8.slot x w hg.choose (slotCap hd Q ε h p x w η k j)) =
        slotTree hd Q ε h p x w η k j := by unfold slotTree; rw [dif_pos hg]
    have hcap_pos : 1 ≤ slotCap hd Q ε h p x w η k j := by
      unfold slotCap; rw [dif_pos hg]; exact hg.choose_spec.choose_spec.choose_spec.2.2.2.2
    have hjle := (d6_physical_pos_eq_posOf x w hg.choose hg.choose_spec.choose_spec.choose_spec.2.1).2
    have hadj : x.P.GS.Adj (D6.vertex x w j) hg.choose_spec.choose_spec.choose :=
      (P15.chosen_adj x ht w hw (j, hg.choose_spec.choose) hg.choose_spec.choose_spec.choose
        hg.choose_spec.choose_spec.choose_spec.2.2.1 hjle).1
    have hgeom := P7.altAgy.slot_geom x w hd hg.choose
      hg.choose_spec.choose_spec.choose_spec.2.1
      hg.choose_spec.choose_spec.choose_spec.2.2.1 hadj
      hg.choose_spec.choose_spec.choose_spec.2.2.2.1
      (n := slotCap hd Q ε h p x w η k j) hcap_pos
    have hDu' : (D8.slot x w hg.choose (slotCap hd Q ε h p x w η k j)).u =
        SCB25.bareVtx x.P w j := hgeom.1
    hT ▸ hDu' ▸ CompT11.mkRealize hgeom.2.2.2.2
  else
    have hT : (PTree.leaf : PTree (d - 1)) = slotTree hd Q ε h p x w η k j := by
      unfold slotTree; rw [dif_neg hg]
    hT ▸ leafRealize x (SCB25.bareVtx x.P w j)

lemma slotRealize_lab_of_good (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ)
    (hg : slotGood hd Q ε h p x w η k j) (q : Pos (d - 1)) :
    (slotRealize hd Q ε h p x ht w hw η k j).lab q =
      CompT11.layLab (D8.slot x w hg.choose (slotCap hd Q ε h p x w η k j)).c q := by
  classical
  unfold slotRealize
  rw [dif_pos hg]
  have hcast : ∀ {v₁ v₂ : x.V} (hv : v₁ = v₂) {T₁ T₂ : PTree (d - 1)} (hT : T₁ = T₂)
      (R : SC.Proj.Realize x.P.GS v₁ T₁), (hT ▸ hv ▸ R).lab q = R.lab q := by
    rintro v₁ _ rfl T₁ _ rfl R; rfl
  exact hcast _ _ (CompT11.mkRealize _)

lemma slotRealize_inj (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) :
    SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w j)
      (slotRealize hd Q ε h p x ht w hw η k j) := by
  classical
  by_cases hg : slotGood hd Q ε h p x w η k j
  · set idx := hg.choose
    set s := hg.choose_spec.choose
    set u := hg.choose_spec.choose_spec.choose
    obtain ⟨_, hphys, hroot, hw1, hcap1⟩ := hg.choose_spec.choose_spec.choose_spec
    have hjle := (d6_physical_pos_eq_posOf x w idx hphys).2
    have hadj : x.P.GS.Adj (D6.vertex x w j) u :=
      (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
    have hcap_eq : slotCap hd Q ε h p x w η k j =
        D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) idx := by
      unfold slotCap; rw [dif_pos hg]
    have hcap_pos : 1 ≤ slotCap hd Q ε h p x w η k j := hcap_eq ▸ hcap1
    obtain ⟨_, hcut, _, _, hR⟩ :=
      P7.altAgy.slot_geom x w hd idx hphys hroot hadj hw1 (n := slotCap hd Q ε h p x w η k j) hcap_pos
    have hinj := realizeInj_of_isCut x hcut hR
    intro γ hγ a₁ a₂ v h₁ h₂
    have hγ' : γ ∈ SC.Proj.nodes (D8.T0D (D8.slot x w idx (slotCap hd Q ε h p x w η k j))) := by
      rwa [slotTree, dif_pos hg] at hγ
    rw [slotRealize_lab_of_good hd Q ε h p x ht w hw η k j hg (γ ++ [a₁])] at h₁
    rw [slotRealize_lab_of_good hd Q ε h p x ht w hw η k j hg (γ ++ [a₂])] at h₂
    exact hinj γ hγ' a₁ a₂ v h₁ h₂
  · intro γ hγ
    simp [slotTree, dif_neg hg, SC.Proj.nodes] at hγ

lemma slotCap_le_caps (w : Word d x.t) (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) :
    (slotCap hd Q ε h p x w η k j : ℕ∞) ≤
      SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t j ∧
    (slotCap hd Q ε h p x w η k j : ℕ∞) ≤
      SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT j := by
  classical
  unfold slotCap
  split_ifs with hg
  · set idx := hg.choose
    set s := hg.choose_spec.choose
    obtain ⟨_, hphys, _, _, _⟩ := hg.choose_spec.choose_spec.choose_spec
    have hpos := d6_actual_pos_eq_of_physical hd Q ε h x w (D6.observed x L₀ p η).status idx hphys
    have hcap_le : D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) idx ≤
        SC.Phi.Geo3.rhoN4 x.P.GS (SCB25.bareVtx x.P w)
          ((D6.actual x w L₀ (D6.observed x L₀ p η).status).F.R idx)
          ConcreteCA1.L.CmT (D0.cap hd ε) x.t j := by
      unfold D6.cap
      rw [hpos]
      exact le_rfl
    exact rho_le_caps_of_rhoN4 x.P.GS (SCB25.bareVtx x.P w) hcap_le
  · exact ⟨bot_le, bot_le⟩

lemma slotTree_len_le (w : Word d x.t) (η : D6.Sample L₀ p x) (k : RelKey d) (j : ℕ) :
    ∀ q ∈ allPos (slotTree hd Q ε h p x w η k j), q.length ≤ slotCap hd Q ε h p x w η k j := by
  classical
  unfold slotTree
  split_ifs with hg
  · exact allPos_slot_length_le hd x w hg.choose (slotCap hd Q ε h p x w η k j)
  · intro q hq
    have hq' : q = [] := by
      rcases Finset.mem_union.mp hq with hN | hL
      · simp [SC.Proj.nodes] at hN
      · simp [SC.Proj.leaves] at hL; exact hL
    subst hq'; simp

/-- Matching lemma: when `a` is a request at `(w, η)` with `a.inc.1.rho = D6.cap ... a.idx`,
either `slotGood (relKey a.idx) (posOf a.idx)` holds (and `D8.tree x a` matches `slotTree`,
`slotCap`, `slotRealize`), OR `(D8.tree x a).c.S = ∅` (so `D8.roots = ∅`, `edgeMass = 0`, and
`unitChange = 0`). -/
lemma request_match_slotGood (w : Word d x.t) (η : D6.Sample L₀ p x)
    (a : D8.Request x) (hap : a.path = w)
    (hrho : a.inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) a.idx) :
    (∃ hg : slotGood hd Q ε h p x w η (relKey x a.idx) (posOf x a.idx),
      hg.choose = a.idx ∧
      a.inc.1.rho = slotCap hd Q ε h p x w η (relKey x a.idx) (posOf x a.idx) ∧
      D8.T0D (D8.tree x a) = slotTree hd Q ε h p x w η (relKey x a.idx) (posOf x a.idx) ∧
      (D8.tree x a).u = SCB25.bareVtx x.P w (posOf x a.idx)) ∨
    ((D8.tree x a).c.S = ∅ ∧ D8.roots L₀ x a = ∅) := by
  classical
  set k := relKey x a.idx
  set j := posOf x a.idx
  have htriv : (D8.tree x a).c.S = ∅ → (D8.tree x a).c.S = ∅ ∧ D8.roots L₀ x a = ∅ := by
    intro hS
    refine ⟨hS, ?_⟩
    have hleaf : D8.T0D (D8.tree x a) = PTree.leaf := by
      unfold D8.T0D CompT11.layT; simp [CompT11.treeOf, hS]
    unfold D8.roots; rw [hleaf]
    ext y; simp only [Finset.notMem_empty, iff_false]
    intro hy
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    obtain ⟨sy, hsy, hmn⟩ := (regRootsT0_sub hL1 hy).2
    cases y with
    | nil => cases hsy; simp [PTree.mn] at hmn
    | cons _ _ => simp [PTree.sub] at hsy
  have hDc : (D8.tree x a).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w a.idx (D6.physical x w a.idx)) a.inc.1.rho) := by
    unfold D8.tree D8.slot; rw [hap]
  by_cases hn : a.inc.1.rho = 0
  · right; apply htriv; rw [hDc]
    exact P7.altAgy.cutC_S_empty x hd (by rw [hn]; ext γ; simp [SCLevels.truncCut])
  cases hphys : D6.physical x w a.idx with
  | none =>
    right; apply htriv; rw [hDc]
    exact P7.altAgy.cutC_S_empty x hd (by rw [hphys]; ext γ; simp [D6.cut, D6.pin, SCLevels.truncCut])
  | some js =>
    rcases js with ⟨j', s⟩
    have hj' : j = j' := (d6_physical_pos_eq_posOf x w a.idx hphys).1
    subst hj'
    cases hroot : D4.slotRoot x w j s with
    | none =>
      right; apply htriv; rw [hDc]
      exact P7.altAgy.cutC_S_empty x hd (by
        rw [hphys]; ext γ; simp [D6.cut, D6.weight, hroot, D6.pin, SCLevels.truncCut])
    | some u =>
      by_cases hw1 : D6.weight x w a.idx (some (j, s)) = 1
      · right; apply htriv; rw [hDc]
        exact P7.altAgy.cutC_S_empty x hd (by
          rw [hphys]; ext γ; simp [D6.cut, hw1, D6.pin, SCLevels.truncCut])
      · left
        have hg : slotGood hd Q ε h p x w η k j :=
          ⟨a.idx, s, u, idxAt_relKey_posOf x a.idx, hphys, hroot, hw1, by omega⟩
        have hch : hg.choose = a.idx := by
          have h1 := hg.choose_spec.choose_spec.choose_spec.1
          have h2 : some hg.choose = some a.idx := h1.symm.trans (idxAt_relKey_posOf x a.idx)
          exact Option.some.inj h2
        have hcap_eq : a.inc.1.rho = slotCap hd Q ε h p x w η k j := by
          unfold slotCap; rw [dif_pos hg, hch]; exact hrho
        have htree_eq : D8.T0D (D8.tree x a) = slotTree hd Q ε h p x w η k j := by
          unfold slotTree; rw [dif_pos hg, hch, ← hcap_eq]; unfold D8.tree; rw [hap]
        have hu_eq : (D8.tree x a).u = SCB25.bareVtx x.P w j := by
          unfold D8.tree D8.slot; rw [hap, hphys]; rfl
        exact ⟨hg, hch, hcap_eq, htree_eq, hu_eq⟩

end RelKeySlots

/-! ## 2. Global `bstar` on ALL `j ≤ x.t`, normalized `bZ4Ext`, and column/row sums of `z4EdgeW` -/

section ColRowBounds

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

/-- Explicit column-sum constant for `z4EdgeW` (independent of `RelKey` and emitter). -/
def C_z4Col : ℝ :=
  2 * ((d : ℝ) - 1) * Cz4All hd ε h * CetaZ8 hd ε (CgZ4 hd ε) * C_Z2_D0 hd ε h

/-- Explicit row-sum constant for `z4EdgeW` (independent of `RelKey` and emitter). -/
def C_z4Row : ℝ :=
  2 * ((d : ℝ) - 1) * Cz4All hd ε h * CetaZ8 hd ε (CgZ4 hd ε)

lemma C_z4Col_nonneg : 0 ≤ C_z4Col hd ε h := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold C_z4Col
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
    (Cz4All_nonneg hd ε h)) (CetaZ8_nonneg hd ε (CgZ4 hd ε))) (C_Z2_D0_nonneg hd ε h)

lemma C_z4Row_nonneg : 0 ≤ C_z4Row hd ε h := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold C_z4Row
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
    (Cz4All_nonneg hd ε h)) (CetaZ8_nonneg hd ε (CgZ4 hd ε))

/-- Backbone pivot set emitted by a canonical part `u : W2.CanonPart d x.t`. -/
def canonEmitPivots (u : W2.CanonPart d x.t) : Finset ℕ :=
  ((D4.rows u.core.recd).filterMap fun q => q.2.nm.map fun _ => q.1.pos).toFinset.filter (· ≤ x.t)

lemma canonEmitPivots_subset_range (u : W2.CanonPart d x.t) :
    canonEmitPivots x u ⊆ Finset.range (x.t + 1) := by
  intro o ho
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ho).2)

lemma canonDeliveries_covered_of_pos_le (w : Word d x.t) (u : W2.CanonPart d x.t)
    (hpos : ∀ q ∈ D4.rows u.core.recd, q.2.nm.isSome → q.1.pos ≤ x.t) :
    ∀ lab ∈ canonDeliveries x w u,
      ∃ o ∈ canonEmitPivots x u, lab.1 = SCB25.bareVtx x.P w o := by
  intro lab hlab
  obtain ⟨code, hcode, rfl⟩ := Finset.mem_image.mp hlab
  have hcode' := List.mem_toFinset.mp hcode
  obtain ⟨em, hem, rfl⟩ := List.mem_map.mp hcode'
  obtain ⟨q, hq_mem, hq_em⟩ := List.mem_filterMap.mp hem
  unfold D5.emission at hq_em
  cases hnm : q.2.nm with
  | none => rw [hnm] at hq_em; simp at hq_em
  | some nm =>
    rw [hnm] at hq_em
    simp only [Option.map_some, Option.some.injEq] at hq_em
    subst hq_em
    refine ⟨q.1.pos, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨q, hq_mem, by simp [hnm]⟩), hpos q hq_mem (by simp [hnm])⟩, ?_⟩
    unfold D8.decodeLabel D5.emEnc
    simp only [Nat.unpair_pair, ConcreteC.vDec_vEnc]

lemma canonDeliveries_empty_of_no_nm (w : Word d x.t) (u : W2.CanonPart d x.t)
    (hnm : ∀ q ∈ D4.rows u.core.recd, q.2.nm = none) :
    canonDeliveries x w u = ∅ := by
  ext lab
  simp only [Finset.notMem_empty, iff_false]
  intro hlab
  obtain ⟨code, hcode, _⟩ := Finset.mem_image.mp hlab
  obtain ⟨em, hem, _⟩ := List.mem_map.mp (List.mem_toFinset.mp hcode)
  obtain ⟨q, hq, hqem⟩ := List.mem_filterMap.mp hem
  simp [D5.emission, hnm q hq] at hqem

lemma z4EdgeW_eq_zero_of_no_nm (w : Word d x.t) (e : P7.Entry d) (u : W2.CanonPart d x.t)
    (hnm : ∀ q ∈ D4.rows u.core.recd, q.2.nm = none) :
    z4EdgeW hd Q ε h p x w e u = 0 := by
  unfold z4EdgeW; dsimp only
  cases reqShortLabel hd Q ε h p x (P7.ask x w hd e) with
  | none => rfl
  | some ℓ => dsimp only; rw [canonDeliveries_empty_of_no_nm x w u hnm, Finset.sum_empty, mul_zero]

/-- **Global `bstar` on ALL `j ≤ x.t`** (including `j = x.t`!) from `z2_explicit_at_D0`,
together with a normalized `altNamed.Paid1` vector `bZ4Ext` dominating `bstar` everywhere. -/
theorem bstarZ4_exists (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    ∃ (bstar : ℕ → ℝ) (bZ4Ext : Fin x.t → ℝ),
      (∀ i, 0 ≤ bstar i) ∧
      altNamed.Paid1 hd Q ε h p x w η a bZ4Ext ∧
      (∑ i ∈ range (x.t + 1), bstar i ^ 2 ≤
        C_Z2_D0 hd ε h * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t) ∧
      (∀ i : Fin x.t, bstar i.val ≤ Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4Ext (Fin.rev i)) ∧
      (bstar x.t ≤ Real.sqrt (C_Z2_D0 hd ε h + 1) * bZ4Ext ⟨0, by omega⟩) ∧
      ∀ (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
        (T0 : ℕ → PTree (d - 1))
        (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
        (rho : ℕ → ℕ),
        (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
        (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
        (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
        (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
        let Wx : ℕ → ℝ := fun i =>
          z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
            (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
              (L₀).block.deltaZ1 i (Rlab i)) []
        (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ bstar i) ∧
        (∑ i ∈ range (x.t + 1),
          Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
            C_Z2_D0 hd ε h * (Ostar.card : ℝ)) := by
  classical
  obtain ⟨hbb, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb' : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx ▸ hbb
  have hZ2_spec := (z2_explicit_at_D0 hd ε h 1).choose_spec
  have hC_Z2_eq : (z2_explicit_at_D0 hd ε h 1).choose = C_Z2_D0 hd ε h := rfl
  obtain ⟨bstar, hbstar_nn, hbstar_sq, hbstar_all⟩ :=
    hZ2_spec.2 x.V x.P.GS x.P.GS_degree_le (SCB25.bareVtx x.P w) x.t hbb'
      (D8.geodesic x) (geodesic_isGeoMap x)
  rw [hC_Z2_eq] at hbstar_sq hbstar_all
  have hC1 : 0 < C_Z2_D0 hd ε h + 1 := by linarith only [C_Z2_D0_nonneg hd ε h]
  let raw : Fin x.t → ℝ := fun j =>
    Real.sqrt (bstar (Fin.rev j).val ^ 2 + if j.val = 0 then bstar x.t ^ 2 else 0)
  let bZ4Ext : Fin x.t → ℝ := fun j => raw j / Real.sqrt (C_Z2_D0 hd ε h + 1)
  have hzG_nn : 0 ≤ GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t :=
    GeomG2.zG_nonneg x.P.GS hd x.P.GS_degree_le (SCB25.bareVtx x.P w) x.t
  have hpaid : altNamed.Paid1 hd Q ε h p x w η a bZ4Ext := by
    refine paid1_of_zG_sq hd Q ε h p x w hw η a hC1 (fun j => Real.sqrt_nonneg _) ?_
    have hsq_raw : ∀ j : Fin x.t, raw j ^ 2 =
        bstar (Fin.rev j).val ^ 2 + if j.val = 0 then bstar x.t ^ 2 else 0 := fun j =>
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (by split_ifs <;> positivity))
    simp_rw [hsq_raw]
    rw [Finset.sum_add_distrib]
    have hrev : (∑ j : Fin x.t, bstar (Fin.rev j).val ^ 2) = ∑ i : Fin x.t, bstar i.val ^ 2 :=
      Equiv.sum_comp Fin.revPerm (fun i : Fin x.t => bstar i.val ^ 2)
    have h0 : (∑ j : Fin x.t, if j.val = 0 then bstar x.t ^ 2 else 0) = bstar x.t ^ 2 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin x.t)]
      · simp
      · intro j _ hj; rw [if_neg]; intro h0'; exact hj (Fin.ext h0')
      · intro h0'; exact (h0' (Finset.mem_univ _)).elim
    rw [hrev, h0]
    have hsum_eq : (∑ i : Fin x.t, bstar i.val ^ 2) + bstar x.t ^ 2 =
        ∑ i ∈ range (x.t + 1), bstar i ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => bstar i ^ 2) (x.t + 1), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hsum_eq]
    exact hbstar_sq.trans (mul_le_mul_of_nonneg_right (by linarith) hzG_nn)
  refine ⟨bstar, bZ4Ext, hbstar_nn, hpaid, hbstar_sq, ?_, ?_, ?_⟩
  · intro i
    dsimp only [bZ4Ext, raw]
    rw [Fin.rev_rev, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hC1).ne']
    exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by split_ifs <;> positivity)))
  · dsimp only [bZ4Ext, raw]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hC1).ne']
    simp only [↓reduceIte]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  · intro Ostar hOs T0 Rlab rho hRinj hFi hHi hlen
    have hMult : MultOK Ostar (fun _ => 2) := fun _ _ => ⟨Nat.le_succ 1, le_rfl⟩
    have hHi_pos : ∀ i ≤ x.t, ∀ q ∈ allPos (T0 i),
        ((q.length + 1 - 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i := by
      intro i hi q hq
      simp only [Nat.add_sub_cancel]
      exact (Nat.cast_le.mpr (hlen i hi q hq)).trans (hHi i hi)
    exact hbstar_all Ostar (fun _ => 2) hOs hMult T0 Rlab rho hRinj hFi hHi_pos hlen

/-- **Simultaneous column sum and row sum of `edgeMass` / `z4EdgeW`** at ANY fixed relative key
`k : RelKey d` and ANY emitter set `D : D8.Labels x` covered by `Ostar ⊆ range (x.t + 1)`! -/
theorem z4EdgeW_col_and_row_of_bstar (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x)
    {bstar : ℕ → ℝ} (hbstar_nn : ∀ i, 0 ≤ bstar i)
    (hbstar_z2 : ∀ (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
      (T0 : ℕ → PTree (d - 1))
      (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
      (rho : ℕ → ℕ),
      (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
      (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
      let Wx : ℕ → ℝ := fun i =>
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
            (L₀).block.deltaZ1 i (Rlab i)) []
      (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ bstar i) ∧
      (∑ i ∈ range (x.t + 1),
        Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
          C_Z2_D0 hd ε h * (Ostar.card : ℝ)))
    (k : RelKey d)
    (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
    (D : D8.Labels x) (hD : ∀ lab ∈ D, ∃ o ∈ Ostar, lab.1 = SCB25.bareVtx x.P w o)
    (req : ℕ → D8.Request x)
    (hreq : ∀ j ≤ x.t, (req j).path = w ∧ (req j).inc.1.pos = j ∧
      relKey x (req j).idx = k ∧ posOf x (req j).idx = j ∧
      (req j).inc.1.rho = D6.cap x w L₀ (D6.actual x w L₀ (D6.observed x L₀ p η).status) (req j).idx)
    (labs : ℕ → Finset (ShortLabel (d - 1)))
    (hlabs : ∀ j ≤ x.t, ∀ ℓ ∈ labs j,
      (∀ q ∈ ℓ.routes, q ∈ allPos (D8.T0D (D8.tree x (req j)))) ∧
      ℓ.gDist ≤ CgZ4 hd ε * (1 + (req j).inc.1.rho)) :
    -- (1) Column sum over ALL `j ∈ range (x.t + 1)`:
    (∑ j ∈ range (x.t + 1),
      z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
        (fun ℓ => 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
          ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ) ≤
      C_z4Col hd ε h * (Ostar.card : ℝ)) ∧
    -- (2) Row sum at EACH `j ≤ x.t`:
    (∀ j ≤ x.t,
      z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
        (fun ℓ => 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
          ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ) ≤
      C_z4Row hd ε h * bstar j) := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfac_nn : 0 ≤ 2 * ((d : ℝ) - 1) * Cz4All hd ε h :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Cz4All_nonneg hd ε h)
  set T0 := slotTree hd Q ε h p x w η k
  set Rlab := slotRealize hd Q ε h p x ht w hw η k
  set rho := slotCap hd Q ε h p x w η k
  obtain ⟨hrow_z2, hcol_z2⟩ := hbstar_z2 Ostar hOs T0 Rlab rho
    (fun j _ => slotRealize_inj hd Q ε h p x ht w hw η k j)
    (fun j _ => (slotCap_le_caps hd Q ε h p x w η k j).1)
    (fun j _ => (slotCap_le_caps hd Q ε h p x w η k j).2)
    (fun j _ => slotTree_len_le hd Q ε h p x w η k j)
  set Wx : ℕ → ℝ := fun j =>
    z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 j) Ostar (fun _ => 2)
      (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
        (L₀).block.deltaZ1 j (Rlab j)) []
  have hWx_nn : ∀ j, 0 ≤ Wx j := fun j => by
    unfold Wx z1W
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity)
  -- Per-slot bound: at EVERY `j ≤ x.t`, `z8Sum ≤ C_z4Row * exp (aZ2 * (1 + rho j)) * Wx j`!
  have hper_slot : ∀ j ≤ x.t,
      z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
        (fun ℓ => 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
          ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ) ≤
      C_z4Row hd ε h * (Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) * Wx j) := by
    intro j hj
    obtain ⟨hap, hpos, hrk, hpo, hcap⟩ := hreq j hj
    have hmatch := request_match_slotGood hd Q ε h p x w η (req j) hap hcap
    rw [hrk, hpo] at hmatch
    rcases hmatch with ⟨hg, hch, hrho_eq, hT0_eq, hDu_eq⟩ | ⟨_, hroots0⟩
    · -- Nontrivial slot matching `slotTree k j`, `slotCap k j`, `slotRealize k j`:
      have hlen_req : ∀ u ∈ allPos (D8.T0D (D8.tree x (req j))), u.length ≤ (req j).inc.1.rho := by
        rw [hT0_eq, hrho_eq]; exact slotTree_len_le hd Q ε h p x w η k j
      have hswap : z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
          (fun ℓ => 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ) =
          2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ lab ∈ D, z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
              (edgeMass hd Q ε h x (req j) lab) := by
        unfold z8Sum
        calc ∑ ℓ ∈ labs j, Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
              (2 * ((d : ℝ) - 1) * Cz4All hd ε h * ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ)
            = ∑ ℓ ∈ labs j, ∑ lab ∈ D,
                2 * ((d : ℝ) - 1) * Cz4All hd ε h *
                  (Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
                    edgeMass hd Q ε h x (req j) lab ℓ) := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun lab _ => by ring
          _ = ∑ lab ∈ D, ∑ ℓ ∈ labs j,
                2 * ((d : ℝ) - 1) * Cz4All hd ε h *
                  (Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
                    edgeMass hd Q ε h x (req j) lab ℓ) := Finset.sum_comm
          _ = 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
                ∑ lab ∈ D, ∑ ℓ ∈ labs j,
                  Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
                    edgeMass hd Q ε h x (req j) lab ℓ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun lab _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have hsum_z8 : ∑ lab ∈ D, z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
          (edgeMass hd Q ε h x (req j) lab) ≤
          CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (etaZ8 hd ε * ((req j).inc.1.rho : ℝ)) *
            P8.mass L₀ x (req j) D [] := by
        have h1 : ∀ lab ∈ D, z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
            (edgeMass hd Q ε h x (req j) lab) ≤
            CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (etaZ8 hd ε * ((req j).inc.1.rho : ℝ)) *
              D8.massAt L₀ x (req j) [] lab := fun lab _ =>
          z8_edgeMass_le hd Q ε h x (CgZ4 hd ε) (req j) lab hlen_req (labs j) (hlabs j hj)
        calc ∑ lab ∈ D, z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
              (edgeMass hd Q ε h x (req j) lab)
            ≤ ∑ lab ∈ D, CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (etaZ8 hd ε * ((req j).inc.1.rho : ℝ)) *
                D8.massAt L₀ x (req j) [] lab := Finset.sum_le_sum h1
          _ = CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (etaZ8 hd ε * ((req j).inc.1.rho : ℝ)) *
                P8.mass L₀ x (req j) D [] := by rw [← Finset.mul_sum]; rfl
      -- Connect `P8.mass L₀ x (req j) D []` to `Wx j` via `mass_le_z1W`:
      set s := hg.choose_spec.choose
      set u := hg.choose_spec.choose_spec.choose
      obtain ⟨_, hphys, hroot, hw1, hcap1⟩ := hg.choose_spec.choose_spec.choose_spec
      have hadj : x.P.GS.Adj (D6.vertex x w j) u :=
        (P15.chosen_adj x ht w hw (j, s) u hroot hj).1
      have hcap_pos : 1 ≤ rho j := by
        dsimp only [rho]; unfold slotCap; rw [dif_pos hg]; exact hcap1
      obtain ⟨hDu_s, _, _, _, hR_s⟩ :=
        P7.altAgy.slot_geom x w hd hg.choose hphys hroot hadj hw1 (n := rho j) hcap_pos
      have hDu_s' : (D8.slot x w hg.choose (rho j)).u = SCB25.bareVtx x.P w j := hDu_s
      have htree_eq_slot : D8.tree x (req j) = D8.slot x w hg.choose (rho j) := by
        dsimp only [rho]; unfold D8.tree; rw [hap, ← hch, hrho_eq]
      have hR_req : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P w (req j).inc.1.pos)
          (D8.T0D (D8.tree x (req j))) (CompT11.layLab (D8.tree x (req j)).c) := by
        rw [hpos, htree_eq_slot, ← hDu_s']; exact hR_s
      have hDu_req : (D8.tree x (req j)).u = SCB25.bareVtx x.P (req j).path (req j).inc.1.pos := by
        rw [hap, hpos]; exact hDu_eq
      have hR_req' : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P (req j).path (req j).inc.1.pos)
          (D8.T0D (D8.tree x (req j))) (CompT11.layLab (D8.tree x (req j)).c) := by
        rw [hap]; exact hR_req
      have hmass_z1W := mass_le_z1W hd Q ε h x (req j) D hDu_req hR_req' Ostar hOs
        (by rw [hap]; exact hD) []
      have hmass_Wx : P8.mass L₀ x (req j) D [] ≤ Wx j := by
        refine hmass_z1W.trans_eq ?_
        -- Both sides compute `z1W` on the identical tree `T0 j` and identical `Realize` `Rlab j`!
        have hcongr : ∀ {w₁ w₂ : Word d x.t} (hw_eq : w₁ = w₂)
            {j₁ j₂ : ℕ} (hj_eq : j₁ = j₂)
            {T₁ T₂ : PTree (d - 1)} (hT : T₁ = T₂)
            (R₁ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w₁ j₁) T₁)
            (R₂ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w₂ j₂) T₂),
            (∀ q, R₁.lab q = R₂.lab q) →
            z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₁ Ostar (fun _ => 2)
              (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w₁) (D8.geodesic x)
                (L₀).block.deltaZ1 j₁ R₁) [] =
            z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₂ Ostar (fun _ => 2)
              (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w₂) (D8.geodesic x)
                (L₀).block.deltaZ1 j₂ R₂) [] := by
          rintro w₁ _ rfl j₁ _ rfl T₁ _ rfl R₁ R₂ hlab
          have hR_eq : R₁ = R₂ := by cases R₁; cases R₂; congr; funext q; exact hlab q
          rw [hR_eq]
        refine hcongr hap hpos hT0_eq (CompT11.mkRealize hR_req') (Rlab j) fun q => ?_
        rw [slotRealize_lab_of_good hd Q ε h p x ht w hw η k j hg q]
        change CompT11.layLab (D8.tree x (req j)).c q = CompT11.layLab (D8.slot x w hg.choose (rho j)).c q
        rw [htree_eq_slot]
      have hexp_le : Real.exp (etaZ8 hd ε * ((req j).inc.1.rho : ℝ)) ≤
          Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) := by
        rw [hrho_eq]
        apply Real.exp_le_exp.mpr
        have ha0 := aZ2_pos hd ε
        change (aZ2 hd ε / 4) * (rho j : ℝ) ≤ aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)
        push_cast; nlinarith only [ha0, Nat.cast_nonneg (α := ℝ) (rho j)]
      calc 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ lab ∈ D, z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
              (edgeMass hd Q ε h x (req j) lab)
          ≤ 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
              (CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (etaZ8 hd ε * ((req j).inc.1.rho : ℝ)) *
                P8.mass L₀ x (req j) D []) :=
            mul_le_mul_of_nonneg_left hsum_z8 hfac_nn
        _ ≤ 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
              (CetaZ8 hd ε (CgZ4 hd ε) * Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) * Wx j) := by
            refine mul_le_mul_of_nonneg_left ?_ hfac_nn
            have hmass_nn : 0 ≤ P8.mass L₀ x (req j) D [] := Finset.sum_nonneg fun lab _ => by
              unfold D8.massAt; split_ifs
              · exact le_rfl
              · unfold z1W; exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (CetaZ8_nonneg hd ε (CgZ4 hd ε)))
              hmass_Wx hmass_nn (mul_nonneg (CetaZ8_nonneg hd ε (CgZ4 hd ε)) (Real.exp_pos _).le)
        _ = C_z4Row hd ε h * (Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) * Wx j) := by
            unfold C_z4Row; ring
    · -- Trivial slot (`D8.roots = ∅`): `edgeMass = 0` identically!
      have hem0 : ∀ lab ℓ, edgeMass hd Q ε h x (req j) lab ℓ = 0 := fun lab ℓ => by
        unfold edgeMass; rw [hroots0, Finset.sum_empty]
      have hz0 : z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
          (fun ℓ => 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ) = 0 := by
        unfold z8Sum
        exact Finset.sum_eq_zero fun ℓ _ => by simp [hem0]
      rw [hz0]
      exact mul_nonneg (C_z4Row_nonneg hd ε h) (mul_nonneg (Real.exp_pos _).le (hWx_nn j))
  refine ⟨?_, fun j hj => (hper_slot j hj).trans
    (mul_le_mul_of_nonneg_left (hrow_z2 j hj) (C_z4Row_nonneg hd ε h))⟩
  calc ∑ j ∈ range (x.t + 1),
        z8Sum (cZ8 hd ε (CgZ4 hd ε)) (labs j) ShortLabel.m0 ShortLabel.gDist
          (fun ℓ => 2 * ((d : ℝ) - 1) * Cz4All hd ε h *
            ∑ lab ∈ D, edgeMass hd Q ε h x (req j) lab ℓ)
      ≤ ∑ j ∈ range (x.t + 1),
          C_z4Row hd ε h * (Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) * Wx j) :=
        Finset.sum_le_sum fun j hj => hper_slot j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = C_z4Row hd ε h * ∑ j ∈ range (x.t + 1),
          Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) * Wx j := (Finset.mul_sum _ _ _).symm
    _ ≤ C_z4Row hd ε h * (C_Z2_D0 hd ε h * (Ostar.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcol_z2 (C_z4Row_nonneg hd ε h)
    _ = C_z4Col hd ε h * (Ostar.card : ℝ) := by unfold C_z4Col C_z4Row; ring

end ColRowBounds

/-! ## 3. Unconditional single-row `(Z10)` + uniform bounds on active `.z4` rows -/

section SingleRowZ10

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

/-- Unconditional `(Z10)` + uniform scalar envelope for a single active `.z4` entry `e`
(depends ONLY on `e` and `bstar`, completely independent of `D`, `B`, `v`, `θ`, and all other parts!). -/
def z10RowBound (w : Word d x.t) (bstar : ℕ → ℝ) (e : P7.Entry d) : ℝ :=
  let a := P7.ask x w hd e
  match reqShortLabel hd Q ε h p x a with
  | none => 0
  | some ℓ =>
    min (((d : ℝ) - 1) * Cz4All hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε) * (ℓ.m0 : ℝ)))
      (((d : ℝ) - 1) * C_Z10 hd ε h * Real.exp (-(tau2_Z10 hd ε h * (a.inc.1.rho : ℝ))) *
        min (dpow (d - 1) (ℓ.m0 : ℝ) * Real.exp (tau1_Z10 hd ε * (ℓ.m0 : ℝ)) *
              (if (a.inc.1.rho : ℝ) ≤ D1_Z10 hd ε * (ℓ.m0 : ℝ) then 1 else bstar a.inc.1.pos))
            (bstar a.inc.1.pos))

lemma z10RowBound_nonneg (w : Word d x.t) {bstar : ℕ → ℝ} (hb : ∀ j, 0 ≤ bstar j)
    (e : P7.Entry d) :
    0 ≤ z10RowBound hd Q ε h p x w bstar e := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold z10RowBound; dsimp only
  cases reqShortLabel hd Q ε h p x (P7.ask x w hd e) with
  | none => exact le_rfl
  | some ℓ =>
    refine le_min (mul_nonneg (mul_nonneg (by linarith) (Cz4All_nonneg hd ε h))
      (SC.Proj.dpow_nonneg _ _)) ?_
    refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (C_Z10_nonneg hd ε h))
      (Real.exp_pos _).le) ?_
    refine le_min (mul_nonneg (mul_nonneg (SC.Proj.dpow_nonneg _ _) (Real.exp_pos _).le) ?_) (hb _)
    split_ifs <;> [exact zero_le_one; exact hb _]

/-- **Unconditional single-row `(Z10)` + uniform bound** for ANY active `.z4` entry `e` and ANY
delivery set `D` supported on the backbone (`∀ lab ∈ D, ∃ o ≤ x.t, lab.1 = bareVtx x.P w o`),
with ZERO dependence on `D`, `B`, `v`, or `θ`! -/
theorem active_z4_row_le_z10RowBound (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {bstar : ℕ → ℝ} (hbstar_nn : ∀ i, 0 ≤ bstar i)
    (hbstar_z2 : ∀ (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
      (T0 : ℕ → PTree (d - 1))
      (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
      (rho : ℕ → ℕ),
      (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
      (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
      let Wx : ℕ → ℝ := fun i =>
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
            (L₀).block.deltaZ1 i (Rlab i)) []
      (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ bstar i) ∧
      (∑ i ∈ range (x.t + 1),
        Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
          C_Z2_D0 hd ε h * (Ostar.card : ℝ)))
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (D : D8.Labels x) (hD : ∀ lab ∈ D, ∃ o ∈ range (x.t + 1), lab.1 = SCB25.bareVtx x.P w o)
    (e : P7.Entry d)
    (hact : P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e)
    (hpos_eq : (P7.ask x w hd e).inc.1.pos = posOf x (P7.ask x w hd e).idx) :
    ‖altAgy.unitFixedRow L₀ p x w hd η e *
      ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
        (D8.stoppedProb L₀ x (P7.ask x w hd e) D B : ℂ) *
        altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
      z10RowBound hd Q ε h p x w bstar e := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := thDens_ok hd Q ε h p x
  set a := P7.ask x w hd e
  -- Pick the maximizing supported mask `B`:
  obtain ⟨B₀, hB₀_mem, hB₀_pos⟩ := Readers.positive_mask L₀ x a D
  let S := (D8.roots L₀ x a).powerset.filter fun B => 0 < D8.stoppedProb L₀ x a D B
  obtain ⟨B, hB_mem, hB_max⟩ :=
    Finset.exists_max_image S (fun B => ‖altAgy.unitChange L₀ p x η a B v‖)
      ⟨B₀, Finset.mem_filter.mpr ⟨hB₀_mem, hB₀_pos⟩⟩
  obtain ⟨hB_pow, hB_pos⟩ := Finset.mem_filter.mp hB_mem
  have hB_sub : B ⊆ D8.roots L₀ x a := Finset.mem_powerset.mp hB_pow
  have hB_sp : P8.Sparse L₀ x a (D8.stopped L₀ x a B) :=
    P8.sparse_stopped L₀ x a D B hd (P8.plan_decay hd Q ε h) hr hB_pos.ne'
  have hsum_le_B : ‖∑ A ∈ (D8.roots L₀ x a).powerset,
      (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ‖altAgy.unitChange L₀ p x η a B v‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ A ∈ (D8.roots L₀ x a).powerset,
          ‖(D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖
        ≤ ∑ A ∈ (D8.roots L₀ x a).powerset,
            D8.stoppedProb L₀ x a D A * ‖altAgy.unitChange L₀ p x η a B v‖ := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hc := Readers.prob_nn L₀ x a D hr A
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
          rcases hc.eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hB_max A (Finset.mem_filter.mpr ⟨hA, hpos⟩)) hc
      _ = (∑ A ∈ (D8.roots L₀ x a).powerset, D8.stoppedProb L₀ x a D A) *
            ‖altAgy.unitChange L₀ p x η a B v‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖altAgy.unitChange L₀ p x η a B v‖ := by rw [Readers.prob_one, one_mul]
  have hfix : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ ≤ (d : ℝ) - 1 :=
    altAgy.unitFixedRow_z4_norm_le hd Q ε h p x w η e hact.2.1
  rw [norm_mul]
  have h1 : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ *
      ‖∑ A ∈ (D8.roots L₀ x a).powerset,
        (D8.stoppedProb L₀ x a D A : ℂ) * altAgy.unitChange L₀ p x η a A v‖ ≤
      ((d : ℝ) - 1) * ‖altAgy.unitChange L₀ p x η a B v‖ :=
    mul_le_mul hfix hsum_le_B (norm_nonneg _) (by linarith only [hd2])
  refine h1.trans ?_
  have hmatch := request_match_slotGood hd Q ε h p x w η a rfl hact.2.2.1
  rcases hmatch with ⟨hg, hch, hrho_eq, hT0_eq, hDu_eq⟩ | ⟨_, hroots0⟩
  · -- Nontrivial slot: apply `unitChange_all_z4_bounds` + `z8_slot_explicit` + `(Z10)`!
    set k := relKey x a.idx
    set j := posOf x a.idx
    set s := hg.choose_spec.choose
    set u := hg.choose_spec.choose_spec.choose
    obtain ⟨_, hphys, hroot, hw1, hcap1⟩ := hg.choose_spec.choose_spec.choose_spec
    have hjle : j ≤ x.t := (d6_physical_pos_eq_posOf x w hg.choose hphys).2
    have hadj : x.P.GS.Adj (D6.vertex x w j) u := (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
    have hcap_pos : 1 ≤ a.inc.1.rho := by rw [hrho_eq]; unfold slotCap; rw [dif_pos hg]; exact hcap1
    obtain ⟨hDu_s, hcut, _, hbal, hR_s⟩ :=
      P7.altAgy.slot_geom x w hd a.idx (hch ▸ hphys) hroot hadj (hch ▸ hw1) (n := a.inc.1.rho) hcap_pos
    have hDu_s' : (D8.tree x a).u = SCB25.bareVtx x.P w j := hDu_s
    have hlen := allPos_slot_length_le hd x w a.idx a.inc.1.rho
    have hall := unitChange_all_z4_bounds hd Q ε h p x η a hbal hR_s hcut hη hB_sp
      ((P8.dom_tube hd Q ε h).2 hv) hlen
    unfold z10RowBound; dsimp only
    cases hlbl : reqShortLabel hd Q ε h p x a with
    | none =>
      rw [hlbl] at hall; rw [hall, norm_zero, mul_zero]
    | some ℓ =>
      rw [hlbl] at hall
      obtain ⟨hroutes, hlarge_g, hlin_B, hunif⟩ := hall
      -- Case split on whether `CgZ4 * (1 + rho) < ℓ.gDist` (in which case `unitChange = 0`!):
      by_cases hgdist : CgZ4 hd ε * (1 + a.inc.1.rho) < ℓ.gDist
      · rw [hlarge_g hgdist, norm_zero, mul_zero]
        have hnn := z10RowBound_nonneg hd Q ε h p x w hbstar_nn e
        unfold z10RowBound at hnn; dsimp only at hnn; rw [hlbl] at hnn; exact hnn
      have hgdist_le : ℓ.gDist ≤ CgZ4 hd ε * (1 + a.inc.1.rho) := not_lt.mp hgdist
      refine le_min ?_ ?_
      · -- Uniform bound:
        exact (mul_le_mul_of_nonneg_left hunif (by linarith only [hd2])).trans_eq (by ring)
      · -- `(Z10)` bounds using `z8_slot_explicit` + `z2` + `SCShort.z10_cases`:
        set T0 := slotTree hd Q ε h p x w η k
        set Rlab := slotRealize hd Q ε h p x ht w hw η k
        set rho := slotCap hd Q ε h p x w η k
        obtain ⟨hrow_z2, _⟩ := hbstar_z2 (range (x.t + 1)) Subset.rfl T0 Rlab rho
          (fun i _ => slotRealize_inj hd Q ε h p x ht w hw η k i)
          (fun i _ => (slotCap_le_caps hd Q ε h p x w η k i).1)
          (fun i _ => (slotCap_le_caps hd Q ε h p x w η k i).2)
          (fun i _ => slotTree_len_le hd Q ε h p x w η k i)
        set Wfn : Pos (d - 1) → ℝ :=
          z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 j) (range (x.t + 1)) (fun _ => 2)
            (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
              (L₀).block.deltaZ1 j (Rlab j))
        have hWx_nn : 0 ≤ Wfn [] := by
          unfold Wfn z1W
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> positivity)
        have hW_dom : ∀ z ∈ D8.roots L₀ x a, P8.mass L₀ x a D z ≤ Wfn z := by
          intro z _
          have hR_req : CompT11.IsRealize x.P.GS (SCB25.bareVtx x.P w a.inc.1.pos)
              (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c) := by
            rw [hpos_eq, ← hDu_s']; exact hR_s
          have hDu_req : (D8.tree x a).u = SCB25.bareVtx x.P a.path a.inc.1.pos := by
            change (D8.tree x a).u = SCB25.bareVtx x.P w a.inc.1.pos
            rw [hpos_eq]; exact hDu_eq
          have hm := mass_le_z1W hd Q ε h x a D hDu_req hR_req (range (x.t + 1)) Subset.rfl hD z
          refine hm.trans_eq ?_
          have hcongr : ∀ {j₁ j₂ : ℕ} (hj_eq : j₁ = j₂)
              {T₁ T₂ : PTree (d - 1)} (hT : T₁ = T₂)
              (R₁ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w j₁) T₁)
              (R₂ : SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w j₂) T₂),
              (∀ q, R₁.lab q = R₂.lab q) →
              z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₁ (range (x.t + 1)) (fun _ => 2)
                (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
                  (L₀).block.deltaZ1 j₁ R₁) z =
              z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) T₂ (range (x.t + 1)) (fun _ => 2)
                (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
                  (L₀).block.deltaZ1 j₂ R₂) z := by
            rintro j₁ _ rfl T₁ _ rfl R₁ R₂ hlab
            have hEq : R₁ = R₂ := by cases R₁; cases R₂; congr; funext q; exact hlab q
            rw [hEq]
          refine hcongr hpos_eq hT0_eq (CompT11.mkRealize hR_req) (Rlab j) fun q => ?_
          rw [slotRealize_lab_of_good hd Q ε h p x ht w hw η k j hg q]
          have hts : D8.tree x a = D8.slot x w hg.choose (rho j) := by
            dsimp only [rho]; unfold D8.tree; rw [← hch, hrho_eq]; rfl
          change CompT11.layLab (D8.tree x a).c q = CompT11.layLab (D8.slot x w hg.choose (rho j)).c q
          rw [hts]
        have hB_half : B ⊆ (SCShort.halfSet Lblk bblk (T0 j) Wfn).filter (fun y => y.length ≤ rho j) := by
          rw [← hT0_eq, ← hrho_eq]
          exact stoppedProb_pos_subset_halfSet hd Q ε h p x a D B hB_sub hB_pos.ne' hlen Wfn hW_dom
        have hD_half : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            Cz4All hd ε h * ∑ y ∈ (SCShort.halfSet Lblk bblk (T0 j) Wfn).filter (fun y => y.length ≤ rho j),
              dpow (d - 1) ((1 - epsZ8 hd ε) * (unionLen (y :: ℓ.routes) : ℝ)) :=
          hlin_B.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hB_half fun _ _ _ => SC.Proj.dpow_nonneg _ _)
            (Cz4All_nonneg hd ε h))
        have hZ8 := z8_slot_explicit hd ε h (CgZ4 hd ε) (4 * (Lblk + bblk + 2)) Lblk bblk
          (T0 j) (rho j) (slotTree_len_le hd Q ε h p x w η k j) (range (x.t + 1)) (fun _ => 2) _
          (fun _ _ => ⟨Nat.le_succ 1, le_rfl⟩) {ℓ} (fun _ => ‖altAgy.unitChange L₀ p x η a B v‖)
          (Cz4All hd ε h) (Cz4All_nonneg hd ε h)
          (fun ℓ' hℓ' => by
            rcases Finset.mem_singleton.mp hℓ' with rfl
            exact ⟨fun q hq => hT0_eq ▸ hroutes q hq, hrho_eq ▸ hgdist_le⟩)
          (fun ℓ' hℓ' => by
            rcases Finset.mem_singleton.mp hℓ' with rfl
            exact ⟨norm_nonneg _, hD_half⟩)
        have hD_le_z8 : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            (CetaZ8 hd ε (CgZ4 hd ε) * Cz4All hd ε h) *
              Real.exp ((aZ2 hd ε / 4) * (rho j : ℝ)) * Wfn [] := by
          have h1 : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
              Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
                ‖altAgy.unitChange L₀ p x η a B v‖ :=
            le_mul_of_one_le_left (norm_nonneg _)
              (Real.one_le_exp (mul_nonneg (cZ8_pos hd ε (CgZ4 hd ε)).le
                (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
          have h2 : Real.exp (cZ8 hd ε (CgZ4 hd ε) * ((ℓ.m0 : ℝ) + (ℓ.gDist : ℝ))) *
                ‖altAgy.unitChange L₀ p x η a B v‖ =
              z8Sum (cZ8 hd ε (CgZ4 hd ε)) {ℓ} ShortLabel.m0 ShortLabel.gDist
                (fun _ => ‖altAgy.unitChange L₀ p x η a B v‖) := by
            unfold z8Sum; simp
          rw [h2] at h1; exact h1.trans hZ8
        have hexp_b : Real.exp (aZ2 hd ε * (rho j : ℝ)) * Wfn [] ≤ bstar j := by
          have h1 := hrow_z2 j hjle
          have h2 : Real.exp (aZ2 hd ε * (rho j : ℝ)) ≤
              Real.exp (aZ2 hd ε * ((1 + rho j : ℕ) : ℝ)) :=
            Real.exp_le_exp.mpr (by
              have ha0 := aZ2_pos hd ε
              push_cast; nlinarith only [ha0, Nat.cast_nonneg (α := ℝ) (rho j)])
          exact (mul_le_mul_of_nonneg_right h2 hWx_nn).trans h1
        -- Extract the two `(Z10)` inequalities at `(tau2_Z10, C_Z10)` directly from `z10_inst_spec`!
        have hz10_spec := (z10_inst_spec hd ε h).choose_spec.choose_spec.2.2
        have hz10_1 : Real.exp (tau2_Z10 hd ε h * (rho j : ℝ)) * ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            C_Z10 hd ε h * dpow (d - 1) (ℓ.m0 : ℝ) * Real.exp (tau1_Z10 hd ε * (ℓ.m0 : ℝ)) *
              (if (rho j : ℝ) ≤ D1_Z10 hd ε * (ℓ.m0 : ℝ) then 1 else bstar j) :=
          hz10_spec.1 (rho j) ℓ.m0 ‖altAgy.unitChange L₀ p x η a B v‖ (Wfn []) (bstar j)
            (norm_nonneg _) hWx_nn hexp_b hunif hD_le_z8
        have hz10_2 : Real.exp (tau2_Z10 hd ε h * (rho j : ℝ)) * ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            C_Z10 hd ε h * bstar j :=
          hz10_spec.2 (rho j) ‖altAgy.unitChange L₀ p x η a B v‖ (Wfn []) (bstar j)
            (norm_nonneg _) hWx_nn hexp_b hD_le_z8
        have huc_1 : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            C_Z10 hd ε h * Real.exp (-(tau2_Z10 hd ε h * (rho j : ℝ))) *
              (dpow (d - 1) (ℓ.m0 : ℝ) * Real.exp (tau1_Z10 hd ε * (ℓ.m0 : ℝ)) *
                (if (rho j : ℝ) ≤ D1_Z10 hd ε * (ℓ.m0 : ℝ) then 1 else bstar j)) := by
          have hm := mul_le_mul_of_nonneg_left hz10_1 (Real.exp_pos (-(tau2_Z10 hd ε h * (rho j : ℝ)))).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
          exact hm.trans_eq (by ring)
        have huc_2 : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            C_Z10 hd ε h * Real.exp (-(tau2_Z10 hd ε h * (rho j : ℝ))) * bstar j := by
          have hm := mul_le_mul_of_nonneg_left hz10_2 (Real.exp_pos (-(tau2_Z10 hd ε h * (rho j : ℝ)))).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
          exact hm.trans_eq (by ring)
        have huc_min : ‖altAgy.unitChange L₀ p x η a B v‖ ≤
            C_Z10 hd ε h * Real.exp (-(tau2_Z10 hd ε h * (rho j : ℝ))) *
              min (dpow (d - 1) (ℓ.m0 : ℝ) * Real.exp (tau1_Z10 hd ε * (ℓ.m0 : ℝ)) *
                    (if (rho j : ℝ) ≤ D1_Z10 hd ε * (ℓ.m0 : ℝ) then 1 else bstar j))
                  (bstar j) := by
          rw [mul_min_of_nonneg _ _ (mul_nonneg (C_Z10_nonneg hd ε h) (Real.exp_pos _).le)]
          exact le_min huc_1 huc_2
        rw [hrho_eq, hpos_eq]
        exact (mul_le_mul_of_nonneg_left huc_min (by linarith only [hd2])).trans_eq (by ring)
  · -- Trivial slot (`D8.roots = ∅`): `B = ∅`, so `unitChange = 0`!
    have hB0 : B = ∅ := Finset.subset_empty.mp (hroots0 ▸ hB_sub)
    rw [hB0, unitChange_empty_eq_zero hd Q ε h p x η a v, norm_zero, mul_zero]
    exact z10RowBound_nonneg hd Q ε h p x w hbstar_nn e

end SingleRowZ10

/-! ## 4. Depth-1 bipartite `.z4` edge weight and `SiteFineCore` `hdom` -/

section BipartiteSiteCore

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

/-- True iff row `e.2` is the first `.z4` row in `D4.rows e.1`. -/
def isFirstZ4Row (e : P7.Entry d) : Bool :=
  (D4.rows e.1).find? (fun q => decide (q.1.term = .z4)) == some e.2

open Classical in
/-- **Depth-1 bipartite `.z4` edge weight** for `SiteGas.SiteFineCore`:
- On `.O`/`.P`/`.wall` parts (`e.1.base.tkind ≠ .D`): SELF-LOOP ONLY (`tgt.core.recd = e.1`)
  with the unconditional `(Z10)` bound `z10RowBound`, creating ZERO edges to other parts!
- On `.D` parts (`e.1.base.tkind = .D`), for the FIRST `.z4` row: `z4EdgeW` (which is nonzero
  ONLY when `tgt` emits, i.e., `tgt` is `.O` or `.P`!).
- On `.D` parts, for any subsequent `.z4` row: SELF-LOOP ONLY with `((d : ℝ) - 1) * Cz4All`!
Therefore EVERY cross-part `.z4` edge goes strictly `.D → .O/.P` (bipartite depth 1, out-degree ≤ 1
on `.D`, out-degree 0 on `.O`/`.P`/`.wall`, in-degree 0 on `.D` and `.wall`)! -/
def bipartiteZ4EdgeW (bstar : ℕ → ℝ) (e : P7.Entry d) (tgt : W2.CanonPart d x.t) : ℝ :=
  if e.1.base.tkind ≠ .D then
    if tgt.core.recd = e.1 then z10RowBound hd Q ε h p x w bstar e else 0
  else if isFirstZ4Row e then
    z4EdgeW hd Q ε h p x w e tgt
  else
    if tgt.core.recd = e.1 then ((d : ℝ) - 1) * Cz4All hd ε h else 0

lemma bipartiteZ4EdgeW_nonneg {bstar : ℕ → ℝ} (hb : ∀ j, 0 ≤ bstar j)
    (e : P7.Entry d) (tgt : W2.CanonPart d x.t) :
    0 ≤ bipartiteZ4EdgeW hd Q ε h p x w bstar e tgt := by
  classical
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold bipartiteZ4EdgeW
  split_ifs
  · exact z10RowBound_nonneg hd Q ε h p x w hb e
  · exact le_rfl
  · exact z4EdgeW_nonneg hd Q ε h p x w e tgt
  · exact mul_nonneg (by linarith) (Cz4All_nonneg hd ε h)
  · exact le_rfl

/-- Every cross-part positive edge (`tgt.core.recd ≠ e.1`) of `bipartiteZ4EdgeW` leaves the
first `.z4` row of a `.D` part and enters a part with nonempty `canonDeliveries`! -/
lemma bipartiteZ4EdgeW_cross_props {bstar : ℕ → ℝ} {e : P7.Entry d} {tgt : W2.CanonPart d x.t}
    (hne : tgt.core.recd ≠ e.1) (hpos : 0 < bipartiteZ4EdgeW hd Q ε h p x w bstar e tgt) :
    e.1.base.tkind = .D ∧ isFirstZ4Row e = true ∧ (canonDeliveries x w tgt).Nonempty := by
  classical
  unfold bipartiteZ4EdgeW at hpos
  by_cases hD : e.1.base.tkind = .D
  · rw [if_neg (not_not.mpr hD)] at hpos
    by_cases hf : isFirstZ4Row e = true
    · rw [if_pos hf] at hpos
      refine ⟨hD, hf, ?_⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      unfold z4EdgeW at hpos; dsimp only at hpos
      cases hlbl : reqShortLabel hd Q ε h p x (P7.ask x w hd e) with
      | none => rw [hlbl] at hpos; exact lt_irrefl 0 hpos
      | some ℓ =>
        rw [hlbl] at hpos; dsimp only at hpos
        rw [hempty, Finset.sum_empty, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · rw [if_neg hf, if_neg hne] at hpos; exact (lt_irrefl 0 hpos).elim
  · rw [if_pos hD, if_neg hne] at hpos; exact (lt_irrefl 0 hpos).elim

/-- **Exact `SiteGas.SiteFineCore` Conjunct 1 (`hdom`) for `bipartiteZ4EdgeW`**:
valid for EVERY `r : W2.PlacedReq` whose active rows satisfy `pos = posOf idx` and whose
deliveries lie on the backbone! -/
theorem rawExact_dom_validChoices_bipartite
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (u : U3) (z_v : ℂ)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    {bstar : ℕ → ℝ} (hbstar_nn : ∀ i, 0 ≤ bstar i)
    (hbstar_z2 : ∀ (Ostar : Finset ℕ) (hOs : Ostar ⊆ range (x.t + 1))
      (T0 : ℕ → PTree (d - 1))
      (Rlab : ∀ i, SC.Proj.Realize x.P.GS (SCB25.bareVtx x.P w i) (T0 i))
      (rho : ℕ → ℕ),
      (∀ i ≤ x.t, SCShort.RealizeInj x.P.GS (SCB25.bareVtx x.P w i) (Rlab i)) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi x.P.GS (SCB25.bareVtx x.P w) (D0.cap hd ε) x.t i) →
      (∀ i ≤ x.t, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capHi x.P.GS (SCB25.bareVtx x.P w) ConcreteCA1.L.CmT i) →
      (∀ i ≤ x.t, ∀ q ∈ allPos (T0 i), q.length ≤ rho i) →
      let Wx : ℕ → ℝ := fun i =>
        z1W d (4 * (Lblk + bblk + 2)) (decRate hd ε) (T0 i) Ostar (fun _ => 2)
          (SCShort.IsWitness x.P.GS (SCB25.bareVtx x.P w) (D8.geodesic x)
            (L₀).block.deltaZ1 i (Rlab i)) []
      (∀ i ≤ x.t, Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤ bstar i) ∧
      (∑ i ∈ range (x.t + 1),
        Real.exp (aZ2 hd ε * ((1 + rho i : ℕ) : ℝ)) * Wx i ≤
          C_Z2_D0 hd ε h * (Ostar.card : ℝ)))
    {v : ℂ} (hv : v ∈ InterpLog.tube (L₀).K.rv) (θ : Fin x.t → Fin m)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : W2.PlacedReq hd Q ε h p x w)
    (hD_bb : ∀ lab ∈ P7.deliveries x w r.1.1.2,
      ∃ o ∈ range (x.t + 1), lab.1 = SCB25.bareVtx x.P w o)
    (hpos_act : ∀ (i : Fin r.1.1.2.length) (q : Fin (D4.rows (r.1.1.2.get i).recd).length),
      let e := ((r.1.1.2.get i).recd, (D4.rows (r.1.1.2.get i).recd).get q)
      P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) e →
      (P7.ask x w hd e).inc.1.pos = posOf x (P7.ask x w hd e).idx) :
    ‖altAgy.rawExact hd Q ε h p x w η a u z_v v θ r.1.1.2‖ *
        Real.exp (δ * ((altAgy.footprint' L₀ x r.1.1.2).card : ℝ)) ≤
      ∑ f ∈ W2.validChoices hd Q ε h p x w η r,
        ∏ i : Fin r.1.1.2.length,
          W2.nodeWeight (z4PartW hd Q ε h p x w η a u z_v δ)
            (bipartiteZ4EdgeW hd Q ε h p x w bstar)
            (W2.mkNode hd Q ε h p x w r f i) := by
  classical
  set c := r.1.1.2
  let act := P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
  -- Single active row domination by `∑ j : Fin c.length, bipartiteZ4EdgeW bstar e (canonPart (c.get j))`:
  have hrow_dom : ∀ (i : Fin c.length) (q : Fin (D4.rows (c.get i).recd).length),
      let e := ((c.get i).recd, (D4.rows (c.get i).recd).get q)
      act e →
      ‖altAgy.unitFixedRow L₀ p x w hd η e *
        ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
          (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
          altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v‖ ≤
        ∑ j : Fin c.length, bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get j)) := by
    intro i q e ha
    have hself_recd : (W2.canonPart L₀ p (c.get i)).core.recd = e.1 := rfl
    have hsingle : ∀ val : ℝ, val ≤ bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get i)) →
        val ≤ ∑ j : Fin c.length, bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get j)) :=
      fun val hval => hval.trans (Finset.single_le_sum
        (f := fun j => bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get j)))
        (fun j _ => bipartiteZ4EdgeW_nonneg hd Q ε h p x w hbstar_nn e _) (Finset.mem_univ i))
    by_cases hD : e.1.base.tkind ≠ .D
    · refine hsingle _ ?_
      have hbw : bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get i)) =
          z10RowBound hd Q ε h p x w bstar e := by
        unfold bipartiteZ4EdgeW; rw [if_pos hD, if_pos hself_recd]
      rw [hbw]
      exact active_z4_row_le_z10RowBound hd Q ε h p x ht w hw η hη hbstar_nn hbstar_z2
        hv (P7.deliveries x w c) hD_bb e ha (hpos_act i q ha)
    · by_cases hf : isFirstZ4Row e = true
      · have hbw : ∀ j : Fin c.length,
            bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get j)) =
            z4EdgeW hd Q ε h p x w e (W2.canonPart L₀ p (c.get j)) := fun j => by
          unfold bipartiteZ4EdgeW; rw [if_neg hD, if_pos hf]
        simp_rw [hbw]
        exact active_z4_row_le_sum_edgeW hd Q ε h p x ht w hw c η hη hv e ha
      · refine hsingle _ ?_
        have hbw : bipartiteZ4EdgeW hd Q ε h p x w bstar e (W2.canonPart L₀ p (c.get i)) =
            ((d : ℝ) - 1) * Cz4All hd ε h := by
          unfold bipartiteZ4EdgeW; rw [if_neg hD, if_neg hf, if_pos hself_recd]
        rw [hbw]
        have hz10 := active_z4_row_le_z10RowBound hd Q ε h p x ht w hw η hη hbstar_nn hbstar_z2
          hv (P7.deliveries x w c) hD_bb e ha (hpos_act i q ha)
        refine hz10.trans ?_
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        unfold z10RowBound; dsimp only
        cases hlbl : reqShortLabel hd Q ε h p x (P7.ask x w hd e) with
        | none => exact mul_nonneg (by linarith only [hd2]) (Cz4All_nonneg hd ε h)
        | some ℓ =>
          refine (min_le_left _ _).trans ?_
          have hdp1 : dpow (d - 1) ((1 - epsZ8 hd ε) * (ℓ.m0 : ℝ)) ≤ 1 := by
            unfold dpow
            have hd1 : (1 : ℝ) ≤ ((d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 + 1 by omega)
            have heps1 : epsZ8 hd ε ≤ 1 := (epsZ8_le_decRate hd ε h).trans (by
              have hb := beta_le_tiny_log hd ε h
              have hlog := ConcreteCA1.L.log_pos_of_two_le hd
              unfold decRate; rw [div_le_one (by linarith only [hlog])]; linarith only [hb, hlog])
            exact Real.rpow_le_one_of_one_le_of_nonpos hd1
              (by nlinarith only [heps1, Nat.cast_nonneg (α := ℝ) ℓ.m0])
          calc ((d : ℝ) - 1) * Cz4All hd ε h * dpow (d - 1) ((1 - epsZ8 hd ε) * (ℓ.m0 : ℝ))
              ≤ ((d : ℝ) - 1) * Cz4All hd ε h * 1 :=
                mul_le_mul_of_nonneg_left hdp1 (mul_nonneg (by linarith only [hd2]) (Cz4All_nonneg hd ε h))
            _ = ((d : ℝ) - 1) * Cz4All hd ε h := mul_one _
  -- Repeat the exact per-part factorization + `Fintype.prod_sum` expansion from `Z4Edge`:
  have hlist_prod : ∀ {β α : Type} [CommMonoid α] (l : List β) (f : β → α),
      (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := fun l f => by
    rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]; rfl
  let y := Readers.atTail L₀ p x η a (P8.basePoint L₀ p x).2.2.2
  have hfp_card : (altAgy.footprint' L₀ x c).card ≤
      ∑ i : Fin c.length, (altAgy.sites' L₀ x (c.get i)).card := by
    have haux : ∀ l : List (Part d x.t),
        (altAgy.footprint' L₀ x l).card ≤ (l.map fun I => (altAgy.sites' L₀ x I).card).sum := by
      intro l
      induction l with
      | nil => simp [altAgy.footprint']
      | cons I l ih =>
        rw [altAgy.footprint'_cons, List.map_cons, List.sum_cons]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    have hsum_eq : (c.map fun I => (altAgy.sites' L₀ x I).card).sum =
        ∑ i : Fin c.length, (altAgy.sites' L₀ x (c.get i)).card := by
      rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]; rfl
    exact hsum_eq ▸ haux c
  have hexp_le : Real.exp (δ * ((altAgy.footprint' L₀ x c).card : ℝ)) ≤
      ∏ i : Fin c.length, Real.exp (δ * ((altAgy.sites' L₀ x (c.get i)).card : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hfp_card) hδ)
  have hmon_eq : ‖mon (D8.uGrade c) u‖ = ∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖ := by
    have haux : ∀ l : List (Part d x.t),
        mon (D8.uGrade l) u = (l.map fun I => mon I.intrinsic u).prod := by
      intro l
      induction l with
      | nil => simp [D8.uGrade, mon]
      | cons I l ih =>
        rw [D8.uGrade, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← ih]
        change mon (I.intrinsic + D8.uGrade l) u = mon I.intrinsic u * mon (D8.uGrade l) u
        simp only [mon, Prod.fst_add, Prod.snd_add, pow_add]; ring
    rw [haux c, hlist_prod, norm_prod]
  have hz_eq : ‖z_v ^ D8.zGrade c‖ = ∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost := by
    rw [norm_pow]
    have haux : D8.zGrade c = ∑ i : Fin c.length, (c.get i).cost := by
      unfold D8.zGrade; rw [← List.ofFn_getElem_eq_map, Fin.sum_ofFn]; rfl
    rw [haux, Finset.prod_pow_eq_pow_sum]
  have houter_eq : ‖Readers.outer L₀ p x w c η a‖ =
      ∏ i : Fin c.length, (‖D9.replay L₀ p x w y false (c.get i)‖ *
        ‖D8.coverFactor L₀ p x w y (c.get i)‖) := by
    unfold Readers.outer; dsimp only
    rw [hlist_prod, norm_prod]
    exact Finset.prod_congr rfl fun i _ => norm_mul _ _
  have hus_le : ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ ≤
      ∏ i : Fin c.length,
        (((D4.rows (c.get i).recd).map fun q =>
          if act ((c.get i).recd, q) then (1 : ℝ)
          else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod *
        ∏ q : Fin (D4.rows (c.get i).recd).length,
          if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              bipartiteZ4EdgeW hd Q ε h p x w bstar ((c.get i).recd, (D4.rows (c.get i).recd).get q)
                (W2.canonPart L₀ p (c.get j))
          else 1) := by
    let F : P7.Entry d → ℂ := fun e =>
      altAgy.unitFixedRow L₀ p x w hd η e *
        if act e then
          ∑ B ∈ (D8.roots L₀ x (P7.ask x w hd e)).powerset,
            (D8.stoppedProb L₀ x (P7.ask x w hd e) (P7.deliveries x w c) B : ℂ) *
            altAgy.unitChange L₀ p x η (P7.ask x w hd e) B v
        else 1
    have hus_eq : altAgy.unitStoppedRows L₀ p x w c hd η v = ((P7.ordered x c).map F).prod := by
      unfold altAgy.unitStoppedRows altAgy.unitFixedProduct
      rw [hlist_prod (P7.ordered x c) F]
      have hps : (∏ j : P7.Occ x c, F ((P7.ordered x c).get j)) =
          (∏ j : P7.Occ x c, altAgy.unitFixedRow L₀ p x w hd η ((P7.ordered x c).get j)) *
          (∏ j : P7.Occ x c,
            if act ((P7.ordered x c).get j) then
              ∑ B ∈ (D8.roots L₀ x (P7.reader x w c hd j)).powerset,
                (D8.stoppedProb L₀ x (P7.reader x w c hd j) (P7.deliveries x w c) B : ℂ) *
                altAgy.unitChange L₀ p x η (P7.reader x w c hd j) B v
            else 1) := by rw [← Finset.prod_mul_distrib]; rfl
      rw [hps, ← Finset.prod_filter]; rfl
    rw [hus_eq]
    have hord_map : ∀ (l : List (Part d x.t)),
        ‖((P7.ordered x l).map F).prod‖ =
        ∏ i : Fin l.length,
          ∏ q : Fin (D4.rows (l.get i).recd).length,
            ‖F ((l.get i).recd, (D4.rows (l.get i).recd).get q)‖ := by
      intro l
      rw [← hlist_prod l (fun I => ∏ q : Fin (D4.rows I.recd).length, ‖F (I.recd, (D4.rows I.recd).get q)‖)]
      induction l with
      | nil => simp [P7.ordered]
      | cons I l ih =>
        simp only [P7.ordered, List.flatMap_cons, List.map_append, List.prod_append, norm_mul,
          List.map_cons, List.prod_cons]
        unfold P7.ordered at ih; rw [ih]
        congr 1
        rw [List.map_map, hlist_prod (D4.rows I.recd) (F ∘ fun q => (I.recd, q)), norm_prod]; rfl
    rw [hord_map c]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun q _ => norm_nonneg _) fun i _ => ?_
    rw [hlist_prod (D4.rows (c.get i).recd), ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => ?_
    by_cases ha : act ((c.get i).recd, (D4.rows (c.get i).recd).get q)
    · simp only [F, ha, ↓reduceIte, one_mul]; exact hrow_dom i q ha
    · simp only [F, ha, ↓reduceIte, mul_one]; exact le_rfl
  have hnodup_le : ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ ≤ 1 := by
    split_ifs <;> simp
  have hsc_le : ‖Copies.scalar Q L₀ p x.P w θ c‖ ≤ 1 := Copies.scalar_bound Q L₀ p x.P w hd θ c
  have hraw_le : ‖altAgy.rawExact hd Q ε h p x w η a u z_v v θ c‖ *
      Real.exp (δ * ((altAgy.footprint' L₀ x c).card : ℝ)) ≤
      ∏ i : Fin c.length,
        (z4PartW hd Q ε h p x w η a u z_v δ (W2.canonPart L₀ p (c.get i)) *
          ∏ q : Fin (D4.rows (c.get i).recd).length,
            if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
              ∑ j : Fin c.length,
                bipartiteZ4EdgeW hd Q ε h p x w bstar
                  ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
            else 1) := by
    unfold altAgy.rawExact; simp only [norm_mul]; rw [hmon_eq, hz_eq, houter_eq]
    have h1 : ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
        ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ ≤ ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hnodup_le
    have hnnA : 0 ≤ (∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖) *
        (∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
    have hnnB : 0 ≤ ∏ i : Fin c.length, ‖D9.replay L₀ p x w y false (c.get i)‖ *
        ‖D8.coverFactor L₀ p x w y (c.get i)‖ :=
      Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnnC : 0 ≤ ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
        ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h3 : (∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖) *
        (∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost) *
        ((∏ i : Fin c.length, ‖D9.replay L₀ p x w y false (c.get i)‖ * ‖D8.coverFactor L₀ p x w y (c.get i)‖) *
          (‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
            ‖altAgy.unitStoppedRows L₀ p x w c hd η v‖)) *
        ‖Copies.scalar Q L₀ p x.P w θ c‖ *
        Real.exp (δ * ((altAgy.footprint' L₀ x c).card : ℝ)) ≤
        (∏ i : Fin c.length, ‖mon (c.get i).intrinsic u‖) *
        (∏ i : Fin c.length, ‖z_v‖ ^ (c.get i).cost) *
        ((∏ i : Fin c.length, ‖D9.replay L₀ p x w y false (c.get i)‖ * ‖D8.coverFactor L₀ p x w y (c.get i)‖) *
          (∏ i : Fin c.length,
            (((D4.rows (c.get i).recd).map fun q =>
              if act ((c.get i).recd, q) then (1 : ℝ)
              else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod *
            ∏ q : Fin (D4.rows (c.get i).recd).length,
              if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
                ∑ j : Fin c.length,
                  bipartiteZ4EdgeW hd Q ε h p x w bstar
                    ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
              else 1))) *
        1 * (∏ i : Fin c.length, Real.exp (δ * ((altAgy.sites' L₀ x (c.get i)).card : ℝ))) := by
      refine mul_le_mul (mul_le_mul ?_ hsc_le (norm_nonneg _) ?_) hexp_le (Real.exp_pos _).le ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans hus_le) hnnB) hnnA
      · exact mul_nonneg hnnA (mul_nonneg hnnB ((h1.trans hus_le).trans' hnnC))
      · exact mul_nonneg (mul_nonneg hnnA (mul_nonneg hnnB ((h1.trans hus_le).trans' hnnC))) zero_le_one
    refine h3.trans ?_
    rw [mul_one, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have hp1 : 0 ≤ ((D4.rows (c.get i).recd).map fun q =>
          if act ((c.get i).recd, q) then (1 : ℝ)
          else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod :=
        List.prod_nonneg fun r' hr' => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr'; split_ifs <;> [exact zero_le_one; exact norm_nonneg _]
      have hp2 : 0 ≤ ∏ q : Fin (D4.rows (c.get i).recd).length,
          if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              bipartiteZ4EdgeW hd Q ε h p x w bstar
                ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
          else 1 :=
        Finset.prod_nonneg fun q _ => by
          split_ifs
          · exact Finset.sum_nonneg fun j _ => bipartiteZ4EdgeW_nonneg hd Q ε h p x w hbstar_nn _ _
          · exact zero_le_one
      exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hp1 hp2))) (Real.exp_pos _).le
    · have hre : ‖mon (c.get i).intrinsic u‖ * ‖z_v‖ ^ (c.get i).cost *
          (‖D9.replay L₀ p x w y false (c.get i)‖ * ‖D8.coverFactor L₀ p x w y (c.get i)‖ *
            (((D4.rows (c.get i).recd).map fun q =>
                if act ((c.get i).recd, q) then (1 : ℝ)
                else ‖altAgy.unitFixedRow L₀ p x w hd η ((c.get i).recd, q)‖).prod *
              ∏ q : Fin (D4.rows (c.get i).recd).length,
                if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
                  ∑ j : Fin c.length,
                    bipartiteZ4EdgeW hd Q ε h p x w bstar
                      ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
                else 1)) *
          Real.exp (δ * ((altAgy.sites' L₀ x (c.get i)).card : ℝ)) =
          partRawNorm hd Q ε h p x w η a u z_v δ (c.get i) *
            ∏ q : Fin (D4.rows (c.get i).recd).length,
              if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
                ∑ j : Fin c.length,
                  bipartiteZ4EdgeW hd Q ε h p x w bstar
                    ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
              else 1 := by unfold partRawNorm; ring
      rw [hre]
      refine mul_le_mul_of_nonneg_right (partRawNorm_le_z4PartW hd Q ε h p x w η a u z_v δ r i) ?_
      exact Finset.prod_nonneg fun q _ => by
        split_ifs
        · exact Finset.sum_nonneg fun j _ => bipartiteZ4EdgeW_nonneg hd Q ε h p x w hbstar_nn _ _
        · exact zero_le_one
  refine hraw_le.trans_eq ?_
  let RowIdx := (i : Fin c.length) × Fin (D4.rows (c.get i).recd).length
  let opts : RowIdx → Finset (Option (Fin c.length)) := fun iq =>
    if act ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2) then
      (Finset.univ : Finset (Fin c.length)).image some
    else {none}
  let term : (iq : RowIdx) → Option (Fin c.length) → ℝ := fun iq opt =>
    match opt with
    | none => 1
    | some j => bipartiteZ4EdgeW hd Q ε h p x w bstar
        ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2) (W2.canonPart L₀ p (c.get j))
  have hprod_expand :
      (∏ i : Fin c.length,
        ∏ q : Fin (D4.rows (c.get i).recd).length,
          if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
            ∑ j : Fin c.length,
              bipartiteZ4EdgeW hd Q ε h p x w bstar
                ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
          else 1) =
      ∑ f ∈ W2.validChoices hd Q ε h p x w η r,
        ∏ i : Fin c.length,
          (List.zipWith (fun q opt =>
            match opt with
            | none => (1 : ℝ)
            | some tgt => bipartiteZ4EdgeW hd Q ε h p x w bstar ((c.get i).recd, q) tgt)
            (D4.rows (c.get i).recd)
            ((List.finRange (D4.rows (c.get i).recd).length).map fun q =>
              (f i q).map fun j => W2.canonPart L₀ p (c.get j))).prod := by
    have hsigma :
        (∏ i : Fin c.length,
          ∏ q : Fin (D4.rows (c.get i).recd).length,
            if act ((c.get i).recd, (D4.rows (c.get i).recd).get q) then
              ∑ j : Fin c.length,
                bipartiteZ4EdgeW hd Q ε h p x w bstar
                  ((c.get i).recd, (D4.rows (c.get i).recd).get q) (W2.canonPart L₀ p (c.get j))
            else 1) =
        ∏ iq : RowIdx, ∑ opt ∈ opts iq, term iq opt := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
      dsimp only [opts, term]
      split_ifs with ha
      · rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
      · simp
    rw [hsigma, Finset.prod_univ_sum]
    refine Finset.sum_bij (fun g _ i q => g ⟨i, q⟩) ?_ ?_ ?_ ?_
    · intro g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i q => ?_⟩
      have hmem := Fintype.mem_piFinset.mp hg ⟨i, q⟩
      dsimp only [opts] at hmem
      by_cases ha : act ((c.get i).recd, (D4.rows (c.get i).recd).get q)
      · rw [if_pos ha] at hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        dsimp only; rw [← hj]; exact iff_of_true rfl ha
      · rw [if_neg ha] at hmem
        dsimp only; rw [Finset.mem_singleton.mp hmem]; exact iff_of_false Bool.false_ne_true ha
    · intro g₁ _ g₂ _ he
      funext ⟨i, q⟩
      exact congrFun (congrFun he i) q
    · intro f hf
      have hvc := (Finset.mem_filter.mp hf).2
      refine ⟨fun iq => f iq.1 iq.2, Fintype.mem_piFinset.mpr fun iq => ?_, rfl⟩
      dsimp only [opts]
      by_cases ha : act ((c.get iq.1).recd, (D4.rows (c.get iq.1).recd).get iq.2)
      · rw [if_pos ha]
        cases hfiq : f iq.1 iq.2 with
        | none => have := (hvc iq.1 iq.2).mpr ha; simp [hfiq] at this
        | some j => exact Finset.mem_image_of_mem some (Finset.mem_univ j)
      · rw [if_neg ha]
        cases hfiq : f iq.1 iq.2 with
        | none => exact Finset.mem_singleton_self none
        | some j => exact absurd ((hvc iq.1 iq.2).mp (by simp [hfiq])) ha
    · intro g _
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hzip : ∀ (l : List (D4.Inc d)) (f0 : Fin l.length → Option (Fin c.length)),
          (List.zipWith (fun q opt =>
            match opt with
            | none => (1 : ℝ)
            | some tgt => bipartiteZ4EdgeW hd Q ε h p x w bstar ((c.get i).recd, q) tgt)
            l ((List.finRange l.length).map fun q => (f0 q).map fun j => W2.canonPart L₀ p (c.get j))).prod =
          ∏ q : Fin l.length,
            match f0 q with
            | none => 1
            | some j => bipartiteZ4EdgeW hd Q ε h p x w bstar
                ((c.get i).recd, l.get q) (W2.canonPart L₀ p (c.get j)) := by
        intro l f0
        rw [← Fin.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
        simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
          Fin.cast_mk]
        cases f0 ⟨k, by simpa using hk₂⟩ <;> rfl
      exact (hzip (D4.rows (c.get i).recd) (fun q => g ⟨i, q⟩)).symm
  rw [Finset.prod_mul_distrib, hprod_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold W2.nodeWeight W2.mkNode
  dsimp only [c]
  have hrecd : (W2.canonPart L₀ p (r.1.1.2.get i)).core.recd = (r.1.1.2.get i).recd := rfl
  rw [hrecd]
  congr 3
  funext q opt
  cases opt <;> rfl

end BipartiteSiteCore

end CritFPTAS.CA1V2J.P16.altAgyR2
end
