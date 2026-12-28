import CritFPTAS.CA1V2_P16K3_ReqRich

/-! Full labels on live rows. A mask witnessing liveness must be supported
on the request roots and sparse, even when the cut has no sites. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRich
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy
open SCCutsPre (IsCut)
open Probe2Layout Probe2Layout.PTree
open altAgyR2 altNamed
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 2400

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))

local notation "lam" => (epsZ8 hd ε)
local notation "oldL" => (reqShortLabel hd Q ε h p x)


open private Arms.routes from CritFPTAS.CA1V2_P16K3_Arms
local notation "P₀" => (fresh hd Q ε h p x)
local notation "ℓ₀" => (label hd Q ε h p x)

def switch {n : ℕ} : ShortLabel n → Option ℕ
  | .switchDiff _ _ k => some k
  | _ => none

def displays (a : D8.Request x) (ℓ : ShortLabel (d - 1)) : Prop :=
  let D := D8.tree x a
  let r := a.inc.1
  ℓ.routes[0]?.bind (D8.arm x D) = some (D4.mainLeg r) ∧
    ℓ.routes[1]?.bind (D8.arm x D) = r.legs[1]? ∧
    switch ℓ = r.alt.map Prod.fst

theorem old_mat (a : D8.Request x) {ℓ : ShortLabel (d-1)}
    (hm : a.inc.1.ch = .mat) (ho : oldL a = some ℓ) :
    ∃ z ∈ nodes (D8.T0D (D8.tree x a)),
      D8.arm x (D8.tree x a) z = some (D4.mainLeg a.inc.1) ∧
      ℓ = rowShortLabel hd Q ε h p x (D8.tree x a) a.inc.1 z := by
  unfold reqShortLabel at ho
  dsimp only at ho
  rw [hm] at ho
  dsimp only at ho
  split at ho
  next hz => exact ⟨_,hz.choose_spec.1,hz.choose_spec.2,(Option.some.inj ho).symm⟩
  next => contradiction

theorem row_switch (D : D8.SlotD x.V d) (r : RowD) (z : Pos (d-1)) :
    switch (rowShortLabel hd Q ε h p x D r z) = r.alt.map Prod.fst ∧
    (rowShortLabel hd Q ε h p x D r z).gDist = (r.alt.map Prod.fst).getD 0 := by
  unfold rowShortLabel
  dsimp only
  cases r.alt <;> exact ⟨rfl,rfl⟩

theorem fresh_data (a : D8.Request x) {z γ : Pos (d-1)}
    (hp : P₀ a z γ) {ℓ : ShortLabel (d-1)} (ho : oldL a = some ℓ) :
    displays x a (pairLabel a.inc.1 z γ) ∧
    (∀ q ∈ (pairLabel a.inc.1 z γ).routes, q ∈ allPos (D8.T0D (D8.tree x a))) ∧
    (pairLabel a.inc.1 z γ).gDist = ℓ.gDist := by
  obtain ⟨hm,hz,ha,_,_,hγ,hγa,_⟩ := hp
  obtain ⟨z',_,_,rfl⟩ := old_mat hd Q ε h p x a hm ho
  have he := (row_switch hd Q ε h p x (D8.tree x a) a.inc.1 z').2
  rw [he]
  have hr : (pairLabel a.inc.1 z γ).routes = [z,γ] := by
    unfold pairLabel
    split <;> rfl
  unfold displays
  dsimp only
  rw [hr]
  refine ⟨⟨ha,hγa,?_⟩,?_,?_⟩
  · unfold pairLabel
    cases a.inc.1.alt <;> rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    exact mem_union_left _ (hq.elim (fun h => h.symm ▸ hz) (fun h => h.symm ▸ hγ))
  · unfold pairLabel
    cases a.inc.1.alt <;> rfl

theorem keep_mat (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    (hne : unitChange L₀ p x η a B v ≠ 0)
    (hf : ¬ ∃ z γ, P₀ a z γ) {ℓ : ShortLabel (d-1)} (ho : oldL a = some ℓ)
    (hm : a.inc.1.ch = .mat)
    (hs : ∃ s : Fin d, P7K.S1.Geo.LegShape x a.path a.inc.1.pos s a.inc.1) :
    displays x a ℓ := by
  obtain ⟨z,hz,ha,rfl⟩ := old_mat hd Q ε h p x a hm ho
  obtain ⟨s,hs⟩ := hs
  refine ⟨?_,?_,(row_switch hd Q ε h p x (D8.tree x a) a.inc.1 z).1⟩
  · rcases Arms.routes hd Q ε h p x (D8.tree x a) a.inc.1 z with ⟨hr,_⟩|⟨_,_,hr,_⟩ <;>
      rw [hr] <;> exact ha
  rcases Arms.routes hd Q ε h p x (D8.tree x a) a.inc.1 z with ⟨hr,hn⟩|⟨γ,_,hr,hγ⟩
  · rw [hr]
    cases hb : a.inc.1.legs[1]? with
    | none => rfl
    | some b =>
      have hremote := hs.remote b hb _ (P7K.S1.Cut.arm_last x ha)
      rcases MatJoint.pin_change hd Q ε h p x η a hbal hcut hsp hv hm hz ha hremote
        (fun h => hn ⟨hm,hremote,h⟩) with he|⟨γ,hγ,hγa,_⟩
      · exact (hne he).elim
      exact (hf ⟨z,γ,hm,hz,ha,hremote,fun h => hn ⟨hm,hremote,h⟩,hγ,hγa,⟨b,hb⟩,_,ho,hr⟩).elim
  · rw [hr]
    exact hγ

def fits (a : D8.Request x) (ℓ : ShortLabel (d - 1)) : Prop :=
  (∀ q ∈ ℓ.routes, q ∈ allPos (D8.T0D (D8.tree x a))) ∧
    ℓ.gDist ≤ CgZ4 hd ε * (1 + a.inc.1.rho) ∧
    ℓ.m0 ≤ 2 * a.inc.1.rho ∧
    (a.inc.1.ch = .mat →
      (∃ s : Fin d, P7K.S1.Geo.LegShape x a.path a.inc.1.pos s a.inc.1) → displays x a ℓ)

theorem fits_of_geom (η : D6.Sample L₀ p x) (a : D8.Request x)
    {u : x.V} (hbal : Balanced 4 (D8.T0D (D8.tree x a)))
    (hR : CompT11.IsRealize x.P.GS (D8.tree x a).u (D8.T0D (D8.tree x a)) (CompT11.layLab (D8.tree x a).c))
    (hcut : IsCut x.P.GS (d - 1 + 1) u (some (D8.tree x a).u) (D8.tree x a).c)
    (hη : (D6.observed x L₀ p η).spin ∈ indepSets x.P.G x.P.S)
    {B : D8.Mask d} (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)
    (hne : unitChange L₀ p x η a B v ≠ 0) :
    ∃ ℓ, ℓ₀ a = some ℓ ∧ fits hd ε x a ℓ := by
  have hlen := allPos_slot_length_le hd x a.path a.idx a.inc.1.rho
  have hu := unitChange_all_z4_bounds hd Q ε h p x η a hbal hR hcut hη hsp hv hlen
  cases ho : oldL a with
  | none => rw [ho] at hu; exact (hne hu).elim
  | some ℓ =>
    rw [ho] at hu
    have hg : ℓ.gDist ≤ CgZ4 hd ε * (1 + a.inc.1.rho) :=
      le_of_not_gt fun hgt => hne (hu.2.1 hgt)
    unfold label
    by_cases ht : ∃ z γ, P₀ a z γ
    · rw [dif_pos ht]
      obtain ⟨hr,hp,he⟩ := fresh_data hd Q ε h p x a ht.choose_spec.choose_spec ho
      exact ⟨_,rfl,hp,he.trans_le hg,shortLabel_m0_le_two_mul hlen _ hp,fun _ _ => hr⟩
    · rw [dif_neg ht]
      exact ⟨ℓ,ho,hu.1,hg,shortLabel_m0_le_two_mul hlen _ hu.1,
        keep_mat hd Q ε h p x η a hbal hcut hsp hv hne ht ho⟩

theorem live_label (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (a : D8.Request x) (hap : a.path = w)
    {B : D8.Mask d} (hB : B ⊆ D8.roots L₀ x a)
    (hsp : P8.Sparse L₀ x a (D8.stopped L₀ x a B))
    {v : ℂ} (hv : v ∈ dom L₀)

    (hne : unitChange L₀ p x η a B v ≠ 0) :
    ∃ ℓ, ℓ₀ a = some ℓ ∧ fits hd ε x a ℓ := by
  have htriv_case : (D8.tree x a).c.S = ∅ →
      ∃ ℓ, ℓ₀ a = some ℓ ∧ fits hd ε x a ℓ := by
    intro hS
    have hleaf : D8.T0D (D8.tree x a) = PTree.leaf := by
      unfold D8.T0D CompT11.layT; simp [CompT11.treeOf, hS]
    have hroots : D8.roots L₀ x a = ∅ := by
      unfold D8.roots; rw [hleaf]
      ext y; simp only [Finset.notMem_empty, iff_false]
      intro hy
      have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
      obtain ⟨sy, hsy, hmn⟩ := (regRootsT0_sub hL1 hy).2
      cases y with
      | nil => cases hsy; simp [PTree.mn] at hmn
      | cons _ _ => simp [PTree.sub] at hsy
    have hB_empty : B = ∅ := Finset.subset_empty.mp (hroots ▸ hB)
    exact (hne (hB_empty.symm ▸ unitChange_empty_eq_zero hd Q ε h p x η a v)).elim
  have hS_triv : a.inc.1.rho = 0 ∨ D6.physical x a.path a.idx = none ∨
      (∃ j s, D6.physical x a.path a.idx = some (j, s) ∧
        (D4.slotRoot x a.path j s = none ∨ D6.weight x a.path a.idx (some (j, s)) = 1)) →
      (D8.tree x a).c.S = ∅ := by
    intro htriv
    have hDc : (D8.tree x a).c =
        D8.cutC x.P (SCLevels.truncCut (D6.cut x a.path a.idx (D6.physical x a.path a.idx)) a.inc.1.rho) := rfl
    rw [hDc]
    apply P7.altAgy.cutC_S_empty x hd
    rcases htriv with h0 | hnone | ⟨j, s, hphys, htr⟩
    · rw [h0]; ext γ; simp [SCLevels.truncCut]
    · rw [hnone]; ext γ; simp [D6.cut, D6.pin, SCLevels.truncCut]
    · rw [hphys]
      have hw1 : D6.weight x a.path a.idx (some (j, s)) = 1 := by
        rcases htr with hr | hw1
        · simp [D6.weight, hr]
        · exact hw1
      ext γ; simp [D6.cut, hw1, D6.pin, SCLevels.truncCut]
  by_cases hn : a.inc.1.rho = 0
  · exact htriv_case (hS_triv (Or.inl hn))
  cases hphys : D6.physical x a.path a.idx with
  | none => exact htriv_case (hS_triv (Or.inr (Or.inl hphys)))
  | some js =>
    rcases js with ⟨j, s⟩
    cases hroot : D4.slotRoot x a.path j s with
    | none => exact htriv_case (hS_triv (Or.inr (Or.inr ⟨j, s, hphys, Or.inl hroot⟩)))
    | some u =>
      by_cases hw1 : D6.weight x a.path a.idx (some (j, s)) = 1
      · exact htriv_case (hS_triv (Or.inr (Or.inr ⟨j, s, hphys, Or.inr hw1⟩)))
      · have hjle := d6_physical_pos_le x a.path a.idx hphys
        have hadj : x.P.GS.Adj (D6.vertex x a.path j) u :=
          (P15.chosen_adj x ht a.path (hap ▸ hw) (j, s) u hroot hjle).1
        obtain ⟨_, hcut, _, hbal, hR⟩ :=
          P7.altAgy.slot_geom x a.path hd a.idx hphys hroot hadj hw1 (n := a.inc.1.rho) (by omega)
        exact fits_of_geom hd Q ε h p x η a hbal hR hcut hη hsp hv hne

end CritFPTAS.CA1V2J.P16.P16K3.ReqRich
end
