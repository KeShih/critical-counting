import CritFPTAS.CA1V2_P7K_S4_a
import CritFPTAS.CA1V2_P7_alt_agy_Vanish

/-!
# CA-1 v2, P7K, Step 4 (piece 4b, N2 protection). The site of a live demand

The value of a physical row is a sum, over the nodes of a layout of its slot whose arm is the
main leg, of the heat-bath output (`D8.atDepth`); every change, term, B22 face and level split
of the row is a combination of such sums (`rowValue_zero_of_nodes`). A node of any layout
(shortened or not) of the slot of index `i` is an interior word of the cut `D6.cut x w i a`
at the actual label `a = D6.physical x w i`, and that cut is a pin without interior words when
the label is absent or its N2 weight is one (`slot_node`). Hence a physical demand row with a
nonzero value somewhere has its site at the label of an interior word of an active cut
(`site_of_live`). For a side window (`.inl`) the interior words of an active cut have zero N2
comparisons (`P7.altAgy.cut_S_comparisons_zero`), so the site is neither a protected pivot nor
the root of a counterpart side (`site_protected`, projection.md:176: "the multiplier omits its
primary site and the other protected sites are excluded from the interior").
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open private cutC_nodes_extract from CritFPTAS.CA1V2_P7_alt_agy_Geom

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Nodes
variable (x : Instc d) (w : Word d x.t)

/-- A node of a layout of the slot of index `i` is an interior word of the active cut. -/
theorem slot_node (hd : 2 ≤ d) (i : D6.Index d x.t) (n : ℕ) (K : PhiConst2) (s : D8.Deform d)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (D8.layout x K (D8.slot x w i n) s)) :
    ∃ a, D6.physical x w i = some a ∧ D6.weight x w i (some a) ≠ 1 ∧
      ∃ b ∈ (D6.cut x w i (some a)).S,
        D8.zVD (D8.slot x w i n) z = (D6.cut x w i (some a)).lab b := by
  have hzT0 : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) := by
    cases s with
    | none => exact hz
    | some sv => exact (P7.altAgy.allPos_shortAt_sub K.bblk sv.1 (D8.T0D (D8.slot x w i n))).1 hz
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n) := rfl
  have hz' : z ∈ SC.Proj.nodes (CompT11.layT
      (D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n))) := by
    rw [← hDc]
    exact hzT0
  obtain ⟨b, hb, hlab⟩ := cutC_nodes_extract x.P hd _ hz'
  have hbS : b ∈ (D6.cut x w i (D6.physical x w i)).S := (Finset.mem_filter.mp hb).1
  have hlab' : CompT11.layLab (D8.slot x w i n).c z =
      some ((D6.cut x w i (D6.physical x w i)).lab b) := by
    rw [hDc]
    exact hlab
  revert hbS hlab'
  cases ha : D6.physical x w i with
  | none =>
    intro hbS
    simp [D6.cut, D6.pin] at hbS
  | some a =>
    intro hbS hlab'
    by_cases hw1 : D6.weight x w i (some a) = 1
    · simp [D6.cut, hw1, D6.pin] at hbS
    refine ⟨a, rfl, hw1, b, hbS, ?_⟩
    simp [D8.zVD, hlab']

/-- The root of the tree of a side with a slot root is that root. -/
theorem tree_lab_nil (hd : 2 ≤ d) {c : D6.Label d} {u : x.V}
    (hu : D4.slotRoot x w c.1 c.2 = some u) : (D6.tree x w c).lab [] = u := by
  have ht : D6.tree x w c = D6.forward x (D6.vertex x w c.1) u := by
    simp [D6.tree, hu]
  rw [ht]
  exact (D6.original_spec x hd u).1.cut.root_lab

/-- Zero N2 comparisons: the label is not a protected pivot and not the root of any
counterpart side (`D6.comparisons`, the term `e = []`). -/
theorem comparisons_zero_facts (hd : 2 ≤ d) {i : D6.Index d x.t} {a : D6.Label d}
    {b : List (Fin (d + 1))} (h0 : D6.comparisons x w i a b = 0) :
    (D6.tree x w a).lab b ∉ D6.protect x w i ∧
      ∀ c ∈ D6.counterparts x w i a, ∀ u, D4.slotRoot x w c.1 c.2 = some u →
        (D6.tree x w a).lab b ≠ u := by
  classical
  unfold D6.comparisons at h0
  dsimp only at h0
  have h1 := Nat.eq_zero_of_add_eq_zero_left h0
  have h2 := Nat.eq_zero_of_add_eq_zero_right h0
  refine ⟨fun hp => by simp [hp] at h1, ?_⟩
  intro c hc u hu heq
  have hterm := (Finset.sum_eq_zero_iff.mp h2) c hc
  have hmem : ([] : List (Fin (d + 1))) ∈ ((insert [] (D6.tree x w c).S).filter fun e =>
      e.length ≤ b.length ∧ ((D6.tree x w a).lab b = (D6.tree x w c).lab e ∨
        x.P.GS.Adj ((D6.tree x w a).lab b) ((D6.tree x w c).lab e))) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by simp, Or.inl ?_⟩
    rw [tree_lab_nil x w hd hu]
    exact heq
  rw [Finset.card_eq_zero] at hterm
  rw [hterm] at hmem
  simp at hmem

/-- The label of an active cut is the label of its tree. -/
theorem cut_lab_tree {win : D6.Window d x.t} {a : D6.Label d}
    (hw1 : D6.weight x w (.inl win) (some a) ≠ 1) (b : List (Fin (d + 1))) :
    (D6.cut x w (.inl win) (some a)).lab b = (D6.tree x w a).lab b := by
  simp [D6.cut, hw1, SCCutsPre.N.cut_bal_aux.balCut, SCLevels.truncCut,
    SCCutsPre.N.cut_ext_aux.stopAt]

end Nodes

section Rows
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

/-- A physical row vanishes when every depth value at its index vanishes. -/
theorem rowValue_zero_of_nodes (η : Ω L₀ p x) (e : List (Part d x.t)) (I : IRec2 d)
    {q : D4.Inc d} (hr : q.1.ch = .phys) {i : D6.Index d x.t} (hi : D6.index x I q = some i)
    (hA : ∀ (I' : IRec2 d) (n : ℕ) (s : D8.Deform d), D8.atDepth L₀ p x w η I' q.1 i n s = 0) :
    rowValue L₀ p x w e (I, q) η = 0 := by
  unfold rowValue P7.averagedRow
  simp only [hi]
  rw [mul_eq_zero]
  right
  unfold P7.lawRow
  split_ifs
  · unfold P7.meanChange
    split_ifs
    · apply Finset.sum_eq_zero
      intro B _
      unfold D8.change
      simp only [hA, sub_self, mul_zero]
    · rfl
  · rfl
  · unfold D8.before
    simp only [hr]
    split_ifs
    · simp only [hA]
    · rfl
    · split
      · split_ifs
        · exact termVal_u2_zero _ (fun n => hA _ _ _) _ _ _ _ _ _
        · rfl
      · exact termVal_u2_zero _ (fun n => hA _ _ _) _ _ _ _ _ _

/-- **The site of a live physical row** is the label of an interior word of the active cut of
its index. -/
theorem site_of_live (e : List (Part d x.t)) (I : IRec2 d) {q : D4.Inc d}
    (hr : q.1.ch = .phys) {path : List x.V} (hne : path ≠ []) (hl : q.1.legs = [path.map vEnc])
    {i : D6.Index d x.t} (hi : D6.index x I q = some i)
    (hv : ∃ η, rowValue L₀ p x w e (I, q) η ≠ 0) :
    ∃ a, D6.physical x w i = some a ∧ D6.weight x w i (some a) ≠ 1 ∧
      ∃ b ∈ (D6.cut x w i (some a)).S,
        path.getLast?.getD x.P.root = (D6.cut x w i (some a)).lab b := by
  obtain ⟨η, hv⟩ := hv
  by_contra hno
  apply hv
  refine rowValue_zero_of_nodes hd Q ε h p x w η e I hr hi ?_
  intro I' n s
  unfold D8.atDepth
  simp only [hr]
  apply Finset.sum_eq_zero
  intro z hz
  split_ifs with harm
  · exfalso
    have hmain : D4.mainLeg q.1 = path.map vEnc := by simp [D4.mainLeg, hl]
    rw [hmain] at harm
    have hzv := zVD_of_arm x hne harm
    obtain ⟨a, ha, hw1, b, hb, hlab⟩ := slot_node x w hd i n _ s hz
    exact hno ⟨a, ha, hw1, b, hb, hzv.symm.trans hlab⟩
  · rfl

/-- **N2 protection of a live side demand.** For a side window the site of a live physical
row is not a protected pivot and not the root of any counterpart side of its label. -/
theorem site_protected (e : List (Part d x.t)) (I : IRec2 d) {q : D4.Inc d}
    (hr : q.1.ch = .phys) {path : List x.V} (hne : path ≠ []) (hl : q.1.legs = [path.map vEnc])
    {win : D6.Window d x.t} (hi : D6.index x I q = some (.inl win))
    (hv : ∃ η, rowValue L₀ p x w e (I, q) η ≠ 0) :
    ∃ a, D6.physical x w (.inl win) = some a ∧
      path.getLast?.getD x.P.root ∉ D6.protect x w (.inl win) ∧
      ∀ c ∈ D6.counterparts x w (.inl win) a, ∀ u, D4.slotRoot x w c.1 c.2 = some u →
        path.getLast?.getD x.P.root ≠ u := by
  obtain ⟨a, ha, hw1, b, hb, hlab⟩ := site_of_live hd Q ε h p x w e I hr hne hl hi hv
  obtain ⟨j, s⟩ := a
  obtain ⟨-, hcmp⟩ := P7.altAgy.cut_S_comparisons_zero x w hd rfl ha hw1 hb
  have hlab' : path.getLast?.getD x.P.root = (D6.tree x w (j, s)).lab b := by
    rw [hlab, cut_lab_tree x w hw1]
  obtain ⟨hp, hc⟩ := comparisons_zero_facts x w hd hcmp
  exact ⟨(j, s), ha, hlab' ▸ hp, fun c hc' u hu => hlab' ▸ hc c hc' u hu⟩

end Rows

end CritFPTAS.CA1V2J.P7K.S4
end
