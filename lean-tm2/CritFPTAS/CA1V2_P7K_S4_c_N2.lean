import CritFPTAS.CA1V2_P7K_S4_c_OtherRows

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: N2 separation of an `O` pair)

cover.md:28: "For a physical demand the partner and the multiplier omit its active spin by the same
interior protection". The N2 marks (`D6.marked`, `D6.comparisons`, CA1V2_D6.lean:211–230) stop
the side tree of each row of an `O` word at every vertex equal or adjacent to a vertex of a
counterpart tree at no greater depth, and at the pivots of the window (`D6.protect`); an active
cut has no marked interior word (agy `cut_S_comparisons_zero`). Hence:

* `live_site`: the site `y` of a live physical demand is the label of an interior word `b` of
  its active side tree with no comparisons (projection.md:176);
* `n2_lab`: `y` is the label of no word, interior or leaf, of the active cut of a counterpart,
  and no pivot of the window (`n2_protect`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo Uncov decls PreOf PairCtx)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Comparisons
variable (x : Instc d) (w : Word d x.t)

/-- Every interior word of an active side cut has zero N2 comparisons (agy
`cut_S_comparisons_zero`, CA1V2_P7_alt_agy_Geom.lean:397). -/
theorem cut_S_cmp (hd : 2 ≤ d) {i : D6.Index d x.t} {win : D6.Window d x.t}
    (hi : i = .inl win) {j : ℕ} {s : Fin d}
    (hW : D6.weight x w i (some (j, s)) ≠ 1)
    {b : List (Fin (d + 1))} (hb : b ∈ (D6.cut x w i (some (j, s))).S) :
    b ∈ (D6.tree x w (j, s)).S ∧ D6.comparisons x w i (j, s) b = 0 := by
  subst hi
  simp only [D6.cut, hW, ↓reduceIte] at hb
  have hb1 := (SCCutsPre.N.cut_bal_aux.mem_balCut_S.mp hb).1
  have hb2 := (mem_filter.mp hb1).1
  obtain ⟨hbT, hstop⟩ := SCCutsPre.N.cut_ext_aux.mem_stopAt_S.mp hb2
  refine ⟨hbT, ?_⟩
  by_cases hnil : b = []
  · subst hnil
    by_contra hpos
    have hc1 : (1 : ℝ) ≤ (D6.comparisons x w (.inl win) (j, s) [] : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hpos
    have hms : (1 : ℝ) ≤ D6.markSum x w (.inl win) (j, s) := by
      unfold D6.markSum
      have hterm : (1 : ℝ) ≤ (D6.comparisons x w (.inl win) (j, s) [] : ℝ) *
          ((d : ℝ)⁻¹) ^ (2 * ([] : List (Fin (d + 1))).length) := by
        simpa using hc1
      exact hterm.trans (Finset.single_le_sum (f := fun b => (D6.comparisons x w (.inl win) (j, s) b : ℝ) *
        ((d : ℝ)⁻¹) ^ (2 * b.length))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)) hbT)
    apply hW
    cases hu : D4.slotRoot x w j s with
    | none => simp [D6.weight, hu]
    | some u =>
      have hVpos : 0 ≤ D6.originalWeight x u :=
        (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u).le
      simp only [D6.weight, hu]
      exact min_eq_left (by linarith)
  · have hnotm := hstop b (List.prefix_refl b) hnil
    by_contra hpos
    apply hnotm
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hbT, Nat.pos_of_ne_zero hpos⟩, rfl⟩

end Comparisons

section Live
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
  (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)

/-- A physical row with no node of any layout whose arm is its main leg vanishes. -/
theorem rowValue_zero_of_nodes (η : Ω L₀ p x) (e : List (Part d x.t)) (I : IRec2 d)
    {q : D4.Inc d} (hr : q.1.ch = .phys)
    (hno : ∀ i, D6.index x I q = some i → ∀ n (s : D8.Deform d),
      ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L₀ p x) (D8.slot x w i n) s),
        D8.arm x (D8.slot x w i n) z ≠ some (D4.mainLeg q.1)) :
    rowValue L₀ p x w e (I, q) η = 0 := by
  unfold rowValue P7.averagedRow
  split
  · rfl
  · rename_i i hi
    have hA : ∀ n s, D8.atDepth L₀ p x w η I q.1 i n s = 0 := by
      intro n s
      unfold D8.atDepth
      simp only [hr]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [if_neg (hno i hi n s z hz)]
    simp only
    rw [mul_eq_zero]
    right
    unfold P7.lawRow
    split_ifs
    · unfold P7.meanChange
      split_ifs
      · refine Finset.sum_eq_zero fun B _ => ?_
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
          · exact S4.termVal_u2_zero _ (fun n => hA _ _) _ _ _ _ _ _
          · rfl
        · exact S4.termVal_u2_zero _ (fun n => hA _ _) _ _ _ _ _ _

/-- The interior words of an active side cut. -/
theorem side_word {i : D6.Index d x.t} {win : D6.Window d x.t} (hi : i = .inl win) {n : ℕ}
    {s : D8.Deform d} {z : SC.Proj.Pos (d - 1)}
    (hz : z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L₀ p x) (D8.slot x w i n) s)) :
    ∃ a, D6.physical x w i = some a ∧ D6.weight x w i (some a) ≠ 1 ∧
      ∃ b ∈ (D6.tree x w a).S, D6.comparisons x w i a b = 0 ∧
        D8.zVD (D8.slot x w i n) z = (D6.tree x w a).lab b := by
  have hzT0 : z ∈ SC.Proj.nodes (D8.T0D (D8.slot x w i n)) := by
    cases s with
    | none => exact hz
    | some sv => exact (P7.altAgy.allPos_shortAt_sub _ sv.1 (D8.T0D (D8.slot x w i n))).1 hz
  obtain ⟨n', rfl⟩ : ∃ n', d = n' + 1 := ⟨d - 1, by omega⟩
  have hDc : (D8.slot x w i n).c =
      SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n := by
    simp [D8.slot, D8.cutC]
  change z ∈ SC.Proj.nodes (CompT11.layT (D8.slot x w i n).c) at hzT0
  rw [hDc] at hzT0
  obtain ⟨b, hbS, hwb⟩ := CompT11.nodes_treeOf_t11 _ _ [] z hzT0
  have hbS' : b ∈ (D6.cut x w i (D6.physical x w i)).S := (Finset.mem_filter.mp hbS).1
  cases hph : D6.physical x w i with
  | none =>
    rw [hph] at hbS'
    simp [D6.cut, D6.pin] at hbS'
  | some a =>
    rw [hph] at hbS' hwb
    have hW : D6.weight x w i (some a) ≠ 1 := by
      intro hW
      simp [D6.cut, hW, D6.pin] at hbS'
    obtain ⟨j, s₀⟩ := a
    obtain ⟨hbT, hcmp⟩ := cut_S_cmp x w hd hi hW hbS'
    refine ⟨(j, s₀), rfl, hW, b, hbT, hcmp, ?_⟩
    have hlab : CompT11.layLab (D8.slot x w i n).c z =
        some ((D6.cut x w i (some (j, s₀))).lab b) := by
      rw [hDc, hph]
      unfold CompT11.layLab
      rw [hwb]
      rfl
    have hlc : (D6.cut x w i (some (j, s₀))).lab b = (D6.tree x w (j, s₀)).lab b := by
      subst hi
      simp [D6.cut, hW, SCCutsPre.N.cut_bal_aux.balCut, SCLevels.truncCut,
        SCCutsPre.N.cut_ext_aux.stopAt]
    simp [D8.zVD, hlab, hlc]

end Live

/-! ## N2 separation -/

section N2
variable (x : Instc d) (w : Word d x.t)

theorem comparisons_zero_iff {i : D6.Index d x.t} {a : D6.Label d} {b : List (Fin (d + 1))}
    (h : D6.comparisons x w i a b = 0) :
    (∀ c ∈ D6.counterparts x w i a, ∀ e ∈ insert [] (D6.tree x w c).S, e.length ≤ b.length →
      (D6.tree x w a).lab b ≠ (D6.tree x w c).lab e ∧
        ¬ x.P.GS.Adj ((D6.tree x w a).lab b) ((D6.tree x w c).lab e)) ∧
      (D6.tree x w a).lab b ∉ D6.protect x w i := by
  classical
  unfold D6.comparisons at h
  dsimp only at h
  have h1 := Nat.add_eq_zero_iff.mp h
  refine ⟨fun c hc e he hel => ?_, fun hp => by simp [hp] at h1⟩
  have h2 := (Finset.sum_eq_zero_iff.mp h1.1) c hc
  have h3 := Finset.card_eq_zero.mp h2
  have h4 : e ∉ (insert [] (D6.tree x w c).S).filter (fun e => e.length ≤ b.length ∧
      ((D6.tree x w a).lab b = (D6.tree x w c).lab e ∨
        x.P.GS.Adj ((D6.tree x w a).lab b) ((D6.tree x w c).lab e))) := by
    rw [h3]; exact Finset.notMem_empty _
  rw [Finset.mem_filter] at h4
  push Not at h4
  exact ⟨fun heq => h4 he hel |>.1 heq, fun hadj => (h4 he hel).2 hadj⟩

/-- **N2: a site of an active side cut labels no word of the active cut of a counterpart.** -/
theorem n2_lab (hd : 2 ≤ d) {ia ib : D6.Index d x.t} {wa wb : D6.Window d x.t}
    (hia : ia = .inl wa) (hib : ib = .inl wb) {a c : D6.Label d}
    (hc : c ∈ D6.counterparts x w ia a) (ha : a ∈ D6.counterparts x w ib c)
    {b : List (Fin (d + 1))} (hb : b ∈ (D6.tree x w a).S) (hcmp : D6.comparisons x w ia a b = 0)
    (hphys : D6.physical x w ib = some c) (hW : D6.weight x w ib (some c) ≠ 1)
    {u : x.V} (hroot : D4.slotRoot x w c.1 c.2 = some u)
    (hadj : x.P.GS.Adj (D6.vertex x w c.1) u)
    {β : List (Fin (d + 1))}
    (hβ : β ∈ (D6.cut x w ib (some c)).S ∪ (D6.cut x w ib (some c)).P) :
    (D6.cut x w ib (some c)).lab β ≠ (D6.tree x w a).lab b := by
  obtain ⟨hcA, -⟩ := comparisons_zero_iff x w hcmp
  obtain ⟨j, s⟩ := c
  obtain ⟨hcut, -⟩ := P7.altAgy.d6_cut_isCut_isBal x w hd ib hroot hadj hW
  have hlab : ∀ γ, (D6.cut x w ib (some (j, s))).lab γ = (D6.tree x w (j, s)).lab γ := by
    intro γ
    subst hib
    simp [D6.cut, hW, SCCutsPre.N.cut_bal_aux.balCut, SCLevels.truncCut,
      SCCutsPre.N.cut_ext_aux.stopAt]
  have hS : ∀ γ ∈ (D6.cut x w ib (some (j, s))).S, γ ∈ (D6.tree x w (j, s)).S ∧
      D6.comparisons x w ib (j, s) γ = 0 :=
    fun γ hγ => cut_S_cmp x w hd hib hW hγ
  -- an interior word of the counterpart cut
  have hint : ∀ γ ∈ (D6.cut x w ib (some (j, s))).S,
      (D6.tree x w (j, s)).lab γ ≠ (D6.tree x w a).lab b ∧
        ¬ x.P.GS.Adj ((D6.tree x w (j, s)).lab γ) ((D6.tree x w a).lab b) := by
    intro γ hγ
    obtain ⟨hγT, hγc⟩ := hS γ hγ
    obtain ⟨hbA, -⟩ := comparisons_zero_iff x w hγc
    rcases le_total γ.length b.length with hle | hle
    · obtain ⟨h1, h2⟩ := hcA (j, s) hc γ (Finset.mem_insert_of_mem hγT) hle
      exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
    · exact hbA a ha b (Finset.mem_insert_of_mem hb) hle
  rcases Finset.mem_union.mp hβ with hβS | hβP
  · rw [hlab]
    exact (hint β hβS).1
  · have hne : β ≠ [] := fun h0 => Finset.disjoint_left.mp hcut.disj hcut.root_mem (h0 ▸ hβP)
    have hπ := hcut.par_mem β (Finset.mem_union_right _ hβP) hne
    have hadjπ := hcut.adj β (Finset.mem_union_right _ hβP) hne
    rw [hlab, hlab] at hadjπ
    rw [hlab]
    intro heq
    rw [heq] at hadjπ
    exact (hint β.dropLast hπ).2 hadjπ

/-- **N2: a site of an active side cut is no pivot of the window.** -/
theorem n2_protect {ia : D6.Index d x.t} {a : D6.Label d} {b : List (Fin (d + 1))}
    (hcmp : D6.comparisons x w ia a b = 0) {k : ℕ} (hk1 : ia.st - 1 ≤ k)
    (hk2 : k ≤ ia.st + ia.len) (hkt : k ≤ x.t) : (D6.tree x w a).lab b ≠ D6.vertex x w k := by
  obtain ⟨-, hp⟩ := comparisons_zero_iff x w hcmp
  intro heq
  apply hp
  rw [heq]
  unfold D6.protect
  exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hkt⟩, rfl⟩

/-- **N2: a site of an active side cut is no slot root of a counterpart.** -/
theorem n2_root {ia : D6.Index d x.t} {a c : D6.Label d} {b : List (Fin (d + 1))}
    (hcmp : D6.comparisons x w ia a b = 0) (hc : c ∈ D6.counterparts x w ia a)
    {u : x.V} (hroot : D4.slotRoot x w c.1 c.2 = some u) (hd : 2 ≤ d)
    (hadj : x.P.GS.Adj (D6.vertex x w c.1) u) : (D6.tree x w a).lab b ≠ u := by
  obtain ⟨hcA, -⟩ := comparisons_zero_iff x w hcmp
  have hroot_lab : (D6.tree x w c).lab [] = u := by
    have hfc := P7.altAgy.forward_isCut x hd hadj
    have ht : D6.tree x w c = D6.forward x (D6.vertex x w c.1) u := by
      simp [D6.tree, hroot]
    rw [ht]
    exact hfc.root_lab
  have := (hcA c hc [] (Finset.mem_insert_self _ _) (by simp)).1
  rwa [hroot_lab] at this

end N2

end CritFPTAS.CA1V2J.P7K.S4c
end
