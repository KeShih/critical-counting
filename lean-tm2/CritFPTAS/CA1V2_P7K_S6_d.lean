import CritFPTAS.CA1V2_P7K_S6_c

/-!
# CA-1 v2, P7K, Step 6, piece 6d. (B22) faces collapse (`CollapseB22`)

A directional short label row has as variants its (B22) faces and their term menus
(`variants_b22`). The variants keep the label's index and multiplier; the matrix wiring does not
enter `P7.lawRow` (`lawRow_wire`, by definition). With the forbidden windows tested at all marks
of the placement, the menu value is `P7.recombine_alternatives` (P7_Rows.lean:552): `K(g)` at the
first mark (`collapse_b22_row`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section B22
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The matrix wiring of a row is not read by its trial-averaged summand. -/
theorem lawRow_wire (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t) (q : D4.Inc d)
    (o : OutK) (c : Option ℕ) (D : D8.Labels x) (v : ℂ) :
    P7.lawRow L p x w η I i (q.1, {q.2 with out := o, rcv := c}) D v =
      P7.lawRow L p x w η I i q D v := rfl

theorem short_not_stop {r : RowD} (hs : D4.short r = true) : r.ch ≠ .stop := by
  intro h
  simp [D4.short, h] at hs

theorem variants_b22 (I : IRec2 d) (q : D4.Inc d) {s : Fin d} (hs : slotFin q.1 = some s)
    (hb : b22Row q) :
    variants L x w I q = ((D4.alternatives x.t true q.1).flatMap (D4.terms L x w s true 0)).map
      fun v => wireLike q (D4.annotate q.2.wd none v) := by
  have hn : q.2.nm = none := Option.isNone_iff_eq_none.mp hb.1
  unfold variants
  rw [hs]
  dsimp only
  rw [if_neg (short_not_stop hb.2), hn]
  rfl

/-- **One row of 6d.** -/
theorem collapse_b22_row (hd : 2 ≤ d) (η : Ω L p x) (e : List (Part d x.t)) (a : P7.Entry d)
    (hl : LabelRow a.2) (hb : b22Row a.2) :
    menuVal L p x w η e a = collapsedVal L p x w η e a := by
  obtain ⟨ht, halt, -, -, -, -⟩ := hl
  have hn : a.2.2.nm = none := Option.isNone_iff_eq_none.mp hb.1
  unfold collapsedVal
  cases hi : D6.index x a.1 a.2 with
  | none =>
    dsimp only
    unfold menuVal
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    unfold variants at hv
    cases hs : slotFin a.2.1 with
    | none => rw [hs] at hv; simp at hv
    | some s =>
      rw [hs] at hv
      dsimp only at hv
      obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hv
      have hform : t.slot = a.2.1.slot ∧ t.pos = a.2.1.pos := by
        split at ht'
        · obtain ⟨c, n, j, rfl⟩ := terms_form L x w _ _ _ _ t ht'
          exact ⟨rfl, rfl⟩
        · obtain ⟨al, hal, ht'⟩ := List.mem_flatMap.mp ht'
          obtain ⟨c, n, j, rfl⟩ := terms_form L x w _ _ _ _ t ht'
          obtain ⟨z, rfl⟩ := alternatives_form _ _ _ al hal
          exact ⟨rfl, rfl⟩
      split_ifs
      · unfold P7.averagedRow
        rw [index_variant x a.1 a.2 t hform.1 hform.2, hi]
      · rfl
  | some i =>
    dsimp only
    split
    · rename_i hrec
      obtain ⟨s, hs, hphys⟩ := hrec
      unfold menuVal
      rw [variants_b22 L x w a.1 a.2 hs hb, List.map_map]
      simp only [Function.comp_def]
      set M := P7.Stretch.allMarks (permanents x.P w) e
      set D := P7.deliveries x w e
      have hterm : ∀ t ∈ (D4.alternatives x.t true a.2.1).flatMap (D4.terms L x w s true 0),
          (if Disjoint M (wireLike a.2 (D4.annotate a.2.2.wd none t)).1.forbWin then
            P7.averagedRow L p x w η (a.1, wireLike a.2 (D4.annotate a.2.2.wd none t)) D else 0) =
          D8.multiplier x w a.2 *
            (if Disjoint M t.forbWin then
              P7.lawRow L p x w η a.1 i (D4.annotate a.2.2.wd none t) D 1 else 0) := by
        intro t htm
        obtain ⟨al, hal, htm'⟩ := List.mem_flatMap.mp htm
        obtain ⟨c, n, j, hteq⟩ := terms_form L x w _ _ _ _ t htm'
        obtain ⟨z, hz⟩ := alternatives_form _ _ _ al hal
        have hsl : t.slot = a.2.1.slot := by rw [hteq, hz]
        have hpo : t.pos = a.2.1.pos := by rw [hteq, hz]
        have htg : t.tgt = a.2.1.tgt := by rw [hteq, hz]
        have hwin : (wireLike a.2 (D4.annotate a.2.2.wd none t)).1.forbWin = t.forbWin := rfl
        rw [hwin]
        split_ifs
        · unfold P7.averagedRow
          dsimp only
          have hidx := index_variant x a.1 a.2 t hsl hpo
          rw [hn] at hidx
          rw [hidx, hi]
          dsimp only
          have hmul := multiplier_variant x w a.2 t hsl hpo
          rw [hn] at hmul
          rw [hmul]
          congr 1
        · rw [mul_zero]
      rw [List.map_congr_left hterm, List.sum_map_mul_left]
      congr 1
      exact P7.recombine_alternatives L p x w η a.1 i hd s a.2.2.wd a.2.1 ht halt hb.2 hphys
        (isRight_of_none x hi hn) M D 1
    · rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- **Piece 6d.** -/
theorem collapseB22_proof : CollapseB22 hd Q ε h p x := by
  intro _ w _ r _ bs _ e he a ha hb η
  exact collapse_b22_row _ p x w hd η e a (preL_label _ p x w he a ha) hb

end B22

end CritFPTAS.CA1V2J.P7K.S6
end
