import CritFPTAS.CA1V2_P7K_S6_L

/-!
# CA-1 v2, P7K, Step 6, piece 6c. Term menus collapse (`CollapseTerms`)

A label row without (B22) faces has the term menu `D4.terms` of its label as its variants
(`variants_terms`); every variant has the label's index and multiplier and no forbidden window,
so the menu value is `P7.recombine_terms` (P7_Rows.lean:417), the probe at the actual cap of
the change row (`collapse_terms_row`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Variants
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The term direction and gap of a label's menu. -/
def menuDir (q : D4.Inc d) : Bool := if q.1.ch = .stop then true else q.2.nm.isNone

def menuGap (I : IRec2 d) (q : D4.Inc d) : ℕ := if q.1.ch = .stop then D5.stopGap I.base q.1.pos else 0

theorem alternatives_single (q : D4.Inc d) (hnb : ¬ b22Row q) :
    D4.alternatives x.t q.2.nm.isNone q.1 = [q.1] := by
  unfold D4.alternatives
  have h : (q.2.nm.isNone && D4.short q.1) = false := by
    cases h1 : q.2.nm.isNone <;> cases h2 : D4.short q.1 <;> simp_all [b22Row]
  rw [h]
  rfl

theorem variants_terms (I : IRec2 d) (q : D4.Inc d) {s : Fin d} (hs : slotFin q.1 = some s)
    (hnb : ¬ b22Row q) :
    variants L x w I q = (D4.terms L x w s (menuDir q) (menuGap I q) q.1).map
      fun v => wireLike q (D4.annotate q.2.wd q.2.nm v) := by
  unfold variants menuDir menuGap
  rw [hs]
  dsimp only
  by_cases hst : q.1.ch = .stop
  · simp only [hst, if_true]
  · simp only [hst, if_false, alternatives_single x q hnb, List.flatMap_singleton]

theorem index_variant (I : IRec2 d) (q : D4.Inc d) (v : RowD) (hs : v.slot = q.1.slot)
    (hp : v.pos = q.1.pos) :
    D6.index x I (wireLike q (D4.annotate q.2.wd q.2.nm v)) = D6.index x I q := by
  simp only [D6.index, wireLike, D4.annotate, hs, hp]

theorem multiplier_variant (q : D4.Inc d) (v : RowD) (hs : v.slot = q.1.slot)
    (hp : v.pos = q.1.pos) :
    D8.multiplier x w (wireLike q (D4.annotate q.2.wd q.2.nm v)) = D8.multiplier x w q := by
  unfold D8.multiplier D8.successor
  change (if ((D4.annotate q.2.wd q.2.nm v).2.nm.isNone &&
      decide ((slotChron w v.pos).map Fin.val = v.slot)) = true then _ else _) = _
  rw [hs, hp]
  rfl

theorem isRight_of_none {I : IRec2 d} {q : D4.Inc d} {i : D6.Index d x.t}
    (hi : D6.index x I q = some i) (hn : q.2.nm = none) : i.isRight = true := by
  unfold D6.index at hi
  rw [hn] at hi
  cases hk : q.1.slot with
  | none => simp [hk] at hi
  | some k =>
    cases h1 : D6.atFin (x.t + 1) q.1.pos with
    | none => simp [hk, h1] at hi
    | some a =>
      cases h2 : D6.atFin d k with
      | none => simp [hk, h1, h2] at hi
      | some b =>
        simp [hk, h1, h2] at hi
        rw [← hi]
        rfl

end Variants

section Collapse
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- **One row of 6c.** -/
theorem collapse_terms_row (hd : 2 ≤ d) (η : Ω L p x) (e : List (Part d x.t)) (a : P7.Entry d)
    (hl : LabelRow a.2) (hnb : ¬ b22Row a.2) :
    menuVal L p x w η e a = collapsedVal L p x w η e a := by
  obtain ⟨ht, halt, -, -, -, hstop⟩ := hl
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
    split_ifs with hrec
    · obtain ⟨s, hs, hphys⟩ := hrec
      unfold menuVal
      rw [variants_terms L x w a.1 a.2 hs hnb, List.map_map]
      simp only [Function.comp_def]
      let qf : RowD → D4.Inc d := fun r =>
        (r, {(D4.annotate a.2.2.wd a.2.2.nm r).2 with out := a.2.2.out, rcv := a.2.2.rcv})
      have hterm : ∀ t ∈ D4.terms L x w s (menuDir a.2) (menuGap a.1 a.2) a.2.1,
          (fun v => if Disjoint (P7.Stretch.allMarks (permanents x.P w) e) v.1.forbWin then
            P7.averagedRow L p x w η (a.1, v) (P7.deliveries x w e) else 0)
            (wireLike a.2 (D4.annotate a.2.2.wd a.2.2.nm t)) =
          D8.multiplier x w a.2 * P7.lawRow L p x w η a.1 i (qf t) (P7.deliveries x w e) 1 := by
        intro t htm
        obtain ⟨c, n, j, rfl⟩ := terms_form L x w _ _ _ _ t htm
        have hw : wireLike a.2 (D4.annotate a.2.2.wd a.2.2.nm
            {a.2.1 with traj := legsEdgeCount a.2.1, term := c, rho := n, qry := j}) =
            qf {a.2.1 with traj := legsEdgeCount a.2.1, term := c, rho := n, qry := j} := rfl
        have hwin : Disjoint (P7.Stretch.allMarks (permanents x.P w) e)
            (wireLike a.2 (D4.annotate a.2.2.wd a.2.2.nm
              {a.2.1 with traj := legsEdgeCount a.2.1, term := c, rho := n, qry := j})).1.forbWin := by
          simp [wireLike, D4.annotate, RowD.forbWin, halt]
        simp only
        rw [if_pos hwin]
        unfold P7.averagedRow
        dsimp only
        rw [index_variant x a.1 a.2
          {a.2.1 with traj := legsEdgeCount a.2.1, term := c, rho := n, qry := j} rfl rfl, hi]
        dsimp only
        rw [multiplier_variant x w a.2
          {a.2.1 with traj := legsEdgeCount a.2.1, term := c, rho := n, qry := j} rfl rfl, hw]
      rw [List.map_congr_left hterm, List.sum_map_mul_left]
      congr 1
      have hj : menuDir a.2 = true → i.isRight = true := by
        intro hdir
        unfold menuDir at hdir
        by_cases hst : a.2.1.ch = .stop
        · exact isRight_of_none x hi (hstop hst)
        · rw [if_neg hst] at hdir
          exact isRight_of_none x hi (Option.isNone_iff_eq_none.mp hdir)
      have hg : a.2.1.ch = .stop → menuGap a.1 a.2 = D5.stopGap a.1.base a.2.1.pos := by
        intro hst
        unfold menuGap
        rw [if_pos hst]
      exact P7.recombine_terms L p x w η a.1 i hd s (menuDir a.2) (menuGap a.1 a.2) a.2.1 ht
        hphys hj hg qf (fun _ => rfl) (fun _ => P7.deliveries x w e) 1
    · rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

/-- **Piece 6c.** -/
theorem collapseTerms_proof : CollapseTerms hd Q ε h p x := by
  intro _ w _ r _ bs _ e he a ha hnb η
  exact collapse_terms_row _ p x w hd η e a (preL_label _ p x w he a ha) hnb

end Collapse

end CritFPTAS.CA1V2J.P7K.S6
end
