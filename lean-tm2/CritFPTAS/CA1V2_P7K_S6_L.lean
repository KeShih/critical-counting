import CritFPTAS.CA1V2_P7K_S6_a

/-!
# CA-1 v2, P7K, Step 6. Rows of the label-level pre-placements

Every row of a label-level pre-placement (`preL`) is a label: static term, no (B22) face,
no trajectory count, and a stopped link carries no tie name (`preL_label`). Used by the
pieces 6c, 6d and 6e.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open AH.N.RD8S (slotL)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- A label row: the summand data are at their static defaults. -/
def LabelRow (q : D4.Inc d) : Prop :=
  q.1.term = .static ∧ q.1.alt = none ∧ q.1.traj = 0 ∧ q.1.rho = 0 ∧ q.1.qry = 0 ∧
    (q.1.ch = .stop → q.2.nm = none)

section Labels
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem labelsAt_label (i : ℕ) (s : Fin d) :
    ∀ lab ∈ labelsAt x w i s, lab.term = .static ∧ lab.alt = none ∧ lab.traj = 0 ∧
      lab.rho = 0 ∧ lab.qry = 0 ∧ lab.ch ≠ .stop := by
  intro lab hlab
  rcases List.mem_cons.mp hlab with rfl | hlab
  · exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [D4.vacant]⟩
  unfold D4.outputs at hlab
  obtain ⟨path, _, hr⟩ := List.mem_flatMap.mp hlab
  simp only [List.mem_cons, List.mem_flatMap, List.mem_filterMap] at hr
  rcases hr with rfl | ⟨q, _, rfl | ⟨⟨e, test⟩, _, he⟩⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [D4.vacant]⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [D4.vacant]⟩
  · split at he
    · simp at he
    · cases he; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [D4.vacant]⟩

theorem atSlotL_label (wd i : ℕ) (name : Option (TieName d)) (s : Fin d) :
    ∀ q ∈ atSlotL x w wd i name s, LabelRow q := by
  intro q hq
  obtain ⟨lab, hlab, rfl⟩ := List.mem_map.mp hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := labelsAt_label x w i s lab hlab
  exact ⟨h1, h2, h3, h4, h5, fun h => absurd h h6⟩

theorem sideMenuL_label (h : Replay d x.t) (u : WWord d) (role : Role) (a : Side d) :
    ∀ q ∈ sideMenuL x w h u role a, LabelRow q := by
  intro q hq
  unfold sideMenuL at hq
  split at hq
  · obtain ⟨l, _, hq⟩ := List.mem_flatMap.mp hq
    exact atSlotL_label x w _ _ _ _ q hq
  · simp at hq

theorem terminalRowsL_label (h : Replay d x.t) (s : Fin d) :
    ∀ back ∈ terminalRowsL x w h s, ∀ q ∈ back, LabelRow q := by
  intro back hb q hq
  cases ht : D4.terminal h with
  | ob lo hi att =>
    simp only [terminalRowsL, ht, List.mem_singleton] at hb
    subst hb
    simp at hq
  | wd u =>
    cases hu : u.st with
    | CD i =>
      simp only [terminalRowsL, ht, hu, List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [List.mem_singleton.mp hq]
      exact atSlotL_label x w _ _ _ _ r hr
    | CP a =>
      simp only [terminalRowsL, ht, hu, List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [List.mem_singleton.mp hq]
      exact sideMenuL_label x w _ _ _ _ r hr
    | CO a b =>
      simp only [terminalRowsL, ht, hu] at hb
      obtain ⟨r, hr, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨y, hy, hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · cases hb
        rcases List.mem_cons.mp hq with rfl | hq
        · exact sideMenuL_label x w _ _ _ _ _ hr
        · rw [List.mem_singleton.mp hq]
          exact sideMenuL_label x w _ _ _ _ _ hy
      · simp at hb
    | _ => simp [terminalRowsL, ht, hu] at hb

theorem stoppedL_label (ij : D4.Span) : ∀ q ∈ stoppedL x w ij, LabelRow q := by
  intro q hq
  unfold stoppedL at hq
  split at hq
  · rw [List.mem_singleton.mp hq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · simp at hq

theorem framesL_label {h : Replay d x.t} {F : D4.Frame d x.t} (hF : F ∈ framesL p x w h) :
    ∀ q ∈ D4.rows F.recd, LabelRow q := by
  unfold framesL at hF
  obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hF
  intro q hq
  rw [rows_project] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have hf := forall₂_of_product (f := id)
      (xs := stopMenusL x w (D4.skeleton p.R h s)) (by rw [List.map_id]; exact hfront)
    obtain ⟨menu, hmenu, hqm⟩ := forall₂_mem_right hf hq
    obtain ⟨ij, _, rfl⟩ := List.mem_map.mp hmenu
    exact stoppedL_label x w ij q hqm
  · exact terminalRowsL_label x w h s back hback q hq

/-- The exact matrix match (CA1V2_D4.lean:575). -/
theorem matchInput_form {q y q' : D4.Inc d} (h : D4.matchInput q y = some q') :
    q' = ({q.1 with tgt := some y.2.wd}, {q.2 with out := OutK.mat, rcv := some y.2.rid}) := by
  unfold D4.matchInput at h
  cases hq : q.1.matIO with
  | none => simp [hq] at h
  | some qe =>
    obtain ⟨o, e⟩ := qe
    cases hy : y.1.matIO with
    | none => simp [hq, hy] at h
    | some ya =>
      obtain ⟨a, o'⟩ := ya
      rw [hq, hy] at h
      by_cases hg : q.2.wd ≠ y.2.wd ∧ e = a
      · obtain ⟨hw, rfl⟩ := hg
        simp [guard, hw] at h
        first | exact h.symm | exact h
      · simp [guard, hg] at h

theorem wirePre_label {rs : List (D4.Inc d)} {F F' : D4.Frame d x.t} (hF : F' ∈ wirePre x rs F)
    (hl : ∀ q ∈ D4.rows F.recd, LabelRow q) : ∀ q ∈ D4.rows F'.recd, LabelRow q := by
  obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hF
  intro q hq
  rw [rows_project] at hq
  obtain ⟨q0, hq0, hq⟩ := forall₂_mem_right (forall₂_of_product hqs) hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hl q0 hq0
  unfold arrowsPre at hq
  split at hq
  · obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hq
    rw [matchInput_form hy]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [List.mem_singleton.mp hq]
    exact ⟨h1, h2, h3, h4, h5, h6⟩

open Classical in
/-- **Rows of label-level pre-placements are labels.** -/
theorem preL_label {hs : List (Replay d x.t)} {e : List (Part d x.t)}
    (he : e ∈ preL L p x w hs) : ∀ a ∈ P7.ordered x e, LabelRow a.2 := by
  have hd := (List.mem_filter.mp (List.mem_filter.mp (List.mem_dedup.mp he)).1).1
  unfold decorateL at hd
  obtain ⟨fs, hfs, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨wired, hwired, hd⟩ := List.mem_filterMap.mp hd
  dsimp only at hd
  split at hd
  · cases hd
    intro a ha
    obtain ⟨I, hI, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨F', hF', rfl⟩ := List.mem_map.mp hI
    rw [rows_emit] at hq
    obtain ⟨F, hF, hw⟩ := forall₂_mem_right (forall₂_of_product hwired) hF'
    obtain ⟨h, _, hfr⟩ := forall₂_mem_right (forall₂_of_product hfs) hF
    exact wirePre_label x hw (framesL_label p x w hfr) q hq
  · contradiction

end Labels

end CritFPTAS.CA1V2J.P7K.S6
end
