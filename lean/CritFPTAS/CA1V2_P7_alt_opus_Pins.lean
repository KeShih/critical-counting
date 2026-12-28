import CritFPTAS.CA1V2_P7_Ordinary

/-!
# P7 (alternate, Opus). Exterior pins under Revision 3

Revision 3 (CA1V2-design.md, "Revision 3") widens `D5.window` to
`max (l+1) radius` and `max (h+1) radius`. A common window then fixes both
exterior pins of an ordinary request, so `P7.BoundaryMass` is vacuous.
The three lemmas below are copied from the rev3 check file
`scratch/ca1v2-rev3/check/WindowBug3.lean` (section `Fix`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altOpus
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (x : Instc d)

/-- Walk agreement at one step beyond each extent (WindowBug3.lean:1043). -/
structure NearbyFixed (a b : Request x) : Prop where
  left : ∀ k ≤ max ((D5.extents a.recd.base a.inc.1).1 + 1) (P7.reach L x a),
    k ≤ a.inc.1.pos →
    k ≤ b.inc.1.pos ∧ D6.vertex x a.path (a.inc.1.pos - k) =
      D6.vertex x b.path (b.inc.1.pos - k)
  right : ∀ k ≤ max ((D5.extents a.recd.base a.inc.1).2 + 1) (P7.reach L x a),
    a.inc.1.pos + k ≤ x.t →
    b.inc.1.pos + k ≤ x.t ∧ D6.vertex x a.path (a.inc.1.pos + k) =
      D6.vertex x b.path (b.inc.1.pos + k)

theorem pins_of_nearbyFixed {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (hchA : a.inc.1.ch ≠ .stop) (hchB : b.inc.1.ch ≠ .stop)
    (hp : P7.Position x a b) (h : NearbyFixed L x a b) (h' : NearbyFixed L x b a) :
    P7.Pins x a b := by
  obtain ⟨hl, hr, ht, hl', hr', ht', hd, hf, _⟩ := hp
  dsimp only [P7.lo, P7.lastPos, P7.pivot] at hl hr ht hl' hr' ht' hd hf
  constructor
  · let k := a.inc.1.pos - a.recd.base.term.s + 1
    have hkA : k ≤ max ((D5.extents a.recd.base a.inc.1).1 + 1) (P7.reach L x a) := by
      unfold k D5.extents
      rw [if_neg hchA]
      exact le_max_left _ _
    have hkB : k ≤ max ((D5.extents b.recd.base b.inc.1).1 + 1) (P7.reach L x b) := by
      unfold k D5.extents
      rw [if_neg hchB, hd]
      exact le_max_left _ _
    unfold D6.previous P7.lo
    by_cases hz : a.recd.base.term.s = 0
    · have hz' : b.recd.base.term.s = 0 := by
        by_contra hh
        have hkb : k ≤ b.inc.1.pos := by omega
        have hka := (h'.left k hkB hkb).1
        omega
      rw [if_pos hz, if_pos hz']
    · have hka : k ≤ a.inc.1.pos := by omega
      obtain ⟨hkb, heq⟩ := h.left k hkA hka
      have hz' : b.recd.base.term.s ≠ 0 := by omega
      rw [if_neg hz, if_neg hz']
      have ha_eq : a.inc.1.pos - k = a.recd.base.term.s - 1 := by omega
      have hb_eq : b.inc.1.pos - k = b.recd.base.term.s - 1 := by omega
      rw [ha_eq, hb_eq] at heq
      exact congrArg some heq
  · let k := a.recd.base.term.e - a.inc.1.pos + 1
    have hkA : k ≤ max ((D5.extents a.recd.base a.inc.1).2 + 1) (P7.reach L x a) := by
      unfold k D5.extents
      rw [if_neg hchA]
      exact le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_left _ _)
    have hkB : k ≤ max ((D5.extents b.recd.base b.inc.1).2 + 1) (P7.reach L x b) := by
      unfold k D5.extents
      rw [if_neg hchB, hf]
      exact le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_left _ _)
    unfold P7.lastPos
    by_cases he : a.recd.base.term.e + 1 ≤ x.t
    · have hka : a.inc.1.pos + k ≤ x.t := by omega
      obtain ⟨hkb, heq⟩ := h.right k hkA hka
      have hbe : b.recd.base.term.e + 1 ≤ x.t := by omega
      have ha_eq : a.inc.1.pos + k = a.recd.base.term.e + 1 := by omega
      have hb_eq : b.inc.1.pos + k = b.recd.base.term.e + 1 := by omega
      rw [ha_eq, hb_eq] at heq
      have htr (w : Word d x.t) (hw' : (x.P.bareRun w).isSome) (j : ℕ) (hj : j ≤ x.t) :
          trace x w j = some (D6.vertex x w j) := by
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
          (SCStatic.Tr.bareRun_wpre_isSome x.P w hw' j hj)
        change x.P.bareRun (SCB25.wordPref w j hj) = some bs at hbs
        simp only [trace, D6.vertex, SCB25.bareVtx, dif_pos hj, hbs, Option.map_some]
      rw [htr a.path hw _ he, htr b.path hv _ hbe, heq]
    · have hbe : ¬ b.recd.base.term.e + 1 ≤ x.t := by
        intro hb'
        have hkb : b.inc.1.pos + k ≤ x.t := by omega
        have hka := (h'.right k hkB hkb).1
        omega
      simp only [trace, dif_neg he, dif_neg hbe]

open private recover_seg backward forward from CritFPTAS.CA1V2_P7_Window

/-- The project's `D5.window` is the Revision 3 window (WindowBug3.lean:1124). -/
theorem window_rev3 (w : Word d x.t) (I : IRec d) (r : RowD) :
    D5.window L x w I r =
      (let v := SCB25.bareVtx x.P w
       let (l, h) := D5.extents I r
       let radius := 2 * (1 + r.rho) + L.block.Bbuf + 2
       let a := r.pos - max (l + 1) radius
       let b := min x.t (r.pos + max (h + 1) radius)
       [a == 0, b == x.t] ++ D5.walk x (SCShort.bbSeg v r.pos a) ++
         D5.walk x (SCShort.bbSeg v r.pos b)) := rfl

theorem sameWindow_symm {a b : Request x} (hs : P7.SameWindow L x a b) :
    P7.SameWindow L x b a :=
  ⟨hs.vertex.symm, hs.head.symm, hs.raw.symm, hs.init.symm, hs.own.symm, hs.alt.symm⟩

theorem nearbyFixed_of_sameWindow {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (ha : a.inc.1.pos ≤ x.t) (hb : b.inc.1.pos ≤ x.t)
    (hs : P7.SameWindow L x a b) : NearbyFixed L x a b := by
  have he := hs.raw
  simp only [D5.window,List.cons_append,List.nil_append,List.cons.injEq] at he
  obtain ⟨hleft,hright⟩ := P7.read_vector he.2.2
  have hL : SCShort.bbSeg (D6.vertex x a.path) a.inc.1.pos
      (a.inc.1.pos - max ((D5.extents a.recd.base a.inc.1).1 + 1) (P7.reach L x a)) =
      SCShort.bbSeg (D6.vertex x b.path) b.inc.1.pos
      (b.inc.1.pos - max ((D5.extents b.recd.base b.inc.1).1 + 1) (P7.reach L x b)) :=
    recover_seg x a.path b.path hw hv ha (by omega) hb (by omega) hs.vertex
      (congrArg D5.vector hleft)
  have hR : SCShort.bbSeg (D6.vertex x a.path) a.inc.1.pos
      (min x.t (a.inc.1.pos + max ((D5.extents a.recd.base a.inc.1).2 + 1) (P7.reach L x a))) =
      SCShort.bbSeg (D6.vertex x b.path) b.inc.1.pos
      (min x.t (b.inc.1.pos + max ((D5.extents b.recd.base b.inc.1).2 + 1) (P7.reach L x b))) :=
    recover_seg x a.path b.path hw hv ha (min_le_left ..) hb (min_le_left ..) hs.vertex hright
  rw [backward,backward] at hL
  rw [forward x _ _ _ ha,forward x _ _ _ hb] at hR
  have hL' := congrArg List.length hL
  have hR' := congrArg List.length hR
  simp only [List.length_map,List.length_range,Nat.succ.injEq] at hL' hR'
  rw [← hL'] at hL
  rw [← hR'] at hR
  constructor
  · intro k hk hka
    exact ⟨by omega, List.map_inj_left.mp hL k (List.mem_range.mpr (by omega))⟩
  · intro k hk hka
    exact ⟨by omega, List.map_inj_left.mp hR k (List.mem_range.mpr (by omega))⟩

/-- **Revision 3.** A common window and the synchronized position give both
exterior pins, with no `CoveredPins` hypothesis (WindowBug3.lean:1165). -/
theorem pins_of_sameWindow {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (hchA : a.inc.1.ch ≠ .stop) (hchB : b.inc.1.ch ≠ .stop)
    (hs : P7.SameWindow L x a b) (hp : P7.Position x a b) : P7.Pins x a b := by
  have ha : a.inc.1.pos ≤ x.t := hp.rightA.trans hp.endA
  have hb : b.inc.1.pos ≤ x.t := hp.rightB.trans hp.endB
  exact pins_of_nearbyFixed L x hw hv hchA hchB hp
    (nearbyFixed_of_sameWindow L x hw hv ha hb hs)
    (nearbyFixed_of_sameWindow L x hv hw hb ha (sameWindow_symm L x hs))

/-- `P7.BoundaryMass` holds at every plan: its premise `¬ Pins` contradicts
`pins_of_sameWindow` (named reads are never stops, `P7.named_read`). -/
theorem boundaryMass (p : Par) : P7.BoundaryMass L p x := by
  intro a ha hw _ _ hn b hb hv _ hn' hs _ _ pos _ hex
  exact absurd (pins_of_sameWindow L x ((SC.KID.bare_path_simple x.P a.path).1 hw) hv
    (P7.named_read L x p ha hn).1 (P7.named_read L x p hb hn').1 hs pos) hex

end CritFPTAS.CA1V2J.P7.altOpus
end
