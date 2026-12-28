import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Ordinary

/-!
# CA-1 v2, P7 (altAgy). Unconditional `BoundaryMass` under Revision 3

Under Revision 3 (`CA1V2_D5.window` uses `max (l + 1) radius` and `max (h + 1) radius`),
`P7.SameWindow` recovers both recorded walk segments one step past the left and right extents.
Hence any two ordinary reads sharing a window and synchronized `Position` automatically satisfy
`P7.Pins`, discharging `P7.BoundaryCounts` and `P7.BoundaryMass` unconditionally.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 P7
open private recover_seg backward forward success_trace from CritFPTAS.CA1V2_P7_Window

section BoundaryRev3

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- Extended walk synchronization matching Revision 3's `D5.window` (`l + 1`, `h + 1`). -/
structure NearbyExt (a b : Request x) : Prop where
  left : ∀ k ≤ max ((D5.extents a.recd.base a.inc.1).1 + 1) (P7.reach L x a),
    k ≤ a.inc.1.pos →
    k ≤ b.inc.1.pos ∧ D6.vertex x a.path (a.inc.1.pos - k) =
      D6.vertex x b.path (b.inc.1.pos - k)
  right : ∀ k ≤ max ((D5.extents a.recd.base a.inc.1).2 + 1) (P7.reach L x a),
    a.inc.1.pos + k ≤ x.t →
    b.inc.1.pos + k ≤ x.t ∧ D6.vertex x a.path (a.inc.1.pos + k) =
      D6.vertex x b.path (b.inc.1.pos + k)

private theorem sameWindow_symm {a b : Request x} (hs : SameWindow L x a b) :
    SameWindow L x b a :=
  ⟨hs.vertex.symm, hs.head.symm, hs.raw.symm, hs.init.symm, hs.own.symm, hs.alt.symm⟩

private theorem nearbyExt_of_sameWindow {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (ha : a.inc.1.pos ≤ x.t) (hb : b.inc.1.pos ≤ x.t)
    (hs : SameWindow L x a b) : NearbyExt L x a b := by
  have he := hs.raw
  simp only [D5.window, List.cons_append, List.nil_append, List.cons.injEq] at he
  obtain ⟨hleft, hright⟩ := read_vector he.2.2
  have hL : SCShort.bbSeg (D6.vertex x a.path) a.inc.1.pos
      (a.inc.1.pos - max ((D5.extents a.recd.base a.inc.1).1 + 1) (reach L x a)) =
      SCShort.bbSeg (D6.vertex x b.path) b.inc.1.pos
      (b.inc.1.pos - max ((D5.extents b.recd.base b.inc.1).1 + 1) (reach L x b)) :=
    recover_seg x a.path b.path hw hv ha (by omega) hb (by omega) hs.vertex
      (congrArg D5.vector hleft)
  have hR : SCShort.bbSeg (D6.vertex x a.path) a.inc.1.pos
      (min x.t (a.inc.1.pos + max ((D5.extents a.recd.base a.inc.1).2 + 1) (reach L x a))) =
      SCShort.bbSeg (D6.vertex x b.path) b.inc.1.pos
      (min x.t (b.inc.1.pos + max ((D5.extents b.recd.base b.inc.1).2 + 1) (reach L x b))) :=
    recover_seg x a.path b.path hw hv ha (min_le_left ..) hb (min_le_left ..) hs.vertex hright
  rw [backward, backward] at hL
  rw [forward x _ _ _ ha, forward x _ _ _ hb] at hR
  have hL' := congrArg List.length hL
  have hR' := congrArg List.length hR
  simp only [List.length_map, List.length_range, Nat.succ.injEq] at hL' hR'
  rw [← hL'] at hL
  rw [← hR'] at hR
  constructor
  · intro k hk hka
    exact ⟨by omega, List.map_inj_left.mp hL k (List.mem_range.mpr (by omega))⟩
  · intro k hk hka
    exact ⟨by omega, List.map_inj_left.mp hR k (List.mem_range.mpr (by omega))⟩

private theorem pins_of_nearbyExt {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (hchA : a.inc.1.ch ≠ .stop) (hchB : b.inc.1.ch ≠ .stop)
    (hp : Position x a b) (h : NearbyExt L x a b) (h' : NearbyExt L x b a) :
    Pins x a b := by
  obtain ⟨hl, hr, ht, hl', hr', ht', hd, hf, _⟩ := hp
  dsimp only [lo, lastPos, pivot] at hl hr ht hl' hr' ht' hd hf
  constructor
  · let k := a.inc.1.pos - a.recd.base.term.s + 1
    have hkA : k ≤ max ((D5.extents a.recd.base a.inc.1).1 + 1) (reach L x a) := by
      unfold k D5.extents
      rw [if_neg hchA]
      exact le_max_left _ _
    have hkB : k ≤ max ((D5.extents b.recd.base b.inc.1).1 + 1) (reach L x b) := by
      unfold k D5.extents
      rw [if_neg hchB, hd]
      exact le_max_left _ _
    unfold D6.previous lo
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
    have hkA : k ≤ max ((D5.extents a.recd.base a.inc.1).2 + 1) (reach L x a) := by
      unfold k D5.extents
      rw [if_neg hchA]
      exact le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_left _ _)
    have hkB : k ≤ max ((D5.extents b.recd.base b.inc.1).2 + 1) (reach L x b) := by
      unfold k D5.extents
      rw [if_neg hchB, hf]
      exact le_trans (Nat.add_le_add_right (le_max_left _ _) 1) (le_max_left _ _)
    unfold lastPos
    by_cases he : a.recd.base.term.e + 1 ≤ x.t
    · have hka : a.inc.1.pos + k ≤ x.t := by omega
      obtain ⟨hkb, heq⟩ := h.right k hkA hka
      have hbe : b.recd.base.term.e + 1 ≤ x.t := by omega
      have ha_eq : a.inc.1.pos + k = a.recd.base.term.e + 1 := by omega
      have hb_eq : b.inc.1.pos + k = b.recd.base.term.e + 1 := by omega
      rw [ha_eq, hb_eq] at heq
      rw [success_trace x a.path hw _ he, success_trace x b.path hv _ hbe, heq]
    · have hbe : ¬ b.recd.base.term.e + 1 ≤ x.t := by
        intro hb'
        have hkb : b.inc.1.pos + k ≤ x.t := by omega
        have hka := (h'.right k hkB hkb).1
        omega
      simp only [trace, dif_neg he, dif_neg hbe]

theorem pins_of_sameWindow {a b : Request x}
    (hw : (x.P.bareRun a.path).isSome) (hv : (x.P.bareRun b.path).isSome)
    (hchA : a.inc.1.ch ≠ .stop) (hchB : b.inc.1.ch ≠ .stop)
    (hs : SameWindow L x a b) (hp : Position x a b) : Pins x a b := by
  have ha : a.inc.1.pos ≤ x.t := hp.rightA.trans hp.endA
  have hb : b.inc.1.pos ≤ x.t := hp.rightB.trans hp.endB
  exact pins_of_nearbyExt L x hw hv hchA hchB hp
    (nearbyExt_of_sameWindow L x hw hv ha hb hs)
    (nearbyExt_of_sameWindow L x hv hw hb ha (sameWindow_symm L x hs))

/-- Under Revision 3, `P7.BoundaryCounts` holds unconditionally. -/
theorem boundaryCounts_proof : BoundaryCounts L p x := by
  intro a ha hw _ _ hna b hb hv _ hnb hs _ _ hp _ hnpin
  have hu : (x.P.bareRun a.path).isSome := (SC.KID.bare_path_simple x.P a.path).1 hw
  have hchA : a.inc.1.ch ≠ .stop := (named_read L x p ha hna).1
  have hchB : b.inc.1.ch ≠ .stop := (named_read L x p hb hnb).1
  exact False.elim (hnpin (pins_of_sameWindow L x hu hv hchA hchB hs hp))

/-- Under Revision 3, `P7.BoundaryMass` holds unconditionally. -/
theorem boundaryMass_proof : BoundaryMass L p x :=
  boundary_of_counts L p x (boundaryCounts_proof L p x)

end BoundaryRev3

end CritFPTAS.CA1V2J.P7.altAgy
end
