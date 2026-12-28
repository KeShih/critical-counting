import CritFPTAS.d6phi3Defs

/-!
# Node proof `selfhit_valid3` (d6phi3; frozen statement in `d6phi3Nodes`, sha256 in the design log)

Proves the frozen node **SELFHIT-V3** (D3-1) verbatim in namespace `CritFPTAS.SC.Phi.N3`.  Imports
only the sorry-free `d6phi3Defs`.

* Part 1 reuses the d6phi2 witness `N2.SelfHit.shI` (one record: a one-member stretch `[1,1]`, an `O`
  terminal `[10,12]` with mark `10`; the hitter row at `11` sends a **stretch demand** into the
  stretch of its own word `10`, landing at the carrier row): `N2.SelfHit.sh_valid`, `sh_wf`, `sh_arr`,
  `sh_zip`; the narrow clause holds (`OutK.dstr 10`) and the obstacle tests are trivial at `Π = ∅`.
* Part 2 is a new witness `sdJ`: the same stretch and terminal, with a stopped row `rS` at `1` (the
  stretch member's row, word `1`) and a physical row `rP` at `11` whose **set demand** into the set
  of word `1` lands on `rS`, with target mark `10` (the record's own mark).  It is `ValidR2` (v2
  allows any self-target; C2: the set `1` is not the row's own word `10`; Land: the receiving row has
  word `1`) but not `ValidR3` (the narrow clause requires `OutK.dstr 10`).

Reused (exact names): `SC.Phi.N2.SelfHit.shI`, `shStr`, `shTerm`, `sh_valid`, `sh_wf`, `sh_arr`,
`sh_zip`, `sh_pad` (root `d6phi2N_selfhit_instance`); the case-split pattern of `sh_out`/`sh_conv`.
-/

namespace CritFPTAS.SC.Phi.N3

open Finset

namespace SetDem

/-- The stretch member's row: a stopped scalar at `1` (no arrow). -/
def rS : RowD :=
  { pos := 1, ch := .stop, term := .static, alt := none, traj := 0, rho := 0, qry := 0,
    tgt := none }

/-- The set-demand row: a physical output at `11` targeting the record's own mark `10`, with a
declared receiving constituent. -/
def rP : RowD :=
  { pos := 11, ch := .phys, term := .static, alt := none, traj := 0, rho := 0, qry := 0,
    tgt := some 10, decl := some 5 }

/-- The base record (stretch `[1,1]` with pivot `1`, `O` terminal `[10,12]`, mark `10`). -/
def sdBase : IRec 3 :=
  ⟨[N2.SelfHit.shStr], [1], N2.SelfHit.shTerm, .O, 10, 0, [rS, rP], 0, (0, 0, 0), 0, false⟩

def sdX0 : RowX 3 := ⟨0, 1, false, .none, none, none, none, []⟩

/-- A set demand into the set of word `1`, landing at row `0`. -/
def sdX1 : RowX 3 := ⟨1, 10, false, .dset 1, some 0, none, none, []⟩

def sdRx : List (RowX 3) := [sdX0, sdX1]

/-- **The set-demand self-target record.** -/
def sdJ : IRec2 3 := ⟨sdBase, sdRx⟩

theorem sd_lk0 : lookupR sdRx 0 = some sdX0 := rfl

theorem sd_lk1 : lookupR sdRx 1 = some sdX1 := rfl

theorem sd_lkn {r : ℕ} (h0 : r ≠ 0) (h1 : r ≠ 1) : lookupR sdRx r = none := by
  unfold lookupR sdRx sdX0 sdX1
  simp [List.find?, Ne.symm h0, Ne.symm h1]

theorem sd_out (r : ℕ) : (arrowView sdRx).out (.inl r) =
    if r = 1 then .demand (.set 1) (.inl 0) else .none := by
  by_cases h0 : r = 0
  · subst h0; simp [arrowView, sd_lk0, outOf, sdX0]
  · by_cases h1 : r = 1
    · subst h1; simp [arrowView, sd_lk1, outOf, sdX1]
    · simp [arrowView, sd_lkn h0 h1, h1]

theorem sd_copy (r : ℕ) : (arrowView sdRx).copy (.inl r) = false := by
  by_cases h0 : r = 0
  · subst h0; rfl
  · by_cases h1 : r = 1
    · subst h1; rfl
    · simp [arrowView, sd_lkn h0 h1]

theorem sd_conv : ConvRows sdRx := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | r) s r' h
    · rw [sd_out] at h
      split_ifs at h with h1
      · subst h1
        simp only [Probe2A2.Out.demand.injEq, Probe2A2.Tgt.set.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide
    · simp [arrowView] at h
  · rintro (r | r) s r' h
    · rw [sd_out] at h
      split_ifs at h with h1
      · simp only [Probe2A2.Out.demand.injEq, Probe2A2.Tgt.set.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    · simp [arrowView] at h
  · rintro (r | r) w r' h
    · rw [sd_out] at h
      split_ifs at h
      simp at h
    · simp [arrowView] at h
  · rintro (r | r) r' h
    · rw [sd_out] at h
      split_ifs at h
    · simp [arrowView] at h
  · rintro (a | a) b h
    · rcases h with ⟨tg, h⟩ | h
      · rw [sd_out] at h
        split_ifs at h with h1
        · simp only [Probe2A2.Out.demand.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [sd_copy, sd_copy]
      · rw [sd_out] at h
        split_ifs at h
    · rcases h with ⟨tg, h⟩ | h <;> simp [arrowView] at h

theorem sd_rowsOf : rowsOf id ({sdJ} : Finset (IRec2 3)) = sdRx := by
  unfold rowsOf
  rw [Finset.toList_singleton]
  simp [sdJ]

theorem sd_zip : sdBase.rows.zip sdRx = [(rS, sdX0), (rP, sdX1)] := rfl

theorem sd_wins : sdBase.wins = ∅ := by
  simp [IRec.wins, sdBase, rS, rP, RowD.suppWin]

theorem sd_forb : sdBase.forb = ∅ := by
  simp [IRec.forb, sdBase, rS, rP, RowD.forbWin]

theorem sd_tgts : sdBase.tgts = {10} := by
  simp [IRec.tgts, sdBase, rS, rP]

theorem sd_implicit : sdBase.implicitShape = false := by
  decide

theorem sd_rowWord_S : sdBase.rowWord rS = 1 := by decide

theorem sd_rowWord_P : sdBase.rowWord rP = 10 := by decide

theorem sd_pad (K : PhiConst2) : sdBase.pad K.toV1 = Icc 0 (11 + K.g) := by
  unfold IRec.pad padIv ell0
  have hf : sdBase.first = 1 := rfl
  have hl : sdBase.last = 12 := rfl
  rw [hf, hl]
  congr 1
  show 12 + K.g - 1 = 11 + K.g
  omega

theorem sd_wf (K : PhiConst2) : WF2 K (12 + K.g) sdJ := by
  refine ⟨rfl, le_rfl, by decide, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [sdJ, sdBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · intro p hp hrd
    simp only [sdJ, sd_zip, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [sdX0, sdX1] at hrd
  · intro h
    exact absurd h (by simp [sdJ, sd_implicit])
  · intro x hx
    simp only [sdJ, IRec.supp, sd_pad, sd_wins, sd_tgts, Finset.union_empty, Finset.mem_union,
      Finset.mem_Icc, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  · intro q hq
    simp only [sdJ, sd_zip, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨by simp [sdX0, rS], by simp [sdX0, rS], by simp [sdX0, rS],
        by simp [sdX0], by simp [sdX0], by simp [sdX0], ?_⟩
      exact sd_rowWord_S.symm
    · refine ⟨by simp [sdX1, rP], by simp [sdX1, rP], by simp [sdX1, rP],
        by simp [sdX1, rP], by simp [sdX1], by simp [sdX1], ?_⟩
      exact sd_rowWord_P.symm
  · intro x hx y hy
    simp only [sdJ, sdRx, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

theorem sd_valid (K : PhiConst2) :
    ValidR2 K id (fun _ _ => True) ({sdJ} : Finset (IRec2 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    simp [sdJ, sd_forb]
  · intro i hi r hr _
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [id, sdJ, sdBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [rS] at *
    · rfl
  · intro i hi a ha
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [id, sdJ, sd_tgts, Finset.mem_singleton] at ha
    exact ⟨sdJ, Finset.mem_singleton_self _, by simp [sdJ, sdBase, ha]⟩
  · intro i hi h
    rw [Finset.mem_singleton] at hi
    subst hi
    exact absurd h (by simp [sdJ, sd_implicit])
  · intro _ _ _ _ _
    trivial
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    decide
  · intro i hi j hj hij
    rw [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj hij
    rw [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj _
    rw [Finset.mem_singleton] at hi hj
    exact hi.trans hj.symm
  · intro i hi q hq r' hr'
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [id, sdJ, sd_zip, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [sdX0] at hr'
    · simp only [sdX1, Option.some.injEq] at hr'
      subst hr'
      exact ⟨sdJ, Finset.mem_singleton_self _, by decide, rfl⟩
  · intro i hi q hq j hj _
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    simp only [id, sdJ, sd_zip, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [sdX0, sdJ, sdBase]
    · simp [sdX1, sdJ, sdBase]
  · rw [sd_rowsOf]
    exact sd_conv

/-- **The narrow clause fails on the set-demand self-target.** -/
theorem sd_not_narrow : ¬ SelfNarrow id ({sdJ} : Finset (IRec2 3)) := by
  intro h
  have := (h sdJ (Finset.mem_singleton_self _) (rP, sdX1) (by simp [sdJ, sd_zip]) rfl).1
  simp [sdX1, sdJ, sdBase] at this

end SetDem

open SetDem in
/-- **Node SELFHIT-V3** (proved; frozen statement in `d6phi3Nodes`). -/
theorem selfhit_valid3 (K : PhiConst2) :
    (∃ (t : ℕ) (I : IRec2 3),
      I.base.str ≠ [] ∧ WF2 K t I ∧ ValidR3 K id (fun _ _ => True) ∅ ({I} : Finset (IRec2 3)) ∧
        arr2 I I ∧ ∃ q ∈ I.base.rows.zip I.rx, q.1.tgt = some I.base.tmark) ∧
    ∃ (t : ℕ) (J : IRec2 3), WF2 K t J ∧ ValidR2 K id (fun _ _ => True) ({J} : Finset (IRec2 3)) ∧
      ¬ ValidR3 K id (fun _ _ => True) ∅ ({J} : Finset (IRec2 3)) := by
  refine ⟨⟨12 + K.g, N2.SelfHit.shI, by simp [N2.SelfHit.shI, N2.SelfHit.shBase],
    N2.SelfHit.sh_wf K, ⟨N2.SelfHit.sh_valid K, ?_, ?_⟩, N2.SelfHit.sh_arr, ?_⟩,
    ⟨12 + K.g, sdJ, sd_wf K, sd_valid K, fun h => sd_not_narrow h.2.1⟩⟩
  · intro i hi q hq ht
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [id, N2.SelfHit.shI, N2.SelfHit.sh_zip, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · simp [N2.SelfHit.shCarrier] at ht
    · exact ⟨rfl, by simp [N2.SelfHit.shI, N2.SelfHit.shBase]⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    refine ⟨fun _ => ⟨?_, ?_⟩, fun hw => absurd hw (by simp [N2.SelfHit.shI, N2.SelfHit.shBase])⟩
    · simp [obsOf]
    · simp [wallMk]
  · exact ⟨(N2.SelfHit.shHitter, N2.SelfHit.shX1), by simp [N2.SelfHit.shI, N2.SelfHit.sh_zip],
      rfl⟩

end CritFPTAS.SC.Phi.N3
