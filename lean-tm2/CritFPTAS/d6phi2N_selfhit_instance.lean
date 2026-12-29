import CritFPTAS.d6phi2Defs

/-!
# Node proof `selfhit_instance` (d6phi2; frozen statement in `d6phi2Nodes`, sha256 in the design log)

Proves the frozen node **SELF-HIT instance** (statement review HIGH-1 (d): "Add a non-vacuous instance
with a same-word stretch hit landing on the carrier") verbatim, as `selfhit_instance_proof` (and the
alias `selfhit_instance`) in namespace `CritFPTAS.SC.Phi.N2`.  Imports only the sorry-free
`d6phi2Defs`.  No hypotheses: the statement is closed for every `K : PhiConst2`.

The witness (`d = 3`, horizon `t = 12 + g`): one interval record `shI` with
* a one-member preceding stretch: a stopped `D` word with specified span `[1, 1]` and pivot `1`;
* an `O` terminal with specified span `[10, 12]` and mark `10`;
* two rows, both issued inside the terminal span (so both rows lie in the terminal word, code `10`):
  the **carrier** (row id `0`, position `10`, a stopped scalar, no arrow) and the **hitter** (row id
  `1`, position `11`, a physical output whose scalar demand goes into the preceding stretch of the
  terminal word `10`, target mark `10`, receiving row `0`).

So the hitter's stretch demand lands on the first carrier row of its own (terminal) word
(`cover.md:32`, convention C3), the record has an arrow to itself (`cover.md:50, 62`), and the
singleton `{shI}` is a valid placement (`ValidR2`, with the trivial filter).

Reused (exact names): `SC.Phi.lookupR`, `arrowView`, `outOf`, `viewWord`, `firstOfWord`, `ConvRows`,
`rowsOf`, `WF2`, `RowCouple`, `IRec.rowWord`, `ValidR2`, `arr2`, `legsEdgeCount`, `IRec.supp/pad/
wins/forb/tgts/marks/implicitShape`, `padIv`, `ell0` (`SCPhi2Place`, `SCPhiPlace`); the
`lookupR … = some … := rfl` / `outC` case-split pattern of `rsC_conv` (scratch `Comp2Final.lean`);
`Finset.toList_singleton` (Mathlib).  Helpers live in the sub-namespace `N2.SelfHit` (no clash with the other
`d6phi2N_*` files in the assembly).
-/

namespace CritFPTAS.SC.Phi.N2

open Finset

namespace SelfHit

/-! ## The witness -/

/-- The stretch member: a stopped `D` word with specified span `[1, 1]`. -/
def shStr : Rec 3 := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

/-- The `O` terminal: specified span `[10, 12]`. -/
def shTerm : Rec 3 := ⟨10, 12, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

/-- The carrier row: a stopped scalar at position `10` (no arrow). -/
def shCarrier : RowD :=
  { pos := 10, ch := .stop, term := .static, alt := none, traj := 0, rho := 0, qry := 0,
    tgt := none }

/-- The hitter row: a physical output at position `11` whose demand targets the mark `10`. -/
def shHitter : RowD :=
  { pos := 11, ch := .phys, term := .static, alt := none, traj := 0, rho := 0, qry := 0,
    tgt := some 10 }

/-- The base (v1) record: stretch `[shStr]` with pivot `1`, terminal `O` with mark `10`. -/
def shBase : IRec 3 :=
  ⟨[shStr], [1], shTerm, .O, 10, 0, [shCarrier, shHitter], 0, (0, 0, 0), 0, false⟩

/-- The v2 datum of the carrier: row id `0`, word `10`, no arrow. -/
def shX0 : RowX 3 := ⟨0, 10, false, .none, none, none, none, []⟩

/-- The v2 datum of the hitter: row id `1`, word `10`, a stretch demand into word `10`, landing at
row `0`. -/
def shX1 : RowX 3 := ⟨1, 10, false, .dstr 10, some 0, none, none, []⟩

/-- The v2 row data. -/
def shRx : List (RowX 3) := [shX0, shX1]

/-- **The self-hit record.** -/
def shI : IRec2 3 := ⟨shBase, shRx⟩

/-! ## Computations on the witness -/

theorem sh_lk0 : lookupR shRx 0 = some shX0 := rfl

theorem sh_lk1 : lookupR shRx 1 = some shX1 := rfl

theorem sh_lkn {r : ℕ} (h0 : r ≠ 0) (h1 : r ≠ 1) : lookupR shRx r = none := by
  unfold lookupR shRx shX0 shX1
  simp [List.find?, Ne.symm h0, Ne.symm h1]

theorem sh_out (r : ℕ) : (arrowView shRx).out (.inl r) =
    if r = 1 then .demand (.stretch 10) (.inl 0) else .none := by
  by_cases h0 : r = 0
  · subst h0; simp [arrowView, sh_lk0, outOf, shX0]
  · by_cases h1 : r = 1
    · subst h1; simp [arrowView, sh_lk1, outOf, shX1]
    · simp [arrowView, sh_lkn h0 h1, h1]

theorem sh_carrier : (arrowView shRx).carrier 10 = .inl 0 := rfl

theorem sh_word0 : (arrowView shRx).word (.inl 0) = 10 := rfl

theorem sh_word1 : (arrowView shRx).word (.inl 1) = 10 := rfl

theorem sh_copy (r : ℕ) : (arrowView shRx).copy (.inl r) = false := by
  by_cases h0 : r = 0
  · subst h0; rfl
  · by_cases h1 : r = 1
    · subst h1; rfl
    · simp [arrowView, sh_lkn h0 h1]

/-- **The conventions hold on the self-hit rows** (C3: the stretch hit lands on the carrier). -/
theorem sh_conv : ConvRows shRx := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | r) s r' h
    · rw [sh_out] at h
      split_ifs at h
      simp at h
    · simp [arrowView] at h
  · rintro (r | r) s r' h
    · rw [sh_out] at h
      split_ifs at h
      simp at h
    · simp [arrowView] at h
  · rintro (r | r) w r' h
    · rw [sh_out] at h
      split_ifs at h with h1
      · simp only [Probe2A2.Out.demand.injEq, Probe2A2.Tgt.stretch.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact sh_carrier.symm
    · simp [arrowView] at h
  · rintro (r | r) r' h
    · rw [sh_out] at h
      split_ifs at h
    · simp [arrowView] at h
  · rintro (a | a) b h
    · rcases h with ⟨tg, h⟩ | h
      · rw [sh_out] at h
        split_ifs at h with h1
        · simp only [Probe2A2.Out.demand.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [sh_copy, sh_copy]
      · rw [sh_out] at h
        split_ifs at h
    · rcases h with ⟨tg, h⟩ | h <;> simp [arrowView] at h

theorem sh_rowsOf : rowsOf id ({shI} : Finset (IRec2 3)) = shRx := by
  unfold rowsOf
  rw [Finset.toList_singleton]
  simp [shI]

theorem sh_zip : shBase.rows.zip shRx = [(shCarrier, shX0), (shHitter, shX1)] := rfl

theorem sh_wins : shBase.wins = ∅ := by
  simp [IRec.wins, shBase, shCarrier, shHitter, RowD.suppWin]

theorem sh_forb : shBase.forb = ∅ := by
  simp [IRec.forb, shBase, shCarrier, shHitter, RowD.forbWin]

theorem sh_tgts : shBase.tgts = {10} := by
  simp [IRec.tgts, shBase, shCarrier, shHitter]

theorem sh_implicit : shBase.implicitShape = false := by
  decide

theorem sh_rowWord_c : shBase.rowWord shCarrier = 10 := by decide

theorem sh_rowWord_h : shBase.rowWord shHitter = 10 := by decide

theorem sh_pad (K : PhiConst2) : shBase.pad K.toV1 = Icc 0 (11 + K.g) := by
  unfold IRec.pad padIv ell0
  have hf : shBase.first = 1 := rfl
  have hl : shBase.last = 12 := rfl
  rw [hf, hl]
  congr 1
  show 12 + K.g - 1 = 11 + K.g
  omega

/-! ## The three properties -/

theorem sh_wf (K : PhiConst2) : WF2 K (12 + K.g) shI := by
  refine ⟨rfl, le_rfl, by decide, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [shI, shBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · intro p hp hrd
    simp only [shI, sh_zip, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [shX0, shX1] at hrd
  · intro h
    exact absurd h (by simp [shI, sh_implicit])
  · intro x hx
    simp only [shI, IRec.supp, sh_pad, sh_wins, sh_tgts, Finset.union_empty, Finset.mem_union,
      Finset.mem_Icc, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  · intro q hq
    simp only [shI, sh_zip, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨by simp [shX0, shCarrier], by simp [shX0, shCarrier], by simp [shX0, shCarrier],
        by simp [shX0], by simp [shX0], by simp [shX0], ?_⟩
      exact sh_rowWord_c.symm
    · refine ⟨by simp [shX1, shHitter], by simp [shX1, shHitter], by simp [shX1, shHitter],
        by simp [shX1], ?_, by simp [shX1], ?_⟩
      · intro w hw
        simp only [shX1, OutK.dstr.injEq] at hw
        subst hw
        rfl
      · exact sh_rowWord_h.symm
  · intro x hx y hy
    simp only [shI, shRx, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

theorem sh_valid (K : PhiConst2) :
    ValidR2 K id (fun _ _ => True) ({shI} : Finset (IRec2 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  · intro i hi j hj
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    simp [shI, sh_forb]
  · intro i hi r hr _
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [id, shI, shBase, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · simp [shCarrier] at *
    · rfl
  · intro i hi a ha
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [id, shI, sh_tgts, Finset.mem_singleton] at ha
    exact ⟨shI, Finset.mem_singleton_self _, by simp [shI, shBase, ha]⟩
  · intro i hi h
    rw [Finset.mem_singleton] at hi
    subst hi
    exact absurd h (by simp [shI, sh_implicit])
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
    simp only [id, shI, sh_zip, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · simp [shX0] at hr'
    · simp only [shX1, Option.some.injEq] at hr'
      subst hr'
      exact ⟨shI, Finset.mem_singleton_self _, by decide, rfl⟩
  · intro i hi q hq j hj _
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    simp only [id, shI, sh_zip, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · simp [shX0, shI, shBase]
    · simp [shX1, shI, shBase]
  · rw [sh_rowsOf]
    exact sh_conv

theorem sh_arr : arr2 shI shI := by
  show 10 ∈ shBase.tgts
  rw [sh_tgts]
  exact Finset.mem_singleton_self _

end SelfHit

/-! ## The node -/

open SelfHit in

/-- **Node SELF-HIT instance** (**proved**; frozen statement in `d6phi2Nodes`, verbatim).
`cover.md:62`: "Both members of an ordinary pair can hit their own stretch"; `cover.md:32`: "Assign a
hit on the stretch to the first carrier row of the terminal word"; `cover.md:50`: "A loop can occur
through the preceding stretch".  Witness: `t = 12 + g`, `I = shI`, `a = inl 1` (the hitter),
`b = inl 0` (the carrier), `w = 10` (the terminal word). -/
theorem selfhit_instance_proof (K : PhiConst2) : ∃ (t : ℕ) (I : IRec2 3),
    I.base.str ≠ [] ∧ I.base.tkind = OKind.O ∧ WF2 K t I ∧
      ValidR2 K id (fun _ _ => True) ({I} : Finset (IRec2 3)) ∧ arr2 I I ∧
      ∃ a b : ℕ ⊕ ℕ, ∃ w : ℕ,
        (arrowView I.rx).out a = Probe2A2.Out.demand (Probe2A2.Tgt.stretch w) b ∧ a ≠ b ∧
          (arrowView I.rx).word a = (arrowView I.rx).word b :=
  ⟨12 + K.g, shI, by simp [shI, shBase], rfl, sh_wf K, sh_valid K, sh_arr,
    .inl 1, .inl 0, 10, by rw [show shI.rx = shRx from rfl, sh_out]; rfl, by simp, rfl⟩

/-- Alias under the node's own name (as the other `d6phi2N_*` files; the assembly restates it). -/
theorem selfhit_instance (K : PhiConst2) : ∃ (t : ℕ) (I : IRec2 3),
    I.base.str ≠ [] ∧ I.base.tkind = OKind.O ∧ WF2 K t I ∧
      ValidR2 K id (fun _ _ => True) ({I} : Finset (IRec2 3)) ∧ arr2 I I ∧
      ∃ a b : ℕ ⊕ ℕ, ∃ w : ℕ,
        (arrowView I.rx).out a = Probe2A2.Out.demand (Probe2A2.Tgt.stretch w) b ∧ a ≠ b ∧
          (arrowView I.rx).word a = (arrowView I.rx).word b :=
  selfhit_instance_proof K

end CritFPTAS.SC.Phi.N2
