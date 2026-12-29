import CritFPTAS.MSADefs
import CritFPTAS.ShortShared4

/-!
# MS-A node N0 on the nonempty-path readout (`ShortShared4MSA`; sorry-free)

**Root patch V41-6 applied** (`reports/V41ROOT-design.md`): `MSA.LiveIn` is now `LiveInPos` (same body), the root
`MSANonVac.tab_uadat_consistent` and `MSAN_live_in_of.liveIn_of_sibRest_read` carry the bodies below.  The text
that follows describes the state before the patch.

Design log `reports/COMP2-V41-design.md`, Review round 1 (P1).  New file; standard axioms.  No existing file is
edited: the MS-A interface (`MSADefs.LiveIn`, `MSADefs.lean:409`) is frozen and root, so its re-pointing is a
coordinator edit (report §7, V41-6).  This file supplies, compiled, everything that edit needs.

**The problem.** `MSA.LiveIn d hd` contains `AH.V6ReadoutHyp2Onq … admCard`, hence `AH.ReadoutHyp2On`, hence a
readout model at `t = 0`.  By the report's §3.3 analysis (believed, **not Lean**) no such model exists, so
`LiveIn` would be false for every `Qd`: node N0 `live_in` (`MSANodes.lean:44`) could never be produced, and the
interface clause `MSAKit.OK.tab_uadat` (`MSADefs.lean:437`, `∀ hd, LiveIn d hd → …`) would hold vacuously
(LOCAL_WORKFLOW §2 rule 5).  The v4.1 repair reached only `Comp2.live_of_concrete41pos`, not Milestone A.

**The repair (proposed root edit; drop-in).** Replace `AH.V6ReadoutHyp2Onq` by
`ShortShared4.V6ReadoutHyp2OnqPos` in `LiveIn` (import `CritFPTAS.ShortShared4AH`, AH-level only); the patched
`LiveIn` is `LiveInPos` below, verbatim.  `MSA.lean` reads `LiveIn` only through `tab_uadat hd (live_in d hd)`
(`MSA.lean:77`), so the assembly proof is unchanged.  The two root files that open `LiveIn` get the bodies below:
* `MSANonVac.tab_uadat_consistent` ↦ `tab_uadat_consistentPos` (through `approxHypTq_of_pos`);
* `MSAN_live_in_of.liveIn_of_sibRest_read` ↦ `liveInPos_of_sibRest_readPos` (`H_read : HReadPosStmt`, through
  `v6RPos_of_chain`).

## Contents
* `LiveInPos` — `MSA.LiveIn` with `V6ReadoutHyp2OnqPos`;
* `liveInPos_of_liveIn` — pure weakening (so the patch never loses a producer);
* `tab_uadat_consistentPos` — the patched non-vacuity check of `MSAKit.OK.tab_uadat`;
* `liveInPos_of_sibRest_readPos` — the patched N0 adapter;
* `liveInPos_of_concrete41` — N0 (patched) from `H_rest` and the four v4.1 owner Props at `tS = 1`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ShortShared4

open Finset CritFPTAS.AH CritFPTAS.MSA CritFPTAS.ReadoutAsm4

/-- **The analytic inputs of the repaired live capstone** (`proposition_accuracy_livePos`): `MSA.LiveIn` with the
readout asked only on the nonempty paths. -/
def LiveInPos (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (m : ℕ) (Qd : AH.Quadrature d m), AH.I2Hypq d Qd ∧ AH.V9Hypq d hd ∧
    V6ReadoutHyp2OnqPos d hd Qd AH.admCard

/-- `LiveInPos` is no stronger than `MSA.LiveIn` (**proved**; since root patch V41-6 the two are the same
definition, `reports/V41ROOT-design.md`). -/
theorem liveInPos_of_liveIn {d : ℕ} {hd : 2 ≤ d} (h : MSA.LiveIn d hd) : LiveInPos d hd := h

/-- **The accuracy clause of the kit interface is consistent from `LiveInPos`** (`MSANonVac.tab_uadat_consistent`,
proof text with `approxHypTq_of_pos` in place of `AH.approxHypTq_of_m2_v2Card`). -/
theorem tab_uadat_consistentPos {d : ℕ} (hd : 2 ≤ d) (hL : LiveInPos d hd) :
    ∃ (T : TabFamE d) (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
      UADATBodyVQ hd tab Km C a CJ T tp := by
  obtain ⟨m, Qd, hI2, hV9, hV6R⟩ := hL
  have hAH : ApproxHypTq d hd := approxHypTq_of_pos d hd Qd hI2 hV9 hV6R
  obtain ⟨r, tab, Km, C, a, CJ, tabs, hK, hC, ha, hCJ, hMB, hU⟩ := ua_to_da_Tq_concl hd (hypm hd) hAH
  refine ⟨fun _ V _ _ P Dp n q t => ⟨tabs P Dp n (q : ℝ) t, CITN.suppEnumOf _⟩, r, tab, Km, C, a,
    CJ, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩, ?_⟩
  refine ⟨hK, hC, ha, hCJ, hMB, fun V _ _ P Dp q hq hq2 hD => ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2' : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  exact hU V P Dp (Fintype.card V) (q : ℝ) hq' hq2' (Finset.card_le_univ _) le_rfl hD

/-- **N0 (patched) from its external inputs** (`MSAN_live_in_of.liveIn_of_sibRest_read` with
`H_read : HReadPosStmt` and `v6RPos_of_chain` in place of `Comp2.v6R_of_c3`). -/
theorem liveInPos_of_sibRest_readPos {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (H_read : HReadPosStmt d hd Qd) : LiveInPos d hd :=
  ⟨m, Qd, Comp2.i2Hypq_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest),
    Comp2.v9Hypq_of_c40 hd (Comp2.c40cost_of_sibRest hd H_rest),
    v6RPos_of_chain hd Qd (Comp2.chainR4R5_of_c3 hd Qd (Comp2.c3_of_sibRest hd H_rest)) H_read⟩

/-- **N0 (patched) from the READOUT-ASM v4.1 owner Props at `tS = 1`** (no short half). -/
theorem liveInPos_of_concrete41 {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (H_rest : SCClkSib.SibRestNodeStmt d) (F : Fam4 d Qd)
    (hA : ConcreteA4 F 1) (hB : ConcreteB4 F 1) (hC : ConcreteC4 F 1)
    (hD : ConcreteD4.ConcreteD4R F 1) : LiveInPos d hd :=
  liveInPos_of_sibRest_readPos hd Qd H_rest
    (hReadPos_of_longHalf4 d hd Qd F (longHalf41_of_concrete hd Qd F hA hB hC hD))

end CritFPTAS.ShortShared4
