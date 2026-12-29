import CritFPTAS.MSADefs
import CritFPTAS.ShortShared4Live

/-!
# MS-A closure: non-vacuity checks (P16 rule 5; sorry-free)

Design log `reports/MSA-design.md` §3.

* `tab_uadat_consistent`: the accuracy clause `MSAKit.OK.tab_uadat` of the component interface is
  satisfiable from the live analytic inputs by a (noncomputable) table family — the UA-DA-T tables
  of the root (`ua_to_da_Tq_concl`, `RQ1Final.lean:187`) with `Finset.toList` enumerations. So the
  interface does not ask for something false; TABLE-CONSTRUCT must meet it with a **computable**
  family (G1 on `kitQ`).  Root patch V41-6 (`reports/V41ROOT-design.md`): `LiveIn` reads the readout on the
  nonempty paths, so the proof goes through `ShortShared4.approxHypTq_of_pos` (body of
  `ShortShared4.tab_uadat_consistentPos`).
* `coreOf_not_const`: no constant core meets the accuracy clause at `Δ ≥ 3`
  (`MilestoneA.not_accuracy_const`), so `AccK`-based accuracy of `coreOf` is not a triviality.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA

open Finset

/-- **The accuracy clause of the kit interface is consistent**: from the live inputs there is a
table family (with enumerations) satisfying `UADATBodyVQ`. -/
theorem tab_uadat_consistent {d : ℕ} (hd : 2 ≤ d) (hL : LiveIn d hd) :
    ∃ (T : TabFamE d) (r : ℕ) (tab : LocalTable d r) (Km C a CJ : ℝ) (tp : TabParams),
      UADATBodyVQ hd tab Km C a CJ T tp := by
  obtain ⟨m, Qd, hI2, hV9, hV6R⟩ := hL
  have hAH : ApproxHypTq d hd := ShortShared4.approxHypTq_of_pos d hd Qd hI2 hV9 hV6R
  obtain ⟨r, tab, Km, C, a, CJ, tabs, hK, hC, ha, hCJ, hMB, hU⟩ := ua_to_da_Tq_concl hd (hypm hd) hAH
  refine ⟨fun _ V _ _ P Dp n q t => ⟨tabs P Dp n (q : ℝ) t, CITN.suppEnumOf _⟩, r, tab, Km, C, a,
    CJ, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩, ?_⟩
  refine ⟨hK, hC, ha, hCJ, hMB, fun V _ _ P Dp q hq hq2 hD => ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2' : (q : ℝ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hq2
  exact hU V P Dp (Fintype.card V) (q : ℝ) hq' hq2' (Finset.card_le_univ _) le_rfl hD

/-- **No constant core is accurate** (`MilestoneA.not_accuracy_const`, `MilestoneA.lean:509`). -/
theorem coreOf_not_const {Δ : ℕ} (hΔ : 3 ≤ Δ) (c : ℚ) :
    ¬ ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |((c : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) :=
  MilestoneA.not_accuracy_const hΔ c

end CritFPTAS.MSA
