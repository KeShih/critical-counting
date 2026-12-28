import CritFPTAS.MSARunFinal
import CritFPTAS.MSATabFinal
import CritFPTAS.ShortShared4MSA
import CritFPTAS.SCClkSibRestUncond
import CritFPTAS.MSAN_coreM_time
import CritFPTAS.MSAN_coreM_val
import CritFPTAS.MSAN_degOK_iff
import CritFPTAS.MSAN_acc_kit
import CritFPTAS.MSAN_hyb_body
import CritFPTAS.MSAN_eta_inj
import CritFPTAS.MSAN_repZhat_eq
import CritFPTAS.MSAN_fptasEst_eq
import CritFPTAS.CITNMN_val
import CritFPTAS.CITNMN_citNM_time_le
import CritFPTAS.MSATabN_tabLawM_val
import CritFPTAS.MSATabN_tabRowM_time
import CritFPTAS.MSATabN_tabLawM_time
import CritFPTAS.MSATabN_tabEnum_length
import CritFPTAS.MilestoneA

/-!
# Milestone A: the headline at the fixed kit, from the readout alone (coordinator, 2026-12-26)

`milestoneA_of_readout` proves `MilestoneAHeadline κA pureFixed mirrorFixed`
(`MilestoneA.lean:279`) for the fixed computable core `coreOf (kitQ (Δ-1)).tabQ` and its TimeM
mirror `coreMOf (kitQ (Δ-1)).zhatM`, from **one** hypothesis: for every `d ≥ 2` some quadrature
`Qd` with the positive-path readout `ShortShared4.HReadPosStmt d hd Qd`.

Everything else is a root theorem: SIB-REST (`SCClkSib.sibRest_uncond`), the MS-A tables
(`MSATab.tab_uadat_tabQ`, post-V41-6 `LiveIn` = `LiveInPos`), RUN-M (`MSARunFinal`: both run
fields of `MSAKit.OK` at `kitQ`, whose six upstream statements are discharged here by CN-M1
`CITNM.citNM_val_proof`, CN-M2 `CITNM.citNM_time_le` and the TABLE-M node proofs), and the MS-A
nodes N1–N8. The composition follows the top-level audit's scratch check
(`scratch/topaudit/Joined.lean:297–415`, reports/TOP-AUDIT-codex.md §3),
specialised to the root after wave 18.

Costfix exposes the fixed callback directly for the guard traversal. The positive-path
readout remains the CA-1 input (reports/ENDPOINT-DIAG.md).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MilestoneAAsm

open Finset MSA MSATab MSA.FPTASInputQ
open CriticalCounting.Ising.Cost

/-! ## The six upstream statements of RUN-M, from root theorems -/

theorem u_citNM_val : MSARun.U_citNM_val := @CITNM.citNM_val_proof
theorem u_citNM_time : MSARun.U_citNM_time := @CITNM.citNM_time_le
theorem u_tabLawM_val : MSARun.U_tabLawM_val := @MSATab.tabLawM_val_proof
theorem u_tabRowM_time : MSARun.U_tabRowM_time := @MSATab.tabRowM_time_proof
theorem u_tabLawM_time : MSARun.U_tabLawM_time := @MSATab.tabLawM_time_proof
theorem u_tabEnum_length : MSARun.U_tabEnum_length := @MSATab.tabEnum_length_proof

/-- **The fixed kit is OK**, unconditionally (the table field carries its own `LiveIn` antecedent). -/
theorem kitQ_ok (d : ℕ) : (MSARun.kitQ d).OK :=
  MSARun.kitQ_ok_of u_citNM_val u_citNM_time u_tabLawM_val u_tabRowM_time u_tabLawM_time
    u_tabEnum_length (fun hd hL => MSATab.tab_uadat_tabQ hd hL)

/-! ## Accuracy of the fixed pure core -/

/-- `P = (X + 2)^C` evaluates to `(k + 2)^C`. -/
theorem polyPow_eval (C k : ℕ) :
    ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ) ^ C).eval k = (k + 2) ^ C := by
  simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]

/-- **Accuracy of the pure core** from the accuracy of the selector-wrapped run (N3, N6). -/
theorem coreOf_accuracy {d : ℕ} (T : TabFamE d) (K : MSAConsts d) (hKop : 1 ≤ K.c.Kop)
    (hKb : 1 ≤ K.c.Kb) (hA : AccK T K) (x : FPTASInput) (hx : x.Admissible (d + 1))
    (hm : 1 ≤ x.m) :
    |((coreOf T K x : ℚ) : ℝ) / Z x.graph (lamc d) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  have hD : DegOK d x := (MSA.N.degOK_iff d x).1 hx
  have hm0 : (0 : ℚ) < x.m := by exact_mod_cast hm
  have hε : (0 : ℚ) < 1 / (x.m : ℚ) := by positivity
  have hε1 : 1 / (x.m : ℚ) ≤ 1 := by
    rw [div_le_one hm0]
    exact_mod_cast hm
  have hcore : coreOf T K x = fptasEstE T K x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hD
      (List.finRange x.n) (1 / (x.m : ℚ)) := by
    unfold coreOf
    rw [dif_pos ⟨hD, hm⟩]
  rw [hcore, (MSA.N.fptasEst_eq (fun {_} => MSA.N.repZhat_eq (fun {_} => MSA.N.eta_inj))) T K hKop
    hKb x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hD (List.finRange x.n) (1 / (x.m : ℚ)) hε hε1]
  have h := hA x.graph (nblOf x) (nblOf_mem x) (nblOf_nodup x) hD (List.finRange x.n)
    (List.mem_finRange) (List.nodup_finRange x.n) (1 / (x.m : ℚ)) hε hε1
  have hc : (((1 / (x.m : ℚ)) : ℚ) : ℝ) = 1 / (x.m : ℝ) := by push_cast; ring
  rw [hc] at h
  exact h

/-- The fixed pure core and its mirror at degree `Δ` (`d = Δ - 1`). -/
def pureFixed (Δ : ℕ) (K : κA Δ) : FPTASInput → ℚ := coreOf (MSARun.kitQ (Δ - 1)).tabQ K
/-- The complete input-taking program, with the constant data already prepared.
The final instantiation supplies exactly `MSARun.prepare K`. -/
def mirrorPrepared (Δ : ℕ) (K : κA Δ) (fixed : MSARun.Prepared K) :
    FPTASInput → TimeM ℚ :=
  coreMOf (d := Δ - 1) (fun _ x g Tl u ε => MSARun.zhatM K x g Tl u ε fixed) K

/-- Specialize the program at K before any input is available. -/
def mirrorFixed (Δ : ℕ) (K : κA Δ) : FPTASInput → TimeM ℚ :=
  mirrorPrepared Δ K (MSARun.prepare K)

/-- This is the same kit projection used in the assembled value and time proofs. -/
theorem mirrorFixed_eq (Δ : ℕ) (K : κA Δ) :
    mirrorFixed Δ K = coreMOf (MSARun.kitQ (Δ - 1)).zhatM K := by
  funext x
  unfold mirrorFixed mirrorPrepared coreMOf zhatFamM MSARun.kitQ
  rfl

/-- Accuracy of the fixed core with one constant record `K`, from `LiveInPos`. -/
theorem fixed_accuracy {d : ℕ} (hd : 2 ≤ d) (h : ShortShared4.LiveInPos d hd) :
    ∃ K : MSAConsts d, BoundsK MSATab.tabQ K ∧
      ∀ x : FPTASInput, x.Admissible (d + 1) → 1 ≤ x.m →
        |((coreOf MSATab.tabQ K x : ℚ) : ℝ) / Z x.graph (lamc d) Finset.univ - 1| ≤
          1 / (x.m : ℝ) := by
  obtain ⟨r, tab, Km, C, a, CJ, tp, hVQ⟩ := MSATab.tab_uadat_tabQ hd h
  have hB := MSA.N.hyb_body hd tab MSATab.tabQ tp hVQ
  obtain ⟨K, -, hAcc, hBd⟩ := MSA.N.acc_kit hd MSATab.tabQ tab tp hB
  exact ⟨K, hBd, coreOf_accuracy MSATab.tabQ K hBd.1 hBd.2.1 hAcc⟩

/-! ## The headline -/

/-- **Milestone A from the readout alone.** -/
theorem milestoneA_of_readout
    (read : ∀ d, ∀ hd : 2 ≤ d, ∃ (m : ℕ) (Qd : AH.Quadrature d m),
      ShortShared4.HReadPosStmt d hd Qd) :
    MilestoneAHeadline κA pureFixed mirrorFixed := by
  intro Δ hΔ
  have hd : 2 ≤ Δ - 1 := by omega
  have he : Δ - 1 + 1 = Δ := by omega
  obtain ⟨m, Qd, hR⟩ := read (Δ - 1) hd
  have hPos := ShortShared4.liveInPos_of_sibRest_readPos hd Qd (SCClkSib.sibRest_uncond hd) hR
  obtain ⟨K, hBd, hAcc⟩ := fixed_accuracy hd hPos
  obtain ⟨Ct, hT⟩ := MSA.N.coreM_time_proof _ (kitQ_ok (Δ - 1)) K hBd
  refine ⟨K, (Polynomial.X + Polynomial.C 2) ^ Ct, ?_⟩
  rw [mirrorFixed_eq]
  refine ⟨MSA.N.coreM_val _ (kitQ_ok (Δ - 1)) K, ?_, ?_⟩
  · intro x hx hm
    exact hAcc x (by rw [he]; exact hx) hm
  · intro x
    rw [polyPow_eval]
    exact hT x

end CritFPTAS.MilestoneAAsm
