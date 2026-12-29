import CritFPTAS.CA1V2_P16_alt_agyR2_Kernel
import CritFPTAS.CA1V2_P7_alt_agy_Cuts
import CritFPTAS.CA1V2_P15_Base
import CritFPTAS.GeomG2Final
import CritFPTAS.GeomG37Final
import CritFPTAS.SCLevelsFinal
import CritFPTAS.SCCutsPreFinal

/-!
# CA-1 v2, P16 (`altAgyR2`). Unconditional `(K6)` `Narm = 1`, `Paid1` algebra, and concrete demand envelopes

Closes two critical pieces of the concrete `D8` R2/Peel chain:
1. **Unconditional `Narm = 1` for `(K6)` short non-`.z4` rows** (`slot_arm_card_le_one`,
   `entryTotal_short_nonz4_le_k6_uncond`): eliminates ALL extra `Balanced`/`IsRealize`/`Narm`
   hypotheses from `entryTotal_short_nonz4_le_k6` using `P15.chosen_adj`, `P7.altAgy.slot_geom`,
   `P7.altAgy.arm_inj_and_mem`, and `P7.altAgy.cutC_S_empty`.
2. **General `Paid1` algebra** (`paid1_of_sq_sum`, `paid1_of_schur_Wone`, `paid1_of_KnR2`,
   `paid1_combine_fin`): turns any square-summable demand / witness / graph-shortcut / kernel-smoothed
   vector into a single `altNamed.Paid1` class-1 envelope.
3. **Concrete `zN5`/`IsGeoMap`/`Paid1` bridges** (`zN5_le_scoreB26`, `geodesic_isGeoMap`,
   `bWall_paid1`, `g2_concrete`, `bG2_paid1`, `paid1_of_g3_un`, `paid1_of_g3_sh`,
   `paid1_of_g7_loop`, `paid1_of_g7_long`): wires `SCB25.target_pi_count_rObs`, `GeomG2.g2`,
   and `GeomG37.{g3_second_un, g3_second_sh, g7_loop, g7_long}` directly into `Paid1`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D8 P7 P16 Predict altNamed altAgy
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 400000
set_option maxRecDepth 2048

/-! ## 1. Unconditional `Narm = 1` and `(K6)` short non-`.z4` bound -/

section UncondK6
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)

/-- Every physical label returned by `D6.physical` has time index `j ≤ x.t`. -/
theorem d6_physical_pos_le (w : Word d x.t) (i : D6.Index d x.t) {j : ℕ} {s : Fin d}
    (hphys : D6.physical x w i = some (j, s)) : j ≤ x.t := by
  cases i with
  | inr q =>
    simp only [D6.physical, Option.some.injEq, Prod.mk.injEq] at hphys
    rw [← hphys.1]
    exact Nat.le_of_lt_succ q.1.isLt
  | inl win =>
    simp only [D6.physical, D6.request] at hphys
    split_ifs at hphys with hc
    · cases hfin : D6.atFin d (win.2.2.2.val % (d + 2)) with
      | none => simp [hfin] at hphys
      | some k =>
        simp only [hfin, Option.bind_some] at hphys
        split_ifs at hphys
        simp only [Option.some.injEq, Prod.mk.injEq] at hphys
        omega

/-- Whenever `(D8.slot x w i n).c.S = ∅`, the tree `T0D` is a leaf and has no internal nodes. -/
theorem slot_nodes_empty_of_S_empty (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ)
    (hS : (D8.slot x w i n).c.S = ∅) :
    SC.Proj.nodes (D8.T0D (D8.slot x w i n)) = ∅ := by
  have hleaf : D8.T0D (D8.slot x w i n) = PTree.leaf := by
    unfold D8.T0D CompT11.layT
    simp [CompT11.treeOf, hS]
  rw [hleaf]
  rfl

include hd in
/-- Trivial slot regimes (`n = 0`, no physical label, no slot root, or `weight = 1`) all have
`SC.Proj.nodes (D8.T0D (D8.slot x w i n)) = ∅`. -/
theorem slot_nodes_empty_of_trivial (w : Word d x.t) (i : D6.Index d x.t) (n : ℕ)
    (htriv : n = 0 ∨ D6.physical x w i = none ∨
      ∃ j s, D6.physical x w i = some (j, s) ∧
        (D4.slotRoot x w j s = none ∨ D6.weight x w i (some (j, s)) = 1)) :
    SC.Proj.nodes (D8.T0D (D8.slot x w i n)) = ∅ := by
  apply slot_nodes_empty_of_S_empty x w i n
  have hDc : (D8.slot x w i n).c =
      D8.cutC x.P (SCLevels.truncCut (D6.cut x w i (D6.physical x w i)) n) := rfl
  rw [hDc]
  apply P7.altAgy.cutC_S_empty x hd
  rcases htriv with rfl | hnone | ⟨j, s, hphys, htr⟩
  · ext γ; simp [SCLevels.truncCut]
  · rw [hnone]; ext γ; simp [D6.cut, D6.pin, SCLevels.truncCut]
  · rw [hphys]
    have hw1 : D6.weight x w i (some (j, s)) = 1 := by
      rcases htr with hroot | hw1
      · simp [D6.weight, hroot]
      · exact hw1
    ext γ; simp [D6.cut, hw1, D6.pin, SCLevels.truncCut]

include hd in
/-- **Unconditional `Narm = 1`**: for EVERY slot `(i, n)` and every target arm `leg`, at most one
internal tree node of `T0D (D8.slot x w i n)` realizes `D8.arm x D z = some leg`. -/
theorem slot_arm_card_le_one (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (i : D6.Index d x.t) (n : ℕ) (leg : List ℕ) :
    ((SC.Proj.nodes (D8.T0D (D8.slot x w i n))).filter
      fun z => D8.arm x (D8.slot x w i n) z = some leg).card ≤ 1 := by
  by_cases hn : n = 0
  · rw [slot_nodes_empty_of_trivial hd x w i n (Or.inl hn)]; simp
  cases hphys : D6.physical x w i with
  | none =>
    rw [slot_nodes_empty_of_trivial hd x w i n (Or.inr (Or.inl hphys))]; simp
  | some js =>
    rcases js with ⟨j, s⟩
    cases hroot : D4.slotRoot x w j s with
    | none =>
      rw [slot_nodes_empty_of_trivial hd x w i n (Or.inr (Or.inr ⟨j, s, hphys, Or.inl hroot⟩))]; simp
    | some u =>
      by_cases hw1 : D6.weight x w i (some (j, s)) = 1
      · rw [slot_nodes_empty_of_trivial hd x w i n
          (Or.inr (Or.inr ⟨j, s, hphys, Or.inr hw1⟩))]; simp
      · have hjle := d6_physical_pos_le x w i hphys
        have hadj : x.P.GS.Adj (D6.vertex x w j) u :=
          (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
        obtain ⟨hDu, hcut, _, _, hreal⟩ :=
          P7.altAgy.slot_geom x w hd i hphys hroot hadj hw1 (n := n) (by omega)
        have hinj := (P7.altAgy.arm_inj_and_mem x w hDu hroot (hDu ▸ hadj) hcut).2
        refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
        obtain ⟨hz₁N, hz₁A⟩ := mem_filter.mp hz₁
        obtain ⟨hz₂N, hz₂A⟩ := mem_filter.mp hz₂
        have hlab₁ : (CompT11.layLab (D8.slot x w i n).c z₁).isSome := hreal.1 z₁ hz₁N
        have hlab₂ : (CompT11.layLab (D8.slot x w i n).c z₂).isSome := hreal.1 z₂ hz₂N
        exact hinj ⟨mem_union_left _ hz₁N, hlab₁⟩ ⟨mem_union_left _ hz₂N, hlab₂⟩
          (hz₁A.trans hz₂A.symm)

/-- **Unconditional `(K6)` bound on `unitAtDepth`** for every `.phys`, `.aux`, or `.mat` row
at `s = none` and `η.1 ∈ indepSets x.P.G x.P.S` (with `Narm = 1` discharged unconditionally). -/
theorem unitAtDepth_short_nonz4_le_k6_uncond (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (η : D6.Sample L₀ p x)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (i : D6.Index d x.t) (n : ℕ) :
    ‖altAgy.unitAtDepth L₀ p x w η I r i n none‖ ≤
      2 * altAgy.outputConst d * D0.reserve hd ε h *
        SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
          ((D4.mainLeg r).length - 2 : ℕ)) := by
  set M_k6 : ℝ := D0.reserve hd ε h *
    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
      ((D4.mainLeg r).length - 2 : ℕ))
  have hM_nn : 0 ≤ M_k6 := mul_nonneg (D0.reserve_pos hd h).le (SC.Proj.dpow_nonneg _ _)
  have hRHS_eq : 2 * altAgy.outputConst d * D0.reserve hd ε h *
      SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
        ((D4.mainLeg r).length - 2 : ℕ)) = 2 * altAgy.outputConst d * M_k6 := by
    unfold M_k6; ring
  rw [hRHS_eq]
  have hRHS_nn : 0 ≤ 2 * altAgy.outputConst d * M_k6 :=
    mul_nonneg (mul_nonneg (by norm_num) (altAgy.outputConst_nonneg d)) hM_nn
  have hzero_case (hN : SC.Proj.nodes (D8.T0D (D8.slot x w i n)) = ∅) :
      ‖altAgy.unitAtDepth L₀ p x w η I r i n none‖ ≤ 2 * altAgy.outputConst d * M_k6 := by
    have hmatch : altAgy.unitAtDepth L₀ p x w η I r i n none = 0 := by
      rcases hch with h1 | h1 | h1 <;>
        simp [altAgy.unitAtDepth, h1, D8.layout, hN]
    rw [hmatch, norm_zero]
    exact hRHS_nn
  by_cases hn : n = 0
  · exact hzero_case (slot_nodes_empty_of_trivial hd x w i n (Or.inl hn))
  cases hphys : D6.physical x w i with
  | none => exact hzero_case (slot_nodes_empty_of_trivial hd x w i n (Or.inr (Or.inl hphys)))
  | some js =>
    rcases js with ⟨j, s⟩
    cases hroot : D4.slotRoot x w j s with
    | none =>
      exact hzero_case (slot_nodes_empty_of_trivial hd x w i n
        (Or.inr (Or.inr ⟨j, s, hphys, Or.inl hroot⟩)))
    | some u =>
      by_cases hw1 : D6.weight x w i (some (j, s)) = 1
      · exact hzero_case (slot_nodes_empty_of_trivial hd x w i n
          (Or.inr (Or.inr ⟨j, s, hphys, Or.inr hw1⟩)))
      · have hjle := d6_physical_pos_le x w i hphys
        have hadj : x.P.GS.Adj (D6.vertex x w j) u :=
          (P15.chosen_adj x ht w hw (j, s) u hroot hjle).1
        obtain ⟨_, _, _, hbal, hR⟩ :=
          P7.altAgy.slot_geom x w hd i hphys hroot hadj hw1 (n := n) (by omega)
        have hcard := slot_arm_card_le_one hd x ht w hw i n (D4.mainLeg r)
        have h1 := altAgy.unitAtDepth_short_norm_le hd Q ε h p x w η I r hch i n none hM_nn
          fun z _ hzA g pm => by
            have hzlen : z.length = (D4.mainLeg r).length - 2 := by
              have := arm_length_eq x (D8.slot x w i n) hzA
              omega
            change ‖altAgy.heatCoef hd Q ε h p x (D8.slot x w i n) none _ η.1 g z pm‖ ≤ M_k6
            simpa only [M_k6, hzlen] using
              heatCoef_none_le_k6 hd Q ε h p x (D8.slot x w i n) hbal hR _ hη g z pm
        dsimp only at h1
        have hcard_r : (((SC.Proj.nodes (D8.layout x K₀ (D8.slot x w i n) none)).filter
            fun z => D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r)).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        have halt : (if r.alt.isSome then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
        refine h1.trans ?_
        calc _ ≤ (1 : ℝ) * (2 * (altAgy.outputConst d * M_k6)) :=
              mul_le_mul hcard_r (mul_le_mul_of_nonneg_right halt
                (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn))
                (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (altAgy.outputConst_nonneg d) hM_nn))
                zero_le_one
          _ = 2 * altAgy.outputConst d * M_k6 := by ring

/-- **Unconditional `(K6)` bound on `entryTotal`** for every non-`.z4` `.phys`, `.aux`, or `.mat`
entry at `η.1 ∈ indepSets x.P.G x.P.S`, using unified continuation price `thetaR2`. -/
theorem entryTotal_short_nonz4_le_k6_uncond (ht : 1 ≤ x.t) (w : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (c : List (Part d x.t))
    (η : D6.Sample L₀ p x) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (v : ℂ) (B : P7.Occ x c → D8.Mask d) (occ : P7.Occ x c)
    (hch : ((P7.ordered x c).get occ).2.1.ch = .phys ∨
      ((P7.ordered x c).get occ).2.1.ch = .aux ∨
      ((P7.ordered x c).get occ).2.1.ch = .mat)
    (hz : ((P7.ordered x c).get occ).2.1.term ≠ .z4) :
    let e := (P7.ordered x c).get occ
    ‖altAgy.entryTotal L₀ p x w c hd η v B occ‖ ≤
      4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
        thetaR2 hd ε ^ ((D4.mainLeg e.2.1).length - 2) := by
  dsimp only
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hna : occ ∉ P7.activeReaders L₀ p x w c hd
      (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)) := by
    classical
    intro hm
    exact hz (mem_filter.mp hm).2.2.1
  rw [altAgy.entryTotal, if_neg hna, mul_one]
  set e := (P7.ordered x c).get occ
  have hRHS_nn : 0 ≤ 4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
      thetaR2 hd ε ^ ((D4.mainLeg e.2.1).length - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd']))
      (altAgy.outputConst_nonneg d)) (D0.reserve_pos hd h).le)
      (pow_nonneg (thetaR2_pos hd ε).le _)
  cases hi : D6.index x e.1 e.2 with
  | none =>
    simp only [altAgy.unitFixedRow, hi, norm_zero]
    exact hRHS_nn
  | some i =>
    set M := 2 * altAgy.outputConst d * D0.reserve hd ε h *
      SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
        ((D4.mainLeg e.2.1).length - 2 : ℕ))
    have hM_nn : 0 ≤ M :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (altAgy.outputConst_nonneg d))
        (D0.reserve_pos hd h).le) (SC.Proj.dpow_nonneg _ _)
    have hfix := altAgy.unitFixedRow_short_norm_le hd Q ε h p x w η e hch hz hi hM_nn
      (fun n => unitAtDepth_short_nonz4_le_k6_uncond hd Q ε h p x ht w hw η hη e.1 e.2.1 hch i n)
    have hst : (if e.2.1.term = .static then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
    have hrate := k6Rate_le_thetaR2 hd ε h ((D4.mainLeg e.2.1).length - 2)
    have h1 : ‖altAgy.unitFixedRow L₀ p x w hd η e‖ ≤ ((d : ℝ) - 1) * (2 * M) :=
      hfix.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hst hM_nn)
        (by linarith only [hd']))
    refine h1.trans ?_
    calc ((d : ℝ) - 1) * (2 * M)
        = 4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
            SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) *
              ((D4.mainLeg e.2.1).length - 2 : ℕ)) := by unfold M; ring
      _ ≤ 4 * ((d : ℝ) - 1) * altAgy.outputConst d * D0.reserve hd ε h *
            thetaR2 hd ε ^ ((D4.mainLeg e.2.1).length - 2) :=
          mul_le_mul_of_nonneg_left hrate
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hd']))
              (altAgy.outputConst_nonneg d)) (D0.reserve_pos hd h).le)

end UncondK6

/-! ## 2. General `Paid1` algebra (normalization, Schur, kernel smoothing, finite combination) -/

section Paid1Algebra
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "C₀" => (D0.obstacle hd ε)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

/-- Rescale any nonnegative square-summable vector `b` with `∑ b² ≤ C * scoreB26` (`C > 0`)
into a normalized `altNamed.Paid1` envelope. -/
theorem paid1_of_sq_sum (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    {b : Fin x.t → ℝ} {C : ℝ} (hC : 0 < C) (hb0 : ∀ j, 0 ≤ b j)
    (hsq : ∑ j, b j ^ 2 ≤ C * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a) :
    altNamed.Paid1 hd Q ε h p x w η a (fun j => b j / Real.sqrt C) := by
  refine ⟨fun j => div_nonneg (hb0 j) (Real.sqrt_nonneg C), ?_⟩
  have hdiv : ∀ j, (b j / Real.sqrt C) ^ 2 = b j ^ 2 / C := fun j => by
    rw [div_pow, Real.sq_sqrt hC.le]
  simp_rw [hdiv]
  rw [← Finset.sum_div, div_le_iff₀ hC, mul_comm]
  exact hsq

/-- Any Schur-bounded nonnegative matrix `M` applied to `altNamed.Wone` produces a normalized
`Paid1` envelope (absorbing arbitrary graph-shortcut operators without 1D locality). -/
theorem paid1_of_schur_Wone (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (M : Fin x.t → Fin x.t → ℝ) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hM : ∀ j i, 0 ≤ M j i) (hrow : ∀ j, ∑ i, M j i ≤ R) (hcol : ∀ i, ∑ j, M j i ≤ C) :
    altNamed.Paid1 hd Q ε h p x w η a
      (fun j => (∑ i, M j i * altNamed.Wone hd Q ε h p x w η i) /
        Real.sqrt (R * C * D0.envelope hd ε h)) := by
  have hE : 0 < D0.envelope hd ε h := D0.envelope_pos hd ε h
  have hRC : 0 < R * C * D0.envelope hd ε h := mul_pos (mul_pos hR hC) hE
  refine paid1_of_sq_sum hd Q ε h p x w η a hRC
    (fun j => sum_nonneg fun i _ => mul_nonneg (hM j i) (altNamed.Wone_nonneg hd Q ε h p x w η i)) ?_
  have hs := Envelope.schur M (altNamed.Wone hd Q ε h p x w η) hR.le hC.le hM
    (altNamed.Wone_nonneg hd Q ε h p x w η) hrow hcol
  have he := altNamed.envelope_paid hd Q ε h p x ht w hw η a
  calc ∑ j, (∑ i, M j i * altNamed.Wone hd Q ε h p x w η i) ^ 2
      ≤ R * C * ∑ i, altNamed.Wone hd Q ε h p x w η i ^ 2 := hs
    _ ≤ R * C * (D0.envelope hd ε h * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a) :=
        mul_le_mul_of_nonneg_left he (mul_pos hR hC).le
    _ = R * C * D0.envelope hd ε h * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by ring

/-- Smoothing any `Paid1` envelope `b` by the unified kernel `KnR2 (1 / 2) G` stays `Paid1`
after dividing by `boundR2 hd ε (1 / 2) G`. -/
theorem paid1_of_KnR2 (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    (G : ℕ) {b : Fin x.t → ℝ} (hb : altNamed.Paid1 hd Q ε h p x w η a b) :
    altNamed.Paid1 hd Q ε h p x w η a
      (fun j => (∑ i, KnR2 hd Q ε h p x (1 / 2) G j i * b i) / boundR2 hd ε (1 / 2) G) := by
  have hth0 := (thetaR2_pos hd ε).le
  have hth1 := thetaR2_lt_one hd ε h
  have hBpos : 0 < boundR2 hd ε (1 / 2) G := by
    rw [boundR2_half]
    have h1 : 0 < 1 - thetaR2 hd ε := by linarith only [hth1]
    positivity
  have hpaid := paid1_of_sq_sum hd Q ε h p x w η a
    (b := fun j => ∑ i, KnR2 hd Q ε h p x (1 / 2) G j i * b i) (sq_pos_of_pos hBpos)
    (fun j => sum_nonneg fun i _ =>
      mul_nonneg (altNamed.kernel_nonneg (by norm_num) hth0 j i) (hb.1 i)) (by
        have hs := Envelope.schur (KnR2 hd Q ε h p x (1 / 2) G) b hBpos.le hBpos.le
          (fun j i => altNamed.kernel_nonneg (by norm_num) hth0 j i) hb.1
          (fun j => altNamed.kernel_row_le (by norm_num) (by norm_num) hth0 hth1 j)
          (fun i => altNamed.kernel_col_le (by norm_num) (by norm_num) hth0 hth1 i)
        rw [← sq] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)))
  simpa only [Real.sqrt_sq hBpos.le] using hpaid

/-- Combine any `k` (`1 ≤ k`) `Paid1` envelopes into one `Paid1` envelope, losing `√k`. -/
theorem paid1_combine_fin (w : Word d x.t) (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    {k : ℕ} (hk : 1 ≤ k) (bs : Fin k → Fin x.t → ℝ)
    (hbs : ∀ r, altNamed.Paid1 hd Q ε h p x w η a (bs r)) :
    ∃ b : Fin x.t → ℝ, altNamed.Paid1 hd Q ε h p x w η a b ∧
      ∀ r j, bs r j ≤ Real.sqrt k * b j := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let b : Fin x.t → ℝ := fun j => Real.sqrt ((∑ r : Fin k, bs r j ^ 2) / (k : ℝ))
  have hnn (j : Fin x.t) : 0 ≤ (∑ r : Fin k, bs r j ^ 2) / (k : ℝ) :=
    div_nonneg (sum_nonneg fun r _ => sq_nonneg _) hkpos.le
  refine ⟨b, ⟨fun j => Real.sqrt_nonneg _, ?_⟩, fun r j => ?_⟩
  · have hsq (j : Fin x.t) : b j ^ 2 = (∑ r : Fin k, bs r j ^ 2) / (k : ℝ) := Real.sq_sqrt (hnn j)
    simp_rw [hsq]
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hkpos]
    calc ∑ r : Fin k, ∑ j : Fin x.t, bs r j ^ 2
        ≤ ∑ _r : Fin k, scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
          sum_le_sum fun r _ => (hbs r).2
      _ = scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a * (k : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · have hsq_le : bs r j ^ 2 ≤ (Real.sqrt k * b j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hkpos.le, Real.sq_sqrt (hnn j), mul_div_cancel₀ _ hkpos.ne']
      exact single_le_sum (f := fun s : Fin k => bs s j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Paid1Algebra

/-! ## 3. Concrete `zN5`/`IsGeoMap`/`Paid1` bridges for walls, `(G2)`, `(G3)`, and `(G7)` -/

section ConcreteEnvelopes
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (D6.hidden x L₀ p)
local notation "C₀" => (D0.obstacle hd ε)
local notation "f₀" => (altAgy.euStatic hd Q ε h p x)

/-- `SCLevels.zN5` on the bare backbone is dominated by `scoreB26`. -/
theorem zN5_le_scoreB26 (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    SCLevels.zN5 x.P.GS d (SCLevels.bbList (SCB25.bareVtx x.P w) x.t) ≤
      scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by
  obtain ⟨_, hbbList⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  rw [hvtx, hbbList]
  have hz5 : SCLevels.zN5 x.P.GS d (SCGreen.barePath x.P w).reverse ≤
      Probe2A5.zWord x.P (D0.path hd ε) w :=
    D0.path_N5 hd ε x.V x.P.GS x.P.GS_degree_le (SCGreen.barePath x.P w).reverse
  exact hz5.trans (zWord_le_scoreB26 hd Q ε h p x w η a)

private lemma walk_support_props {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      p.support.head? = some u ∧ p.support.getLast? = some v ∧ p.support.IsChain G.Adj
  | _, _, .nil => ⟨rfl, rfl, List.isChain_singleton _⟩
  | u, v, .cons (v := w) huv q => by
      obtain ⟨hh, hl, hc⟩ := walk_support_props q
      refine ⟨rfl, ?_, ?_⟩
      · have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
        rw [SimpleGraph.Walk.support_cons, List.getLast?_cons_of_ne_nil hne]
        exact hl
      · rw [SimpleGraph.Walk.support_cons]
        cases hsup : q.support with
        | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil q)
        | cons a rest =>
          rw [hsup] at hh hc
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact List.isChain_cons_cons.mpr ⟨huv, hc⟩

/-- `D8.geodesic x` is a genuine `SCShort.IsGeoMap x.P.GS`. -/
theorem geodesic_isGeoMap : SCShort.IsGeoMap x.P.GS (D8.geodesic x) := by
  intro u v hreach
  obtain ⟨w, hwlen⟩ := hreach.exists_walk_length_eq_edist
  let p_walk := w.bypass
  have hp_len_le : p_walk.length ≤ w.length := SimpleGraph.Walk.length_bypass_le_length w
  have hp_edist_le : x.P.GS.edist u v ≤ (p_walk.length : ℕ∞) := SimpleGraph.edist_le p_walk
  have hp_edist : (p_walk.length : ℕ∞) = x.P.GS.edist u v :=
    le_antisymm (hwlen ▸ Nat.cast_le.mpr hp_len_le) hp_edist_le
  obtain ⟨hsh, hsl, hsc⟩ := walk_support_props p_walk
  have hmem_pl : p_walk.support ∈ Walks.pl x.P.GS u v := by
    rw [Walks.mem_pl]
    exact ⟨hsh, hsl, w.bypass_isPath.support_nodup, hsc⟩
  have hex : ∃ A ∈ (Walks.pl x.P.GS u v).toList,
      decide (((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v) = true := by
    refine ⟨p_walk.support, Finset.mem_toList.mpr hmem_pl, ?_⟩
    rw [decide_eq_true_eq, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    exact hp_edist
  cases hfind : (Walks.pl x.P.GS u v).toList.find?
      (fun A => decide (((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v)) with
  | none =>
    obtain ⟨A, hA, hdec⟩ := hex
    have hnone := List.find?_eq_none.mp hfind A hA
    rw [hdec] at hnone
    exact absurd hnone (by decide)
  | some A =>
    have hA_mem : A ∈ Walks.pl x.P.GS u v := Finset.mem_toList.mp (List.mem_of_find?_eq_some hfind)
    have hA_dec : decide (((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v) = true :=
      List.find?_some (p := fun B : List x.V => decide (((B.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v)) hfind
    have hA_len : ((A.length - 1 : ℕ) : ℕ∞) = x.P.GS.edist u v := of_decide_eq_true hA_dec
    obtain ⟨hhead, hlast, hnodup, hchain⟩ := Walks.mem_pl.mp hA_mem
    have hgeo : D8.geodesic x u v = A := by unfold D8.geodesic; rw [hfind]; rfl
    rw [hgeo]
    exact ⟨⟨Walks.ne_nil_of_head hhead, hchain⟩, hhead, hlast, hA_len, hnodup⟩

/-- Normalized `Paid1` indicator paying every permanent wall site `(Fin.rev j).val ∈ permBare x.P w`. -/
def bWall (w : Word d x.t) (j : Fin x.t) : ℝ :=
  if (Fin.rev j).val ∈ permBare x.P w then 1 / Real.sqrt (SCB25.cPiB25 d) else 0

lemma cPiB25_pos (d : ℕ) : 0 < SCB25.cPiB25 d := by
  unfold SCB25.cPiB25
  exact_mod_cast (show 0 < 2 + SCB25.piCountC d by omega)

theorem bWall_paid1 (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) :
    altNamed.Paid1 hd Q ε h p x w η a (bWall x w) := by
  have hC := cPiB25_pos d
  have hE := SCB25.scoreB26_ge K₀ x.P X₀ (pay hd Q ε h p x f₀)
    (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a
  have hPi : ((permBare x.P w).card : ℝ) ≤
      SCB25.cPiB25 d * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
    (SCB25.target_pi_count_rObs (by omega) x.P w hw).2.2 _ hE
  refine ⟨fun j => by unfold bWall; split_ifs <;> positivity, ?_⟩
  have hsq : ∀ j : Fin x.t, bWall x w j ^ 2 =
      if (Fin.rev j).val ∈ permBare x.P w then (SCB25.cPiB25 d)⁻¹ else 0 := fun j => by
    unfold bWall
    split_ifs
    · rw [one_div, inv_pow, Real.sq_sqrt hC.le]
    · simp
  simp_rw [hsq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (univ.filter fun j : Fin x.t => (Fin.rev j).val ∈ permBare x.P w).card ≤
      (permBare x.P w).card := by
    have hinj : Set.InjOn (fun j : Fin x.t => (Fin.rev j).val)
        ((univ.filter fun j : Fin x.t => (Fin.rev j).val ∈ permBare x.P w) : Set (Fin x.t)) :=
      fun j₁ _ j₂ _ he => Fin.rev_injective (Fin.ext he)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card fun n hn => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp hj).2
  have hcard_r : ((univ.filter fun j : Fin x.t => (Fin.rev j).val ∈ permBare x.P w).card : ℝ) ≤
      (permBare x.P w).card := by exact_mod_cast hcard
  calc _ ≤ ((permBare x.P w).card : ℝ) * (SCB25.cPiB25 d)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_r (inv_nonneg.mpr hC.le)
    _ ≤ (SCB25.cPiB25 d * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a) *
          (SCB25.cPiB25 d)⁻¹ := mul_le_mul_of_nonneg_right hPi (inv_nonneg.mpr hC.le)
    _ = scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a := by field_simp [hC.ne']

include hd in
/-- Concrete `(G2)` instantiation at `D0` parameters (`LVN5Stmt` and `LVN6Stmt` discharged
unconditionally via `SCLevels.lv_n5` + `SCCutsPre.p4` and `SCLevels.lv_n6`). -/
theorem g2_concrete (Cm Cdisp C0 : ℕ) (hCm : 1 ≤ Cm) :
    SCShort.G2Iface d Cm Cdisp C0 :=
  GeomG2.g2 hd Cm Cdisp C0 hCm (SCLevels.lv_n5 hd (SCCutsPre.p4 hd)) (SCLevels.lv_n6 hd)

/-- Concrete `(G2)` `Paid1` envelope from the third bound of `g2_concrete` and `zN5_le_scoreB26`. -/
theorem bG2_paid1 (Cm Cdisp C0 : ℕ) (hCm : 1 ≤ Cm)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ (g2_concrete hd Cm Cdisp C0 hCm).choose)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (Rmax : ℕ) :
    let hspec := ((g2_concrete hd Cm Cdisp C0 hCm).choose_spec.2 δ hδ0 hδle)
    let κ := hspec.choose
    let C := hspec.choose_spec.choose
    let raw : Fin x.t → ℝ := fun j =>
      ∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
        ∑ o ∈ range (x.t + 1),
          SCShort.witMassK x.P.GS (SCB25.bareVtx x.P w) x.t d Cm Cdisp C0
            (D8.geodesic x) δ (Fin.rev j).val o r
    altNamed.Paid1 hd Q ε h p x w η a (fun j => raw j / Real.sqrt (C + 1)) := by
  dsimp only
  set hspec := ((g2_concrete hd Cm Cdisp C0 hCm).choose_spec.2 δ hδ0 hδle)
  set κ := hspec.choose
  set C := hspec.choose_spec.choose
  have hC0 : 0 ≤ C := hspec.choose_spec.choose_spec.2.1
  have hC1 : 0 < C + 1 := by linarith only [hC0]
  have hraw0 : ∀ j : Fin x.t, 0 ≤ ∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
      ∑ o ∈ range (x.t + 1),
        SCShort.witMassK x.P.GS (SCB25.bareVtx x.P w) x.t d Cm Cdisp C0
          (D8.geodesic x) δ (Fin.rev j).val o r := fun j =>
    sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le (sum_nonneg fun o _ => by
      unfold SCShort.witMassK; split_ifs <;> positivity)
  refine paid1_of_sq_sum hd Q ε h p x w η a hC1 hraw0 ?_
  obtain ⟨hbb, _⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  have hbb' : SCLevels.IsBackbone x.P.GS (SCB25.bareVtx x.P w) x.t := hvtx ▸ hbb
  have h3 := (hspec.choose_spec.choose_spec.2.2 x.V x.P.GS x.P.GS_degree_le
    (SCB25.bareVtx x.P w) x.t hbb' (D8.geodesic x) (geodesic_isGeoMap x)).2.2 Rmax
  let gRow : ℕ → ℝ := fun i =>
    (∑ r ∈ Icc 1 Rmax, Real.exp (κ * (r : ℝ)) *
      ∑ o ∈ range (x.t + 1),
        SCShort.witMassK x.P.GS (SCB25.bareVtx x.P w) x.t d Cm Cdisp C0
          (D8.geodesic x) δ i o r) ^ 2
  have hrev : (∑ j : Fin x.t, gRow (Fin.rev j).val) ≤ ∑ i ∈ range (x.t + 1), gRow i := by
    have h1 : (∑ j : Fin x.t, gRow (Fin.rev j).val) = ∑ i : Fin x.t, gRow i.val :=
      Equiv.sum_comp Fin.revPerm (fun i : Fin x.t => gRow i.val)
    rw [h1, ← Fin.sum_univ_eq_sum_range gRow (x.t + 1), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hnn : 0 ≤ gRow x.t := sq_nonneg _
    linarith only [hnn]
  have hz5 := zN5_le_scoreB26 hd Q ε h p x w hw η a
  have hscore0 : 0 ≤ scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
    zero_le_one.trans (scoreB26_ge_one K₀ x.P X₀ (pay hd Q ε h p x f₀)
      (fun w _ _ a => altAgy.euStatic_nonneg hd Q ε h p x w a _) (obstacle_ge hd ε) w η a)
  change (∑ j : Fin x.t, gRow (Fin.rev j).val) ≤
    (C + 1) * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a
  rcases hC0.eq_or_lt with hCzero | hCpos
  · have hsum_le0 : ∑ i ∈ range (x.t + 1), gRow i ≤ 0 := by
      have h3' : ∑ i ∈ range (x.t + 1), gRow i ≤ C * _ := h3
      rw [← hCzero, zero_mul] at h3'
      exact h3'
    exact (hrev.trans hsum_le0).trans (mul_nonneg hC1.le hscore0)
  · have hsum_nn : 0 ≤ ∑ i ∈ range (x.t + 1), gRow i := sum_nonneg fun _ _ => sq_nonneg _
    have hz5_nn : 0 ≤ SCLevels.zN5 x.P.GS d (SCLevels.bbList (SCB25.bareVtx x.P w) x.t) :=
      nonneg_of_mul_nonneg_right (hsum_nn.trans h3) hCpos
    calc (∑ j : Fin x.t, gRow (Fin.rev j).val)
        ≤ ∑ i ∈ range (x.t + 1), gRow i := hrev
      _ ≤ C * SCLevels.zN5 x.P.GS d (SCLevels.bbList (SCB25.bareVtx x.P w) x.t) := h3
      _ ≤ (C + 1) * SCLevels.zN5 x.P.GS d (SCLevels.bbList (SCB25.bareVtx x.P w) x.t) :=
          mul_le_mul_of_nonneg_right (by linarith only) hz5_nn
      _ ≤ (C + 1) * scoreB26 K₀ x.P X₀ (pay hd Q ε h p x f₀) C₀ w η a :=
          mul_le_mul_of_nonneg_left hz5 hC1.le

/-- Generic `(G3)`/`(G7)`-to-`Paid1` bridge: any nonnegative vector `v : Fin x.t → ℝ` whose square
sum is bounded by `C * GeomG2.zG x.P.GS d (bareVtx x.P w) x.t` (`0 < C`) yields a normalized
`altNamed.Paid1` envelope directly via `zN5_le_scoreB26`. -/
theorem paid1_of_zG_sq (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x)
    {v : Fin x.t → ℝ} {C : ℝ} (hC : 0 < C) (hv0 : ∀ j, 0 ≤ v j)
    (hsq : ∑ j, v j ^ 2 ≤ C * GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t) :
    altNamed.Paid1 hd Q ε h p x w η a (fun j => v j / Real.sqrt C) := by
  refine paid1_of_sq_sum hd Q ε h p x w η a hC hv0 ?_
  have hz := zN5_le_scoreB26 hd Q ε h p x w hw η a
  have hzg : GeomG2.zG x.P.GS d (SCB25.bareVtx x.P w) x.t =
      SCLevels.zN5 x.P.GS d (SCLevels.bbList (SCB25.bareVtx x.P w) x.t) := rfl
  rw [hzg] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left hz hC.le)

end ConcreteEnvelopes

end CritFPTAS.CA1V2J.P16.altAgyR2
end
