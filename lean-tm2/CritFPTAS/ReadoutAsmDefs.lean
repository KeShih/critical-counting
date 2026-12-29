import CritFPTAS.RD4LDefs
import CritFPTAS.KIDDefs
import CritFPTAS.RD14LDefs
import CritFPTAS.SCB25KDefs
import CritFPTAS.RD12LFinal
import CritFPTAS.RD13LFinal
import CritFPTAS.RD12LBridgeRD4
import CritFPTAS.AHM2v2Defs
import CritFPTAS.ScaleDampLemmas

/-!
# READOUT-ASM: definitions, local copies, INTERFACE-PENDING statements, field shapes (`ReadoutAsmDefs`)

Line READOUT-ASM (prefix `ReadoutAsm`), design report `reports/COMP-READOUTASM.md`; task READOUTASM of
`reports/COMPOSITION-PLAN.md` §3 (it contains T7 of `reports/INTERFACES.md` §4). Sorry-free: definitions,
`Prop`-valued statements and `rfl`-level shape lemmas only. The sorry nodes are in `ReadoutAsmNodes.lean`,
the target `ReadoutAsm.h_read` in `ReadoutAsm.lean`.

## Contents
* §1 the per-instance D6 constants `withHc` (check (i): only the retained cutoff `Hc` of `PhiConst2` grows
  with `n`; Φ itself does not read it, `phiB25V3_withHc` is `rfl`);
* §2 the order `RDConstLe` on readout constants, `RDConst.join`, and the split combinators
  `readoutHyp2On_of_split` (shared `rb₀, bexp₀, K`) and `readoutHyp2On_of_halves` (upward-closed halves);
* §3 the export `HReadStmt` and the INTERFACE-PENDING short half `ShortReadoutIface` (task T14, goal 3);
* §4 the local copy `KBDPhi3Iface` of the frozen skeleton target `SCB25.target_kbd_phi3` (`SCB25K.lean:155`);
* §5 the field bodies of `AH.RDHyps2` (`AHRDv2Model.lean:146`) without a producer vocabulary, the T7 shape
  lemmas `f_*` (field ⇒ shape, all 29) and the constructor `rdHyps2_of_shapes` (shapes ⇒ `RDHyps2`);
* §6 the concrete family (`Par`, `Instc`, `Inst`, `Fam`, the model `Fam.model` = `RD4L.model4` at
  `ext := SC.KID.extFull`, `Π = SCB25.piBare`) and the four owner Props `ConcreteA` … `ConcreteD`;
* §7 the long-half constants `Klong` and `rfl`-level glue (`hitsucc`, `locl`, `kbd` in `rv`).

## Named hypotheses introduced here (LOCAL_WORKFLOW §2.6)
* `ShortReadoutIface d hd Qd tS` — INTERFACE-PENDING, owner T14 / ShortRd (short paths `t < tS`).
* `KBDPhi3Iface d` — verbatim copy of the type of `SCB25.target_kbd_phi3` (frozen `scb25`).
* `ConcreteA F tS` (PHI-INST), `ConcreteB F tS` (KID-EXPAND), `ConcreteC F tS` (K-BD-VALS),
  `ConcreteD F tS` (STOPS-READ-INST): instance-level inputs on the concrete family `F` (plan §6).
* Atoms of `ConcreteA`: `CertVanish4` (CERT, v3 form of `d6phiDefs.lean:268`), `CiPCent` (P1 centring of
  the class-P static coefficients, `readout.md:62`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

/-! ## 1. The per-instance D6 constants -/

/-- `K` with the retained cutoff `Hc` replaced by `h` (check (i): `H = cutL CH n s ≤ Hc` grows with `n`). -/
def withHc (K : PhiConst2) (h : ℕ) : PhiConst2 := { K with Hc := h }

/-- `Ok` does not read `Hc` (`SCPhi2Const.lean:125`). -/
theorem withHc_ok (K : PhiConst2) (h : ℕ) : (withHc K h).Ok ↔ K.Ok := Iff.rfl

/-- `1 ≤ g` from `Ok` (`SCPhiPlace.lean:87`: `6 ≤ g`). -/
theorem one_le_g {K : PhiConst2} (hK : K.Ok) : 1 ≤ K.g := le_trans (by norm_num) hK.1.1

/-- The concrete Φ v3 (`SCB25KDefs.lean:554`) does not read `Hc` (definitional). -/
theorem phiB25V3_withHc {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (h : ℕ) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (Dp : V → ℝ) (rb bexp n : ℕ)
    (T : ℝ) :
    SCB25.phiB25V3 (withHc K h) P X Gn Vl Dp rb bexp n T = SCB25.phiB25V3 K P X Gn Vl Dp rb bexp n T :=
  rfl

/-- `RD4L.In4` is K-ID's `mkIn3Pi` at `Π = SCB25.piBare` (`rfl`; INTERFACES Comp1 C6). -/
theorem in4_eq {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) :
    RD4L.In4 K P X Gn Vl = SC.KID.mkIn3Pi K P X Gn Vl (SCB25.piBare P) := rfl

/-! ## 2. Readout constants: order, join, split combinators -/

/-- **`K'` is a weaker demand than `K`**: smaller radii and rates, larger bounds (every field of
`RDHyps2` and the hypothesis `ReadoutAdm` are monotone in this order; node `rdHyps2_mono`). -/
def RDConstLe (K K' : RDConst) : Prop :=
  K'.ρu ≤ K.ρu ∧ K'.ν ≤ K.ν ∧ K'.rv ≤ K.rv ∧ K.CB ≤ K'.CB ∧
  K.Clen ≤ K'.Clen ∧ K.Caux ≤ K'.Caux ∧ K.Creq ≤ K'.Creq ∧ K.Cball ≤ K'.Cball ∧
  K.Wmax ≤ K'.Wmax ∧ K.Bmax ≤ K'.Bmax ∧
  (∀ B, K'.ru B ≤ K.ru B ∧ K'.rz B ≤ K.rz B ∧ K'.rvv B ≤ K.rvv B ∧ K'.re B ≤ K.re B) ∧
  (∀ B C, K.CQs B C ≤ K'.CQs B C) ∧ K.Cε ≤ K'.Cε ∧
  (∀ b₀, K'.c19 b₀ ≤ K.c19 b₀ ∧ K.C19 b₀ ≤ K'.C19 b₀) ∧ K'.c26 ≤ K.c26 ∧ K.C26 ≤ K'.C26 ∧
  (∀ c₀, K.B10 c₀ ≤ K'.B10 c₀) ∧ (∀ c₀ B, K.C10 c₀ B ≤ K'.C10 c₀ B)

theorem rdConstLe_refl (K : RDConst) : RDConstLe K K :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, fun _ _ => le_rfl, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩,
    le_rfl, le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩

/-- `v = 1` lies in every tube of nonnegative radius (`InterpLog.lean:39`). -/
theorem one_mem_tube {r : ℝ} (hr : 0 ≤ r) : (1 : ℂ) ∈ InterpLog.tube r :=
  ⟨1, zero_le_one, le_rfl, by simpa using hr⟩

/-- The join of two readout constants (minimum of radii and rates, maximum of bounds). -/
def RDConst.join (K₁ K₂ : RDConst) : RDConst where
  ρu := min K₁.ρu K₂.ρu
  ν := min K₁.ν K₂.ν
  rv := min K₁.rv K₂.rv
  CB := max K₁.CB K₂.CB
  Clen := max K₁.Clen K₂.Clen
  Caux := max K₁.Caux K₂.Caux
  Creq := max K₁.Creq K₂.Creq
  Cball := max K₁.Cball K₂.Cball
  Wmax := max K₁.Wmax K₂.Wmax
  Bmax := max K₁.Bmax K₂.Bmax
  ru := fun B => min (K₁.ru B) (K₂.ru B)
  rz := fun B => min (K₁.rz B) (K₂.rz B)
  rvv := fun B => min (K₁.rvv B) (K₂.rvv B)
  re := fun B => min (K₁.re B) (K₂.re B)
  CQs := fun B C => max (K₁.CQs B C) (K₂.CQs B C)
  Cε := max K₁.Cε K₂.Cε
  c19 := fun b => min (K₁.c19 b) (K₂.c19 b)
  C19 := fun b => max (K₁.C19 b) (K₂.C19 b)
  c26 := min K₁.c26 K₂.c26
  C26 := max K₁.C26 K₂.C26
  B10 := fun c₀ => max (K₁.B10 c₀) (K₂.B10 c₀)
  C10 := fun c₀ B => max (K₁.C10 c₀ B) (K₂.C10 c₀ B)

theorem join_ok {K₁ K₂ : RDConst} (h₁ : K₁.Ok) (h₂ : K₂.Ok) : (RDConst.join K₁ K₂).Ok := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1, h1, i1, j1, k1, l1, m1⟩ := h₁
  obtain ⟨a2, b2, c2, d2, e2, f2, g2, h2, i2, j2, k2, l2, m2⟩ := h₂
  refine ⟨lt_min a1 a2, lt_min b1 b2, lt_min c1 c2, le_max_of_le_left d1, le_max_of_le_left e1,
    le_max_of_le_left f1, fun B => ?_, fun B C => le_max_of_le_left (h1 B C),
    le_max_of_le_left i1, fun b hb => ⟨lt_min (j1 b hb).1 (j2 b hb).1,
      le_max_of_le_left (j1 b hb).2⟩, lt_min k1 k2, le_max_of_le_left l1,
    fun c₀ B => le_max_of_le_left (m1 c₀ B)⟩
  obtain ⟨p1, q1, r1, s1, u1⟩ := g1 B
  obtain ⟨p2, q2, r2, s2, u2⟩ := g2 B
  exact ⟨lt_min p1 p2, lt_min q1 q2, (min_le_left _ _).trans r1, lt_min s1 s2, lt_min u1 u2⟩

theorem le_join_left (K₁ K₂ : RDConst) : RDConstLe K₁ (RDConst.join K₁ K₂) :=
  ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    fun _ => ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _⟩,
    fun _ _ => le_max_left _ _, le_max_left _ _, fun _ => ⟨min_le_left _ _, le_max_left _ _⟩,
    min_le_left _ _, le_max_left _ _, fun _ => le_max_left _ _, fun _ _ => le_max_left _ _⟩

theorem le_join_right (K₁ K₂ : RDConst) : RDConstLe K₂ (RDConst.join K₁ K₂) :=
  ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun _ => ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _, min_le_right _ _⟩,
    fun _ _ => le_max_right _ _, le_max_right _ _, fun _ => ⟨min_le_right _ _, le_max_right _ _⟩,
    min_le_right _ _, le_max_right _ _, fun _ => le_max_right _ _, fun _ _ => le_max_right _ _⟩

/-- `ReadoutAdm` (`ahm2bDefs.lean:42`) is antitone: a weaker-demand `K'` gives a stronger hypothesis. -/
theorem readoutAdm_anti {d : ℕ} {K K' : RDConst} (hle : RDConstLe K K') {rb : ℕ} {ξ : ℝ} {κ c : ℚ}
    {B : ℕ} {CH CQ Ccap : ℝ} {r₁ : ℕ} (h : ReadoutAdm d K' rb ξ κ c B CH CQ Ccap r₁) :
    ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨-, -, -, -, -, hCaux, hCreq, hCball, -⟩ := hle
  refine ⟨h1, h2, h3, h4, h5, h6, le_trans ?_ h7, le_trans ?_ h8, le_trans ?_ h9⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCreq) h6
  · exact mul_le_mul_of_nonneg_right (by have : (K.Caux : ℝ) ≤ K'.Caux := by exact_mod_cast hCaux
                                         linarith) h6
  · omega

section Halves

variable (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m)

/-- **A half of `ReadoutHyp2On` at shared constants** (`AHM2v2Defs.lean:43` with the extra instance
clause `sel t`): fixed `rb₀`, `bexp₀ rb` and `K = Kf rb bexp ε`. -/
def HalfAt (R : ℕ) (rb₀ : ℕ) (bexp₀ : ℕ → ℕ) (Kf : ℕ → ℕ → ℝ → RDConst) (sel : ℕ → Prop) : Prop :=
  ∀ rb : ℕ, rb₀ ≤ rb → ∀ bexp : ℕ, bexp₀ rb ≤ bexp → ∀ ε : ℝ, 0 < ε →
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d (Kf rb bexp ε) rb ξ κ c B CH CQ Ccap r₁ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → admCard (Fintype.card V) n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → sel t →
    ∃ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps2 hd 𝓜 (Kf rb bexp ε) ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

/-- **An upward-closed half of `ReadoutHyp2On`**: as `ReadoutHyp2On` (`AHM2v2Defs.lean:43`) restricted to
`sel t`, the model being supplied at every weaker-demand `K' ⊒ K` with `K'.Ok`. -/
def HalfUp (R : ℕ) (sel : ℕ → Prop) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : RDConst, K.Ok ∧
  ∀ K' : RDConst, K'.Ok → RDConstLe K K' →
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d K' rb ξ κ c B CH CQ Ccap r₁ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → admCard (Fintype.card V) n →
    P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → sel t →
    ∃ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps2 hd 𝓜 K' ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

/-- **Split combinator, shared constants**: the long half (`tS ≤ t`) and the short half (`t < tS`) at the
same `rb₀`, `bexp₀`, `K` give `ReadoutHyp2On … admCard` (`AHM2v2Defs.lean:43`). -/
theorem readoutHyp2On_of_split (R tS rb₀ : ℕ) (bexp₀ : ℕ → ℕ) (Kf : ℕ → ℕ → ℝ → RDConst)
    (hK : ∀ rb bexp ε, 0 < ε → (Kf rb bexp ε).Ok)
    (hL : HalfAt d hd Qd R rb₀ bexp₀ Kf (fun t => tS ≤ t))
    (hS : HalfAt d hd Qd R rb₀ bexp₀ Kf (fun t => t < tS)) :
    ReadoutHyp2On d hd Qd R admCard := by
  refine ⟨rb₀, fun rb hrb => ⟨bexp₀ rb, fun bexp hbexp ε hε => ⟨Kf rb bexp ε, hK rb bexp ε hε, ?_⟩⟩⟩
  intro ξ κ c B CH CQ Ccap r₁ hadm V _ _ P Dp n t s T hs hs2 hn hcard hDp hT
  by_cases ht : tS ≤ t
  · exact hL rb hrb bexp hbexp ε hε ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs hs2 hn hcard hDp hT ht
  · exact hS rb hrb bexp hbexp ε hε ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs hs2 hn hcard hDp hT
      (Nat.lt_of_not_le ht)

/-- **Split combinator, upward-closed halves**: the long and short halves, each with its own constants,
combine at `max rb₀`, `max bexp₀` and `K = join K_long K_short`. -/
theorem readoutHyp2On_of_halves (R tS : ℕ) (hL : HalfUp d hd Qd R (fun t => tS ≤ t))
    (hS : HalfUp d hd Qd R (fun t => t < tS)) : ReadoutHyp2On d hd Qd R admCard := by
  obtain ⟨rbL, hL⟩ := hL
  obtain ⟨rbS, hS⟩ := hS
  refine ⟨max rbL rbS, fun rb hrb => ?_⟩
  obtain ⟨beL, hL⟩ := hL rb ((le_max_left _ _).trans hrb)
  obtain ⟨beS, hS⟩ := hS rb ((le_max_right _ _).trans hrb)
  refine ⟨max beL beS, fun bexp hbexp ε hε => ?_⟩
  obtain ⟨KL, hKL, hL⟩ := hL bexp ((le_max_left _ _).trans hbexp) ε hε
  obtain ⟨KS, hKS, hS⟩ := hS bexp ((le_max_right _ _).trans hbexp) ε hε
  refine ⟨RDConst.join KL KS, join_ok hKL hKS, ?_⟩
  intro ξ κ c B CH CQ Ccap r₁ hadm V _ _ P Dp n t s T hs hs2 hn hcard hDp hT
  by_cases ht : tS ≤ t
  · exact hL _ (join_ok hKL hKS) (le_join_left KL KS) ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T
      hs hs2 hn hcard hDp hT ht
  · exact hS _ (join_ok hKL hKS) (le_join_right KL KS) ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T
      hs hs2 hn hcard hDp hT (Nat.lt_of_not_le ht)

/-! ## 3. The export and the short half -/

/-- **The export of READOUT-ASM**: the `H_read` binder of `SCV6.scv6_v6ReadoutHyp2Onq` (`SCV6.lean:446`). -/
def HReadStmt : Prop :=
  ∃ R_rd : ℕ, ∀ R : ℕ, R_rd ≤ R → AH.ReadoutHyp2On d hd Qd R AH.admCard

/-- **INTERFACE-PENDING (owner T14 / ShortRd, `COMPOSITION-PLAN.md` T14 goal 3)**: the short half. For every
window `R ≥ R_s`, every admissible instance with `t < tS` has a readout model, at every `K' ⊒ K_short`. -/
def ShortReadoutIface (tS : ℕ) : Prop :=
  ∃ R_s : ℕ, ∀ R : ℕ, R_s ≤ R → HalfUp d hd Qd R (fun t => t < tS)

/-- The short half is not contradictory: at `tS = 0` it holds trivially (no `t < 0`). -/
theorem shortReadoutIface_zero : ShortReadoutIface d hd Qd 0 := by
  refine ⟨0, fun R _ => ⟨0, fun rb _ => ⟨0, fun bexp _ ε hε => ?_⟩⟩⟩
  refine ⟨⟨1, 1, 1, 0, 0, 0, 0, 0, 0, 0, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ _ => 0, 0, fun _ => 1, fun _ => 0, 1, 0, fun _ => 0, fun _ _ => 0⟩, ?_, ?_⟩
  · refine ⟨one_pos, one_pos, one_pos, le_rfl, le_rfl, le_rfl, fun _ => ⟨one_pos, one_pos, le_rfl,
      one_pos, one_pos⟩, fun _ _ => le_rfl, le_rfl, fun _ _ => ⟨one_pos, le_rfl⟩, one_pos, le_rfl,
      fun _ _ => le_rfl⟩
  · intro K' _ _ ξ κ c B CH CQ Ccap r₁ _ V _ _ P Dp n t s T _ _ _ _ _ _ ht
    exact absurd ht (Nat.not_lt_zero t)

/-- **Halves to the export**: a long half for `R ≥ R_L` and the short half give `HReadStmt`. -/
theorem hRead_of_halves (tS : ℕ) (hL : ∃ R_L : ℕ, ∀ R : ℕ, R_L ≤ R → HalfUp d hd Qd R (fun t => tS ≤ t))
    (hS : ShortReadoutIface d hd Qd tS) : HReadStmt d hd Qd := by
  obtain ⟨RL, hL⟩ := hL
  obtain ⟨RS, hS⟩ := hS
  exact ⟨max RL RS, fun R hR => readoutHyp2On_of_halves d hd Qd R tS
    (hL R ((le_max_left _ _).trans hR)) (hS R ((le_max_right _ _).trans hR))⟩

end Halves

/-! ## 4. Local copy of the frozen SC-B25 target (LOCAL_WORKFLOW §4c) -/

/-- **`SCB25.target_kbd_phi3`** (frozen `scb25/SCB25K.lean:155`), its type verbatim at `d` (`SCB25K.lean` imports
the SC-B25 node skeleton, so it is not importable). -/
def KBDPhi3Iface (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (K : PhiConst2), K.Ok → 1 ≤ K.g → SCB25.B26IfaceStmt d → SCTies.H60Stmt →
    SCB25.W9WitnessIface → SCB25.KIDPhiDirectStmt →
    ∀ (Src : SCB25.KBDSrc), Src.Ok d → ∀ (rad : SCB25.KBDTol → ℝ × ℝ × ℝ),
    (∀ τ : SCB25.KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) →
    ∃ CB : ℝ, 1 ≤ CB ∧ ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
          (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
          (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
          AH.admCard (Fintype.card V) n →
          SCB25.KBDValsAt K P Qd n T X Gn Vl Src rad →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m), (P.bareRun w).isSome = true →
            SC.KID.Z12CodeAtBare K P X.toV2 (Vl.toVals2 P.G) (w, ρ') (univ2 K Gn t)) →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
            ∑ a : (SC.KID.mkIn3Pi K P X Gn Vl (SCB25.piBare P)).toIn2.A20H K,
              ((SC.KID.mkIn3Pi K P X Gn Vl (SCB25.piBare P)).toIn2.a20Law K a : ℂ) *
                MvPolynomial.aeval (PhiIn.evalAt u z v)
                  ((SC.KID.mkIn3Pi K P X Gn Vl (SCB25.piBare P)).phiPoly K t (w, ρ') η a v))
            (X.muPhi3 K P)) →
          ∀ CB' : ℝ, CB ≤ CB' →
            SCB25.KBDBody hd P Qd (SCB25.phiB25V3 K P X Gn Vl Dp rb bexp n T) ρu ν rv CB' n T

/-! ## 5. The `RDHyps2` field bodies without a producer vocabulary, and the T7 layer -/

section Fields

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B)

open Classical in
/-- `RDHyps2.kid` (`AHRDv2Model.lean:151`). -/
def FieldKid (R : ℕ) (Dp : V → ℝ) (rb bexp n : ℕ) (T : ℝ) : Prop :=
  ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
    ∑ ρ, (postW Qd w ρ : ℂ) * ∑ k ∈ range (𝓜.base.degZ + 1), 𝓜.base.Φv w ρ α k 1 =
      ((coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)

open Classical in
/-- `RDHyps2.hol` (`AHRDv2Model.lean:162`) at the tube radius `rv`. -/
def FieldHol (rv : ℝ) : Prop :=
  IsOpen 𝓜.base.dom ∧ InterpLog.tube rv ⊆ 𝓜.base.dom ∧
    ∀ w ρ α k, DifferentiableOn ℂ (𝓜.base.Φv w ρ α k) 𝓜.base.dom

open Classical in
/-- `RDHyps2.deg` (`AHRDv2Model.lean:165`). -/
def FieldDeg : Prop :=
  ∀ w ρ (α : ℕ × ℕ × ℕ) k, α ∉ boxU 𝓜.base.degU ∨ 𝓜.base.degZ < k → 𝓜.base.Φv w ρ α k = 0

open Classical in
/-- `RDHyps2.cert` (`AHRDv2Model.lean:204`). -/
def FieldCert (ξ : ℝ) : Prop :=
  ∀ w ρ η, ∀ cl ∈ (𝓜.base.toPD ξ w ρ η).candidates,
    setE1 (𝓜.base.wrec w ρ η cl.1) ≠ 0 → cl ∈ 𝓜.base.issued w ρ η

open Classical in
/-- `RDHyps2.aux` (`AHRDv2Model.lean:207`) at the ratio `Caux`. -/
def FieldAux (Caux : ℕ) : Prop :=
  ∀ w ρ η,
    (∀ R μ, μ ∈ (𝓜.base.wrec w ρ η R).support → μ 5 ≤ Caux * μ 3) ∧
    (∀ n μ, μ ∈ (𝓜.base.xImp w ρ η n).support → μ 5 = 0 ∧ (𝓜.base.pad n).card ≤ μ 3)

open Classical in
/-- `RDHyps2.length` (`AHRDv2Model.lean:226`) at the block constant `Clen`. -/
def FieldLength (Clen : ℕ) : Prop :=
  ∀ n a, 𝓜.base.nIv n = some a →
    1 ≤ (𝓜.base.nShape n).1 ∧ (𝓜.base.nShape n).2.2 ≤ a.len ∧
      a.len ≤ (𝓜.base.nShape n).2.2 + (𝓜.base.nShape n).2.1 + Clen * (𝓜.base.nShape n).1 ∧
      (∀ x, 𝓜.base.nKind n = NKind.D x → (𝓜.base.nShape n).2.2 ≤ a.off)

open Classical in
/-- `RDHyps2.fore` (`AHRDv2Model.lean:233`). -/
def FieldFore : Prop :=
  ∀ w η n a, 𝓜.base.nIv n = some a →
    (𝓜.base.nKind n = NKind.P → ‖𝓜.fore w η n‖ ≤ 𝓜.Wenv w η a.start a.len) ∧
    (𝓜.base.nKind n = NKind.O → ‖𝓜.fore w η n‖ ≤ 𝓜.Wenv w η a.start a.len ^ 2)

open Classical in
/-- `RDHyps2.envBd` (`AHRDv2Model.lean:238`) at the bound `Wmax`. -/
def FieldEnvBd (Wmax : ℝ) : Prop := ∀ w η s' m', 0 ≤ 𝓜.Wenv w η s' m' ∧ 𝓜.Wenv w η s' m' ≤ Wmax

open Classical in
/-- `RDHyps2.bslBd` (`AHRDv2Model.lean:241`) at the bound `Bmax`. -/
def FieldBslBd (Bmax : ℝ) : Prop := ∀ w η j x, ‖𝓜.Bsl w η j x‖ ≤ Bmax

open Classical in
/-- `RDHyps2.locl` (`AHRDv2Model.lean:248`). -/
def FieldLocl : Prop :=
  ∀ w w' (ρ ρ' : Fin t → Fin m) η,
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ n, 𝓜.fore w η n = 𝓜.fore w' η n) ∧
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ s' m', 𝓜.Wenv w η s' m' = 𝓜.Wenv w' η s' m') ∧
    (∀ j, (∀ τ : ℕ, τ < j → slotChron w τ = slotChron w' τ) → ∀ x, 𝓜.Bsl w η j x = 𝓜.Bsl w' η j x) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n) ∧
    (∀ n a, 𝓜.base.nIv n = some a → a.cls = true →
      (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.base.coef w ρ η n = 𝓜.base.coef w' ρ' η n)

open Classical in
/-- `RDHyps2.pcent` (`AHRDv2Model.lean:260`). -/
def FieldPcent : Prop :=
  ∀ n a, 𝓜.base.nIv n = some a → 𝓜.base.nKind n = NKind.P →
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid),
    ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
          (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
            ρ (Fin.rev k) = ρ' (Fin.rev k))
        then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
          (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
        𝓜.base.coef w' ρ' η n = 0

open Classical in
/-- `RDHyps2.hitsucc` (`AHRDv2Model.lean:286`). -/
def FieldHitsucc : Prop :=
  ∀ w ρ η h j x, 𝓜.base.hitb w ρ η h j x → ∃ i, firstPiece (List.ofFn (x i).2) ≠ [] ∧
    𝓜.base.succ w ρ η h j i (firstPiece (List.ofFn (x i).2))

open Classical in
/-- `RDHyps2.realSD` (`AHRDv2Model.lean:290`) at the radii `ru rz rvv re`. -/
def FieldRealSD (ξ : ℝ) (ru rz rvv re : ℕ → ℝ) : Prop :=
  ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (ru B) (rz B) (rvv B) (re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.base.yS η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.base.Sb ξ w (fun j => Hh (depKey P w j)) η h
          (revHits P H κ c B Qlen r₁ w D)) ∧
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.base.yD η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.Db2 ξ w (fun j => Hh (depKey P w j)) η h
          (revHits P H κ c B Qlen r₁ w D))

open Classical in
/-- `RDHyps2.realQ` (`AHRDv2Model.lean:300`) at the radii `ru rz rvv re`. -/
def FieldRealQ (ru rz rvv re : ℕ → ℝ) : Prop :=
  ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (ru B) (rz B) (rvv B) (re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
    ∀ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
      (∀ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j) (x j) ≠ 0) →
      (𝓜.base.scaleQ : ℂ) * inner ℂ 𝓜.base.vQ
          (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ) =
        MvPolynomial.aeval y (𝓜.base.Qb w (fun j => Hh (depKey P w j)) η h x) ∧
      labHitCount P (𝓜.base.hitQ η Hh h) t w D x =
        (univ.filter fun j => 𝓜.base.hitb w (fun j => Hh (depKey P w j)) η h j (x j)).card

open Classical in
/-- `RDHyps2.oth` (`AHRDv2Model.lean:311`). -/
def FieldOth : Prop := (∀ o, 0 ≤ 𝓜.base.othLaw o) ∧ ∑ o, 𝓜.base.othLaw o = 1

open Classical in
/-- `RDHyps2.qdeg` (`AHRDv2Model.lean:313`). -/
def FieldQdeg (Ccap : ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ∀ w ρ η (h : 𝓜.base.Hd) x μ, μ ∈ (𝓜.base.Qb w ρ η h x).support → μ 5 ≤ cutL Ccap n s

open Classical in
/-- `RDHyps2.normQ` (`AHRDv2Model.lean:315`) at the radii `ru rz rvv re` and the exponent `CQs`. -/
def FieldNormQ (ru rz rvv re : ℕ → ℝ) (CQs : ℕ → ℝ → ℝ) (Ccap : ℝ) (n : ℕ) (s : ℝ) : Prop :=
  ‖𝓜.base.uQ‖ ≤ 1 ∧ ‖𝓜.base.vQ‖ ≤ 1 ∧ 0 ≤ 𝓜.base.scaleQ ∧
    𝓜.base.scaleQ ≤ Real.exp (CQs B Ccap * scaleL n s) ∧
    ∀ η Hh h y, y ∈ polyDisc (ru B) (rz B) (rvv B) (re B) → ∀ t' p c' ℓ x o,
      ‖𝓜.base.MQ η Hh h y t' p c' ℓ x o‖ ≤ if 𝓜.base.hitQ η Hh h t' p c' ℓ x o then 2 else 1

open Classical in
/-- `RDHyps2.meas` (`AHRDv2Model.lean:322`), its first six clauses (S, D, Q, hits, realization data). -/
def FieldMeasRest (ξ : ℝ) : Prop :=
  (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (y : Fin 6 → ℂ),
      Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)) ∧
      Measurable (fun η => MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits))) ∧
    (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.base.Hd) (x : Fin t → Fin (4 + 4) → ReqLab Qlen d)
      (y : Fin 6 → ℂ), Measurable (fun η => MvPolynomial.aeval y (𝓜.base.Qb w ρ η h x))) ∧
    (∀ w ρ (h : 𝓜.base.Hd) j x, MeasurableSet {η | 𝓜.base.hitb w ρ η h j x}) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) t' p c' ℓ o,
      Measurable (fun η => 𝓜.base.yS η Hh h y t' p c' ℓ o) ∧
      Measurable (fun η => 𝓜.base.yD η Hh h y t' p c' ℓ o)) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (y : Fin 6 → ℂ) (w : Word d t) D x,
      Measurable (fun η => inner ℂ 𝓜.base.vQ (labJointProd P (𝓜.base.MQ η Hh h y) t w D x 𝓜.base.uQ))) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.base.Hd) (w : Word d t) D x (M : ℕ),
      MeasurableSet {η | labHitCount P (𝓜.base.hitQ η Hh h) t w D x ≤ M})

open Classical in
/-- `RDHyps2.meas` (`AHRDv2Model.lean:322`), its last two clauses (envelopes and slot values). -/
def FieldMeasVals : Prop :=
  (∀ (w : Word d t) (s' m' : ℕ), Measurable (fun η => 𝓜.Wenv w η s' m')) ∧
    (∀ (w : Word d t) (j : ℕ) (x : Fin d), Measurable (fun η => 𝓜.Bsl w η j x))

end Fields

section T7

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d) {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} {𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B}
  {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}
  (h : RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R)
include h

/-! T7, direction field ⇒ shape: the 11 Comp5 shapes (`scratch/iface/comp/Comp5.lean`) and the 18 local ones. -/

theorem f_kid : FieldKid 𝓜 R Dp rb bexp n T := h.kid
theorem f_kbd : SCB25.KBDBody hd P Qd 𝓜.base.phiAt K.ρu K.ν K.rv K.CB n T := h.kbd
theorem f_hol : FieldHol 𝓜 K.rv := h.hol
theorem f_deg : FieldDeg 𝓜 := h.deg
theorem f_phidef : RD4L.FieldPhidef 𝓜 Dp rb bexp n T := h.phidef
theorem f_rd4 : RD4L.FieldRd4 𝓜 ξ := h.rd4
theorem f_names : RD4L.FieldNames 𝓜 := h.names
theorem f_xsplit : RD4L.FieldXsplit 𝓜 := h.xsplit
theorem f_reqexp : RD4L.FieldReqexp 𝓜 ξ Ccap n s := h.reqexp
theorem f_cert : FieldCert 𝓜 ξ := h.cert
theorem f_aux : FieldAux 𝓜 K.Caux := h.aux
theorem f_r18 : RD12L.R18Shape 𝓜.base K.Cε ε := h.r18
theorem f_r18hom : RD12L.R18HomShape 𝓜.base := h.r18hom
theorem f_length : FieldLength 𝓜 K.Clen := h.length
theorem f_fore : FieldFore 𝓜 := h.fore
theorem f_envBd : FieldEnvBd 𝓜 K.Wmax := h.envBd
theorem f_bslBd : FieldBslBd 𝓜 K.Bmax := h.bslBd
theorem f_locl : FieldLocl 𝓜 := h.locl
theorem f_pcent : FieldPcent 𝓜 := h.pcent
theorem f_r19 : R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19 := h.r19
theorem f_b26 : B26Int P Qd n T t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26 := h.b26
theorem f_r10 : RD14L.R10Field 𝓜.base ξ n s T K.B10 K.C10 := h.r10
theorem f_hitsucc : FieldHitsucc 𝓜 := h.hitsucc
theorem f_realSD : FieldRealSD 𝓜 ξ K.ru K.rz K.rvv K.re := h.realSD
theorem f_realQ : FieldRealQ 𝓜 K.ru K.rz K.rvv K.re := h.realQ
theorem f_oth : FieldOth 𝓜 := h.oth
theorem f_qdeg : FieldQdeg 𝓜 Ccap n s := h.qdeg
theorem f_normQ : FieldNormQ 𝓜 K.ru K.rz K.rvv K.re K.CQs Ccap n s := h.normQ
theorem f_measRest : FieldMeasRest 𝓜 ξ :=
  ⟨h.meas.1, h.meas.2.1, h.meas.2.2.1, h.meas.2.2.2.1, h.meas.2.2.2.2.1, h.meas.2.2.2.2.2.1⟩
theorem f_measVals : FieldMeasVals 𝓜 := ⟨h.meas.2.2.2.2.2.2.1, h.meas.2.2.2.2.2.2.2⟩

end T7

/-- **T7, direction shape ⇒ field**: `RDHyps2` from the 29 field shapes, the 11 producer shapes in
producer vocabulary (RD4 `Field*`, RD12 `R18Shape`/`R18HomShape`, RD13 `R19Int`/`B26Int`, RD14
`R10Field`, SC-B25 `KBDBody`). -/
theorem rdHyps2_of_shapes {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (hd : 2 ≤ d)
    {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
    (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (ε ξ Ccap : ℝ) (Dp : V → ℝ)
    (rb bexp n : ℕ) (s T : ℝ) (R : ℕ)
    (kid : FieldKid 𝓜 R Dp rb bexp n T)
    (kbd : SCB25.KBDBody hd P Qd 𝓜.base.phiAt K.ρu K.ν K.rv K.CB n T)
    (hol : FieldHol 𝓜 K.rv) (deg : FieldDeg 𝓜)
    (phidef : RD4L.FieldPhidef 𝓜 Dp rb bexp n T) (rd4 : RD4L.FieldRd4 𝓜 ξ)
    (names : RD4L.FieldNames 𝓜) (xsplit : RD4L.FieldXsplit 𝓜)
    (reqexp : RD4L.FieldReqexp 𝓜 ξ Ccap n s) (cert : FieldCert 𝓜 ξ) (aux : FieldAux 𝓜 K.Caux)
    (r18 : RD12L.R18Shape 𝓜.base K.Cε ε) (r18hom : RD12L.R18HomShape 𝓜.base)
    (length : FieldLength 𝓜 K.Clen) (fore : FieldFore 𝓜) (envBd : FieldEnvBd 𝓜 K.Wmax)
    (bslBd : FieldBslBd 𝓜 K.Bmax) (locl : FieldLocl 𝓜) (pcent : FieldPcent 𝓜)
    (r19 : R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19)
    (b26 : B26Int P Qd n T t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26)
    (r10 : RD14L.R10Field 𝓜.base ξ n s T K.B10 K.C10) (hitsucc : FieldHitsucc 𝓜)
    (realSD : FieldRealSD 𝓜 ξ K.ru K.rz K.rvv K.re) (realQ : FieldRealQ 𝓜 K.ru K.rz K.rvv K.re)
    (oth : FieldOth 𝓜) (qdeg : FieldQdeg 𝓜 Ccap n s)
    (normQ : FieldNormQ 𝓜 K.ru K.rz K.rvv K.re K.CQs Ccap n s)
    (measR : FieldMeasRest 𝓜 ξ) (measV : FieldMeasVals 𝓜) :
    RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R :=
  ⟨kid, kbd, hol, deg, phidef, rd4, names, xsplit, reqexp, cert, aux, r18, r18hom, length, fore,
    envBd, bslBd, locl, pcent, r19, b26, r10, hitsucc, realSD, realQ, oth, qdeg, normQ,
    ⟨measR.1, measR.2.1, measR.2.2.1, measR.2.2.2.1, measR.2.2.2.2.1, measR.2.2.2.2.2, measV.1,
      measV.2⟩⟩

/-! ## 6. The concrete family and the owner Props -/

/-- The binders of `ReadoutHyp2On` before the instance (window, damping, loss, readout parameters). -/
structure Par where
  R : ℕ
  rb : ℕ
  bexp : ℕ
  ε : ℝ
  ξ : ℝ
  κ : ℚ
  c : ℚ
  B : ℕ
  CH : ℝ
  CQ : ℝ
  Ccap : ℝ
  r₁ : ℕ

/-- One instance: the binders of `ReadoutHyp2On` after `ReadoutAdm`. -/
structure Instc (d : ℕ) where
  V : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  P : DirectedProblem V d
  Dp : V → ℚ
  n : ℕ
  t : ℕ
  s : ℝ
  T : ℝ

attribute [instance] Instc.fV Instc.dV

/-- The real damping of an instance (`ReadoutHyp2On` reads `fun v => (Dp v : ℝ)`). -/
def Instc.Dr {d : ℕ} (x : Instc d) : x.V → ℝ := fun v => (x.Dp v : ℝ)

/-- **The concrete objects at one instance** (owners ConcreteA–D, plan §6; never defined here): the cutoff
`Hc`, the D6 bundle `(X, Gn, Vl)`, the static coefficients `Ci`, the certificates, the D7-Q data `rq`, `R7`, the
probability instance of Φ's hidden law, the RD13 forecast data and the RD14 request data. -/
structure Inst {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (m : ℕ) (K2 : PhiConst2)
    (P : DirectedProblem V d) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) where
  Hc : ℕ
  Tag : Type
  [fTag : Fintype Tag]
  [dTag : DecidableEq Tag]
  X : Hid3.HidIdx3 V d
  Gn : UnivGen d
  Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V
  Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)
  certEv : Word d t × (Fin t → Fin m) → Hid2.Hid (withHc K2 Hc) X.toV2 → ℕ → ℕ → Prop
  rq : Word d t → (Fin t → Fin m) → RD4L.HdT (withHc K2 Hc) X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4L.PcT (withHc K2 Hc) P X Gn Vl) ×
      Finset (RD4L.NmT (withHc K2 Hc) P X Gn Vl)) t Qlen d
  R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT (withHc K2 Hc) X (Tag := Tag))
    (RD4L.NmT (withHc K2 Hc) P X Gn Vl) (wK (RD4L.N4 (withHc K2 Hc) P X Gn Vl))
  prob : IsProbabilityMeasure (RD4L.muH4 (withHc K2 Hc) P X Gn Vl)
  /-- RD13 (`RD13LDefs.lean:361`): status space, environment, forecast data -/
  Sp13 : Type
  St13 : Type
  ι13 : Type
  [fSp13 : Fintype Sp13]
  μ13 : Sp13 → ℝ
  sp13 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → Sp13
  env13 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → St13
  D13 : RD13L.FcData d t Sp13 St13 ι13
  /-- RD14 (`RD14LDefs.lean:210`): spin and status maps, laws, certificate event sets -/
  Sp14 : Type
  St14 : Type
  [fSp14 : Fintype Sp14]
  σ14 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → Sp14
  τ14 : RD4L.HdT (withHc K2 Hc) X (Tag := Tag) → St14
  μ14 : St14 → Sp14 → ℝ
  EG : Word d t → Finset (ℕ × ℕ)
  ES : Word d t → Sp14 → St14 → Finset (ℕ × ℕ)

attribute [instance] Inst.fTag Inst.dTag Inst.prob Inst.fSp13 Inst.fSp14

section InstModel

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {K2 : PhiConst2} {P : DirectedProblem V d}
  {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}

/-- The per-instance D6 constants `withHc K2 Hc`. -/
abbrev Inst.K (I : Inst m K2 P t H Qlen r₁ κ c B) : PhiConst2 := withHc K2 I.Hc

/-- **The readout model of the instance**: `RD4L.model4` (`RD4LDefs.lean:318`) at the instance data. -/
def Inst.model (I : Inst m K2 P t H Qlen r₁ κ c B) (Qd : Quadrature d m) (ext : Word d t → ℝ)
    (cap : ℕ) : RDModel2 P Qd t H Qlen r₁ κ c B :=
  RD4L.model4 P Qd t H Qlen r₁ κ c B I.K I.X I.Gn I.Vl ext I.certEv I.Ci cap I.rq I.R7

end InstModel

/-- **The concrete family** (one structure; plan §6): the constants of the owners, fixed before every
instance (functions of the loss `ε` only where `ReadoutHyp2On` allows it), and the objects at every
instance. -/
structure Fam (d : ℕ) {m : ℕ} (Qd : Quadrature d m) where
  /-- ConcreteA: the D6 constants (all fields but `Hc` are read before the instance) -/
  K2 : PhiConst2
  /-- ConcreteA: the holomorphy radius of the values (`RD4LDefs.lean:361`) -/
  rHol : ℝ
  /-- ConcreteA: the forecast bounds (`readout.md:45, 72`) -/
  Wmax : ℝ
  Bmax : ℝ
  /-- ConcreteA: the RD12 pricing constants at loss `ε` (`RD12LFinal.lean:142`) -/
  CW : ℝ → ℝ
  ηW : ℝ → ℝ
  Cpr : ℝ → ℝ
  CU : ℝ → ℝ
  ε₁ : ℝ → ℝ
  εA : ℝ → ℝ
  Ctag : ℝ → ℝ
  εZ : ℝ → ℝ
  Cside : ℝ → ℝ
  p12 : ℝ → ℕ
  /-- ConcreteC: the K-BD source constants and radii map (`SCB25KDefs.lean:389, 502`) -/
  Src : SCB25.KBDSrc
  rad : SCB25.KBDTol → ℝ × ℝ × ℝ
  /-- ConcreteD: RD13 constants (`RD13LDefs.lean:361`) -/
  Z13 : SCTransport.PathFam
  κ13 : ℝ
  CW13 : ℝ
  CBs13 : ℝ
  Bdum13 : ℝ
  c17 : ℝ → ℝ
  C17 : ℝ → ℝ
  /-- ConcreteD: RD14 constants (`RD14LDefs.lean:210`) -/
  Z14 : SCTransport.PathFam
  Cs14 : ℕ
  Ch14 : ℕ
  Dn14 : ℕ
  Cg14 : ℝ
  C18 : ℝ
  /-- ConcreteD: D7-Q constants (`AHRDModel.lean:394`) -/
  Creq : ℕ
  Cball : ℕ
  rvFix : ℝ
  ru : ℕ → ℝ
  rz : ℕ → ℝ
  rvv : ℕ → ℝ
  re : ℕ → ℝ
  CQs : ℕ → ℝ → ℝ
  /-- the thresholds of window, damping radius and exponent from which the instance inputs hold -/
  R₀ : ℕ
  rb₀ : ℕ
  bexp₀ : ℕ → ℕ
  /-- the concrete objects at every instance -/
  inst : (p : Par) → (x : Instc d) →
    Inst m K2 x.P x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B

section FamDefs

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam d Qd)

/-- **The model of one call**: `RD4L.model4` at `ext := SC.KID.extFull`, `cap := cutL Ccap n s`. -/
def Fam.model (p : Par) (x : Instc d) :
    RDModel2 x.P Qd x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B :=
  (F.inst p x).model Qd (SC.KID.extFull x.P x.Dr p.rb p.bexp x.n x.T x.t) (cutL p.Ccap x.n x.s)

/-- The readout parameters admissible for the family's constants (`ReadoutAdm`, `ahm2bDefs.lean:42`, with
`Creq`, `Caux = K2.Caux`, `Cball` of the family). -/
def ParAdm (p : Par) : Prop :=
  0 < p.ξ ∧ p.ξ < 1 ∧ (0 < p.κ ∧ p.κ < 1) ∧ (0 < p.c ∧ p.c * ((d : ℚ) + 1) * p.κ ≤ (d : ℚ) * (1 - p.κ)) ∧
    2 * (d + 2) ≤ p.B ∧ 0 ≤ p.CH ∧ (F.Creq : ℝ) * p.CH ≤ p.CQ ∧
    ((F.K2.Caux : ℝ) + 1) * p.CH ≤ p.Ccap ∧ p.rb + 2 + F.Cball ≤ p.r₁

/-- **Non-vacuity of the parameter window**: every family admits readout parameters (`ξ = κ = c = 1/2`,
`B = 2(d+2)`, `CH = CQ = Ccap = 0`, `r₁ = rb + 2 + Cball`), at every `R, rb, bexp, ε` and `d ≥ 1`. -/
theorem parAdm_witness (hd : 1 ≤ d) (R rb bexp : ℕ) (ε : ℝ) :
    ParAdm F ⟨R, rb, bexp, ε, 1 / 2, 1 / 2, 1 / 2, 2 * (d + 2), 0, 0, 0, rb + 2 + F.Cball⟩ := by
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast hd
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩, le_rfl, le_rfl,
    by simp, by simp, le_rfl⟩
  dsimp only
  nlinarith

/-- **The instance clauses** under which the owner Props are required: the window, damping and loss
thresholds, admissible parameters, the instance hypotheses of `ReadoutHyp2On`, and `tS ≤ t`. -/
def InstOK (tS : ℕ) (p : Par) (x : Instc d) : Prop :=
  F.R₀ ≤ p.R ∧ F.rb₀ ≤ p.rb ∧ F.bexp₀ p.rb ≤ p.bexp ∧ 0 < p.ε ∧ ParAdm F p ∧
    0 < x.s ∧ x.s < 1 / 2 ∧ x.P.S.card ≤ x.n ∧ admCard (Fintype.card x.V) x.n ∧
    x.P.DampSandwich x.Dr x.n ∧ 0 ≤ x.T ∧ tS ≤ x.t

end FamDefs

section Atoms

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- **CERT, vanishing half, v3** (v1 `CertVanish`, `d6phiDefs.lean:268`, at `RD4L.In4`): a record with a
record-forcing feature whose value does not vanish identically is certified. -/
def CertVanish4 (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop) : Prop :=
  ∀ p I η, I ∈ (RD4L.In4 K P X Gn Vl).toIn2.pieceSet K t → I.base.features ≠ [] →
    (∃ v, (RD4L.In4 K P X Gn Vl).toIn2.val p I η v ≠ 0) → I.base.Certified certEv p η

open Classical in
/-- **P1 centring of the class-P static coefficients** (`readout.md:62`; `pivots.md:138`): for a class-P
name, the weighted sum of `Ci` over the letter–priority words of its interval vanishes. -/
def CiPCent (H : ℕ) (Qd : Quadrature d m) (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) : Prop :=
  ∀ (n : RD4L.NmT K P X Gn Vl) (a : SchedInterval (t + 1) H), n.1.schedIv t H = some a →
    n.1.kind = NK.P →
    ∀ I ∈ ((RD4L.In4 K P X Gn Vl).toIn2.nameRecR K t).filter (fun I => I.key K = n.1),
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (η0 : Hid2.Hid0 X.toV2),
      ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
        (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
            (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
              ρ (Fin.rev k) = ρ' (Fin.rev k))
          then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
            (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) *
          Ci.at w' ρ' η0 I n.1 = 0

end Atoms

section Owners

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam d Qd)

/-- The RD12 pricing side conditions at loss `ε` (the hypotheses of `RD12L.rd12_r18_v2`, `RD12LFinal.lean:142`). -/
def RD12ConstOK (ε : ℝ) : Prop :=
  1 ≤ F.CW ε ∧ 1 ≤ F.Cpr ε ∧ 0 ≤ F.CU ε ∧ 0 ≤ F.εA ε ∧ 0 ≤ F.εZ ε ∧ 0 ≤ F.Cside ε ∧
    F.ηW ε + ε / 4 ≤ ε ∧ F.ε₁ ε + ε / 4 ≤ ε ∧ F.εA ε * F.Ctag ε ≤ ε / 2

/-- **ConcreteA (PHI-INST)**: the D6 bundle facts of every admissible instance with `tS ≤ t`. -/
def ConcreteA (tS : ℕ) : Prop :=
  F.K2.Ok ∧ 0 ≤ F.Wmax ∧ 0 ≤ F.Bmax ∧ (∀ ε, 0 < ε → RD12ConstOK F ε) ∧
  ∀ (p : Par) (x : Instc d), InstOK F tS p x →
    (∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a) ∧
    cutL p.CH x.n x.s ≤ (F.inst p x).Hc ∧
    RD4L.UnivLocal (F.inst p x).K (F.inst p x).Gn x.t ∧
    RD4L.ImpStatic (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    (∃ M : ℝ, RD4L.ValsHol (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.rHol M) ∧
    RD4L.ValsBdd x.P (F.inst p x).X (F.inst p x).Vl ∧
    RD4L.ValsMeas4 x.P (F.inst p x).X (F.inst p x).Vl ∧
    RD4L.ImpSplitOK (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).Ci ∧
    RD4L.ImpFacLocal (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    CiPCent (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (cutL p.CH x.n x.s) Qd
      (F.inst p x).Ci ∧
    RD12L.RepAll (F.model p x).base (F.CW p.ε) (F.ηW p.ε) (F.Cpr p.ε) (F.CU p.ε) (F.ε₁ p.ε)
      (F.εA p.ε) (F.Ctag p.ε) (F.εZ p.ε) (F.Cside p.ε) (F.p12 p.ε) ∧
    RD12L.BridgeRD4.RecHom x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    (∀ (q : Word d x.t × (Fin x.t → Fin m)), ∀ v ∈ InterpLog.tube F.rvFix,
      SC.KID.Phi3DegBound (F.inst p x).K (RD4L.In4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn
        (F.inst p x).Vl) x.t (F.inst p x).R7.degU (F.inst p x).R7.degZ q v) ∧
    (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      SC.KID.CpolyDegBound x.P Qd p.R (F.inst p x).R7.degU w ρ) ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SC.KID.Z12CodeAtBare F.K2 x.P (F.inst p x).X.toV2 ((F.inst p x).Vl.toVals2 x.P.G) (w, ρ')
        (univ2 F.K2 (F.inst p x).Gn x.t)) ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
      ∑ a : (SC.KID.mkIn3Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P)).toIn2.A20H F.K2,
        ((SC.KID.mkIn3Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P)).toIn2.a20Law F.K2 a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((SC.KID.mkIn3Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
              (SCB25.piBare x.P)).phiPoly F.K2 x.t (w, ρ') η a v))
      ((F.inst p x).X.muPhi3 F.K2 x.P)) ∧
    CertVanish4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).certEv ∧
    (∀ src ∈ (F.inst p x).Gn.orig, InitOK F.K2.g F.K2.c1WL src) ∧
    FieldFore (F.model p x) ∧ FieldEnvBd (F.model p x) F.Wmax ∧ FieldBslBd (F.model p x) F.Bmax

/-- **ConcreteB (KID-EXPAND)**: `KIDHyps` (`KIDDefs.lean:448`; `TechOK`, `CoverOK`, K-ID-EXPAND) at every live
path of every admissible instance with `tS ≤ t`, at `Π = SCB25.piBare`. **Blocked by K-ID R1.** -/
def ConcreteB (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK F tS p x →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      SC.KID.KIDHyps (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P) w ρ Qd p.R

/-- **ConcreteC (K-BD-VALS)**: the K-BD source constants and the K-BD value pin `KBDValsAt`
(`SCB25KDefs.lean:502`) at the fixed `K2` of every admissible instance with `tS ≤ t`. -/
def ConcreteC (tS : ℕ) : Prop :=
  F.Src.Ok d ∧
  (∀ τ : SCB25.KBDTol, τ.Pos → 0 < (F.rad τ).1 ∧ 0 < (F.rad τ).2.1 ∧ 0 < (F.rad τ).2.2) ∧
  ∀ (p : Par) (x : Instc d), InstOK F tS p x →
    SCB25.KBDValsAt F.K2 x.P Qd x.n x.T (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.Src F.rad

/-- **ConcreteD (STOPS-READ-INST)**: the D7-Q readout data (`R7`, `rq`), the RD13 forecast data and the
RD14 request data of every admissible instance with `tS ≤ t`, and their constants. -/
def ConcreteD (tS : ℕ) : Prop :=
  (SCTransport.IsPathCost d F.Z13 ∧ 0 < F.κ13 ∧ 0 < F.CW13 ∧ 0 < F.CBs13 ∧ 0 ≤ F.Bdum13 ∧
    (∀ b, 0 < b → 0 < F.c17 b) ∧ (∀ b, 0 < b → 0 ≤ F.C17 b)) ∧
  (SCTransport.IsPathCost d F.Z14 ∧ 0 ≤ F.Cg14 ∧ 0 ≤ F.C18) ∧
  0 < F.rvFix ∧ (∀ B, 0 < F.ru B ∧ 0 < F.rz B ∧ F.rz B ≤ 1 ∧ 0 < F.rvv B ∧ 0 < F.re B) ∧
  (∀ B C, 0 ≤ F.CQs B C) ∧
  ∀ (p : Par) (x : Instc d), InstOK F tS p x →
    IsOpen (F.inst p x).R7.dom ∧ InterpLog.tube F.rvFix ⊆ (F.inst p x).R7.dom ∧
    (F.inst p x).R7.dom ⊆ Metric.ball 0 F.rHol ∧
    (∀ w ρ η, RD4L.ReqDatumOK (cutL p.Ccap x.n x.s)
      (RD4L.iss4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (F.inst p x).certEv w ρ η)
      (RD4L.auxCl x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl)
      ((F.inst p x).rq w ρ η)) ∧
    FieldOth (F.model p x) ∧
    FieldNormQ (F.model p x) F.ru F.rz F.rvv F.re F.CQs p.Ccap x.n x.s ∧
    FieldRealSD (F.model p x) p.ξ F.ru F.rz F.rvv F.re ∧
    FieldRealQ (F.model p x) F.ru F.rz F.rvv F.re ∧
    FieldMeasRest (F.model p x) p.ξ ∧
    ((∀ σ, 0 ≤ (F.inst p x).μ13 σ) ∧ ∑ σ, (F.inst p x).μ13 σ ≤ 1 ∧
      RD13L.RedrawDisint (F.model p x).base.μΦ (F.inst p x).μ13 (F.inst p x).sp13 (F.inst p x).env13 ∧
      (F.inst p x).D13.WDom x.P (F.inst p x).sp13 (F.inst p x).env13 (F.model p x).Wenv ∧
      (F.inst p x).D13.BDom x.P (F.inst p x).sp13 (F.inst p x).env13 (F.model p x).Bsl ∧
      (F.inst p x).D13.N16 x.P ∧ (F.inst p x).D13.WCover x.P F.CW13 ∧
      (F.inst p x).D13.BCover x.P F.CBs13 F.Bdum13 (Probe2A5.zWord x.P F.Z13) ∧
      Probe2A5.N17R3 x.P x.t (fun _ => (F.inst p x).μ13) (Probe2A5.zWord x.P F.Z13)
        ((F.inst p x).D13.score F.κ13) F.c17 F.C17 ∧
      (∀ w s' m', Measurable (fun η => (F.inst p x).D13.W w ((F.inst p x).sp13 η)
        ((F.inst p x).env13 η) s' m')) ∧
      (∀ w j x', Measurable (fun η => (F.inst p x).D13.Bs w ((F.inst p x).sp13 η)
        ((F.inst p x).env13 η) j x'))) ∧
    RD14L.R10Inputs ((F.model p x).base.toReqSys p.ξ) x.P (Probe2A5.zWord x.P F.Z14) F.Cs14 F.Ch14
      F.Dn14 F.Cg14 F.C18 (F.inst p x).σ14 (F.inst p x).τ14 (F.inst p x).μ14 (F.inst p x).EG
      (F.inst p x).ES

end Owners

/-! ## 7. The long-half constants and `rfl`-level glue -/

/-- **The readout constants of the long half** (constant order, report §4): K-BD radii and constant from
`target_kbd_phi3` at the fixed `K2` (`rv` capped by the family's `rvFix`), `Clen = c1WL + 2g + 4`
(`d6phi2Defs.lean:139`), `Caux = K2.Caux`, D7-Q constants of the family, `Cε = rd12C` at `ε`, the RD13 and
RD14 constants. -/
def Klong {d m : ℕ} {Qd : Quadrature d m} (F : Fam d Qd) (CB ρu ν rv : ℝ) (c19 C19 : ℝ → ℝ)
    (c26 C26 : ℝ) (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ) (ε : ℝ) : RDConst where
  ρu := ρu
  ν := ν
  rv := min rv F.rvFix
  CB := CB
  Clen := F.K2.c1WL + 2 * F.K2.g + 4
  Caux := F.K2.Caux
  Creq := F.Creq
  Cball := F.Cball
  Wmax := F.Wmax
  Bmax := F.Bmax
  ru := F.ru
  rz := F.rz
  rvv := F.rvv
  re := F.re
  CQs := F.CQs
  Cε := RD12L.rd12C d (F.CW ε) (F.Cpr ε) (F.CU ε) (F.εZ ε) (F.Cside ε) (F.p12 ε) ε
  c19 := c19
  C19 := C19
  c26 := c26
  C26 := C26
  B10 := B10
  C10 := C10

/-- `ReadoutAdm` at `Klong` is `ParAdm` (`rfl`-level). -/
theorem parAdm_of_readoutAdm {d m : ℕ} {Qd : Quadrature d m} (F : Fam d Qd) {CB ρu ν rv : ℝ}
    {c19 C19 : ℝ → ℝ} {c26 C26 : ℝ} {B10 : ℝ → ℕ} {C10 : ℝ → ℕ → ℝ} {ε : ℝ} (p : Par)
    (h : ReadoutAdm d (Klong F CB ρu ν rv c19 C19 c26 C26 B10 C10 ε) p.rb p.ξ p.κ p.c p.B p.CH p.CQ
      p.Ccap p.r₁) : ParAdm F p := h

/-- **KBD in the tube radius** (`SCB25XDefs.lean:94` `tube_mono`): a smaller radius keeps the bound. -/
theorem kbdBody_rv_mono {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (Qd : Quadrature d m)
    (Ψ : Word d t → (Fin t → Fin m) → (Fin 3 → ℂ) → ℂ → ℂ → ℂ) {ρu ν rv rv' CB : ℝ} {n : ℕ} {T : ℝ}
    (hr : rv' ≤ rv) (h : SCB25.KBDBody hd P Qd Ψ ρu ν rv CB n T) :
    SCB25.KBDBody hd P Qd Ψ ρu ν rv' CB n T :=
  fun u hu z hz v hv => h u hu z hz v (SCB25.tube_mono hr hv)

section Glue

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4L.muH4 K P X Gn Vl)]
  (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
  (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
  (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4L.PcT K P X Gn Vl) × Finset (RD4L.NmT K P X Gn Vl)) t Qlen d)
  (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
    (RD4L.NmT K P X Gn Vl) (wK (RD4L.N4 K P X Gn Vl)))

/-- **`hitsucc` at `model4`** (D7 v2 "by definition"): root `D7Q.hitb_succ` (`SCPhi2Read.lean:175`). -/
theorem hitsucc_model4 :
    FieldHitsucc (RD4L.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) :=
  fun _ _ _ _ _ _ hx => D7Q.hitb_succ R7.succP hx

/-- **`locl` at `model4`**: clauses 1–3 by typing (root `Vals2.Vals.fore_locl`, `wenv_locl`, `bsl_locl`,
`SCPhi2Vals.lean:205–222`), clauses 4–5 from RD4's `FieldLocl45` (`RD4LDefs.lean:502`). -/
theorem locl_model4
    (h45 : RD4L.FieldLocl45 (RD4L.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7)) :
    FieldLocl (RD4L.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) := by
  intro w w' ρ ρ' η
  refine ⟨fun hs n => ?_, fun hs s' m' => ?_, fun j hj x => ?_, (h45 w w' ρ ρ' η).1,
    (h45 w w' ρ ρ' η).2⟩
  · exact Vals2.Vals.fore_locl (Vl.toVals2 P.G) hs _ _
  · exact Vals2.Vals.wenv_locl (Vl.toVals2 P.G) hs _ _ _
  · exact Vals2.Vals.bsl_locl (Vl.toVals2 P.G) hj _ _

end Glue

end CritFPTAS.ReadoutAsm
