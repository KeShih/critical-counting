import CritFPTAS.SCB25V4N_predX_d6_v4
import CritFPTAS.SCB25V4N_predX4_nonvacuous
import CritFPTAS.SCB25V4N_dec_id4
import CritFPTAS.SCB25V4N_p4_percopy4
import CritFPTAS.SCB25V4N_b26_inst4

/-!
# SC-B25 on D6 v4: assembly (`SCB25V4Final`, no `sorry`)

Obligation `scb25v4`.  Design log: `reports/SCB25V4-design.md`.  This is the frozen skeleton
`SCB25V4Nodes.lean` (key `scb25v4`) with the five node bodies replaced by the node proofs
`SCB25V4N_<node>.<node>_proof`; every other line is the skeleton's (checked by `diff`).  A root splice
takes `SCB25V4Defs`, the five `SCB25V4N_*` files and this module, never the skeleton.

Named hypotheses of the targets (LOCAL_WORKFLOW §2.6): frozen upstream `B26IfaceStmt`, `SCTies.H60Stmt`,
`W9WitnessIface`; INTERFACE-PENDING `KBDValsAt4` (K-BD-VALS v4) and `KIDPhiDirectStmt4` (K-ID v4).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real MeasureTheory
open CritFPTAS.SC.Phi
open CritFPTAS.SCCube
open CritFPTAS.SCProb (pathSum)

/-! ## Nodes -/

/-- **PREDX v4** (node): every invalid formal optional item meets `Xobs`, for `O_*` in the v4 universe
and v4-valid against `Π` (`combination.md:94`; `SCB25Nodes.lean:56` with `SpatialLoc4`, `univ4`,
`ValidR4`). -/
theorem predX_d6_v4 {d : ℕ} (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d))
    (hLoc : SpatialLoc4 K Gn t) (hOU : Ostar ⊆ univ4 K Gn t)
    (hOV : ValidR4 K id filt Pi Ostar) :
    PredXOpt4 K Gn t filt Pi Ostar :=
  predX_d6_v4_proof K hg Gn t filt Pi Ostar hLoc hOU hOV

/-- **Non-vacuity of PREDX v4** (node): the end-sentinel run wall `[0, t]` alone meets every hypothesis
of `predX_d6_v4` (run generator, any `Π ⊆ [0, t]` containing `0`), and lies outside the v3 universe
(`words.md:15–17`; COMP-T14 §2.2). -/
theorem predX4_nonvacuous {d : ℕ} (hd : 0 < d) (K : PhiConst2) (hg : 1 ≤ K.g) (t : ℕ)
    (δ : ℕ × ℕ × ℕ) (Pi : Finset ℕ) (h0 : 0 ∈ Pi) (hPi : Pi ⊆ range (t + 1))
    (filt : IRec2 d → IRec2 d → Prop) (hf : filt (wallRun hd t δ) (wallRun hd t δ)) :
    SpatialLoc4 K (GnRun hd t δ) t ∧
    ({wallRun hd t δ} : Finset (IRec2 d)) ⊆ univ4 K (GnRun hd t δ) t ∧
    ValidR4 K id filt Pi {wallRun hd t δ} ∧
    ¬ ({wallRun hd t δ} : Finset (IRec2 d)) ⊆ univ2 K (GnRun hd t δ) t :=
  predX4_nonvacuous_proof hd K hg t δ Pi h0 hPi filt hf

/-- **DEC-ID v4** (node): the concrete v4 `O_*`-direct value is the sum over decorations of their fibre
sums (`combination.md:103`; `SCB25KNodes.lean` `dec_id` on Φ v4). -/
theorem dec_id4 {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) (w : Word d t)
    (ρ : Fin t → Fin m) (η : Hid2.Hid K X.toV2)
    (a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K) (u : Fin 3 → ℂ) (z v : ℂ)
    {Dec : Type} [Fintype Dec] [DecidableEq Dec]
    (decOf : Finset (IRec2 d) → Finset (IRec2 d) → Dec) (wt Zd : Dec → ℂ)
    (hfib : ∀ D₀, ∑ R ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).pieceSet4 K t).powerset,
      ∑ D ∈ ((mkIn4Pi K P X Gn Vl (piBare P)).nameSet4 K t).powerset,
        (if decOf R D = D₀ then termB25V4 K P X Gn Vl w ρ η a u z v R D else 0) = wt D₀ * Zd D₀) :
    zDirB25V4 K P X Gn Vl w ρ η a u z v = ∑ D₀, wt D₀ * Zd D₀ :=
  dec_id4_proof K P X Gn Vl w ρ η a u z v decOf wt Zd hfib

/-- **P4-PERCOPY v4** (node): per-copy `target_b30`, PREDX v4 on `DelOpt4`, absorbed required weights ⇒
`P4Hyps` clause 4 (`combination.md:94–103`; `SCB25KNodes.lean` `p4_percopy` with `PredXMain4`,
`PredXLink4`). -/
theorem p4_percopy4 {d m t : ℕ} (K : PhiConst2) (Gn : UnivGen d) (Pi : Finset ℕ)
    {g Ddeg : ℕ} {Cpi Cmk χ η α ξ ξL : ℝ} (hχ : 0 ≤ χ) (hη : 0 ≤ η)
    (hb30 : B30Main d g Ddeg Cpi Cmk χ η α ξ ξL) (hPX : PredXMain4 K Gn t Pi)
    (MD : DecModel d m t) (L : MD.Lst) {Sel : Type} [Fintype Sel] (Wsel : Sel → ℂ)
    (c : Sel → CopyB30 d) (linRe E : ℝ)
    (hcL : MD.cL L = ∑ s, Wsel s * (c s).M.Zopt α (c s).Del)
    (hc : ∀ s, (c s).Hyps g Ddeg Cpi Cmk η α ξ ξL E ∧ (c s).PredXLink4 K Gn t Pi ∧
      (c s).linSum.re ≤ linRe)
    (hw : 0 ≤ MD.wL L)
    (hXf : Real.sqrt (MD.wL L) * ∑ s, ‖Wsel s‖ *
        Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) ≤
      Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L))
    (hXt : Real.sqrt (MD.wL L) * ∑ s, ‖Wsel s‖ *
        Real.exp (χ * ((c s).nReq : ℝ) + η * ((c s).enlSum : ℝ)) ≤
      Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L)) :
    MD.wL L * ‖MD.cL L‖ ^ 2 ≤ Real.exp (2 * linRe + 2 * χ * E) *
      Xf MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) *
      Xt MD.reqSys.tieData (compCcp MD.reqSys) MD.reqSys.N.isP (MD.listToP L) :=
  p4_percopy4_proof K Gn Pi hχ hη hb30 hPX MD L Wsel c linRe E hcL hc hw hXf hXt

/-- **B26-INST v4** (node): SC-B26 v1 gives `(B26)` for `ℰ_U + C₀(1 + R^obs)` on D6 `muPhi3` with the
(A20) law of Φ v4, constants first (`combination.md:23–26`; `SCB25KNodes.lean` `b26_inst` on
`mkIn4Pi`). -/
theorem b26_inst4 {d : ℕ} (hd : 2 ≤ d) (hB26 : B26IfaceStmt d) (Src : KBDSrc) (hSrc : Src.Ok d) :
    ∃ (cStar C26 : ℝ), 0 < cStar ∧ 1 ≤ C26 ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
        [DecidableEq Tag] (K : PhiConst2), K.Ok → ∀ (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (X : Hid3.HidIdx3 V d),
        (∀ a, 1 ≤ Hid2.ℓA X.toV2 a) → ∀ (Gn : UnivGen d)
        (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
        AH.admCard (Fintype.card V) n →
        ∀ (EU : Word d t → Finset V × Finset V → SCB26.PhiEnv K X.toV2 →
          (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K → ℝ),
          (∀ w p τ a, 0 ≤ EU w p τ a) →
          (∀ w, (P.bareRun w).isSome → ∀ τ a,
            ∑ p, SCB26.jointLaw2 K P X.toV2 τ p * Real.exp (Src.cU * EU w p τ a) ≤
              Real.exp (Src.CU * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))) →
          (∀ w a, Measurable (fun η : Hid2.Hid K X.toV2 =>
            EU w (SCB26.spinPair K X.toV2 η) (SCB26.phiEnv K X.toV2 η) a)) →
          B26IntIface P Qd n T (X.muPhi3 K P) ((mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K)
            (scoreB26 K P X EU Src.C₀) cStar C26 :=
  b26_inst4_proof hd hB26 Src hSrc

/-! ## Targets: PREDX v4 -/

/-- **Target `SC-B25.PREDX` v4** (`combination.md:94`; v3 `target_predX`, `SCB25.lean:78`, on D6 v4):
(i) PRED-X v4, (ii) every span `[s, e] ⊆ [1, t − 1]` whose pad misses `obsOf g Π` is clean, (iii)
`|Xobs| ≤ (g + 1)(2 + C_π R^obs) + Σ_{R ∈ O_*} |enl R|`. -/
theorem target_predX4 {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ}
    (hd : 1 ≤ d) (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d)
    (filt : IRec2 d → IRec2 d → Prop) (Ostar : Finset (IRec2 d))
    (hLoc : SpatialLoc4 K Gn t) (hOU : Ostar ⊆ univ4 K Gn t)
    (hOV : ValidR4 K id filt (permBare P w) Ostar) :
    PredXOpt4 K Gn t filt (permBare P w) Ostar ∧
    (∀ s e : ℕ, 1 ≤ s → s ≤ e → e + 1 ≤ t →
      Disjoint (padIv K.g s e) (obsOf K.g (permBare P w)) → cleanBare P w s e) ∧
    (Xobs K (permBare P w) Ostar).card ≤
      (K.g + 1) * (2 + piCountC d * Robs P w) + ∑ R ∈ Ostar, (enl K R).card := by
  refine ⟨predX_d6_v4 K hg Gn t filt (permBare P w) Ostar hLoc hOU hOV, ?_, ?_⟩
  · intro s e hs hse he hdisj
    by_contra hnc
    obtain ⟨i, hiPi, hsi, hie⟩ := target_lemmaS P w hw s e hs hse he hnc
    have hiPad : i ∈ padIv K.g s e := by
      unfold padIv ell0
      rw [mem_Icc]
      omega
    have hiObs : i ∈ obsOf K.g (permBare P w) := mem_obsOf_self hg hiPi
    exact Finset.disjoint_left.mp hdisj hiPad hiObs
  · have hX := card_Xobs_le K (permBare P w) Ostar
    have hPi := (target_pi_count hd P w hw).2.2.2
    have hmul : (K.g + 1) * (permBare P w).card ≤ (K.g + 1) * (2 + piCountC d * Robs P w) :=
      Nat.mul_le_mul_left (K.g + 1) hPi
    omega

/-- PREDX v4 (i) at `Π = permBare P w` (v3 `predXMain_of_target`, `SCB25K.lean:56`). -/
theorem predXMain4_of_target {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (hd : 1 ≤ d)
    (P : DirectedProblem V d) (w : Word d t) (hw : (P.bareRun w).isSome = true)
    (K : PhiConst2) (hg : 1 ≤ K.g) (Gn : UnivGen d) : PredXMain4 K Gn t (permBare P w) :=
  fun filt Ostar hLoc hOU hOV => (target_predX4 hd P w hw K hg Gn filt Ostar hLoc hOU hOV).1

/-- **PREDX v4 is not v3 PREDX renamed** at `Π = permBare P w` (from `predX4_nonvacuous`): the
end-sentinel run wall meets the `O_*` hypotheses of `target_predX4` and lies outside `univ2`. -/
theorem predX4_nonvacuous_permBare {V : Type} [Fintype V] [DecidableEq V] {d t : ℕ} (hd : 0 < d)
    (P : DirectedProblem V d) (w : Word d t) (K : PhiConst2) (hg : 1 ≤ K.g) (δ : ℕ × ℕ × ℕ)
    (filt : IRec2 d → IRec2 d → Prop) (hf : filt (wallRun hd t δ) (wallRun hd t δ)) :
    SpatialLoc4 K (GnRun hd t δ) t ∧
    ({wallRun hd t δ} : Finset (IRec2 d)) ⊆ univ4 K (GnRun hd t δ) t ∧
    ValidR4 K id filt (permBare P w) {wallRun hd t δ} ∧
    ¬ ({wallRun hd t δ} : Finset (IRec2 d)) ⊆ univ2 K (GnRun hd t δ) t :=
  predX4_nonvacuous hd K hg t δ (permBare P w) (mem_permBare_ends P w).1
    (permBare_subset_range P w) filt hf

/-! ## Targets: K-BD on Φ v4 -/

/-- **Target K-BD-INST v4**: `KBDInst` for the concrete Φ v4, constants first, at every instance with
the K-BD value pin v4 (`combination.md:14–17, 102–114`; v3 `target_kbd_inst_d3`, `SCB25K.lean:62`). -/
theorem target_kbd_inst_d4 {d : ℕ} (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (hg : 1 ≤ K.g)
    (hB26 : B26IfaceStmt d) (hH60 : SCTies.H60Stmt) (hW9 : W9WitnessIface)
    (Src : KBDSrc) (hSrc : Src.Ok d) (rad : KBDTol → ℝ × ℝ × ℝ)
    (hrad : ∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) :
    ∃ (cStar C26 : ℝ), 0 < cStar ∧ 1 ≤ C26 ∧
      ∀ χ χ' ξ ρ : ℝ, 0 < χ → 0 < χ' → χ' ≤ 1 / 2 → 0 < ξ → 0 < ρ →
        ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
          ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
            (Qd : AH.Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (T : ℝ)
            {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
            (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
            (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
            AH.admCard (Fintype.card V) n →
            KBDValsAt4 K P Qd n T X Gn Vl Src rad →
            KBDInst P Qd Dp rb bexp n T (phiB25D4 K P X Gn Vl Dp rb bexp n T) cStar C26 K.g
              Src.cW (cPiB25 d) Src.B0 ρ χ χ' ξ ρu ν rv := by
  obtain ⟨hZ, hcU, hCU, hC₀, hB0, hCmk, hN, hεt, hεκ, hCext⟩ := hSrc
  obtain ⟨cStar, C26, hcS, hC26, hB26i⟩ := b26_inst4 hd hB26 Src
    ⟨hZ, hcU, hCU, hC₀, hB0, hCmk, hN, hεt, hεκ, hCext⟩
  refine ⟨cStar, C26, hcS, hC26, ?_⟩
  intro χ χ' ξ ρ hχ hχ' hχ'2 hξ hρ
  obtain ⟨η, α, ξ30, ξL, hη, hα, hξ30, hξL, hb30⟩ :=
    b30Main_of_target (d := d) K.g Src.Ddeg (cPiB25 d) Src.Cmk (cPiB25_nonneg d) hCmk hχ
  obtain ⟨q₀, hq₀, hties⟩ := ties_inst hH60 hN hεt hεκ hCext (cPiB25_nonneg d) hχ'
    (by linarith)
  set τ : KBDTol := ⟨χ, χ', ξ, ρ, η, α, ξ30, ξL, q₀⟩ with hτdef
  have hτ : τ.Pos := ⟨hχ, hχ', hχ'2, hξ, hρ, hη, hα, hξ30, hξL, hq₀⟩
  obtain ⟨hρu, hν, hrv⟩ := hrad τ hτ
  refine ⟨(rad τ).1, (rad τ).2.1, (rad τ).2.2, hρu, hν, hrv, ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t T Tag _ _ X hℓ Gn Vl hn hVals
  obtain ⟨pin, hEU0, hR3, hmeas, hZint, hb29, hpt⟩ := hVals τ hτ
  have hd1 : 1 ≤ d := by omega
  have hsc1 := scoreB26_ge_one K P X pin.EU hEU0 hC₀
  refine ⟨carrierD4 hd K hK P Qd Dp rb bexp n T X hℓ Gn Vl (scoreB26 K P X pin.EU Src.C₀) hsc1
    pin.lpred hZint hb29, rfl, ?_, ?_⟩
  · exact hB26i K hK P Qd n T X hℓ Gn Vl hn pin.EU hEU0 hR3 hmeas
  · intro u hu z hz v hv
    refine ⟨?_, ?_⟩
    · -- B28-INST
      intro η₀ a w hbare hmask
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hB28⟩ := hpt u hu z hz v hv w η₀ a hbare hmask
      exact b28_inst (pin.pt w η₀ a u z v).b28 w (pin.lpred η₀ a u z v) hB28
    · -- decor_at
      intro w η₀ a hbare hmask
      have hP := hpt u hu z hz v hv w η₀ a hbare hmask
      set pd := pin.pt w η₀ a u z v with hpd
      set E := scoreB26 K P X pin.EU Src.C₀ w η₀ a with hEdef
      obtain ⟨hW1, hW2, hW3, hW4, hDEC, hCE, hM4, hcen, hmod, hcL, hcopy, hXfXt, hTP, hB28⟩ := hP
      have hE1 : 1 ≤ E := hsc1 w η₀ a
      have hPiE : ((permBare P w).card : ℝ) ≤ cPiB25 d * E :=
        (target_pi_count_rObs hd1 P w hbare).2.2 E (scoreB26_ge K P X pin.EU hEU0 hC₀ w η₀ a)
      have hT : ∀ D, ∃ b60 : ℝ, TiesPerTypeIface (pd.MD D).reqSys (χ' / 2) E b60 ∧
          b60 ≤ χ' / 8 * E := fun D =>
        hties q₀ hq₀.le le_rfl (pd.MD D).reqSys (pd.ties D) E ((permBare P w).card : ℝ) hE1
          (Nat.cast_nonneg _) hPiE (hTP D)
      choose b60D hb60D using hT
      have hPX := predXMain4_of_target hd1 P w hbare K hg Gn
      refine ⟨E, pd.Dec, inferInstance, pd.MD, pd.wtD, pd.kD, pd.rD, b60D, by linarith, le_rfl,
        hPiE, fun D => (hW1 D).1, ?_, hCE, ?_, hb60D, hW2, ?_⟩
      · -- DEC-ID
        intro ρ'
        exact dec_id4 K P X Gn Vl w ρ' η₀ a u z v (pd.decOf ρ') (fun D => (pd.wtD D : ℂ))
          (fun D => (pd.MD D).Zdec ρ') (hDEC ρ')
      · -- P4-INST
        intro D
        refine ⟨hM4 D, hcen D, hmod D, fun L => ?_⟩
        exact p4_percopy4 K Gn (permBare P w) hχ.le hη.le hb30 hPX (pd.MD D) L (pd.Wsel D L)
          (pd.copy D L) _ E (hcL D L) (fun s => hcopy D L s) ((hM4 D).1 L).le
          (hXfXt D L).1 (hXfXt D L).2
      · -- W9-INST
        exact w9_inst hW9 (by linarith) hρ.le Src.cW K.g (permBare P w) pd.wtD pd.kD pd.rD pd.wcode
          (fun D => (hW1 D).2) hW2 hW3 hW4

/-- **Target K-BD on Φ v4**: the `RDHyps2.kbd` body for the concrete `phiB25D4`, constants first
(X3 ∘ K-BD-INST v4; `combination.md:14–17`; v3 `target_kbd_d3`, `SCB25K.lean:136`). -/
theorem target_kbd_d4 {d : ℕ} (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (hg : 1 ≤ K.g)
    (hB26 : B26IfaceStmt d) (hH60 : SCTies.H60Stmt) (hW9 : W9WitnessIface)
    (Src : KBDSrc) (hSrc : Src.Ok d) (rad : KBDTol → ℝ × ℝ × ℝ)
    (hrad : ∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) :
    ∃ CB : ℝ, 1 ≤ CB ∧ ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
          (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
          (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
          AH.admCard (Fintype.card V) n →
          KBDValsAt4 K P Qd n T X Gn Vl Src rad →
          ∀ CB' : ℝ, CB ≤ CB' →
            KBDBody hd P Qd (phiB25D4 K P X Gn Vl Dp rb bexp n T) ρu ν rv CB' n T := by
  obtain ⟨cStar, C26, hcS, hC26, hInst⟩ :=
    target_kbd_inst_d4 hd K hK hg hB26 hH60 hW9 Src hSrc rad hrad
  obtain ⟨CB, χ, χ', ε, ξ, ρ, hCB, hχ, hχ', hχ'2, hε, hξ, hρ, hrate, hX3⟩ :=
    target_kbd_inst hd hW9 K.g Src.cW hcS hC26 (cPiB25_nonneg d) hSrc.2.2.2.2.1
  obtain ⟨ρu, ν, rv, hρu, hν, hrv, hI⟩ := hInst χ χ' ξ ρ hχ hχ' hχ'2 hξ hρ
  refine ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, ?_⟩
  intro V _ _ m P Qd Dp hDp rb bexp n t T hT Tag _ _ X hℓ Gn Vl hn hVals CB' hCB'
  exact hX3 P Qd Dp hDp rb bexp n t T hT _ ρu ν rv CB' hCB'
    (hI P Qd Dp rb bexp n t T X hℓ Gn Vl hn hVals)

/-- **Target K-BD on the actual Φ v4** (`mkIn4Pi … .phi`; PHI-EQ through K-ID v4's direct form
`KIDPhiDirectStmt4`; `combination.md:14–17`; v3 `target_kbd_phi3`, `SCB25K.lean:163`). -/
theorem target_kbd_phi4 {d : ℕ} (hd : 2 ≤ d) (K : PhiConst2) (hK : K.Ok) (hg : 1 ≤ K.g)
    (hB26 : B26IfaceStmt d) (hH60 : SCTies.H60Stmt) (hW9 : W9WitnessIface)
    (hKID : KIDPhiDirectStmt4)
    (Src : KBDSrc) (hSrc : Src.Ok d) (rad : KBDTol → ℝ × ℝ × ℝ)
    (hrad : ∀ τ : KBDTol, τ.Pos → 0 < (rad τ).1 ∧ 0 < (rad τ).2.1 ∧ 0 < (rad τ).2.2) :
    ∃ CB : ℝ, 1 ≤ CB ∧ ∃ ρu ν rv : ℝ, 0 < ρu ∧ 0 < ν ∧ 0 < rv ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : AH.Quadrature d m) (Dp : V → ℝ), (∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) →
        ∀ (rb bexp n t : ℕ) (T : ℝ), 0 ≤ T →
        ∀ {Tag : Type} [Fintype Tag] [DecidableEq Tag] (X : Hid3.HidIdx3 V d)
          (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (Gn : UnivGen d)
          (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V),
          AH.admCard (Fintype.card V) n →
          KBDValsAt4 K P Qd n T X Gn Vl Src rad →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m), (P.bareRun w).isSome = true →
            Z12CodeAtBare4 K P X.toV2 (Vl.toVals2 P.G) (w, ρ') (univ4 K Gn t)) →
          (∀ (w : Word d t) (ρ' : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
            ∑ a : (mkIn4Pi K P X Gn Vl (piBare P)).toIn2.A20H K,
              ((mkIn4Pi K P X Gn Vl (piBare P)).toIn2.a20Law K a : ℂ) *
                MvPolynomial.aeval (PhiIn.evalAt u z v)
                  ((mkIn4Pi K P X Gn Vl (piBare P)).phiPoly K t (w, ρ') η a v))
            (X.muPhi3 K P)) →
          ∀ CB' : ℝ, CB ≤ CB' →
            KBDBody hd P Qd (phiB25V4 K P X Gn Vl Dp rb bexp n T) ρu ν rv CB' n T := by
  obtain ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, hD4⟩ :=
    target_kbd_d4 hd K hK hg hB26 hH60 hW9 Src hSrc rad hrad
  refine ⟨CB, hCB, ρu, ν, rv, hρu, hν, hrv, ?_⟩
  intro V _ _ m P Qd Dp hDp rb bexp n t T hT Tag _ _ X hℓ Gn Vl hn hVals hcode hint CB' hCB'
  refine kbdBody_congr hd P Qd _ _ ρu ν rv CB' n T ?_
    (hD4 P Qd Dp hDp rb bexp n t T hT X hℓ Gn Vl hn hVals CB' hCB')
  intro w ρ' hlive u _ z _ v _
  have hbare : (P.bareRun w).isSome = true := by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
    obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
    simp [hbs]
  exact (hKID K hK P X hℓ Gn Vl (piBare P) _ (w, ρ') u z v (hint w ρ' u z v) hbare
    (hcode w ρ' hbare)).symm

end CritFPTAS.SCB25
