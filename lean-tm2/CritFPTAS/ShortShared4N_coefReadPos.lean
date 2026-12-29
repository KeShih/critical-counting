import CritFPTAS.ShortShared4AH
import CritFPTAS.AHM2v2Final

/-!
# Node `coefReadPos` (READOUT-ASM v4.1, `ShortShared4Nodes.lean`): proof

`coefReadPos_proof : NCoefReadPosStmt` — the M2 v2 ledger theorem on the nonempty paths.  The proof is the
proof text of the root theorem `AH.coefReadOn_of_readout_v2` (`AHM2v2Final.lean:435`) verbatim, with the one
instance clause `1 ≤ t` introduced (`ht1`) and passed to the readout model.  Sorry-free; standard axioms.
Root patch V41-7 (`reports/V41ROOT-design.md`): the readout model is asked only on the window `1 ≤ CH`, `1 ≤ CQ`;
PHIREAD is called at `max Cz 1` (its statement exposes `Cz ≤ CH`) and at `K' = {K with Creq := K.Creq + 1}`
(`RDHyps2` and `RDConst.Ok` do not read `Creq`, so `K'` is interchangeable with `K` there), which gives `CQ ≥ CH`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4.N

open Finset MeasureTheory CritFPTAS.AH

/-- **Node `coefReadPos`**: `ReadoutHyp2OnPos … Adm → CoefReadOnPos … Adm`. -/
theorem coefReadPos_proof : NCoefReadPosStmt := by
  intro d hd m Qd R Adm h
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  -- the static loss first (PHIREAD, review H1), then the model constants at that loss
  obtain ⟨ε, hε0, hread0⟩ := phiRead_v2 hd Qd R rb bexp
  obtain ⟨K, hK, hmod⟩ := hb bexp hbexp ε hε0
  -- V41-7: PHIREAD is called at `K'` (request-length ratio `Creq + 1`, so `CQ ≥ CH`), which `RDHyps2` and `Ok`
  -- do not read; its tuple is then `ReadoutAdm` at `K` with `1 ≤ CH` (`Cz' = max Cz 1 ≤ CH`) and `1 ≤ CQ`
  set K' : RDConst := { K with Creq := K.Creq + 1 } with hK'def
  have hK' : K'.Ok := hK
  intro CT Cd D₀
  set CT' : ℝ := max CT 0 with hCT'def
  set Cd' : ℝ := max Cd 0 with hCd'def
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  -- K2-CUT at precision `D₀ + 1`
  obtain ⟨Cz, Cv, lam, hCz, hCv, hlam, hcut⟩ := k2_cutoff_v2 hd K hK CT' Cd' (D₀ + 1) hCT' hCd'
  -- PHIREAD at the precision absorbing the number of retained coefficients
  set Dr : ℝ := D₀ + 1 + (Cz + 2) + (Cv + 2) with hDrdef
  obtain ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadmK', ha, hκa, hBa, hCzCH, hC₁, hread⟩ :=
    hread0 K' hK' CT' Cd' (max Cz 1) Cv Dr hCT' hCd' (hCz.trans (le_max_left _ _)) hCv
  obtain ⟨a1, a2, hκ, hc, a5, hCH0, hreqK', a8, a9⟩ := hadmK'
  have hCH1 : 1 ≤ CH := (le_max_right Cz 1).trans hCzCH
  have hCr : (0 : ℝ) ≤ K.Creq := Nat.cast_nonneg _
  have hreqK : ((K.Creq + 1 : ℕ) : ℝ) * CH ≤ CQ := hreqK'
  push_cast at hreqK
  have hCQ1 : 1 ≤ CQ := by nlinarith
  have hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ :=
    ⟨a1, a2, hκ, hc, a5, hCH0, by nlinarith, a8, a9⟩
  refine ⟨κ, c, B, aA2, CH, CQ, r₁, C₁ + (Cz + 2) + (Cv + 2), hκ, hc, ha, hκa, hBa,
    by linarith, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hAdm hD ht1 T hT0 hT1 α hα
  have hL1 : 1 ≤ scaleL n s := AH.one_le_scaleL hs0 hs1
  have hL0 : 0 < scaleL n s := by linarith
  have hT1' : T ≤ CT' * scaleL n s :=
    hT1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  have hα' : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd' * scaleL n s :=
    hα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  obtain ⟨𝓜, hH⟩ := hmod ξ κ c B CH CQ Ccap r₁ hadm hCH1 hCQ1 V P Dp n t s T hs0 hs1 hn hAdm hD hT0 ht1
  have hH' : RDHyps2 hd 𝓜 K' ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R := { hH with }
  have hNz' : cutL Cz n s ≤ cutL (max Cz 1) n s :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  set 𝔗 := readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁ with h𝔗
  set Nz : ℕ := cutL Cz n s with hNz
  set Nv : ℕ := cutL Cv n s with hNv
  -- the readouts of the retained coefficients
  have hex : ∀ kb : ℕ × ℕ, ∃ f : Fn d, InGaugeT P 𝔗 (gaugeExp C₁ n s) f ∧
      (kb.1 ≤ Nz → kb.2 ≤ Nv → (P.toTree hd).levelNormSq (fun tt w => f tt w -
        levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w) t ≤
          Real.exp (-Dr * scaleL n s) ^ 2) := by
    intro kb
    by_cases hk : kb.1 ≤ Nz ∧ kb.2 ≤ Nv
    · obtain ⟨f, hf1, hf2⟩ := hread V P Dp n t s T hs0 hs1 hn hD hT0 hT1' 𝓜 hH' α kb.1 kb.2 hα'
        (hk.1.trans hNz') hk.2
      exact ⟨f, hf1, fun _ _ => hf2⟩
    · exact ⟨fun _ _ => 0, (inGaugeT_zero P 𝔗).mono (Real.exp_pos _).le,
        fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose f hf using hex
  have hlam1 : ∀ β, |lam Nv β| ≤ 1 := fun β => by
    rw [abs_of_nonneg (hlam Nv β).1]; exact (hlam Nv β).2
  have hNz1 : ((Nz + 1 : ℕ) : ℝ) ≤ Real.exp ((Cz + 2) * scaleL n s) := cutL_succ_le_exp hCz hs0 hs1
  have hNv1 : ((Nv + 1 : ℕ) : ℝ) ≤ Real.exp ((Cv + 2) * scaleL n s) := cutL_succ_le_exp hCv hs0 hs1
  refine ⟨fun tt w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), lam Nv β * f (k, β) tt w,
    ?_, ?_⟩
  · -- the gauge
    refine (InGaugeT.sum (range (Nz + 1)) fun k _ =>
      InGaugeT.mix (range (Nv + 1)) (fun β => lam Nv β) fun β _ => (hf (k, β)).1).mono ?_
    have h1 : ∀ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), |lam Nv β| * gaugeExp C₁ n s ≤
        ((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s := by
      intro k _
      calc ∑ β ∈ range (Nv + 1), |lam Nv β| * gaugeExp C₁ n s
          ≤ ∑ β ∈ range (Nv + 1), 1 * gaugeExp C₁ n s :=
            Finset.sum_le_sum fun β _ =>
              mul_le_mul_of_nonneg_right (hlam1 β) (Real.exp_pos _).le
        _ = ((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s := by simp
    calc ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), |lam Nv β| * gaugeExp C₁ n s
        ≤ ∑ k ∈ range (Nz + 1), ((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s := Finset.sum_le_sum h1
      _ = ((Nz + 1 : ℕ) : ℝ) * (((Nv + 1 : ℕ) : ℝ) * gaugeExp C₁ n s) := by simp
      _ ≤ Real.exp ((Cz + 2) * scaleL n s) *
            (Real.exp ((Cv + 2) * scaleL n s) * gaugeExp C₁ n s) :=
          mul_le_mul hNz1 (mul_le_mul_of_nonneg_right hNv1 (Real.exp_pos _).le)
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = gaugeExp (C₁ + (Cz + 2) + (Cv + 2)) n s := by
          unfold gaugeExp; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  · -- the error: K2-CUT, then the retained readouts
    set G : Fn d := levFn t (fun w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1),
      lam Nv β * (𝓜.base.phiLet w α k β).re) with hG
    set F : Fn d := fun tt w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1),
      lam Nv β * f (k, β) tt w with hF
    have hcutα := hcut P Qd (fun v => (Dp v : ℝ)) rb bexp n t s T R 𝓜 ε ξ Ccap hs0 hs1 hT0 hT1' hH
      α hα'
    -- the cutoff part
    have hA : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - G tt w) t) ≤
        Real.exp (-(D₀ + 1) * scaleL n s) :=
      (Real.sqrt_le_left (Real.exp_pos _).le).mpr hcutα
    -- the readout part, by Minkowski over the retained indices
    have hGF : (fun tt w => G tt w - F tt w) = fun tt w =>
        ∑ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1), lam Nv kb.2 *
          (levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) := by
      funext tt w
      rw [hG, hF, levFn_sum, ← Finset.sum_sub_distrib, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    have hB' : Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => G tt w - F tt w) t) ≤
        Real.exp (-(D₀ + 1) * scaleL n s) := by
      rw [hGF]
      refine (levelNorm_sum_mul_le (P.toTree hd) (range (Nz + 1) ×ˢ range (Nv + 1))
        (fun kb => lam Nv kb.2) (fun kb tt w =>
          levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t).trans ?_
      have hterm : ∀ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1),
          |lam Nv kb.2| * Real.sqrt ((P.toTree hd).levelNormSq (fun tt w =>
            levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t) ≤
          1 * Real.exp (-Dr * scaleL n s) := by
        intro kb hkb
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkb
        refine mul_le_mul (hlam1 _) ?_ (Real.sqrt_nonneg _) zero_le_one
        rw [levelNormSq_sub_comm]
        exact (Real.sqrt_le_left (Real.exp_pos _).le).mpr
          ((hf kb).2 (by omega) (by omega))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
        nsmul_eq_mul, one_mul]
      calc ((((Nz + 1) * (Nv + 1) : ℕ) : ℝ)) * Real.exp (-Dr * scaleL n s)
          = ((Nz + 1 : ℕ) : ℝ) * ((Nv + 1 : ℕ) : ℝ) * Real.exp (-Dr * scaleL n s) := by
            push_cast; ring
        _ ≤ Real.exp ((Cz + 2) * scaleL n s) * Real.exp ((Cv + 2) * scaleL n s) *
              Real.exp (-Dr * scaleL n s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hNz1 hNv1 (Nat.cast_nonneg _)
              (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (-(D₀ + 1) * scaleL n s) := by
            rw [← Real.exp_add, ← Real.exp_add, hDrdef]; ring_nf
    -- combine (Minkowski) and absorb the factor `2`
    have hsplit : (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - F tt w) =
        (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - G tt w) +
          (fun tt w => G tt w - F tt w) := by
      funext tt w; simp only [Pi.add_apply]; ring
    have hsum : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - F tt w) t) ≤
        Real.exp (-D₀ * scaleL n s) := by
      rw [hsplit]
      refine (levelNorm_add_le (P.toTree hd) _ _ t).trans ?_
      have h2 : 2 * Real.exp (-(D₀ + 1) * scaleL n s) ≤ Real.exp (-D₀ * scaleL n s) := by
        have he : Real.exp (-(D₀ + 1) * scaleL n s) =
            Real.exp (-D₀ * scaleL n s) * Real.exp (-scaleL n s) := by
          rw [← Real.exp_add]; ring_nf
        have hL2 : 2 * Real.exp (-scaleL n s) ≤ 1 := by
          have h3 : Real.exp (-scaleL n s) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
          have h4 : Real.exp (-1) < 1 / 2 := by
            have := Real.exp_one_gt_d9
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
            linarith
          linarith
        rw [he]
        nlinarith [Real.exp_pos (-D₀ * scaleL n s)]
      linarith
    rw [levelNormSq_sub_comm]
    exact (Real.sqrt_le_left (Real.exp_pos _).le).mp hsum

end CritFPTAS.ShortShared4.N
