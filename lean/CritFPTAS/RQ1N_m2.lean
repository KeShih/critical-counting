import CritFPTAS.RQ1Defs
import CritFPTAS.ahm2bFinal

/-!
# R-Q1 node proofs: C5 (the M2 readout, primed)

Frozen statements: `lean/CritFPTAS/RQ1Nodes.lean` (skeleton; sha256 in `RQ1-design.md` §4).
Each theorem below is the frozen node statement verbatim, in namespace `CritFPTAS.AH.RQ1N`, proved by
a **verbatim copy of the frozen root proof** it is named after, with only the asserted edits
listed in `RQ1-design.md` §3 (generator `scratch/rq1/gen/nodes.py`, every edit count asserted).
This file imports only sorry-free modules (`RQ1Defs` and the root).

Copied from: `AH.coefRead_of_readout` (`ahm2bFinal.lean:614`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.AH.RQ1N

open Finset MeasureTheory

/-- **C5 (node). M2: the readout gives `CoefRead`, primed** (`readout.md:135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"; `combination.md:120–126`):
`coefRead_of_readout` (`ahm2bFinal.lean:614`) from `ReadoutHypq` to `CoefReadq`; `phiRead` and
`k2_cutoff` are reused unchanged.  Proof: verbatim copy. -/
theorem coefReadq_of_readoutq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (h : ReadoutHypq d hd Qd R) : CoefReadq d hd Qd R := by
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  -- the static loss first (PHIREAD, review H1), then the model constants at that loss
  obtain ⟨ε, hε0, hread0⟩ := phiRead hd Qd R rb bexp
  obtain ⟨K, hK, hmod⟩ := hb bexp hbexp ε hε0
  intro CT Cd D₀
  set CT' : ℝ := max CT 0 with hCT'def
  set Cd' : ℝ := max Cd 0 with hCd'def
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  -- K2-CUT at precision `D₀ + 1`
  obtain ⟨Cz, Cv, lam, hCz, hCv, hlam, hcut⟩ := k2_cutoff hd K hK CT' Cd' (D₀ + 1) hCT' hCd'
  -- PHIREAD at the precision absorbing the number of retained coefficients
  set Dr : ℝ := D₀ + 1 + (Cz + 2) + (Cv + 2) with hDrdef
  obtain ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadm, ha, hκa, hBa, -, hC₁, hread⟩ :=
    hread0 K hK CT' Cd' Cz Cv Dr hCT' hCd' hCz hCv
  have hadm' := hadm
  obtain ⟨-, -, hκ, hc, -, -, -, -, -⟩ := hadm'
  refine ⟨κ, c, B, aA2, CH, CQ, r₁, C₁ + (Cz + 2) + (Cv + 2), hκ, hc, ha, hκa, hBa,
    by linarith, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hV hD T hT0 hT1 α hα
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have hL0 : 0 < scaleL n s := by linarith
  have hT1' : T ≤ CT' * scaleL n s :=
    hT1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  have hα' : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd' * scaleL n s :=
    hα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  obtain ⟨𝓜, hH⟩ := hmod ξ κ c B CH CQ Ccap r₁ hadm V P Dp n t s T hs0 hs1 hn hV hD hT0
  set 𝔗 := readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁ with h𝔗
  set Nz : ℕ := cutL Cz n s with hNz
  set Nv : ℕ := cutL Cv n s with hNv
  -- the readouts of the retained coefficients
  have hex : ∀ kb : ℕ × ℕ, ∃ f : Fn d, InGaugeT P 𝔗 (gaugeExp C₁ n s) f ∧
      (kb.1 ≤ Nz → kb.2 ≤ Nv → (P.toTree hd).levelNormSq (fun tt w => f tt w -
        levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w) t ≤
          Real.exp (-Dr * scaleL n s) ^ 2) := by
    intro kb
    by_cases hk : kb.1 ≤ Nz ∧ kb.2 ≤ Nv
    · obtain ⟨f, hf1, hf2⟩ := hread V P Dp n t s T hs0 hs1 hn hD hT0 hT1' 𝓜 hH α kb.1 kb.2 hα'
        hk.1 hk.2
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
      lam Nv β * (𝓜.phiLet w α k β).re) with hG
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
          (levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) := by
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
          levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t).trans ?_
      have hterm : ∀ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1),
          |lam Nv kb.2| * Real.sqrt ((P.toTree hd).levelNormSq (fun tt w =>
            levFn t (fun w => (𝓜.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t) ≤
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

end CritFPTAS.AH.RQ1N
