import CritFPTAS.MSATabDefs
import CritFPTAS.AHM2v2Final
import CritFPTAS.ShortShared4N_coefReadT0

/-! Node `coefReadNat_of_readout` (`MSATabNodes.lean:51`), proof via `AHM2v2Final.lean:330,435`. -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset MeasureTheory

section Helpers

open AH Classical

/-- `phiRead_v2` (`AHM2v2Final.lean:330`) with natural cutoff constants `CH, CQ : ℕ`. -/
private theorem phiRead_nat {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R rb bexp : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : RDConst, K.Ok → ∀ (CT Cd Cz Cv D : ℝ), 0 ≤ CT → 0 ≤ Cd → 0 ≤ Cz →
      0 ≤ Cv →
    ∃ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (aA2 : ℝ) (CH CQ : ℕ) (Ccap : ℝ) (r₁ : ℕ) (C₁ : ℝ),
      ReadoutAdm d K rb ξ κ c B (CH : ℝ) (CQ : ℝ) Ccap r₁ ∧ 0 < aA2 ∧
      (κ : ℝ) * Real.exp aA2 < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ Cz ≤ (CH : ℝ) ∧
      0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
        (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
        0 ≤ T → T ≤ CT * scaleL n s →
        ∀ 𝓜 : RDModel2 P Qd t (cutL (CH : ℝ) n s) (cutL (CQ : ℝ) n s) r₁ κ c B,
          RDHyps2 hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
          ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
            k ≤ cutL Cz n s → β ≤ cutL Cv n s →
            ∃ f : Fn d,
              InGaugeT P (readTable P (cutL (CH : ℝ) n s) κ c B (cutL (CQ : ℝ) n s) r₁)
                (gaugeExp C₁ n s) f ∧
              (P.toTree hd).levelNormSq (fun tt w => f tt w -
                levFn t (fun w => (𝓜.base.phiLet w α k β).re) tt w) t ≤
                Real.exp (-D * scaleL n s) ^ 2 := by
  obtain ⟨ϑ, p₀, p₁, aH, hϑ1, hϑ2, hp1, hp01, -, haH, hpa, κ, hκ0, hκ1, hκp, -, c, hc0, hcm, aA2,
    ha0, hκa, ⟨B₀, hB₀⟩, b, hb0, hbθ, ε₀, hε₀, hε⟩ := readout_params hd
  obtain ⟨hε₀b, hε₀q⟩ := hε ε₀ hε₀ le_rfl
  obtain ⟨εS, hεS, hSK⟩ :=
    rd8_S_v2 hd hϑ1 hϑ2 (by linarith) ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩ hκp
  obtain ⟨εD, hεD, hDK⟩ :=
    rd9_D_v2 hd haH hb0 hbθ hε₀ hε₀b ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩ hε₀q
  set εl : ℝ := min εS εD with hεldef
  have hεl0 : 0 < εl := lt_min hεS hεD
  refine ⟨εl, hεl0, fun K hK CT Cd Cz Cv D hCT hCd hCz hCv => ?_⟩
  obtain ⟨-, -, -, -, -, -, hrad, -, -, h19, -, h26, -⟩ := id hK
  obtain ⟨b₀, ξS, hb₀, hξS, hS⟩ := hSK K hK εl hεl0 (min_le_left _ _)
  obtain ⟨ξD, hξD, hDm⟩ := hDK K hK εl hεl0 (min_le_right _ _)
  set ξ : ℝ := min (min ξS ξD) (1 / 2) with hξdef
  have hξ0 : 0 < ξ := lt_min (lt_min hξS hξD) (by norm_num)
  have hξ1 : ξ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hξS' : ξ ≤ ξS := le_trans (min_le_left _ _) (min_le_left _ _)
  have hξD' : ξ ≤ ξD := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc₁ : (0 : ℝ) ≤ 4 * aH * Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  obtain ⟨B₁, hB₁⟩ := rdQ_moment_v2 hd K hK (4 * aH * Real.log 2) hc₁
  set B : ℕ := max (max B₀ B₁) (2 * (d + 2)) with hBdef
  obtain ⟨CQm, hCQm, hQ⟩ := hB₁ B (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨hBa, -⟩ := hB₀ B (le_trans (le_max_left _ _) (le_max_left _ _))
  have hB2 : 2 * (d + 2) ≤ B := le_max_right _ _
  obtain ⟨t₀S, ht₀S, hS'⟩ := hS ξ hξ0 hξS'
  obtain ⟨t₀D, ht₀D, hD'⟩ := hDm ξ hξ0 hξD'
  set t₀ : ℝ := min (min t₀S t₀D) (min 1 (K.ru B)) with ht₀def
  have ht₀0 : 0 < t₀ := lt_min (lt_min ht₀S ht₀D) (lt_min one_pos (hrad B).1)
  have ht₀1 : t₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht₀u : t₀ ≤ K.ru B := le_trans (min_le_right _ _) (min_le_right _ _)
  have ht₀S' : t₀ ≤ t₀S := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht₀D' : t₀ ≤ t₀D := le_trans (min_le_left _ _) (min_le_right _ _)
  set CH : ℕ := ⌈Cz + Cv + Cd + 1⌉₊ with hCHdef
  have hCH_ge : Cz + Cv + Cd + 1 ≤ (CH : ℝ) := Nat.le_ceil _
  set Ccap : ℝ := ((K.Caux : ℝ) + 1) * ((CH : ℝ) + 1) with hCcapdef
  set CQ : ℕ := K.Creq * CH with hCQdef
  set r₁ : ℕ := rb + 2 + K.Cball with hr₁def
  have hadm : ReadoutAdm d K rb ξ κ c B (CH : ℝ) (CQ : ℝ) Ccap r₁ := by
    refine ⟨hξ0, hξ1, ⟨hκ0, hκ1⟩, ⟨hc0, hcm⟩, hB2, Nat.cast_nonneg _, ?_, ?_, le_rfl⟩
    · exact le_of_eq (by rw [hCQdef, Nat.cast_mul])
    · have : (0 : ℝ) ≤ K.Caux := Nat.cast_nonneg _
      rw [hCcapdef]
      nlinarith
  set C19 : ℝ := K.C19 b₀ with hC19def
  have hC19 : 0 ≤ C19 := (h19 b₀ hb₀).2
  set CS : ℝ := 3 * C19 + C19 * CT + 1 with hCSdef
  set CD : ℝ := 3 * K.C26 + K.C26 * CT + 1 with hCDdef
  set CQe : ℝ := CQm * (1 + CT) with hCQedef
  obtain ⟨C₁, hC₁, hread⟩ := rd11_combine_v2 hd K hK hp1 hp01 haH hpa ht₀0 ht₀1 rb bexp εl ξ κ c B
    (CH : ℝ) (CQ : ℝ) Ccap r₁ hadm ht₀u CS CD CQe CT Cd Cz Cv D hCT hCd hCz hCv hCH_ge le_rfl
  refine ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadm, ha0, hκa, hBa, by linarith, hC₁, ?_⟩
  intro V _ _ P Dp n t s T hs0 hs1 hn hD hT0 hT1 𝓜 hH α k β hα hk hβ
  refine hread P Qd R Dp n t s T hs0 hs1 hn hD hT0 hT1 𝓜 hH
    (𝓜.r19At n T (K.c19 b₀) b₀) (𝓜.b26At n T K.c26)
    (fun η => 𝓜.r19At_nonneg n T _ _ η) (hH.r19 b₀ hb₀).1
    ((hH.r19 b₀ hb₀).2.trans (poly_exp_le hC19 hCT hs0 hs1 hT0 hT1))
    (fun η => 𝓜.b26At_nonneg n T _ η) hH.b26.1
    (hH.b26.2.trans (poly_exp_le h26 hCT hs0 hs1 hT0 hT1))
    (fun η y hy => hS' t₀ ht₀0 ht₀S' P Qd _ rb bexp n t s T R 𝓜 Ccap hH η y hy)
    (fun η y hy => hD' t₀ ht₀0 ht₀D' P Qd _ rb bexp n t s T R 𝓜 Ccap hH η y hy) ?_ ?_ α k β hα hk hβ
  · obtain ⟨hint, hle⟩ := hQ P Qd _ rb bexp n t s T R 𝓜 εl ξ Ccap hξ0 hξ1 ⟨hκ0, hκ1⟩ ⟨hc0, hcm⟩
      hs0 hs1 hT0 hH
    refine ⟨hint, hle.trans (Real.exp_le_exp.2 ?_)⟩
    have h1 : scaleL n s + T ≤ (1 + CT) * scaleL n s := by
      have e1 : (1 + CT) * scaleL n s = scaleL n s + CT * scaleL n s := by ring
      rw [e1]; linarith
    calc CQm * (scaleL n s + T) ≤ CQm * ((1 + CT) * scaleL n s) :=
          mul_le_mul_of_nonneg_left h1 hCQm
      _ = CQe * scaleL n s := by rw [hCQedef]; ring
  · exact rd5_identity_v2 hd 𝓜 K hK εl ξ Ccap _ rb bexp n s T R hH ⟨hξ0, hξ1⟩ ⟨hκ0, hκ1⟩
      ⟨hc0, hcm⟩ (by
        have hcap := cap_le (Caux := K.Caux) (Cz := (CH : ℝ) - 1) (n := n) (by linarith) hs0 hs1
        simpa [hCcapdef] using hcap)

end Helpers

/-- **TC-1 (COEFREAD-NAT)** (`AHM2v2Final.lean:435` with natural `CH, CQ`). -/
theorem coefReadNat_of_readout_proof (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ)
    (h : ShortShared4.ReadoutHyp2OnPos d hd Qd R AH.admCard) : CoefReadNat d hd Qd R := by
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  obtain ⟨ε, hε0, hread0⟩ := phiRead_nat hd Qd R rb bexp
  obtain ⟨K, hK, hmod⟩ := hb bexp hbexp ε hε0
  -- ShortShared4N_coefReadPos.lean:37. Only the admissibility ratio reads Creq.
  let K' : AH.RDConst := { K with Creq := K.Creq + 1 }
  have hK' : K'.Ok := hK
  intro CT Cd D₀
  set CT' : ℝ := max CT 0 with hCT'def
  set Cd' : ℝ := max Cd 0 with hCd'def
  have hCT' : 0 ≤ CT' := le_max_right _ _
  have hCd' : 0 ≤ Cd' := le_max_right _ _
  obtain ⟨Cz, Cv, lam, hCz, hCv, hlam, hcut⟩ :=
    AH.k2_cutoff_v2 hd K hK CT' Cd' (D₀ + 1) hCT' hCd'
  set Dr : ℝ := D₀ + 1 + (Cz + 2) + (Cv + 2) with hDrdef
  obtain ⟨ξ, κ, c, B, aA2, CH, CQ, Ccap, r₁, C₁, hadmK', ha, hκa, hBa, hCzCH, hC₁, hread⟩ :=
    hread0 K' hK' CT' Cd' (max Cz 1) Cv Dr hCT' hCd' (hCz.trans (le_max_left _ _)) hCv
  obtain ⟨a1, a2, hκ, hc, a5, hCH0, hreqK', a8, a9⟩ := hadmK'
  have hCH1 : 1 ≤ (CH : ℝ) := (le_max_right Cz 1).trans hCzCH
  have hCr : (0 : ℝ) ≤ K.Creq := Nat.cast_nonneg _
  have hreqK : ((K.Creq + 1 : ℕ) : ℝ) * CH ≤ CQ := hreqK'
  push_cast at hreqK
  have hCQ1 : 1 ≤ (CQ : ℝ) := by nlinarith
  have hadm : AH.ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ :=
    ⟨a1, a2, hκ, hc, a5, hCH0, by nlinarith, a8, a9⟩
  have hC : 0 ≤ C₁ + (Cz + 2) + (Cv + 2) := by linarith
  refine ⟨κ, c, B, aA2, CH, CQ, r₁, C₁ + (Cz + 2) + (Cv + 2), hκ, hc, ha, hκa, hBa, hC, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hAdm hD T hT0 hT1 α hα
  have hL1 : 1 ≤ scaleL n s := AH.one_le_scaleL hs0 hs1
  have hL0 : 0 < scaleL n s := by linarith
  rcases Nat.eq_zero_or_pos t with ht | ht
  · -- ShortShared4N_coefReadT0.lean:63. Read the unique word exactly at the chosen gauge.
    subst ht
    let c₀ := AH.coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α 0 default
    refine ⟨fun _ _ => c₀ * 1, ?_, ?_⟩
    · refine ((isTableReading_one P _).inGaugeT_smul c₀).mono ?_
      exact (ShortShared4.N.abs_coefFn_t0_le P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α
        default).trans (Real.one_le_exp (mul_nonneg hC hL0.le))
    · rw [AH.levelNormSq_eq, Fintype.sum_unique]
      simp only [c₀, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      positivity
  have hT1' : T ≤ CT' * scaleL n s :=
    hT1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  have hα' : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd' * scaleL n s :=
    hα.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  obtain ⟨𝓜, hH⟩ :=
    hmod ξ κ c B CH CQ Ccap r₁ hadm hCH1 hCQ1 V P Dp n t s T hs0 hs1 hn hAdm hD hT0 ht
  have hH' : AH.RDHyps2 hd 𝓜 K' ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R := { hH with }
  have hNz' : AH.cutL Cz n s ≤ AH.cutL (max Cz 1) n s :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le)
  set 𝔗 := AH.readTable P (AH.cutL (CH : ℝ) n s) κ c B (AH.cutL (CQ : ℝ) n s) r₁ with h𝔗
  set Nz : ℕ := AH.cutL Cz n s with hNz
  set Nv : ℕ := AH.cutL Cv n s with hNv
  have hex : ∀ kb : ℕ × ℕ, ∃ f : Fn d, InGaugeT P 𝔗 (gaugeExp C₁ n s) f ∧
      (kb.1 ≤ Nz → kb.2 ≤ Nv → (P.toTree hd).levelNormSq (fun tt w => f tt w -
        AH.levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w) t ≤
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
  have hNz1 : ((Nz + 1 : ℕ) : ℝ) ≤ Real.exp ((Cz + 2) * scaleL n s) :=
    AH.cutL_succ_le_exp hCz hs0 hs1
  have hNv1 : ((Nv + 1 : ℕ) : ℝ) ≤ Real.exp ((Cv + 2) * scaleL n s) :=
    AH.cutL_succ_le_exp hCv hs0 hs1
  refine ⟨fun tt w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1), lam Nv β * f (k, β) tt w,
    ?_, ?_⟩
  · refine (InGaugeT.sum (range (Nz + 1)) fun k _ =>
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
  · set G : Fn d := AH.levFn t (fun w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1),
      lam Nv β * (𝓜.base.phiLet w α k β).re) with hG
    set F : Fn d := fun tt w => ∑ k ∈ range (Nz + 1), ∑ β ∈ range (Nv + 1),
      lam Nv β * f (k, β) tt w with hF
    have hcutα := hcut P Qd (fun v => (Dp v : ℝ)) rb bexp n t s T R 𝓜 ε ξ Ccap hs0 hs1 hT0 hT1' hH
      α hα'
    have hA : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => AH.coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - G tt w) t) ≤
        Real.exp (-(D₀ + 1) * scaleL n s) :=
      (Real.sqrt_le_left (Real.exp_pos _).le).mpr hcutα
    have hGF : (fun tt w => G tt w - F tt w) = fun tt w =>
        ∑ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1), lam Nv kb.2 *
          (AH.levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) := by
      funext tt w
      rw [hG, hF, AH.levFn_sum, ← Finset.sum_sub_distrib, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      ring
    have hB' : Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => G tt w - F tt w) t) ≤
        Real.exp (-(D₀ + 1) * scaleL n s) := by
      rw [hGF]
      refine (AH.levelNorm_sum_mul_le (P.toTree hd) (range (Nz + 1) ×ˢ range (Nv + 1))
        (fun kb => lam Nv kb.2) (fun kb tt w =>
          AH.levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t).trans ?_
      have hterm : ∀ kb ∈ range (Nz + 1) ×ˢ range (Nv + 1),
          |lam Nv kb.2| * Real.sqrt ((P.toTree hd).levelNormSq (fun tt w =>
            AH.levFn t (fun w => (𝓜.base.phiLet w α kb.1 kb.2).re) tt w - f kb tt w) t) ≤
          1 * Real.exp (-Dr * scaleL n s) := by
        intro kb hkb
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkb
        refine mul_le_mul (hlam1 _) ?_ (Real.sqrt_nonneg _) zero_le_one
        rw [AH.levelNormSq_sub_comm]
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
    have hsplit : (fun tt w => AH.coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - F tt w) =
        (fun tt w => AH.coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - G tt w) +
          (fun tt w => G tt w - F tt w) := by
      funext tt w; simp only [Pi.add_apply]; ring
    have hsum : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => AH.coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w - F tt w) t) ≤
        Real.exp (-D₀ * scaleL n s) := by
      rw [hsplit]
      refine (AH.levelNorm_add_le (P.toTree hd) _ _ t).trans ?_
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
    rw [AH.levelNormSq_sub_comm]
    exact (Real.sqrt_le_left (Real.exp_pos _).le).mp hsum

end CritFPTAS.MSATab
