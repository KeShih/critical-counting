import CritFPTAS.MSATabDefs

/-! Node `approxReadNat_of_v8Atq` (`MSATabNodes.lean:56`, TC-2; adapted from `RQ1N_m1.lean:113`), proof. -/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset

theorem approxReadNat_of_v8Atq_proof (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) (R : ℕ)
    (hV8 : AH.V8StmtAtq d hd Qd R) (hCR : CoefReadNat d hd Qd R) : ApproxReadNat d hd := by
  classical
  obtain ⟨rb₀, hrb⟩ := hV8
  obtain ⟨rb₁, hrb₁⟩ := hCR
  refine ⟨max rb₀ rb₁, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb (le_of_max_le_left hrb')
  obtain ⟨bexp₁, hb₁⟩ := hrb₁ rb (le_of_max_le_right hrb')
  refine ⟨max bexp₀ bexp₁, fun bexp hbexp => ?_⟩
  obtain ⟨CT, Cd, Cγ, hCT, hCd, hCγ, hfam⟩ := hb bexp (le_of_max_le_left hbexp)
  obtain ⟨κ, c, B, a, CH, CQ, r₁, C₁, hκ, hc, ha, hκa, hB, hC₁, hread⟩ :=
    hb₁ bexp (le_of_max_le_right hbexp) (2 * CT) (2 * Cd) (2 * Cγ + 2)
  refine ⟨2 * Cγ + C₁, a, κ, c, B, CH, CQ, r₁, by linarith, ⟨hκ, hc, ha, hκa, hB⟩, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hV hD
  have hs4 : 0 < s / 4 := by positivity
  have hs4' : s / 4 < 1 / 2 := by linarith
  obtain ⟨γ, hγsum, herr⟩ := hfam V P Dp n t (s / 4) hs4 hs4' hn hV hD
  have hL : 0 < scaleL n s := AH.scaleL_pos' hs0 hs1
  have hL4pos : 0 < scaleL n (s / 4) := AH.scaleL_pos' hs4 hs4'
  have hL4 : scaleL n (s / 4) ≤ 2 * scaleL n s := AH.scaleL_quarter_le hs0 hs1
  set K := ⌊Cd * scaleL n (s / 4)⌋₊ with hK
  have hdeg : ∀ α ∈ AH.degBox K, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ 2 * Cd * scaleL n s := by
    intro α hα
    have h1 : α.1 + α.2.1 + α.2.2 ≤ K := (Finset.mem_filter.1 hα).2
    have h2 : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
    have h3 : (K : ℝ) ≤ Cd * scaleL n (s / 4) := Nat.floor_le (mul_nonneg hCd hL4pos.le)
    have h4 : Cd * scaleL n (s / 4) ≤ 2 * Cd * scaleL n s := by nlinarith
    linarith
  have hT0 : 0 ≤ CT * scaleL n (s / 4) := mul_nonneg hCT hL4pos.le
  have hT1 : CT * scaleL n (s / 4) ≤ 2 * CT * scaleL n s := by nlinarith
  set F : ℕ × ℕ × ℕ → Fn d := fun α =>
    AH.coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n (CT * scaleL n (s / 4)) α with hF
  have hex : ∀ α : AH.degBox K, ∃ f : Fn d,
      InGaugeT P (AH.readTable P (AH.cutL (CH : ℝ) n s) κ c B (AH.cutL (CQ : ℝ) n s) r₁)
        (gaugeExp C₁ n s) f ∧
      (P.toTree hd).levelNormSq (fun tt w => f tt w - F α.1 tt w) t ≤
        Real.exp (-(2 * Cγ + 2) * scaleL n s) ^ 2 :=
    fun α => hread V P Dp n t s hs0 hs1 hn hV hD _ hT0 hT1 α.1 (hdeg α.1 α.2)
  choose f hf using hex
  have hγ' : ∑ α ∈ AH.degBox K, |γ α| ≤ Real.exp (2 * Cγ * scaleL n s) := by
    refine hγsum.trans ?_
    unfold gaugeExp
    exact Real.exp_le_exp.2 (by nlinarith)
  refine ⟨fun tt w => ∑ α : AH.degBox K, γ α.1 * f α tt w, ?_, ?_⟩
  · refine (InGaugeT.mix Finset.univ (fun α : AH.degBox K => γ α.1)
      (fun α _ => (hf α).1)).mono ?_
    calc ∑ α : AH.degBox K, |γ α.1| * gaugeExp C₁ n s
        = (∑ α : AH.degBox K, |γ α.1|) * gaugeExp C₁ n s := by rw [Finset.sum_mul]
      _ = (∑ α ∈ AH.degBox K, |γ α|) * gaugeExp C₁ n s := by
          rw [Finset.sum_coe_sort (AH.degBox K) (fun α => |γ α|)]
      _ ≤ Real.exp (2 * Cγ * scaleL n s) * gaugeExp C₁ n s :=
          mul_le_mul_of_nonneg_right hγ' (Real.exp_pos _).le
      _ = gaugeExp (2 * Cγ + C₁) n s := by
          unfold gaugeExp; rw [← Real.exp_add]; ring_nf
  · rw [AH.levelNormSq_sub_comm]
    set UA : Fn d := (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) with hUA
    set E1 : Fn d := fun tt w => UA tt w - ∑ α ∈ AH.degBox K, γ α * F α tt w with hE1
    set E2 : Fn d := fun tt w => ∑ α ∈ (AH.degBox K).attach, γ α.1 * (F α.1 tt w - f α tt w)
      with hE2
    have hsplit : (fun tt w => UA tt w - ∑ α : AH.degBox K, γ α.1 * f α tt w) = E1 + E2 := by
      funext tt w
      simp only [Pi.add_apply, hE1, hE2]
      rw [← Finset.sum_attach (AH.degBox K) (fun α => γ α * F α tt w)]
      rw [show (∑ α : AH.degBox K, γ α.1 * f α tt w) =
          ∑ α ∈ (AH.degBox K).attach, γ α.1 * f α tt w from rfl]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hE1n : Real.sqrt ((P.toTree hd).levelNormSq E1 t) ≤ s / 4 := by
      calc Real.sqrt ((P.toTree hd).levelNormSq E1 t) ≤ Real.sqrt ((s / 4) ^ 2) :=
            Real.sqrt_le_sqrt herr
        _ = s / 4 := Real.sqrt_sq hs4.le
    have hfα : ∀ α : AH.degBox K,
        Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => F α.1 tt w - f α tt w) t) ≤
          Real.exp (-(2 * Cγ + 2) * scaleL n s) := by
      intro α
      rw [AH.levelNormSq_sub_comm]
      calc Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => f α tt w - F α.1 tt w) t)
          ≤ Real.sqrt (Real.exp (-(2 * Cγ + 2) * scaleL n s) ^ 2) :=
            Real.sqrt_le_sqrt (hf α).2
        _ = Real.exp (-(2 * Cγ + 2) * scaleL n s) := Real.sqrt_sq (Real.exp_pos _).le
    have hE2n : Real.sqrt ((P.toTree hd).levelNormSq E2 t) ≤ s / 4 := by
      have h1 := AH.levelNorm_sum_mul_le (P.toTree hd) (AH.degBox K).attach (fun α => γ α.1)
        (fun α tt w => F α.1 tt w - f α tt w) t
      have h2 : ∑ α ∈ (AH.degBox K).attach, |γ α.1| *
            Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => F α.1 tt w - f α tt w) t) ≤
          ∑ α ∈ (AH.degBox K).attach, |γ α.1| * Real.exp (-(2 * Cγ + 2) * scaleL n s) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hfα α) (abs_nonneg _)
      have h3 : ∑ α ∈ (AH.degBox K).attach, |γ α.1| * Real.exp (-(2 * Cγ + 2) * scaleL n s) ≤
          Real.exp (2 * Cγ * scaleL n s) * Real.exp (-(2 * Cγ + 2) * scaleL n s) := by
        rw [← Finset.sum_mul, Finset.sum_attach (AH.degBox K) (fun α => |γ α|)]
        exact mul_le_mul_of_nonneg_right hγ' (Real.exp_pos _).le
      have h4 : Real.exp (2 * Cγ * scaleL n s) * Real.exp (-(2 * Cγ + 2) * scaleL n s) =
          Real.exp (-scaleL n s) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have h5 : Real.exp (-scaleL n s) ^ 2 ≤ s / 4 := by
        have he := AH.exp_neg_scaleL_le (n := n) hs0
        have he0 : 0 ≤ Real.exp (-scaleL n s) := (Real.exp_pos _).le
        calc Real.exp (-scaleL n s) ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ he0 he 2
          _ ≤ s / 4 := by nlinarith
      exact h1.trans (h2.trans (h3.trans (h4.le.trans h5)))
    have htot : Real.sqrt ((P.toTree hd).levelNormSq
        (fun tt w => UA tt w - ∑ α : AH.degBox K, γ α.1 * f α tt w) t) ≤ s := by
      rw [hsplit]
      calc Real.sqrt ((P.toTree hd).levelNormSq (E1 + E2) t)
          ≤ Real.sqrt ((P.toTree hd).levelNormSq E1 t) +
              Real.sqrt ((P.toTree hd).levelNormSq E2 t) := AH.levelNorm_add_le _ _ _ _
        _ ≤ s / 4 + s / 4 := add_le_add hE1n hE2n
        _ ≤ s := by linarith
    have hnn := AH.levelNormSq_nonneg' (P.toTree hd)
      (fun tt w => UA tt w - ∑ α : AH.degBox K, γ α.1 * f α tt w) t
    calc (P.toTree hd).levelNormSq
          (fun tt w => UA tt w - ∑ α : AH.degBox K, γ α.1 * f α tt w) t
        = Real.sqrt ((P.toTree hd).levelNormSq
            (fun tt w => UA tt w - ∑ α : AH.degBox K, γ α.1 * f α tt w) t) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2

end CritFPTAS.MSATab
