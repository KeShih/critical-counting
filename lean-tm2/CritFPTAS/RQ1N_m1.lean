import CritFPTAS.RQ1Defs

/-!
# R-Q1 node proofs: C1–C4 (the M1 producers, primed)

Frozen statements: `lean/CritFPTAS/RQ1Nodes.lean` (skeleton; sha256 in `RQ1-design.md` §4).
Each theorem below is the frozen node statement verbatim, in namespace `CritFPTAS.AH.RQ1N`, proved by
a **verbatim copy of the frozen root proof** it is named after, with only the asserted edits
listed in `RQ1-design.md` §3 (generator `scratch/rq1/gen/nodes.py`, every edit count asserted).
This file imports only sorry-free modules (`RQ1Defs` and the root).

Copied from: `AH.approxHypT_of_family` (C1), `AH.approxHypT_of_v8At` (C2, which uses C1 from
this file), `AH.mask_step` (C3), `AH.v_asm_core` (C4).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.AH.RQ1N

open Finset

/-- **C1 (node). A1 `approxHypT_of_family`, primed** (`proof/readout.md:133–135`, "Thus the
approximation hypothesis follows from (V8) and (B25)"; target `proof/algorithm.md:35`):
`approxHypT_of_family` (`AHAssembly.lean:167`) with the clause `Fintype.card V ≤ n` in both family
clauses and `ApproxHypTq` as conclusion.  Proof: verbatim copy. -/
theorem approxHypTq_of_family (d : ℕ) (hd : 2 ≤ d)
    (h : ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
      ∃ (C₀ a CJ : ℝ) (tab : ∀ {V : Type} [Fintype V] [DecidableEq V],
          DirectedProblem V d → (V → ℚ) → ℕ → ℕ → ℝ → PublicTable V d),
        0 ≤ C₀ ∧ 0 < a ∧ 0 ≤ CJ ∧
        (∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
          (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
          P.DampSandwich (fun v => (Dp v : ℝ)) n →
          TabRes C₀ a CJ n s (tab P Dp n t s)) ∧
        ∀ D₀ : ℝ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
          ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
            (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
            P.DampSandwich (fun v => (Dp v : ℝ)) n →
            ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℝ) (F : ι → Fn d),
              (∑ i, |γ i| ≤ gaugeExp C₀ n s) ∧
              (P.toTree hd).levelNormSq (fun tt w =>
                  (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                    ∑ i, γ i * F i tt w) t ≤ (s / 2) ^ 2 ∧
              ∀ i, ∃ f : Fn d, InGaugeT P (tab P Dp n t s) (gaugeExp C₁ n s) f ∧
                (P.toTree hd).levelNormSq (fun tt w => f tt w - F i tt w) t ≤
                  Real.exp (-D₀ * scaleL n s) ^ 2) :
    ApproxHypTq d hd := by
  classical
  obtain ⟨rb₀, hrb⟩ := h
  refine ⟨rb₀, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb hrb'
  refine ⟨bexp₀, fun bexp hbexp => ?_⟩
  obtain ⟨C₀, a, CJ, tab, hC₀, ha, hCJ, hres, hfam⟩ := hb bexp hbexp
  obtain ⟨C₁, hC₁, hfam'⟩ := hfam (C₀ + 1)
  refine ⟨C₀ + C₁, a, CJ, tab, by linarith, ha, hCJ, ?_⟩
  intro V _ _ P Dp n t s hs0 hs1 hn hV hD
  have hL := scaleL_pos' hs0 hs1 (n := n)
  refine ⟨TabRes.mono (hres V P Dp n t s hs0 hs1 hn hV hD) (by linarith) hL.le, ?_⟩
  obtain ⟨ι, hι, γ, F, hγ, hUA, hF⟩ := hfam' V P Dp n t s hs0 hs1 hn hV hD
  choose f hfg hfe using hF
  set T := P.toTree hd
  set L := scaleL n s
  refine ⟨fun tt w => ∑ i, γ i * f i tt w, ?_, ?_⟩
  · refine (InGaugeT.mix Finset.univ γ fun i _ => hfg i).mono ?_
    calc ∑ i, |γ i| * gaugeExp C₁ n s = (∑ i, |γ i|) * gaugeExp C₁ n s := by
          rw [Finset.sum_mul]
      _ ≤ gaugeExp C₀ n s * gaugeExp C₁ n s :=
          mul_le_mul_of_nonneg_right hγ (Real.exp_pos _).le
      _ = gaugeExp (C₀ + C₁) n s := by
          unfold gaugeExp; rw [← Real.exp_add]; ring_nf
  · -- the error budget
    have hsplit : ∀ w : Word d t, (∑ i, γ i * f i t w) - T.exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w =
        (∑ i, γ i * (f i t w - F i t w)) + (-(T.exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w - ∑ i, γ i * F i t w)) := by
      intro w
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [levelNormSq_eq]
    beta_reduce
    simp_rw [hsplit]
    rw [← Real.sqrt_le_left hs0.le]
    refine (sqrt_wsum_add_le _ _ _ _ fun w _ => liveMass_nonneg T w).trans ?_
    have h1 : Real.sqrt (∑ w : Word d t, liveMass T w * (∑ i, γ i * (f i t w - F i t w)) ^ 2) ≤
        ∑ i, |γ i| * Real.exp (-(C₀ + 1) * L) := by
      refine (sqrt_wsum_sum_le _ _ _ _ fun w _ => liveMass_nonneg T w).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sqrt_wsum_smul _ _ _ _ fun w _ => liveMass_nonneg T w]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := hfe i
      rw [levelNormSq_eq] at this
      calc Real.sqrt (∑ w : Word d t, liveMass T w * (f i t w - F i t w) ^ 2)
          ≤ Real.sqrt (Real.exp (-(C₀ + 1) * L) ^ 2) := Real.sqrt_le_sqrt this
        _ = Real.exp (-(C₀ + 1) * L) := Real.sqrt_sq (Real.exp_pos _).le
    have h2 : Real.sqrt (∑ w : Word d t, liveMass T w * (-(T.exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w - ∑ i, γ i * F i t w)) ^ 2) ≤
        s / 2 := by
      simp_rw [neg_sq]
      have := hUA
      rw [levelNormSq_eq] at this
      calc _ ≤ Real.sqrt ((s / 2) ^ 2) := Real.sqrt_le_sqrt this
        _ = s / 2 := Real.sqrt_sq (by linarith)
    have h3 : ∑ i, |γ i| * Real.exp (-(C₀ + 1) * L) ≤ s / 2 := by
      rw [← Finset.sum_mul]
      calc (∑ i, |γ i|) * Real.exp (-(C₀ + 1) * L)
          ≤ gaugeExp C₀ n s * Real.exp (-(C₀ + 1) * L) :=
            mul_le_mul_of_nonneg_right hγ (Real.exp_pos _).le
        _ = Real.exp (-L) := by
            unfold gaugeExp; rw [← Real.exp_add]; congr 1; ring
        _ ≤ s / 2 := exp_neg_scaleL_le hs0
    linarith

/-- **C2 (node). The S5 assembly at one window, primed** (`readout.md:133–135`; APPROXHYP design
§1.2 S5): `approxHypT_of_v8At` (`AHM1.lean:146`) from `V8StmtAtq` and `CoefReadq` to
`ApproxHypTq`.  May assume C1.  Proof: verbatim copy. -/
theorem approxHypTq_of_v8Atq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ)
    (hV8 : V8StmtAtq d hd Qd R) (hCR : CoefReadq d hd Qd R) : ApproxHypTq d hd := by
  classical
  obtain ⟨rb₀, hrb⟩ := hV8
  obtain ⟨rb₁, hrb₁⟩ := hCR
  apply approxHypTq_of_family d hd
  refine ⟨max rb₀ rb₁, fun rb hrb' => ?_⟩
  obtain ⟨bexp₀, hb⟩ := hrb rb (le_of_max_le_left hrb')
  obtain ⟨bexp₁, hb₁⟩ := hrb₁ rb (le_of_max_le_right hrb')
  refine ⟨max bexp₀ bexp₁, fun bexp hbexp => ?_⟩
  obtain ⟨CT, Cd, Cγ, hCT, hCd, hCγ, hfam⟩ := hb bexp (le_of_max_le_left hbexp)
  obtain ⟨κ, c, B, a, CH, CQ, r₁, C₁, hκ, hc, ha, hκa, hB, hC₁, hread⟩ :=
    hb₁ bexp (le_of_max_le_right hbexp) (2 * CT) (2 * Cd) (2 * Cγ + 2)
  obtain ⟨Cres, CJ, hCres, hCJ, hres⟩ := readTable_res hd hκ hc ha hκa hB CH CQ r₁
  refine ⟨max Cres (2 * Cγ), a, CJ,
    fun {V} _ _ P _ n _ s => readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁,
    le_max_of_le_left hCres, ha, hCJ, ?_, ?_⟩
  · intro V _ _ P Dp n t s hs0 hs1 hn _ hD
    exact TabRes.mono (hres V P n s hs0 hs1) (le_max_left _ _) (scaleL_pos' hs0 hs1).le
  · intro D₀
    refine ⟨C₁, hC₁, ?_⟩
    intro V _ _ P Dp n t s hs0 hs1 hn hV hD
    have hs4 : 0 < s / 4 := by positivity
    have hs4' : s / 4 < 1 / 2 := by linarith
    obtain ⟨γ, hγsum, herr⟩ := hfam V P Dp n t (s / 4) hs4 hs4' hn hV hD
    have hL : 0 < scaleL n s := scaleL_pos' hs0 hs1
    have hL4pos : 0 < scaleL n (s / 4) := scaleL_pos' hs4 hs4'
    have hL4 : scaleL n (s / 4) ≤ 2 * scaleL n s := scaleL_quarter_le hs0 hs1
    set K := ⌊Cd * scaleL n (s / 4)⌋₊ with hK
    have hdeg : ∀ α ∈ degBox K, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ 2 * Cd * scaleL n s := by
      intro α hα
      have h1 : α.1 + α.2.1 + α.2.2 ≤ K := (Finset.mem_filter.1 hα).2
      have h2 : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
      have h3 : (K : ℝ) ≤ Cd * scaleL n (s / 4) := Nat.floor_le (mul_nonneg hCd hL4pos.le)
      have h4 : Cd * scaleL n (s / 4) ≤ 2 * Cd * scaleL n s := by nlinarith
      linarith
    have hT0 : 0 ≤ CT * scaleL n (s / 4) := mul_nonneg hCT hL4pos.le
    have hT1 : CT * scaleL n (s / 4) ≤ 2 * CT * scaleL n s := by nlinarith
    set F : ℕ × ℕ × ℕ → Fn d := fun α =>
      coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n (CT * scaleL n (s / 4)) α with hF
    have hex : ∀ α : degBox K, ∃ f : Fn d,
        InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) (gaugeExp C₁ n s) f ∧
        (P.toTree hd).levelNormSq (fun tt w => f tt w - F α.1 tt w) t ≤
          Real.exp (-(2 * Cγ + 2) * scaleL n s) ^ 2 :=
      fun α => hread V P Dp n t s hs0 hs1 hn hV hD _ hT0 hT1 α.1 (hdeg α.1 α.2)
    choose f hf using hex
    -- the weight sum
    have hγ' : ∑ α ∈ degBox K, |γ α| ≤ Real.exp (2 * Cγ * scaleL n s) := by
      refine hγsum.trans ?_
      unfold gaugeExp
      exact Real.exp_le_exp.2 (by nlinarith)
    refine ⟨degBox K, inferInstance, fun α => γ α.1, fun α => f α, ?_, ?_, ?_⟩
    · rw [Finset.sum_coe_sort (degBox K) (fun α => |γ α|)]
      refine hγ'.trans ?_
      unfold gaugeExp
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)
    · -- the error: `UA − Σ γ f = (UA − Σ γ F) + Σ γ (F − f)`
      set UA : Fn d := (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) with hUA
      set E1 : Fn d := fun tt w => UA tt w - ∑ α ∈ degBox K, γ α * F α tt w with hE1
      set E2 : Fn d := fun tt w => ∑ α ∈ (degBox K).attach, γ α.1 * (F α.1 tt w - f α tt w)
        with hE2
      have hsplit : (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) = E1 + E2 := by
        funext tt w
        simp only [Pi.add_apply, hE1, hE2]
        rw [← Finset.sum_attach (degBox K) (fun α => γ α * F α tt w)]
        rw [show (∑ α : degBox K, γ α.1 * f α tt w) =
            ∑ α ∈ (degBox K).attach, γ α.1 * f α tt w from rfl]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      have hE1n : Real.sqrt ((P.toTree hd).levelNormSq E1 t) ≤ s / 4 := by
        calc Real.sqrt ((P.toTree hd).levelNormSq E1 t) ≤ Real.sqrt ((s / 4) ^ 2) :=
              Real.sqrt_le_sqrt herr
          _ = s / 4 := Real.sqrt_sq hs4.le
      have hfα : ∀ α : degBox K,
          Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => F α.1 tt w - f α tt w) t) ≤
            Real.exp (-(2 * Cγ + 2) * scaleL n s) := by
        intro α
        rw [levelNormSq_sub_comm]
        calc Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => f α tt w - F α.1 tt w) t)
            ≤ Real.sqrt (Real.exp (-(2 * Cγ + 2) * scaleL n s) ^ 2) :=
              Real.sqrt_le_sqrt (hf α).2
          _ = Real.exp (-(2 * Cγ + 2) * scaleL n s) := Real.sqrt_sq (Real.exp_pos _).le
      have hE2n : Real.sqrt ((P.toTree hd).levelNormSq E2 t) ≤ s / 4 := by
        have h1 := levelNorm_sum_mul_le (P.toTree hd) (degBox K).attach (fun α => γ α.1)
          (fun α tt w => F α.1 tt w - f α tt w) t
        have h2 : ∑ α ∈ (degBox K).attach, |γ α.1| *
              Real.sqrt ((P.toTree hd).levelNormSq (fun tt w => F α.1 tt w - f α tt w) t) ≤
            ∑ α ∈ (degBox K).attach, |γ α.1| * Real.exp (-(2 * Cγ + 2) * scaleL n s) :=
          Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hfα α) (abs_nonneg _)
        have h3 : ∑ α ∈ (degBox K).attach, |γ α.1| * Real.exp (-(2 * Cγ + 2) * scaleL n s) ≤
            Real.exp (2 * Cγ * scaleL n s) * Real.exp (-(2 * Cγ + 2) * scaleL n s) := by
          rw [← Finset.sum_mul, Finset.sum_attach (degBox K) (fun α => |γ α|)]
          exact mul_le_mul_of_nonneg_right hγ' (Real.exp_pos _).le
        have h4 : Real.exp (2 * Cγ * scaleL n s) * Real.exp (-(2 * Cγ + 2) * scaleL n s) =
            Real.exp (-scaleL n s) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have h5 : Real.exp (-scaleL n s) ^ 2 ≤ s / 4 := by
          have he := exp_neg_scaleL_le (n := n) hs0
          have he0 : 0 ≤ Real.exp (-scaleL n s) := (Real.exp_pos _).le
          calc Real.exp (-scaleL n s) ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ he0 he 2
            _ ≤ s / 4 := by nlinarith
        exact h1.trans (h2.trans (h3.trans (h4.le.trans h5)))
      have htot : Real.sqrt ((P.toTree hd).levelNormSq
          (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t) ≤ s / 2 := by
        rw [hsplit]
        calc Real.sqrt ((P.toTree hd).levelNormSq (E1 + E2) t)
            ≤ Real.sqrt ((P.toTree hd).levelNormSq E1 t) +
                Real.sqrt ((P.toTree hd).levelNormSq E2 t) := levelNorm_add_le _ _ _ _
          _ ≤ s / 4 + s / 4 := add_le_add hE1n hE2n
          _ = s / 2 := by ring
      have hnn := levelNormSq_nonneg' (P.toTree hd)
        (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t
      calc (P.toTree hd).levelNormSq
            (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t
          = Real.sqrt ((P.toTree hd).levelNormSq
              (fun tt w => UA tt w - ∑ α : degBox K, γ α.1 * f α tt w) t) ^ 2 :=
            (Real.sq_sqrt hnn).symm
        _ ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
    · intro α
      refine ⟨f α, (hf α).1, ?_⟩
      have h0 : (P.toTree hd).levelNormSq (fun tt w => f α tt w - f α tt w) t = 0 := by
        rw [levelNormSq_eq]
        simp
      rw [h0]
      exact sq_nonneg _

open Classical in
/-- **C3 (node). V-ASM step 1, the mask, primed** (`pivots.md:113`; V4 F2: "from (V9), at every
larger damping, the mask threshold `T = C_T L` … gives `‖(1 − M_T) UA‖_{L²(μ_t)} ≤ s/4`"):
`mask_step` (`AHVasm.lean:158`) with the clause in the (V9) body and in the conclusion.  Proof:
verbatim copy. -/
theorem mask_stepq {d : ℕ} (hd : 2 ≤ d) (hV9 : ∃ (c C : ℝ) (rb bexp : ℕ), 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        ∑ w : Word d t, (if P.live w then mass d t *
            ((P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) t w) ^ 2 *
              Real.exp (c * biasCharge P t w) else 0) ≤ (2 * (n : ℝ) + 2) ^ C) :
    ∃ (rb₀ bexp₀ : ℕ) (CT : ℝ), 0 ≤ CT ∧ ∀ rb bexp : ℕ, rb₀ ≤ rb → bexp₀ ≤ bexp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n (CT * scaleL n s) tt w) *
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
          (s / 4) ^ 2 := by
  obtain ⟨c, C, rb9, bexp9, hc, h9⟩ := hV9
  refine ⟨rb9, bexp9, 2 + (|C| + 4) / c, by positivity, ?_⟩
  intro rb bexp hrb hb V _ _ P Dp n t s hs0 hs1 hn hV hD
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 := fun v => by
    have := P.sdl_sandwich_bounds hD v; constructor <;> linarith [this.1, this.2]
  have hv9 := (v9_mono hd P hDp hrb hb c t).trans (h9 V P Dp n hn hV hD t)
  have hm := mask_loss P hd (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) hn hc hv9
    (T := (2 + (|C| + 4) / c) * scaleL n s)
  refine hm.trans ?_
  set L := scaleL n s with hL
  have hLpos : 0 < L := scaleL_pos' hs0 hs1
  have hn2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hratio : 2 * (n : ℝ) + 2 ≤ (2 * (n : ℝ) + 2) / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have hexpL : Real.exp L = (2 * (n : ℝ) + 2) / s := by
    rw [hL]; unfold scaleL; exact Real.exp_log (by positivity)
  have h4 : (4 : ℝ) ≤ (2 * (n : ℝ) + 2) / s := by rw [le_div_iff₀ hs0]; nlinarith
  have hL1 : 3 / 4 ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < (2 * (n : ℝ) + 2) / s)
    have hinv : ((2 * (n : ℝ) + 2) / s)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    rw [hL]; unfold scaleL; linarith
  -- `(2n+2)^C ≤ e^{|C| L}`
  have hpowC : (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (|C| * L) := by
    calc (2 * (n : ℝ) + 2) ^ C ≤ (2 * (n : ℝ) + 2) ^ |C| :=
          Real.rpow_le_rpow_of_exponent_le hn2 (le_abs_self C)
      _ ≤ ((2 * (n : ℝ) + 2) / s) ^ |C| :=
          Real.rpow_le_rpow (by linarith) hratio (abs_nonneg C)
      _ = Real.exp (|C| * L) := by
          rw [← hexpL, ← Real.exp_mul, mul_comm]
  -- `e^{−4L} ≤ (s/4)^2`
  have hs4 : Real.exp (-(4 * L)) ≤ (s / 4) ^ 2 := by
    have he : Real.exp (-L) = s / (2 * (n : ℝ) + 2) := by
      rw [Real.exp_neg, hexpL, inv_div]
    have h1 : Real.exp (-L) ≤ s / 2 := by
      rw [he]; exact div_le_div_of_nonneg_left hs0.le (by norm_num) (by linarith)
    have h2 : Real.exp (-L) ≤ 1 / 4 := by
      rw [he, div_le_iff₀ (by linarith)]; nlinarith
    have h0 : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
    have e4 : Real.exp (-(4 * L)) = Real.exp (-L) ^ 2 * Real.exp (-L) ^ 2 := by
      rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e4]
    calc Real.exp (-L) ^ 2 * Real.exp (-L) ^ 2 ≤ (s / 2) ^ 2 * (1 / 4) ^ 2 := by gcongr
      _ ≤ (s / 4) ^ 2 := by nlinarith
  refine le_trans ?_ hs4
  calc Real.exp (c * (1 - (2 + (|C| + 4) / c) * L)) * (2 * (n : ℝ) + 2) ^ C
      ≤ Real.exp (c * (1 - (2 + (|C| + 4) / c) * L)) * Real.exp (|C| * L) :=
        mul_le_mul_of_nonneg_left hpowC (Real.exp_pos _).le
    _ = Real.exp (c * (1 - 2 * L) - 4 * L) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
    _ ≤ Real.exp (-(4 * L)) := Real.exp_le_exp.2 (by nlinarith)

open MvPolynomial in
/-- **C4 (node). V-ASM (V8T), primed** (`pivots.md:115–123`; "(V8) is FORMAL-COND on (I2), (V6),
(V9)"): `v_asm_core` (`AHM1Asm.lean:531`) with the clause in the (I2), mask and (V6) hypotheses
and in the conclusion.  Proof: verbatim copy. -/
theorem v_asm_coreq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (c C₂ : ℝ) (rb2 bexp2 : ℕ)
    (hc : 0 < c)
    (hI : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → ∀ t : ℕ,
        (∀ x y : ℂ, x ∈ InterpLog.tube c → ‖y‖ ≤ c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 x y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb2 bexp2 t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C₂) ^ 2) ∧
        (∀ y : ℂ, ‖y‖ ≤ 1 + c →
          augLiveSum P Qd (fun t w ρ =>
              ‖evalC2 1 y (Hpoly P Qd (fun v => (Dp v : ℝ)) rb2 bexp2 t w ρ)‖ ^ 2) t ≤
            ((2 * (n : ℝ) + 2) ^ C₂) ^ 2))
    (rbm bexpm : ℕ) (CT : ℝ) (hCT : 0 ≤ CT)
    (hmask : ∀ rb bexp : ℕ, rbm ≤ rb → bexpm ≤ bexp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n (CT * scaleL n s) tt w) *
          (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤
          (s / 4) ^ 2)
    (cZ CZ : ℝ) (hcZ : 0 < cZ) (R : ℕ) (τ Cδ CΦ : ℝ) (rf : ℕ) (hτ : 0 < τ)
    (h6 : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n : ℕ),
      P.S.card ≤ n → Fintype.card V ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
      ∃ Φ Z : AugFn d m, (∀ t w ρ, 0 ≤ Φ t w ρ ∧ 0 ≤ Z t w ρ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Φ t w ρ ^ 16) t ≤ (2 * (n : ℝ) + 2) ^ CΦ) ∧
        (∀ t : ℕ, augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t ≤
          (2 * (n : ℝ) + 2) ^ CZ) ∧
        ∀ (t : ℕ) (w : Word d t) (ρ : Fin t → Fin m), P.live w →
          ∀ ζ x y : ℂ, (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ‖ζ - (r : ℂ)‖ < τ) → ‖x‖ < τ → ‖y‖ < τ →
            ‖evalC3 ζ x y (Cpoly P Qd R t w ρ)‖ ≤
              Φ t w ρ * Real.exp (cZ / 4 * (Z t w ρ + biasCharge P t w) +
                Cδ * (1 + P.dampCharge (fun v => (Dp v : ℝ)) rf t w))) :
    ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
      ∃ (CT Cd Cγ : ℝ), 0 ≤ CT ∧ 0 ≤ Cd ∧ 0 ≤ Cγ ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
          (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
          P.DampSandwich (fun v => (Dp v : ℝ)) n →
          ∃ γ : ℕ × ℕ × ℕ → ℝ,
            (∑ α ∈ vaDegBox ⌊Cd * scaleL n s⌋₊, |γ α| ≤ gaugeExp Cγ n s) ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w -
                  ∑ α ∈ vaDegBox ⌊Cd * scaleL n s⌋₊,
                    γ α * (maskV P n (CT * scaleL n s) tt w * cstar d *
                      P.dampU (fun v => (Dp v : ℝ)) rb bexp tt w *
                      condAvg Qd (fun t w ρ => AddMonoidAlgebra.coeff (Cpoly P Qd R t w ρ) (monoIdx α)) tt w)) t
              ≤ s ^ 2 := by
  obtain ⟨K₀x, K₀z, lamx, lamz, hK₀x, hK₀z, hlx, hlx0, hlz, hlz0, habs⟩ := asm_abstract c τ hc hτ
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = cZ / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ4 : 4 * δ = cZ := by rw [hδ]; ring
  rw [← hδ] at h6
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = |Real.log (cstar d)| + |Cδ| + δ * CT + 2 + |CΦ| + |CZ| :=
    ⟨_, rfl⟩
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  obtain ⟨Cd, hCd, hcon⟩ := asm_consts c τ K₀x K₀z C₂ A₃ hc hτ hK₀x hK₀z hA₃0
  refine ⟨max rb2 (max rbm rf), fun rb hrb => ⟨max bexp2 (max bexpm ⌈2 * |Cδ|⌉₊),
    fun bexp hbexp => ⟨CT, Cd, 3 * Cd, hCT, hCd, by positivity, ?_⟩⟩⟩
  have hrb2 : rb2 ≤ rb := le_trans (le_max_left _ _) hrb
  have hrbm : rbm ≤ rb := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrb
  have hrf : rf ≤ rb := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrb
  have hb2 : bexp2 ≤ bexp := le_trans (le_max_left _ _) hbexp
  have hbm : bexpm ≤ bexp := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbexp
  have hbC : 2 * |Cδ| ≤ (bexp : ℝ) := by
    have h1 : ⌈2 * |Cδ|⌉₊ ≤ bexp :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbexp
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  intro V _ _ P Dp n t s hs0 hs1 hn hV hD
  have hDp1 : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 1 := fun v => P.sdl_sandwich_bounds hD v
  have hDp2 : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 :=
    fun v => ⟨(hDp1 v).1, by linarith [(hDp1 v).2]⟩
  -- the scale `L`, the mask threshold `T`
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = scaleL n s := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = CT * L := ⟨_, rfl⟩
  have hm : (P.toTree hd).levelNormSq (fun tt w => (1 - maskV P n T tt w) *
      (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤ (s / 4) ^ 2 := by
    rw [hTdef, hLdef]
    exact hmask rb bexp hrbm hbm V P Dp n t s hs0 hs1 hn hV hD
  rw [← hLdef, ← hTdef]
  have hL1 : 1 ≤ L := hLdef ▸ one_le_scaleL hs0 hs1  -- `AHReadTable.one_le_scaleL` (reused)
  have hL0 : 0 ≤ L := by linarith
  have hLs : Real.exp (-L) ≤ s / 2 := hLdef ▸ exp_neg_scaleL_le hs0
  have hpow : ∀ C : ℝ, (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (|C| * L) :=
    fun C => hLdef ▸ va_rpow_le_exp_scaleL hs0 hs1 C
  -- the (V6) data of this problem
  obtain ⟨Φ, Z, hΦZ, hΦ16, hZm, hbd⟩ := h6 V P Dp n hn hV hD
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = cstar d * Real.exp Cδ * Real.exp (δ * T) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hkdef]; have := va_cstar_pos hd; positivity
  have hX0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CΦ := Real.rpow_nonneg (by positivity) _
  have hY0 : 0 ≤ (2 * (n : ℝ) + 2) ^ CZ := Real.rpow_nonneg (by positivity) _
  have hB₁0 : 0 ≤ (2 * (n : ℝ) + 2) ^ C₂ := Real.rpow_nonneg (by positivity) _
  have hB₃0 : 0 ≤ k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ) := by positivity
  have hB₃ : k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ) ≤
      Real.exp (A₃ * L) := by
    rw [hkdef, hTdef, hA₃]
    exact asm_B3 hd hL1 hpow
  -- the orders
  obtain ⟨E, Kx, Kz, hK, h1, h2, h3⟩ := hcon L s ((2 * (n : ℝ) + 2) ^ C₂)
    (k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ)) hL1 hs0 hLs hB₁0 (hpow C₂) hB₃0 hB₃
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌊Cd * L⌋₊ := ⟨_, rfl⟩
  rw [← hKdef]
  rw [← hKdef] at hK
  have hKL : (K : ℝ) ≤ Cd * L := by rw [hKdef]; exact Nat.floor_le (by positivity)
  -- the weights
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ × ℕ × ℕ → ℝ,
      ∀ α, γ α = lamz Kz α.1 * lamx Kx α.2.1 * (if α.2.2 ≤ E then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have hγsupp : ∀ α, γ α ≠ 0 → α ∈ vaDegBox K := by
    intro α hα
    have ha : α.1 ≤ Kz := by
      by_contra h
      apply hα
      rw [hγ, hlz0 Kz α.1 (not_le.1 h)]
      ring
    have hb : α.2.1 ≤ Kx := by
      by_contra h
      apply hα
      rw [hγ, hlx0 Kx α.2.1 (not_le.1 h)]
      ring
    have he : α.2.2 ≤ E := by
      by_contra h
      apply hα
      rw [hγ, if_neg h]
      ring
    exact mem_vaDegBox_of ha hb he hK
  refine ⟨γ, ?_, ?_⟩
  · have hg := asm_gauge hCd hL0 hKL γ (fun α => by rw [hγ]; exact va_abs_lam_le hlz hlx _ _ _ _ _ _)
    unfold gaugeExp
    rw [← hLdef]
    exact hg
  -- the box `N`
  obtain ⟨N, hKN, hN⟩ : ∃ N : ℕ, K ≤ N ∧
      ∀ ω : Word d t × (Fin t → Fin m), (Cpoly P Qd R t ω.1 ω.2).totalDegree ≤ N :=
    ⟨max K (Finset.univ.sup fun ω : Word d t × (Fin t → Fin m) =>
      (Cpoly P Qd R t ω.1 ω.2).totalDegree), le_max_left _ _,
      fun ω => le_trans (Finset.le_sup (f := fun ω : Word d t × (Fin t → Fin m) =>
        (Cpoly P Qd R t ω.1 ω.2).totalDegree) (Finset.mem_univ ω)) (le_max_right _ _)⟩
  -- the abstract bound
  have key := habs (augMu P Qd t) (fun ω => maskV P n T t ω.1)
    (fun ω => cstar d * P.dampU (fun v => (Dp v : ℝ)) rb bexp t ω.1)
    (fun ω => k * (Φ t ω.1 ω.2 * Real.exp (δ * Z t ω.1 ω.2)))
    (fun ω a b e => AddMonoidAlgebra.coeff (Cpoly P Qd R t ω.1 ω.2) (monoIdx (a, b, e))) N
    ((2 * (n : ℝ) + 2) ^ C₂) (k * (1 + (2 * (n : ℝ) + 2) ^ CΦ + (2 * (n : ℝ) + 2) ^ CZ)) (s / 4)
    (s / (4 * ((E : ℝ) + 1))) (s / (4 * ((E : ℝ) + 1) * ((Kx : ℝ) + 1))) E Kx Kz
    (augMu_nonneg P Qd t) (fun ω => maskV_mem P n T t ω.1) hB₁0 hB₃0 (by positivity)
    (by positivity)
    (fun x hx y hy => asm_I2_box P hd Qd R hDp2 hrb2 hb2 hN x y
      ((hI V P Dp n hn hV hD t).1 x y hx hy))
    (fun y hy => asm_I2_box P hd Qd R hDp2 hrb2 hb2 hN 1 y ((hI V P Dp n hn hV hD t).2 y hy))
    (fun ω hμ hM ζ x y hζ hx hy => by
      have := asm_env P hd Qd R hDp1 hrf hbC hδ0.le (T := T) hN Φ Z (fun w ρ => (hΦZ t w ρ).1)
        (hbd t) ω hμ hM ζ x y hζ hx hy
      rw [hkdef]
      exact this)
    (asm_moment P hd Qd t Φ Z hδ4 (hΦ16 t) (hZm t) hX0 hY0) (h1 N) h2 h3
  beta_reduce at key
  refine asm_final P hd Qd R _ rb bexp n t T s hs0.le hKN hN γ hγsupp hm ?_
  simp only [hγ]
  refine key.trans (le_of_eq ?_)
  field_simp
  ring

end CritFPTAS.AH.RQ1N
