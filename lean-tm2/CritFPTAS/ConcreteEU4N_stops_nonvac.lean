import CritFPTAS.ConcreteEU4Defs
import CritFPTAS.SCB26Final
import CritFPTAS.SCProbDV

/-! # ConcreteEU4 node proof: `stops_nonvac` (joint satisfiability & consistency check, LOCAL_WORKFLOW §2.5) -/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.N

open Finset Real
open CritFPTAS.ConcreteEU4
open CritFPTAS.ConcreteD (StopsCst StopsSrc bbOf sysOf SyOf ProjU6Side ShortSide WinSide)
open CritFPTAS.SC.Phi

/-- **Node 10 (`stops_nonvac`)**: for every `d ≥ 2`, a non-degenerate constant package (`eps = log d/1000 > 0`,
CA-1's `α = 1 - εT/(4 log d) < 1`, `ω = min (1/8) (εT/(4 log d)) > 0` at `εT = log d/1000`, `C₋ = C₊ = 97`,
`m0 = Kmult = c0 = C_B = C_J = 1`, `C₃ ≡ 1`; after `RevEUOK4c.cst_nondeg` of the review round) satisfying
`Side ∧ Thr ∧ StopsLevelsCstOK ∧ StopsCstNondeg`, a `KBDSrc` with `Ok ∧ ZDom ∧ SrcRateOK`, and consistency of
every slot property on the EMPTY source only (non-empty source: gate G-NV, OPEN). -/
theorem stops_nonvac_proof {d : ℕ} (hd : 2 ≤ d) : StopsNonVacStmt d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hL : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  have hL1 : 0 < Real.log ((d : ℝ) + 1) := Real.log_pos (by linarith)
  let L : ℝ := Real.log (d : ℝ)
  let L1 : ℝ := Real.log ((d : ℝ) + 1)
  let Cm : ℕ := 97
  let Cp : ℕ := 97
  let ε₉ : ℝ := L / (24 * (Cm : ℝ))
  let c1v : ℝ := SCLevels.c1N9 d (1 / 2 - 1 / (4 : ℝ)) ε₉
  let c2v : ℝ := SCLevels.c2N9 d (1 / 2 - 1 / (4 : ℝ)) Cm (1 / (1 : ℝ)) ε₉
  let κNv : ℝ := L1 + 1
  let c : StopsCst :=
    { CB := 1, M := 4, Nst := 0, A0 := 4, M1 := 1, Ce := 1, eps := L / 1000, β := L,
      κ := κNv / 32, κ₁ := κNv / 8, lo := 0, hi := 1, Cobs := (d : ℝ) + 1, Cg := L1, bp := 3 * L / 97,
      C5 := 0, C15 := 0, κN := κNv, CK := 1, α := 1 - 1 / 4000, ω := 1 / 4000, CJ := 1, b := 3 * L / 97,
      Crho := 0, C9 := 0, c1 := c1v, c2 := c2v, Kw := 1, Cb := 0, δW := 0, δ' := 1, ε' := 1,
      κ'' := 1, κ' := 1, c17 := 1, C17 := 0, CZ2 := 0, Cx := 0, ηx := 0, Kmult := 1, c0 := 1 }
  let rc : StopsRowCst :=
    { K := 1, Cadm := 1, m0 := 1, K₂ := 1, C₂ := 1, Z₃ := fun _ _ _ _ _ _ => 1, C₃ := fun _ => 1,
      C15r := 1, κr := 2 }
  have hε9_pos : 0 < ε₉ := by dsimp [ε₉, Cm, L]; positivity
  have hε9_le : ε₉ ≤ SCLevels.epsN9 d (1 / 2 - 1 / (c.A0 : ℝ)) Cm (1 / (c.M1 : ℝ)) := by
    unfold SCLevels.epsN9
    refine le_min ?_ ?_
    · dsimp [ε₉, c, Cm, L]; norm_num; linarith
    · dsimp [ε₉, c, Cm, L]; norm_num
  have hc1_ge : (1 / 4 : ℝ) * L - L / 776 ≤ c1v := by
    dsimp [c1v, SCLevels.c1N9, ε₉, Cm, L]; norm_num; linarith
  have hc2_ge : L / 776 ≤ c2v := by
    have h1 := SCLevels.c2N9_apriori hd (by norm_num : 1 ≤ Cm) (by norm_num : (1 : ℝ) / (1 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2 - 1 / (4 : ℝ))
      (ε := ε₉) (by dsimp [ε₉, Cm, L]; norm_num)
    have e : (1 : ℝ) / (1 : ℝ) * Real.log (d : ℝ) / (8 * (Cm : ℝ)) = L / 776 := by
      dsimp [Cm, L]; norm_num
    have h1' : (1 : ℝ) / (1 : ℝ) * Real.log (d : ℝ) / (8 * (Cm : ℝ)) ≤ c2v := h1
    linarith
  have hSide : c.Side d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact hd
      | (dsimp only [c]; norm_num; done)
      | (dsimp only [c, κNv, L, L1]; linarith)
      | (dsimp only [c, κNv, L, L1]; norm_num; linarith)
      | (dsimp only [c]; linarith)
      | (dsimp only [c]; norm_num; linarith)
      | (dsimp only [c, L, L1]; positivity)
      | skip
    · dsimp only [c]
      rw [lt_min_iff]; constructor <;> linarith
  have hThr : c.Thr d := ⟨le_rfl, le_rfl⟩
  have hCst : StopsLevelsCstOK d c Cm Cp rc ε₉ := by
    refine ⟨by norm_num [c], by norm_num [c], by norm_num [Cm], by norm_num [Cp],
      SCTransport.isPathCost_one (by omega), fun _ _ => zero_le_one, by norm_num [rc], by norm_num [rc],
      by norm_num [c], by norm_num [c, rc], hε9_pos, hε9_le, ?_, ?_, ?_,
      by dsimp [c, c1v]; norm_num, by dsimp [c, c2v]; norm_num⟩
    · dsimp [c, Cp, L]; norm_num
    · dsimp [c, Cm, L]; norm_num
    · dsimp [c, Cp, L]; norm_num
  have hq : (Real.log (d : ℝ) / 1000) / (4 * Real.log (d : ℝ)) = 1 / 4000 := by
    field_simp; ring
  have hNondeg : StopsCstNondeg d c Cm Cp rc := by
    refine ⟨by dsimp [c, L]; positivity, by norm_num [c], by norm_num [c], ?_, ?_, rfl, rfl,
      le_rfl, by norm_num [c], le_rfl, le_rfl, le_rfl, fun _ _ => by norm_num [rc]⟩
    · rw [hq]
    · rw [hq]; norm_num [c]
  obtain ⟨_, K₀, hK₀1, hZ26⟩ := SCB26.N.frozenZ_isPathCost hd
  obtain ⟨hZpc, hZdom_all⟩ := hZ26 K₀ 1 1 [] le_rfl one_pos (fun _ h => by cases h)
  let κU : ℝ := κ₀Of d c hSide
  have hκ0 : 0 < κU := κ₀Of_pos d c hSide
  let Src : SCB25.KBDSrc :=
    { Zfam := SCB26.zB26 d K₀ 1 1 []
      cU := cUOf d c hSide κU hκ0 le_rfl
      CU := CUOf d c hSide κU hκ0 le_rfl
      C₀ := 1
      B0 := 1
      cW := 0
      Ddeg := 0
      Cmk := 0
      Nt := 0
      κt := 1
      εt := 0
      Cext := 0 }
  have hSrcOk : Src.Ok d :=
    ⟨hZpc, cUOf_pos d c hSide κU hκ0 le_rfl, CUOf_pos d c hSide κU hκ0 le_rfl,
      le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, zero_lt_one, le_rfl⟩
  have hZdom : ZDom d Src.Zfam := fun V _ _ G _ hdeg L' =>
    (hZdom_all V G hdeg L').2.2.2.2.1
  have hRate : SrcRateOK Src (cUOf d c hSide κU hκ0 le_rfl) (CUOf d c hSide κU hκ0 le_rfl) :=
    ⟨le_rfl, le_rfl⟩
  refine ⟨c, Cm, Cp, rc, ε₉, hSide, hThr, hCst, hNondeg, Src, hSrcOk, hZdom, hRate, ?_⟩
  intro V _ _ t P K X A20
  have hProb : ∀ τ, SCStops.IsProb (SCB26.jointLaw2 K P X τ) := fun τ =>
    (SCB26.N.jointLaw2_facts hd V K P X τ).1
  let src0 : Word d t → ConcreteD.StopsDat K X → A20 → StopsSrc V d :=
    fun _ _ _ => emptyStopsSrc V d
  have hOff : ∀ (w : Word d t) (τ : SCB26.PhiEnv K X) (a : A20),
      (SyOf P K X Cm Cp c.M c.Nst src0 w τ a).OffCount c.c0 := by
    intro w τ a h
    show (univ.filter (fun _ : Unit => (1 : ℕ) = h)).card ≤ h + 1
    by_cases h1 : 1 = h
    · subst h1; simp
    · simp [h1]
  have hProj : ∀ (w : Word d t) (τ : SCB26.PhiEnv K X) (a : A20), ProjU6Side (d := d) c
      (SyOf P K X Cm Cp c.M c.Nst src0 w τ a) :=
    fun _ _ _ => ⟨⟨fun i => Empty.elim i, fun i => Empty.elim i,
      fun i => Empty.elim i, fun i => Empty.elim i⟩, fun i => Empty.elim i, fun i => Empty.elim i⟩
  have hsum0 : ∀ (s : Finset (emptyStopsSrc V d).ι) (f : (emptyStopsSrc V d).ι → ℝ),
      ∑ i ∈ s, f i = 0 := fun _ _ => sum_eq_zero fun i _ => Empty.elim i
  have hcard0 : ∀ (s : Finset (emptyStopsSrc V d).ι), s.card = 0 := fun s =>
    card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun i _ => Empty.elim i)
  have hShort : ∀ (w : Word d t) (τ : SCB26.PhiEnv K X) (a : A20), ShortSide (d := d) c
      (SyOf P K X Cm Cp c.M c.Nst src0 w τ a)
      (Probe2A5.zWord P Src.Zfam w) := by
    intro w τ a
    refine ⟨fun i => Empty.elim i, fun _ => ?_, fun _ => ?_⟩
    · rw [hsum0]; simp [c]
    · rw [hsum0]; simp [c]
  have hWin : ∀ (w : Word d t) (τ : SCB26.PhiEnv K X) (a : A20), WinSide c
      (SyOf P K X Cm Cp c.M c.Nst src0 w τ a) :=
    fun w τ a => ⟨fun i => Empty.elim i, fun p => Empty.elim p, hOff w τ a⟩
  refine ⟨?_, ?_⟩
  · intro w _ τ a
    refine ⟨hProj w τ a, hShort w τ a, hWin w τ a, ?_⟩
    refine ⟨fun _ _ => ?_, fun _ _ _ _ _ _ _ => ?_, fun _ _ => ?_,
      fun _ _ _ _ => ?_, fun _ _ _ _ _ _ _ => ?_, ?_⟩
    · rw [hcard0]; simp [c]
    · simp_rw [hsum0, mul_zero, sum_const_zero]; simp [c]
    · rw [hcard0]; simp [c]
    · simp_rw [hsum0, mul_zero, sum_const_zero]; simp [c]
    · simp_rw [hsum0, mul_zero, sum_const_zero]; simp [c]
    · show ∑ σp, SCB26.jointLaw2 K P X τ σp *
          Real.exp (c.c17 * (SyOf P K X Cm Cp c.M c.Nst src0 w τ a).n17score d c.ε' c.κ' σp) ≤
        Real.exp (c.C17 * (Probe2A5.zWord P Src.Zfam w + Probe2A5.biasBare P w))
      have hsc : ∀ σp, (SyOf P K X Cm Cp c.M c.Nst src0 w τ a).n17score d c.ε' c.κ' σp = 0 := fun _ =>
        hsum0 _ _
      simp_rw [hsc, mul_zero, Real.exp_zero, mul_one]
      rw [(hProb τ).2]
      simp [c]
  · intro w _ τ a
    refine ⟨hProj w τ a, hShort w τ a, hWin w τ a,
      ⟨fun i => Empty.elim i, fun i => Empty.elim i,
        fun _ _ => by rw [hcard0]; exact Nat.zero_le _,
        fun i => Empty.elim i, fun i => Empty.elim i⟩,
      ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩,
      ⟨fun _ _ _ => by rw [hsum0]; simp [rc]; positivity,
        fun i => Empty.elim i, fun _ ν hν0 hν1 hνac r => ?_⟩,
      ⟨fun _ _ _ _ _ _ _ => by simp_rw [hsum0, mul_zero, sum_const_zero]; simp [c],
        fun _ _ _ _ _ _ _ => by simp_rw [hsum0, mul_zero, sum_const_zero]; simp [c]⟩⟩
    simp_rw [hsum0, mul_zero, sum_const_zero]
    have hprob := SCProb.hcMu_prob P.GS (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
    have hkl0 : 0 ≤ SCProb.kl ν (SCCutsPre.muC P.GS d) :=
      SCProb.kl_nonneg_of_le ν _ hν0 hprob.1 hνac
        (by change ∑ σ, SCProb.hcMu P.GS _ σ ≤ _; rw [hprob.2, hν1])
    have hz5 : 0 ≤ SCLevels.zN5 P.GS d (SCLevels.bbList (bbOf P w) t) := by
      unfold SCLevels.zN5
      refine add_nonneg ?_ (sum_nonneg fun x _ => (SCCutsPre.V0c_pos hd V P.GS P.GS_degree_le x).le)
      unfold SCPathCount.pcN1a
      have h0 : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.2 (Nat.succ_pos _)
      have hsup : 0 ≤ (range (Fintype.card V + 1)).sup' nonempty_range_add_one
          (fun l => SCPathCount.pairLen P.GS d (SCLevels.bbList (bbOf P w) t) l /
            ((1 : ℝ) + l) ^ 2) :=
        le_trans (div_nonneg (SCPathCount.pairLen_nonneg _ 0) (by positivity))
          (le_sup' (f := fun l => SCPathCount.pairLen P.GS d (SCLevels.bbList (bbOf P w) t) l /
            ((1 : ℝ) + l) ^ 2) h0)
      exact add_nonneg zero_le_one hsup
    exact mul_nonneg (mul_nonneg (by norm_num [rc]) (Real.exp_pos _).le) (add_nonneg hz5 hkl0)

end CritFPTAS.ConcreteEU4.N
