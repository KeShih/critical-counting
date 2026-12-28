import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `b26_u7m3_bare`

Proves `SCB26.N.b26_u7m3_bare` (`SCB26Nodes.lean:35`, `stops.md:93`, `SCStopsV1.lean:94-119`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26
open CritFPTAS.Probe2A5 (cstar b26K zWord biasBare)

private lemma supE_nonneg {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype Ex] [Nonempty Ex]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (i : ι) (g r : ℕ) (σ : Ω) : 0 ≤ X.supE i g r σ := by
  unfold SCStops.Sys.supE
  have hbdd : BddAbove (Set.range fun e : Ex => X.Esucc i g r σ e ^ 2) :=
    Set.Finite.bddAbove (Set.finite_range _)
  exact le_trans (sq_nonneg _) (le_ciSup hbdd (Classical.arbitrary Ex))

private lemma EU_nonneg {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [Fintype ι] [Fintype Λ]
    [Fintype Ex] [Nonempty Ex]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (d CB M Nst : ℕ) (β κ κ₁ κU δ' ε' κ'' Z Yb : ℝ)
    (hZ : 0 ≤ Z) (hY : 0 ≤ Yb) (σ : Ω) :
    0 ≤ X.EU d CB M Nst β κ κ₁ κU δ' ε' κ'' Z Yb σ := by
  unfold SCStops.Sys.EU SCStops.Sys.n17score SCStops.Sys.Tsq
  refine add_nonneg (add_nonneg (add_nonneg hZ hY) ?_) ?_
  · refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    refine add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) ?_) (sq_nonneg _)) (sq_nonneg _)
    refine sum_nonneg fun g _ => sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (supE_nonneg X i g r σ)
  · refine sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le ?_
    refine add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    exact sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _))

/-- Node proof for `b26_u7m3_bare` (`stops.md:93`, `SCStopsV1.lean:94-119`). -/
theorem b26_u7m3_bare_proof {d : ℕ} (hd : 2 ≤ d) (hTot : B26TotBareStmt d) :
    B26U7M3BareStmt d := by
  intro hU7M3 Zfam hZ C₀ hC₀ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
    CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
    hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
    hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  obtain ⟨κ₀, hκ₀, hStep⟩ := hU7M3 CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN
    CK α ω CJ b Crho C9 c1 c2 Kw Cb δW δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0
    hM hβ hκ hκκ hκN hCg hMCg hCobs hbp hC5 hC15 hd' hA0 hA0M hM1 heps hCK hCKe hω hb hbA hbM
    hbc hc2 hεA hCrho hCJ hC9 hKw hCb hδW hδκ hκ'' hδ'0 hδ' hc17 hC17 hCZ2 hCx hηx hηδ
  refine ⟨κ₀, hκ₀, fun κU hκU hκUle => ?_⟩
  obtain ⟨cU, CU, CM3, CU7, hcU, hCU, hCM3, hCU7, hConcl⟩ := hStep κU hκU hκUle
  obtain ⟨hcTot, hRouteD⟩ := hTot.1 cU CU cQ 2 C₀ CQ hcU hCU hcQ (by norm_num : (0 : ℝ) ≤ 2) hC₀
  set KU := b26K 2 CQ cQ
  set KTot := b26K (max 2 (2 * Real.exp (aObs d))) CQ cQ
  refine ⟨cstar cU CU cQ, cTotRouteD d cU CU cQ C₀, KU, KTot,
    Probe2A5.cstar_pos hcU hCU hcQ, hcTot,
    le_trans hcQ.le (le_max_right _ _), le_trans hcQ.le (le_max_right _ _), ?_⟩
  intro V _ _ m P Qd n T t hn Sp St _ μ hμ ι Λ Y Ex P' K' _ _ _ _ _ _ _ _ _ X hIn τ
  have hQ1 := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
  have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
  have hU7_mom : ∀ w : Word d t, (P.bareRun w).isSome → ∀ τ' : St,
      ∑ σ, μ τ' σ * Real.exp (cU *
        (X w τ').EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ) ≤
        Real.exp (CU * (zWord P Zfam w + biasBare P w)) := by
    intro w hw τ'
    obtain ⟨hU6, hU3k, hU5k, hM3, hU7⟩ := hIn w hw τ'
    exact (hConcl (μ τ') (X w τ') (zWord P Zfam w) (biasBare P w)
      (hμ τ') (hZw0 w) (Probe2A5.biasBare_nonneg P w) hU6 hU3k hU5k hM3 hU7).2.2.2
  have hℰ0 : ∀ w : Word d t, (P.bareRun w).isSome → ∀ σ τ',
      0 ≤ (X w τ').EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ :=
    fun w _ σ τ' => EU_nonneg (X w τ') d CB M Nst β κ κ₁ κU δ' ε' κ''
      (zWord P Zfam w) (biasBare P w) (hZw0 w) (Probe2A5.biasBare_nonneg P w) σ
  refine ⟨?_, ?_⟩
  · exact Probe2A5.b26_bare_M2 hd P Qd n T t μ (fun τ' => (hμ τ').1) (fun τ' => (hμ τ').2.le)
      (zWord P Zfam) hZw0
      (fun w σ τ' => (X w τ').EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ)
      hcU hCU hcQ (by norm_num : (0 : ℝ) ≤ 2) hU7_mom hQ1 τ
  · exact hRouteD V m P Qd n T t Sp St μ (zWord P Zfam)
      (fun w σ τ' => (X w τ').EU d CB M Nst β κ κ₁ κU δ' ε' κ'' (zWord P Zfam w) (biasBare P w) σ)
      (fun τ' => (hμ τ').1) (fun τ' => (hμ τ').2.le) hZw0 hℰ0 hU7_mom hQ1 τ

end CritFPTAS.SCB26.N
