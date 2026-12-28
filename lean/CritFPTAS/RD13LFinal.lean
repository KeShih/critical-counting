import CritFPTAS.RD13LN_n16_sq
import CritFPTAS.RD13LN_win_count
import CritFPTAS.RD13LN_win_sum
import CritFPTAS.RD13LN_r19_dom
import CritFPTAS.RD13LN_bsl_dom
import CritFPTAS.RD13LN_rep_int19
import CritFPTAS.RD13LN_rep_int26
import CritFPTAS.RD13LN_disint_d6
import CritFPTAS.RD13LN_spinLaw_sub
import CritFPTAS.RD13LN_nonvac_toy
import CritFPTAS.RD13LN_dom_int
import CritFPTAS.RD13LN_disint_d6_atom
import CritFPTAS.RD13LN_n17_mono

/-!
# RD13 final assembly

All frozen nodes and targets are assembled from their proved node files.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD13L.N

open CritFPTAS.RD13L

/-- (N16) squared: `(B + Σ_{r<R}(A+E))² ≤ c16 κ′ · rowBr` when `|E| ≤ 1` (`levels.md:244, 251`). -/
theorem n16_sq : N16SqStmt := n16_sq_proof

/-- A subinterval lies in at most `m+1` windows of length `m`; `Σ_m (m+1)e^{−b₀m} ≤ cWin e^{−b₀h/2}` (`readout.md:50`). -/
theorem win_count : WinCountStmt := win_count_proof

/-- The window sum of nonnegative row weights is at most `cWin` times the `e^{−b₀m_i/2}`-weighted sum (`readout.md:50`). -/
theorem win_sum (hC : WinCountStmt) : WinSumStmt := win_sum_proof hC

/-- Pathwise (R19) domination by the (N17) score at `b₀/2` (`readout.md:48-50`). -/
theorem r19_dom (d : ℕ) (hN : N16SqStmt) (hW : WinSumStmt) : R19DomStmt d :=
  r19_dom_proof d hN hW

/-- Pathwise domination of `Σ_j R⁰_j` by the (N17) score at `b₁ = 1` plus `B·Z` (`readout.md:72`). -/
theorem bsl_dom (d : ℕ) (hN : N16SqStmt) : BslDomStmt d := bsl_dom_proof d hN

/-- Per-status-datum (R19) and `RedrawDisint` give the integrated field `AH.R19Int` (`combination.md:23-26`). -/
theorem rep_int19 (d : ℕ) : RepInt19Stmt d := rep_int19_proof d

/-- Per-status-datum (B26) for `Σ_j R⁰_j` and `RedrawDisint` give the integrated field `AH.B26Int` (`combination.md:23-26`). -/
theorem rep_int26 (d : ℕ) : RepInt26Stmt d := rep_int26_proof d

/-- `RedrawDisint` for `muPhi2` and `withA20 muPhi2` from the frozen `SCB26.MuPhi2DisintStmt` (`d6phi3Final.lean` `redraw_law_given_status`). -/
theorem disint_d6 (d : ℕ) (hD : SCB26.MuPhi2DisintStmt d) : DisintD6Stmt d := disint_d6_proof d hD

/-- The D6 spin law is a sub-probability law (`SCPhi2Hid.lean:64`; `AHPivotData.lean:231`). -/
theorem spinLaw_sub {d : ℕ} (hd : 2 ≤ d) : SpinLawSubStmt d := spinLaw_sub_proof hd

/-- The toy data satisfy every hypothesis of `rd13_core` with fixed constants, with window sum `(t+1)e^{−1}` (P16; `AHM2v2Check.lean` `toy_r19Int`). -/
theorem nonvac_toy (d : ℕ) : NonVacStmt d := nonvac_toy_proof d

/-- The integrated (R19) and (B26) bounds pass to measurable dominated forecasts (`combination.md:23-26`; `stops.md:3`). -/
theorem dom_int (d : ℕ) : DomIntStmt d := dom_int_proof d

/-- `RedrawDisint` at `withA20 muPhi2` with the (A20) atom in the environment, from the frozen `SCB26.MuPhi2DisintStmt` (`d6phi3Final.lean` `redraw_law_given_status`). -/
theorem disint_d6_atom (d : ℕ) (hD : SCB26.MuPhi2DisintStmt d) : DisintD6AtomStmt d :=
  disint_d6_atom_proof d hD

/-- (N17)-R3 passes to a score at most `k b₀ > 0` times the given one, at rate `c17/k` (`levels.md:249-253`). -/
theorem n17_mono (d : ℕ) : N17MonoStmt d := n17_mono_proof d

end CritFPTAS.RD13L.N

namespace CritFPTAS.RD13L

open Finset Real MeasureTheory
open CritFPTAS.Probe2A5 (zWord N17R3 biasBare)

/-- **Route D on an abstract hidden law** (`readout.md:45-50, 72`; `combination.md:23-26`). -/
theorem rd13_core {d : ℕ} (hd : 2 ≤ d) : RD13CoreStmt d := by
  intro Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  obtain ⟨cQ, CQ, hcQ, hAt⟩ := (Probe2A5.isPathCost_iff_at Zfam).1 hZ
  have hc16 : 0 < c16 κ' := by
    unfold c16
    have : Real.exp (-κ') < 1 := by
      have h := Real.exp_lt_exp.2 (show -κ' < 0 by linarith); rwa [Real.exp_zero] at h
    exact div_pos (by norm_num) (by linarith)
  have hcWin : ∀ b₀, 0 < b₀ → 0 < cWin b₀ := by
    intro b₀ hb₀
    unfold cWin
    have : Real.exp (-(b₀ / 2)) < 1 := by
      have h := Real.exp_lt_exp.2 (show -(b₀ / 2) < 0 by linarith); rwa [Real.exp_zero] at h
    have h1 : 0 < 1 - Real.exp (-(b₀ / 2)) := by linarith
    positivity
  have hAro : ∀ b₀, 0 < b₀ → 0 < CW * cWin b₀ * c16 κ' := fun b₀ hb₀ =>
    mul_pos (mul_pos hCW (hcWin b₀ hb₀)) hc16
  have hC17p : ∀ b, 0 < b → 0 < C17 b + 1 := fun b hb => by linarith [hC17 b hb]
  have hK0 : 0 ≤ Probe2A5.b26K 2 CQ cQ := le_trans hcQ.le (le_max_right _ _)
  have hc19 : ∀ b₀, 0 < b₀ →
      0 < Probe2A5.c19Of c17 (fun b => C17 b + 1) (fun b => CW * cWin b * c16 κ') (fun _ => 0) cQ b₀ :=
    fun b₀ hb₀ => Probe2A5.c19Of_pos hcQ hb₀ hc17 hC17p hAro (fun _ _ => le_rfl)
  have hc26 : 0 < Probe2A5.admRate (c17 1) (C17 1 + 1) (CBs * c16 κ') Bdum cQ :=
    Probe2A5.admRate_pos (hc17 1 one_pos) (hC17p 1 one_pos).le (mul_pos hCBs hc16) hBdum hcQ
      (Or.inl (hC17p 1 one_pos))
  refine ⟨Probe2A5.c19Of c17 (fun b => C17 b + 1) (fun b => CW * cWin b * c16 κ') (fun _ => 0) cQ,
    fun _ => Probe2A5.b26K 2 CQ cQ, Probe2A5.admRate (c17 1) (C17 1 + 1) (CBs * c16 κ') Bdum cQ,
    Probe2A5.b26K 2 CQ cQ, fun b₀ hb₀ => ⟨hc19 b₀ hb₀, hK0⟩, hc26, hK0, ?_⟩
  intro V _ _ m P Qd n T t hn Sp St Ω ι _ _ μ μΦ sp env D hμ0 hμ1 hdis hN16 hWC hBC hN17 hmW hmB
  have hQ1 := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
  have hZw0 : ∀ w : Word d t, 0 ≤ zWord P Zfam w := Probe2A5.zWord_nonneg P hAt
  have hN17p : N17R3 P t (fun _ => μ) (zWord P Zfam) (D.score κ') c17 (fun b => C17 b + 1) := by
    intro b₀ hb₀ w hw τ
    refine (hN17 b₀ hb₀ w hw τ).trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ zWord P Zfam w + biasBare P w := add_nonneg (hZw0 w) (Probe2A5.biasBare_nonneg P w)
    nlinarith
  have hdom := N.r19_dom d N.n16_sq (N.win_sum N.win_count) κ' CW hκ' hCW.le V P t Sp St ι D
    (zWord P Zfam) hN16 hWC
  have hRep := Probe2A5.r19rep_of_n17 hd P Qd n T t (fun _ => μ) (fun _ => hμ0) (fun _ => hμ1)
    (zWord P Zfam) hZw0 (D.score κ') D.W c17 (fun b => C17 b + 1) (fun b => CW * cWin b * c16 κ')
    (fun _ => 0) hcQ (by norm_num : (0 : ℝ) ≤ 2) hc17 (fun b hb => (hC17p b hb).le) hAro
    (fun _ _ => le_rfl) hN17p hdom hQ1
  have hbsl := N.bsl_dom d N.n16_sq κ' CBs Bdum hκ' hCBs.le V P t Sp St ι D (zWord P Zfam) hN16 hBC
  have hRep26 := Probe2A5.b26rep_of_n17 hd P Qd n T t (fun _ => μ) (fun _ => hμ0) (fun _ => hμ1)
    (zWord P Zfam) hZw0 (D.score κ') D.Bs c17 (fun b => C17 b + 1) one_pos hcQ
    (by norm_num : (0 : ℝ) ≤ 2) (hc17 1 one_pos) (hC17p 1 one_pos).le (mul_pos hCBs hc16) hBdum
    hN17p hbsl hQ1
  exact ⟨N.rep_int19 d V m P Qd n T t Sp St Ω μΦ μ sp env hdis D.W _ _ (fun _ _ => hK0) hRep hmW,
    N.rep_int26 d V m P Qd n T t Sp St Ω μΦ μ sp env hdis D.Bs _ _ hK0 hRep26 hmB⟩

/-- **The fields `RDHyps2.r19`, `RDHyps2.b26` of an M2 v2 model** (`AHRDv2Model.lean:273-277`). -/
theorem rd13_fields {d : ℕ} (hd : 2 ≤ d) : RD13FieldsStmt d := by
  intro Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  obtain ⟨c19, C19, c26, C26, hpos, hc26, hC26, h⟩ :=
    rd13_core hd Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  refine ⟨c19, C19, c26, C26, hpos, hc26, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn H Qlen r₁ κ c B 𝓜 Sp St ι _ μ sp env D hμ0 hμ1 hdis hW hB hN16 hWC
    hBC hN17 hmW hmB
  have hWf : 𝓜.Wenv = fun w η => D.W w (sp η) (env η) := funext fun w => funext fun η => hW w η
  have hBf : 𝓜.Bsl = fun w η => D.Bs w (sp η) (env η) := funext fun w => funext fun η => hB w η
  have hmW' : ∀ w s' m', Measurable (fun η => D.W w (sp η) (env η) s' m') := fun w s' m' => by
    simpa only [hW] using hmW w s' m'
  have hmB' : ∀ w j x, Measurable (fun η => D.Bs w (sp η) (env η) j x) := fun w j x => by
    simpa only [hB] using hmB w j x
  have key := h V m P Qd n T t hn Sp St 𝓜.base.ΦHid ι μ 𝓜.base.μΦ sp env D hμ0 hμ1 hdis hN16 hWC
    hBC hN17 hmW' hmB'
  rw [hWf, hBf]
  exact key

/-- **Route D at the D6 law** `withA20 (muPhi2 K P X) wA` (`readout.md:45-50, 72`; PROBE3-SYNTHESIS §2.9). -/
theorem rd13_d6 {d : ℕ} (hd : 2 ≤ d) (hD : SCB26.MuPhi2DisintStmt d) : RD13D6Stmt d := by
  intro Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  obtain ⟨c19, C19, c26, C26, hpos, hc26, hC26, h⟩ :=
    rd13_core hd Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  refine ⟨c19, C19, c26, C26, hpos, hc26, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn K hK X hℓ A _ _ _ wA hw0 hw1 ι D hN16 hWC hBC hN17 hmW hmB
  obtain ⟨hs0, hs1⟩ := N.spinLaw_sub hd V P
  exact h V m P Qd n T t hn (Finset V) (SCB26.PhiEnv K X) (SC.Phi.Hid2.Hid K X × A) ι
    (SC.Phi.Hid2.spinLaw P) (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA)
    (fun η => SC.Phi.Hid2.spinRedraw K X η.1) (fun η => SCB26.phiEnv K X η.1) D hs0 hs1
    ((N.disint_d6 d hD V K hK P X hℓ).2 A wA hw0 hw1) hN16 hWC hBC hN17 hmW hmB

/-- **Non-vacuity** (P16): the hypotheses of `rd13_core` hold on the toy data with fixed constants at every `t` (`AHM2v2Check.lean` `toy_r19Int`). -/
theorem rd13_nonvac (d : ℕ) : NonVacStmt d := N.nonvac_toy d

/-! ## Statement review 2026-12-25: domination form -/

/-- Factorization of the true envelopes through `(sp, env)` gives `WDom` (`AHRDv2Model.lean:273`). -/
theorem wDom_of_eq {d t : ℕ} {Sp St ι Ω : Type} {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (D : FcData d t Sp St ι) (sp : Ω → Sp) (env : Ω → St)
    (Wt : Word d t → Ω → ℕ → ℕ → ℝ) (h : ∀ w η, Wt w η = D.W w (sp η) (env η)) :
    D.WDom P sp env Wt :=
  fun w _ η b₀ _ => (h w η).symm ▸ le_rfl

/-- Factorization of the true slot values through `(sp, env)` gives `BDom` (`AHRDv2Model.lean:277`). -/
theorem bDom_of_eq {d t : ℕ} {Sp St ι Ω : Type} {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (D : FcData d t Sp St ι) (sp : Ω → Sp) (env : Ω → St)
    (Bt : Word d t → Ω → ℕ → Fin d → ℂ) (h : ∀ w η, Bt w η = D.Bs w (sp η) (env η)) :
    D.BDom P sp env Bt :=
  fun w _ η => (h w η).symm ▸ le_rfl

/-- Pointwise `|Wt| ≤ |D.W|` on the window range of bare-simple words gives `WDom` (`readout.md:45`). -/
theorem wDom_of_abs {d t : ℕ} {Sp St ι Ω : Type} {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (D : FcData d t Sp St ι) (sp : Ω → Sp) (env : Ω → St)
    (Wt : Word d t → Ω → ℕ → ℕ → ℝ)
    (h : ∀ w : Word d t, (P.bareRun w).isSome → ∀ η, ∀ s' ∈ range (t + 1), ∀ m' ∈ Icc 1 (t + 1),
      |Wt w η s' m'| ≤ |D.W w (sp η) (env η) s' m'|) :
    D.WDom P sp env Wt := by
  intro w hw η b₀ _
  unfold AH.winSumW
  refine sum_le_sum fun s' hs => sum_le_sum fun m' hm => mul_le_mul_of_nonneg_left ?_
    (Real.exp_pos _).le
  rw [← sq_abs, ← sq_abs (D.W w (sp η) (env η) s' m')]
  exact pow_le_pow_left₀ (abs_nonneg _) (h w hw η s' hs m' hm) 2

/-- Pointwise `‖Bt‖ ≤ ‖D.Bs‖` on the slot range of bare-simple words gives `BDom` (`readout.md:72`). -/
theorem bDom_of_norm {d t : ℕ} {Sp St ι Ω : Type} {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (D : FcData d t Sp St ι) (sp : Ω → Sp) (env : Ω → St)
    (Bt : Word d t → Ω → ℕ → Fin d → ℂ)
    (h : ∀ w : Word d t, (P.bareRun w).isSome → ∀ η, ∀ j ∈ range (t + 1), ∀ x : Fin d,
      ‖Bt w η j x‖ ≤ ‖D.Bs w (sp η) (env η) j x‖) :
    D.BDom P sp env Bt := by
  intro w hw η
  unfold AH.bslSumW
  exact sum_le_sum fun j hj => sum_le_sum fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h w hw η j hj x) 2

/-- **Route D for dominated true forecasts on an abstract hidden law** (`stops.md:3`; `readout.md:45-50, 72`). -/
theorem rd13_core_dom {d : ℕ} (hd : 2 ≤ d) : RD13CoreDomStmt d := by
  intro Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  obtain ⟨c19, C19, c26, C26, hpos, hc26, hC26, h⟩ :=
    rd13_core hd Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  refine ⟨c19, C19, c26, C26, hpos, hc26, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn Sp St Ω ι _ _ μ μΦ sp env D Wt Bt hμ0 hμ1 hdis hWd hBd hN16 hWC hBC
    hN17 hmW hmB hmWt hmBt
  obtain ⟨k19, k26⟩ := h V m P Qd n T t hn Sp St Ω ι μ μΦ sp env D hμ0 hμ1 hdis hN16 hWC hBC hN17
    hmW hmB
  have hDI := N.dom_int d V m P Qd n T t Ω μΦ
  exact ⟨hDI.1 _ Wt c19 C19 (fun b₀ hb₀ => (hpos b₀ hb₀).1.le) hWd hmWt k19,
    hDI.2 _ Bt c26 C26 hc26.le hBd hmBt k26⟩

/-- **The fields `RDHyps2.r19`, `RDHyps2.b26` for dominated model forecasts** (`AHRDv2Model.lean:273-277, 336-337`). -/
theorem rd13_fields_dom {d : ℕ} (hd : 2 ≤ d) : RD13FieldsDomStmt d := by
  intro Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  obtain ⟨c19, C19, c26, C26, hpos, hc26, hC26, h⟩ :=
    rd13_core_dom hd Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  refine ⟨c19, C19, c26, C26, hpos, hc26, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn H Qlen r₁ κ c B 𝓜 Sp St ι _ μ sp env D hμ0 hμ1 hdis hWd hBd hN16
    hWC hBC hN17 hmW hmB hmWt hmBt
  exact h V m P Qd n T t hn Sp St 𝓜.base.ΦHid ι μ 𝓜.base.μΦ sp env D 𝓜.Wenv 𝓜.Bsl hμ0 hμ1 hdis
    hWd hBd hN16 hWC hBC hN17 hmW hmB hmWt hmBt

/-- **Route D at the D6 law for dominated true forecasts, the environment keeping the (A20) atom** (`stops.md:3`; `readout.md:45-50, 72`). -/
theorem rd13_d6_dom {d : ℕ} (hd : 2 ≤ d) (hD : SCB26.MuPhi2DisintStmt d) : RD13D6DomStmt d := by
  intro Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  obtain ⟨c19, C19, c26, C26, hpos, hc26, hC26, h⟩ :=
    rd13_core_dom hd Zfam hZ κ' CW CBs Bdum hκ' hCW hCBs hBdum c17 C17 hc17 hC17
  refine ⟨c19, C19, c26, C26, hpos, hc26, hC26, ?_⟩
  intro V _ _ m P Qd n T t hn K hK X hℓ A _ _ _ wA hw0 hw1 ι D Wt Bt hWd hBd hN16 hWC hBC hN17
    hmW hmB hmWt hmBt
  obtain ⟨hs0, hs1⟩ := N.spinLaw_sub hd V P
  exact h V m P Qd n T t hn (Finset V) (SCB26.PhiEnv K X × A) (SC.Phi.Hid2.Hid K X × A) ι
    (SC.Phi.Hid2.spinLaw P) (SC.Phi.Hid2.withA20 (SC.Phi.Hid2.muPhi2 K P X) wA)
    (fun η => SC.Phi.Hid2.spinRedraw K X η.1) (fun η => (SCB26.phiEnv K X η.1, η.2)) D Wt Bt
    hs0 hs1 (N.disint_d6_atom d hD V K hK P X hℓ A wA hw0 hw1) hWd hBd hN16 hWC hBC hN17 hmW hmB
    hmWt hmBt

/-- **(N17)-R3 under score domination** (R2 adapter; `levels.md:249-253`). -/
theorem rd13_n17_mono (d : ℕ) : N17MonoStmt d := N.n17_mono d

end CritFPTAS.RD13L
