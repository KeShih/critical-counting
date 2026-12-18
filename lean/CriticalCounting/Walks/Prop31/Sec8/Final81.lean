import CriticalCounting.Walks.Prop31.Sec8.FinalWin
import CriticalCounting.Walks.Prop31.Sec8.Stage81

/-!
# Sec8/Final81: Lemma 8.1 with the second-factor (eq:car) discharged (B3 S8.11, S8.23)

Lane L8, integration. Paper (§8, Lemma 8.1, tex 637–643, and its proof tex 686–688):

> `Σ_j ‖U_j u‖²/(h_j+δ) ≼ ‖u‖²`. (eq:sharing) … For (eq:offset) this gives squared sum at most
> `C(a + e^{-10L⁴})‖u‖²` per stage for each sign. A fixed target follows one interval at a time.
> From any subtree its expected number of stages is at most `2 + (1-Θ_0)^{-1}`. Summing
> conditionally at stage starts proves (eq:car) for these differences and likewise for the original
> input errors by (eq:trial). Choose `a, β, α` small enough for the second product estimate …

* `car_stage` (**S8.23**): for one target, from every subtree root `x`,
  `E_x Σ_{rows} D^{(2)}(u)² ≤ 2(3d+1)(2γ_J² + 4d²β² + C_win·2(a+ε_w)(1 + a/(a-ε₀)))‖u‖²`, where
  `D^{(2)} = secD` with the stage reference (the per-window bound `win_stage`, summed over the stage
  windows with `stage_sum_cost` (S8.22(d)), then `sec_car`). Rows below a stop carry nothing
  because the comparison stop is hereditary.
* **`lemma81_final`**: `lemma81_stage` with `D2 j y = secD hw Λ (P j) (ref of the stage of j at y) y`
  and `hCar2` **proved** by `car_stage`. `hPert2` (the analytic observation for the second rows) is
  kept in the form of `lemma81_split`, now with this `D2`.

Hypotheses added for the windows (beyond `lemma81_stage` minus `hCar2`):
cross-lane: `hFC` (`LiftFC Λ`), `hH1`, `hH2` (`CmpHyp` of the target pair and of the interval
reference pairs), `hAO1`, `hAO2`, `hAOi` (`PertHyp` of the chord rows of the target pair, of the
interval reference pairs and of the trivial individual pair);
graph-level: `hdepth` (every word of length `n` is `ostop`), `hher` (the comparison stop is
hereditary), `hst1`, `hst2` (the pairs stop only at comparison stops or at `s(I) ≥ a`), `hρ1`, `hρ2`
(S8.13(a,b) + I-51(b): nonzero-stop probability of the pairs `≤ s_j + ε_w`, `≤ s(I) + ε_w` from rows
before the outer cutoff);
constants/smallness: `hβr` (`β ≤ r_B/8`), `hεw0`, `hε0` (`0 ≤ ε₀`), `hγ2c` (the second-factor
`γ₂²` dominates the (eq:car) constant).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

/-- **S8.23**: (eq:car) for the second factor of one target, from every subtree root. -/
theorem car_stage (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (S : StageData d ι κ)
    {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ} (HS : StageHyp S n ε0 CL Pc J)
    (hε0 : 0 ≤ ε0) {j : κ} (hj : j ∈ J) {P : CmpData d ι} {stop1 : Word d → Bool}
    {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εw : ℝ}
    (W : WinHyp hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εw)
    (hher : ∀ y i, P.stop y = true → P.stop (y ++ [i]) = true) (x : Word d)
    (hx : x.length ≤ n) (u : ι → ℂ) :
    tS P.stop (fun y => secD hw Λ P (S.refOf j (S.stage j y)) y u ^ 2) x (n - x.length) ≤
      2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 +
        CWin d (rB d) (MB d) Cp β * (2 * (S.a + εw)) * (1 + S.a / (S.a - ε0))) * nsq w u := by
  have hu := nsq_nonneg hw u
  have hCW := CWin_nonneg hd (rB d) (MB d) Cp β
  have haε : 0 ≤ S.a + εw := by linarith [HS.a_pos, W.εc0]
  have hae : 0 < S.a - ε0 := by linarith [HS.eps_lt]
  have hfr : 0 ≤ 1 + S.a / (S.a - ε0) := by
    have := div_nonneg HS.a_pos.le hae.le; linarith
  by_cases hreach : ∀ k < x.length, P.stop (x.take k) = false
  · refine sec_car hd hw Λ P (fun y => S.refOf j (S.stage j y)) W.tr1 W.tr2 W.trJ x
      (n - x.length) u ?_
    have h := stage_sum_cost S HS hε0 hj P.stop W.stopO
      (f := fun y => wPart Λ P (S.refOf j (S.stage j y)) u y)
      (fun y => wPart_nonneg hw Λ P _ u y)
      (c := CWin d (rB d) (MB d) Cp β * (2 * (S.a + εw)) * nsq w u)
      (fun y hy hyn => win_stage hd hw Λ S HS hj W y hy hyn u) x hreach hx
    refine h.trans (le_of_eq ?_)
    ring
  · push_neg at hreach
    obtain ⟨k, hk, hks⟩ := hreach
    have hks' : P.stop (x.take k) = true := by simpa using hks
    have hstop : P.stop x = true := by
      have := stop_of_prefix hher (x.drop k) (x.take k) hks'
      rwa [List.take_append_drop] at this
    rw [tS_of_stop _ hstop]
    have : 0 ≤ CWin d (rB d) (MB d) Cp β * (2 * (S.a + εw)) * (1 + S.a / (S.a - ε0)) := by
      positivity
    positivity

/-- **Lemma 8.1 (eq:sharing)** with the stage construction and the second-factor (eq:car)
(S8.23) proved. -/
theorem lemma81_final (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hAO : ∀ j p, (P j).stop p = false → PertHyp w Cp γ (chordR hw Λ s (P j) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    -- the stage model (graph level)
    (S : StageData d ι κ) {ε0 CL : ℝ} {Pc : Finset κ → Prop} (HS : StageHyp S n ε0 CL Pc J)
    (hYj : ∀ j, S.Yj j = (P j).Y1) {M : ℝ} (hM : ((J.image S.piece0).card : ℝ) ≤ M)
    -- first factors of the stage references (cross-lane)
    {Cp1 γ1 : ℝ} (hboxI : ∀ I y x, S.YI I y x ∈ Set.Icc (0 : ℝ) 2)
    (htrI : ∀ I, Pc I → TrialSub Λ (S.YI I) β)
    (hpertI : ∀ I, Pc I → FstPert hw Λ (!s) (S.YI I) Cp1 γ1)
    (hpertj : ∀ j ∈ J, FstPert hw Λ (!s) (P j).Y1 Cp1 γ1)
    (hγ1 : 0 ≤ γ1) (hγ1s : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2)
    (hsm1 : T71Small n (max (C1F d) Cp1) (c1F d) γ1)
    (hΘ : CE d Cp1 * (ε0 / S.a) ^ (2 * thetaF d) ≤ 1 / 4)
    -- classification of the stops
    (tgt ct : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1)
    (hct : ∀ j y, ct j y = 0 ∨ ct j y = 1)
    (hclass : ∀ j y, tgt j y = 0 → nzStop (P j) y = 1 → ct j y = 1)
    -- the comparison stops and target stops vs. the stage model (graph level)
    (hstopO : ∀ j ∈ J, ∀ y, S.ostop y = true → (P j).stop y = true)
    (hstopT : ∀ j ∈ J, ∀ y, S.a ≤ S.sj j y → (P j).stop y = true)
    (htgtT : ∀ j ∈ J, ∀ y, tgt j y = 1 → S.a ≤ S.sj j y)
    (hsj0 : ∀ j ∈ J, ∀ y, 0 ≤ S.sj j y)
    (hmj : ∀ j ∈ J, ∀ y : Word d, y.length < n → S.ostop y = false →
      S.sj j y = (∑ i, S.sj j (y ++ [i])) / d)
    (h : κ → ℝ) (hsjh : ∀ j ∈ J, S.sj j [] ≤ h j) (hh : ∀ j ∈ J, 0 ≤ h j)
    -- the comparison windows of S8.23
    (hFC : LiftFC Λ) (stop1 : κ → Word d → Bool) (stop2 : κ → Finset κ → Word d → Bool)
    (hH1 : ∀ j ∈ J, CmpHyp (cmpW (P j) (stop1 j)))
    (hH2 : ∀ j ∈ J, ∀ I, Pc I → CmpHyp (refC S (P j) (stop1 j) (stop2 j) (.inter I)))
    (hAO1 : ∀ j ∈ J, ∀ s' p, stop1 j p = false →
      PertHyp w Cp γ (chordR hw Λ s' (cmpW (P j) (stop1 j)) p))
    (hAO2 : ∀ j ∈ J, ∀ I, Pc I → ∀ s' p, stop2 j I p = false →
      PertHyp w Cp γ (chordR hw Λ s' (refC S (P j) (stop1 j) (stop2 j) (.inter I)) p))
    (hAOi : ∀ j ∈ J, ∀ s' p, stop1 j p = false →
      PertHyp w Cp γ (chordR hw Λ s' (refC S (P j) (stop1 j) (stop2 j) .indiv) p))
    (hβr : β ≤ rB d / 8) (hdepth : ∀ y : Word d, y.length = n → S.ostop y = true)
    (hher : ∀ j ∈ J, ∀ y i, (P j).stop y = true → (P j).stop (y ++ [i]) = true)
    (hst1 : ∀ j ∈ J, ∀ y, stop1 j y = true → (P j).stop y = true)
    (hst2 : ∀ j ∈ J, ∀ I y, stop2 j I y = true → (P j).stop y = true ∨ S.a ≤ S.sI I y)
    {εw : ℝ} (hεw0 : 0 ≤ εw)
    (hρ1 : ∀ j ∈ J, ∀ y : Word d, (∀ k ≤ y.length, S.ostop (y.take k) = false) → ∀ k,
      tE (stop1 j) (nzStop (cmpW (P j) (stop1 j))) y k ≤ S.sj j y + εw)
    (hρ2 : ∀ j ∈ J, ∀ I, Pc I → ∀ y : Word d, (∀ k ≤ y.length, S.ostop (y.take k) = false) →
      ∀ k, tE (stop2 j I) (nzStop (refC S (P j) (stop1 j) (stop2 j) (.inter I))) y k ≤
        S.sI I y + εw)
    (hε0 : 0 ≤ ε0)
    -- second factor (S8.21 pert: cross-lane)
    {σ1 Cp2 γ2 : ℝ} (hσ : 0 < σ1) (hσ1 : σ1 < 1 / 2)
    (hPert2 : ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      PertHyp w Cp2 γ2 (secRow Λ s (S.Qst P j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n))
        (fun y => secD hw Λ (P j) (S.refOf j (S.stage j y)) y) x))
    (hγ2 : 0 ≤ γ2) (hsm2 : T71Small n (max (C2S d) Cp2) (c2S d σ1) γ2)
    (hγ2c : 2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 +
      CWin d (rB d) (MB d) Cp β * (2 * (S.a + εw)) * (1 + S.a / (S.a - ε0))) ≤ γ2 ^ 2)
    -- cutoff
    (u : ι → ℂ) {δ εc : ℝ} (ha1 : S.a ≤ 1) (hδ : 0 < δ)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d Cp * εc) ≤ δ) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + δ) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) Cp2 / c2S d σ1) * S.a⁻¹ *
        δ ^ (2 * σ1 - 1) * (3 * CE d Cp1 ^ 2 * CL * M)) * nsq w u := by
  have W : ∀ j ∈ J, WinHyp hw Λ S Pc (P j) j n (stop1 j) (stop2 j) β γJ Cp γ εw := fun j hj =>
    { FC := hFC
      H1 := hH1 j hj
      H2 := hH2 j hj
      hYj := hYj j
      β0 := hβ
      βr := hβr
      tr1 := h1 j
      tr2 := h2 j
      trJ := hJ j
      trI := htrI
      AO1 := hAO1 j hj
      AO2 := hAO2 j hj
      AOi := hAOi j hj
      γ0 := hγ0
      γge := hγ
      small := hsmall
      stopO := hstopO j hj
      stopT := hstopT j hj
      depth := hdepth
      st1 := hst1 j hj
      st2 := hst2 j hj
      εc0 := hεw0
      ρ1 := hρ1 j hj
      ρ2 := hρ2 j hj }
  refine lemma81_stage hd hw Λ s J P H hβ h1 h2 hJ hAO hγ0 hγ n hsmall S HS hYj hM hboxI htrI
    hpertI hpertj hγ1 hγ1s hsm1 hΘ tgt ct htgt hct hclass hstopO hstopT htgtT hsj0 hmj h hsjh hh
    hσ hσ1 (fun j y => secD hw Λ (P j) (S.refOf j (S.stage j y)) y) hPert2 ?_ hγ2 hsm2 u ha1 hδ
    hPc hcut
  intro j hj x hx u'
  exact (car_stage hd hw Λ S HS hε0 hj (W j hj) (hher j hj) x hx u').trans
    (mul_le_mul_of_nonneg_right hγ2c (nsq_nonneg hw u'))

end CriticalCounting.Walks.Prop31.Sec8
