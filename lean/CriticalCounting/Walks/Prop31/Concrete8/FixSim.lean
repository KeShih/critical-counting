import CriticalCounting.Walks.Prop31.Concrete8.FixWin

/-!
# Concrete8/FixSim: Lemma 8.1 with repaired window hypotheses (B3 S8.11, S8.20, S8.23)

Lane L15 (repair of lane L8's `Sec8/Final81.lean` and `Sec8/FinalSim.lean`). Paper (§8, Lemma 8.1,
tex 637–643, and its proof tex 676–688):

> `Σ_j ‖U_j u‖²/(h_j+δ) ≼ ‖u‖²`. (eq:sharing) … All input operators of one sign commute. … The
> analytic observation with `l = √Var h` proves (eq:pert). … For (eq:offset) this gives squared sum
> at most `C(a + e^{-10L⁴})‖u‖²` per stage for each sign. … Summing conditionally at stage starts
> proves (eq:car) for these differences and likewise for the original input errors by (eq:trial).

* `offset_stageC` — L8's `offset_stage` (S8.20 at a reachable row) from `WinHypC`, applying
  `offset_size_hit` at fuel `n − |x|` (instead of `1`);
* **`lemma81_finalC`** — L8's `lemma81_final` with `car_stageC` (`FixWin.lean`);
* **`lemma81_simC`** — L8's `lemma81_sim` (all analytic-observation inputs from `IsSimLift`).

The conclusions are verbatim those of L8. The only changes are in the hypotheses
(see `FixWin.lean` for the reason):
* `hρ1 : ∀ j ∈ J, ∀ y, (P j).stop y = false →
    tE (stop1 j) (nzStop (cmpW (P j) (stop1 j))) y (n - y.length) ≤ S.sj j y + εw`
  (L8: for every `y` without outer stop and **every fuel `k`**, false for `k = 1`);
* `hρ2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → ∀ y, (P j).stop y = false →
    tE (stop2 j I) (nzStop (refC …)) y (n - y.length) ≤ S.sI I y + εw` (same change, and `I ∋ j`);
* `hH2` (and `hAO2` in `lemma81_finalC`) only for pieces `I ∋ j`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Concrete8

open Transport FC Glue Sec8

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

/-- **S8.20 at a reachable row** (repaired hypotheses): the lifted offset of the stage
reference. -/
theorem offset_stageC (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (S : StageData d ι κ)
    {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ} (HS : StageHyp S n ε0 CL Pc J)
    {j : κ} (hj : j ∈ J) {P : CmpData d ι} {stop1 : Word d → Bool}
    {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εw : ℝ}
    (W : WinHypC hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εw) {x : Word d}
    (hx : ∀ k < x.length, P.stop (x.take k) = false) (hxs : P.stop x = false) (σ : Bool)
    (i : Fin d) :
    OpLe w (Λ.Lr σ (wS P (S.refOf j (S.stage j x)) x i))
      (CwOff d (rB d) (MB d) (2 * √(d * (S.a + εw))) β) := by
  have hxo : ∀ k ≤ x.length, S.ostop (x.take k) = false := by
    intro k hk
    have hPk : P.stop (x.take k) = false := by
      rcases lt_or_eq_of_le hk with hk | hk
      · exact hx k hk
      · rw [hk, List.take_length]; exact hxs
    cases ho : S.ostop (x.take k)
    · rfl
    · rw [W.stopO _ ho] at hPk; exact absurd hPk (by simp)
  have hxo' : ∀ k < x.length, S.ostop (x.take k) = false := fun k hk => hxo k hk.le
  have hxn : x.length < n := W.len_lt hxs
  have hfuel : n - x.length = (n - x.length - 1) + 1 := by omega
  have hb := holoB_bCm d
  have hβ4 : β ≤ rB d / 4 := by have := rB_pos d; linarith [W.βr]
  have hy1' : stop1 x = false := by
    cases h : stop1 x
    · rfl
    · rw [W.st1 x h] at hxs; exact absurd hxs (by simp)
  have hy1 : (cmpW P stop1).stop x = false := hy1'
  have hρ1 : tE (cmpW P stop1).stop (nzStop (cmpW P stop1)) x ((n - x.length - 1) + 1) ≤
      S.a + εw := by
    have hsj : S.sj j x < S.a := stage_indiv_lt S W.stopT hxs
    rw [← hfuel]; exact (W.ρ1 x hxs).trans (by linarith)
  have haε : 0 ≤ S.a + εw := by linarith [HS.a_pos, W.εc0]
  cases hst : S.stage j x with
  | inter I =>
    obtain ⟨hjI, hPc, hsI, _⟩ := stage_inter_props S HS hj hxo' hst
    have hy2 : (refC S P stop1 stop2 (.inter I)).stop x = false := by
      show stop2 I x = false
      cases h : stop2 I x
      · rfl
      · rcases W.st2 I x h with h' | h'
        · rw [hxs] at h'; exact absurd h' (by simp)
        · linarith
    have hρ2 : tE (refC S P stop1 stop2 (.inter I)).stop (nzStop (refC S P stop1 stop2 (.inter I)))
        x ((n - x.length - 1) + 1) ≤ S.a + εw := by
      rw [← hfuel]; exact (W.ρ2 I hPc hjI x hxs).trans (by linarith)
    exact offset_size_hit hd hw W.FC σ W.H1 (W.H2 I hPc hjI) rfl W.β0 W.tr1 W.tr2 (W.trI I hPc)
      hb hβ4 hy1 hy2 (n - x.length - 1) hρ1 hρ2 i
  | indiv =>
    have H2 : CmpHyp (refC S P stop1 stop2 .indiv) :=
      { rec1 := W.H1.rec1, rec2 := W.H1.rec1, J01 := W.H1.J01, box1 := W.H1.box1,
        box2 := W.H1.box1 }
    have hρ2 : tE (refC S P stop1 stop2 .indiv).stop (nzStop (refC S P stop1 stop2 .indiv))
        x ((n - x.length - 1) + 1) ≤ S.a + εw := by
      have : NeZero d := ⟨by omega⟩
      simp only [refC]
      rw [tE_congr _ (g' := fun _ => (0 : ℝ)) (fun x _ _ => nzStop_trivial P stop1 _), tE_const]
      exact haε
    have h := offset_size_hit hd hw W.FC σ W.H1 H2 rfl W.β0 W.tr1 W.tr2 W.tr1 hb hβ4 hy1 hy1'
      (n - x.length - 1) hρ1 hρ2 i
    have e : S.refOf j .indiv = P.Y1 := by simp [StageData.refOf, W.hYj]
    rw [e]
    exact h

/-- **Lemma 8.1 (eq:sharing)** with the stage construction and the second-factor (eq:car)
(S8.23) proved, repaired window hypotheses (L8's `lemma81_final`). -/
theorem lemma81_finalC (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hAO : ∀ j p, (P j).stop p = false → PertHyp w Cp γ (chordR hw Λ s (P j) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    (S : StageData d ι κ) {ε0 CL : ℝ} {Pc : Finset κ → Prop} (HS : StageHyp S n ε0 CL Pc J)
    (hYj : ∀ j, S.Yj j = (P j).Y1) {M : ℝ} (hM : ((J.image S.piece0).card : ℝ) ≤ M)
    {Cp1 γ1 : ℝ} (hboxI : ∀ I y x, S.YI I y x ∈ Set.Icc (0 : ℝ) 2)
    (htrI : ∀ I, Pc I → TrialSub Λ (S.YI I) β)
    (hpertI : ∀ I, Pc I → FstPert hw Λ (!s) (S.YI I) Cp1 γ1)
    (hpertj : ∀ j ∈ J, FstPert hw Λ (!s) (P j).Y1 Cp1 γ1)
    (hγ1 : 0 ≤ γ1) (hγ1s : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2)
    (hsm1 : T71Small n (max (C1F d) Cp1) (c1F d) γ1)
    (hΘ : CE d Cp1 * (ε0 / S.a) ^ (2 * thetaF d) ≤ 1 / 4)
    (tgt ct : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1)
    (hct : ∀ j y, ct j y = 0 ∨ ct j y = 1)
    (hclass : ∀ j y, tgt j y = 0 → nzStop (P j) y = 1 → ct j y = 1)
    (hstopO : ∀ j ∈ J, ∀ y, S.ostop y = true → (P j).stop y = true)
    (hstopT : ∀ j ∈ J, ∀ y, S.a ≤ S.sj j y → (P j).stop y = true)
    (htgtT : ∀ j ∈ J, ∀ y, tgt j y = 1 → S.a ≤ S.sj j y)
    (hsj0 : ∀ j ∈ J, ∀ y, 0 ≤ S.sj j y)
    (hmj : ∀ j ∈ J, ∀ y : Word d, y.length < n → S.ostop y = false →
      S.sj j y = (∑ i, S.sj j (y ++ [i])) / d)
    (h : κ → ℝ) (hsjh : ∀ j ∈ J, S.sj j [] ≤ h j) (hh : ∀ j ∈ J, 0 ≤ h j)
    (hFC : LiftFC Λ) (stop1 : κ → Word d → Bool) (stop2 : κ → Finset κ → Word d → Bool)
    (hH1 : ∀ j ∈ J, CmpHyp (cmpW (P j) (stop1 j)))
    (hH2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → CmpHyp (refC S (P j) (stop1 j) (stop2 j) (.inter I)))
    (hAO1 : ∀ j ∈ J, ∀ s' p, stop1 j p = false →
      PertHyp w Cp γ (chordR hw Λ s' (cmpW (P j) (stop1 j)) p))
    (hAO2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → ∀ s' p, stop2 j I p = false →
      PertHyp w Cp γ (chordR hw Λ s' (refC S (P j) (stop1 j) (stop2 j) (.inter I)) p))
    (hAOi : ∀ j ∈ J, ∀ s' p, stop1 j p = false →
      PertHyp w Cp γ (chordR hw Λ s' (refC S (P j) (stop1 j) (stop2 j) .indiv) p))
    (hβr : β ≤ rB d / 8) (hdepth : ∀ y : Word d, y.length = n → S.ostop y = true)
    (hher : ∀ j ∈ J, ∀ y i, (P j).stop y = true → (P j).stop (y ++ [i]) = true)
    (hst1 : ∀ j ∈ J, ∀ y, stop1 j y = true → (P j).stop y = true)
    (hst2 : ∀ j ∈ J, ∀ I y, stop2 j I y = true → (P j).stop y = true ∨ S.a ≤ S.sI I y)
    {εw : ℝ} (hεw0 : 0 ≤ εw)
    (hρ1 : ∀ j ∈ J, ∀ y : Word d, (P j).stop y = false →
      tE (stop1 j) (nzStop (cmpW (P j) (stop1 j))) y (n - y.length) ≤ S.sj j y + εw)
    (hρ2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → ∀ y : Word d, (P j).stop y = false →
      tE (stop2 j I) (nzStop (refC S (P j) (stop1 j) (stop2 j) (.inter I))) y (n - y.length) ≤
        S.sI I y + εw)
    (hε0 : 0 ≤ ε0)
    {σ1 Cp2 γ2 : ℝ} (hσ : 0 < σ1) (hσ1 : σ1 < 1 / 2)
    (hPert2 : ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      PertHyp w Cp2 γ2 (secRow Λ s (S.Qst P j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n))
        (fun y => secD hw Λ (P j) (S.refOf j (S.stage j y)) y) x))
    (hγ2 : 0 ≤ γ2) (hsm2 : T71Small n (max (C2S d) Cp2) (c2S d σ1) γ2)
    (hγ2c : 2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 +
      CWin d (rB d) (MB d) Cp β * (2 * (S.a + εw)) * (1 + S.a / (S.a - ε0))) ≤ γ2 ^ 2)
    (u : ι → ℂ) {δ εc : ℝ} (ha1 : S.a ≤ 1) (hδ : 0 < δ)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d Cp * εc) ≤ δ) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + δ) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) Cp2 / c2S d σ1) * S.a⁻¹ *
        δ ^ (2 * σ1 - 1) * (3 * CE d Cp1 ^ 2 * CL * M)) * nsq w u := by
  have W : ∀ j ∈ J, WinHypC hw Λ S Pc (P j) j n (stop1 j) (stop2 j) β γJ Cp γ εw := fun j hj =>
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
      her := hher j hj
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
  exact (car_stageC hd hw Λ S HS hε0 hj (W j hj) x hx u').trans
    (mul_le_mul_of_nonneg_right hγ2c (nsq_nonneg hw u'))

variable [DecidableEq ι]

/-- **Lemma 8.1 (eq:sharing)**, all analytic-observation inputs from a similarity lift, repaired
window hypotheses (L8's `lemma81_sim`; same conclusion). -/
theorem lemma81_simC (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) (Λ : LiftSys ι w) (s : Bool)
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ)
    (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    {β γJ γ : ℝ} (hβ : 0 ≤ β) (hγJ0 : 0 ≤ γJ)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (hγr : γ ≤ Holo.rCh d / 4)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) (Holo.Cch d hd)) (cCh d) γ)
    -- the stage model (graph level)
    (S : StageData d ι κ) {ε0 CL : ℝ} {Pc : Finset κ → Prop} (HS : StageHyp S n ε0 CL Pc J)
    (hYj : ∀ j, S.Yj j = (P j).Y1) {M : ℝ} (hM : ((J.image S.piece0).card : ℝ) ≤ M)
    -- interval references (cross-lane: box, (eq:trial))
    (hboxI : ∀ I y x, S.YI I y x ∈ Set.Icc (0 : ℝ) 2)
    (htrI : ∀ I, Pc I → TrialSub Λ (S.YI I) β)
    -- first-factor smallness
    {γ1 : ℝ} (hγ1 : 0 ≤ γ1) (hγ1s : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2)
    (hγ1r : γ1 ≤ Holo.rF d hd / 4)
    (hsm1 : T71Small n (max (C1F d) (Holo.CFst d hd)) (c1F d) γ1)
    (hΘ : CE d (Holo.CFst d hd) * (ε0 / S.a) ^ (2 * thetaF d) ≤ 1 / 4)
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
    -- the comparison windows of S8.23 (CmpHyp cross-lane; the rest graph level)
    (stop1 : κ → Word d → Bool) (stop2 : κ → Finset κ → Word d → Bool)
    (hH1 : ∀ j ∈ J, CmpHyp (cmpW (P j) (stop1 j)))
    (hH2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → CmpHyp (refC S (P j) (stop1 j) (stop2 j) (.inter I)))
    (hβr : β ≤ rB d / 8) (hdepth : ∀ y : Word d, y.length = n → S.ostop y = true)
    (hher : ∀ j ∈ J, ∀ y i, (P j).stop y = true → (P j).stop (y ++ [i]) = true)
    (hst1 : ∀ j ∈ J, ∀ y, stop1 j y = true → (P j).stop y = true)
    (hst2 : ∀ j ∈ J, ∀ I y, stop2 j I y = true → (P j).stop y = true ∨ S.a ≤ S.sI I y)
    {εw : ℝ} (hεw0 : 0 ≤ εw)
    (hρ1 : ∀ j ∈ J, ∀ y : Word d, (P j).stop y = false →
      tE (stop1 j) (nzStop (cmpW (P j) (stop1 j))) y (n - y.length) ≤ S.sj j y + εw)
    (hρ2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → ∀ y : Word d, (P j).stop y = false →
      tE (stop2 j I) (nzStop (refC S (P j) (stop1 j) (stop2 j) (.inter I))) y (n - y.length) ≤
        S.sI I y + εw)
    (hε0 : 0 ≤ ε0)
    -- second factor smallness
    {σ1 γ2 : ℝ} (hσ : 0 < σ1) (hσ1 : σ1 < 1 / 2) (hγ2 : 0 ≤ γ2) (hγ2r : γ2 ≤ Holo.rS2 d hd / 4)
    (hCw : CwOff d (rB d) (MB d) (2 * √(d * (S.a + εw))) β ≤ γ2)
    (hsm2 : T71Small n (max (C2S d) (Holo.CSec d hd)) (c2S d σ1) γ2)
    (hγ2c : 2 * (3 * (d : ℝ) + 1) * (2 * γJ ^ 2 + 4 * (d : ℝ) ^ 2 * β ^ 2 +
      CWin d (rB d) (MB d) (Holo.Cch d hd) β * (2 * (S.a + εw)) * (1 + S.a / (S.a - ε0))) ≤
        γ2 ^ 2)
    -- cutoff
    (u : ι → ℂ) {δ εc : ℝ} (ha1 : S.a ≤ 1) (hδ : 0 < δ)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d (Holo.Cch d hd) * εc) ≤ δ) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + δ) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) (Holo.CSec d hd) / c2S d σ1) * S.a⁻¹ *
        δ ^ (2 * σ1 - 1) * (3 * CE d (Holo.CFst d hd) ^ 2 * CL * M)) * nsq w u := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw a).le
  have hFC : LiftFC Λ := liftFC_of_sim hw hΨ
  -- closeness constants
  obtain ⟨hβγ, hJγ⟩ := const_le_chord hd hβ hγJ0 hγ0 hγ
  have hβγ1 : β ≤ γ1 := const_le_first hd hβ hγ1 hγ1s
  obtain ⟨hβγ2, hJγ2⟩ := const_le_second hd hβ hγJ0 hγ2
    (W_nonneg hd (Holo.Cch d hd) HS hεw0) hγ2c
  -- chord rows (any pair with (eq:trial) inputs, either sign)
  have AOgen : ∀ (P' : CmpData d ι), CmpHyp P' → TrialSub Λ P'.Y1 β → TrialSub Λ P'.Y2 β →
      TrialSub Λ P'.J γJ → ∀ s' p,
        PertHyp w (Holo.Cch d hd) γ (chordR (fun a => (hw a).le) Λ s' P' p) := by
    intro P' H' t1 t2 tJ s' p
    obtain ⟨Ψ', h'⟩ := exists_sim hw hΨ s'
    exact Holo.pertHyp_chordR_holo hd hw h' P' H' p hγ0 hγr
      (fun x => chordIn_opLe hw0 hβ hγJ0 t1 t2 tJ hβγ hJγ s' p x)
  have Hi : ∀ j ∈ J, CmpHyp (refC S (P j) (stop1 j) (stop2 j) .indiv) := fun j hj =>
    { rec1 := (hH1 j hj).rec1, rec2 := (hH1 j hj).rec1, J01 := (hH1 j hj).J01,
      box1 := (hH1 j hj).box1, box2 := (hH1 j hj).box1 }
  have hAO : ∀ j p, (P j).stop p = false →
      PertHyp w (Holo.Cch d hd) γ (chordR (fun a => (hw a).le) Λ s (P j) p) :=
    fun j p _ => AOgen (P j) (H j) (h1 j) (h2 j) (hJ j) s p
  have hAO1 : ∀ j ∈ J, ∀ s' p, stop1 j p = false →
      PertHyp w (Holo.Cch d hd) γ (chordR (fun a => (hw a).le) Λ s' (cmpW (P j) (stop1 j)) p) :=
    fun j hj s' p _ => AOgen _ (hH1 j hj) (h1 j) (h2 j) (hJ j) s' p
  have hAO2 : ∀ j ∈ J, ∀ I, Pc I → j ∈ I → ∀ s' p, stop2 j I p = false →
      PertHyp w (Holo.Cch d hd) γ
        (chordR (fun a => (hw a).le) Λ s' (refC S (P j) (stop1 j) (stop2 j) (.inter I)) p) :=
    fun j hj I hPc hjI s' p _ => AOgen _ (hH2 j hj I hPc hjI) (htrI I hPc) (h1 j) (hJ j) s' p
  have hAOi : ∀ j ∈ J, ∀ s' p, stop1 j p = false →
      PertHyp w (Holo.Cch d hd) γ
        (chordR (fun a => (hw a).le) Λ s' (refC S (P j) (stop1 j) (stop2 j) .indiv) p) :=
    fun j hj s' p _ => AOgen _ (Hi j hj) (h1 j) (h1 j) (hJ j) s' p
  -- first rows
  have hpertI : ∀ I, Pc I → FstPert (fun a => (hw a).le) Λ (!s) (S.YI I) (Holo.CFst d hd) γ1 :=
    fun I hPc => Holo.fstPert_holo_not hd hw hΨ (hboxI I) hγ1 hγ1r fun y k =>
      OpLe.mono' (fun v => TrialSub.nrm_le hw0 hβ (htrI I hPc) (!s) _ v) hβγ1
  have hpertj : ∀ j ∈ J, FstPert (fun a => (hw a).le) Λ (!s) (P j).Y1 (Holo.CFst d hd) γ1 :=
    fun j _ => Holo.fstPert_holo_not hd hw hΨ (H j).box1 hγ1 hγ1r fun y k =>
      OpLe.mono' (fun v => TrialSub.nrm_le hw0 hβ (h1 j) (!s) _ v) hβγ1
  -- the window hypotheses
  have W : ∀ j ∈ J, WinHypC (fun a => (hw a).le) Λ S Pc (P j) j n (stop1 j) (stop2 j) β γJ
      (Holo.Cch d hd) γ εw := fun j hj =>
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
      her := hher j hj
      st1 := hst1 j hj
      st2 := hst2 j hj
      εc0 := hεw0
      ρ1 := hρ1 j hj
      ρ2 := hρ2 j hj }
  -- second rows
  have hreach : ∀ j ∈ J, ∀ x : Word d, (P j).stop x = false →
      ∀ k < x.length, (P j).stop (x.take k) = false := by
    intro j hj x hx k hk
    cases hs : (P j).stop (x.take k)
    · rfl
    · have := stop_of_prefix (hher j hj) (x.drop k) (x.take k) hs
      rw [List.take_append_drop, hx] at this; exact absurd this (by simp)
  have hPert2 := Holo.hPert2_holo hd hw hΨ J P H S hYj hboxI tgt htgt n hσ hσ1 hγ2 hγ2r
    (fun j _ x _ _ x' => chordIn_opLe hw0 hβ hγJ0 (h1 j) (h2 j) (hJ j) hβγ2 hJγ2 s x x')
    (fun j hj x _ hs k => (offset_stageC hd (fun a => (hw a).le) Λ S HS hj (W j hj)
      (hreach j hj x hs) hs s k).mono' hCw)
  exact lemma81_finalC hd (fun a => (hw a).le) Λ s J P H hβ h1 h2 hJ hAO hγ0 hγ n hsmall S HS
    hYj hM hboxI htrI hpertI hpertj hγ1 hγ1s hsm1 hΘ tgt ct htgt hct hclass hstopO hstopT htgtT
    hsj0 hmj h hsjh hh hFC stop1 stop2 hH1 hH2 hAO1 hAO2 hAOi hβr hdepth hher hst1 hst2 hεw0 hρ1
    hρ2 hε0 hσ hσ1 hPert2 hγ2 hsm2 hγ2c u ha1 hδ hPc hcut

end CriticalCounting.Walks.Prop31.Concrete8
