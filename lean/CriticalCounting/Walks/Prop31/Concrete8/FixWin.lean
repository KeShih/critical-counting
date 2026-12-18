import CriticalCounting.Walks.Prop31.Sec8.FinalSim

/-!
# Concrete8/FixWin: (eq:car) of the second factor over the stages, repaired hypotheses (B3 S8.23)

Lane L15 (repair of lane L8's `Sec8/FinalWin.lean`). Paper (§8, "Choosing the common reference",
tex 686–687):

> From any pre-crossing row compare the two actual tuples and the reference until first reaching
> `N_I`, or until failure or a fresh auxiliary cutoff. … In an individual stage compare just until
> reaching `z_j` with its fixed restrictions. Apply (eq:transverse) to `π b` via the intermediate
> diagonal tuple, continuing the comparison beyond a stage change if necessary but counting only that
> stage's costs. For (eq:offset) this gives squared sum at most `C(a + e^{-10L⁴})‖u‖²` per stage for
> each sign. A fixed target follows one interval at a time. From any subtree its expected number of
> stages is at most `2 + (1-Θ_0)^{-1}`. Summing conditionally at stage starts proves (eq:car) for
> these differences and likewise for the original input errors by (eq:trial).

This file is L8's `WinHyp` / `win_row` / `win_stage` / `car_stage` with the following **repair**
(all other fields, statements and proofs are L8's, reused by import):

* **`ρ1`, `ρ2` at the full horizon.** L8's `WinHyp.ρ1` reads
  `∀ y (no outer stop), ∀ k, tE stop1 (nzStop (cmpW P stop1)) y k ≤ s_j(y) + ε_c`, and `win_stage`
  uses it with `k = 1`. For the concrete objects this is false: `nzStop` is `1` at every row whose two
  angle *functions* differ, e.g. at every live child from which `z_j` is reachable in the residual
  graph (the hard-core recursion is strictly monotone), whereas `s_j(y)` is a hitting probability,
  `≈ d^{-dist(v_y, z_j)}`, and `s_j(root) ≤ h_j` forbids enlarging it. What holds (S8.13(a,b) +
  I-51(b)) is the bound at the full horizon `n − |y|`, where `tE` is the genuine nonzero-stop
  probability. Here `ρ1`, `ρ2` are required at fuel `n − |y|` for rows with `P.stop y = false`, and
  `win_stageC` applies `wPart_hit` with `n − |y| − 1` (instead of `0`); `y.length < n` at such rows
  (`WinHypC.len_lt`: rows of length `n` are outer-stopped and `P.stop` is hereditary, new field
  `her`).
* **`H2`, `AO2`, `ρ2` only for pieces containing `j`.** For `j ∉ I` the reference prior
  `D_0 ∪ E_{<min I}` may differ from `D^{(j)}` outside `N_I`, so `ρ2` fails; L8 only uses these
  fields for the current stage of `j`, which contains `j` (`stage_inter_props`).

## Statements
* `WinHypC` (the repaired window hypotheses), `WinHypC.len_lt`, `win_rowC`;
* `win_stageC` (**S8.23 per stage window**, same conclusion as L8's `win_stage`);
* **`car_stageC`** (**S8.23**, same conclusion as L8's `car_stage`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Concrete8

open Transport FC Sec8

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

/-- Repaired hypotheses for the stage windows of one target `j` with comparison `P`
(L8's `WinHyp` with `her`, `ρ1`/`ρ2` at fuel `n − |y|`, and `H2`/`AO2`/`ρ2` for `I ∋ j`). -/
structure WinHypC (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (S : StageData d ι κ)
    (Pc : Finset κ → Prop) (P : CmpData d ι) (j : κ) (n : ℕ) (stop1 : Word d → Bool)
    (stop2 : Finset κ → Word d → Bool) (β γJ Cp γ εc : ℝ) : Prop where
  FC : LiftFC Λ
  H1 : CmpHyp (cmpW P stop1)
  H2 : ∀ I, Pc I → j ∈ I → CmpHyp (refC S P stop1 stop2 (.inter I))
  hYj : S.Yj j = P.Y1
  β0 : 0 ≤ β
  βr : β ≤ rB d / 8
  tr1 : TrialSub Λ P.Y1 β
  tr2 : TrialSub Λ P.Y2 β
  trJ : TrialSub Λ P.J γJ
  trI : ∀ I, Pc I → TrialSub Λ (S.YI I) β
  AO1 : ∀ s p, stop1 p = false → PertHyp w Cp γ (chordR hw Λ s (cmpW P stop1) p)
  AO2 : ∀ I, Pc I → j ∈ I → ∀ s p, stop2 I p = false →
    PertHyp w Cp γ (chordR hw Λ s (refC S P stop1 stop2 (.inter I)) p)
  AOi : ∀ s p, stop1 p = false → PertHyp w Cp γ (chordR hw Λ s (refC S P stop1 stop2 .indiv) p)
  γ0 : 0 ≤ γ
  γge : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2
  small : T71Small n (max (CCh d) Cp) (cCh d) γ
  stopO : ∀ y, S.ostop y = true → P.stop y = true
  stopT : ∀ y, S.a ≤ S.sj j y → P.stop y = true
  depth : ∀ y : Word d, y.length = n → S.ostop y = true
  her : ∀ y i, P.stop y = true → P.stop (y ++ [i]) = true
  st1 : ∀ y, stop1 y = true → P.stop y = true
  st2 : ∀ I y, stop2 I y = true → P.stop y = true ∨ S.a ≤ S.sI I y
  εc0 : 0 ≤ εc
  ρ1 : ∀ y : Word d, P.stop y = false →
    tE stop1 (nzStop (cmpW P stop1)) y (n - y.length) ≤ S.sj j y + εc
  ρ2 : ∀ I, Pc I → j ∈ I → ∀ y : Word d, P.stop y = false →
    tE (stop2 I) (nzStop (refC S P stop1 stop2 (.inter I))) y (n - y.length) ≤ S.sI I y + εc

section win

variable {hw : ∀ x, 0 ≤ w x} {Λ : LiftSys ι w} {S : StageData d ι κ}

/-- A row that is not stopped by the comparison has length `< n`. -/
lemma WinHypC.len_lt {n : ℕ} {Pc : Finset κ → Prop} {P : CmpData d ι} {j : κ}
    {stop1 : Word d → Bool} {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εc : ℝ}
    (W : WinHypC hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εc) {y : Word d}
    (hy : P.stop y = false) : y.length < n := by
  by_contra h
  push_neg at h
  have h1 : (y.take n).length = n := by simp only [List.length_take]; omega
  have h2 := W.stopO _ (W.depth _ h1)
  have h3 := stop_of_prefix W.her (y.drop n) (y.take n) h2
  rw [List.take_append_drop, hy] at h3
  exact absurd h3 (by simp)

/-- A row inside the window of `q` is reachable, not stopped, and in the stage of `q`. -/
lemma win_rowC {n : ℕ} {Pc : Finset κ → Prop} {P : CmpData d ι} {j : κ} {stop1 : Word d → Bool}
    {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εc : ℝ}
    (W : WinHypC hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εc) {q : Word d}
    (hq : ∀ k < q.length, P.stop (q.take k) = false) {y : Word d}
    (hy : winEnd q (S.chgS P.stop j q) y = false) :
    P.stop y = false ∧ S.stage j y = S.stage j q ∧
      ∀ k ≤ y.length, S.ostop (y.take k) = false := by
  obtain ⟨x, rfl, hx⟩ := winEnd_false hy
  have hrow : ∀ k ≤ x.length, P.stop (q ++ x.take k) = false ∧
      S.stage j (q ++ x.take k) = S.stage j q := by
    intro k hk
    have h := hx k hk
    simp only [StageData.chgS, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at h
    exact h
  have hfull := hrow x.length le_rfl
  rw [List.take_length] at hfull
  refine ⟨hfull.1, hfull.2, fun k hk => ?_⟩
  have hPk : P.stop ((q ++ x).take k) = false := by
    rcases lt_or_ge k q.length with hk' | hk'
    · rw [List.take_append_of_le_length hk'.le]; exact hq k hk'
    · rw [List.take_append, List.take_of_length_le hk']
      exact (hrow (k - q.length) (by simp at hk; omega)).1
  cases ho : S.ostop ((q ++ x).take k)
  · rfl
  · rw [W.stopO _ ho] at hPk; exact absurd hPk (by simp)

variable (hd : 2 ≤ d) (hw) (Λ) (S)
include hd

/-- **S8.23, one stage window** (repaired hypotheses): from every reachable row `q`, the offset
part summed over the rows of the current stage of `j` is at most `C_win · 2(a + ε_c) ‖u‖²`. -/
theorem win_stageC {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (HS : StageHyp S n ε0 CL Pc J) {j : κ} (hj : j ∈ J) {P : CmpData d ι}
    {stop1 : Word d → Bool} {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εc : ℝ}
    (W : WinHypC hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εc) (q : Word d)
    (hq : ∀ k < q.length, P.stop (q.take k) = false) (hqn : q.length ≤ n) (u : ι → ℂ) :
    tS (S.chgS P.stop j q) (fun y => wPart Λ P (S.refOf j (S.stage j y)) u y) q (n - q.length)
      ≤ CWin d (rB d) (MB d) Cp β * (2 * (S.a + εc)) * nsq w u := by
  have : NeZero d := ⟨by omega⟩
  have hCW := CWin_nonneg hd (rB d) (MB d) Cp β
  have hu := nsq_nonneg hw u
  have haε : 0 ≤ S.a + εc := by linarith [HS.a_pos, W.εc0]
  have hR0 : 0 ≤ CWin d (rB d) (MB d) Cp β * (2 * (S.a + εc)) * nsq w u := by positivity
  set m := n - q.length with hm
  by_cases hs : P.stop q = true
  · have : S.chgS P.stop j q q = true := by simp [StageData.chgS, hs]
    rw [tS_of_stop _ this]; exact hR0
  have hsf : P.stop q = false := by simpa using hs
  -- reachability of `q`
  have hqo : ∀ k < q.length, S.ostop (q.take k) = false := fun k hk => by
    cases ho : S.ostop (q.take k)
    · rfl
    · have := hq k hk; rw [W.stopO _ ho] at this; exact absurd this (by simp)
  set stp := S.chgS P.stop j q with hstp
  set stW := winEnd q stp with hstW
  set st := S.stage j q with hst
  set P1 := cmpW P stop1 with hP1
  set P2 := refC S P stop1 stop2 st with hP2
  have hb := holoB_bCm d
  have hβ4 : β ≤ rB d / 4 := by have := rB_pos d; linarith [W.βr]
  -- the stage data at q
  have hstage : (∃ I, st = .inter I ∧ Pc I ∧ j ∈ I ∧ S.sI I q < S.a ∧ S.sj j q < S.a) ∨
      (st = .indiv ∧ S.sj j q < S.a) := by
    cases hc : S.stage j q with
    | inter I =>
      obtain ⟨hjI, hPc, h1, h2⟩ := stage_inter_props S HS hj hqo hc
      exact Or.inl ⟨I, hst.trans hc, hPc, hjI, h1, h2⟩
    | indiv => exact Or.inr ⟨hst.trans hc, stage_indiv_lt S W.stopT hsf⟩
  have h21 : P2.Y2 = P1.Y1 := by
    simp only [hP2, hP1]; cases st <;> rfl
  have hY : P2.Y1 = S.refOf j st := by
    simp only [hP2]; cases st with
    | inter I => rfl
    | indiv => simp [refC, StageData.refOf, W.hYj]
  have H2 : CmpHyp P2 := by
    rcases hstage with ⟨I, hI, hPc, hjI, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI]; exact W.H2 I hPc hjI
    · simp only [hP2, hI]
      exact { rec1 := W.H1.rec1, rec2 := W.H1.rec1, J01 := W.H1.J01, box1 := W.H1.box1,
              box2 := W.H1.box1 }
  have htr : TrialSub Λ P2.Y1 β := by
    rcases hstage with ⟨I, hI, hPc, _, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI]; exact W.trI I hPc
    · simp only [hP2, hI]; exact W.tr1
  have hAO2 : ∀ s p, P2.stop p = false → PertHyp w Cp γ (chordR hw Λ s P2 p) := by
    rcases hstage with ⟨I, hI, hPc, hjI, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI]; exact W.AO2 I hPc hjI
    · simp only [hP2, hI]; exact W.AOi
  -- the stops of the comparisons are window ends
  have hst1 : ∀ y, P1.stop y = true → (stW y || false) = true := by
    intro y hy
    have : stp y = true := by simp [hstp, StageData.chgS, W.st1 y hy]
    simp [hstW, winEnd_of_stp this]
  have hst2 : ∀ y, P2.stop y = true → (stW y || false) = true := by
    intro y hy
    rw [Bool.or_false]
    by_contra hc
    have hwf : stW y = false := by simpa using hc
    obtain ⟨hPy, hsy, hoy⟩ := win_rowC W hq hwf
    have hoy' : ∀ k < y.length, S.ostop (y.take k) = false := fun k hk => hoy k hk.le
    rcases hstage with ⟨I, hI, hPc, _, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI, refC] at hy
      rcases W.st2 I y hy with h | h
      · rw [hPy] at h; exact absurd h (by simp)
      · have := (stage_inter_props S HS hj hoy' (hsy.trans hI)).2.2.1; linarith
    · simp only [hP2, hI, refC] at hy
      rw [W.st1 y hy] at hPy; exact absurd hPy (by simp)
  -- the crude bound on window rows
  set Kc := 2 * d * CwOff d (rB d) (MB d) (2 * √(d * (S.a + εc))) β ^ 2
  have hKc : 0 ≤ Kc := by positivity
  have hcrude : ∀ y, stW y = false → ∀ v, wPart Λ P1 P2.Y1 v y ≤ Kc * nsq w v := by
    intro y hy v
    obtain ⟨hPy, hsy, hoy⟩ := win_rowC W hq hy
    have hoy' : ∀ k < y.length, S.ostop (y.take k) = false := fun k hk => hoy k hk.le
    have hyn : y.length < n := W.len_lt hPy
    have hfuel : n - y.length = (n - y.length - 1) + 1 := by omega
    have hy1' : stop1 y = false := by
      cases h : stop1 y
      · rfl
      · rw [W.st1 y h] at hPy; exact absurd hPy (by simp)
    have hy1 : P1.stop y = false := by simp only [hP1, cmpW]; exact hy1'
    have hsj : S.sj j y < S.a := by
      rcases hstage with ⟨I, hI, _, _, _, _⟩ | ⟨hI, _⟩
      · exact (stage_inter_props S HS hj hoy' (hsy.trans hI)).2.2.2
      · exact stage_indiv_lt S W.stopT hPy
    have hρ1 : tE P1.stop (nzStop P1) y ((n - y.length - 1) + 1) ≤ S.a + εc := by
      rw [← hfuel]; exact (W.ρ1 y hPy).trans (by linarith)
    have hy2 : P2.stop y = false ∧
        tE P2.stop (nzStop P2) y ((n - y.length - 1) + 1) ≤ S.a + εc := by
      rcases hstage with ⟨I, hI, hPc, hjI, _, _⟩ | ⟨hI, _⟩
      · have hsI := (stage_inter_props S HS hj hoy' (hsy.trans hI)).2.2.1
        simp only [hP2, hI, refC]
        refine ⟨?_, ?_⟩
        · cases h : stop2 I y
          · rfl
          · rcases W.st2 I y h with h' | h'
            · rw [hPy] at h'; exact absurd h' (by simp)
            · linarith
        · rw [← hfuel]; exact (W.ρ2 I hPc hjI y hPy).trans (by linarith)
      · simp only [hP2, hI, refC]
        refine ⟨hy1', ?_⟩
        rw [tE_congr _ (g' := fun _ => (0 : ℝ)) (fun x _ _ => nzStop_trivial P stop1 _), tE_const]
        exact haε
    have := wPart_hit hd hw W.FC W.H1 H2 h21 W.β0 W.tr1 W.tr2 htr hb hβ4 hy1 hy2.1
      (n - y.length - 1) hρ1 hy2.2 v
    exact this
  -- the cut mass vanishes (the comparisons stop at the cutoff, and depth `n` is dead)
  have hcut : tE (fun y => stW y || false) (cutInd stW) q m = 0 := by
    rw [tE_congr _ (g' := fun _ => (0 : ℝ)) (fun x hx ht => ?_), tE_const]
    have hwe : stW (q ++ x) = true := by
      rcases ht with ht | ht
      · have hlen : (q ++ x).length = n := by simp; omega
        have := W.stopO _ (W.depth _ hlen)
        have h2 : stp (q ++ x) = true := by simp [hstp, StageData.chgS, this]
        exact winEnd_of_stp h2
      · simpa using ht
    simp [cutInd, hwe]
  -- the window bound
  have hPJ : P2.J = P.J := by simp only [hP2]; cases st <;> rfl
  have hJ2 : TrialSub Λ P2.J γJ := hPJ ▸ W.trJ
  have hwin := window_car hd hw W.FC W.H1 H2 h21 W.β0 W.tr1 W.tr2 htr W.trJ hJ2 W.AO1 hAO2
    W.γ0 W.γge m (W.small.mono (Nat.sub_le _ _)) hb W.βr stW (fun _ => false) hst1 hst2 hKc
    hcrude u q
  rw [hcut, mul_zero, zero_mul, add_zero] at hwin
  -- the nonzero-stop probabilities at the window start
  have hρq1 : tE P1.stop (nzStop P1) q m ≤ S.a + εc := by
    have hsj : S.sj j q < S.a := by
      rcases hstage with ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ <;> exact h
    exact (W.ρ1 q hsf).trans (by linarith)
  have hρq2 : tE P2.stop (nzStop P2) q m ≤ S.a + εc := by
    rcases hstage with ⟨I, hI, hPc, hjI, hsI, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI, refC]
      exact (W.ρ2 I hPc hjI q hsf).trans (by linarith)
    · simp only [hP2, hI, refC]
      rw [tE_congr _ (g' := fun _ => (0 : ℝ)) (fun x _ _ => nzStop_trivial P stop1 _), tE_const]
      exact haε
  -- the window sum equals the stage sum
  have hcongr : tS stp (fun y => wPart Λ P (S.refOf j (S.stage j y)) u y) q m =
      tS stW (wPart Λ P1 P2.Y1 u) q m := by
    rw [tS_congr_reach stp stW _ m q (fun x _ hp => (winEnd_eq_of_pre hp))]
    refine tS_congr _ fun x _ hx => ?_
    have hx' : stp (q ++ x) = false := by
      by_contra hc
      have hst' : stp (q ++ x) = true := by simpa using hc
      exact absurd (hx.symm.trans (winEnd_of_stp (q := q) hst')) (by simp)
    have hsq : S.stage j (q ++ x) = st := by
      simp only [hstp, StageData.chgS, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        not_not] at hx'
      exact hx'.2
    rw [hsq, ← hY]
    rfl
  calc tS stp (fun y => wPart Λ P (S.refOf j (S.stage j y)) u y) q m
      = tS stW (wPart Λ P1 P2.Y1 u) q m := hcongr
    _ ≤ CWin d (rB d) (MB d) Cp β * (tE P1.stop (nzStop P1) q m +
          tE P2.stop (nzStop P2) q m) * nsq w u := hwin
    _ ≤ CWin d (rB d) (MB d) Cp β * (2 * (S.a + εc)) * nsq w u := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCW) hu

end win

/-- **S8.23** (repaired hypotheses): (eq:car) for the second factor of one target, from every
subtree root. Same conclusion as L8's `car_stage`. -/
theorem car_stageC (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (S : StageData d ι κ)
    {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ} (HS : StageHyp S n ε0 CL Pc J)
    (hε0 : 0 ≤ ε0) {j : κ} (hj : j ∈ J) {P : CmpData d ι} {stop1 : Word d → Bool}
    {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εw : ℝ}
    (W : WinHypC hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εw) (x : Word d)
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
      (fun y hy hyn => win_stageC hw Λ S hd HS hj W y hy hyn u) x hreach hx
    refine h.trans (le_of_eq ?_)
    ring
  · push_neg at hreach
    obtain ⟨k, hk, hks⟩ := hreach
    have hks' : P.stop (x.take k) = true := by simpa using hks
    have hstop : P.stop x = true := by
      have := stop_of_prefix W.her (x.drop k) (x.take k) hks'
      rwa [List.take_append_drop] at this
    rw [tS_of_stop _ hstop]
    have : 0 ≤ CWin d (rB d) (MB d) Cp β * (2 * (S.a + εw)) * (1 + S.a / (S.a - ε0)) := by
      positivity
    positivity

end CriticalCounting.Walks.Prop31.Concrete8
