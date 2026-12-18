import CriticalCounting.Walks.Prop31.Sec8.TransWin
import CriticalCounting.Walks.Prop31.Sec8.TransHoloB
import CriticalCounting.Walks.Prop31.Sec8.StageCount

/-!
# Sec8/FinalWin: (eq:car) of the second factor over the stages (B3 S8.23, summation)

Lane L8, integration. Paper (§8, "Choosing the common reference", tex 686–687):

> From any pre-crossing row compare the two actual tuples and the reference until first reaching
> `N_I`, or until failure or a fresh auxiliary cutoff. … In an individual stage compare just until
> reaching `z_j` with its fixed restrictions. Apply (eq:transverse) to `π b` via the intermediate
> diagonal tuple, continuing the comparison beyond a stage change if necessary but counting only that
> stage's costs. For (eq:offset) this gives squared sum at most `C(a + e^{-10L⁴})‖u‖²` per stage for
> each sign. A fixed target follows one interval at a time. From any subtree its expected number of
> stages is at most `2 + (1-Θ_0)^{-1}`. Summing conditionally at stage starts proves (eq:car) for
> these differences and likewise for the original input errors by (eq:trial).

## Model of the comparisons (per target `j`, comparison `P = P j`)
* the **target pair** `cmpW P stop1 = (Y^{D^{(j)}}, Y^{D^{(j)+}})` with the stopping rule `stop1`
  (`D^{(j)}`-row, `z_j`-row, death, or the *second* cutoff);
* the **reference pair** of a stage, `refC … st`: on an interval stage on `I`,
  `(Y^{D_0 ∪ E_{<min I}}, Y^{D^{(j)}})` stopped by `stop2 I` (`N_I`-row, `D^{ref}`-row, death, second
  cutoff); on the individual stage the trivial pair `(Y^{D^{(j)}}, Y^{D^{(j)}})`.
The comparisons run beyond stage changes (they do not stop at crossings or at `s_j ≥ a`), as in the
paper. Deviation: the per-window *fresh* cutoff is replaced by one fixed second cutoff (`b > 6S`
along the path, admissible by (H-range)); from any row before the outer cutoff reaching it requires
a fresh descent with `b > 3S`, so its conditional mass is `≤ e^{-10L⁴}` (I-51(b)) — this is the
`ε_c` in the hypotheses `ρ1`, `ρ2`.

## Hypotheses (`WinHyp`, one target)
Cross-lane: `LiftFC Λ`; `CmpHyp` of the target pair and of the interval reference pairs (Gibbs
recursion (1.1) up to their stops); `TrialSub` (both systems of `P`, the mask, the interval
references); `PertHyp` of the chord rows of the target pair, of the interval reference pairs, and
of the trivial pair (analytic observation); Lemma 7.1 smallness `T71Small n` for the chord rows;
`β ≤ r_B/8`.
Graph-level: `ostop ⊆ P.stop`, `s_j ≥ a ⟹ P.stop`; every word of length `n` is `ostop` (`n` exceeds the
tree depth); `stop1 ⊆ P.stop` (fixed failure, `z_j` with `s_j = 1`, death, cutoff); `stop2 I ⊆ P.stop ∪
{s(I) ≥ a}` (`D^{ref} ⊆ D^{(j)}`, `N_I` with `s(I) = 1`); and **S8.13(a,b) + I-51(b) for the pairs**
(`ρ1`, `ρ2`): from every row before the outer cutoff, the nonzero-stop probability of the target pair
is `≤ s_j + ε_c`, of the reference pair on `I` is `≤ s(I) + ε_c`.

## Statements
* `win_stage` (**S8.23 per stage window**): from every reachable row `q`, the offset part summed over
  the rows of the current stage of `j` is `≤ C_win · 2(a + ε_c) ‖u‖²` (via `window_car`; the crude
  bound after the cut is `wPart_hit` and the cut mass is `0` since the comparisons already stop at the
  cutoff);
* **`car_stage`** (**S8.23**): `E_x Σ_{rows} D^{(2)}(u)² ≤ 2(3d+1)(2γ_J² + 4d²β² + W)‖u‖²` from every
  subtree root, `W = C_win · 2(a+ε_c) · (1 + a/(a-ε₀))` (summed with `stage_sum_cost`, S8.22(d); then
  `sec_car`), for `D^{(2)} = secD` with the stage reference; this is `hCar2` of `lemma81_split`.
  Requires the comparison stop of `j` to be hereditary (`stopped at or before`), so that subtree roots
  below a stop carry no rows.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Set Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport FC

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

/-- The pair of `P` with another stopping rule. -/
def cmpW (P : CmpData d ι) (st : Word d → Bool) : CmpData d ι := ⟨P.Y1, P.Y2, P.J, st⟩

/-- The reference pair of a stage. -/
def refC (S : StageData d ι κ) (P : CmpData d ι) (stop1 : Word d → Bool)
    (stop2 : Finset κ → Word d → Bool) : Stg κ → CmpData d ι
  | .inter I => ⟨S.YI I, P.Y1, P.J, stop2 I⟩
  | .indiv => ⟨P.Y1, P.Y1, P.J, stop1⟩

/-! ### Generic lemmas -/

/-- The window-end proposition. -/
def winEndP (q : Word d) (stp : Word d → Bool) (y : Word d) : Prop :=
  (¬ ∃ x, y = q ++ x) ∨ ∃ x, y = q ++ x ∧ ∃ k ≤ x.length, stp (q ++ x.take k) = true

/-- The hereditary closure of `stp` below `q` (true off the subtree of `q`). -/
def winEnd (q : Word d) (stp : Word d → Bool) (y : Word d) : Bool :=
  @decide (winEndP q stp y) (Classical.propDecidable _)

lemma winEnd_true_iff {q : Word d} {stp : Word d → Bool} {y : Word d} :
    winEnd q stp y = true ↔ winEndP q stp y :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

lemma winEnd_false_iff {q : Word d} {stp : Word d → Bool} {y : Word d} :
    winEnd q stp y = false ↔ ¬ winEndP q stp y :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

lemma winEnd_of_stp {q : Word d} {stp : Word d → Bool} {y : Word d} (h : stp y = true) :
    winEnd q stp y = true := by
  rw [winEnd_true_iff]
  unfold winEndP
  by_cases hd : ∃ x, y = q ++ x
  · right; obtain ⟨x, rfl⟩ := hd; exact ⟨x, rfl, x.length, le_rfl, by simpa using h⟩
  · left; exact hd

lemma winEnd_false {q : Word d} {stp : Word d → Bool} {y : Word d}
    (h : winEnd q stp y = false) :
    ∃ x, y = q ++ x ∧ ∀ k ≤ x.length, stp (q ++ x.take k) = false := by
  rw [winEnd_false_iff] at h
  unfold winEndP at h
  rw [not_or, not_not] at h
  obtain ⟨⟨x, hx⟩, h2⟩ := h
  refine ⟨x, hx, fun k hk => ?_⟩
  by_contra hc
  exact h2 ⟨x, hx, k, hk, by simpa using hc⟩

lemma winEnd_eq_of_pre {q : Word d} {stp : Word d → Bool} {x : List (Fin d)}
    (hpre : ∀ k < x.length, stp (q ++ x.take k) = false) :
    winEnd q stp (q ++ x) = stp (q ++ x) := by
  cases hs : stp (q ++ x)
  · rw [winEnd_false_iff]
    unfold winEndP
    rw [not_or, not_not]
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro ⟨x', hx', k, hk, hk'⟩
    have e : x = x' := List.append_cancel_left hx'
    subst e
    rcases lt_or_eq_of_le hk with hk | hk
    · rw [hpre k hk] at hk'; exact absurd hk' (by simp)
    · rw [hk, List.take_length, hs] at hk'; exact absurd hk' (by simp)
  · exact winEnd_of_stp hs

/-- `tS` only sees the stopping rule at reachable rows. -/
lemma tS_congr_reach (stop stop' : Word d → Bool) (f : Word d → ℝ) :
    ∀ (m : ℕ) (v : Word d), (∀ x : Word d, x.length < m →
      (∀ k < x.length, stop (v ++ x.take k) = false) → stop' (v ++ x) = stop (v ++ x)) →
    tS stop f v m = tS stop' f v m := by
  intro m
  induction m with
  | zero => intro v _; simp
  | succ m ih =>
    intro v h
    have h0 := h [] (by simp) (by simp)
    simp only [List.append_nil] at h0
    rw [tS_succ, tS_succ, h0]
    split_ifs with hs
    · rfl
    · have hsf : stop v = false := by simpa using hs
      congr 2
      refine sum_congr rfl fun i _ => ih (v ++ [i]) fun x hx hp => ?_
      have := h ([i] ++ x) (by simp; omega) (by
        intro k hk
        cases k with
        | zero => simpa using hsf
        | succ k =>
          have := hp k (by simp at hk; omega)
          simpa [List.take_succ_cons] using this)
      simpa using this

/-- A hereditary stop is stopped below every stopped prefix. -/
lemma stop_of_prefix {stop : Word d → Bool} (hher : ∀ y i, stop y = true → stop (y ++ [i]) = true) :
    ∀ (x : List (Fin d)) (y : Word d), stop y = true → stop (y ++ x) = true
  | [], y, h => by simpa using h
  | i :: x, y, h => by
    have := stop_of_prefix hher x (y ++ [i]) (hher y i h)
    simpa using this

/-! ### The window hypotheses -/

/-- Hypotheses for the stage windows of one target `j` with comparison `P`. -/
structure WinHyp (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (S : StageData d ι κ)
    (Pc : Finset κ → Prop) (P : CmpData d ι) (j : κ) (n : ℕ) (stop1 : Word d → Bool)
    (stop2 : Finset κ → Word d → Bool) (β γJ Cp γ εc : ℝ) : Prop where
  FC : LiftFC Λ
  H1 : CmpHyp (cmpW P stop1)
  H2 : ∀ I, Pc I → CmpHyp (refC S P stop1 stop2 (.inter I))
  hYj : S.Yj j = P.Y1
  β0 : 0 ≤ β
  βr : β ≤ rB d / 8
  tr1 : TrialSub Λ P.Y1 β
  tr2 : TrialSub Λ P.Y2 β
  trJ : TrialSub Λ P.J γJ
  trI : ∀ I, Pc I → TrialSub Λ (S.YI I) β
  AO1 : ∀ s p, stop1 p = false → PertHyp w Cp γ (chordR hw Λ s (cmpW P stop1) p)
  AO2 : ∀ I, Pc I → ∀ s p, stop2 I p = false →
    PertHyp w Cp γ (chordR hw Λ s (refC S P stop1 stop2 (.inter I)) p)
  AOi : ∀ s p, stop1 p = false → PertHyp w Cp γ (chordR hw Λ s (refC S P stop1 stop2 .indiv) p)
  γ0 : 0 ≤ γ
  γge : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2
  small : T71Small n (max (CCh d) Cp) (cCh d) γ
  stopO : ∀ y, S.ostop y = true → P.stop y = true
  stopT : ∀ y, S.a ≤ S.sj j y → P.stop y = true
  depth : ∀ y : Word d, y.length = n → S.ostop y = true
  st1 : ∀ y, stop1 y = true → P.stop y = true
  st2 : ∀ I y, stop2 I y = true → P.stop y = true ∨ S.a ≤ S.sI I y
  εc0 : 0 ≤ εc
  ρ1 : ∀ y : Word d, (∀ k ≤ y.length, S.ostop (y.take k) = false) → ∀ k,
    tE stop1 (nzStop (cmpW P stop1)) y k ≤ S.sj j y + εc
  ρ2 : ∀ I, Pc I → ∀ y : Word d, (∀ k ≤ y.length, S.ostop (y.take k) = false) → ∀ k,
    tE (stop2 I) (nzStop (refC S P stop1 stop2 (.inter I))) y k ≤ S.sI I y + εc

lemma CWin_nonneg (hd : 2 ≤ d) (r M Cp β : ℝ) : 0 ≤ CWin d r M Cp β := by
  unfold CWin
  have := CTr_nonneg d r (4 * M)
  have : 0 ≤ CprCh d Cp := by
    unfold CprCh
    have := cCh_pos hd; have := (one_le_CCh hd).trans (le_max_left (CCh d) Cp)
    positivity
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  positivity

lemma nzStop_trivial (P : CmpData d ι) (st : Word d → Bool) (y : Word d) :
    nzStop (⟨P.Y1, P.Y1, P.J, st⟩ : CmpData d ι) y = 0 := by
  simp [nzStop]

/-! ### One stage window -/

section win

variable (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (S : StageData d ι κ)
include hd

/-- A row inside the window of `q` (all rows from `q` before the window end) is reachable, not
stopped, and in the stage of `q`. -/
lemma win_row {n : ℕ} {Pc : Finset κ → Prop} {P : CmpData d ι} {j : κ} {stop1 : Word d → Bool}
    {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εc : ℝ}
    (W : WinHyp hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εc) {q : Word d}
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

/-- **S8.23, one stage window**: from every reachable row `q`, the offset part summed over the rows
of the current stage of `j` is at most `C_win · 2(a + ε_c) ‖u‖²`. -/
theorem win_stage {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (HS : StageHyp S n ε0 CL Pc J) {j : κ} (hj : j ∈ J) {P : CmpData d ι}
    {stop1 : Word d → Bool} {stop2 : Finset κ → Word d → Bool} {β γJ Cp γ εc : ℝ}
    (W : WinHyp hw Λ S Pc P j n stop1 stop2 β γJ Cp γ εc) (q : Word d)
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
  have hstage : (∃ I, st = .inter I ∧ Pc I ∧ S.sI I q < S.a ∧ S.sj j q < S.a) ∨
      (st = .indiv ∧ S.sj j q < S.a) := by
    cases hc : S.stage j q with
    | inter I =>
      obtain ⟨_, hPc, h1, h2⟩ := stage_inter_props S HS hj hqo hc
      exact Or.inl ⟨I, hst.trans hc, hPc, h1, h2⟩
    | indiv => exact Or.inr ⟨hst.trans hc, stage_indiv_lt S W.stopT hsf⟩
  have h21 : P2.Y2 = P1.Y1 := by
    simp only [hP2, hP1]; cases st <;> rfl
  have hY : P2.Y1 = S.refOf j st := by
    simp only [hP2]; cases st with
    | inter I => rfl
    | indiv => simp [refC, StageData.refOf, W.hYj]
  have H2 : CmpHyp P2 := by
    rcases hstage with ⟨I, hI, hPc, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI]; exact W.H2 I hPc
    · simp only [hP2, hI]
      exact { rec1 := W.H1.rec1, rec2 := W.H1.rec1, J01 := W.H1.J01, box1 := W.H1.box1,
              box2 := W.H1.box1 }
  have htr : TrialSub Λ P2.Y1 β := by
    rcases hstage with ⟨I, hI, hPc, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI]; exact W.trI I hPc
    · simp only [hP2, hI]; exact W.tr1
  have hAO2 : ∀ s p, P2.stop p = false → PertHyp w Cp γ (chordR hw Λ s P2 p) := by
    rcases hstage with ⟨I, hI, hPc, _, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI]; exact W.AO2 I hPc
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
    obtain ⟨hPy, hsy, hoy⟩ := win_row hd hw Λ S W hq hwf
    have hoy' : ∀ k < y.length, S.ostop (y.take k) = false := fun k hk => hoy k hk.le
    rcases hstage with ⟨I, hI, hPc, _, _⟩ | ⟨hI, _⟩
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
    obtain ⟨hPy, hsy, hoy⟩ := win_row hd hw Λ S W hq hy
    have hoy' : ∀ k < y.length, S.ostop (y.take k) = false := fun k hk => hoy k hk.le
    have hy1' : stop1 y = false := by
      cases h : stop1 y
      · rfl
      · rw [W.st1 y h] at hPy; exact absurd hPy (by simp)
    have hy1 : P1.stop y = false := by simp only [hP1, cmpW]; exact hy1'
    have hsj : S.sj j y < S.a := by
      rcases hstage with ⟨I, hI, _, _, _⟩ | ⟨hI, _⟩
      · exact (stage_inter_props S HS hj hoy' (hsy.trans hI)).2.2.2
      · exact stage_indiv_lt S W.stopT hPy
    have hρ1 : tE P1.stop (nzStop P1) y (0 + 1) ≤ S.a + εc :=
      (W.ρ1 y hoy 1).trans (by linarith)
    have hy2 : P2.stop y = false ∧ tE P2.stop (nzStop P2) y (0 + 1) ≤ S.a + εc := by
      rcases hstage with ⟨I, hI, hPc, _, _⟩ | ⟨hI, _⟩
      · have hsI := (stage_inter_props S HS hj hoy' (hsy.trans hI)).2.2.1
        simp only [hP2, hI, refC]
        refine ⟨?_, (W.ρ2 I hPc y hoy 1).trans (by linarith)⟩
        cases h : stop2 I y
        · rfl
        · rcases W.st2 I y h with h' | h'
          · rw [hPy] at h'; exact absurd h' (by simp)
          · linarith
      · simp only [hP2, hI, refC]
        refine ⟨hy1', ?_⟩
        rw [tE_congr _ (g' := fun _ => (0 : ℝ)) (fun x _ _ => nzStop_trivial P stop1 _), tE_const]
        exact haε
    have := wPart_hit hd hw W.FC W.H1 H2 h21 W.β0 W.tr1 W.tr2 htr hb hβ4 hy1 hy2.1 0 hρ1
      hy2.2 v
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
  have hqo' : ∀ k ≤ q.length, S.ostop (q.take k) = false := fun k hk => by
    rcases lt_or_eq_of_le hk with hk | hk
    · exact hqo k hk
    · rw [hk, List.take_length]
      cases ho : S.ostop q
      · rfl
      · rw [W.stopO _ ho] at hsf; exact absurd hsf (by simp)
  have hρq1 : tE P1.stop (nzStop P1) q m ≤ S.a + εc := by
    have hsj : S.sj j q < S.a := by
      rcases hstage with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> exact h
    exact (W.ρ1 q hqo' m).trans (by linarith)
  have hρq2 : tE P2.stop (nzStop P2) q m ≤ S.a + εc := by
    rcases hstage with ⟨I, hI, hPc, hsI, _⟩ | ⟨hI, _⟩
    · simp only [hP2, hI, refC]
      exact (W.ρ2 I hPc q hqo' m).trans (by linarith)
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

end CriticalCounting.Walks.Prop31.Sec8
