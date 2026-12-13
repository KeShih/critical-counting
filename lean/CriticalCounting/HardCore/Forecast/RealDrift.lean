import CriticalCounting.HardCore.Forecast.RealDefect

/-!
# Uncalibrated physical drift, including the mask transition
The signed child values at a parent of sign + are minus its children’s
unsigned differences. The same inequality holds after changing both signs.
The defect here pays two copies of mismatch: the extra four pays q² even
at an unequal gate. No zero denominators arise at coherent rows.

Integration notes (review). Scope: real, unlifted, scalar, identity chart; one pair of child profiles x, y in [0,2]^d with Boolean parent gates l, r. qMove = gated r y − gated l x. damp = b̄ (the mean of `secant`) when l = r = true, otherwise 0. bill = defect + mismatch = Eδ² − q² + 8·1[l≠r] (`bill_unfold`); the total mismatch charge 8 is the one Motion uses. Proved for every gate pair: `actual_drift` (q + damp·Eδ)² ≤ 2·centDen·(1−damp)·bill, via Cov(b,δ)² ≤ Var b·E(δ−c)² with Var b ≤ 2(1−b̄) (`cov_paid`, no division by the loss); `damp_mem`; `bill_nonneg`; `actual_centered` E(δ+q)² ≤ centDen·bill; `actual_offsets` (H_x²+H_y²)q² ≤ max(6G,8)·bill. With z = ±q at the parent and ∓δ_i at the children, these are the nonneg, damp and drift fields of `RawRowTrial.Motion.Local` with K = 2·centDen, C = damp, D = bill. The loss field Eδ² − q² ≤ bill is immediate from `bill_unfold` but is not stated. They are also the scalar forms of the last two lines of (T1) and of its drift line (App. D.2), at the multipliers K_i = b_i, A_i = 0, D ≡ 0, w = 1, with the mask source r_v² = 1[l≠r] paid by a constant. Closes: the drift half of the RealDefect → Motion.Local bridge recorded open in RealDefect, Motion and README row 'D.2/D.3 scalar defect and motion'. Still open: the state construction and the instance `Motion.Local` (Recorder.lean supplies Tape, `active_value` and `stopped_next`, but no instance is written); the first (±Δ) line of (T1); (T2); (T3) (V(F), J(F), interval concatenation); perturbations, calibrated or F_J charts, lifts, (A1)–(A4e), (H1)–(H2). Caveat: bill telescopes exactly (Σ bill = E z_n² − z_0² + 8·raw mismatch), so composing with `squared_motion` is informative only on intervals with small growth of the square. The module text 'scalar operator' and 'changing both signs' refers to no Lean statement: nothing here is an operator, and no sign or state appears. README row 'D: … (T1)–(T3) …' remains open. Review finding (major): The recorded open item 'bridge RealDefect → Motion.Local (drift with K = 2·centDen, and the physical state construction)' is only partly closed. RealDrift.actual_drift closes the drift half, and Recorder supplies every per-state ingredient (Tape, active_value, active_next, stopped_next, tuple_box). No declaration defines z, C, D on Tape P or proves `Motion.Local (advance P T w) z C D (2*centDen d)`, and none applies squared_motion. Calling the bridge closed would overclaim.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-real-drift (sha256 c3f568c5...); rechecked here.
-/

noncomputable section
open Finset Real

namespace CriticalCounting.AngularLoss.RealPair
open Chord

variable {d : ℕ}

lemma variance_eq (hd : 2 ≤ d) (b : Profile d) :
    ms (fun i => b i - slotAvg b) = ms b - slotAvg b ^ 2 := by
  let a := slotAvg b
  have h : (fun i => (b i - a)^2) =
      fun i => b i ^ 2 - 2 * a * b i + a^2 := by
    funext i; ring
  change slotAvg (fun i => (b i - a)^2) = _
  rw [h, slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_const hd]
  unfold ms a
  ring

private lemma cov_identity (hd : 2 ≤ d) (b z : Profile d) (c : ℝ) :
    slotAvg (fun i => (b i - slotAvg b) * (z i - c)) =
      slotAvg (fun i => b i * z i) - slotAvg b * slotAvg z := by
  have h : (fun i => (b i - slotAvg b) * (z i - c)) =
      fun i => b i * z i - slotAvg b * z i - c * b i + c * slotAvg b := by
    funext i; ring
  rw [h, slotAvg_add, slotAvg_sub, slotAvg_sub, slotAvg_mul, slotAvg_mul,
    slotAvg_const hd]
  ring

theorem secantMean_mem (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y) :
    slotAvg (secant x y) ∈ Set.Icc (0:ℝ) 1 := by
  have hv := ms_nonneg (fun i => secant x y i - slotAvg (secant x y))
  rw [variance_eq hd] at hv
  refine ⟨div_nonneg (sum_nonneg fun i _ => secant_nonneg hd hx hy i)
    (Nat.cast_nonneg _), ?_⟩
  nlinarith only [hv, secant_unit hd hx hy, sq_nonneg (slotAvg (secant x y) - 1)]

/-- Covariance is the drift. Use Var b ≤ 2(1−mean b), avoiding division
by that loss or by the angular displacement. -/
theorem cov_paid (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    (core x y - slotAvg (secant x y) * slotAvg (diff x y))^2 ≤
      (2 * centDen d) * (1 - slotAvg (secant x y)) * defect x y l r := by
  let b := secant x y
  let z := diff x y
  let c := core x y
  have h := slotAvg_cs (fun i => b i - slotAvg b) (fun i => z i - c)
  rw [cov_identity hd] at h
  have hv : ms (fun i => b i - slotAvg b) ≤ 2 * (1 - slotAvg b) := by
    rw [variance_eq hd]
    have hb : ms b ≤ 1 := secant_unit hd hx hy
    linarith only [hb, sq_nonneg (slotAvg b - 1)]
  have h0 : 0 ≤ 2 * (1 - slotAvg b) := (ms_nonneg _).trans hv
  refine h.trans ?_
  calc
    _ ≤ 2 * (1 - slotAvg b) * (centDen d * defect x y l r) :=
      mul_le_mul hv (centered_paid hd hx hy l r) (ms_nonneg _) h0
    _ = _ := by unfold b; ring

def qMove (x y : Profile d) (l r : Bool) : ℝ := gated r y - gated l x

def damp (x y : Profile d) (l r : Bool) : ℝ :=
  if l = true ∧ r = true then slotAvg (secant x y) else 0

def bill (x y : Profile d) (l r : Bool) : ℝ := defect x y l r + mismatch l r

theorem bill_unfold (x y : Profile d) (l r : Bool) :
    bill x y l r = ms (diff x y) - qMove x y l r ^ 2 + if l = r then 0 else 8 := by
  unfold bill defect mismatch qMove
  split_ifs <;> ring

lemma bill_ge (x y : Profile d) (l r : Bool) :
    defect x y l r ≤ bill x y l r := by
  unfold bill mismatch
  exact le_add_of_nonneg_right (by split <;> norm_num)

lemma bill_nonneg (hd : 2 ≤ d) (x y : Profile d) (l r : Bool) :
    0 ≤ bill x y l r := (defect_nonneg hd x y l r).trans (bill_ge x y l r)

theorem damp_mem (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) : damp x y l r ∈ Set.Icc (0:ℝ) 1 := by
  unfold damp
  split
  · exact secantMean_mem hd hx hy
  · exact ⟨le_rfl, zero_le_one⟩

lemma centDen_ge (hd : 2 ≤ d) : 2 ≤ centDen d :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (gapDen_pos hd).le)

private lemma off_budget (hd : 2 ≤ d) (x y : Profile d) {l r : Bool}
    (h : ¬(l = true ∧ r = true)) :
    ms (diff x y) + qMove x y l r ^ 2 ≤ bill x y l r := by
  have hg (b : Bool) (t : Profile d) : gated b t ∈ Set.Icc (0:ℝ) 2 := by
    cases b
    · norm_num [gated]
    · exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩
  by_cases e : l = r
  · subst r
    cases l
    · simp [bill_unfold, qMove, gated]
    · exact (h ⟨rfl, rfl⟩).elim
  rw [bill_unfold, if_neg e]
  have hu : |qMove x y l r| ≤ 2 := abs_le.mpr (by
    obtain ⟨h₀, h₁⟩ := hg l x
    obtain ⟨h₂, h₃⟩ := hg r y
    unfold qMove
    constructor <;> linarith)
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hu'
  linarith only [hu']

theorem actual_drift (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    (qMove x y l r + damp x y l r * slotAvg (diff x y)) ^ 2 ≤
      (2 * centDen d) * (1 - damp x y l r) * bill x y l r := by
  have hk := centDen_ge hd
  by_cases h : l = true ∧ r = true
  · obtain ⟨rfl,rfl⟩ := h
    have hq : qMove x y true true = -core x y := core_eq hd x y
    have he : bill x y true true = defect x y true true := by simp [bill, mismatch]
    rw [hq, he, show damp x y true true = slotAvg (secant x y) by simp [damp]]
    convert cov_paid hd hx hy true true using 1
    ring
  · have ho := off_budget hd x y h
    rw [show damp x y l r = 0 by simp [damp,h], zero_mul, add_zero, sub_zero, mul_one]
    exact (le_add_of_nonneg_left (ms_nonneg _)).trans
      (ho.trans (le_mul_of_one_le_left (bill_nonneg hd x y l r) (by linarith only [hk])))

theorem actual_centered (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    ms (fun i => diff x y i + qMove x y l r) ≤ centDen d * bill x y l r := by
  by_cases h : l = true ∧ r = true
  · obtain ⟨rfl,rfl⟩ := h
    have hq : qMove x y true true = -core x y := core_eq hd x y
    simp only [hq, ← sub_eq_add_neg]
    exact (centered_paid hd hx hy true true).trans
      (mul_le_mul_of_nonneg_left (bill_ge _ _ _ _) (by linarith only [centDen_ge hd]))
  · have ho := off_budget hd x y h
    let q := qMove x y l r
    calc
      _ ≤ slotAvg (fun i => 2 * (diff x y i ^ 2 + q^2)) := by
        unfold ms
        apply slotAvg_mono
        intro i
        change (diff x y i + q)^2 ≤ _
        nlinarith only [sq_nonneg (diff x y i - q)]
      _ = 2 * (ms (diff x y) + q^2) := by
        rw [slotAvg_mul, slotAvg_add, slotAvg_const hd]
        rfl
      _ ≤ _ := mul_le_mul (centDen_ge hd) ho (add_nonneg (ms_nonneg _) (sq_nonneg q))
        (by linarith only [centDen_ge hd])

/-- The actual gated q times either child offset can be charged even
when the parent availabilities differ. -/
theorem actual_offsets (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    (energy x + energy y) * qMove x y l r ^ 2 ≤
      max (6*gapDen d) 8 * bill x y l r := by
  by_cases h : l = true ∧ r = true
  · obtain ⟨rfl,rfl⟩ := h
    have hq : qMove x y true true = -core x y := core_eq hd x y
    rw [hq, neg_sq]
    have hg : 0 ≤ 6 * gapDen d := mul_nonneg (by norm_num) (gapDen_pos hd).le
    refine (mul_le_mul_of_nonneg_left (core_sq hd x y)
      (add_nonneg (energy_nonneg x) (energy_nonneg y))).trans ?_
    refine (offset_paid hd hx hy true true).trans ?_
    exact mul_le_mul (le_max_left _ _) (bill_ge _ _ _ _) (defect_nonneg hd _ _ _ _)
      (hg.trans (le_max_left _ _))
  · have hb : energy x + energy y ≤ 8 := by
      linarith only [energy_box hd hx,energy_box hd hy]
    have hq : qMove x y l r ^ 2 ≤ bill x y l r :=
      (le_add_of_nonneg_left (ms_nonneg _)).trans (off_budget hd x y h)
    exact mul_le_mul (hb.trans (le_max_right _ _)) hq (sq_nonneg _)
      (le_trans (by norm_num : (0:ℝ) ≤ 8) (le_max_right _ _))

end CriticalCounting.AngularLoss.RealPair
