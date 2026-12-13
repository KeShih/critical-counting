import CriticalCounting.HardCore.Forecast.CalibratedChord

/-!
# Scalar D.2: defect of two actual uncalibrated angular charts

Only real numerical rows are considered. A change of the binary
parent gate is explicitly paid; the common dead case needs no charge.
The defect controls the squared deviation of the child increments.

Integration notes (review). Scope. Real, unlifted, scalar: one pair of child angle profiles x, y in [0,2]^d (absent children have angle 0), binary parent gates l, r, identity chart (no Ψ-calibration). `secant` is the D.2 chord slope b_i = ∫_0^1 a_i((1−t)x+ty) dt with a_i = −d∂_iF (paper App. D.2, 'Splitting an angular chord', line ~995). `core` c = E_i b_i(y_i−x_i) = F(x)−F(y) (`core_eq`, from `signed_transport` with ψ = id). Proved: a_i, b_i ≥ 0 on the box (`physical_nonneg`, `secant_nonneg`). E b² ≤ 1 − B²/(6 gapDen d) with B² = H_x²+H_y² (`secant_gap`). E(b−1)² ≤ 4d²B² (`secant_deviation`; mean-square, not the paper's max form; 1−b̄ ≤ CB² is not stated). For D = E(y−x)² − (gated r y − gated l x)² + 4·1[l≠r] (`defect`): D ≥ E(y−x)² − c² ≥ 0 for all gate pairs, B²·E(y−x)² ≤ 6 gapDen·D (`offset_paid`), E(y_i−x_i−c)² ≤ centDen·D (`centered_paid`). This is the real scalar first line of backward (T1) for the actual chord. The paper's e² = E(δ−m)²+B²m² form follows in one line but is not stated. A gate mismatch is paid with the real bound |q| ≤ 2, a scalar stand-in for the source term r0/B0 of (A4); a lifted version would need (A1). `integrated_energy` and `secant_gap` re-derive the δ = 0 cases of `arc_energy_lower` and `live_control`, which require δ > 0. Not proved: the (A2) factorization, (A3b/c), lifts, D(w) terms, the rest of (T1), (T2)–(T3), (A4)/(A4e), and the bridge to `RawRowTrial.Motion.Local`. The drift bound there with K = 2·centDen, via Var b ≤ 1−b̄² ≤ 2(1−b̄) and Var δ ≤ E(δ−c)², is argued in the Dot packet but not formalized. The Motion packet uses mismatch charge 8, not 4. README row 'D: … (T1)–(T3) …' remains open. Review finding (major, scope): the bridge RealDefect → Motion.Local (drift with K = 2·centDen via Cov² ≤ (1−b̄²)E(δ−c)², and the physical state construction) is stated only in the helper's prose, so neither module closes a recorded open item; (T1)–(T3) remain open.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-real-defect (sha256 dfb7162c...); rechecked here.
-/

noncomputable section
open Finset Real

namespace CriticalCounting.AngularLoss.RealPair
open Chord Warm

variable {d : ℕ}

abbrev Profile (d : ℕ) := Fin d → ℝ

def ms (f : Profile d) : ℝ := slotAvg fun i => f i ^ 2

lemma ms_nonneg (f : Profile d) : 0 ≤ ms f := slotAvg_sq_nonneg f

def move (x y : Profile d) (t : ℝ) : Profile d := arc (OrderIso.refl ℝ) x y t

def diff (x y : Profile d) : Profile d := fun i => y i - x i

lemma move_apply (x y : Profile d) (t : ℝ) (i : Fin d) :
    move x y t i = x i + t * diff x y i := rfl

lemma move_energy (x y : Profile d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    energy (move x y t) ≤ energy x + energy y := arc_energy_upper _ x y ht

lemma move_box {x y : Profile d} (hx : Box x) (hy : Box y)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Box (move x y t) :=
  fun i => arc_mem (ψ := OrderIso.refl ℝ) (x := x) (y := y) (hx i) (hy i) ht

lemma integrated_energy (x y : Profile d) :
    (energy x + energy y) / 6 ≤ av (fun t => energy (move x y t)) := by
  let f := fun t i => (move x y t i - yStar d)^2
  have hcont : ∀ i, Continuous (fun t => f t i) :=
    fun i => ((arc_cont (OrderIso.refl ℝ) x y i).sub continuous_const).pow 2
  change _ ≤ av (fun t => slotAvg (f t))
  rw [av_slot f hcont, div_le_iff₀ (by norm_num : (0:ℝ) < 6)]
  unfold energy
  rw [← slotAvg_add, mul_comm _ (6:ℝ), ← slotAvg_mul]
  apply slotAvg_mono
  intro i
  have he : (fun t => f t i) = fun t => (x i - yStar d +
      t * ((y i - yStar d) - (x i - yStar d)))^2 := by
    funext t
    unfold f
    rw [move_apply]
    unfold diff
    ring
  rw [he, mul_comm (6:ℝ)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp
    (av_segment (x i - yStar d) (y i - yStar d))

/-- Ungated integral slope at an actual pair of child profiles. -/
def secant (x y : Profile d) : Profile d := fun i => av fun t => slope (move x y t) i

/-- Positive sign on the child change y−x, hence opposite to the
ungated parent change F(y)−F(x). -/
def core (x y : Profile d) : ℝ := slotAvg fun i => secant x y i * diff x y i

lemma slope_cont (x y : Profile d) (i : Fin d) :
    Continuous (fun t => slope (move x y t) i) := by
  simpa [move, calibrated, height] using
    cont_calibrated (by norm_num : (0:ℝ) < 1) (OrderIso.refl ℝ) 0 x y i

theorem core_eq (hd : 2 ≤ d) (x y : Profile d) :
    angF (lamC d) y - angF (lamC d) x = -core x y := by
  have hid : Chart (OrderIso.refl ℝ) 0 1 (yStar d) := by
    intro r
    simpa [height] using hasDerivAt_id' r
  simpa [core, secant, move, diff, coeff, calibrated, height] using
    signed_transport hd (by norm_num : (0:ℝ) < 1) hid x y

lemma physical_nonneg (hd : 2 ≤ d) {x : Profile d} (hx : Box x) (i : Fin d) :
    0 ≤ slope x i := by
  have hp := (tanh_positive (angF_positive hd x)).le
  have hi : 0 ≤ tanh (x i) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (hx i).1) (cosh_pos _).le
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hi

lemma secant_nonneg (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y) (i : Fin d) :
    0 ≤ secant x y i := by
  have h := av_mono (continuous_const (y := (0:ℝ))) (slope_cont x y i)
    (fun _ ht => physical_nonneg hd (move_box hx hy ht) i)
  rw [av_const] at h
  exact h

theorem secant_gap (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y) :
    ms (secant x y) ≤ 1 - (energy x + energy y) / (6 * gapDen d) := by
  let f := fun t i => slope (move x y t) i ^ 2
  have hc : ∀ i, Continuous (fun t => f t i) := fun i => (slope_cont x y i).pow 2
  have hE : Continuous (fun t => energy (move x y t)) := cont_energy _ x y
  have hj : ms (secant x y) ≤ slotAvg (fun i => av (fun t => f t i)) :=
    slotAvg_mono fun i => av_square (slope_cont x y i)
  rw [← av_slot f hc] at hj
  have hh := av_mono (slot_cont f hc)
    ((continuous_const (y := (1:ℝ))).sub (hE.div_const (gapDen d)))
    (fun _ ht => slope_gap hd _ (move_box hx hy ht))
  change av (fun t => slotAvg (f t)) ≤
    av (fun t => 1 - energy (move x y t) / gapDen d) at hh
  rw [av_sub continuous_const (hE.div_const (gapDen d)), av_const, av_div] at hh
  refine (hj.trans hh).trans (sub_le_sub_left ?_ _)
  rw [← div_div]
  exact div_le_div_of_nonneg_right (integrated_energy x y) (gapDen_pos hd).le

theorem secant_deviation (hd : 2 ≤ d) (x y : Profile d) :
    ms (fun i => secant x y i - 1) ≤ 4 * (d:ℝ)^2 * (energy x + energy y) := by
  let f := fun t i => (slope (move x y t) i - 1)^2
  have hc : ∀ i, Continuous (fun t => f t i) :=
    fun i => ((slope_cont x y i).sub continuous_const).pow 2
  have hj : ms (fun i => secant x y i - 1) ≤ slotAvg (fun i => av (fun t => f t i)) := by
    apply slotAvg_mono
    intro i
    have hh := av_square ((slope_cont x y i).sub (continuous_const (y := (1:ℝ))))
    change av (fun t => slope (move x y t) i - 1) ^ 2 ≤
      av (fun t => (slope (move x y t) i - 1)^2) at hh
    rw [av_sub (slope_cont x y i) continuous_const, av_const] at hh
    exact hh
  rw [← av_slot f hc] at hj
  have hh := av_mono (slot_cont f hc)
    (continuous_const (y := 4*(d:ℝ)^2*(energy x+energy y)))
    (fun _ ht => (slope_deviation_mean hd _).trans
      (mul_le_mul_of_nonneg_left (move_energy x y ht) (by positivity)))
  rw [av_const] at hh
  exact hj.trans hh

/-- Mismatch is paid once on the parent, never once per child. -/
def mismatch (l r : Bool) : ℝ := if l = r then 0 else 4

def defect (x y : Profile d) (l r : Bool) : ℝ :=
  ms (diff x y) - (gated r y - gated l x)^2 + mismatch l r

theorem defect_lower (hd : 2 ≤ d) (x y : Profile d) (l r : Bool) :
    ms (diff x y) - core x y ^ 2 ≤ defect x y l r := by
  have hb (x : Profile d) (j : Bool) : gated j x ∈ Set.Icc (0:ℝ) 2 := by
    cases j
    · norm_num [gated]
    · exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩
  unfold defect mismatch
  by_cases h : l = r
  · subst r
    cases l
    · simp [gated, sq_nonneg]
    · simp [gated, core_eq hd x y]
  · rw [if_neg h]
    have ht : |gated r y - gated l x| ≤ 2 := abs_le.2 (by
      obtain ⟨h₀, h₁⟩ := hb x l
      obtain ⟨h₂, h₃⟩ := hb y r
      constructor <;> linarith)
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hh
    linarith only [hh, sq_nonneg (core x y)]

lemma secant_unit (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y) :
    ms (secant x y) ≤ 1 :=
  (secant_gap hd hx hy).trans (sub_le_self _
    (div_nonneg (add_nonneg (energy_nonneg x) (energy_nonneg y))
      (mul_nonneg (by norm_num) (gapDen_pos hd).le)))

lemma core_sq (hd : 2 ≤ d) (x y : Profile d) :
    core x y ^ 2 ≤ ms (diff x y) := by
  have h := angF_sq_sub_le hd x y
  rw [core_eq hd x y, neg_sq] at h
  exact h

lemma defect_nonneg (hd : 2 ≤ d) (x y : Profile d) (l r : Bool) :
    0 ≤ defect x y l r :=
  (sub_nonneg.2 (core_sq hd x y)).trans (defect_lower hd x y l r)

/-- The product of the squared increment and the sum of the squared
offsets is paid by the contraction loss on the angular chord. -/
theorem offset_paid (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    (energy x + energy y) * ms (diff x y) ≤ 6 * gapDen d * defect x y l r := by
  have ht : core x y ^ 2 ≤
      (1 - (energy x + energy y)/(6 * gapDen d)) * ms (diff x y) :=
    (slotAvg_cs (secant x y) (diff x y)).trans
      (mul_le_mul_of_nonneg_right (secant_gap hd hx hy) (ms_nonneg _))
  have hh : (energy x + energy y) / (6 * gapDen d) * ms (diff x y) ≤ defect x y l r := by
    rw [sub_mul, one_mul] at ht
    linarith only [ht, defect_lower hd x y l r]
  rw [div_mul_eq_mul_div] at hh
  rw [mul_comm (6 * gapDen d)]
  exact (div_le_iff₀ (mul_pos (by norm_num) (gapDen_pos hd))).mp hh

/-- The child increment minus the projection on the slope vector. -/
private lemma residual (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    ms (fun i => diff x y i - core x y * secant x y i) ≤ defect x y l r := by
  let z := diff x y
  let b := secant x y
  let c := core x y
  have he : (fun i => (z i - c*b i)^2) =
      fun i => z i ^ 2 - 2*c*(b i*z i) + c^2*b i ^ 2 := by
    funext i
    ring
  have hr : ms (fun i => z i - c*b i) = ms z - 2*c*c + c^2*ms b := by
    unfold ms
    rw [he, slotAvg_add, slotAvg_sub, slotAvg_mul, slotAvg_mul]
    rfl
  have hu : c^2*ms b ≤ c^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (secant_unit hd hx hy)
  refine le_trans ?_ (defect_lower hd x y l r)
  change ms (fun i => z i - c*b i) ≤ ms z - c^2
  linarith only [hr, hu]

def centDen (d : ℕ) : ℝ := 2 + 48 * (d:ℝ)^2 * gapDen d

/-- Uniform across equal, unequal, and common dead parents. The
constant subtracted from every child is the *ungated* core. -/
theorem centered_paid (hd : 2 ≤ d) {x y : Profile d} (hx : Box x) (hy : Box y)
    (l r : Bool) :
    ms (fun i => diff x y i - core x y) ≤ centDen d * defect x y l r := by
  let z := diff x y
  let b := secant x y
  let c := core x y
  have hpart : c^2 * ms (fun i => b i - 1) ≤
      4 * (d:ℝ)^2 * (6 * gapDen d * defect x y l r) := by
    calc
      _ ≤ ms z * (4 * (d:ℝ)^2 * (energy x + energy y)) :=
        mul_le_mul (core_sq hd x y) (secant_deviation hd x y) (ms_nonneg _) (ms_nonneg _)
      _ = 4 * (d:ℝ)^2 * ((energy x + energy y) * ms z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (offset_paid hd hx hy l r) (by positivity)
  calc
    _ ≤ slotAvg (fun i => 2 * ((z i - c * b i)^2 + c^2 * (b i - 1)^2)) := by
      apply slotAvg_mono
      intro i
      change (z i - c)^2 ≤ _
      nlinarith only [sq_nonneg (z i - c * b i - c * (b i - 1))]
    _ = 2 * (ms (fun i => z i - c*b i) + c^2 * ms (fun i => b i - 1)) := by
      rw [slotAvg_mul, slotAvg_add, slotAvg_mul]
      rfl
    _ ≤ 2 * (defect x y l r + 4 * (d:ℝ)^2 * (6 * gapDen d * defect x y l r)) :=
      mul_le_mul_of_nonneg_left (add_le_add (residual hd hx hy l r) hpart) (by norm_num)
    _ = _ := by unfold centDen; ring

end CriticalCounting.AngularLoss.RealPair
