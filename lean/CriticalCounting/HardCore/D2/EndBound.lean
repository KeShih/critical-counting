import CriticalCounting.HardCore.D2.FixedTrial

/-!
# D.2: the comparison end costs `O(e^{−A′L})‖u‖²`

Paper (App. D.2, "Exact factors", artificial ends):

> Use true fields also at artificial ends. From each designated start allow an exponentially
> rare transport end, and from every working row through it a further comparison end of
> probability at most `e^{−A′L}`, maintaining (A1) through the latter. These are successive
> additive-score allowances by (G2), with bounded one-step overshoot. The endpoint in (A4)
> costs `O(e^{−A′L})‖u‖²` by (A1), giving (H1b).
> ... The lifted angular difference at a target is uniformly bounded by (A1).
> [D.1] Genuine static exhaustion is padded by zero costs and identity transport.

What is proved. This file discharges the hypothesis `EndRare` of `StageComparison` from:
* the comparison square is bounded at rows past the transport cutoff (`sq v ≤ M` when
  `T < clock v`; `sq_le_of_A1` supplies `M = (2β + Y_max)²‖u‖²` from (A1) of both charts and
  `|Y′ − Y| ≤ Y_max`);
* the comparison square vanishes (is `≤ 0`) at dead rows before the cutoff (genuine exhaustion);
* the additive transport clock obeys the raw first-moment hypothesis of `RawClock`
  (`b(child) ≤ b + w`, `4τ·raw_n w ≤ 1` at every start).
`level_exp_clock` is a single-time exponential moment `E e^{τ b_n} ≤ e^{τ b_0}(1 + 4τ raw_n w)`
(no factor `n`, unlike `RawClock.raw_exp_clock`), `level_clock_tail` the tail
`Pr(b_n > T) ≤ 2e^{−τ(T − b_0)}`, `level_dead` the exhaustion of the physical slot tree after
`|V|` steps (every live child has a strictly smaller alive set), and `endRare_of_clock`
gives `EndRare` with `tol = 2M e^{−τ(T − clock z)}`. `endRare_window` places the comparison end
at the further cutoff `T + Δ` ("from every working row through it a further comparison end"):
for every start with `clock z ≤ T` the end costs `≤ 2M e^{−τΔ}` (`≤ M e^{−A′L}` once
`τΔ ≥ A′L + log 2`), uniformly in the start. `StageComparison.ofA4e` then builds the comparison
data of one sign from the two (A4e) comparisons alone, with `tol₀ = tol₁ = 2M e^{−τΔ}`;
`sq_le_of_A1` gives `M = ((2β + Y_max)‖u‖)²` from (A1) of the two charts.

Deviations. The clock is the abstract additive score of `RawClock`; identifying it with the
paper's (G2) additive score and supplying `τ` with the first-moment bound on the physical tree is
`SlotGeometry.raw_missed`'s hypothesis `hR`, not discharged here. `exp_small_incr` duplicates a
private lemma of `RawClock`.
-/

noncomputable section
open Finset Real

namespace CriticalCounting.HardCore.D2
open CriticalCounting.ForecastSwap.LiftedPulse CriticalCounting.RawRowTrial
  CriticalCounting.RawRowTrial.Motion CriticalCounting.AngularLoss

private lemma exp_small_incr {x : ℝ} (hx : 0 ≤ x) (h : 4 * x ≤ 1) :
    exp x ≤ 1 + 2 * x := by
  have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at ha
  by_contra! hbad
  have hb := mul_lt_mul_of_pos_right hbad (show 0 < 1 - x by linarith)
  have hc := mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)
  nlinarith only [ha, hb, hc]

section Clock
variable {S : Type*} {d : ℕ} (child : S → Fin d → S) {w b : S → ℝ} {τ : ℝ}

/-- Single-time exponential moment of an additive clock, without a horizon factor. -/
theorem level_exp_clock (hd : 2 ≤ d) (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, b (child s i) ≤ b s + w s) (n : ℕ) (s : S) :
    level child (fun t => exp (τ * b t)) n s ≤ exp (τ * b s) * (1 + 4 * τ * raw child w n s) := by
  induction n generalizing s with
  | zero => simp [level, raw]
  | succ n ih =>
    rw [level]
    set x := τ * w s with hx
    have hx0 : 0 ≤ x := mul_nonneg hτ (hw s)
    have hx1 : 4 * x ≤ 1 := by
      have := hR 1 s
      simp only [raw, slotAvg, Finset.sum_const_zero, zero_div, add_zero] at this
      linarith
    have he : ∀ i, exp (τ * b (child s i)) ≤ exp (τ * b s) * (1 + 2 * x) := by
      intro i
      refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hinc s i) hτ)).trans ?_
      rw [mul_add, exp_add]
      exact mul_le_mul_of_nonneg_left (exp_small_incr hx0 hx1) (exp_pos _).le
    have hstep : ∀ i, level child (fun t => exp (τ * b t)) n (child s i) ≤
        exp (τ * b s) * (1 + 2 * x) * (1 + 4 * τ * raw child w n (child s i)) := by
      intro i
      refine (ih (child s i)).trans ?_
      have h4 : (0:ℝ) ≤ 4 * τ := by linarith
      exact mul_le_mul_of_nonneg_right (he i)
        (add_nonneg zero_le_one (mul_nonneg h4 (raw_nonneg child hw n (child s i))))
    refine (slotAvg_mono hstep).trans ?_
    rw [slotAvg_mul, slotAvg_add, slotAvg_const hd, slotAvg_mul]
    have hraw : raw child w (n+1) s = w s + slotAvg (fun i => raw child w n (child s i)) := rfl
    have hR1 := hR (n+1) s
    rw [hraw] at hR1 ⊢
    set A := slotAvg (fun i => raw child w n (child s i))
    have hA : 0 ≤ A := div_nonneg (sum_nonneg fun i _ => raw_nonneg child hw n _)
      (Nat.cast_nonneg _)
    have hE : 0 < exp (τ * b s) := exp_pos _
    have hτA : 0 ≤ τ * A := mul_nonneg hτ hA
    have key : (1 + 2 * x) * (1 + 4 * τ * A) ≤ 1 + 4 * τ * (w s + A) := by
      have h1 : 4 * τ * (w s + A) = 4 * x + 4 * (τ * A) := by rw [hx]; ring
      rw [h1]
      have h2 : 4 * x + 4 * (τ * A) ≤ 1 := by rw [← h1]; exact hR1
      nlinarith [mul_nonneg hx0 hτA]
    have := mul_le_mul_of_nonneg_left key hE.le
    calc exp (τ * b s) * (1 + 2 * x) * (1 + 4 * τ * A)
        = exp (τ * b s) * ((1 + 2 * x) * (1 + 4 * τ * A)) := by ring
      _ ≤ _ := this

/-- Single-time tail of the additive clock: `Pr(b_n > T) ≤ 2e^{−τ(T − b_0)}`. -/
theorem level_clock_tail (hd : 2 ≤ d) (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, b (child s i) ≤ b s + w s) (T : ℝ) (n : ℕ) (s : S) :
    level child (fun t => if T < b t then (1:ℝ) else 0) n s ≤ 2 * exp (-(τ * (T - b s))) := by
  have hl : ∀ t, (if T < b t then (1:ℝ) else 0) ≤ exp (-(τ * T)) * exp (τ * b t) := by
    intro t
    split
    · rename_i h
      rw [← exp_add, one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left h.le hτ]
    · positivity
  have h1 := Transport.level_mono child hl n s
  have hlin : level child (fun t => exp (-(τ * T)) * exp (τ * b t)) n s =
      exp (-(τ * T)) * level child (fun t => exp (τ * b t)) n s := by
    clear h1 hl
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp only [level, ih, slotAvg_mul]
  rw [hlin] at h1
  refine h1.trans ?_
  have h2 := level_exp_clock child hd hw hτ hR hinc n s
  have h3 : 1 + 4 * τ * raw child w n s ≤ 2 := by linarith [hR n s]
  calc exp (-(τ * T)) * level child (fun t => exp (τ * b t)) n s
      ≤ exp (-(τ * T)) * (exp (τ * b s) * 2) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (exp_pos _).le)
    _ = 2 * exp (-(τ * (T - b s))) := by
        rw [show -(τ * (T - b s)) = -(τ * T) + τ * b s by ring, exp_add]; ring

end Clock

section Exhaustion
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {Z : Type*}

/-- A live physical child has a strictly smaller alive set. -/
theorem child_card_lt {t : Slot P} {s s' : HState V d} (hs : t.val = some s) (i : Fin d)
    (hc : (step P t i).val = some s') : s'.S.card < s.S.card := by
  have hgood : P.Good s := t.property s hs
  have h1 : (step P t i).val = P.child s i := by simp [step, hs]
  rw [h1] at hc
  have hS := (child_shape P hc).2
  rw [hS]
  unfold PortNumbering.childSet
  exact lt_of_le_of_lt (card_le_card sdiff_subset) (card_erase_lt_of_mem hgood.1)

/-- Exhaustion: a charge vanishing at dead rows has zero expectation at every depth beyond
the size of the alive set. -/
theorem level_dead (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (F : Z → ℝ) (hF : ∀ v, (view v).val = none → F v = 0) :
    ∀ n z, (∀ s, (view z).val = some s → s.S.card < n) → level child F n z = 0 := by
  intro n
  induction n with
  | zero =>
    intro z hz
    cases h : (view z).val with
    | none => exact hF z h
    | some s => exact absurd (hz s h) (Nat.not_lt_zero _)
  | succ n ih =>
    intro z hz
    rw [level]
    have hc : ∀ i, level child F n (child z i) = 0 := by
      intro i
      apply ih
      intro s' hs'
      rw [hstep] at hs'
      cases h : (view z).val with
      | none => simp [step, h] at hs'
      | some s =>
        have := child_card_lt P h i hs'
        have := hz s h
        omega
    simp [slotAvg, hc]

end Exhaustion

section EndRare
variable {E : Type*} [SeminormedAddCommGroup E]
  {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {Z : Type}

/-- `EndRare` from a bounded overshoot square, zero at genuine exhaustion, and the clock's
first-moment hypothesis: `E‖Z_end‖² ≤ 2M e^{−τ(T − clock z)}`. -/
theorem endRare_of_clock (hd : 2 ≤ d) (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (clock w : Z → ℝ) (T : ℝ) {τ M : ℝ} (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, clock (child s i) ≤ clock s + w s)
    (sq : Z → ℝ) (hover : ∀ v, T < clock v → sq v ≤ M)
    (hdead : ∀ v, (view v).val = none → clock v ≤ T → sq v ≤ 0) (z : Z) :
    EndRare child sq (2 * M * exp (-(τ * (T - clock z)))) z := by
  refine ⟨Fintype.card V + 1, fun n hn => ?_⟩
  let F : Z → ℝ := fun v => if T < clock v then 0 else if (view v).val = none then 0 else sq v
  have hsplit : ∀ v, sq v ≤ M * (if T < clock v then (1:ℝ) else 0) + F v := by
    intro v
    by_cases h1 : T < clock v
    · simp [F, h1, hover v h1]
    · by_cases h2 : (view v).val = none
      · simp [F, h1, h2, hdead v h2 (not_lt.mp h1)]
      · simp [F, h1, h2]
  have hF0 : level child F n z = 0 := by
    refine level_dead P child view hstep F (fun v hv => by simp [F, hv]) n z ?_
    intro s _
    have := Finset.card_le_univ s.S
    omega
  have h1 := Transport.level_mono child hsplit n z
  have hlin : level child (fun v => M * (if T < clock v then (1:ℝ) else 0) + F v) n z =
      M * level child (fun v => if T < clock v then (1:ℝ) else 0) n z + level child F n z := by
    clear h1 hF0 hsplit hn
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simp only [level, ih, slotAvg_add, slotAvg_mul]
  rw [hlin, hF0, add_zero] at h1
  refine h1.trans ?_
  have := level_clock_tail child hd hw hτ hR hinc T n z
  calc M * level child (fun v => if T < clock v then (1:ℝ) else 0) n z
      ≤ M * (2 * exp (-(τ * (T - clock z)))) := mul_le_mul_of_nonneg_left this hM
    _ = _ := by ring

theorem EndRare.mono {child : Z → Fin d → Z} {sq : Z → ℝ} {t t' : ℝ} {z : Z}
    (h : EndRare child sq t z) (ht : t ≤ t') : EndRare child sq t' z := by
  obtain ⟨N0, hN⟩ := h
  exact ⟨N0, fun n hn => (hN n hn).trans ht⟩

/-- The comparison end placed at the further cutoff `T + Δ`: for every start inside the
transport window (`clock z ≤ T`) the end costs `≤ 2M e^{−τΔ}`, uniformly in the start. -/
theorem endRare_window (hd : 2 ≤ d) (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (clock w : Z → ℝ) (T Δ : ℝ) {τ M : ℝ} (hw : ∀ s, 0 ≤ w s) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hR : ∀ n s, 4 * τ * raw child w n s ≤ 1)
    (hinc : ∀ s i, clock (child s i) ≤ clock s + w s)
    (sq : Z → ℝ) (hover : ∀ v, T + Δ < clock v → sq v ≤ M)
    (hdead : ∀ v, (view v).val = none → clock v ≤ T + Δ → sq v ≤ 0)
    (z : Z) (hz : clock z ≤ T) :
    EndRare child sq (2 * M * exp (-(τ * Δ))) z := by
  refine (endRare_of_clock P hd child view hstep clock w (T + Δ) hw hτ hM hR hinc sq hover
    hdead z).mono ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have : τ * Δ ≤ τ * (T + Δ - clock z) := mul_le_mul_of_nonneg_left (by linarith) hτ
  linarith

/-- Build the comparison data of one sign from the two (A4e) comparisons alone: the end
bounds are discharged by `endRare_window` (comparison end at the further cutoff `T + Δ`, square
bounded by `M` past it, e.g. by `sq_le_of_A1`, and zero at genuine exhaustion), and the latent
test is supplied (e.g. by `testBound_of_A1`). -/
def StageComparison.ofA4e (hd : 2 ≤ d) {child : Z → Fin d → Z} {view : Z → Slot P}
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    {clock : Z → ℝ} {T : ℝ} (Δ : ℝ) {w : List V} {i : ℕ} {u : E} {common : Z → Finset V}
    {emit : ℕ → Finset V} {L₀ L₁ : Finset V} {β CH : ℝ}
    (X D : Z → Fin d → E) (R : Finset ℕ → Z → Fin d → E) (work₀ work₁ : Z → Prop)
    (latent : Z → E)
    (htest : ∀ t, (work₀ t ∨ work₁ t) → (view t).val ≠ none → TestBound u (latent t) β)
    (sq₀ : Z → ℝ) (sq₁ : Finset ℕ → Z → ℝ)
    (hpair : ∀ z, (view z).val ≠ none → clock z ≤ T →
      A4eStage P child view clock T X D
        (maskSource P view work₀ u latent (localMask common emit i L₀)
          (localMask common emit i L₁)) sq₀ CH z)
    (href : ∀ (J : Finset ℕ) z, ToTarget i J → i ∈ J → (view z).val ≠ none → clock z ≤ T →
      A4eStage P child view clock T D (R J)
        (maskSource P view work₁ u latent (localMask common emit i L₀)
          (fun t => refMask (common t) emit i J)) (sq₁ J) CH z)
    (wt : Z → ℝ) {τ M : ℝ} (hw : ∀ s, 0 ≤ wt s) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hR : ∀ n s, 4 * τ * raw child wt n s ≤ 1)
    (hinc : ∀ s i, clock (child s i) ≤ clock s + wt s)
    (hover₀ : ∀ v, T + Δ < clock v → sq₀ v ≤ M)
    (hdead₀ : ∀ v, (view v).val = none → clock v ≤ T + Δ → sq₀ v ≤ 0)
    (hover₁ : ∀ J v, T + Δ < clock v → sq₁ J v ≤ M)
    (hdead₁ : ∀ J v, (view v).val = none → clock v ≤ T + Δ → sq₁ J v ≤ 0) :
    StageComparison P child view clock T w i u common emit L₀ L₁ β CH
      (2 * M * exp (-(τ * Δ))) (2 * M * exp (-(τ * Δ))) where
  X := X
  D := D
  R := R
  work₀ := work₀
  work₁ := work₁
  latent := latent
  sq₀ := sq₀
  sq₁ := sq₁
  test := htest
  pair := fun z hz hT => ⟨hpair z hz hT,
    endRare_window P hd child view hstep clock wt T Δ hw hτ hM hR hinc sq₀ hover₀ hdead₀ z hT⟩
  ref := fun J z hJ hi hz hT => ⟨href J z hJ hi hz hT,
    endRare_window P hd child view hstep clock wt T Δ hw hτ hM hR hinc (sq₁ J) (hover₁ J)
      (hdead₁ J) z hT⟩

variable [NormedSpace ℝ E]

/-- The lifted comparison difference is uniformly bounded by (A1) of the two charts:
`Z_v = (Ỹ′_v − Ỹ_v)u = (Ỹ′_v − Y′_v)u − (Ỹ_v − Y_v)u + (Y′_v − Y_v)u`. -/
theorem sq_le_of_A1 {child : Z → Fin d → Z} {pY pJ pY' pJ' : Z → E} {β Ymax : ℝ} {u : E}
    (h : A1Trial child pY pJ β u) (h' : A1Trial child pY' pJ' β u) (hβ : 0 ≤ β)
    (Y Y' : Z → ℝ) (hY : ∀ v, |Y' v - Y v| ≤ Ymax) (Zd : Z → E)
    (hZ : ∀ v, Zd v = pY' v - pY v + (Y' v - Y v) • u) (v : Z) :
    ‖Zd v‖ ^ 2 ≤ ((2 * β + Ymax) * ‖u‖) ^ 2 := by
  have hy : ‖pY v‖ ≤ β * ‖u‖ := by
    have h1 := h.row v
    have h2 : ‖pY v‖ ^ 2 ≤ (β * ‖u‖) ^ 2 := by nlinarith [sq_nonneg ‖pJ v‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hy' : ‖pY' v‖ ≤ β * ‖u‖ := by
    have h1 := h'.row v
    have h2 : ‖pY' v‖ ^ 2 ≤ (β * ‖u‖) ^ 2 := by nlinarith [sq_nonneg ‖pJ' v‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hn : ‖Zd v‖ ≤ (2 * β + Ymax) * ‖u‖ := by
    rw [hZ v]
    calc ‖pY' v - pY v + (Y' v - Y v) • u‖ ≤ ‖pY' v - pY v‖ + ‖(Y' v - Y v) • u‖ :=
          norm_add_le _ _
      _ ≤ (‖pY' v‖ + ‖pY v‖) + |Y' v - Y v| * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (β * ‖u‖ + β * ‖u‖) + Ymax * ‖u‖ := by
          gcongr
          · exact hY v
      _ = (2 * β + Ymax) * ‖u‖ := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

end EndRare

end CriticalCounting.HardCore.D2
