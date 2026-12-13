import CriticalCounting.HardCore.Forecast.AngularLoss
import CriticalCounting.HardCore.History

/-!
# Critical angular decay and the raw first-failure correction (Appendix D, U2)

Split the segment out of the neutral tuple at its midpoint. On its first
half use ordinary RMS contraction; on the second use the quadratic gradient
loss at a single mean-value point. This suffices for a quadratic decrement.
For a good directed state the correction is exactly four times the fraction
of length-j raw slot words killed by depth j, without conditioning on survival.

The coefficient 4 is the box bound `(Y − y*)² ≤ 4` (a failed start is charged in full),
so the bound has content only while the failure probability is below `(Y − y*)²/4`;
every word is killed by depth `|S|` (`runF_lt_card`). This is also true of the paper's
(U2). The failure count is the paper's "Pr(first failure by depth j)" when the port
numbering lists each neighbour once (`PortInj`); for non-injective numberings the
theorem still holds but the law differs from the paper's.

Contributed through the Dot helper handoff forecast-prelim-20261213; rechecked here.
-/

noncomputable section

namespace CriticalCounting

open Real Finset

namespace AngularLoss

/-- Slot-average Cauchy--Schwarz. -/
lemma slotAvg_cs {d : ℕ} (z w : Fin d → ℝ) :
    slotAvg (fun i => z i * w i) ^ 2 ≤
      slotAvg (fun i => z i ^ 2) * slotAvg (fun i => w i ^ 2) := by
  unfold slotAvg
  rw [div_pow, div_mul_div_comm, sq (d : ℝ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

/-- The angular derivative in precisely the slope convention of U1. -/
lemma hasDerivAt_slope {d : ℕ} (hd : 2 ≤ d) (a b : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun r => angF (lamC d) (fun i => a i + r * b i))
      (-slotAvg (fun i => slope (fun j => a j + t * b j) i * b i)) t := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let z : Fin d → ℝ := fun i => a i + t * b i
  let s := ∏ i, (cosh (z i))⁻¹
  have he : -slotAvg (fun i => slope z i * b i) =
      (√(1 + (√(lamC d) * s) ^ 2))⁻¹ * (√(lamC d) * (s * -∑ i, tanh (z i) * b i)) := by
    unfold slotAvg slope
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_cancel₀ _ hd0.ne']
    unfold angF s
    rw [tanh_arsinh]
    ring
  change HasDerivAt _ (-slotAvg (fun i => slope z i * b i)) t
  rw [he]
  exact hasDerivAt_angF_line (lamC d) a b t

/-- The segment from the neutral tuple to y. -/
def along {d : ℕ} (y : Fin d → ℝ) (t : ℝ) (i : Fin d) : ℝ :=
  yStar d + t * (y i - yStar d)

lemma along_mem {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin d) : along y t i ∈ Set.Icc (0 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := yStar_mem hd
  obtain ⟨hi, hi'⟩ := hy i
  unfold along
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ht.2) h0, mul_nonneg ht.1 hi]
  · linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h1),
      mul_nonneg ht.1 (sub_nonneg.mpr hi')]

lemma along_energy {d : ℕ} (y : Fin d → ℝ) (t : ℝ) :
    energy (along y t) = t ^ 2 * energy y := by
  unfold energy
  rw [← slotAvg_mul]
  apply congrArg slotAvg
  funext i
  unfold along
  ring

lemma along_one {d : ℕ} (y : Fin d → ℝ) : along y 1 = y := by
  funext i
  unfold along
  ring

/-- A single point on the outer half of the segment pays the gradient loss
at squared distance at least H²/4 from the neutral tuple. -/
lemma outer_half {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    4 * (angF (lamC d) y - angF (lamC d) (along y (1 / 2))) ^ 2 ≤
      (1 - (1 / 2 : ℝ) ^ 2 * energy y / gapDen d) * energy y := by
  let f := fun r => angF (lamC d) (along y r)
  let b := fun i => y i - yStar d
  let f' := fun r => -slotAvg (fun i => slope (along y r) i * b i)
  have hder : ∀ r, HasDerivAt f (f' r) r :=
    fun r => hasDerivAt_slope hd (fun _ => yStar d) b r
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (1 / 2 : ℝ) < 1)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hc0 : 0 ≤ c := by linarith only [hc.1]
  have hn := energy_nonneg y
  have hslot := slope_gap hd _ (along_mem hd y hy (t := c) ⟨hc0, hc.2.le⟩)
  rw [along_energy] at hslot
  have hc' : (1 / 2 : ℝ) ^ 2 * energy y / gapDen d ≤ c ^ 2 * energy y / gapDen d :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc.1.le 2) hn)
      (gapDen_pos hd).le
  have hsq : f' c ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ 2 * energy y / gapDen d) * energy y := by
    unfold f'
    rw [neg_sq]
    exact (slotAvg_cs (slope (along y c)) b).trans
      (mul_le_mul_of_nonneg_right (hslot.trans (sub_le_sub le_rfl hc')) hn)
  rw [hs] at hsq
  unfold f at hsq
  rw [along_one] at hsq
  have he : ∀ u : ℝ, (u / (1 - 1 / 2)) ^ 2 = 4 * u ^ 2 := by
    intro u
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
    ring
  rwa [he] at hsq

/-- The explicit constant in U2; large enough also for a failed or initial slot. -/
def decayDen (d : ℕ) : ℝ := 8 * gapDen d

lemma four_le_decayDen {d : ℕ} (hd : 2 ≤ d) : 4 ≤ decayDen d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := mul_le_mul (one_le_pow₀ (one_le_cosh (2 : ℝ)) (n := 4)) hd2
    (by norm_num) (by positivity)
  unfold decayDen gapDen
  linarith only [h]

/-- Quadratic drift on the whole box, with no assumptions about live slots. -/
theorem neutral_drift {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2) :
    (angF (lamC d) y - yStar d) ^ 2 ≤ energy y - energy y ^ 2 / decayDen d := by
  have hi := angF_sq_neutral hd (along y (1 / 2))
  rw [along_energy] at hi
  have ho := outer_half hd y hy
  have h := sq_nonneg (angF (lamC d) y - 2 * angF (lamC d) (along y (1 / 2)) + yStar d)
  calc
    _ ≤ (1 - (1 / 2 : ℝ) ^ 2 * energy y / gapDen d) * energy y / 2 +
        2 * ((1 / 2 : ℝ) ^ 2 * energy y) := by linarith only [h, hi, ho]
    _ = _ := by
      have hg := gapDen_pos hd
      unfold decayDen
      field_simp
      ring

/-- The scalar induction step. No monotonicity assumption on the quadratic
map is needed. Small inputs already fit the next envelope. -/
lemma decay_step {x u D t p : ℝ} (hD : 0 < D) (ht : 0 < t) (hp : 0 ≤ p)
    (hx : x ≤ u - u ^ 2 / D) (hu : u ≤ D / t + p) :
    x ≤ D / (t + 1) + p := by
  have ht1 : 0 < t + 1 := by positivity
  rcases le_total u (D / (t + 1)) with h | h
  · linarith only [hx, h, hp, div_nonneg (sq_nonneg u) hD.le]
  have hu0 := (div_nonneg hD.le ht1.le).trans h
  have hh : u / (t + 1) ≤ u ^ 2 / D := by
    apply (div_le_div_iff₀ ht1 hD).mpr
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ ht1).mp h) hu0]
  have hub : u * t ≤ D + p * t := by
    have he := mul_le_mul_of_nonneg_right hu ht.le
    rwa [add_mul, div_mul_cancel₀ _ ht.ne'] at he
  calc
    _ ≤ u - u / (t + 1) := hx.trans (sub_le_sub le_rfl hh)
    _ = (u * t) / (t + 1) := by field_simp; ring
    _ ≤ (D + p * t) / (t + 1) := div_le_div_of_nonneg_right hub ht1.le
    _ ≤ _ := by
      rw [add_div]
      have hpt : p * t / (t + 1) ≤ p := (div_le_iff₀ ht1).mpr (by linarith only [hp])
      exact add_le_add le_rfl hpt

end AngularLoss

namespace PortNumbering

open AngularLoss

variable {V : Type*} {G : SimpleGraph V} {d : ℕ} (P : PortNumbering G d)

section Words

variable [DecidableEq V]

private lemma peel_snoc (s : HState V d) (j : ℕ) (w : Fin j → Fin d) (k : Fin d) :
    P.runF s (j + 1) (Fin.snoc w k) = (P.runF s j w).bind (fun t => P.child t k) := by
  simp [runF, Fin.init_snoc, Fin.snoc_last]

/-- Reindex the existing final-slot recursion by the first slot. -/
lemma runF_cons (s : HState V d) (k : Fin d) (j : ℕ) (w : Fin j → Fin d) :
    P.runF s (j + 1) (Fin.cons k w) =
      (P.child s k).bind (fun s' => P.runF s' j w) := by
  induction j with
  | zero =>
    simp only [runF, Option.bind_some, show Fin.last 0 = 0 from rfl, Fin.cons_zero]
    cases P.child s k <;> rfl
  | succ j ih =>
    rw [← Fin.snoc_init_self w, Fin.cons_snoc_eq_snoc_cons, P.peel_snoc, ih]
    cases P.child s k with
    | none => rfl
    | some s' => simp only [Option.bind_some, P.peel_snoc]

/-- Uniform measure of raw words which have failed by depth j. Failure
is absorbing, and an already failed start has weight one. -/
def failureRate (o : Option (HState V d)) (j : ℕ) : ℝ :=
  (∑ w : Fin j → Fin d, if (o.bind (fun s => P.runF s j w)).isSome then (0 : ℝ) else 1) /
    (d : ℝ) ^ j

lemma failureRate_nonneg (o : Option (HState V d)) (j : ℕ) : 0 ≤ P.failureRate o j := by
  unfold failureRate
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

lemma failureRate_none (hd : 2 ≤ d) (j : ℕ) : P.failureRate none j = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  simp only [failureRate, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
    if_false, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow]
  exact div_self (pow_ne_zero _ hd0.ne')

lemma failureRate_succ (s : HState V d) (j : ℕ) :
    P.failureRate (some s) (j + 1) = slotAvg (fun i => P.failureRate (P.child s i) j) := by
  let e : (Fin d × (Fin j → Fin d)) ≃ (Fin (j + 1) → Fin d) :=
    Fin.consEquiv (fun _ : Fin (j + 1) => Fin d)
  let f := fun w => if (P.runF s (j + 1) w).isSome then (0 : ℝ) else 1
  have he : (∑ w, f w) = ∑ i : Fin d, ∑ w : Fin j → Fin d, f (Fin.cons i w) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rfl
  change (∑ w, f w) / (d : ℝ) ^ (j + 1) = _
  rw [he]
  simp_rw [f, P.runF_cons]
  unfold slotAvg failureRate
  rw [← Finset.sum_div, div_div, pow_succ]

end Words

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma box_mem (hd : 2 ≤ d) {o : Option (HState V d)}
    (ho : ∀ s, o = some s → P.Good s) :
    stAngle G (lamC d) o ∈ Set.Icc (0 : ℝ) 2 := by
  cases o with
  | none => simp [stAngle]
  | some s =>
    rw [stAngle, P.gibbs (lamC_pos hd).le (ho s rfl)]
    exact ⟨(angF_mem_Ico hd _).1, (angF_mem_Ico hd _).2.le⟩

private lemma box_sq {x : ℝ} (hd : 2 ≤ d) (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    (x - yStar d) ^ 2 ≤ 4 := by
  obtain ⟨hy, hy'⟩ := yStar_mem hd
  have hl : 0 ≤ 2 + (x - yStar d) := by linarith only [hx.1, hy']
  have hr : 0 ≤ 2 - (x - yStar d) := by linarith only [hx.2, hy]
  linarith only [mul_nonneg hl hr]

/-- Version of U2 starting even at an already failed state. -/
theorem stAngle_decay (hd : 2 ≤ d) (j : ℕ) (o : Option (HState V d))
    (ho : ∀ s, o = some s → P.Good s) :
    (stAngle G (lamC d) o - yStar d) ^ 2 ≤
      decayDen d / ((j : ℝ) + 1) + 4 * P.failureRate o j := by
  have hD := four_le_decayDen hd
  have hD0 : 0 < decayDen d := by linarith only [hD]
  induction j generalizing o with
  | zero =>
    rw [Nat.cast_zero, zero_add, div_one]
    have hb := box_sq hd (P.box_mem hd ho)
    linarith only [hb, hD, P.failureRate_nonneg o 0]
  | succ j ih =>
    cases o with
    | none =>
      rw [P.failureRate_none hd]
      have hb := box_sq hd (P.box_mem hd ho)
      have hn : 0 ≤ decayDen d / ((↑(j + 1) : ℝ) + 1) := by positivity
      linarith only [hb, hn]
    | some s =>
      let y := fun i => stAngle G (lamC d) (P.child s i)
      have hc : ∀ i, ∀ s', P.child s i = some s' → P.Good s' :=
        fun _ _ h => P.child_good h
      have hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 2 := fun i => P.box_mem hd (hc i)
      have hu : energy y ≤ decayDen d / ((j : ℝ) + 1) +
          4 * P.failureRate (some s) (j + 1) := by
        have h := slotAvg_mono fun i => ih (P.child s i) (hc i)
        rw [slotAvg_add, slotAvg_const hd, slotAvg_mul] at h
        rw [P.failureRate_succ]
        exact h
      have hp := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (P.failureRate_nonneg (some s) (j + 1))
      rw [stAngle, P.gibbs (lamC_pos hd).le (ho s rfl), Nat.cast_succ]
      exact decay_step hD0 (by positivity) hp (neutral_drift hd y hy) hu

/-- Appendix D, (U2) for the actual history model. Missing ports and
intersections count as failures under the original uniform slot law. -/
theorem angle_first_failure (hd : 2 ≤ d) (j : ℕ) {s : HState V d} (hs : P.Good s) :
    (hcAngle G (lamC d) s.S s.x - yStar d) ^ 2 ≤
      decayDen d / ((j : ℝ) + 1) +
      4 * ((∑ w : Fin j → Fin d, if (P.runF s j w).isSome then (0 : ℝ) else 1) /
        (d : ℝ) ^ j) := by
  exact P.stAngle_decay hd j (some s) (by intro s' h; cases h; exact hs)

end PortNumbering

end CriticalCounting
