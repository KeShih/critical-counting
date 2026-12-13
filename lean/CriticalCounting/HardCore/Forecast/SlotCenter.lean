import CriticalCounting.HardCore.Forecast.RawWordTilt
import CriticalCounting.HardCore.Forecast.PrefixDensityTelescope

/-!
# Predictable slot increments on the screened cell

All corrections are centered using each of the d raw slots, including the
missing ones. Reweighting enters after centering, via the actual cell tilt.
The fixed atom contains every continuation, whether or not it passes a
later screen. The raw floor η remains explicit.

Integration notes (review). Status: sound, read-only review; D and Z are abstract. Proved: the D.3 (U16) correction algebra. κ=(3−d)/4 cancels the parent mode (corrected_split, mean_corrected: '1−(d−1)/2−2κ=0'). The uniform-slot mean has norm ≤((d−1)/2+|κ|)B given ‖Z_i+D‖≤B (norm_average_corrected), and ‖corrected‖≤(d+2|κ|)·radius. Also proved: the exact one-run telescoping identity (calendar_split, which needs Z_n(w_n)=D_{n+1} at every n<L) and its endpoint cost 4κ²ΣM_n² (boundary_cost). centered_test instantiates PrefixDensity.stopped_telescope (A) on the actual RawWord.tilted law of one screened cell, under hK and hpass. In it, P is the raw slot law, ν the tilt and K=ξ⁻²; X_t is the corrected row centered over all d raw slots, and m_t=2(d+2|κ|)·radius. The form is integrated and the stopping trivial (τ≡L). Closes: the PrefixDensityTelescope item 'identification of X_t, m_t and norm bounds' in form and law only. Open: the physical δ̃_t, δ̃_t^i (lifted, calibrated, tested), radius vs M_t, and (U17). The words are nominal, not physical. Also open: run splitting with exceptional departures, the composite with drift and boundary, and (C)/(U19). Also open: the run count, (D), (U20)/(U21), the pathwise form, cross-cell density, and integrated ⇒ (U14). 'Whole true calendar' means one cell of nominal raw words. The η-term also charges ν-null prefixes (ungated m). Unrelated to RealDrift/Motion (D.2). No progress on hlog. No cost model. README row 361 needs updating, not closing. Review finding (major, scope): The identity needs he: Z_n(w)(w_n)=D_{n+1}(w) for every n<L, so it covers only one uninterrupted run over the whole cell. In D.3 the correction telescopes on each run, with runs separated by (U18) stops, fixed failures and exceptional departures, each paid separately ('each exceptional departure costs at most C_d M_t'). On a physical word with any exception, he fails. The docstring phrase 'The whole true calendar' overstates the coverage. Review finding (major, scope): D and Z are arbitrary prefix-known E-valued functions. The physical identification is open: the lifted, calibrated, tested δ̃_t, δ̃_t^i; radius vs the paper's M_t; and (U17) for B. The raw words are nominal. So the PrefixDensityTelescope 'identification of X_t, m_t' item is closed only in abstract form, on the actual tilted law.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-center (sha256 5a0cd354...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.RawWord

open Finset PrefixDensity

section Center

variable {d L : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Word (d L : ℕ) := Fin L → Fin d

def hist (n : ℕ) (w : Word d L) : Fin L → Option (Fin d) :=
  fun i => if i.val < n then some (w i) else none

theorem hist_eq {n : ℕ} {w v : Word d L} :
    hist n w = hist n v ↔ ∀ i : Fin L, i.val < n → w i = v i := by
  constructor
  · intro h i hi
    simpa only [hist, if_pos hi, Option.some.injEq] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.val < n
    · simp only [hist, if_pos hi, h i hi]
    · simp only [hist, if_neg hi]

theorem hist_refines (n : ℕ) : Known (hist (d := d) (L := L) (n+1)) (hist n) := by
  intro i j he
  exact hist_eq.mpr fun k hk => hist_eq.mp he k (Nat.lt_succ_of_lt hk)

theorem hist_update {n : ℕ} (hn : n < L) (w : Word d L) (k : Fin d) :
    hist n (Function.update w ⟨n,hn⟩ k) = hist n w := by
  refine hist_eq.mpr fun i hi => Function.update_of_ne ?_ _ _
  intro he
  subst i
  exact (Nat.lt_irrefl n) hi

def average (f : Fin d → E) := (d : ℝ)⁻¹ • ∑ k, f k

theorem mean_zero (hd : 1 ≤ d) (f : Fin d → E) :
    ∑ k, (f k - average f) = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, average,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hd', one_smul, sub_self]

theorem center_bound (hd : 1 ≤ d) {m : ℝ} {f : Fin d → E}
    (h : ∀ k, ‖f k‖ ≤ m) (k : Fin d) :
    ‖f k - average f‖ ≤ 2 * m := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h k) ?_)
  rw [average, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹)]
  have hm : ‖∑ i, f i‖ ≤ (d : ℝ) * m := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => h i)
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ hd' m)

def centered (g : ℕ → Word d L → Fin d → E) (n : ℕ) (w : Word d L) : E :=
  if hn : n < L then g n w (w ⟨n,hn⟩) - average (g n w) else 0

theorem centered_known {g : ℕ → Word d L → Fin d → E} {n : ℕ} (hn : n < L)
    (hg : Known (hist n) (g n)) :
    Known (hist (n+1)) (centered g n) := by
  intro w v hv
  have he := hist_eq.mp hv ⟨n,hn⟩ (Nat.lt_succ_self _)
  have hgv := hg w v (hist_refines n w v hv)
  simp only [centered, dif_pos hn, hgv, he]

theorem sum_zero_of_update (hd : 1 ≤ d) (j : Fin L) (F : Word d L → E)
    (hz : ∀ w, ∑ k, F (Function.update w j k) = 0) : ∑ w, F w = 0 := by
  apply ext_inner_right ℝ
  intro x
  have h := sum_sum_update (fun w => inner ℝ (F w) x) j
  simp_rw [← sum_inner, hz, sum_const_zero, inner_zero_left] at h
  rw [inner_zero_left]
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

theorem centered_atom (hd : 1 ≤ d) {n : ℕ} (hn : n < L)
    {g : ℕ → Word d L → Fin d → E} (hg : Known (hist n) (g n))
    (w : Word d L) :
    ∑ v ∈ block (hist n) (hist n w), ((d : ℝ)⁻¹)^L • centered g n v = 0 := by
  unfold block
  rw [sum_filter]
  refine sum_zero_of_update hd ⟨n,hn⟩ _ ?_
  intro v
  have he (k : Fin d) := hg _ _ (hist_update hn v k)
  by_cases hv : hist n v = hist n w
  · simp only [hist_update hn, hv, if_true, centered, dif_pos hn, he, Function.update_self]
    rw [← smul_sum, mean_zero hd, smul_zero]
  · simp only [hist_update hn, if_neg hv, sum_const_zero]

end Center


section Correction

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def κ (d : ℕ) : ℝ := (3 - (d : ℝ)) / 4

def direct (D : E) (Z : Fin d → E) (i : Fin d) := D + ∑ k ∈ Iio i, Z k

def corrected (D : E) (Z : Fin d → E) (i : Fin d) :=
  direct D Z i - κ d • (D - Z i)

theorem reversal_sum (d : ℕ) :
    ∑ i : Fin d, (((d : ℝ)-1)/2 - i.val) = 0 := by
  let f (i : Fin d) := ((d : ℝ)-1)/2 - i.val
  have he (i : Fin d) : f (Fin.revPerm i) = -f i := by
    have ha : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = d := by
      exact_mod_cast (show i.rev.val + i.val + 1 = d by rw [Fin.val_rev]; omega)
    change ((d : ℝ)-1)/2 - i.rev.val = -(((d : ℝ)-1)/2 - i.val)
    linarith only [ha]
  have hr := Equiv.sum_comp (Fin.revPerm (n := d)) f
  simp_rw [he, sum_neg_distrib] at hr
  change (∑ i, f i) = 0
  linarith only [hr]

/-- Before averaging, each row splits into a multiple of the parent and
a sum involving only differences from the critical sign-reversed value. -/
theorem corrected_split (D : E) (Z : Fin d → E) (i : Fin d) :
    corrected D Z i =
      (((d : ℝ)-1)/2 - i.val) • D +
      ((∑ k ∈ Iio i, (Z k + D)) + κ d • (Z i + D)) := by
  rw [corrected, direct, sum_add_distrib, sum_const, Fin.card_Iio, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_add, sub_smul]
  have he : ((d : ℝ)-1)/2 = 1 - κ d - κ d := by unfold κ; ring
  rw [he, sub_smul, sub_smul, one_smul]
  abel

theorem mean_corrected (D : E) (Z : Fin d → E) :
    average (corrected D Z) =
      average (fun i => (∑ k ∈ Iio i, (Z k + D)) + κ d • (Z i + D)) := by
  unfold average
  simp_rw [corrected_split]
  rw [sum_add_distrib, ← sum_smul, reversal_sum, zero_smul, zero_add]

theorem norm_corrected (D : E) (Z : Fin d → E) {M : ℝ}
    (hD : ‖D‖ ≤ M) (hZ : ∀ i, ‖Z i‖ ≤ M) (i : Fin d) :
    ‖corrected D Z i‖ ≤ ((d : ℝ) + 2 * |κ d|) * M := by
  have hprev : ‖∑ k ∈ Iio i, Z k‖ ≤ (i.val : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, Fin.card_Iio, nsmul_eq_mul] using
      (sum_le_sum (s := Iio i) fun k _ => hZ k)
  have h : ‖direct D Z i‖ ≤ (d : ℝ) * M := by
    have hi : 1 + (i.val : ℝ) ≤ d := by exact_mod_cast (show 1 + i.val ≤ d by omega)
    refine (norm_add_le _ _).trans ((add_le_add hD hprev).trans ?_)
    simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right hi ((norm_nonneg _).trans hD)
  unfold corrected
  refine (norm_sub_le _ _).trans ((add_le_add h
    (show ‖κ d • (D - Z i)‖ ≤ |κ d| * (M + M) from ?_)).trans_eq ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hD (hZ i))) (abs_nonneg _)
  ring


/-- U17 controls Z i + D on ordinary rows. The raw coefficient below
is the exact average number of earlier positions, plus |κ|. -/
theorem norm_average_corrected (hd : 1 ≤ d) (D : E) (Z : Fin d → E)
    {B : ℝ} (hb : ∀ i, ‖Z i + D‖ ≤ B) :
    ‖average (corrected D Z)‖ ≤ (((d : ℝ)-1)/2 + |κ d|) * B := by
  have hsum := reversal_sum d
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sub_eq_zero] at hsum
  have hstep (i : Fin d) :
      ‖(∑ k ∈ Iio i, (Z k + D)) + κ d • (Z i + D)‖ ≤
          i.val * B + |κ d| * B := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      simpa only [sum_const, Fin.card_Iio, nsmul_eq_mul] using
        (sum_le_sum (s := Iio i) fun k _ => hb k)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  rw [mean_corrected, average, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)⁻¹)]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => hstep i)) (by positivity : 0 ≤ (d : ℝ)⁻¹)).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, ← hsum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc, ← mul_add, inv_mul_cancel_left₀ hd', ← add_mul]

/-- This maximum exists even for d=0. -/
def radius (D : E) (Z : Fin d → E) : ℝ :=
  (insert ‖D‖ (univ.image fun i => ‖Z i‖)).sup' (insert_nonempty _ _) id

omit [InnerProductSpace ℝ E] in
theorem radius_le {D : E} {Z : Fin d → E} {B : ℝ} :
    radius D Z ≤ B ↔ ‖D‖ ≤ B ∧ ∀ i, ‖Z i‖ ≤ B := by
  simp [radius, sup'_le_iff]

omit [InnerProductSpace ℝ E] in
theorem norm_parent (D : E) (Z : Fin d → E) : ‖D‖ ≤ radius D Z :=
  (radius_le.mp (le_refl (radius D Z))).1

omit [InnerProductSpace ℝ E] in
theorem norm_child (D : E) (Z : Fin d → E) (i : Fin d) : ‖Z i‖ ≤ radius D Z :=
  (radius_le.mp (le_refl (radius D Z))).2 i

omit [InnerProductSpace ℝ E] in
theorem radius_nonneg (D : E) (Z : Fin d → E) : 0 ≤ radius D Z :=
  (norm_nonneg _).trans (norm_parent D Z)

end Correction

section Calendar

open scoped Classical

variable {d L : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support gate is at the current prefix, not its next child. -/
def positivePrefix (ν : Word d L → ℝ) (n : ℕ) (w : Word d L) : Prop :=
  ∃ v, 0 < ν v ∧ hist n v = hist n w

def activeRows (ν : Word d L → ℝ) (D : ℕ → Word d L → E)
    (Z : ℕ → Word d L → Fin d → E) (n : ℕ) (w : Word d L) : Fin d → E :=
  if positivePrefix ν n w then corrected (D n w) (Z n w) else 0

theorem positivePrefix_known (ν : Word d L → ℝ) (n : ℕ) :
    Known (hist n) (positivePrefix ν n) := by
  intro w v h
  simp only [positivePrefix, h]

theorem activeRows_known (ν : Word d L → ℝ) {D : ℕ → Word d L → E}
    {Z : ℕ → Word d L → Fin d → E} {n : ℕ}
    (hD : Known (hist n) (D n)) (hZ : Known (hist n) (Z n)) :
    Known (hist n) (activeRows ν D Z n) := by
  intro w v h
  simp only [activeRows, positivePrefix_known ν n w v h, hD w v h, hZ w v h]

/-- The charge of the last departure is not an end-of-word zero:
the endpoint D L is evaluated on the fully advanced residual. -/
theorem calendar_split (ν : Word d L → ℝ) (D : ℕ → Word d L → E)
    (Z : ℕ → Word d L → Fin d → E) (pay : ℕ → Word d L → E)
    (w : Word d L) (hw : 0 < ν w)
    (he : ∀ n (hn : n < L), Z n w (w ⟨n,hn⟩) = D (n+1) w)
    (hp : ∀ n (hn : n < L), pay n w = direct (D n w) (Z n w) (w ⟨n,hn⟩)) :
    ∑ n ∈ range L, pay n w =
      (∑ n ∈ range L, centered (activeRows ν D Z) n w) +
      (∑ n ∈ range L, average (activeRows ν D Z n w)) + κ d • (D 0 w - D L w) := by
  have hstep (n : ℕ) (hn : n ∈ range L) :
      pay n w = centered (activeRows ν D Z) n w + average (activeRows ν D Z n w) +
        κ d • (D n w - D (n+1) w) := by
    have h := mem_range.mp hn
    have hx : positivePrefix ν n w := ⟨w,hw,rfl⟩
    rw [hp n h, centered, dif_pos h, sub_add_cancel, activeRows, if_pos hx,
      corrected, he n h, sub_add_cancel]
  rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib, ← smul_sum,
    sum_range_sub' (fun n => D n w)]

theorem boundary_cost (D : ℕ → E) (Z : ℕ → Fin d → E)
    (M : ℕ → ℝ) (w : Word d L)
    (he : ∀ n (hn : n < L), Z n (w ⟨n,hn⟩) = D (n+1))
    (hD : ∀ n < L, ‖D n‖ ≤ M n) (hZ : ∀ n < L, ∀ i, ‖Z n i‖ ≤ M n) :
    ‖κ d • (D 0 - D L)‖^2 ≤ 4 * (κ d)^2 * ∑ n ∈ range L, (M n)^2 := by
  cases L with
  | zero => simp
  | succ k =>
    have hk : k < k+1 := Nat.lt_succ_self k
    have h0 := hD 0 (Nat.succ_pos k)
    have h1 : ‖D (k+1)‖ ≤ M k := (he k hk) ▸ hZ k hk (w ⟨k,hk⟩)
    have hm (n : ℕ) (hn : n < k+1) :
        (M n)^2 ≤ ∑ t ∈ range (k+1), (M t)^2 :=
      single_le_sum (f := fun t => (M t)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hn)
    have hx := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add h0 h1)) 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx.trans (by
      nlinarith only [sq_nonneg (M 0 - M k), hm 0 (Nat.succ_pos k), hm k hk])) (sq_nonneg _)

end Calendar

section Physical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)
  (s : HState V d) (t : ℕ) (r : Fin (PortNumbering.padExp t))
  (σ : P.Sd s t) (j : Fin (cells r))
  (good : ∀ i, NomBlocks P s t r i → Prop) [∀ i, DecidablePred (good i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The clock is the number of actual slots, excluding deterministic stays. -/
abbrev length {t : ℕ} (r : Fin (PortNumbering.padExp t)) (j : Fin (cells r)) :=
  live t (origin r j) (2^(r.val+1))


open scoped Classical in
/-- The whole true calendar, not a stopped virtual branch. The support
gate is predictable. The raw mean still sees all slots, independently
of the next slot's ability to survive. -/
theorem centered_test (hd : 1 ≤ d) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hK : ξ ≤ cellKernel P s t r σ j)
    (hpass : ξ ≤ screenMass (rawBlocks P s t r) good j)
    (D : ℕ → Draw d t r j → E) (Z : ℕ → Draw d t r j → Fin d → E)
    (hknown : ∀ n < length r j, Known (hist n) (D n) ∧ Known (hist n) (Z n)) :
    let ν := tilted P s t r σ j good
    ∑ w, ν w * ‖∑ n ∈ range (length r j), centered (activeRows ν D Z) n w‖ ^ 2 ≤
      (2 + 16 * PrefixDensity.width η ((ξ^2)⁻¹)) *
        ∑ n ∈ range (length r j), ∑ w,
          (ν w + η * slotMass w) *
          (2 * (((d : ℝ) + 2 * |κ d|) * radius (D n w) (Z n w))) ^ 2 := by
  let ν := tilted P s t r σ j good
  let L := length r j
  let g := activeRows ν D Z
  let m := fun n (w : Draw d t r j) => ((d : ℝ) + 2 * |κ d|) * radius (D n w) (Z n w)
  have hdom := (transport P s t r σ j good hd hξ hK hpass).1
  have hρ : ∀ w : Draw d t r j, 0 ≤ slotMass w := fun _ =>
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
  have hg : ∀ n < L, Known (hist n) (g n) := fun n hn =>
    activeRows_known ν (hknown n hn).1 (hknown n hn).2
  have hm : ∀ n < L, Known (hist n) (fun w => 2 * m n w) := by
    intro n hn w v he
    simp only [m, (hknown n hn).1 w v he, (hknown n hn).2 w v he]
  have hb (n : ℕ) (hn : n < L) (w : Draw d t r j) (_ : n < L) :
      ‖centered g n w‖ ≤ 2 * m n w := by
    rw [centered, dif_pos hn]
    refine center_bound hd ?_ _
    intro i
    by_cases h : positivePrefix ν n w
    · simp only [g, activeRows, if_pos h]
      exact norm_corrected _ _ (norm_parent _ _) (norm_child _ _) i
    simp only [g, activeRows, if_neg h, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (radius_nonneg _ _)
  have ha := stopped_telescope hη hρ (fun w => (hdom w).1) (by positivity : 0 ≤ (ξ^2)⁻¹)
    (fun w => (hdom w).2) L hist (fun _ => L) (centered g) (fun n w => 2 * m n w)
    (fun n _ => hist_refines n) (fun _ _ _ _ _ => Iff.rfl)
    (fun n hn => centered_known hn (hg n hn)) hm
    (fun n hn w _ => centered_atom hd hn (hg n hn) w) hb
  have hx (w : Draw d t r j) :
      (∑ n ∈ range L, if n < L then centered g n w else 0) = ∑ n ∈ range L, centered g n w :=
    sum_congr rfl fun n hn => if_pos (mem_range.mp hn)
  simp_rw [hx] at ha
  refine ha.trans_eq (congrArg (_ * ·) (sum_congr rfl fun n hn => ?_))
  simp only [if_pos (mem_range.mp hn), m]

end Physical

end CriticalCounting.ForecastLayers.Dyadic.RawWord
