import CriticalCounting.Walks.Prop31.Sec8.HoloSecant
import CriticalCounting.Walks.Prop31.Sec8.HoloK
import CriticalCounting.Walks.Prop31.Sec8.HoloTD

/-!
# Sec8/HoloChord: analytic inputs for the chord rows (B3 S8.3(g), S8.7 (pert))

Lane L8 (analytic inputs of §8). Paper (§8, "Comparing two recursions", tex 624):

> Until the two fixed deletion rules disagree, let `J` indicate that the varying vacancies `U` block
> the parent, and write `f = 1 − J²` so the derivative in the mask vanishes at zero. … Conditions
> (eq:row)–(eq:car) hold with `B² = B_0² + J`, by the analytic observation with offsets
> `y_i − y_*, y'_i − y_*, J`.

and (tex 623) "`1 − b̄ + max_i |1 − b_i|² ≲ B_0²` by smoothness and maximality of `b̄` at
neutrality". B3 S8.7 (pert), with review item m3 (the `J`-tube is about `[0,1]`).

Inputs: `N = 2d + 1` complex variables `ζ = (y_1..y_d, y'_1..y'_d, J)` (`iy k = k`,
`iy' k = d + k`, `iJ = 2d`), real box `[0,2]^{2d} × [0,1]` (`loCh`, `hiCh`).

* `kch d i ζ = (1 − J²) b_i(y, y')` (complex `bC`); `kch_ofReal`: at real points it is the real
  chord coefficient `(1 − J²) secant y y' i` of `Chord.lean` (`CmpData.Kch`);
* `UCh d` (open), `polyRect loCh hiCh (rCh d) ⊆ UCh d`, `analyticOnNhd_kch`;
* `chordTD`: constant neutral point `nCh = (y_* 𝟏, y_* 𝟏, 0)`, offsets `ζ_l − nCh_l`, `v_l = e_l`;
* `kch_nCh`: base value `1` (`b_i(y_*𝟏, y_*𝟏) = a_i(y_*𝟏) = 1`);
* `fderiv_kbar_nCh` (**S8.7(B)**): the slot mean `κ̄ = d⁻¹ Σ_i κ_i` has zero complex derivative at
  `nCh` — real local maximum (`(1 − J²) b̄ ≤ b̄ ≤ 1` near neutrality, `mean_secant_bounds`,
  `0 < y_* < 2`) plus `fderiv_eq_zero_of_real_max`;
* **`chord_AOIn`**: `∃ M, AOIn loCh hiCh (rCh d) (chordTD hd) (UCh d) kch M 1 0 0`
  (`l = 0`, `C = 0`).

## Deviations

* The offsets are all `2d+1` coordinates `ζ_l − nCh_l` with unit directions (B3: the same list).
* `l = 0`, `C = 0`: the mean derivative vanishes exactly (stronger than `O(Cl)`).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord

variable {d : ℕ}

/-! ### Coordinates `(y, y', J)` -/

/-- Index of `y_k`. -/
def iy (k : Fin d) : Fin (2 * d + 1) := ⟨k.1, by have := k.2; omega⟩
/-- Index of `y'_k`. -/
def iy' (k : Fin d) : Fin (2 * d + 1) := ⟨d + k.1, by have := k.2; omega⟩
/-- Index of `J`. -/
def iJ (d : ℕ) : Fin (2 * d + 1) := ⟨2 * d, by omega⟩

lemma iy_lt (k : Fin d) : ((iy k : Fin (2 * d + 1)) : ℕ) < 2 * d := by
  simp only [iy]; have := k.2; omega
lemma iy'_lt (k : Fin d) : ((iy' k : Fin (2 * d + 1)) : ℕ) < 2 * d := by
  simp only [iy']; have := k.2; omega
lemma iJ_not_lt : ¬ ((iJ d : ℕ) < 2 * d) := by simp [iJ]

/-- The `y`-tuple of `ζ`. -/
def yOf (ζ : Fin (2 * d + 1) → ℂ) : Fin d → ℂ := fun k => ζ (iy k)
/-- The `y'`-tuple of `ζ`. -/
def y'Of (ζ : Fin (2 * d + 1) → ℂ) : Fin d → ℂ := fun k => ζ (iy' k)

/-- `ζ ↦ (y, y')` as a continuous linear map. -/
def PyL (d : ℕ) : (Fin (2 * d + 1) → ℂ) →L[ℂ] PP d :=
  (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (iy k)).prod
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (iy' k))

lemma PyL_apply (ζ : Fin (2 * d + 1) → ℂ) : PyL d ζ = (yOf ζ, y'Of ζ) := by
  ext k <;> simp [PyL, yOf, y'Of]

/-- **The chord row** `κ_i(ζ) = (1 − J²) b_i(y, y')`. -/
def kch (d : ℕ) (i : Fin d) (ζ : Fin (2 * d + 1) → ℂ) : ℂ :=
  (1 - ζ (iJ d) ^ 2) * bC d (yOf ζ) (y'Of ζ) i

/-- Box: lower ends. -/
def loCh (d : ℕ) : Fin (2 * d + 1) → ℝ := fun _ => 0
/-- Box: upper ends (`2` for angles, `1` for `J`). -/
def hiCh (d : ℕ) : Fin (2 * d + 1) → ℝ := fun l => if (l : ℕ) < 2 * d then 2 else 1
/-- The real neutral point `(y_* 𝟏, y_* 𝟏, 0)`. -/
def aCh (d : ℕ) : Fin (2 * d + 1) → ℝ := fun l => if (l : ℕ) < 2 * d then yStar d else 0
/-- The neutral point as a complex point. -/
def nCh (d : ℕ) : Fin (2 * d + 1) → ℂ := ofRealV (aCh d)
/-- The open domain. -/
def UCh (d : ℕ) : Set (Fin (2 * d + 1) → ℂ) := PyL d ⁻¹' (OS d ×ˢ OS d)
/-- The fixed tube width. -/
def rCh (d : ℕ) : ℝ := r1 d / 2

lemma rCh_pos (d : ℕ) : 0 < rCh d := by unfold rCh; have := r1_pos d; positivity

lemma isOpen_UCh (d : ℕ) : IsOpen (UCh d) :=
  ((isOpen_OS d).prod (isOpen_OS d)).preimage (PyL d).continuous

lemma loCh_le_hiCh (d : ℕ) : ∀ l, loCh d l ≤ hiCh d l := fun l => by
  unfold loCh hiCh; split_ifs <;> norm_num

lemma polyRect_sub_UCh (d : ℕ) : polyRect (loCh d) (hiCh d) (rCh d) ⊆ UCh d := by
  intro ζ hζ
  have hr := r1_pos d
  have key : ∀ l : Fin (2 * d + 1), (l : ℕ) < 2 * d →
      (0 : ℝ) - r1 d < (ζ l).re ∧ (ζ l).re < 2 + r1 d ∧ -r1 d < (ζ l).im ∧
        (ζ l).im < r1 d := by
    intro l hl
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hζ l
    simp only [loCh, hiCh, if_pos hl, rCh] at a1 a2 a3 a4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  show PyL d ζ ∈ OS d ×ˢ OS d
  rw [PyL_apply, Set.mem_prod]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [yOf, lo0, hi2]; exact key (iy k) (iy_lt k)
  · simp only [y'Of, lo0, hi2]; exact key (iy' k) (iy'_lt k)

lemma differentiableOn_kch (i : Fin d) : DifferentiableOn ℂ (kch d i) (UCh d) := by
  have hb' : DifferentiableOn ℂ ((fun p : PP d => bC d p.1 p.2 i) ∘ PyL d) (UCh d) :=
    (differentiableOn_bC d i).comp (PyL d).differentiableOn fun ζ hζ => hζ
  have e : (fun ζ => bC d (yOf ζ) (y'Of ζ) i) = (fun p : PP d => bC d p.1 p.2 i) ∘ PyL d := by
    funext ζ; simp only [Function.comp, PyL_apply]
  have hb : DifferentiableOn ℂ (fun ζ => bC d (yOf ζ) (y'Of ζ) i) (UCh d) := by
    rw [e]; exact hb'
  have hJ : Differentiable ℂ (fun ζ : Fin (2 * d + 1) → ℂ => 1 - ζ (iJ d) ^ 2) := by fun_prop
  exact hJ.differentiableOn.mul hb

lemma analyticOnNhd_kch (i : Fin d) : AnalyticOnNhd ℂ (kch d i) (UCh d) :=
  analyticOnNhd_of_differentiableOn (isOpen_UCh d) (differentiableOn_kch i)

/-- **Real agreement of the chord row.** -/
theorem kch_ofReal (x : Fin (2 * d + 1) → ℝ) (i : Fin d) :
    kch d i (ofRealV x) = (((1 - x (iJ d) ^ 2) *
      RealPair.secant (fun k => x (iy k)) (fun k => x (iy' k)) i : ℝ) : ℂ) := by
  have e1 : yOf (ofRealV x) = ofRealV (fun k => x (iy k)) := rfl
  have e2 : y'Of (ofRealV x) = ofRealV (fun k => x (iy' k)) := rfl
  rw [kch, e1, e2, bC_ofReal]
  simp only [ofRealV]
  push_cast; ring

/-! ### Neutral values -/

lemma yStar_lt_two (hd : 2 ≤ d) : yStar d < 2 := by
  have h := angF_mem_Ico hd (fun _ : Fin d => yStar d)
  rw [angF_yStar hd] at h
  exact h.2

lemma slope_neutral (hd : 2 ≤ d) (i : Fin d) :
    AngularLoss.slope (fun _ : Fin d => yStar d) i = 1 := by
  unfold AngularLoss.slope
  rw [angF_yStar hd, mul_assoc, ← sq, tanh_yStar_sq hd]
  field_simp [(Sec8.d_pos hd).ne']

lemma secant_neutral (hd : 2 ≤ d) (i : Fin d) :
    RealPair.secant (fun _ : Fin d => yStar d) (fun _ => yStar d) i = 1 := by
  rw [secant_self, slope_neutral hd]

lemma aCh_iy (k : Fin d) : aCh d (iy k) = yStar d := by simp [aCh, iy_lt k]
lemma aCh_iy' (k : Fin d) : aCh d (iy' k) = yStar d := by simp [aCh, iy'_lt k]
lemma aCh_iJ : aCh d (iJ d) = 0 := by simp [aCh, iJ_not_lt]

lemma kch_nCh (hd : 2 ≤ d) (i : Fin d) : kch d i (nCh d) = 1 := by
  rw [nCh, kch_ofReal]
  have e1 : (fun k => aCh d (iy k)) = fun _ => yStar d := funext aCh_iy
  have e2 : (fun k => aCh d (iy' k)) = fun _ => yStar d := funext aCh_iy'
  rw [e1, e2, secant_neutral hd, aCh_iJ]
  norm_num

lemma aCh_mem (hd : 2 ≤ d) : ∀ l, aCh d l ∈ Icc (loCh d l) (hiCh d l) := fun l => by
  unfold aCh loCh hiCh
  split_ifs
  · exact yStar_mem hd
  · norm_num

lemma nCh_mem (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r) : nCh d ∈ polyRect (loCh d) (hiCh d) r :=
  ofRealV_mem (aCh_mem hd) hr

/-- The Taylor data of the chord rows. -/
def chordTD (hd : 2 ≤ d) : TaylorData (loCh d) (hiCh d) (rCh d) (2 * d + 1) :=
  constTD _ _ _ (nCh d) (nCh_mem hd (by have := rCh_pos d; positivity))

lemma nCh_mem_UCh (hd : 2 ≤ d) : nCh d ∈ UCh d :=
  polyRect_sub_UCh d (nCh_mem hd (rCh_pos d).le)

/-! ### S8.7(B): the slot mean has zero derivative at neutrality -/

/-- The real slot mean `(1 − J²) b̄(y, y')`. -/
def gCh (d : ℕ) (x : Fin (2 * d + 1) → ℝ) : ℝ :=
  (1 - x (iJ d) ^ 2) * slotAvg (RealPair.secant (fun k => x (iy k)) (fun k => x (iy' k)))

lemma kbar_ofReal (x : Fin (2 * d + 1) → ℝ) :
    (d : ℂ)⁻¹ * ∑ i, kch d i (ofRealV x) = (gCh d x : ℂ) := by
  simp_rw [kch_ofReal]
  rw [gCh, slotAvg]
  push_cast
  rw [← Finset.mul_sum]
  ring

lemma isLocalMax_gCh (hd : 2 ≤ d) : IsLocalMax (gCh d) (aCh d) := by
  have hy := yStar_pos hd
  have hy2 := yStar_lt_two hd
  set ε := min (yStar d) (2 - yStar d) with hεdef
  have hε : 0 < ε := lt_min hy (by linarith)
  have hε1 : ε ≤ yStar d := min_le_left _ _
  have hε2 : ε ≤ 2 - yStar d := min_le_right _ _
  have hga : gCh d (aCh d) = 1 := by
    have e1 : (fun k => aCh d (iy k)) = fun _ => yStar d := funext aCh_iy
    have e2 : (fun k => aCh d (iy' k)) = fun _ => yStar d := funext aCh_iy'
    rw [gCh, e1, e2, aCh_iJ]
    have e3 : RealPair.secant (fun _ : Fin d => yStar d) (fun _ => yStar d) = fun _ => 1 :=
      funext (secant_neutral hd)
    rw [e3, slotAvg_const hd]
    norm_num
  filter_upwards [Metric.ball_mem_nhds (aCh d) hε] with x hx
  rw [hga]
  have hco : ∀ l, |x l - aCh d l| < ε := fun l =>
    lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist x (aCh d) l) hx
  have hbox : Box (fun k => x (iy k)) := fun k => by
    have := hco (iy k)
    rw [aCh_iy, abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hbox' : Box (fun k => x (iy' k)) := fun k => by
    have := hco (iy' k)
    rw [aCh_iy', abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hb0 := slotAvg_secant_nonneg hd hbox hbox'
  have hb1 := (mean_secant_bounds hd (fun k => x (iy k)) (fun k => x (iy' k))).1
  have hJ : 0 ≤ x (iJ d) ^ 2 := sq_nonneg _
  show (1 - x (iJ d) ^ 2) *
    slotAvg (RealPair.secant (fun k => x (iy k)) (fun k => x (iy' k))) ≤ 1
  nlinarith

lemma differentiableAt_kch (hd : 2 ≤ d) (i : Fin d) : DifferentiableAt ℂ (kch d i) (nCh d) :=
  (differentiableOn_kch i).differentiableAt ((isOpen_UCh d).mem_nhds (nCh_mem_UCh hd))

/-- **S8.7(B)**: `D κ̄ (nCh) = 0` for `κ̄ = d⁻¹ Σ_i (1 − J²) b_i`. -/
theorem fderiv_kbar_nCh (hd : 2 ≤ d) :
    fderiv ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, kch d i y) (nCh d) = 0 := by
  have hdiff : DifferentiableAt ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, kch d i y) (nCh d) := by
    have hs : HasFDerivAt (fun y => ∑ i, kch d i y)
        (∑ i, fderiv ℂ (kch d i) (nCh d)) (nCh d) :=
      HasFDerivAt.fun_sum fun i _ => (differentiableAt_kch hd i).hasFDerivAt
    exact (hs.const_mul _).differentiableAt
  exact fderiv_eq_zero_of_real_max (a := aCh d) hdiff
    (Filter.Eventually.of_forall fun x => kbar_ofReal x) (isLocalMax_gCh hd)

lemma sum_fderiv_kch (hd : 2 ≤ d) : ∑ i, fderiv ℂ (kch d i) (nCh d) = 0 := by
  have hs : HasFDerivAt (fun y => ∑ i, kch d i y)
      (∑ i, fderiv ℂ (kch d i) (nCh d)) (nCh d) :=
    HasFDerivAt.fun_sum fun i _ => (differentiableAt_kch hd i).hasFDerivAt
  have h := (hs.const_mul ((d : ℂ)⁻¹)).fderiv
  rw [fderiv_kbar_nCh hd] at h
  have hd0 : ((d : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact (smul_eq_zero.mp h.symm).resolve_left hd0

/-- Finitely many functions continuous on a compact set have a common bound. -/
lemma exists_bound_fin {N : ℕ} {S : Set (Fin N → ℂ)} (hS : IsCompact S)
    (f : Fin d → (Fin N → ℂ) → ℂ) (hf : ∀ i, ContinuousOn (f i) S) :
    ∃ M, ∀ i, ∀ ζ ∈ S, ‖f i ζ‖ ≤ M := by
  choose K hK using fun i => hS.exists_bound_of_continuousOn (hf i)
  refine ⟨∑ i, |K i|, fun i ζ hζ => (hK i ζ hζ).trans ?_⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- **Analytic inputs of the chord rows (S8.3(g) + S8.7(pert)).** -/
theorem chord_AOIn (hd : 2 ≤ d) :
    ∃ M, AOIn (loCh d) (hiCh d) (rCh d) (chordTD hd) (UCh d) (fun i => kch d i) M
      (fun _ => 1) 0 0 := by
  obtain ⟨M, hM⟩ := exists_bound_fin (isCompact_polyRect (loCh d) (hiCh d) (rCh d))
    (fun i => kch d i) fun i => (differentiableOn_kch i).continuousOn.mono (polyRect_sub_UCh d)
  refine ⟨M, ⟨rCh_pos d, isOpen_UCh d, polyRect_sub_UCh d, fun i => analyticOnNhd_kch i, hM,
    fun i ζ _ => kch_nCh hd i, fun j => (l1n_single j).le, le_rfl, le_rfl, fun j ζ _ => ?_⟩⟩
  show ‖fderiv ℂ (fun y => (d : ℂ)⁻¹ * ∑ i, kch d i y) (nCh d) (Pi.single j 1)‖ ≤ 0 * 0
  rw [fderiv_kbar_nCh hd]
  simp

end CriticalCounting.Walks.Prop31.Sec8.Holo
