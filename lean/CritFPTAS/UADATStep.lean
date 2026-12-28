import CritFPTAS.UADATLocal
import CritFPTAS.ScaleDampLemmas

/-!
# UA-DA-T, part 2: the step ratio `ρ = b/g` of `D/U` (algorithm.md §3, scale.md §6)

Sources (verbatim):

* `proof/algorithm.md` §3: "Moreover, `D/U` is a product of known local factors … The absolute log
  increment of `D/U` is at most a constant times the increment of `H`."
* `proof/scale.md` §6: "At a live prefix, `J_N ≤ J_s^b`. … Consequently `|log D_t^*| ≤ C R_t`, while
  `U_t ≤ e^{-bR_t/2}`."

With `b = tableFactor tab` (HYP-M) and `g = dampStep D⁺ rb bexp` (scale.md (11)) the multiplier
`D/U = Dw b / Dw g` is the product `Dw ρ` of the step ratios `ρ = b/g` (`Dw_dampRatio`).

**Refinement of the source (recorded in UADA-design.md §2).**  The source's `H` is
`Σ 1{failure possible in the next N moves} + log U^{-1}`; we use the damping charge
`R_t = Σ_{s<t} (D⁺(v_s) + J^b_s)` of scale.md (11) (`dampCharge`), which controls `log U^{-1}` from
both sides (`dampU_bounds`) and dominates the window indicators (`close_le_bareClose`), and has the
fixed exponential moment of HYP-M (`DampedMoments`, second clause).  For a damping exponent with
`Cb ≤ 2^bexp` every single step ratio is at least one (`dampRatio_one_le`: on a far row `b = 1 ≥ g`,
on a close row `J^b = 1` so `g ≤ 2^{-bexp} ≤ Cb⁻¹ ≤ b`), so the log-counter of `D/U` is
nondecreasing; and `log(D/U) ≤ C₁ R` with `C₁ = log Cb + bexp log 2` (`log_Dw_dampRatio_le`).
-/

namespace CritFPTAS

open Finset

/-- The step ratio `ρ = b / g`. -/
noncomputable def dampRatio {d : ℕ} (b g : Factor d) : Factor d := fun t w ℓ => b t w ℓ / g t w ℓ

/-- `Dw (b/g) = Dw b / Dw g`. -/
theorem Dw_dampRatio {d : ℕ} (b g : Factor d) :
    ∀ (t : ℕ) (w : Word d t), Dw (dampRatio b g) t w = Dw b t w / Dw g t w
  | 0, _ => by simp [Dw]
  | t + 1, w => by
    simp only [Dw, Dw_dampRatio b g t (Fin.tail w), dampRatio]
    rw [div_mul_div_comm]

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The damping step is positive when `0 ≤ D⁺ ≤ 1`. -/
theorem dampStep_pos (Dp : V → ℝ) (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) (t : ℕ)
    (w : Word d t) (ℓ : Letter d) : 0 < P.dampStep Dp rb bexp t w ℓ := by
  classical
  unfold dampStep
  cases P.run w with
  | none => exact one_pos
  | some st =>
    dsimp only
    have h1 : 0 < 1 - Dp st.cur / 2 := by linarith [(hDp st.cur).2]
    refine mul_pos (pow_pos h1 _) ?_
    split_ifs <;> positivity

/-- **Every step ratio is at least one** (scale.md §6, "At a live prefix, `J_N ≤ J_s^b`"): on a
failed move or a far row `b = 1 ≥ g`; on a close row `J^b_{rb+1} = 1` (`close_le_bareClose`,
`rb ≥ N`), so `g ≤ 2^{-bexp} ≤ Cb⁻¹ ≤ b` as soon as `Cb ≤ 2^bexp`. -/
theorem dampRatio_one_le (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb) (hfar : FarOne hd P Nf (P.tableFactor tab)) (Dp : V → ℝ)
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) {rb : ℕ} (hrb : Nf ≤ rb) {bexp : ℕ}
    (hbexp : Cb ≤ 2 ^ bexp) (t : ℕ) (w : Word d t) (ℓ : Letter d) :
    1 ≤ dampRatio (P.tableFactor tab) (P.dampStep Dp rb bexp) t w ℓ := by
  classical
  have hCb0 : 0 < Cb := by linarith
  have hg := P.dampStep_pos Dp hDp rb bexp t w ℓ
  unfold dampRatio
  rw [one_le_div hg]
  -- the table factor is at least `Cb⁻¹`
  have hbinv : Cb⁻¹ ≤ P.tableFactor tab t w ℓ := by
    have hinv1 : Cb⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCb
    unfold tableFactor
    split
    · split_ifs
      · exact (htab _ _).1
      · exact hinv1
    · exact hinv1
  rcases hrun : P.run w with _ | st
  · -- dead history: both factors are one
    have h1 : P.dampStep Dp rb bexp t w ℓ = 1 := by simp [dampStep, hrun]
    have h2 : P.tableFactor tab t w ℓ = 1 := by simp [tableFactor, hrun]
    rw [h1, h2]
  · have hw : P.live w := by simp [live, hrun]
    have hD := hDp st.cur
    have h1 : (1 - Dp st.cur / 2) ^ bexp ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h1' : 0 ≤ (1 - Dp st.cur / 2) ^ bexp := pow_nonneg (by linarith) _
    have hgdef : P.dampStep Dp rb bexp t w ℓ = (1 - Dp st.cur / 2) ^ bexp *
        (if P.bareClose (rb + 1) w then ((1 : ℝ) / 2) ^ bexp else 1) := by
      simp [dampStep, hrun]
    by_cases hfull : (P.toTree hd).FullR Nf w
    · -- far row: `b = 1 ≥ g`
      rw [hfar t w ℓ hw hfull, hgdef]
      split_ifs
      · have : ((1 : ℝ) / 2) ^ bexp ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      · linarith
    · -- close row: `J^b = 1`, so `g ≤ 2^{-bexp} ≤ Cb⁻¹ ≤ b`
      have hc : P.bareClose (Nf + 1) w := P.close_le_bareClose hd Nf w hw hfull
      have hc' : P.bareClose (rb + 1) w := by
        intro hall
        exact hc (allLive_mono _ (Nf + 1) (rb - Nf) t w
          (by rw [show Nf + 1 + (rb - Nf) = rb + 1 by omega]; exact hall))
      rw [hgdef, if_pos hc']
      have h2 : ((1 : ℝ) / 2) ^ bexp ≤ Cb⁻¹ := by
        rw [div_pow, one_pow, one_div]
        exact inv_anti₀ hCb0 hbexp
      have h3 : 0 ≤ ((1 : ℝ) / 2) ^ bexp := by positivity
      nlinarith

variable [Fintype V]

/-- **`log(D/U) ≤ (log Cb + bexp log 2) R`** on live histories (scale.md §6: `|log D_t| ≤ C R_t`
(`sdl_Dw_bounds`) and `U_t ≥ 2^{-b R_t}` (`dampU_bounds`)). -/
theorem log_Dw_dampRatio_le (hd : 2 ≤ d) {r Nf : ℕ} (tab : LocalTable d r) {Cb : ℝ} (hCb : 1 ≤ Cb)
    (htab : TableBounded tab Cb) (hfar : FarOne hd P Nf (P.tableFactor tab)) (Dp : V → ℝ)
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) {rb : ℕ} (hrb : Nf ≤ rb) (bexp : ℕ) (t : ℕ) (w : Word d t)
    (hw : P.live w) :
    Real.log (Dw (dampRatio (P.tableFactor tab) (P.dampStep Dp rb bexp)) t w) ≤
      (Real.log Cb + bexp * Real.log 2) * P.dampCharge Dp rb t w := by
  have hb := P.sdl_Dw_bounds hd tab hCb htab hfar Dp (fun v => (hDp v).1) hrb t w hw
  obtain ⟨hUl, -⟩ := P.dampU_bounds Dp hDp rb bexp w hw
  have hDb : 0 < Dw (P.tableFactor tab) t w := Dw_pos _ (P.sdl_tableFactor_pos tab hCb htab) t w
  have hU : 0 < P.dampU Dp rb bexp t w :=
    Dw_pos _ (fun t w ℓ => P.dampStep_pos Dp hDp rb bexp t w ℓ) t w
  rw [Dw_dampRatio]
  change Real.log (Dw (P.tableFactor tab) t w / P.dampU Dp rb bexp t w) ≤ _
  rw [Real.log_div hDb.ne' hU.ne']
  have h1 : Real.log (Dw (P.tableFactor tab) t w) ≤ Real.log Cb * P.dampCharge Dp rb t w := by
    have := Real.log_le_log hDb hb.2
    rwa [Real.log_exp] at this
  have h2 : -((bexp : ℝ) * Real.log 2 * P.dampCharge Dp rb t w) ≤ Real.log (P.dampU Dp rb bexp t w) := by
    have hpos : (0 : ℝ) < (1 / 2) ^ ((bexp : ℝ) * P.dampCharge Dp rb t w) := by positivity
    have := Real.log_le_log hpos hUl
    rw [Real.log_rpow (by norm_num)] at this
    have e : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [e] at this
    linarith
  nlinarith

/-- **`D/U` is a product of known local factors** (algorithm.md §3): the step ratio is ball-local
of every radius `R ≥ max (r + 1) 2` with `R ≥ rb + 2`. -/
theorem ballLocal_dampRatio {r : ℕ} (tab : LocalTable d r) (Dp : V → ℝ) {rb bexp R : ℕ}
    (hR1 : r + 1 ≤ R) (hR2 : 2 ≤ R) (hR3 : rb + 2 ≤ R) :
    P.BallLocal R (dampRatio (P.tableFactor tab) (P.dampStep Dp rb bexp)) :=
  BallLocal.map₂ (ballLocal_tableFactor tab hR1 hR2) (ballLocal_dampStep Dp (bexp := bexp) hR3)
    (fun _ _ x y => x / y)

end DirectedProblem

end CritFPTAS
