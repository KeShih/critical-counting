import CritFPTAS.UADATLocal
import CritFPTAS.UADATTensor
import CritFPTAS.UADATCounter
import CritFPTAS.AHProduct

/-!
# APPROXHYP node T4 (U-LOCAL): the damping `U` as a contraction product on a ball read

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F8, §2.4 T4, §4.2 item 18.

Sources:

* `proof/scale.md:258–266` ((11), §6): "`g_s = (1 - D⁺(v_s)/2)^b 2^{-bJ_s^b}`, `U_t = ∏_{s<t} g_s`.
  These factors are positive rationals at most one, known at departure before the order is drawn.
  Only previous departures at bounded distance are needed to evaluate `J_s^b`. Hence `U_t` itself
  is a contact product on the table in (A2)."
* `proof/scale.md:277`: "Increasing `b` further preserves the estimate. Every fixed power needed in
  the other comparisons involving `R_t` can thus be paid by lowering `U_t` with a larger fixed `b`."
* `proof/readout.md:133`: "Append the rounded mask as in (V8), the bounded constant `c_*`, and the
  local contraction `U`."
* `proof/pivots.md:106`: "Take `U` large enough in its damping exponent and radius for all the
  preceding estimates."

## What is reused and what is new

**Reused (UADAT, not restated):** `DirectedProblem.ballLocal_dampStep` (`UADATLocal.lean`): on a live
history the step factor `g_s = dampStep Dp rb bexp` is a fixed function of the time, the incoming
dart and the ball report of any radius `R ≥ rb + 2` (the bare window test `J^b` of `bareClose (rb+1)`
only needs the visited vertices of `B_{rb+1}(cur)`, read from `B_{R}(cur)`).  This is the design's
first sentence of T4.

**New here:**
1. `isTableReading_dampU` — the whole product `U_t = dampU Dp rb bexp` (on **all** histories: at a
   dead prefix `dampStep = 1` and the table step is the identity) is a `1×1` reading of gauge `1` on
   `ballRead P R`; `inMonoGauge_dampU` — the same as a monomial reading (UADAT's `InMonoGauge`),
   so that `inGaugeT_mul_dampU` appends `U` to any reading (UADAT's `InGaugeT.mul_mono`);
   `isPathReading_dampU` — the pathwise form (`AHProduct`) for same-trial products in RD11.
2. Monotonicity (design §4.2 item 18, "decreasing `U` only lowers the left sides"):
   `bareClose_mono` (the window test is monotone in the radius), `dampStep_mem_Icc`,
   `dampStep_antitone` and `dampU_antitone` (the factors and `U` lie in `[0,1]` and decrease when the
   radius `rb` or the exponent `bexp` increases).

The hypothesis `0 ≤ D⁺ ≤ 2` is implied by the damping sandwich (`sdl_sandwich_bounds` gives
`0 ≤ D⁺ ≤ 1`).
-/

namespace CritFPTAS.AH

open Finset

section Mono

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **The bare window test is monotone in the radius** (design §2.4 T4, "Also `bareClose` is
monotone in the radius"; §4.2 item 18): a bare failure possible within `r` moves is possible within
`r' ≥ r` moves. -/
theorem bareClose_mono (P : DirectedProblem V d) {r r' : ℕ} (hr : r ≤ r') {t : ℕ} {w : Word d t}
    (h : P.bareClose r w) : P.bareClose r' w := by
  have key : ∀ (k k' : ℕ), k ≤ k' → ∀ t (w : Word d t), AllLive P.bareLiveP k' t w →
      AllLive P.bareLiveP k t w := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; trivial
    | succ k ih =>
      intro k' hk t w hw
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      intro ℓ
      exact ⟨(hw ℓ).1, ih k'' (by omega) _ _ (hw ℓ).2⟩
  exact fun h' => h (key r r' hr t w h')

/-- **The damping factors are in `[0,1]`** (`proof/scale.md:266`, "positive rationals at most
one"), for `0 ≤ D⁺ ≤ 2`. -/
theorem dampStep_mem_Icc (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) (rb bexp : ℕ) (t : ℕ) (w : Word d t) (ℓ : Letter d) :
    0 ≤ P.dampStep Dp rb bexp t w ℓ ∧ P.dampStep Dp rb bexp t w ℓ ≤ 1 := by
  unfold DirectedProblem.dampStep
  rcases hst : P.run w with _ | st
  · simp
  · simp only
    have h1 : 0 ≤ 1 - Dp st.cur / 2 := by linarith [(hDp st.cur).2]
    have h2 : 1 - Dp st.cur / 2 ≤ 1 := by linarith [(hDp st.cur).1]
    have hp0 := pow_nonneg h1 bexp
    have hp1 := pow_le_one₀ h1 h2 (n := bexp)
    have hq0 : (0:ℝ) ≤ (1/2) ^ bexp := by positivity
    have hq1 : ((1:ℝ)/2) ^ bexp ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    split_ifs
    · exact ⟨mul_nonneg hp0 hq0, by nlinarith⟩
    · exact ⟨by simpa using hp0, by simpa using hp1⟩

/-- **The damping factors decrease in the radius and in the exponent** (`proof/scale.md:277`,
"Increasing `b` further preserves the estimate"; design §4.2 item 18). -/
theorem dampStep_antitone (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb rb' bexp bexp' : ℕ} (hrb : rb ≤ rb') (hb : bexp ≤ bexp')
    (t : ℕ) (w : Word d t) (ℓ : Letter d) :
    P.dampStep Dp rb' bexp' t w ℓ ≤ P.dampStep Dp rb bexp t w ℓ := by
  unfold DirectedProblem.dampStep
  rcases hst : P.run w with _ | st
  · simp
  · simp only
    have h1 : 0 ≤ 1 - Dp st.cur / 2 := by linarith [(hDp st.cur).2]
    have h2 : 1 - Dp st.cur / 2 ≤ 1 := by linarith [(hDp st.cur).1]
    have hxp : (1 - Dp st.cur / 2) ^ bexp' ≤ (1 - Dp st.cur / 2) ^ bexp :=
      pow_le_pow_of_le_one h1 h2 hb
    have hx0 : 0 ≤ (1 - Dp st.cur / 2) ^ bexp' := pow_nonneg h1 _
    have hq : ((1:ℝ)/2) ^ bexp' ≤ (1/2) ^ bexp := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    have hq0 : (0:ℝ) ≤ (1/2) ^ bexp' := by positivity
    have hq1 : ((1:ℝ)/2) ^ bexp' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmono : P.bareClose (rb + 1) w → P.bareClose (rb' + 1) w :=
      bareClose_mono P (by omega)
    by_cases hc : P.bareClose (rb + 1) w
    · rw [if_pos (hmono hc), if_pos hc]
      exact mul_le_mul hxp hq hq0 (pow_nonneg h1 _)
    · rw [if_neg hc, mul_one]
      split_ifs
      · exact (mul_le_of_le_one_right hx0 hq1).trans hxp
      · rw [mul_one]; exact hxp

/-- **`U` lies in `[0,1]` and decreases in the radius and in the exponent** (design §4.2 item 18:
the damping quantifiers `∃ rb₀ ∀ rb ≥ rb₀ ∃ bexp₀ ∀ bexp ≥ bexp₀` of `ApproxHypT` need estimates
that are monotone under decreasing `U`). -/
theorem dampU_antitone (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb rb' bexp bexp' : ℕ} (hrb : rb ≤ rb') (hb : bexp ≤ bexp')
    (t : ℕ) (w : Word d t) :
    0 ≤ P.dampU Dp rb' bexp' t w ∧ P.dampU Dp rb' bexp' t w ≤ P.dampU Dp rb bexp t w ∧
      P.dampU Dp rb bexp t w ≤ 1 := by
  induction t with
  | zero => simp [DirectedProblem.dampU, Dw]
  | succ t ih =>
    obtain ⟨i0, i1, i2⟩ := ih (Fin.tail w)
    simp only [DirectedProblem.dampU, Dw] at i0 i1 i2 ⊢
    obtain ⟨a0, a1⟩ := dampStep_mem_Icc P hDp rb' bexp' t (Fin.tail w) (w 0)
    obtain ⟨b0, b1⟩ := dampStep_mem_Icc P hDp rb bexp t (Fin.tail w) (w 0)
    have hab := dampStep_antitone P hDp hrb hb t (Fin.tail w) (w 0)
    refine ⟨mul_nonneg i0 a0, mul_le_mul i1 hab a0 (i0.trans i1), ?_⟩
    calc _ ≤ 1 * 1 := mul_le_mul i2 b1 b0 zero_le_one
      _ = 1 := one_mul 1

end Mono

section Reading

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The damping step is read from the ball report by a decoder with values in `[0,1]`
(`ballLocal_dampStep`, clamped). -/
theorem exists_dampStep_decoder (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp R : ℕ} (hR : rb + 2 ≤ R) :
    ∃ g : ℕ → Option V → V → Letter d → TrialReport V d → ℝ,
      (∀ t p c ℓ o, 0 ≤ g t p c ℓ o ∧ g t p c ℓ o ≤ 1) ∧
        ∀ t (w : Word d t) (st : WalkState V) ℓ, P.run w = some st →
          P.dampStep Dp rb bexp t w ℓ = g t st.pred st.cur ℓ (P.ballRep R w st.cur) := by
  obtain ⟨f, hf⟩ := P.ballLocal_dampStep Dp (bexp := bexp) hR
  refine ⟨fun t p c ℓ o => max 0 (min 1 (f t p c ℓ o)),
    fun t p c ℓ o => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun t w st ℓ hst => ?_⟩
  have h01 := dampStep_mem_Icc P hDp rb bexp t w ℓ
  have e := hf t w st ℓ hst
  rw [e] at h01 ⊢
  simp only [min_eq_right h01.2, max_eq_right h01.1]

omit [Fintype V] in
/-- `U` is the live product of the damping steps (`dampStep = 1` at dead histories). -/
theorem dampU_eq_liveProd (P : DirectedProblem V d) (Dp : V → ℝ) (rb bexp : ℕ) :
    ∀ t (w : Word d t), P.dampU Dp rb bexp t w = P.liveProd (P.dampStep Dp rb bexp) t w := by
  intro t
  induction t with
  | zero => intro w; rfl
  | succ t ih =>
    intro w
    simp only [DirectedProblem.dampU, Dw, DirectedProblem.liveProd] at ih ⊢
    rw [ih]
    rcases hst : P.run (Fin.tail w) with _ | st
    · simp [DirectedProblem.dampStep, hst]
    · simp

/-- **T4: `U` is a contact product on a ball read** (`proof/scale.md:266`, "Hence `U_t` itself is a
contact product on the table in (A2)"; design §2.4 T4): for `0 ≤ D⁺ ≤ 2` and every radius
`R ≥ rb + 2`, `U_t = dampU Dp rb bexp` is a table reading of `ballRead P R` (space `ℝ`, matrices
`g_s • id` with `g_s` decoded from the ball report by `ballLocal_dampStep`), at every history. -/
theorem isTableReading_dampU (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp R : ℕ} (hR : rb + 2 ≤ R) :
    IsTableReading P (PublicTable.ballRead P R) (P.dampU Dp rb bexp) := by
  obtain ⟨g, hg01, hg⟩ := exists_dampStep_decoder P hDp (bexp := bexp) hR
  refine ⟨ℝ, inferInstance, inferInstance, 1, 1,
    fun t p c ℓ o => g t p c ℓ (o ⟨0, Nat.one_pos⟩) • ContinuousLinearMap.id ℝ ℝ,
    by simp, by simp, fun t p c ℓ o => ?_, fun t w => ?_⟩
  · obtain ⟨h0, h1⟩ := hg01 t p c ℓ (o ⟨0, Nat.one_pos⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc g t p c ℓ (o ⟨0, Nat.one_pos⟩) * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 * 1 :=
          mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · induction t with
    | zero => simp [DirectedProblem.dampU, Dw, tableAgg]
    | succ t ih =>
      have := ih (Fin.tail w)
      simp only [RCLike.inner_apply, conj_trivial, mul_one] at this ⊢
      rw [tableAgg, ← this]
      rcases hst : P.run (Fin.tail w) with _ | st
      · simp [tableStep, hst, DirectedProblem.dampU, Dw, DirectedProblem.dampStep]
      · rw [P.tableStep_ballRead R _ (Fin.tail w) hst (w 0)]
        simp only [DirectedProblem.dampU, Dw, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [hg t (Fin.tail w) st (w 0) hst]
        ring

/-- **T4, monomial form**: `U` is a monomial reading of gauge `1` on `ballRead P R` (`1×1` matrices
`g_s ∈ [0,1]`, `OrthoCols`), the form consumed by UADAT's `InGaugeT.mul_mono`. -/
theorem inMonoGauge_dampU (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp R : ℕ} (hR : rb + 2 ≤ R) :
    InMonoGauge P (PublicTable.ballRead P R) 1 (P.dampU Dp rb bexp) := by
  have hinc : P.BallLocal R (fun (_ : ℕ) (_ : Word d _) (_ : Letter d) => (0 : ℕ)) :=
    ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => rfl⟩
  have hsc : P.BallLocal R (P.dampStep Dp rb bexp) := P.ballLocal_dampStep Dp hR
  have h := P.counter_monoGauge R 0 hinc hsc
    (fun t w ℓ _ => dampStep_mem_Icc P hDp rb bexp t w ℓ) (fun _ => 1)
  have hs : Real.sqrt (∑ _k : Fin (0 + 1), (1 : ℝ) ^ 2) = 1 := by simp
  rw [hs] at h
  obtain ⟨c, g, hc, hg, hf⟩ := h
  refine ⟨c, g, hc, hg, fun t w => ?_⟩
  rw [← hf t w]
  have h0 : ∀ t (w : Word d t),
      P.liveSumN (fun (_ : ℕ) (_ : Word d _) (_ : Letter d) => (0 : ℕ)) t w = 0 := by
    intro t
    induction t with
    | zero => intro w; rfl
    | succ t ih => intro w; simp [DirectedProblem.liveSumN, ih]
  simp only [h0, le_refl, dif_pos, mul_one]
  exact dampU_eq_liveProd P Dp rb bexp t w

/-- **T4, appending `U`** (`proof/readout.md:133`, "Append … the local contraction `U`"): a
function of gauge `N` on any table `𝔗`, times `U`, has gauge `N` on `𝔗.append (ballRead P R)`.

**Not on the RD11 path** (statement review of §6.6, item 3): the ball block here comes last, while
in `readTable = readBase ⊕ dummyTable readBase` the ball block sits inside `readBase`, so no `𝔗`
gives `𝔗.append (ballRead P R) = readTable`.  RD11 uses the pathwise form `isPathReading_dampU`
with `IsPathReading.lift_right/lift_left` and `pathAvg_congr_supp`/`mem_jointSupp_append`. -/
theorem inGaugeT_mul_dampU (P : DirectedProblem V d) {𝔗 : PublicTable V d} {N : ℝ} {f : Fn d}
    (hf : InGaugeT P 𝔗 N f) {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp R : ℕ}
    (hR : rb + 2 ≤ R) :
    InGaugeT P (𝔗.append (PublicTable.ballRead P R)) N
      (fun t w => f t w * P.dampU Dp rb bexp t w) := by
  simpa [mul_one] using hf.mul_mono (inMonoGauge_dampU P hDp (bexp := bexp) hR)

/-- **T4, pathwise form** (restated in the statement review of §6.6, item 1): there is a real path
reading `X` of `ballRead P R` that equals `U_t = dampU Dp rb bexp` at every draw sequence of the
joint support, for same-trial products with the readout factors (`AHProduct`, R1; lift it into an
appended table with `IsPathReading.lift_left/right`, and use `pathAvg_congr_supp` and
`mem_jointSupp_append`).  (The constant path function `fun t w _ => U_t` is **not** a path reading:
off the support, e.g. at the empty draws, the matrices cannot see the ball; review counterexample
`ahm0rev/check/CE1.lean`.) -/
theorem isPathReading_dampU (P : DirectedProblem V d) {Dp : V → ℝ}
    (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 2) {rb bexp R : ℕ} (hR : rb + 2 ≤ R) :
    ∃ X : PathFn V d (PublicTable.ballRead P R).k ℝ,
      IsPathReading ℝ P (PublicTable.ballRead P R) X ∧
        ∀ t (w : Word d t), ∀ D ∈ jointSupp P (PublicTable.ballRead P R) t w,
          X t w D = P.dampU Dp rb bexp t w := by
  obtain ⟨g, hg01, hg⟩ := exists_dampStep_decoder P hDp (bexp := bexp) hR
  set y : LocalScalar V d (PublicTable.ballRead P R).k ℝ :=
    fun t p c ℓ o => g t p c ℓ (o ⟨0, Nat.one_pos⟩) with hy
  refine ⟨pathScalar P (PublicTable.ballRead P R) y,
    isPathReading_pathScalar P _ y fun t p c ℓ o => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hg01 t p c ℓ (o ⟨0, Nat.one_pos⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  · intro t
    induction t with
    | zero => intro w D _; simp [pathScalar, DirectedProblem.dampU, Dw]
    | succ t ih =>
      intro w D hD
      simp only [jointSupp, Fintype.mem_piFinset] at hD
      have hD' : (fun j : Fin t => D j.succ) ∈ jointSupp P (PublicTable.ballRead P R) t
          (Fin.tail w) := by
        simp only [jointSupp, Fintype.mem_piFinset]
        intro j
        exact hD j.succ
      have ih' := ih (Fin.tail w) _ hD'
      simp only [pathScalar] at ih' ⊢
      rw [Fin.prod_univ_succ]
      simp only [stepHist_succ, stepHist_zero]
      have e1 : ∀ j : Fin t, w j.succ = Fin.tail w j := fun j => rfl
      simp only [e1]
      rw [ih']
      simp only [DirectedProblem.dampU, Dw]
      rw [mul_comm]
      congr 1
      have h0 := hD 0
      simp only [stepHist_zero] at h0
      rcases hst : P.run (Fin.tail w) with _ | st
      · simp [stepScalar, hst, DirectedProblem.dampStep]
      · simp only [stepSupp, hst, Fintype.mem_piFinset] at h0
        have hD0 : D 0 = fun _ => (P.gsBall R st.cur).toList := by
          funext i
          have := h0 i
          simpa [PublicTable.ballRead] using this
        simp only [stepScalar, hst]
        rw [hg t (Fin.tail w) st (w 0) hst, hD0, hy]
        rfl

end Reading

/-! ## Glue for the pathwise route (statement review of §6.6, item 1; proved helpers, not frozen) -/

section Glue

variable {V : Type*} [DecidableEq V] {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {P : DirectedProblem V d}

/-- **The draw average sees only the joint support**: path functions that agree on the joint
support have the same draw average. -/
theorem pathAvg_congr_supp {𝔗 : PublicTable V d} {X Y : PathFn V d 𝔗.k 𝕜} {t : ℕ}
    {w : Word d t} (h : ∀ D ∈ jointSupp P 𝔗 t w, X t w D = Y t w D) :
    pathAvg P 𝔗 X t w = pathAvg P 𝔗 Y t w := by
  unfold pathAvg
  exact Finset.sum_congr rfl fun D hD => by rw [h D hD]

/-- **The joint support of an appended table** is the product of the joint supports of the two
blocks (projections by `Fin.castAdd` and `Fin.natAdd`). -/
theorem mem_jointSupp_append {𝔗₁ 𝔗₂ : PublicTable V d} {t : ℕ} {w : Word d t}
    (D : Fin t → Fin (𝔗₁.append 𝔗₂).k → List V) :
    D ∈ jointSupp P (𝔗₁.append 𝔗₂) t w ↔
      (fun j i => D j (Fin.castAdd 𝔗₂.k i)) ∈ jointSupp P 𝔗₁ t w ∧
        (fun j i => D j (Fin.natAdd 𝔗₁.k i)) ∈ jointSupp P 𝔗₂ t w := by
  simp only [jointSupp, Fintype.mem_piFinset]
  constructor
  · intro hD
    exact ⟨fun j => ((mem_stepSupp_append _ _ _).1 (hD j)).1,
      fun j => ((mem_stepSupp_append _ _ _).1 (hD j)).2⟩
  · rintro ⟨h1, h2⟩ j
    exact (mem_stepSupp_append _ _ _).2 ⟨h1 j, h2 j⟩

end Glue

end CritFPTAS.AH
