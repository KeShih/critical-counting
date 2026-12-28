import CritFPTAS.UADATCounter
import CritFPTAS.AHCounter

/-!
# APPROXHYP node T5 (MASK): the rounded mask `M_T` as a counter reading

Design: `formalization/reports/APPROXHYP-design.md` §1.4 F5, §2.4 T5, §6.5 ("What is new and what is
reused", R6: UADAT's `counter_monoGauge` already covers `M_T`).

Sources:

* `proof/pivots.md:106` ((V8), §3): "At each pivot round up `∑_{x∈N[v_i]}(E_Gσ_x − p₀)²` to a
  multiple of `1/(n+1)`, and put `M_T` equal to the indicator that the rounded sum along the path is
  at most `T = C L_s`."
* `proof/pivots.md:115`: "It can be represented at polynomial gauge by a counter with states from
  zero to `⌊(n+1)T⌋`, translating by the rounded vertex cost in mesh units and dropping states when
  the threshold is exceeded. The translations have norm one, and the terminal sum costs at most the
  square root of the number of states. These costs need only exist in the witness, and their shifts
  use the current letter."
* `proof/static.md:5–8`: `𝒴 = ∑_{i=1}^t ∑_{v∈N[v_i]} y(v)²` over the **departed** pivots
  `v_1, …, v_t` (so the sum runs over the departures, as `liveSumN` does).
* `proof/readout.md:133`: "Append the rounded mask as in (V8)."

## Definitions

The vertex cost `c(v) = ∑_{x ∈ N[v]} (E_G σ_x − p₀)²` is node D5 (it needs the Gibbs marginals) and
is **not** defined here: the mask is defined for an arbitrary `cost : V → ℝ`, to be instantiated by
D5.  `maskInc` is the rounded cost `⌈(n+1) c(cur)⌉` in mesh units at a live departure,
`maskSum = liveSumN maskInc` the rounded path cost in mesh units (live departures only; it does not
move at dead histories, like every table reading), and `maskT` the indicator
`maskSum/(n+1) ≤ T` of the source.

## What is reused and what is new

**Reused:** `DirectedProblem.counter_monoGauge` (`UADATCounter.lean`; ball-local translation counter,
monomial gauge `‖φ‖₂`), `DirectedProblem.liveSumN`, `InGaugeT.mul_mono` (`UADATTensor.lean`),
`Counter`, `Counter.inPathGauge_val` (`AHCounter.lean`).  As recorded in design §6.5, the mask is an
instance of `counter_monoGauge` (with `φ ≡ 1`, `sc ≡ 1`); this file states that instance.

**New here (frozen):**
* `inMonoGauge_maskT` — the instance: for `T ≥ 0`, `M_T` has monomial gauge `√(⌊(n+1)T⌋ + 1)` on
  `ballRead P R` (any radius).  The new content is the identification of the source's real
  threshold test `maskSum/(n+1) ≤ T` with the integer counter range `maskSum ≤ ⌊(n+1)T⌋`.
* `inGaugeT_mul_maskT` — appending the mask to any reading (`InGaugeT.mul_mono`).
* `inPathGauge_maskT` — the pathwise form on **any** table: the increment is read from the current
  vertex, which every matrix sees, so no ball block is needed (`AHCounter`).
* `sqrt_maskStates_le` — the gauge is `e^{O(L)}` for `T = C_T L`: `√(⌊(n+1) C_T L⌋ + 1) ≤
  e^{(1+C_T) L}`.
-/

namespace CritFPTAS.AH

open Finset

section Defs

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The rounded vertex cost in mesh units `⌈(n+1) c(v)⌉` at the current vertex of a live history
(`0` at a dead history; the raw letter is not used). -/
noncomputable def maskInc (P : DirectedProblem V d) (cost : V → ℝ) (n : ℕ) :
    ∀ t : ℕ, Word d t → Letter d → ℕ :=
  fun _ w _ =>
    match P.run w with
    | some st => ⌈((n : ℝ) + 1) * cost st.cur⌉₊
    | none => 0

/-- The rounded path cost in mesh units: `∑` of `maskInc` over the live departures
(`proof/static.md:5–8`, the departed pivots). -/
noncomputable def maskSum (P : DirectedProblem V d) (cost : V → ℝ) (n : ℕ) : ∀ t : ℕ, Word d t → ℕ :=
  P.liveSumN (maskInc P cost n)

/-- **The rounded mask `M_T`** (`proof/pivots.md:106`): `1` if the rounded path cost
`maskSum/(n+1)` (each vertex cost rounded up to a multiple of `1/(n+1)`) is at most `T`, else `0`. -/
noncomputable def maskT (P : DirectedProblem V d) (cost : V → ℝ) (n : ℕ) (T : ℝ) : Fn d :=
  fun t w => if ((maskSum P cost n t w : ℝ) / ((n : ℝ) + 1) ≤ T) then 1 else 0

end Defs

section Gauge

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **T5: the mask counter** (`proof/pivots.md:115`; instance of UADAT's `counter_monoGauge` with
`K = ⌊(n+1)T⌋`, increments `maskInc`, scalars `1` and terminal weights `1`): for `T ≥ 0` and every
radius `R`, `M_T` is a monomial reading of gauge `√(⌊(n+1)T⌋ + 1)` on `ballRead P R`. -/
theorem inMonoGauge_maskT (P : DirectedProblem V d) (cost : V → ℝ) (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (R : ℕ) :
    InMonoGauge P (PublicTable.ballRead P R) (Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1))
      (maskT P cost n T) := by
  set K := ⌊((n : ℝ) + 1) * T⌋₊ with hK
  have hinc : P.BallLocal R (maskInc P cost n) :=
    ⟨fun _ _ c _ _ => ⌈((n : ℝ) + 1) * cost c⌉₊, fun t w st ℓ hst => by simp [maskInc, hst]⟩
  have hsc : P.BallLocal R (fun _ _ _ => (1 : ℝ)) := ⟨fun _ _ _ _ _ => 1, fun _ _ _ _ _ => rfl⟩
  have h := P.counter_monoGauge R K hinc hsc (fun _ _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ => 1)
  have hsum : Real.sqrt (∑ _k : Fin (K + 1), (1 : ℝ) ^ 2) = Real.sqrt ((K : ℝ) + 1) := by
    simp
  rw [hsum] at h
  obtain ⟨c, g, hc, hg, hf⟩ := h
  refine ⟨c, g, hc, hg, fun t w => ?_⟩
  rw [← hf t w]
  dsimp only
  have hprod : ∀ t (w : Word d t), P.liveProd (fun _ _ _ => (1 : ℝ)) t w = 1 := by
    intro t; induction t with
    | zero => intro w; rfl
    | succ t ih => intro w; simp [DirectedProblem.liveProd, ih]
  rw [hprod, one_mul]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ((maskSum P cost n t w : ℝ) / ((n : ℝ) + 1) ≤ T) ↔
      P.liveSumN (maskInc P cost n) t w ≤ K := by
    rw [div_le_iff₀ hn, hK, Nat.le_floor_iff (by positivity)]
    simp [maskSum, mul_comm]
  unfold maskT
  by_cases h1 : P.liveSumN (maskInc P cost n) t w ≤ K
  · rw [if_pos (key.2 h1), dif_pos h1]
  · rw [if_neg (mt key.1 h1), dif_neg h1]

/-- **T5, appending the mask** (`proof/readout.md:133`, "Append the rounded mask as in (V8)"): a
function of gauge `N` on `𝔗`, times `M_T`, has gauge `N √(⌊(n+1)T⌋ + 1)` on
`𝔗.append (ballRead P R)` (UADAT's `InGaugeT.mul_mono`).

**Not on the RD11 path** (statement review of §6.6, item 3): `readTable` is not of the form
`𝔗.append (ballRead P R)`; RD11 uses the pathwise form `inPathGauge_maskT`, which holds on every
table. -/
theorem inGaugeT_mul_maskT (P : DirectedProblem V d) {𝔗 : PublicTable V d} {N : ℝ} {f : Fn d}
    (hf : InGaugeT P 𝔗 N f) (cost : V → ℝ) (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (R : ℕ) :
    InGaugeT P (𝔗.append (PublicTable.ballRead P R))
      (N * Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1))
      (fun t w => f t w * maskT P cost n T t w) := by
  exact hf.mul_mono (inMonoGauge_maskT P cost n hT R)

omit [Fintype V] in
/-- **T5, pathwise form on any table** (`proof/pivots.md:115`, "their shifts use the current
letter"): the increment depends only on the current vertex, which every matrix sees, so for
`T ≥ 0` the mask has real path gauge `√(⌊(n+1)T⌋ + 1)` on **every** table (`AHCounter`, R6). -/
theorem inPathGauge_maskT (P : DirectedProblem V d) (𝔗 : PublicTable V d) (cost : V → ℝ) (n : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    InPathGauge ℝ P 𝔗 (Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1))
      (fun t w _ => maskT P cost n T t w) := by
  classical
  set K := ⌊((n : ℝ) + 1) * T⌋₊ with hK
  set inc : V → ℕ := fun c => ⌈((n : ℝ) + 1) * cost c⌉₊ with hinc
  let C : Counter V d 𝔗.k ℝ :=
    { K := K + 1
      init := ⟨0, Nat.succ_pos K⟩
      step := fun _ _ c _ _ s =>
        if h : (s : ℕ) + inc c < K + 1 then some ⟨s + inc c, h⟩ else none
      step_inj := by
        intro t p c ℓ o s s' r h1 h2
        by_cases ha : (s : ℕ) + inc c < K + 1
        · by_cases hb : (s' : ℕ) + inc c < K + 1
          · rw [dif_pos ha] at h1
            rw [dif_pos hb] at h2
            have e := (Option.some.inj h1).trans (Option.some.inj h2).symm
            have e' := congrArg Fin.val e
            simp only at e'
            exact Fin.ext (by omega)
          · rw [dif_neg hb] at h2
            exact absurd h2 (by simp)
        · rw [dif_neg ha] at h1
          exact absurd h1 (by simp)
      coef := fun _ _ _ _ _ _ => 1
      coef_le := fun _ _ _ _ _ _ => by simp }
  have hrun : ∀ t (w : Word d t) (D : Fin t → Fin 𝔗.k → List V),
      C.run P t w D = if h : maskSum P cost n t w < K + 1 then
        some (⟨maskSum P cost n t w, h⟩, 1) else none := by
    intro t
    induction t with
    | zero => intro w D; simp [Counter.run, maskSum, DirectedProblem.liveSumN, C]
    | succ t ih =>
      intro w D
      have hms : maskSum P cost n (t + 1) w = maskSum P cost n t (Fin.tail w) +
          (match P.run (Fin.tail w) with
            | some st => inc st.cur
            | none => 0) := by
        simp only [maskSum, DirectedProblem.liveSumN]
        rcases hst : P.run (Fin.tail w) with _ | st
        · simp
        · simp [hst, maskInc, hinc]
      rw [Counter.run, ih (Fin.tail w) (Fin.tail D)]
      by_cases h1 : maskSum P cost n t (Fin.tail w) < K + 1
      · rw [dif_pos h1]
        rcases hst : P.run (Fin.tail w) with _ | st
        · simp only
          rw [hms, hst]
          simp [h1]
        · simp only
          rw [hms, hst]
          simp only [C]
          by_cases h2 : maskSum P cost n t (Fin.tail w) + inc st.cur < K + 1
          · rw [dif_pos h2, dif_pos h2]
            simp
          · rw [dif_neg h2, dif_neg h2]
            simp
      · rw [dif_neg h1]
        rw [dif_neg (by rw [hms]; omega)]
  have h := C.inPathGauge_val P (fun _ => 1)
  have hs : Real.sqrt (∑ _s : Fin C.K, ‖(1:ℝ)‖ ^ 2) = Real.sqrt ((K : ℝ) + 1) := by
    simp [C]
  rw [hs] at h
  refine h.congr fun t w D => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ((maskSum P cost n t w : ℝ) / ((n : ℝ) + 1) ≤ T) ↔
      maskSum P cost n t w < K + 1 := by
    rw [div_le_iff₀ hn, Nat.lt_succ_iff, hK, Nat.le_floor_iff (by positivity), mul_comm]
  unfold Counter.val maskT
  rw [hrun t w D]
  by_cases h1 : maskSum P cost n t w < K + 1
  · rw [if_pos (key.2 h1), dif_pos h1]
    simp
  · rw [if_neg (mt key.1 h1), dif_neg h1]

end Gauge

/-- **T5: the mask gauge is `e^{O(L)}`** (`proof/pivots.md:115`, "at polynomial gauge"; V3 §3.6,
"`M_T` counter `√((n+1)T+1)`"): for `T = C_T L` with `C_T ≥ 0` and `s ∈ (0, 1/2)`,
`√(⌊(n+1) T⌋ + 1) ≤ e^{(1 + C_T) L}`. -/
theorem sqrt_maskStates_le {CT : ℝ} (hCT : 0 ≤ CT) (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    Real.sqrt ((⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) + 1) ≤ gaugeExp (1 + CT) n s := by
  have hL : 0 < scaleL n s := by
    unfold scaleL
    apply Real.log_pos
    rw [one_lt_div hs0]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : 0 ≤ ((n : ℝ) + 1) * (CT * scaleL n s) := by positivity
  have hfl : (⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * (CT * scaleL n s) :=
    Nat.floor_le hx0
  have heL : (n : ℝ) + 1 ≤ Real.exp (scaleL n s) := by
    unfold scaleL
    rw [Real.exp_log (by positivity)]
    rw [le_div_iff₀ hs0]
    nlinarith
  have hec : 1 + CT * scaleL n s ≤ Real.exp (CT * scaleL n s) := by
    linarith [Real.add_one_le_exp (CT * scaleL n s)]
  have hx1 : (1 : ℝ) ≤ (⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  calc Real.sqrt ((⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) + 1)
      ≤ (⌊((n : ℝ) + 1) * (CT * scaleL n s)⌋₊ : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
    _ ≤ ((n : ℝ) + 1) * (1 + CT * scaleL n s) := by nlinarith
    _ ≤ Real.exp (scaleL n s) * Real.exp (CT * scaleL n s) :=
        mul_le_mul heL hec (by positivity) (Real.exp_pos _).le
    _ = gaugeExp (1 + CT) n s := by
        unfold gaugeExp
        rw [← Real.exp_add]
        ring_nf

end CritFPTAS.AH
