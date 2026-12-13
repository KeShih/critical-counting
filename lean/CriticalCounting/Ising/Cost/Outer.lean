import CriticalCounting.Ising.Cost.RunQ
import CriticalCounting.Ising.Cost.Guards
import CriticalCounting.Ising.Cost.Params
import CriticalCounting.Ising.SpineFinite
import CriticalCounting.Ising.SpineCountBits

/-!
# Cost of the outer Ising algorithm, with the coefficient oracle as a monadic parameter

Paper (Theorem 1): "For zero-field Ising with rational signed edge parameters `|t_e| ≤ 1/d` …
has a deterministic FPTAS", and (§1.4) "These are all polynomial-cost operations for
`K = O_Δ(log(n/ε))`".

The accuracy theorem `Spine.Plan.ArrayInput.onArray_correct` (`Ising/SpineFinite.lean`) concerns
`onArray rows Δ tol = evaluate l r q Δ tol`, which tests the guards and runs
`count = runQ (component …) K univ (enumeration v Δ)` with `K = depth (Δ-1) (vΔ) ε ρ` and the
per-coefficient oracle `component … η` at `η = localError K (vΔ) ε ρ`.

This module gives the monadic mirrors `countM`, `evaluateM`, `onArrayM`. The oracle is a
**monadic parameter** `orcM tbl η W x j : TimeM ℚ` (it receives the slot table `tbl` computed by
the guards; nothing forces a callback to use it), subject only to the *value* hypothesis
`(orcM tbl₀ η W x j).val = component … η … W x j` at the true table `tbl₀`.

Main results.
* `evaluateM_val`, `onArrayM_val`: the values are exactly `evaluate`/`onArray`; hence
  `onArrayM_correct` is `onArray_correct` for the monadic value.
* `evaluateM_time_le`, `onArrayM_time_le`:
  `time ≤ evalBound v b Δ ε q + oracleTime (orcM tbl₀ η₀) K₀ univ (enumeration v Δ)`,
  where `oracleTime` is the total time of the oracle calls over the *actual* query list
  `queries univ (enumeration v Δ)`, which has exactly `v·Δ` entries (`queries_length`), each
  queried at the `K₀` orders `1..K₀`.
  `evalBound` is an explicit expression (all pieces are `def`s in `Ising/Cost/`):
  guards `O(b² + b·log(bvΔ))`, parameters (polynomial in `log v, log Δ, sizeQ ε` and `R_Δ`),
  enumeration `O(vΔ log²(vΔ))`, and the outer product
  `runBound K₀ (portEq v Δ) (vΔ) (vΔ) (vΔ) (size A) (size B)`
  `= vΔ·((K₀+2)(2(vΔ+1)(2K₀·size A + K₀ + size B + 4) + 1)² + vΔ·portEq v Δ + 1) + 1`,
  where `A = ∏_{k<K₀} orderCap Δ (vΔ) q η₀ k` and `B = 4^K₀·tiltDen(Δ)^K₀` are the existing
  output caps of the oracle (`SpineCountBits.actual_order`); `K₀ ≤ (Δ-1)(depthSize + 1)`
  (`Kpar_le`), i.e. `K₀ = O_Δ(log(vΔ) + sizeQ ε)`.
  No lemma bounds `size A` (whose `orderCap` factors contain `(…)^(4^k)`) by the input size, so
  `evalBound` is an explicit expression, not a proved polynomial.

Deviations.
* `evaluateM` branches on certified Booleans computed by charged comparisons; it does not short
  circuit inside `allL`. The guard `fits` is decided from the tabulated slots.
* `univ : Finset (Fin v × Fin Δ)` is charged `vΔ + 1` (building the list), and `Finset.erase`
  `|U|·portEq v Δ + 1`.
* The oracle's own cost is a parameter: nothing here bounds `orcM`, and `OracleValue` constrains
  only values (a zero-cost callback returning `component` satisfies it). No monadic mirror of
  `SpineEndpoint.oracle`/`layerEval` exists yet.

Review note (adversarial referee, 2026-12-13: values sound; time bound correct in the declared
model; callback time unconstrained). In the declared bit-cost model of `TimeM.lean`, `onArrayM`
returns exactly `onArray` (hence `onArrayM_correct`) for every callback whose values equal
`Plan.component`, and its charged time is at most `evalBound n b Δ tol q` plus the time the
callback itself charges on its `v·Δ` query pairs × `K` orders. Not proved: any bound on the
callback's time (no monadic coefficient oracle exists), a polynomial bound on `evalBound` (no
bound on `size capA`), an input-size convention (`n` enters as a number; with `n` in binary and
few rows `evalBound` is exponential in the encoding, so `n` must be counted in unary), and any
total running time or FPTAS. Tariffs are declared assumptions, not machine facts; the production
of `List.finRange`, `List.range`, `ends` and `k+1` is not charged (dominated by charged work);
there is no separate rejected-input cost theorem. The integrator repaired the proof of
`countM_val` (one lemma per `simp` call, to avoid a kernel deterministic timeout); statements
unchanged.
-/

namespace CriticalCounting.Ising.Cost
open TimeM Finset
open CriticalCounting.Ising.Spine.Plan
open CriticalCounting.Ising.Spine.Plan.ArrayInput

/-! ## Ports, enumeration -/

/-- Cost of one equality test of two ports `Fin v × Fin Δ` (two natural comparisons). -/
def portEq (v Δ : ℕ) : ℕ := 2 * Nat.size v + 2 * Nat.size Δ + 2

/-- Monadic `enumeration v Δ` (one division with remainder per port). -/
def enumM (v Δ : ℕ) : TimeM (List (Fin v × Fin Δ)) :=
  mapL (fun k : Fin (v * Δ) => charge (finProdFinEquiv.symm k)
    ((Nat.size (v * Δ) + Nat.size Δ + 1) ^ 2)) (List.finRange (v * Δ))

theorem enumM_val (v Δ : ℕ) : (enumM v Δ).val = enumeration v Δ := by
  simp [enumM, enumeration, List.ofFn_eq_map]

def enumBound (v Δ : ℕ) : ℕ := v * Δ * (Nat.size (v * Δ) + Nat.size Δ + 1) ^ 2 + v * Δ + 1

theorem enumM_time (v Δ : ℕ) : (enumM v Δ).time = enumBound v Δ := by
  simp [enumM, mapL_time, enumBound, List.sum_replicate]

theorem enumeration_length (v Δ : ℕ) : (enumeration v Δ).length = v * Δ := by
  simp [enumeration]

/-- Building `univ : Finset (Fin v × Fin Δ)`. -/
def univM (v Δ : ℕ) : TimeM (Finset (Fin v × Fin Δ)) := charge univ (v * Δ + 1)

theorem card_ports (v Δ : ℕ) : Fintype.card (Fin v × Fin Δ) = v * Δ := by simp

/-! ## The counting product -/

/-- The truncation depth used by `count`, written with `v·Δ` ports. -/
def Kpar (v Δ : ℕ) (ε : ℚ) : ℕ := depth (Δ - 1) (v * Δ) ε (ratioQ Δ)

/-- The local oracle tolerance used by `count`. -/
def etaPar (v Δ : ℕ) (ε : ℚ) : ℚ := localError (Kpar v Δ ε) (v * Δ) ε (ratioQ Δ)

theorem Kpar_le (v Δ : ℕ) (ε : ℚ) :
    Kpar v Δ ε ≤ (Δ - 1) * (depthSize (Δ - 1) (v * Δ) ε (ratioQ Δ) + 1) :=
  depth_le _ _ _ _

/-- Monadic `count`, the oracle being a monadic parameter indexed by the tolerance. -/
def countM (v Δ : ℕ) (ε : ℚ)
    (orcM : ℚ → Finset (Fin v × Fin Δ) → Fin v × Fin Δ → ℕ → TimeM ℚ) : TimeM ℚ := do
  let n ← mulN v Δ
  let c ← ltN 0 (v * Δ)
  if c then
    let ρ ← ratioM Δ
    let d ← subN Δ 1
    let K ← depthM d n ε ρ
    let η ← localErrorM K n ε ρ
    let dom ← enumM v Δ
    let U ← univM v Δ
    runQM (orcM η) K (portEq v Δ) U dom
  else charge 1 1

section CountVal

variable {v b Δ : ℕ} (l r : Fin b → Fin v) (q : Fin b → ℚ) (pf ps : Fin b → Fin Δ)
  (hinj : Function.Injective ((PortEvents.RationalPort.FiniteGraph.graph l r q).endPort pf ps))
  (h3 : 3 ≤ Δ)

theorem component_congr {η η' : ℚ} (he : 0 < η) (he' : 0 < η') (h : η = η') :
    component l r q pf ps hinj h3 η he = component l r q pf ps hinj h3 η' he' := by
  subst h; rfl

theorem countM_val (ε : ℚ) (hε : 0 < ε)
    (orcM : ℚ → Finset (Fin v × Fin Δ) → Fin v × Fin Δ → ℕ → TimeM ℚ)
    (horc : ∀ η (he : 0 < η) W x j, (orcM η W x j).val = component l r q pf ps hinj h3 η he W x j) :
    (countM v Δ ε orcM).val = count l r q pf ps hinj h3 ε hε := by
  have hN := card_ports v Δ
  unfold count
  simp only [countM, val_bind, mulN, val_charge]
  by_cases hn : 0 < v * Δ
  · have hn' : 0 < Fintype.card (Fin v × Fin Δ) := by rw [hN]; exact hn
    rw [dif_pos hn']
    rw [if_pos (show (ltN 0 (v * Δ)).val = true from decide_eq_true hn)]
    -- One lemma per `simp` call: a single combined call produces a term on which the kernel
    -- times out (checked 2026-12-13).
    simp only [val_bind, val_charge]
    simp only [ratioM_val]
    simp only [subN]
    simp only [univM]
    simp only [val_bind, val_charge]
    rw [depthM_val, localErrorM_val, enumM_val, runQM_val]
    have he : 0 < localError (depth (Δ - 1) (v * Δ) ε (ratioQ Δ)) (v * Δ) ε (ratioQ Δ) :=
      localError_pos _ hn hε (ratioQ_pos h3)
    have hf : (fun W x k => (orcM (localError (depth (Δ - 1) (v * Δ) ε (ratioQ Δ)) (v * Δ) ε
        (ratioQ Δ)) W x k).val) = component l r q pf ps hinj h3
        (localError (depth (Δ - 1) (Fintype.card (Fin v × Fin Δ)) ε (ratioQ Δ))
          (Fintype.card (Fin v × Fin Δ)) ε (ratioQ Δ))
        (localError_pos _ hn' hε (ratioQ_pos h3)) := by
      funext W x k
      rw [horc _ he]
      exact congrFun (congrFun (congrFun (component_congr l r q pf ps hinj h3 he _
        (by rw [hN])) W) x) k
    have hK : depth (Δ - 1) (v * Δ) ε (ratioQ Δ) =
        depth (Δ - 1) (Fintype.card (Fin v × Fin Δ)) ε (ratioQ Δ) := by rw [hN]
    rw [hf, hK]
  · have hn' : ¬ 0 < Fintype.card (Fin v × Fin Δ) := by rw [hN]; exact hn
    rw [dif_neg hn']
    simp only [ltN_val, hn, decide_false, Bool.false_eq_true, ↓reduceIte, val_charge]

end CountVal

/-- Arithmetic and bookkeeping cost of `countM` outside the oracle calls. -/
def countBound (v Δ : ℕ) (ε : ℚ) (A B : ℕ) : ℕ :=
  (Nat.size v + Nat.size Δ + 1) ^ 2 + (Nat.size (v * Δ) + 1) + ratioBound Δ + (Nat.size Δ + 2) +
    depthBound (Δ - 1) (v * Δ) ε (ratioQ Δ) + localBound (Kpar v Δ ε) (v * Δ) ε (ratioQ Δ) +
    enumBound v Δ + (v * Δ + 1) +
    runBound (Kpar v Δ ε) (portEq v Δ) (v * Δ) (v * Δ) (v * Δ) (Nat.size A) (Nat.size B)

theorem countM_time_le (v Δ : ℕ) (ε : ℚ)
    (orcM : ℚ → Finset (Fin v × Fin Δ) → Fin v × Fin Δ → ℕ → TimeM ℚ) (A B : ℕ)
    (hcap : ∀ W x, x ∈ W → ∀ k < Kpar v Δ ε,
      RunCost.Price (orcM (etaPar v Δ ε) W x (k+1)).val A (B:ℝ)) :
    (countM v Δ ε orcM).time ≤ countBound v Δ ε A B +
      oracleTime (orcM (etaPar v Δ ε)) (Kpar v Δ ε) univ (enumeration v Δ) := by
  have hr := ratioM_time_le Δ
  have hd := depthM_time_le (Δ - 1) (v * Δ) ε (ratioQ Δ)
  have hl := (localErrorM_time_le (Kpar v Δ ε) (v * Δ) ε (ratioQ Δ)).1
  have hrun := (runQM_time_le (orcM (etaPar v Δ ε)) (Kpar v Δ ε) (portEq v Δ) hcap univ
    (enumeration v Δ) (enumeration_nd v Δ) (fun x _ => mem_univ x) (v * Δ) (v * Δ)
    (enumeration_length v Δ).le (by simp)).1
  rw [enumeration_length] at hrun
  have e1 : Nat.size 0 = 0 := by decide
  have e2 : Nat.size 1 = 1 := size_one
  simp only [countM, time_bind, val_bind, mulN, ltN_val, ltN_time, val_charge, time_charge,
    sizeN, e1]
  by_cases hn : 0 < v * Δ
  · simp only [hn, decide_true, ↓reduceIte]
    simp only [time_bind, val_bind, time_charge, val_charge, ratioM_val, depthM_val,
      localErrorM_val, enumM_val, subN, univM, sizeN, e2]
    rw [enumM_time]
    unfold countBound etaPar at *
    unfold Kpar at *
    omega
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, time_charge]
    unfold countBound
    omega

/-! ## The array-level evaluator -/

section Evaluate

variable {v b : ℕ} (l r : Fin b → Fin v) (Δ : ℕ) (ε : ℚ)

/-- The slot table handed to the oracle. -/
def table₀ : List ℕ := (ends b).map (slot l r)

theorem table₀_def : table₀ l r = (ends b).map (slot l r) := rfl

/-- Monadic `ArrayInput.evaluate`; the oracle receives the computed slot table. -/
def evaluateM
    (orcM : List ℕ → ℚ → Finset (Fin v × Fin Δ) → Fin v × Fin Δ → ℕ → TimeM ℚ) : TimeM ℚ := do
  let c3 ← leN 3 Δ
  if c3 then
    let cε ← ltQ 0 ε
    if cε then
      let t ← tableM l r
      let ok ← checkM Δ t
      if ok then countM v Δ ε (orcM t) else pure 0
    else pure 0
  else pure 0

/-- The value hypothesis on the oracle: at the true table it returns `component`. -/
def OracleValue (q : Fin b → ℚ)
    (orcM : List ℕ → ℚ → Finset (Fin v × Fin Δ) → Fin v × Fin Δ → ℕ → TimeM ℚ) : Prop :=
  ∀ (h3 : 3 ≤ Δ) (ok : fits l r Δ) (η : ℚ) (he : 0 < η) W x j,
    (orcM (table₀ l r) η W x j).val =
      component l r q (left l r ok) (right l r ok) (injective l r q ok) h3 η he W x j

variable (q : Fin b → ℚ)
  (orcM : List ℕ → ℚ → Finset (Fin v × Fin Δ) → Fin v × Fin Δ → ℕ → TimeM ℚ)

theorem evaluateM_val (horc : OracleValue l r Δ q orcM) :
    (evaluateM l r Δ ε orcM).val = evaluate l r q Δ ε := by
  unfold evaluate evaluateM
  simp only [val_bind, leN_val, ltQ_val, tableM_val, checkM_val]
  by_cases h3 : 3 ≤ Δ
  · simp only [h3, ↓reduceDIte, decide_true, ↓reduceIte, val_bind, ltQ_val, tableM_val,
      checkM_val]
    by_cases hp : 0 < ε
    · simp only [hp, ↓reduceDIte, decide_true, ↓reduceIte, val_bind, tableM_val, checkM_val]
      by_cases ok : fits l r Δ
      · simp only [ok, ↓reduceDIte, decide_true, ↓reduceIte]
        exact countM_val l r q (left l r ok) (right l r ok) (injective l r q ok) h3 ε hp _
          (fun η he W x j => horc h3 ok η he W x j)
      · simp only [ok, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, val_pure]
    · simp only [hp, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, val_pure]
  · simp only [h3, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte, val_pure]

/-- The uniform clearing cap for every oracle value at the actual parameters. -/
def capA (v Δ : ℕ) (ε : ℚ) {b : ℕ} (q : Fin b → ℚ) : ℕ :=
  ∏ k ∈ range (Kpar v Δ ε), RunCost.orderCap Δ (v * Δ) q (etaPar v Δ ε) k

/-- The uniform magnitude cap. -/
def capB (v Δ : ℕ) (ε : ℚ) : ℕ := 4 ^ Kpar v Δ ε * tiltDen Δ ^ Kpar v Δ ε

theorem orderCap_pos (N : ℕ) (η : ℚ) (k : ℕ) : 0 < RunCost.orderCap Δ N q η k := by
  unfold RunCost.orderCap Output.cap Output.slab CriticalCounting.Ising.Spine.PacketQ.signScale
  have h1 : 0 < max 1 (N * countMain Δ k N (tiltDen Δ) (requested η) *
      CriticalCounting.Ising.Spine.PathPay.scale Δ
        (CriticalCounting.Ising.Spine.Physical.Rational.capIndex k N (tiltDen Δ) (requested η))) :=
    lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have h2 : 0 < CriticalCounting.Integration.TapeInt.den q := by
    unfold CriticalCounting.Integration.TapeInt.den
    exact prod_pos (fun i _ => (q i).den_pos)
  positivity

theorem orderLimit_le {K k : ℕ} (hk : k < K) :
    RunCost.orderLimit Δ k ≤ ((4 ^ K * tiltDen Δ ^ K : ℕ) : ℝ) := by
  unfold RunCost.orderLimit Output.sizeLimit
  have hX : (1:ℝ) ≤ (tiltDen Δ : ℝ) := by exact_mod_cast tiltDen_pos Δ
  have e : |(((1 / (tiltDen Δ : ℚ))⁻¹ : ℚ) : ℝ)| = (tiltDen Δ : ℝ) := by
    rw [one_div, inv_inv, Rat.cast_natCast, abs_of_nonneg (by positivity)]
  rw [e]
  push_cast
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk.le) (pow_le_pow_right₀ hX hk)
    (by positivity) (by positivity)

theorem caps (horc : OracleValue l r Δ q orcM) (h3 : 3 ≤ Δ) (hε : 0 < ε) (ok : fits l r Δ) :
    ∀ W x, x ∈ W → ∀ k < Kpar v Δ ε,
      RunCost.Price (orcM (table₀ l r) (etaPar v Δ ε) W x (k+1)).val (capA v Δ ε q) (capB v Δ ε : ℝ) := by
  intro W x _ k hk
  have hN := card_ports v Δ
  have hn : 0 < v * Δ := by rw [← hN]; exact Fintype.card_pos_iff.mpr ⟨x⟩
  have he : 0 < etaPar v Δ ε := localError_pos _ hn hε (ratioQ_pos h3)
  rw [horc h3 ok _ he]
  have h := RunCost.actual_order l r q (left l r ok) (right l r ok) (injective l r q ok) h3
    (etaPar v Δ ε) he W x k
  rw [hN] at h
  refine price_bound (price_mono h ?_) (orderLimit_le Δ hk)
  exact Nat.le_of_dvd (prod_pos (fun j _ => orderCap_pos Δ q _ _ j))
    (dvd_prod_of_mem _ (mem_range.mpr hk))

/-- The explicit bound outside the oracle calls. -/
def evalBound (v b Δ : ℕ) (ε : ℚ) (q : Fin b → ℚ) : ℕ :=
  (Nat.size 3 + Nat.size Δ + 1) + (sizeQ 0 + sizeQ ε + 1) ^ 2 + tableBound b v + checkBound b Δ +
    countBound v Δ ε (capA v Δ ε q) (capB v Δ ε)

theorem evaluateM_time_le (horc : OracleValue l r Δ q orcM) :
    (evaluateM l r Δ ε orcM).time ≤ evalBound v b Δ ε q +
      oracleTime (orcM (table₀ l r) (etaPar v Δ ε)) (Kpar v Δ ε) univ (enumeration v Δ) := by
  have ht := tableM_time_le l r
  have hc := checkM_time_le l r Δ
  unfold evaluateM evalBound
  simp only [time_bind, val_bind, leN_val, leN_time, sizeN]
  by_cases h3 : 3 ≤ Δ
  · simp only [h3, decide_true, ↓reduceIte, time_bind, val_bind, ltQ_val, ltQ_time]
    by_cases hp : 0 < ε
    · simp only [hp, decide_true, ↓reduceIte, time_bind, val_bind, tableM_val, checkM_val]
      by_cases ok : fits l r Δ
      · simp only [ok, decide_true, ↓reduceIte]
        have hk := countM_time_le v Δ ε (orcM (table₀ l r)) (capA v Δ ε q) (capB v Δ ε)
          (caps l r Δ ε q orcM horc h3 hp ok)
        rw [← table₀_def] at hc ⊢
        omega
      · simp only [ok, decide_false, Bool.false_eq_true, ↓reduceIte, time_pure]
        omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, time_pure]
      omega
  · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, time_pure]
    omega

end Evaluate

/-! ## Raw arrays -/

section Arrays

variable {n : ℕ} (rows : Array (Fin n × Fin n × ℚ)) (bound : ℕ) (tol : ℚ)

/-- The endpoint and weight arrays of `onArray`. -/
def rowsL : Fin rows.size → Fin n := fun i => rows[i].1
def rowsR : Fin rows.size → Fin n := fun i => rows[i].2.1
def rowsQ : Fin rows.size → ℚ := fun i => rows[i].2.2

/-- Monadic `onArray`: reading `rows[i]` costs `i + 1`. -/
def onArrayM
    (orcM : List ℕ → ℚ → Finset (Fin n × Fin bound) → Fin n × Fin bound → ℕ → TimeM ℚ) : TimeM ℚ :=
  evaluateM (rowsL rows) (rowsR rows) bound tol orcM

variable (orcM : List ℕ → ℚ → Finset (Fin n × Fin bound) → Fin n × Fin bound → ℕ → TimeM ℚ)
  (horc : OracleValue (rowsL rows) (rowsR rows) bound (rowsQ rows) orcM)

include horc in
theorem onArrayM_val : (onArrayM rows bound tol orcM).val = onArray rows bound tol :=
  evaluateM_val (rowsL rows) (rowsR rows) bound tol (rowsQ rows) orcM horc

include horc in
/-- `onArray_correct` for the value of the monadic program. -/
theorem onArrayM_correct (h3 : 3 ≤ bound) (hpos : 0 < tol) (hsmall : tol ≤ 1)
    (hne : ∀ i : Fin rows.size, rows[i].1 ≠ rows[i].2.1)
    (hu : Function.Injective (fun i : Fin rows.size => s(rows[i].1,rows[i].2.1)))
    (degree : ∀ x, (incident (b := rows.size)
      (fun i => rows[i].1) (fun i => rows[i].2.1) x).card ≤ bound)
    (hweight : ∀ i : Fin rows.size, |rows[i].2.2| ≤ 1 / ((bound:ℚ)-1)) :
    0 < (onArrayM rows bound tol orcM).val ∧
    |Real.log ((onArrayM rows bound tol orcM).val : ℝ) -
      Real.log (PortEvents.RationalPort.FiniteGraph.graph (b := rows.size)
        (fun i => rows[i].1) (fun i => rows[i].2.1) (fun i => rows[i].2.2)).Z| ≤ (tol:ℝ) := by
  rw [onArrayM_val rows bound tol orcM horc]
  exact onArray_correct rows bound tol h3 hpos hsmall hne hu degree hweight

include horc in
theorem onArrayM_time_le :
    (onArrayM rows bound tol orcM).time ≤ evalBound n rows.size bound tol (rowsQ rows) +
      oracleTime (orcM (table₀ (rowsL rows) (rowsR rows)) (etaPar n bound tol)) (Kpar n bound tol)
        univ (enumeration n bound) :=
  evaluateM_time_le (rowsL rows) (rowsR rows) bound tol (rowsQ rows) orcM horc

end Arrays

/-- The oracle is called on exactly `v·Δ` residual/port pairs, at `K` orders each. -/
theorem queries_length (v Δ : ℕ) :
    (queries (univ : Finset (Fin v × Fin Δ)) (enumeration v Δ)).length = v * Δ := by
  rw [length_queries, enumeration_length]

end CriticalCounting.Ising.Cost
