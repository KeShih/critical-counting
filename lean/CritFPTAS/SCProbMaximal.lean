import CritFPTAS.SCProbKernel
import Mathlib.Data.Real.ConjExponents
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

/-!
# SCPROB: MAXIMAL (finite reverse-martingale `L^s` maximal inequality, doubly stochastic `A`)

Design: `formalization/reports/SCPROB-design.md` §3.1.  Shared node row: SPINCORE-SIMPLIFIED §3.3
"MAXIMAL"; risk register R-12.

## Source (quoted)

`reports/simplify/spincore/G2-transport-positive-large.md` §2.5, S4: "Cuts (P10) proves
‖sup_j (Q*)^jQ^j|h|‖_s ≤ C_s‖h‖_s for the port transition Q by the *same* reverse-martingale
argument. Formalize once, for a doubly stochastic matrix A on a finite set:
‖sup_{k≤K} (Aᵀ)^k A^k |h|‖_s ≤ (s/(s−1))‖h‖_s."  The check (`G2-….check.md`, S4) fixes the
orientation: "The natural statement is ‖sup_k A^k(Aᵀ)^k|h|‖_s ≤ (s/(s−1))‖h‖_s. Applying it to Aᵀ
(also doubly stochastic) gives the analyst's form."

Consumers: (P10) `proof/cuts.md:101` ("The reverse martingale maximal inequality and conditioning
back on the initial dart give ‖sup_j(Q^*)^jQ^j |h|‖_s ≤ C_s‖h‖_s", `s ∈ (1,2)`) and (Q5)
`proof/transport.md:80` ("Apply the reverse martingale maximal inequality and condition back on
X₀ to handle P₀^{2j}", `s = 2, 4`).  (J10) does **not** use it (optional stopping suffices:
`SCProbMart.ost_l2_stop`).

## Proof route (a judgment call, design report §4)

The report suggests "from the weak `maximal_ineq` by layer cake".  We use instead the trajectorial
Doob inequality (Acciaio–Beiglböck–Penkner–Schachermayer–Temme 2013): the deterministic one-step
inequality `doob_step` makes `Ψ = y^s − q x y^{s−1}` (`y` the running maximum, `q = s/(s−1)`) a
supermartingale whenever `x` is a martingale, and Young's inequality (`doob_young`) gives
`E y^s ≤ q^s E x^s`.  No measure theory, no layer cake, no Hölder division.  The reverse
martingale is realized as the forward martingale `x_i = ((Aᵀ)^{K−i} h)(Z_i)` of the `Aᵀ`-chain
`Z` started uniform; "conditioning back" is `chain_back` + `ex_rpow_mul_le`.

## Statements (frozen; status in the design report)

* `doob_step`, `doob_young` — the deterministic inequalities.
* `doob_ls` — Doob's `L^s` maximal inequality in the kernel model, from any prefix.
* `chainK`, `chainX` (definitions); `chainK_isKernel`, `chain_markov`, `chain_stat`, `chain_back`,
  `chain_mart` — the Markov-chain identities.
* `maximal` — the target.

Reused: `ex`, `ex_add` (tower), `ex_congr`, `ex_mono`, `ex_mul_const`, `ex_sum` (old
`HardCore.Walk.Entropy`); `Real.young_inequality_of_nonneg`, `Real.HolderConjugate.conjExponent`,
`Matrix.mulVec_mulVec`, `Matrix.transpose_pow` (Mathlib); `ex_le_of_supermart`, `runMax_*`,
`ex_rpow_mul_le` (`SCProbKernel`).  Negative search: no strong `L^p` Doob inequality in Mathlib at
the pin (only the weak `MeasureTheory.maximal_ineq`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCProb

open Finset Real Matrix
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr ex_mono ex_const ex_mul_const
  ex_sub ex_sum ex_nonneg ex_add)

/-! ## The deterministic inequalities -/

/-- Young's inequality in the form `x y^{s−1} ≤ x^s/s + (s−1)/s · y^s`. -/
theorem young_rpow {s : ℝ} (hs : 1 < s) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ (s - 1) ≤ x ^ s / s + (s - 1) / s * y ^ s := by
  have hc := Real.HolderConjugate.conjExponent hs
  have h := Real.young_inequality_of_nonneg hx (Real.rpow_nonneg hy (s - 1)) hc
  have hs1 : s - 1 ≠ 0 := by linarith
  have e : (y ^ (s - 1)) ^ Real.conjExponent s = y ^ s := by
    rw [← Real.rpow_mul hy, Real.conjExponent]; congr 1; field_simp
  rw [e, Real.conjExponent] at h
  have e2 : y ^ s / (s / (s - 1)) = (s - 1) / s * y ^ s := by field_simp
  rw [e2] at h
  exact h

/-- **DOOB-STEP** (trajectorial Doob inequality, one step): with `q = s/(s−1)`,
`(max y x)^s − y^s ≤ q x ((max y x)^{s−1} − y^{s−1})` for `x, y ≥ 0`.
Source: the "layer-cake" step of `G2-transport-positive-large.md` S4, replaced by the pathwise
form (design report §4, J1). -/
theorem doob_step {s : ℝ} (hs : 1 < s) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max y x ^ s - y ^ s ≤ s / (s - 1) * x * (max y x ^ (s - 1) - y ^ (s - 1)) := by
  rcases le_total x y with hxy | hxy
  · rw [max_eq_left hxy]; simp
  · rw [max_eq_right hxy]
    have hs0 : 0 < s - 1 := by linarith
    have hY := young_rpow hs hx hy
    -- `x^s = x · x^{s−1}`
    have hxs : x ^ s = x * x ^ (s - 1) := by
      rcases hx.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow hs0.ne', mul_zero]
      · rw [← Real.rpow_one_add' hx (by linarith)]; ring_nf
    have key : s / (s - 1) * x * (x ^ (s - 1) - y ^ (s - 1)) - (x ^ s - y ^ s) =
        ((x ^ s + (s - 1) * y ^ s) - s * (x * y ^ (s - 1))) / (s - 1) := by
      rw [hxs]; field_simp; ring
    have : 0 ≤ ((x ^ s + (s - 1) * y ^ s) - s * (x * y ^ (s - 1))) / (s - 1) := by
      apply div_nonneg _ hs0.le
      have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ s)
      have e : s * (x ^ s / s + (s - 1) / s * y ^ s) = x ^ s + (s - 1) * y ^ s := by
        field_simp
      linarith
    linarith

/-- **DOOB-YOUNG**: `y^s ≤ s (y^s − q x y^{s−1}) + q^s x^s` for `x, y ≥ 0`, `q = s/(s−1)`. -/
theorem doob_young {s : ℝ} (hs : 1 < s) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ s ≤ s * (y ^ s - s / (s - 1) * x * y ^ (s - 1)) + (s / (s - 1)) ^ s * x ^ s := by
  have hs0 : 0 < s - 1 := by linarith
  have hq : 0 ≤ s / (s - 1) := by positivity
  have hY := young_rpow hs (mul_nonneg hq hx) hy
  rw [Real.mul_rpow hq hx] at hY
  have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ s)
  have e : s * ((s / (s - 1)) ^ s * x ^ s / s + (s - 1) / s * y ^ s) =
      (s / (s - 1)) ^ s * x ^ s + (s - 1) * y ^ s := by field_simp
  nlinarith

/-! ## Doob's `L^s` inequality in the kernel model -/

variable {α : Type*} [Fintype α] {κ : List α → α → ℝ}

/-- `x · x^{s−1} = x^s` for `x ≥ 0`, `s > 1`. -/
theorem mul_rpow_sub_one {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 ≤ x) :
    x * x ^ (s - 1) = x ^ s := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
  · rw [← Real.rpow_one_add' hx (by linarith)]; ring_nf

/-- **DOOB-LS** (kernel model, from any prefix): for a nonnegative martingale `x` along the
extensions of `w` for `n` steps, the running maximum `y` (started at `|w|`) satisfies
`E[y^s | P = w] ≤ (s/(s−1))^s E[x^s | P = w]`.
Source (`G2-transport-positive-large.md`, S4): "The input is Mathlib's
`MeasureTheory.maximal_ineq` (weak type), followed by the layer-cake formula" — here proved by the
trajectorial route (design report §4, J1). -/
theorem doob_ls (hκ : IsKernel κ) (x : List α → ℝ) (hx : ∀ v, 0 ≤ x v) {s : ℝ} (hs : 1 < s)
    (n : ℕ) (w : List α)
    (hmart : ∀ u : List α, u.length < n → ∑ a, κ (w ++ u) a * x (w ++ u ++ [a]) = x (w ++ u)) :
    ex κ n w (fun v => runMax x w.length v ^ s) ≤ (s / (s - 1)) ^ s * ex κ n w (fun v => x v ^ s) := by
  set q := s / (s - 1) with hq_def
  have hs0 : 0 < s - 1 := by linarith
  have hq1 : 1 ≤ q := by rw [hq_def, le_div_iff₀ hs0]; linarith
  set m := w.length
  set Ψ : List α → ℝ := fun v => runMax x m v ^ s - q * x v * runMax x m v ^ (s - 1) with hΨ
  -- `Ψ` is a supermartingale along the extensions of `w`
  have hsup : ex κ n w Ψ ≤ Ψ w := by
    refine ex_le_of_supermart hκ Ψ n w fun u hu => ?_
    set v := w ++ u
    have hmv : m ≤ v.length + 1 := by simp [v, m]; omega
    have hstep : ∀ a, Ψ (v ++ [a]) ≤ Ψ v - q * runMax x m v ^ (s - 1) * (x (v ++ [a]) - x v) := by
      intro a
      have h := doob_step hs (hx (v ++ [a])) (runMax_nonneg (x := x) (m := m) v)
      simp only [hΨ, runMax_concat v a hmv]
      rw [← hq_def] at h
      nlinarith [h]
    calc ∑ a, κ v a * Ψ (v ++ [a])
        ≤ ∑ a, κ v a * (Ψ v - q * runMax x m v ^ (s - 1) * (x (v ++ [a]) - x v)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hκ.nonneg v a)
      _ = ∑ a, (Ψ v * κ v a - q * runMax x m v ^ (s - 1) * (κ v a * x (v ++ [a])) +
            q * runMax x m v ^ (s - 1) * x v * κ v a) := sum_congr rfl fun a _ => by ring
      _ = Ψ v * ∑ a, κ v a - q * runMax x m v ^ (s - 1) * ∑ a, κ v a * x (v ++ [a]) +
            q * runMax x m v ^ (s - 1) * x v * ∑ a, κ v a := by
          simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
      _ = Ψ v := by rw [hκ.sum_one, hmart u hu]; ring
  have hΨw : Ψ w ≤ 0 := by
    have hr : runMax x m w = x w := runMax_eq_self w (hx w) rfl
    simp only [hΨ, hr]
    rw [mul_assoc, mul_rpow_sub_one hs (hx w)]
    have := Real.rpow_nonneg (hx w) s
    nlinarith
  -- pointwise Young and integration
  have hpt : ∀ v, runMax x m v ^ s ≤ s * Ψ v + q ^ s * x v ^ s := fun v =>
    doob_young hs (hx v) (runMax_nonneg v)
  calc ex κ n w (fun v => runMax x m v ^ s)
      ≤ ex κ n w (fun v => s * Ψ v + q ^ s * x v ^ s) := ex_mono hκ n w fun u _ => hpt _
    _ = s * ex κ n w Ψ + q ^ s * ex κ n w (fun v => x v ^ s) := by
        rw [ex_add_fun, ex_mul_const, ex_mul_const]
    _ ≤ s * 0 + q ^ s * ex κ n w (fun v => x v ^ s) := by
        gcongr; exact hsup.trans hΨw
    _ = q ^ s * ex κ n w (fun v => x v ^ s) := by ring

/-! ## The chain of a doubly stochastic matrix -/

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The kernel of the `Aᵀ`-chain started uniform: the first letter is uniform, then
`P(next = v | last = z) = A v z`. -/
def chainK (A : Matrix V V ℝ) (w : List V) (v : V) : ℝ :=
  match w.getLast? with
  | none => (Fintype.card V : ℝ)⁻¹
  | some z => A v z

/-- `G` evaluated at the last letter (`0` on the empty history). -/
def lastF (G : V → ℝ) (w : List V) : ℝ :=
  match w.getLast? with
  | none => 0
  | some z => G z

/-- The forward martingale `x_i = ((Aᵀ)^{K−i} h)(Z_i)` on histories of length `i + 1`. -/
def chainX (A : Matrix V V ℝ) (h : V → ℝ) (K : ℕ) (w : List V) : ℝ :=
  lastF (fun z => ((Aᵀ ^ (K + 1 - w.length)) *ᵥ h) z) w

theorem getLast?_concat' (w : List V) (a : V) : (w ++ [a]).getLast? = some a := by simp

theorem chainK_isKernel (A : Matrix V V ℝ) (hA0 : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ i, A i j = 1) :
    IsKernel (chainK A) := by
  refine ⟨fun w a => ?_, fun w => ?_⟩
  · unfold chainK; split
    · positivity
    · exact hA0 _ _
  · unfold chainK; split
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast Fintype.card_ne_zero
    · exact hcol _

/-- Row sums of powers of a row-stochastic matrix. -/
theorem pow_mulVec_one (A : Matrix V V ℝ) (hrow : ∀ i, ∑ j, A i j = 1) (m : ℕ) :
    (A ^ m) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    funext i; simp [mulVec, dotProduct, hrow]

/-- **CHAIN-MARKOV**: `k` further steps from a history with last letter `z`. -/
theorem chain_markov (A : Matrix V V ℝ) (G : V → ℝ) (k : ℕ) (w : List V) (z : V)
    (hz : w.getLast? = some z) :
    ex (chainK A) k w (lastF G) = ((Aᵀ ^ k) *ᵥ G) z := by
  induction k generalizing w z with
  | zero => simp [lastF, hz]
  | succ k ih =>
    rw [ex_succ']
    simp only [chainK, hz]
    rw [show ∑ a, A a z * ex (chainK A) k (w ++ [a]) (lastF G) = ∑ a, A a z * ((Aᵀ ^ k) *ᵥ G) a from
      sum_congr rfl fun a _ => by rw [ih (w ++ [a]) a (by simp)]]
    rw [pow_succ', ← mulVec_mulVec]
    simp [mulVec, dotProduct, transpose_apply]

/-- **CHAIN-STAT**: the last letter after `m + 1` steps from the empty history is uniform
(`A` row-stochastic, so the uniform law is `Aᵀ`-invariant). -/
theorem chain_stat (A : Matrix V V ℝ) (hrow : ∀ i, ∑ j, A i j = 1) (G : V → ℝ) (m : ℕ) :
    ex (chainK A) (m + 1) [] (lastF G) = (Fintype.card V : ℝ)⁻¹ * ∑ v, G v := by
  rw [ex_succ']
  simp only [chainK, List.getLast?_nil, List.nil_append]
  rw [← mul_sum]
  congr 1
  rw [show ∑ a, ex (chainK A) m [a] (lastF G) = ∑ a, ((Aᵀ ^ m) *ᵥ G) a from
    sum_congr rfl fun a _ => chain_markov A G m [a] a rfl]
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_mul]
  have h1 := congrFun (pow_mulVec_one A hrow m) b
  simp only [mulVec, dotProduct, mul_one] at h1
  have e : ∀ i, (Aᵀ ^ m) i b = (A ^ m) b i := fun i => by rw [← transpose_pow, transpose_apply]
  simp only [e]
  rw [h1, one_mul]

/-- **CHAIN-MART**: `chainX` is a martingale along the extensions of `[z]` for `K` steps. -/
theorem chain_mart (A : Matrix V V ℝ) (h : V → ℝ) (K : ℕ) (z : V) (u : List V)
    (hu : u.length < K) :
    ∑ a, chainK A ([z] ++ u) a * chainX A h K ([z] ++ u ++ [a]) = chainX A h K ([z] ++ u) := by
  obtain ⟨t, ht⟩ : ∃ t, ([z] ++ u).getLast? = some t := by
    cases h' : ([z] ++ u).getLast? with
    | none => simp at h'
    | some t => exact ⟨t, rfl⟩
  simp only [chainK, chainX, lastF, ht, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, List.length_append, List.length_cons, List.length_nil]
  have hk : K + 1 - (1 + u.length) = (K + 1 - (1 + u.length + 1)) + 1 := by omega
  rw [hk, pow_succ', ← mulVec_mulVec]
  simp [mulVec, dotProduct, transpose_apply]

/-- **CHAIN-BACK** ("condition back on `X₀`"): for `k ≤ K`,
`E[x_{K−k} · 1{Z_K = u}] = |V|⁻¹ ((A^k (Aᵀ)^k) h)(u)`. -/
theorem chain_back (A : Matrix V V ℝ) (hrow : ∀ i, ∑ j, A i j = 1) (h : V → ℝ) (K k : ℕ)
    (hk : k ≤ K) (u : V) :
    ex (chainK A) (K + 1) [] (fun v => chainX A h K (v.take (K + 1 - k)) *
        lastF (fun z => if z = u then 1 else 0) v) =
      (Fintype.card V : ℝ)⁻¹ * ((A ^ k * Aᵀ ^ k) *ᵥ h) u := by
  set j := K + 1 - k with hj
  have hjk : K + 1 = j + k := by omega
  rw [hjk, ex_add]
  -- inner expectation on histories of length `j ≥ 1`
  have hinner : ∀ v : List V, v.length = j →
      ex (chainK A) k ([] ++ v) (fun v' => chainX A h K (v'.take j) *
          lastF (fun z => if z = u then 1 else 0) v') =
        lastF (fun z => ((Aᵀ ^ k) *ᵥ h) z * (Aᵀ ^ k) z u) ([] ++ v) := by
    intro v hv
    simp only [List.nil_append]
    obtain ⟨z, hz⟩ : ∃ z, v.getLast? = some z := by
      cases h' : v.getLast? with
      | none => simp at h'; subst h'; simp at hv; omega
      | some z => exact ⟨z, rfl⟩
    rw [ex_congr (F' := fun v' => chainX A h K v * lastF (fun z => if z = u then 1 else 0) v') k v
      (fun u' _ => by rw [List.take_left' hv])]
    rw [ex_mul_const, chain_markov A _ k v z hz]
    simp only [chainX, lastF, hz, hv]
    have e : K + 1 - j = k := by omega
    rw [e]
    congr 1
    simp [mulVec, dotProduct]
  rw [ex_congr j [] hinner]
  obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨K - k, by omega⟩
  rw [hm, chain_stat A hrow]
  congr 1
  have e : ∀ x, (Aᵀ ^ k) x u = (A ^ k) u x := fun x => by rw [← transpose_pow, transpose_apply]
  simp only [mulVec, dotProduct, Matrix.mul_apply, e, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-- **MAXIMAL** (target). For a doubly stochastic `A` on a finite set, `s > 1`, `h ≥ 0`, `K`:
`Σ_v (max_{k≤K} ((A^k (Aᵀ)^k) h)(v))^s ≤ (s/(s−1))^s Σ_v h(v)^s`.
Source (`G2-transport-positive-large.md` S4 with the check's orientation): "Formalize once, for a
doubly stochastic matrix A on a finite set: ‖sup_{k≤K} A^k(Aᵀ)^k|h|‖_s ≤ (s/(s−1))‖h‖_s." -/
theorem maximal (A : Matrix V V ℝ) (hA0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) {s : ℝ} (hs : 1 < s) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) (K : ℕ) :
    ∑ v, ((range (K + 1)).sup' nonempty_range_add_one
        (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) v)) ^ s ≤
      (s / (s - 1)) ^ s * ∑ v, h v ^ s := by
  have hκ := chainK_isKernel A hA0 hcol
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set x := chainX A h K with hx_def
  -- nonnegativity of the chain quantities
  have hAT0 : ∀ m i j, 0 ≤ (Aᵀ ^ m) i j := by
    intro m; induction m with
    | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hA0 _ _)
  have hmv0 : ∀ m z, 0 ≤ ((Aᵀ ^ m) *ᵥ h) z := fun m z =>
    sum_nonneg fun l _ => mul_nonneg (hAT0 m z l) (hh l)
  have hx0 : ∀ v, 0 ≤ x v := by
    intro v; simp only [hx_def, chainX, lastF]; split
    · exact le_rfl
    · exact hmv0 _ _
  set Y : List V → ℝ := runMax x 1 with hY
  set E : (List V → ℝ) → ℝ := fun F => ex (chainK A) (K + 1) [] F with hE
  -- Step 1: Doob from every first letter
  have hdoob : E (fun v => Y v ^ s) ≤ (s / (s - 1)) ^ s * E (fun v => x v ^ s) := by
    have e1 : ∀ F, E F = ∑ z, N⁻¹ * ex (chainK A) K [z] F := fun F => rfl
    rw [e1, e1, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have := doob_ls hκ x hx0 hs K [z] fun u hu => chain_mart A h K z u hu
    simp only [List.length_singleton] at this
    calc N⁻¹ * ex (chainK A) K [z] (fun v => Y v ^ s)
        ≤ N⁻¹ * ((s / (s - 1)) ^ s * ex (chainK A) K [z] (fun v => x v ^ s)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (s / (s - 1)) ^ s * (N⁻¹ * ex (chainK A) K [z] (fun v => x v ^ s)) := by ring
  -- Step 2: the terminal moment
  have hterm : E (fun v => x v ^ s) = N⁻¹ * ∑ v, h v ^ s := by
    have e : E (fun v => x v ^ s) = ex (chainK A) (K + 1) [] (lastF fun z => h z ^ s) := by
      refine ex_congr (K + 1) [] fun u hu => ?_
      simp only [List.nil_append, hx_def, chainX, lastF, hu, Nat.sub_self, pow_zero, one_mulVec]
      split <;> simp [Real.zero_rpow (by linarith : s ≠ 0)]
    rw [e, chain_stat A hrow]
  -- Step 3: conditioning back on the last letter
  set ind : V → List V → ℝ := fun u => lastF (fun z => if z = u then 1 else 0) with hind
  have hind0 : ∀ u v, 0 ≤ ind u v := by
    intro u v; simp only [hind, lastF]; split
    · exact le_rfl
    · split_ifs <;> norm_num
  have hback : ∀ u, ∀ k ∈ range (K + 1), ((A ^ k * Aᵀ ^ k) *ᵥ h) u ≤ N * E (fun v => Y v * ind u v) := by
    intro u k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 := chain_back A hrow h K k hkK u
    have h2 : E (fun v => x (v.take (K + 1 - k)) * ind u v) ≤ E (fun v => Y v * ind u v) := by
      refine ex_mono hκ (K + 1) [] fun v hv => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hind0 u _)
      simp only [List.nil_append, hY]
      have := le_runMax (x := x) (m := 1) (v.take (K + 1 - k)) (v.drop (K + 1 - k))
        (by simp [hv]; omega)
      rwa [List.take_append_drop] at this
    have h1' : E (fun v => x (v.take (K + 1 - k)) * ind u v) =
        N⁻¹ * ((A ^ k * Aᵀ ^ k) *ᵥ h) u := h1
    rw [h1'] at h2
    calc ((A ^ k * Aᵀ ^ k) *ᵥ h) u = N * (N⁻¹ * ((A ^ k * Aᵀ ^ k) *ᵥ h) u) := by
          field_simp
      _ ≤ N * E (fun v => Y v * ind u v) := mul_le_mul_of_nonneg_left h2 hNpos.le
  -- Step 4: Jensen on each fibre, then sum
  have hfib : ∀ u, ex (chainK A) (K + 1) [] (ind u) = N⁻¹ := by
    intro u
    have := chain_stat A hrow (fun z => if z = u then 1 else 0) K
    simp only [sum_ite_eq', mem_univ, if_true, mul_one] at this
    exact this
  have hsumind : E (fun v => Y v ^ s) = ∑ u, E (fun v => Y v ^ s * ind u v) := by
    simp only [hE]
    rw [← ex_sum]
    refine ex_congr (K + 1) [] fun v hv => ?_
    rw [← mul_sum]
    obtain ⟨z, hz⟩ : ∃ z, ([] ++ v).getLast? = some z := by
      cases h' : ([] ++ v).getLast? with
      | none => simp at h'; subst h'; simp at hv
      | some z => exact ⟨z, rfl⟩
    simp only [hind, lastF, hz]
    simp
  have hY0 : ∀ v, 0 ≤ Y v := fun v => runMax_nonneg v
  calc ∑ v, ((range (K + 1)).sup' nonempty_range_add_one
        (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) v)) ^ s
      ≤ ∑ u, (N * E (fun v => Y v * ind u v)) ^ s := by
        refine sum_le_sum fun u _ => ?_
        refine Real.rpow_le_rpow ?_ ((sup'_le_iff _ _).2 fun k hk => hback u k hk) (by linarith)
        exact (hmv0 0 u).trans (by
          have := le_sup' (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) u) (mem_range.2 (Nat.succ_pos K))
          simp only [pow_zero, Matrix.mul_one, one_mulVec] at this ⊢
          exact this)
    _ ≤ ∑ u, N ^ s * (N⁻¹ ^ (s - 1) * E (fun v => Y v ^ s * ind u v)) := by
        refine sum_le_sum fun u _ => ?_
        rw [Real.mul_rpow hNpos.le (by
          exact ex_nonneg hκ (K + 1) [] fun v _ => mul_nonneg (hY0 _) (hind0 u _))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := ex_rpow_mul_le hκ (K + 1) [] Y (ind u) hY0 (hind0 u) hs.le
        rw [hfib u] at this
        exact this
    _ = N * E (fun v => Y v ^ s) := by
        rw [hsumind, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← mul_assoc]
        congr 1
        rw [Real.inv_rpow hNpos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hNpos.le,
          ← Real.rpow_add hNpos]
        ring_nf; exact Real.rpow_one N
    _ ≤ N * ((s / (s - 1)) ^ s * (N⁻¹ * ∑ v, h v ^ s)) := by
        rw [← hterm]; exact mul_le_mul_of_nonneg_left hdoob hNpos.le
    _ = (s / (s - 1)) ^ s * ∑ v, h v ^ s := by field_simp

end CritFPTAS.SCProb
