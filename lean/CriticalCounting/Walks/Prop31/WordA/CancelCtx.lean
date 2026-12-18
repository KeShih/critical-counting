import CriticalCounting.Walks.Prop31.WordA.Cancel
import CriticalCounting.Walks.Prop31.WordA.Fields

/-!
# Walks Prop 3.1, lane L16: `b'`, (eq:cancel), `b' ⪯ M` on the concrete nodes (B4.2.4)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:cancel)):

> `‖(d̃_t + d̃_{ti}) u‖ ⪯ b'_t`, `b'_t ⪯ M_t`, where `b'_t = √S'_t` and `S'` is from Lemma 7.1.

## The node functional `b'` (`bpN`)
At a node (residual map `Wf`, site dart `β`, target `v`), with `w = W̃u` (parent) and `w_k = W̃_k u`
(candidate children), `X = (Y⁰ − y_*, Y¹ − y_*)` (node's own offsets, `|X| = |X₁| + |X₂|`),
`X_k` the child offsets, and `e(Y) = ‖(Ỹ − Y) w‖` the input errors on `w`:
`b'² = (1/d) Σ_k ‖w + w_k‖² + ‖|X| w‖² + Σ_k ‖|X_k| w‖² + e(Y⁰)² + e(Y¹)² + Σ_k (e(y⁰_k)² + e(y¹_k)²)`.
Since `Z = ±w`, `Z_k = ∓w_k`, the first term is `E_k ‖Z_k − Z‖²`; the next two are `≤ C ‖B Z‖²`
for Lemma 7.1's `B² = E_k|X_k|² + J` (child part directly; the parent part by `|X| ≲ B`,
B4.0.4 + the Gibbs recursion); the error terms are `≤ D(Z)²` for any seminorm `D` that contains
the input errors of the node and of its children (both are in B4.3.1's `D_s` up to adding the
node's own errors, which keeps (eq:car)). So `b' ≤ C √S'`.

## Main statements
* `bpN` (definition, L6 objects only), `bpN_nonneg` (= `TypeHyps.β0`).
* **`cancel_node`**: `‖toE(d̃u) + toE(d̃_i u)‖ ≤ Pc · b'` at a node with `NClose` parent and children,
  `Pc = (4 + C_m'·64e⁵b²)√d + 6K_c`.
* **`bpN_le_M`**: `b' ≤ √(22 + 18d) · M` (`= TypeHyps.βμ` with `Cβ = √(22+18d)`), given closeness
  `γ ≤ 1`.
* **`typeHyps_β0`, `typeHyps_βμ`, `typeHyps_cancel`**: the fields of L13's `TypeHyps` verbatim, for a
  context whose `bp` is `bpN` at the context's own target (`hbp`; see the interface note in
  `STATUS.md`: L13's `ctxOf` must set `bp` per outer prefix).

## Deviations
The parent factor at the node's own angles (see `Cancel.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.FC

/-! ### The functional `b'` -/

section Def

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

variable (G d) in
/-- `|X|` of a node as a function of the assignment. -/
def axF (v : V) (Wf : Asg Ω → Finset V) (y : Option V) : Asg Ω → ℂ := fun a =>
  ((|angO G d (Wf a) y - yStar d| + |angO G d ((Wf a).erase v) y - yStar d| : ℝ) : ℂ)

variable (G d) in
/-- The compared angle `Y⁰` of a node as a function of the assignment. -/
def ang0F (Wf : Asg Ω → Finset V) (y : Option V) : Asg Ω → ℂ := fun a => (angO G d (Wf a) y : ℂ)

variable (G d) in
/-- The compared angle `Y¹` of a node as a function of the assignment. -/
def ang1F (v : V) (Wf : Asg Ω → Finset V) (y : Option V) : Asg Ω → ℂ :=
  fun a => (angO G d ((Wf a).erase v) y : ℂ)

/-- The input error `‖(f̃ − f) w‖` on `ℋ_s`. -/
def errN (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (f w : Asg Ω → ℂ) : ℝ :=
  nrm ρ s (fun a => lift ρ α s sg f w a - mulF f w a)

/-- **The node functional `b'`** (see the module docstring). -/
def bpN (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (κ₀ b : ℝ) (u : Asg Ω → ℂ) (v : V)
    (Wf : Asg Ω → Finset V) (β : Option (Dart V d)) : ℝ :=
  let y := β.map Prod.fst
  let W0 := lift ρ α s sg (nodeW G d κ₀ b v Wf y) u
  let Wk : Fin d → Asg Ω → ℂ := fun k =>
    lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k) (slotNbO P β k)) u
  Real.sqrt ((∑ k, nrm ρ s (W0 + Wk k) ^ 2) / d + nrm ρ s (mulF (axF G d v Wf y) W0) ^ 2 +
    ∑ k, nrm ρ s (mulF (axF G d v (chF P Wf β k) (slotNbO P β k)) W0) ^ 2 +
    errN ρ α s sg (ang0F G d Wf y) W0 ^ 2 + errN ρ α s sg (ang1F G d v Wf y) W0 ^ 2 +
    ∑ k, (errN ρ α s sg (ang0F G d (chF P Wf β k) (slotNbO P β k)) W0 ^ 2 +
      errN ρ α s sg (ang1F G d v (chF P Wf β k) (slotNbO P β k)) W0 ^ 2))

lemma bpN_nonneg (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (κ₀ b : ℝ) (u : Asg Ω → ℂ)
    (v : V) (Wf : Asg Ω → Finset V) (β : Option (Dart V d)) :
    0 ≤ bpN P ρ α s sg κ₀ b u v Wf β := Real.sqrt_nonneg _

end Def

/-! ### Translation to L7's model and the node bounds -/

section Node

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma errN_eq {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ} (hα : 0 < α)
    (sg : Sgn) (Y : AsgS Ω s → ℝ) (f : Asg Ω → ℂ) (hf : ∀ a : AsgS Ω s, f a.1 = (Y a : ℂ))
    (w : Asg Ω → ℂ) :
    errN ρ α s sg f w = errA (simE hρ s hα sg) Y (toE ρ s w) := by
  rw [errN, nrm_eq_norm_toE hρ, errA]
  congr 1
  have h1 : (fun a : AsgS Ω s => (Y a : ℂ)) = fun a : AsgS Ω s => f a.1 := by
    funext a; rw [hf]
  rw [h1]
  set_option linter.deprecated false in
  rw [ContinuousLinearMap.sub_apply, liftCLM_simE, diagCLM_toE, ← toE_sub]
  rfl

lemma nrm_mulF_eq {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (g : AsgS Ω s → ℂ)
    (f : Asg Ω → ℂ) (hf : ∀ a : AsgS Ω s, f a.1 = g a) (w : Asg Ω → ℂ) :
    nrm ρ s (mulF f w) = ‖diagCLM g (toE ρ s w)‖ := by
  rw [nrm_eq_norm_toE hρ, ← diagCLM_toE]
  have : (fun a : AsgS Ω s => f a.1) = g := funext hf
  rw [this]

/-- `‖|X| w‖ ≤ 4 ‖w‖` (inputs in `[0,2]`). -/
lemma axF_le (hd : 2 ≤ d) {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (v : V)
    (Wf : Asg Ω → Finset V) (y : Option V) (w : Asg Ω → ℂ) :
    nrm ρ s (mulF (axF G d v Wf y) w) ≤ 4 * nrm ρ s w := by
  rw [nrm_mulF_eq hρ s (fun a => axF G d v Wf y a.1) _ (fun _ => rfl), nrm_eq_norm_toE hρ]
  refine norm_diagCLM_apply_le (by norm_num) (fun a => ?_) _
  have hy0 := Sec8.Holo.yStar_lt_two hd
  have hy1 := yStar_pos hd
  obtain ⟨a1, a2⟩ := angO_mem (G := G) hd (Wf a.1) y
  obtain ⟨b1, b2⟩ := angO_mem (G := G) hd ((Wf a.1).erase v) y
  simp only [axF, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  have : |angO G d (Wf a.1) y - yStar d| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have : |angO G d ((Wf a.1).erase v) y - yStar d| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- `e(Y) ≤ γ ‖w‖` for an input within `γ`. -/
lemma errN_le {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ} (hα : 0 < α)
    (sg : Sgn) {γ : ℝ} (Y : AsgS Ω s → ℝ) (hY : InpOK (simE hρ s hα sg) γ Y) (f : Asg Ω → ℂ)
    (hf : ∀ a : AsgS Ω s, f a.1 = (Y a : ℂ)) (w : Asg Ω → ℂ) :
    errN ρ α s sg f w ≤ γ * nrm ρ s w := by
  rw [errN_eq hρ s hα sg Y f hf, nrm_eq_norm_toE hρ, errA]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hY.close (norm_nonneg _))

lemma sq_le_of_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 :=
  pow_le_pow_left₀ hx h 2

/-- **`b' ≤ √(22 + 18d) · M`** (closeness `γ ≤ 1`). -/
theorem bpN_le_M (hd : 2 ≤ d) {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) {κ₀ b γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Asg Ω → ℂ) (v : V)
    (Wf : Asg Ω → Finset V) (β : Option (Dart V d))
    (hpar : NClose G d s (simE hρ s hα sg) γ v Wf (β.map Prod.fst))
    (hch : ∀ i, NClose G d s (simE hρ s hα sg) γ v (chF P Wf β i) (slotNbO P β i)) :
    bpN P ρ α s sg κ₀ b u v Wf β ≤ √(22 + 18 * d) * Mnode P ρ α s sg κ₀ b v Wf β u := by
  set M := Mnode P ρ α s sg κ₀ b v Wf β u
  set y := β.map Prod.fst
  set W0 := lift ρ α s sg (nodeW G d κ₀ b v Wf y) u
  have hW0 : nrm ρ s W0 ≤ M := nrm_parent_le_M P s sg κ₀ b v Wf β u
  have hn0 : 0 ≤ nrm ρ s W0 := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := hn0.trans hW0
  have hWk : ∀ k, nrm ρ s (lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k) (slotNbO P β k)) u) ≤ M :=
    fun k => nrm_child_le_M P s sg κ₀ b v Wf β u k
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have t1 : (∑ k, nrm ρ s (W0 + lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k)
      (slotNbO P β k)) u) ^ 2) / d ≤ 4 * M ^ 2 := by
    rw [div_le_iff₀ hdpos]
    calc ∑ k, nrm ρ s (W0 + lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k)
          (slotNbO P β k)) u) ^ 2 ≤ ∑ _k : Fin d, (2 * M) ^ 2 := by
          refine sum_le_sum fun k _ => sq_le_of_le (Real.sqrt_nonneg _) ?_
          rw [nrm_eq_norm_toE hρ, toE_add]
          refine (norm_add_le _ _).trans ?_
          rw [← nrm_eq_norm_toE hρ, ← nrm_eq_norm_toE hρ]
          linarith [hWk k]
      _ = 4 * M ^ 2 * d := by simp; ring
  have t2 : nrm ρ s (mulF (axF G d v Wf y) W0) ^ 2 ≤ 16 * M ^ 2 :=
    (sq_le_of_le (Real.sqrt_nonneg _) ((axF_le hd hρ s v Wf y W0).trans
      (mul_le_mul_of_nonneg_left hW0 (by norm_num)))).trans (by nlinarith)
  have t3 : ∑ k, nrm ρ s (mulF (axF G d v (chF P Wf β k) (slotNbO P β k)) W0) ^ 2 ≤
      d * (16 * M ^ 2) := by
    calc _ ≤ ∑ _k : Fin d, 16 * M ^ 2 := sum_le_sum fun k _ =>
          (sq_le_of_le (Real.sqrt_nonneg _) ((axF_le hd hρ s v _ _ W0).trans
            (mul_le_mul_of_nonneg_left hW0 (by norm_num)))).trans (by nlinarith)
      _ = d * (16 * M ^ 2) := by simp
  have hγM : γ * nrm ρ s W0 ≤ M := by nlinarith
  have te : ∀ (Y : AsgS Ω s → ℝ), InpOK (simE hρ s hα sg) γ Y → ∀ f : Asg Ω → ℂ,
      (∀ a : AsgS Ω s, f a.1 = (Y a : ℂ)) → errN ρ α s sg f W0 ^ 2 ≤ M ^ 2 :=
    fun Y hY f hf => sq_le_of_le (Real.sqrt_nonneg _)
      ((errN_le hρ s hα sg Y hY f hf W0).trans hγM)
  have t4 := te _ hpar.1 (ang0F G d Wf y) (fun _ => rfl)
  have t5 := te _ hpar.2 (ang1F G d v Wf y) (fun _ => rfl)
  have t6 : ∑ k, (errN ρ α s sg (ang0F G d (chF P Wf β k) (slotNbO P β k)) W0 ^ 2 +
      errN ρ α s sg (ang1F G d v (chF P Wf β k) (slotNbO P β k)) W0 ^ 2) ≤ d * (2 * M ^ 2) := by
    calc _ ≤ ∑ _k : Fin d, 2 * M ^ 2 := sum_le_sum fun k _ => by
          linarith [te _ (hch k).1 (ang0F G d (chF P Wf β k) (slotNbO P β k)) (fun _ => rfl),
            te _ (hch k).2 (ang1F G d v (chF P Wf β k) (slotNbO P β k)) (fun _ => rfl)]
      _ = d * (2 * M ^ 2) := by simp
  unfold bpN
  rw [← Real.sqrt_sq hM0, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- `P_c = (4 + C_m'·64e⁵b²)√d + 6K_c`. -/
def Pcan (d : ℕ) (b Cm : ℝ) : ℝ := (4 + Cm * (64 * Real.exp 5 * b ^ 2)) * √d + 6 * Kc d b

lemma le_sqrt_of_sq {x Q : ℝ} (h : x ^ 2 ≤ Q) : x ≤ √Q := (le_abs_self x).trans (Real.abs_le_sqrt h)

/-- **(eq:cancel) at a node**: `‖d̃u + d̃_i u‖ ≤ P_c · b'`. -/
theorem cancel_node (hd : 2 ≤ d) {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ}
    (hα : 0 < α) (sg : Sgn) {κ₀ b γ : ℝ} (hκ : 0 ≤ κ₀) (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b)
    (hγ : γ ≤ 1 / (8 * b)) (u : Asg Ω → ℂ) (v : V) (Wf : Asg Ω → Finset V)
    (β : Option (Dart V d))
    (hpar : NClose G d s (simE hρ s hα sg) γ v Wf (β.map Prod.fst))
    (hch : ∀ i, NClose G d s (simE hρ s hα sg) γ v (chF P Wf β i) (slotNbO P β i))
    {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hm : ∀ i, ‖liftCLM (simE hρ s hα sg) (fun a => ((Join.mDiv
      (inY0 G d s (chF P Wf β i) (slotNbO P β i) a)
      (inY1 G d s v (chF P Wf β i) (slotNbO P β i) a) : ℝ) : ℂ))‖ ≤ Cm) (i : Fin d) :
    ‖toE ρ s (lift ρ α s sg (nodeD G d v Wf (β.map Prod.fst)) u) +
        toE ρ s (lift ρ α s sg (nodeD G d v (chF P Wf β i) (slotNbO P β i)) u)‖ ≤
      Pcan d b Cm * bpN P ρ α s sg κ₀ b u v Wf β := by
  set Ψ := simE hρ s hα sg
  set y := β.map Prod.fst
  set W0 := lift ρ α s sg (nodeW G d κ₀ b v Wf y) u
  set Wk : Fin d → Asg Ω → ℂ := fun k =>
    lift ρ α s sg (nodeW G d κ₀ b v (chF P Wf β k) (slotNbO P β k)) u
  have hw : toE ρ s W0 = liftCLM Ψ (fun a => (calW d κ₀ b (inY0 G d s Wf y a)
      (inY1 G d s v Wf y a) : ℂ)) (toE ρ s u) := toE_lift_nodeW hρ s hα sg κ₀ b v Wf y u
  have hwi : toE ρ s (Wk i) = liftCLM Ψ (fun a => (calW d κ₀ b
      (inY0 G d s (chF P Wf β i) (slotNbO P β i) a)
      (inY1 G d s v (chF P Wf β i) (slotNbO P β i) a) : ℂ)) (toE ρ s u) :=
    toE_lift_nodeW hρ s hα sg κ₀ b v _ _ u
  have hc := cancel_abstract Ψ hd hκ hκ5 hb hγ hpar.1 hpar.2 (hch i).1 (hch i).2 (hm i)
    (toE ρ s u)
  rw [← hw, ← hwi] at hc
  rw [toE_lift_nodeD hρ s hα sg v Wf y u, toE_lift_nodeD hρ s hα sg v _ _ u]
  refine hc.trans ?_
  -- every term is bounded by `b'`
  set Q := (∑ k, nrm ρ s (W0 + Wk k) ^ 2) / d + nrm ρ s (mulF (axF G d v Wf y) W0) ^ 2 +
    ∑ k, nrm ρ s (mulF (axF G d v (chF P Wf β k) (slotNbO P β k)) W0) ^ 2 +
    errN ρ α s sg (ang0F G d Wf y) W0 ^ 2 + errN ρ α s sg (ang1F G d v Wf y) W0 ^ 2 +
    ∑ k, (errN ρ α s sg (ang0F G d (chF P Wf β k) (slotNbO P β k)) W0 ^ 2 +
      errN ρ α s sg (ang1F G d v (chF P Wf β k) (slotNbO P β k)) W0 ^ 2) with hQ
  have hbp : bpN P ρ α s sg κ₀ b u v Wf β = √Q := rfl
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have q1 : 0 ≤ (∑ k, nrm ρ s (W0 + Wk k) ^ 2) / d := by positivity
  have q2 : 0 ≤ nrm ρ s (mulF (axF G d v Wf y) W0) ^ 2 := sq_nonneg _
  have q3 : ∀ k, 0 ≤ nrm ρ s (mulF (axF G d v (chF P Wf β k) (slotNbO P β k)) W0) ^ 2 :=
    fun _ => sq_nonneg _
  have q3s := sum_nonneg fun k (_ : k ∈ univ) => q3 k
  have q4 : 0 ≤ errN ρ α s sg (ang0F G d Wf y) W0 ^ 2 := sq_nonneg _
  have q5 : 0 ≤ errN ρ α s sg (ang1F G d v Wf y) W0 ^ 2 := sq_nonneg _
  have q6 : ∀ k, 0 ≤ errN ρ α s sg (ang0F G d (chF P Wf β k) (slotNbO P β k)) W0 ^ 2 +
      errN ρ α s sg (ang1F G d v (chF P Wf β k) (slotNbO P β k)) W0 ^ 2 :=
    fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have q6s := sum_nonneg fun k (_ : k ∈ univ) => q6 k
  -- the pieces
  have e1 : ‖toE ρ s W0 + toE ρ s (Wk i)‖ ≤ √d * √Q := by
    rw [← Real.sqrt_mul hdpos.le]
    refine le_sqrt_of_sq ?_
    rw [← toE_add, ← nrm_eq_norm_toE hρ]
    have h1 : nrm ρ s (W0 + Wk i) ^ 2 ≤ ∑ k, nrm ρ s (W0 + Wk k) ^ 2 :=
      single_le_sum (f := fun k => nrm ρ s (W0 + Wk k) ^ 2) (fun k _ => sq_nonneg _) (mem_univ i)
    have h2 : ∑ k, nrm ρ s (W0 + Wk k) ^ 2 = d * ((∑ k, nrm ρ s (W0 + Wk k) ^ 2) / d) := by
      field_simp
    nlinarith
  have e2 : ‖diagCLM (absX d (inY0 G d s Wf y) (inY1 G d s v Wf y)) (toE ρ s W0)‖ ≤ √Q := by
    rw [← nrm_mulF_eq hρ s (absX d (inY0 G d s Wf y) (inY1 G d s v Wf y)) (axF G d v Wf y)
      (fun _ => rfl)]
    exact le_sqrt_of_sq (by linarith)
  have e3 : ‖diagCLM (absX d (inY0 G d s (chF P Wf β i) (slotNbO P β i))
      (inY1 G d s v (chF P Wf β i) (slotNbO P β i))) (toE ρ s W0)‖ ≤ √Q := by
    rw [← nrm_mulF_eq hρ s (absX d (inY0 G d s (chF P Wf β i) (slotNbO P β i))
      (inY1 G d s v (chF P Wf β i) (slotNbO P β i))) (axF G d v (chF P Wf β i) (slotNbO P β i))
      (fun _ => rfl)]
    refine le_sqrt_of_sq ?_
    have := single_le_sum (fun k (_ : k ∈ univ) => q3 k) (mem_univ i)
    linarith
  have e4 : errA Ψ (inY0 G d s Wf y) (toE ρ s W0) ≤ √Q := by
    rw [← errN_eq hρ s hα sg (inY0 G d s Wf y) (ang0F G d Wf y) (fun _ => rfl)]
    exact le_sqrt_of_sq (by linarith)
  have e5 : errA Ψ (inY1 G d s v Wf y) (toE ρ s W0) ≤ √Q := by
    rw [← errN_eq hρ s hα sg (inY1 G d s v Wf y) (ang1F G d v Wf y) (fun _ => rfl)]
    exact le_sqrt_of_sq (by linarith)
  have hq6i := single_le_sum (fun k (_ : k ∈ univ) => q6 k) (mem_univ i)
  have e6 : errA Ψ (inY0 G d s (chF P Wf β i) (slotNbO P β i)) (toE ρ s W0) ≤ √Q := by
    rw [← errN_eq hρ s hα sg (inY0 G d s (chF P Wf β i) (slotNbO P β i))
      (ang0F G d (chF P Wf β i) (slotNbO P β i)) (fun _ => rfl)]
    refine le_sqrt_of_sq ?_
    nlinarith [sq_nonneg (errN ρ α s sg (ang1F G d v (chF P Wf β i) (slotNbO P β i)) W0)]
  have e7 : errA Ψ (inY1 G d s v (chF P Wf β i) (slotNbO P β i)) (toE ρ s W0) ≤ √Q := by
    rw [← errN_eq hρ s hα sg (inY1 G d s v (chF P Wf β i) (slotNbO P β i))
      (ang1F G d v (chF P Wf β i) (slotNbO P β i)) (fun _ => rfl)]
    refine le_sqrt_of_sq ?_
    nlinarith [sq_nonneg (errN ρ α s sg (ang0F G d (chF P Wf β i) (slotNbO P β i)) W0)]
  have hKc : 0 ≤ Kc d b := by
    unfold Kc; have := KT_nonneg d; positivity
  have hA : 0 ≤ 4 + Cm * (64 * Real.exp 5 * b ^ 2) := by positivity
  rw [hbp]
  unfold Pcan
  calc (4 + Cm * (64 * Real.exp 5 * b ^ 2)) * ‖toE ρ s W0 + toE ρ s (Wk i)‖ +
        Kc d b * (‖diagCLM (absX d (inY0 G d s Wf y) (inY1 G d s v Wf y)) (toE ρ s W0)‖ +
          errA Ψ (inY0 G d s Wf y) (toE ρ s W0) + errA Ψ (inY1 G d s v Wf y) (toE ρ s W0)) +
        Kc d b * (‖diagCLM (absX d (inY0 G d s (chF P Wf β i) (slotNbO P β i))
          (inY1 G d s v (chF P Wf β i) (slotNbO P β i))) (toE ρ s W0)‖ +
          errA Ψ (inY0 G d s (chF P Wf β i) (slotNbO P β i)) (toE ρ s W0) +
          errA Ψ (inY1 G d s v (chF P Wf β i) (slotNbO P β i)) (toE ρ s W0))
      ≤ (4 + Cm * (64 * Real.exp 5 * b ^ 2)) * (√d * √Q) + Kc d b * (√Q + √Q + √Q) +
          Kc d b * (√Q + √Q + √Q) := by
        gcongr
    _ = ((4 + Cm * (64 * Real.exp 5 * b ^ 2)) * √d + 6 * Kc d b) * √Q := by ring

end Node

end CriticalCounting.Walks.Prop31.WordA
