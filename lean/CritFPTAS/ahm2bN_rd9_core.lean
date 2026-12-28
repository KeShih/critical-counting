import CritFPTAS.AHRDMart

/-!
# ahm2b node `rd9_core` (RD9-CORE): MART with the slot-independent trial

Frozen statement: `AHRDNodes.lean:175` (`CritFPTAS.AH.rd9_core`, unchanged since v0); design report
`formalization/reports/AHM2-design.md` §11.3 (row RD9-CORE), §11.4 (hint), §11.8 (prover log).

Source (`proof/readout.md:98–102`): "At each assigned `j` use the increment
`w_j = ∑_x (1 − d 1{J_j = x}) B_{jx} ĉ_{ax}`. It is conditionally centered over the actual slot,
including the slots leading to failure. … Thus the conditional expectation of `|1+w_j|^p` is at
most `exp(C_p t₀² R_j⁰)`. … multiply these bounds with their predictable exponential
compensators"; binding changes (a) (slot-independence is the explicit hypothesis `_hslot`) and
(c) (the proof goes through MART).

`may_assume`: **`CritFPTAS.AH.mart`** (MART, `AHRDNodes.lean:60`), taken here as the explicit
hypothesis `H_mart`, written as the frozen statement's type specialised to the node's own `α`
(design §11.2 convention; universe-safe).  It is discharged in `ahm2bFinal.lean` by the assembled
`mart` (itself the instance map to the canonical `SCProb.mart_seq`).

## Proof

* `C` is the constant of `AHPow.one_add_rpow_le q hq` (`‖1+z‖^q ≤ 1 + q Re z + C(‖z‖^2 + ‖z‖^q)`),
  applied **pointwise** (no rescaling of the sub-probability kernel).
* `Y j ω := ‖1 + w_j(ω, ω_j)‖^q`, `A j ω := C ∑_a κ_j(ω, a)(‖w_j(ω, a)‖^2 + ‖w_j(ω, a)‖^q)` — exactly
  the statement's compensator; `w_j(ω, a) := ∑_x (1 − d 1{slot a = x}) bc_j(ω)(tr a)(x)`.
* Predictability: `Y_j` reads `ω_j` and `bc_j ω` (past by `_hbc`); `A_j` reads `κ_j ω` (past by
  `K.past`) and `bc_j ω`.
* Centering (`rd9_core_center`): grouping the steps `a` by `(slot a, tr a)` and using `_hslot`,
  `∑_a κ_j(a) w_j(a) = ∑_r d⁻¹ κ'(r) ∑_x bc(r, x) ∑_{x'} (1 − d 1{x' = x}) = 0` (the inner sum is
  `d − d`).
* Step (`rd9_core_step`): `∑_a κ ‖1+w‖^q ≤ ∑_a κ + q Re ∑_a κ w + A ≤ 1 + A ≤ e^A`
  (`K.sum_le_one`, `Real.add_one_le_exp`).

## Reuse

`CritFPTAS.AH.one_add_rpow_le` ((R10) POW, `AHPow`), `CritFPTAS.AH.SeqKer` (`nonneg`, `sum_le_one`,
`past`, `law`); Mathlib `Finset.sum_fiberwise`, `Finset.filter_congr`, `Fintype.sum_prod_type`,
`Finset.sum_comm`, `Finset.card_univ`, `Fintype.card_fin`, `Complex.re_sum`,
`Complex.re_ofReal_mul`, `Real.add_one_le_exp`, `Real.rpow_nonneg`, `Function.update_self`,
`Function.update_of_ne`.
-/

namespace CritFPTAS.AH.N

open Finset

/-- RD9-CORE helper: grouping a sum over the steps `a` by the pair `(slot a, tr a)`; under the
slot-independence `_hslot`, every pair `(x, r)` carries the mass `d⁻¹ κ'(r)`. -/
theorem rd9_core_sum_slot_tr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {d : ℕ} (κ : α → ℝ) (slot : α → Fin d) (tr : α → β) (κ' : β → ℝ)
    (hslot : ∀ (x : Fin d) (r : β),
      ∑ a ∈ univ.filter (fun a => slot a = x ∧ tr a = r), κ a = (d : ℝ)⁻¹ * κ' r)
    (F : Fin d → β → ℂ) :
    ∑ a, (κ a : ℂ) * F (slot a) (tr a) =
      ∑ p : Fin d × β, ((((d : ℝ)⁻¹ * κ' p.2 : ℝ)) : ℂ) * F p.1 p.2 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun a => (slot a, tr a))
    (fun a => (κ a : ℂ) * F (slot a) (tr a))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ∀ a ∈ univ.filter (fun a => (slot a, tr a) = p),
      (κ a : ℂ) * F (slot a) (tr a) = (κ a : ℂ) * F p.1 p.2 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [← ha.2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  congr 1
  rw [← hslot p.1 p.2, Complex.ofReal_sum]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  constructor
  · intro h; rw [← h]; exact ⟨rfl, rfl⟩
  · intro h; exact Prod.ext h.1 h.2

/-- RD9-CORE helper (**centering**, `readout.md:102` "It is conditionally centered over the actual
slot, including the slots leading to failure"): under the slot-independence `_hslot`, the
increment `w(a) = ∑_x (1 − d 1{slot a = x}) b(tr a, x)` has `∑_a κ(a) w(a) = 0`, for every
coefficient function `b` of the trial outcome and the slot. -/
theorem rd9_core_center {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {d : ℕ} (κ : α → ℝ) (slot : α → Fin d) (tr : α → β) (κ' : β → ℝ)
    (hslot : ∀ (x : Fin d) (r : β),
      ∑ a ∈ univ.filter (fun a => slot a = x ∧ tr a = r), κ a = (d : ℝ)⁻¹ * κ' r)
    (b : β → Fin d → ℂ) :
    ∑ a, (κ a : ℂ) * ∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * b (tr a) x = 0 := by
  rw [rd9_core_sum_slot_tr κ slot tr κ' hslot
    (fun x' r => ∑ x, (1 - (d : ℂ) * (if x' = x then 1 else 0)) * b r x)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hx : ∀ x : Fin d, ∑ x' : Fin d, (1 - (d : ℂ) * (if x' = x then 1 else 0)) * b r x = 0 := by
    intro x
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [Finset.sum_eq_zero fun x _ => hx x, mul_zero]

/-- RD9-CORE helper (**one step**, `readout.md:102` "the conditional expectation of `|1+w_j|^p` is
at most `exp(C_p …)`"): for a sub-probability vector `κ` and a `κ`-centered complex increment `w`,
(R10) applied pointwise gives `∑_a κ(a) ‖1 + w(a)‖^q ≤ exp(C ∑_a κ(a)(‖w(a)‖^2 + ‖w(a)‖^q))`. -/
theorem rd9_core_step {α : Type*} [Fintype α] (κ : α → ℝ) (hκ0 : ∀ a, 0 ≤ κ a)
    (hκ1 : ∑ a, κ a ≤ 1) (w : α → ℂ) (hcen : ∑ a, (κ a : ℂ) * w a = 0) {q C : ℝ}
    (hC : ∀ z : ℂ, ‖1 + z‖ ^ q ≤ 1 + q * z.re + C * (‖z‖ ^ (2 : ℝ) + ‖z‖ ^ q)) :
    ∑ a, κ a * ‖1 + w a‖ ^ q ≤
      Real.exp (C * ∑ a, κ a * (‖w a‖ ^ (2 : ℝ) + ‖w a‖ ^ q)) := by
  have hre : ∑ a, κ a * (w a).re = 0 := by
    have h := congrArg Complex.re hcen
    rw [Complex.re_sum] at h
    simpa only [Complex.re_ofReal_mul, Complex.zero_re] using h
  calc ∑ a, κ a * ‖1 + w a‖ ^ q
      ≤ ∑ a, κ a * (1 + q * (w a).re + C * (‖w a‖ ^ (2 : ℝ) + ‖w a‖ ^ q)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hC (w a)) (hκ0 a)
    _ = ∑ a, κ a + q * ∑ a, κ a * (w a).re +
          C * ∑ a, κ a * (‖w a‖ ^ (2 : ℝ) + ‖w a‖ ^ q) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 1 + C * ∑ a, κ a * (‖w a‖ ^ (2 : ℝ) + ‖w a‖ ^ q) := by
        rw [hre, mul_zero, add_zero]; linarith
    _ ≤ Real.exp (C * ∑ a, κ a * (‖w a‖ ^ (2 : ℝ) + ‖w a‖ ^ q)) := by
        linarith [Real.add_one_le_exp (C * ∑ a, κ a * (‖w a‖ ^ (2 : ℝ) + ‖w a‖ ^ q))]

/-- **RD9-CORE** (frozen statement `AHRDNodes.lean:175`, preceded by the `may_assume` hypothesis
`H_mart` = the frozen statement of MART (`AHRDNodes.lean:60`) at the node's `α`).  Source
(`readout.md:98–102`): "At each assigned `j` use the increment `w_j = ∑_x (1 − d 1{J_j = x}) B_{jx}
ĉ_{ax}`. It is conditionally centered over the actual slot, including the slots leading to
failure. … Thus the conditional expectation of `|1+w_j|^p` is at most `exp(C_p t₀² R_j⁰)`. …
multiply these bounds with their predictable exponential compensators"; binding change (a):
slot-independence `_hslot` explicit; (c): through MART. -/
theorem rd9_core {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d n : ℕ}
    (H_mart : ∀ {n : ℕ} (K : SeqKer α n) (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∑ ω, K.law ω * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1)
    (hd : 1 ≤ d) (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : SeqKer α n) (slot : α → Fin d) (tr : α → β)
      (κ' : Fin n → (Fin n → α) → β → ℝ)
      (_hslot : ∀ j ω (x : Fin d) (r : β),
        ∑ a ∈ univ.filter (fun a => slot a = x ∧ tr a = r), K.κ j ω a = (d : ℝ)⁻¹ * κ' j ω r)
      (bc : Fin n → (Fin n → α) → β → Fin d → ℂ)
      (_hbc : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → bc j ω = bc j ω'),
      ∑ ω, K.law ω * ∏ j, (‖1 + ∑ x, (1 - (d : ℂ) * (if slot (ω j) = x then 1 else 0)) *
          bc j ω (tr (ω j)) x‖ ^ q *
        Real.exp (-(C * ∑ a, K.κ j ω a *
          (‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ (2 : ℝ) +
           ‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ q)))) ≤ 1 := by
  -- `1 ≤ d` is not needed (the centering `rd9_core_center` holds for every `d`)
  have _hd : 1 ≤ d := hd
  obtain ⟨C, hC0, hC⟩ := one_add_rpow_le q hq
  refine ⟨C, hC0, fun K slot tr κ' hslot bc hbc => ?_⟩
  refine H_mart K
    (fun j ω => ‖1 + ∑ x, (1 - (d : ℂ) * (if slot (ω j) = x then 1 else 0)) *
      bc j ω (tr (ω j)) x‖ ^ q)
    (fun j ω => C * ∑ a, K.κ j ω a *
      (‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ (2 : ℝ) +
       ‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ q))
    (fun j ω => Real.rpow_nonneg (norm_nonneg _) q) ?_ ?_ ?_
  · -- `Y_j` depends on the coordinates `≤ j`
    intro j ω ω' h
    have h1 : ω j = ω' j := h j le_rfl
    have h2 : bc j ω = bc j ω' := hbc j ω ω' fun i hi => h i hi.le
    simp only [h1, h2]
  · -- `A_j` depends on the coordinates `< j`
    intro j ω ω' h
    simp only [K.past j ω ω' h, hbc j ω ω' h]
  · -- the one-step bound `E_j Y_j ≤ e^{A_j}`
    intro j ω
    have hupd : ∀ a, bc j (Function.update ω j a) = bc j ω := fun a =>
      hbc j _ _ fun i hi => Function.update_of_ne (ne_of_lt hi) a ω
    simp only [Function.update_self, hupd]
    exact rd9_core_step (K.κ j ω) (K.nonneg j ω) (K.sum_le_one j ω)
      (fun a => ∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x)
      (rd9_core_center (K.κ j ω) slot tr (κ' j ω) (hslot j ω) (bc j ω)) hC

/-- **RD9-CORE** under the name requested by the round-1 prover task (`rd9_core_proof`): the same
statement as `N.rd9_core` (frozen statement `AHRDNodes.lean:175` preceded by `H_mart`). -/
theorem rd9_core_proof {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {d n : ℕ}
    (H_mart : ∀ {n : ℕ} (K : SeqKer α n) (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∑ ω, K.law ω * ∏ j, (Y j ω * Real.exp (-A j ω)) ≤ 1)
    (hd : 1 ≤ d) (q : ℝ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : SeqKer α n) (slot : α → Fin d) (tr : α → β)
      (κ' : Fin n → (Fin n → α) → β → ℝ)
      (_hslot : ∀ j ω (x : Fin d) (r : β),
        ∑ a ∈ univ.filter (fun a => slot a = x ∧ tr a = r), K.κ j ω a = (d : ℝ)⁻¹ * κ' j ω r)
      (bc : Fin n → (Fin n → α) → β → Fin d → ℂ)
      (_hbc : ∀ j ω ω', (∀ i, i < j → ω i = ω' i) → bc j ω = bc j ω'),
      ∑ ω, K.law ω * ∏ j, (‖1 + ∑ x, (1 - (d : ℂ) * (if slot (ω j) = x then 1 else 0)) *
          bc j ω (tr (ω j)) x‖ ^ q *
        Real.exp (-(C * ∑ a, K.κ j ω a *
          (‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ (2 : ℝ) +
           ‖∑ x, (1 - (d : ℂ) * (if slot a = x then 1 else 0)) * bc j ω (tr a) x‖ ^ q)))) ≤ 1 :=
  rd9_core H_mart hd q hq

end CritFPTAS.AH.N
