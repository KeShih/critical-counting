import CritFPTAS.SCClkRowsDefsStmt
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# scclkrows node `tlim_approx` ([TLIM-CYC]): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 556 (`CritFPTAS.SCClkRows.N.tlim_approx`),
signature copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design
report §11.2), with the two `may_assume` hypotheses `H_c12_GT : C12GTStmt d` and
`H_c12_approx : C12ApproxStmt d` appended. `tlim_approx` is the theorem under its plan name,
`tlim_approx_proof` the same theorem under the prover-task name, `tlim_approx_asStmt` the consumer
form `TlimApproxStmt d` (used by `covrow_le`).

Source (clocks.md (C12): "Moreover `T` preserves approximation by cycles", passed to the limit
`j → ∞`; design log J6: "The potential bound and approximability pass to `Wlim` by Fatou on finite
sums (`e_j ≤ ε` pointwise since `G(y,y) = 1`)").

## Proof

Fix `ε > 0` and take `(C_ε, R)` from `H_c12_approx` at `ε` (the family `j ↦ 𝖳_{j+1} f`). On a graph
of maximum degree `≤ d+1` choose, for every `j`, the error `e_j ≥ 0` with `‖e_j‖_G ≤ ε` and
`𝖳_{j+1}f(x) ≤ C_ε S(x) + e_j(x)`, `S(x) = Σ_{dist(x,y) ≤ R} D(y)` (classical choice).
* **Pointwise bound** (`tlim_approx_le_of_potLe`): `e_j(x) ≤ G(x,x) e_j(x) ≤ (G e_j)(x) ≤ ε`
  (`Walks.one_le_greenFn_self`, `Walks.greenFn_nonneg`).
* `e = liminf_j e_j` (pointwise). `0 ≤ e ≤ ε` (`tlim_approx_liminf_nonneg`, the sequence lies in
  `[0, ε]`).
* **Fatou on finite sums** (`tlim_approx_potLe_liminf`): for `η > 0`, eventually
  `e(y) − η < e_j(y)` for all `y` simultaneously (`Filter.eventually_lt_of_lt_liminf`, finitely
  many `y`: `Filter.eventually_all`); pick such a `j`: `(G e)(x) − η (G 1)(x) ≤ (G e_j)(x) ≤ ε`;
  `η = t/((G 1)(x) + 1)` and `t ↓ 0` (`le_of_forall_pos_le_add`).
* **Main inequality**: `𝖳_{j+1}f(x) ≥ 0` (`H_c12_GT`: `𝖳_{j+1}` is entrywise nonnegative, and
  `f ≥ 0`), so `Filter.liminf_le_liminf` applies to `𝖳_{j+1}f(x) ≤ C_ε S(x) + e_j(x)` (the right
  side is bounded above by `C_ε S(x) + ε`, hence cobounded), and
  `liminf_j (C_ε S(x) + e_j(x)) = C_ε S(x) + e(x)` (`Filter.liminf_const_add`).

Reused (exact names): `Walks.greenFn_nonneg`, `Walks.one_le_greenFn_self` (WalksDefs);
`CritFPTAS.SCClkRows.Tlim`, `ApproxCyc`, `PotLe`, `C12GTStmt`, `C12ApproxStmt`, `TlimApproxStmt`
(SCClkRowsDefs / SCClkRowsDefsStmt). Mathlib: `Filter.liminf_le_liminf`, `Filter.liminf_const_add`,
`Filter.le_liminf_of_le`, `Filter.eventually_lt_of_lt_liminf`, `Filter.eventually_all`,
`Filter.isBoundedUnder_of`, `Filter.isCoboundedUnder_ge_of_le`, `Filter.Eventually.exists`,
`le_of_forall_pos_le_add`, `Finset.single_le_sum`, `le_mul_of_one_le_left`. AI work, not
human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph Filter

section tlimApproxHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- A nonnegative function with `‖e‖_G ≤ K` is pointwise `≤ K`, since `G(x,x) ≥ 1` and `G ≥ 0`
(design log J6: "`e_j ≤ ε` pointwise since `G(y,y) = 1`"). -/
theorem tlim_approx_le_of_potLe {e : V → ℝ} (he0 : ∀ x, 0 ≤ e x) {K : ℝ} (hK : PotLe G d e K)
    (x : V) : e x ≤ K := by
  have h1 : Walks.greenFn G d x x * e x ≤ ∑ y, Walks.greenFn G d x y * e y :=
    Finset.single_le_sum (f := fun y => Walks.greenFn G d x y * e y)
      (fun y _ => mul_nonneg (Walks.greenFn_nonneg G d x y) (he0 y)) (Finset.mem_univ x)
  have h2 : e x ≤ Walks.greenFn G d x x * e x :=
    le_mul_of_one_le_left (he0 x) (Walks.one_le_greenFn_self G d x)
  exact h2.trans (h1.trans (hK x))

/-- The pointwise `liminf` of a sequence in `[0, B]` is nonnegative. -/
theorem tlim_approx_liminf_nonneg (u : ℕ → ℝ) {B : ℝ} (hu0 : ∀ j, 0 ≤ u j)
    (huB : ∀ j, u j ≤ B) : 0 ≤ liminf u atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop huB) (Eventually.of_forall hu0)

/-- **Fatou on finite sums** for the potential norm: if `e_j ≥ 0` and `‖e_j‖_G ≤ K` for every `j`,
then `‖liminf_j e_j‖_G ≤ K`. -/
theorem tlim_approx_potLe_liminf (e : ℕ → V → ℝ) (he0 : ∀ j y, 0 ≤ e j y) {K : ℝ}
    (hK : ∀ j, PotLe G d (e j) K) :
    PotLe G d (fun y => liminf (fun j => e j y) atTop) K := by
  intro x
  show ∑ y, Walks.greenFn G d x y * liminf (fun j => e j y) atTop ≤ K
  have hG0 : ∀ y, 0 ≤ Walks.greenFn G d x y := fun y => Walks.greenFn_nonneg G d x y
  set M : ℝ := ∑ y, Walks.greenFn G d x y with hM
  have hM0 : 0 ≤ M := sum_nonneg fun y _ => hG0 y
  refine le_of_forall_pos_le_add fun t ht => ?_
  have hM1 : 0 < M + 1 := by linarith
  set η : ℝ := t / (M + 1) with hη
  have hη0 : 0 < η := div_pos ht hM1
  have hev : ∀ᶠ j in atTop, ∀ y, liminf (fun j => e j y) atTop - η < e j y := by
    rw [eventually_all]
    intro y
    exact eventually_lt_of_lt_liminf (sub_lt_self _ hη0) (isBoundedUnder_of ⟨0, fun j => he0 j y⟩)
  obtain ⟨j, hj⟩ := hev.exists
  have h1 : ∑ y, Walks.greenFn G d x y * (liminf (fun j => e j y) atTop - η) ≤
      ∑ y, Walks.greenFn G d x y * e j y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hj y).le (hG0 y)
  have h2 : ∑ y, Walks.greenFn G d x y * (liminf (fun j => e j y) atTop - η) =
      ∑ y, Walks.greenFn G d x y * liminf (fun j => e j y) atTop - η * M := by
    rw [hM, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have h3 : η * M ≤ t := by
    have : η * (M + 1) = t := by rw [hη]; field_simp
    nlinarith
  have h4 := hK j x
  linarith

end tlimApproxHelpers

/-- **[TLIM-CYC]** under its plan name (§11.2); signature verbatim from the frozen template
(`SCClkRowsNodes.lean` v1 line 556, `PlanSigs.lean`), with the `may_assume` hypotheses
`H_c12_GT`, `H_c12_approx` appended. (clocks.md (C12) "Moreover `T` preserves approximation by
cycles", passed to the limit `j → ∞` as in design log J6.) -/
theorem tlim_approx {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Unit → V → ℝ)
    (hf0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ f V G () x)
    (hf : ApproxCyc d f)
    (H_c12_GT : C12GTStmt d)
    (H_c12_approx : C12ApproxStmt d) :
    ApproxCyc d (fun V _ _ G _ (_ : Unit) => Tlim G d α δ Cq (f V G ())) := by
  obtain ⟨CT, -, hT⟩ := H_c12_GT hα0 hα1 hδ0 hδ1 hCq
  have hA := H_c12_approx hα0 hα1 hδ0 hδ1 hCq f hf0 hf
  intro ε hε
  obtain ⟨Cε, R, hCR⟩ := hA ε hε
  refine ⟨Cε, R, fun V _ _ G _ hdeg _ => ?_⟩
  have hj := hCR V G hdeg
  choose e he0 hepot hle using hj
  have heε : ∀ j y, e j y ≤ ε := fun j y => tlim_approx_le_of_potLe G d (he0 j) (hepot j) y
  refine ⟨fun x => liminf (fun j => e j x) atTop,
    fun x => tlim_approx_liminf_nonneg (fun j => e j x) (fun j => he0 j x) (fun j => heε j x),
    tlim_approx_potLe_liminf G d e he0 hepot, fun x => ?_⟩
  show Tlim G d α δ Cq (f V G ()) x ≤
    Cε * ∑ y ∈ ballG G x R, cycleSum G d y + liminf (fun j => e j x) atTop
  set c : ℝ := Cε * ∑ y ∈ ballG G x R, cycleSum G d y with hc
  have ha0 : ∀ j : ℕ, 0 ≤ ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y := fun j =>
    sum_nonneg fun y _ =>
      mul_nonneg ((hT V G hdeg (j + 1) j.succ_pos).1 x y) (hf0 V G hdeg y)
  have hle' : ∀ j : ℕ, ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y ≤ c + e j x :=
    fun j => hle j x
  calc Tlim G d α δ Cq (f V G ()) x
      = liminf (fun j : ℕ => ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y) atTop := rfl
    _ ≤ liminf (fun j : ℕ => c + e j x) atTop :=
        liminf_le_liminf (Eventually.of_forall hle') (isBoundedUnder_of ⟨0, ha0⟩)
          (isCoboundedUnder_ge_of_le atTop (x := c + ε) fun j => by linarith [heε j x])
    _ = c + liminf (fun j => e j x) atTop :=
        liminf_const_add atTop (fun j => e j x) c
          (isCoboundedUnder_ge_of_le atTop fun j => heε j x)
          (isBoundedUnder_of ⟨0, fun j => he0 j x⟩)

/-- The node under the name used by the workflow task (same type as `tlim_approx`). -/
theorem tlim_approx_proof {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Unit → V → ℝ)
    (hf0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ f V G () x)
    (hf : ApproxCyc d f)
    (H_c12_GT : C12GTStmt d)
    (H_c12_approx : C12ApproxStmt d) :
    ApproxCyc d (fun V _ _ G _ (_ : Unit) => Tlim G d α δ Cq (f V G ())) :=
  tlim_approx hd hα0 hα1 hδ0 hδ1 hCq f hf0 hf H_c12_GT H_c12_approx

/-- Consumer form: from the two `may_assume` propositions, the node discharges `TlimApproxStmt d`
(`SCClkRowsDefsStmt.lean`), used by `covrow_le`. -/
theorem tlim_approx_asStmt {d : ℕ} (hd : 2 ≤ d) (H_c12_GT : C12GTStmt d)
    (H_c12_approx : C12ApproxStmt d) : TlimApproxStmt d :=
  fun hα0 hα1 hδ0 hδ1 hCq f hf0 hf =>
    tlim_approx hd hα0 hα1 hδ0 hδ1 hCq f hf0 hf H_c12_GT H_c12_approx

end NP
end SCClkRows
end CritFPTAS
