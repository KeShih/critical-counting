import CriticalCounting.Walks.Prop31.Wire9.CalSym
import CriticalCounting.Walks.Prop31.Glue.All

/-!
# Walks Prop 3.1, lane L17 (Wire9): calibrated rows at one node, lifted recursion (B4.1.2, O9)

Paper (§9.1, tex 707–716):

> Set `W = e^{h(X)}(Y¹ − Y⁰)` [...] Then `−W = E_i K_i W_i` [...] Along the path [...] put
> `Z_j = (−1)^j W̃_j u`. [...] With `B² = E_i|X_i|² + J`, conditions (eq:row) hold [...]

Blueprint B4.1.2 (lifted: `−W̃ = E_i K̃_i W̃_i`), O9 (row quantities `K_i`, `A_i = K̃_i − K_i`, `B`).

All functions live on `ι = 𝒜_s` (L12's `AsgS`, weights `piW`), lifted by L12's `LiftSys`
`liftSysL6` of L6's lifts. A node is L13's pair `(Wf, β)` (residual map, dart); `v` is the target.

## Main statements
* node functions `nY0`, `nY1` (compared angles), `cY0`, `cY1` (candidate children), `nJ` (mask at
  the site), `nK` (L10's `calibK`), `nB` (`√(B₀² + J)`), `nW` / `cW` (`calW`, i.e. L13's `nodeW`).
* `node_rec_pt`: at a node with site alive (outside `U`), predecessor dead and site `≠ v`:
  `Y^κ = (1 − J) F(children κ)` pointwise.
* **`node_cal_pt`**: `W = −d⁻¹ Σ_i K_i W_i` pointwise; **`node_cal_lift`**: lifted,
  `W̃ u = −vavg_i (K̃_i W̃_i u)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Moment CriticalCounting.Walks.Prop31.Transport
  CriticalCounting.Walks.Prop31.Sec8 CriticalCounting.Walks.Prop31.Glue

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (s : ℕ)

section Funs

variable (v : V) (Wf : Asg Ω → Finset V) (β : Option (Dart V d))

variable (G) in
/-- Compared angle `Y⁰` at the node. -/
def nY0 : AsgS Ω s → ℝ := fun a => angO G d (Wf a.1) (β.map Prod.fst)
variable (G) in
/-- Compared angle `Y¹` (with `v` deleted). -/
def nY1 : AsgS Ω s → ℝ := fun a => angO G d ((Wf a.1).erase v) (β.map Prod.fst)
/-- Candidate child angles, recursion `0`. -/
def cY0 (i : Fin d) : AsgS Ω s → ℝ := fun a => angO G d (chRes P (Wf a.1) β i) (slotNbO P β i)
/-- Candidate child angles, recursion `1`. -/
def cY1 (i : Fin d) : AsgS Ω s → ℝ :=
  fun a => angO G d ((chRes P (Wf a.1) β i).erase v) (slotNbO P β i)
/-- The mask `J = 1[site ∈ U]`. -/
def nJ : AsgS Ω s → ℝ := fun a => match β with
  | none => 0
  | some b => if b.1 ∈ Asg.U Dw a.1 then 1 else 0

variable (κ₀ b : ℝ)

/-- Calibrated row coefficient `K_i` (L10 `calibK` of the child tuples). -/
def nK (i : Fin d) : AsgS Ω s → ℝ := fun a =>
  calibK d κ₀ b (fun k => cY0 P s Wf β k a) (fun k => cY1 P s v Wf β k a) (nJ Dw s β a) i
/-- `B = √(B₀²(children) + J)`. -/
def nB : AsgS Ω s → ℝ := fun a =>
  √(B0sq (fun k => cY0 P s Wf β k a) (fun k => cY1 P s v Wf β k a) + nJ Dw s β a)
variable (G) in
/-- `W = calW(Y⁰, Y¹)` at the node. -/
def nW : AsgS Ω s → ℂ := fun a => (calW d κ₀ b (nY0 G s Wf β a) (nY1 G s v Wf β a) : ℂ)
/-- `W_i = calW(y_i, y'_i)` at candidate child `i`. -/
def cW (i : Fin d) : AsgS Ω s → ℂ :=
  fun a => (calW d κ₀ b (cY0 P s Wf β i a) (cY1 P s v Wf β i a) : ℂ)

lemma nJ_01 (a : AsgS Ω s) : nJ Dw s β a = 0 ∨ nJ Dw s β a = 1 := by
  unfold nJ; rcases β with _ | b
  · exact Or.inl rfl
  · simp only; split_ifs <;> simp

lemma nW_eq_res : nW G s v Wf β κ₀ b = res s (nodeW G d κ₀ b v Wf (β.map Prod.fst)) := rfl

lemma cW_eq_res (i : Fin d) : cW P s v Wf β κ₀ b i =
    res s (nodeW G d κ₀ b v (fun a => chRes P (Wf a) β i) (slotNbO P β i)) := rfl

end Funs

/-- **The hard-core recursion for both compared systems** at a node whose site is outside `U`
exactly when it is alive, whose predecessor is never alive, and whose site is not `v`. -/
lemma node_rec_pt (hd : 2 ≤ d) (v : V) (Wf : Asg Ω → Finset V) (bt : Dart V d)
    (hmem : ∀ a, bt.1 ∈ Wf a ↔ bt.1 ∉ Asg.U Dw a)
    (hpred : ∀ u, P.nbr bt.1 bt.2 = some u → ∀ a, u ∉ Wf a) (hv : bt.1 ≠ v) (a : AsgS Ω s) :
    nY0 G s Wf (some bt) a = (1 - nJ Dw s (some bt) a) *
        angF (lamC d) (fun k => cY0 P s Wf (some bt) k a) ∧
      nY1 G s v Wf (some bt) a = (1 - nJ Dw s (some bt) a) *
        angF (lamC d) (fun k => cY1 P s v Wf (some bt) k a) := by
  by_cases hU : bt.1 ∈ Asg.U Dw a.1
  · have h1 : bt.1 ∉ Wf a.1 := fun h => ((hmem a.1).1 h) hU
    have hJ : nJ Dw s (some bt) a = 1 := by simp [nJ, hU]
    rw [hJ, sub_self, zero_mul, zero_mul]
    refine ⟨?_, ?_⟩
    · simp [nY0, angO, hcAngle, h1]
    · simp [nY1, angO, hcAngle, h1]
  · have h1 : bt.1 ∈ Wf a.1 := (hmem a.1).2 hU
    have hJ : nJ Dw s (some bt) a = 0 := by simp [nJ, hU]
    rw [hJ, sub_zero, one_mul, one_mul]
    refine ⟨angO_gibbs P hd h1 fun u hu => hpred u hu a.1, ?_⟩
    have h2 : bt.1 ∈ (Wf a.1).erase v := mem_erase.2 ⟨hv, h1⟩
    have := angO_gibbs P hd h2 fun u hu h => hpred u hu a.1 (mem_of_mem_erase h)
    rw [nY1, Option.map_some, this]
    congr 1
    funext k
    simp only [cY1, chRes]
    congr 1
    ext z; simp only [mem_sdiff, mem_erase]; tauto

/-- **B4.1.2 pointwise**: `W = −d⁻¹ Σ_i K_i W_i`. -/
theorem node_cal_pt (hd : 2 ≤ d) (v : V) (Wf : Asg Ω → Finset V) (bt : Dart V d) (κ₀ b : ℝ)
    (hmem : ∀ a, bt.1 ∈ Wf a ↔ bt.1 ∉ Asg.U Dw a)
    (hpred : ∀ u, P.nbr bt.1 bt.2 = some u → ∀ a, u ∉ Wf a) (hv : bt.1 ≠ v) (a : AsgS Ω s) :
    nW G s v Wf (some bt) κ₀ b a =
      -∑ i, ((d : ℂ)⁻¹ * (nK P Dw s v Wf (some bt) κ₀ b i a : ℂ)) * cW P s v Wf (some bt) κ₀ b i a := by
  obtain ⟨h0, h1⟩ := node_rec_pt P Dw s hd v Wf bt hmem hpred hv a
  have h := cal_symbol hd κ₀ b (fun k => cY0 P s Wf (some bt) k a)
    (fun k => cY1 P s v Wf (some bt) k a) (nJ_01 Dw s (some bt) a)
  simp only [nW, cW, nK]
  rw [h0, h1, h]
  push_cast
  rfl

/-- **B4.1.2 lifted**: `W̃ u = −vavg_i (K̃_i W̃_i u)` for any `LiftSys` (same sign throughout). -/
theorem node_cal_lift (hd : 2 ≤ d) {w : AsgS Ω s → ℝ} (Λ : LiftSys (AsgS Ω s) w) (sg : Bool)
    (v : V) (Wf : Asg Ω → Finset V) (bt : Dart V d) (κ₀ b : ℝ)
    (hmem : ∀ a, bt.1 ∈ Wf a ↔ bt.1 ∉ Asg.U Dw a)
    (hpred : ∀ u, P.nbr bt.1 bt.2 = some u → ∀ a, u ∉ Wf a) (hv : bt.1 ≠ v)
    (u : AsgS Ω s → ℂ) :
    Λ.L sg (nW G s v Wf (some bt) κ₀ b) u =
      -vavg (fun i => Λ.Lr sg (nK P Dw s v Wf (some bt) κ₀ b i)
        (Λ.L sg (cW P s v Wf (some bt) κ₀ b i) u)) := by
  have hsym : nW G s v Wf (some bt) κ₀ b =
      -∑ i, (fun a => (d : ℂ)⁻¹ * cx (nK P Dw s v Wf (some bt) κ₀ b i) a) *
        cW P s v Wf (some bt) κ₀ b i := by
    funext a
    rw [node_cal_pt P Dw s hd v Wf bt κ₀ b hmem hpred hv a]
    simp [cx, Finset.sum_apply, Pi.mul_apply]
  rw [hsym, Λ.map_neg, Λ.map_sum]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply]
  unfold vavg
  rw [neg_inj, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Λ.map_mul, Λ.map_smul_const]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LiftSys.Lr]

end CriticalCounting.Walks.Prop31.Wire9
