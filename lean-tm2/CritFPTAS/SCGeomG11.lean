import CritFPTAS.SCGeomShape

/-!
# Probe 3, track GEOM (Lean leg), part 3: (G11) per shape on the ADL

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMG11.lean` (sha256 `4d26c7fe0d6d4fca3f3ef5316f4bc78321c6cd2213a3a191e23c96434864f774`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGeom` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root.  **FORMAL-COND**.

`geometry.md:109–114`: "For a cycle of length one or two having ordinary rows only on the cycle,
let `g_i` be its sum at a single ordinary position, or `K_ij` the sum with both ordinary positions
fixed if there are two.  Then `‖g‖₂ + ‖K‖_HS ≤ C^k d^{−cM} √Z`, `‖K‖_{2→2} ≤ C^k d^{−cM}`.  Use (G5)
and the inequality between the sum of squares in a row and its squared sum for the first
statement.  For the second, remove all trees with the incoming exponential gain.  Holding one
vertex fixed gives row sums bounded by `C^k d^{−γ m₂/2}` by (G6).  For column sums the gain is
`C^k d^{−γ m₁/2}`.  Apply Schur's test."

* `pivMass` — `g_i` of one shape: the component mass with the issuing pivot of the named row `R`
  constrained to `i` (`restrictAt` by the pivot indicator; `geometry.md:60` "`f_v(i)` … with its
  issuing pivot constrained to `i`").  `pivMass_eq`: `= Σ_{λ at i} μ_R(λ) F_R(λ)`.
* `pairMass` — `K_{pq}` of one shape and orientation: both issuing pivots constrained.
  `pairMass_row`, `pairMass_col`: its row sums are `pivMass` at `R`, its column sums `pivMass` at
  `Q` (partition of unity; exact identities).
* `g11_class2_shape`: `Σ_i g_i² ≤ (∏_{off} a_v)² · Q₇` from (G7) (`geometry.md:77`).
* `g11_class3_shape`: `K ≥ 0`, rows `≤ M_p·Π·S_R`, columns `≤ M_q·Π·S_Q` ((G6) suprema, **no
  `Z`**), `‖K‖²_HS ≤ Π²·Q₇`.
* `g11_schur_rate`: with the label loss `e^{εm}` at the fixed pivot (`ties.md:50`) and the (G6)
  rates, `√(row·col) ≤ C_p C_sf Π · e^{ε(A+B)L/2} d^{−γ(A+B)/4}`: the decay is in `A + B` jointly,
  with no length comparability (derivation A's R-G2: the row bound alone does not decay when the
  fixed vertex is long, `rowonly_not_bounded`).

Named hypotheses: `haoff` ((G4)₁, `geometry.md:51`, `:114` "remove all trees"), `hG7` ((G7),
`geometry.md:77`; loop form `:79`), `hSR`, `hSQ` ((G6) supremum, `geometry.md:69`), `hpivR`,
`hpivQ` (label mass at a fixed issuing pivot, the rows of (G1) `geometry.md:7` with the label
loss of `ties.md:50`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- `g_i` of one shape: the issuing pivot of `R` constrained to `i`. -/
def pivMass {I : Type*} [DecidableEq I] (D : Diagram ι Λ) (ℓ₀ : Λ) (T : Finset ι) (R : ι)
    (pivR : Λ → I) (i : I) : ℝ :=
  (restrictAt D R (pivInd pivR i)).massOn ℓ₀ T

theorem pivMass_eq {I : Type*} [DecidableEq I] (D : Diagram ι Λ) (ℓ₀ : Λ) {T : Finset ι}
    {R : ι} (hR : R ∈ T) (pivR : Λ → I) (i : I) :
    pivMass D ℓ₀ T R pivR i =
      ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i), D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ T := by
  unfold pivMass
  rw [massOn_restrictAt D ℓ₀ hR, sum_filter]
  refine sum_congr rfl fun ℓ _ => ?_
  unfold pivInd
  split_ifs <;> ring

theorem pivMass_nonneg {I : Type*} [DecidableEq I] (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (T : Finset ι) (R : ι) (pivR : Λ → I) (i : I) : 0 ≤ pivMass D ℓ₀ T R pivR i :=
  massOn_nonneg _ (restrictAt_pos D hD R (pivInd_nonneg pivR i)) ℓ₀ T

/-- **(G11), class 2, one shape** (`geometry.md:114` "Use (G5)…"): trees removed by `adl_tree` on
the pinned diagram, then (G7). -/
theorem g11_class2_shape {I : Type*} [Fintype I] [DecidableEq I] {Q : ℝ}
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C)
    (hR : R ∈ C) (aoff : ι → ℝ) (haoff : ∀ v ∈ T \ C, D.FwdBd v (aoff v)) (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
      D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Q) :
    ∑ i, pivMass D ℓ₀ T R pivR i ^ 2 ≤ (∏ v ∈ T \ C, aoff v) ^ 2 * Q := by
  have : Nonempty Λ := ⟨ℓ₀⟩
  set Pt := ∏ v ∈ T \ C, aoff v with hPtdef
  have hPt0 : 0 ≤ Pt := prod_nonneg fun v hv => fwdBd_nonneg D hD ℓ₀ (haoff v hv)
  have hle : ∀ i, pivMass D ℓ₀ T R pivR i ≤
      Pt * ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i), D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C := by
    intro i
    rw [pivMass_eq D ℓ₀ (hCT hR), mul_sum]
    refine sum_le_sum fun ℓ _ => ?_
    have := pin_tree_le D hD ℓ₀ hT hC hCT hper hR aoff haoff ℓ
    have h := mul_le_mul_of_nonneg_left this (hD.1 R ℓ)
    linarith
  have hsq : ∀ i, pivMass D ℓ₀ T R pivR i ^ 2 ≤
      Pt ^ 2 * (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := by
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (pivMass_nonneg D hD ℓ₀ T R pivR i) (hle i) 2
  calc ∑ i, pivMass D ℓ₀ T R pivR i ^ 2
      ≤ ∑ i, Pt ^ 2 * (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
          D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := sum_le_sum fun i _ => hsq i
    _ = Pt ^ 2 * ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
          D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 := by rw [mul_sum]
    _ ≤ Pt ^ 2 * Q := mul_le_mul_of_nonneg_left hG7 (sq_nonneg _)

/-- (G11), class 2, with rates: `‖g^σ‖₂² ≤ C_f^{2|T∖C|} C_q7 d^{−2γM_off − c₁(A+B)} Z`. -/
theorem g11_class2_rate {I : Type*} [Fintype I] [DecidableEq I] {γ c₁ L Cf Cq7 : ℝ}
    (hγ : 0 ≤ γ) (hCf : 0 ≤ Cf) (hCq7 : 0 ≤ Cq7)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (AB Z : ℝ) (hZ : 0 ≤ Z)
    (aoff : ι → ℝ) (haoff : ∀ v ∈ T \ C, D.FwdBd v (aoff v))
    (haoffr : ∀ v ∈ T \ C, aoff v ≤ Cf * dneg L (γ * m v)) (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
      D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * AB) * Z) :
    ∑ i, pivMass D ℓ₀ T R pivR i ^ 2 ≤
      (Cf ^ (T \ C).card) ^ 2 * Cq7 * Z *
        dneg L (2 * γ * (∑ v ∈ T \ C, m v) + c₁ * AB) := by
  have : Nonempty Λ := ⟨ℓ₀⟩
  have h1 := g11_class2_shape D hD ℓ₀ hT hC hCT hper hR aoff haoff pivR hG7
  have h0 : ∀ v ∈ T \ C, 0 ≤ aoff v := fun v hv => fwdBd_nonneg D hD ℓ₀ (haoff v hv)
  have h2 := prod_aoff_le aoff m h0 haoffr
  have hPt0 : 0 ≤ ∏ v ∈ T \ C, aoff v := prod_nonneg h0
  have h3 : (∏ v ∈ T \ C, aoff v) ^ 2 ≤
      (Cf ^ (T \ C).card * dneg L (γ * ∑ v ∈ T \ C, m v)) ^ 2 :=
    pow_le_pow_left₀ hPt0 h2 2
  refine h1.trans ?_
  calc (∏ v ∈ T \ C, aoff v) ^ 2 * (Cq7 * dneg L (c₁ * AB) * Z)
      ≤ (Cf ^ (T \ C).card * dneg L (γ * ∑ v ∈ T \ C, m v)) ^ 2 *
          (Cq7 * dneg L (c₁ * AB) * Z) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (Cf ^ (T \ C).card) ^ 2 * Cq7 * Z *
          (dneg L (γ * ∑ v ∈ T \ C, m v) * dneg L (γ * ∑ v ∈ T \ C, m v) *
            dneg L (c₁ * AB)) := by ring
    _ = _ := by rw [← dneg_add, ← dneg_add]; ring_nf

/-! ## Class 3: two names on a two-cycle -/

/-- `K_{pq}` of one shape and orientation: both issuing pivots constrained. -/
def pairMass {I : Type*} [DecidableEq I] (D : Diagram ι Λ) (ℓ₀ : Λ) (T : Finset ι) (R Q : ι)
    (pivR pivQ : Λ → I) (p q : I) : ℝ :=
  (restrictAt (restrictAt D R (pivInd pivR p)) Q (pivInd pivQ q)).massOn ℓ₀ T

theorem pairMass_nonneg {I : Type*} [DecidableEq I] (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ)
    (T : Finset ι) (R Q : ι) (pivR pivQ : Λ → I) (p q : I) :
    0 ≤ pairMass D ℓ₀ T R Q pivR pivQ p q :=
  massOn_nonneg _ (restrictAt_pos _ (restrictAt_pos D hD R (pivInd_nonneg pivR p)) Q
    (pivInd_nonneg pivQ q)) ℓ₀ T

/-- Row sums of `K` are the class-2 vector at `R` ("Holding one vertex fixed"). -/
theorem pairMass_row {I : Type*} [Fintype I] [DecidableEq I] (D : Diagram ι Λ) (ℓ₀ : Λ)
    {T : Finset ι} {R Q : ι} (hQ : Q ∈ T) (pivR pivQ : Λ → I) (p : I) :
    ∑ q, pairMass D ℓ₀ T R Q pivR pivQ p q = pivMass D ℓ₀ T R pivR p := by
  unfold pairMass pivMass
  exact sum_massOn_restrictAt _ ℓ₀ hQ (fun q => pivInd pivQ q) (sum_pivInd pivQ)

/-- Column sums of `K` are the class-2 vector at `Q`. -/
theorem pairMass_col {I : Type*} [Fintype I] [DecidableEq I] (D : Diagram ι Λ) (ℓ₀ : Λ)
    {T : Finset ι} {R Q : ι} (hRQ : R ≠ Q) (hR : R ∈ T) (pivR pivQ : Λ → I) (q : I) :
    ∑ p, pairMass D ℓ₀ T R Q pivR pivQ p q = pivMass D ℓ₀ T Q pivQ q := by
  unfold pairMass pivMass
  simp_rw [restrictAt_comm D hRQ]
  exact sum_massOn_restrictAt _ ℓ₀ hR (fun p => pivInd pivR p) (sum_pivInd pivR)

/-- `g_p ≤ M_p · sup F_R` ((G6) supremum times the label mass at a fixed pivot). -/
theorem pivMass_le_sup {I : Type*} [DecidableEq I] (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ)
    {T : Finset ι} {R : ι} (hR : R ∈ T) (pivR : Λ → I) (p : I) {Mp SR : ℝ} (hSR0 : 0 ≤ SR)
    (hSR : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ T ≤ SR)
    (hpiv : ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = p), D.μ R ℓ ≤ Mp) :
    pivMass D ℓ₀ T R pivR p ≤ Mp * SR := by
  rw [pivMass_eq D ℓ₀ hR]
  calc ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = p), D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ T
      ≤ ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = p), D.μ R ℓ * SR :=
        sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hSR ℓ) (hD.1 R ℓ)
    _ = (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = p), D.μ R ℓ) * SR := by rw [sum_mul]
    _ ≤ Mp * SR := mul_le_mul_of_nonneg_right hpiv hSR0

/-- **(G11), class 3, one shape and orientation** (`geometry.md:114`).  `C = {R, Q}` is the
two-cycle; `Π = ∏_{off} a_v` the tree factor; `S_R, S_Q` the (G6) suprema on the cycle; `M_p,
M_q` the label masses at a fixed issuing pivot; `Q₇` the (G7) bound at `R`.  Row and column sums
are bounded by suprema only: **no factor `Z`**. -/
theorem g11_class3_shape {I : Type*} [Fintype I] [DecidableEq I] {SR SQ Mp Mq Q₇ : ℝ}
    (hSR0 : 0 ≤ SR) (hSQ0 : 0 ≤ SQ)
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R Q : ι} (hRQ : R ≠ Q)
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C)
    (hR : R ∈ C) (hQ : Q ∈ C) (aoff : ι → ℝ) (haoff : ∀ v ∈ T \ C, D.FwdBd v (aoff v))
    (pivR pivQ : Λ → I)
    (hSR : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ SR) (hSQ : ∀ ℓ, (D.pin Q ℓ).massOn ℓ₀ C ≤ SQ)
    (hpivR : ∀ p, ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = p), D.μ R ℓ ≤ Mp)
    (hpivQ : ∀ q, ∑ ℓ ∈ univ.filter (fun ℓ => pivQ ℓ = q), D.μ Q ℓ ≤ Mq)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
      D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Q₇) :
    (∀ p q, 0 ≤ pairMass D ℓ₀ T R Q pivR pivQ p q) ∧
    (∀ p, ∑ q, pairMass D ℓ₀ T R Q pivR pivQ p q ≤ Mp * ((∏ v ∈ T \ C, aoff v) * SR)) ∧
    (∀ q, ∑ p, pairMass D ℓ₀ T R Q pivR pivQ p q ≤ Mq * ((∏ v ∈ T \ C, aoff v) * SQ)) ∧
    ∑ p, ∑ q, pairMass D ℓ₀ T R Q pivR pivQ p q ^ 2 ≤ (∏ v ∈ T \ C, aoff v) ^ 2 * Q₇ := by
  have : Nonempty Λ := ⟨ℓ₀⟩
  have hPt0 : 0 ≤ ∏ v ∈ T \ C, aoff v := prod_nonneg fun v hv => fwdBd_nonneg D hD ℓ₀ (haoff v hv)
  have hFR : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ T ≤ (∏ v ∈ T \ C, aoff v) * SR := fun ℓ =>
    (pin_tree_le D hD ℓ₀ hT hC hCT hper hR aoff haoff ℓ).trans
      (mul_le_mul_of_nonneg_left (hSR ℓ) hPt0)
  have hFQ : ∀ ℓ, (D.pin Q ℓ).massOn ℓ₀ T ≤ (∏ v ∈ T \ C, aoff v) * SQ := fun ℓ =>
    (pin_tree_le D hD ℓ₀ hT hC hCT hper hQ aoff haoff ℓ).trans
      (mul_le_mul_of_nonneg_left (hSQ ℓ) hPt0)
  refine ⟨fun p q => pairMass_nonneg D hD ℓ₀ T R Q pivR pivQ p q, fun p => ?_, fun q => ?_, ?_⟩
  · rw [pairMass_row D ℓ₀ (hCT hQ)]
    exact pivMass_le_sup D hD ℓ₀ (hCT hR) pivR p (mul_nonneg hPt0 hSR0) hFR (hpivR p)
  · rw [pairMass_col D ℓ₀ hRQ (hCT hR)]
    exact pivMass_le_sup D hD ℓ₀ (hCT hQ) pivQ q (mul_nonneg hPt0 hSQ0) hFQ (hpivQ q)
  · calc ∑ p, ∑ q, pairMass D ℓ₀ T R Q pivR pivQ p q ^ 2
        ≤ ∑ p, (∑ q, pairMass D ℓ₀ T R Q pivR pivQ p q) ^ 2 :=
          hs_le_rowsq _ (pairMass_nonneg D hD ℓ₀ T R Q pivR pivQ)
      _ = ∑ p, pivMass D ℓ₀ T R pivR p ^ 2 := by
          refine sum_congr rfl fun p _ => ?_
          rw [pairMass_row D ℓ₀ (hCT hQ)]
      _ ≤ _ := g11_class2_shape D hD ℓ₀ hT hC hCT hper hR aoff haoff pivR hG7

/-- **(G11) operator rate** (derivation A's R-G2, in the ADL constants): with
`M_p ≤ C_p e^{εAL}` (the fixed label keeps its own loss), `S_R ≤ C_sf d^{−γB/2}`,
`M_q ≤ C_p e^{εBL}`, `S_Q ≤ C_sf d^{−γA/2}`, the Schur constant `√(row·col)` is at most
`C_p C_sf Π · e^{(ε/2)(A+B)L} · d^{−(γ/4)(A+B)}`. -/
theorem g11_schur_rate {Cp Csf Pt ε γ L A B Mp Mq SR SQ : ℝ} (hCp : 0 ≤ Cp) (hCsf : 0 ≤ Csf)
    (hPt : 0 ≤ Pt) (hMp0 : 0 ≤ Mp) (hMq0 : 0 ≤ Mq) (hSR0 : 0 ≤ SR) (hSQ0 : 0 ≤ SQ)
    (hMp : Mp ≤ Cp * Real.exp (ε * A * L)) (hMq : Mq ≤ Cp * Real.exp (ε * B * L))
    (hSR : SR ≤ Csf * dneg L (γ / 2 * B)) (hSQ : SQ ≤ Csf * dneg L (γ / 2 * A)) :
    Real.sqrt ((Mq * (Pt * SQ)) * (Mp * (Pt * SR))) ≤
      Cp * Csf * Pt * Real.exp (ε / 2 * (A + B) * L) * dneg L (γ / 4 * (A + B)) := by
  have hX : (Mq * (Pt * SQ)) * (Mp * (Pt * SR)) ≤
      (Cp * Real.exp (ε * B * L) * (Pt * (Csf * dneg L (γ / 2 * A)))) *
        (Cp * Real.exp (ε * A * L) * (Pt * (Csf * dneg L (γ / 2 * B)))) := by
    apply mul_le_mul
    · exact mul_le_mul hMq (mul_le_mul_of_nonneg_left hSQ hPt) (mul_nonneg hPt hSQ0)
        (by positivity)
    · exact mul_le_mul hMp (mul_le_mul_of_nonneg_left hSR hPt) (mul_nonneg hPt hSR0)
        (by positivity)
    · exact mul_nonneg hMp0 (mul_nonneg hPt hSR0)
    · positivity
  have e : (Cp * Real.exp (ε * B * L) * (Pt * (Csf * dneg L (γ / 2 * A)))) *
        (Cp * Real.exp (ε * A * L) * (Pt * (Csf * dneg L (γ / 2 * B)))) =
      (Cp * Csf * Pt * Real.exp (ε / 2 * (A + B) * L) * dneg L (γ / 4 * (A + B))) ^ 2 := by
    unfold dneg
    have h1 : Real.exp (ε * B * L) * Real.exp (-(γ / 2 * A * L)) * Real.exp (ε * A * L) *
        Real.exp (-(γ / 2 * B * L)) =
        (Real.exp (ε / 2 * (A + B) * L) * Real.exp (-(γ / 4 * (A + B) * L))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    calc (Cp * Real.exp (ε * B * L) * (Pt * (Csf * Real.exp (-(γ / 2 * A * L))))) *
          (Cp * Real.exp (ε * A * L) * (Pt * (Csf * Real.exp (-(γ / 2 * B * L)))))
        = (Cp * Csf * Pt) ^ 2 * (Real.exp (ε * B * L) * Real.exp (-(γ / 2 * A * L)) *
            Real.exp (ε * A * L) * Real.exp (-(γ / 2 * B * L))) := by ring
      _ = _ := by rw [h1]; ring
  rw [e] at hX
  calc Real.sqrt _ ≤ Real.sqrt ((Cp * Csf * Pt * Real.exp (ε / 2 * (A + B) * L) *
        dneg L (γ / 4 * (A + B))) ^ 2) := Real.sqrt_le_sqrt hX
    _ = _ := Real.sqrt_sq (by positivity)

/-- **Negative control (R-G2)**: the row bound alone, `C e^{εAL}` at `B = 0`, is unbounded in the
length `A` of the fixed vertex (derivation A's `g11_rowonly_fails`).  So no single row bound
`C^k d^{−γ m₂/2}` uniform in `m₁` exists once labels carry `e^{εm}`; only the Schur product
decays. -/
theorem rowonly_not_bounded {C ε L : ℝ} (hC : 0 < C) (hε : 0 < ε) (hL : 0 < L) (M : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ M < C * Real.exp (ε * A * L) := by
  refine ⟨(|M| / C + 1) / (ε * L), by positivity, ?_⟩
  have h1 : ε * ((|M| / C + 1) / (ε * L)) * L = |M| / C + 1 := by field_simp
  rw [h1]
  have h2 : |M| / C + 1 + 1 ≤ Real.exp (|M| / C + 1) := by
    have := Real.add_one_le_exp (|M| / C + 1); linarith
  have h3 : M ≤ |M| := le_abs_self M
  have h4 : C * (|M| / C + 1) = |M| + C := by field_simp
  have h5 : C * (|M| / C + 1) < C * Real.exp (|M| / C + 1) :=
    mul_lt_mul_of_pos_left (by linarith) hC
  linarith

end CritFPTAS.SCGeom
