import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCTransportFinal

/-!
# TRANSPORT-B: proved helpers and the assemblies from the Prop forms (sorry-free)

Design report: `formalization/reports/SCLARGE-design.md` §§3–5. Every theorem here is proved; the
assemblies take the open nodes and the POSITIVE interface statements as **hypotheses** (their frozen
`Prop` forms), so this module stays sorry-free and the targets in `SCTransportB.lean` are one-line
applications.

* `qf U a b = Σ_{x,y} a_x U_{xy} b_y`; `posU0_psd`: `U^0` is positive semidefinite (transport.md
  (Q7): "All entries of `U` are bounded by positive definiteness and its diagonal bound"): from (F1)
  `MU = 1` and `f^⊤Mf ≥ 0`, `g^⊤Ug = (Ug)^⊤M(Ug)`. `posU0_le`: bounded entries (from `U^0 ≤ CG` and the
  bubble bound `Walks.green_square_sum`).
* `q7_of_nodes`: (Q7) from [Q7-ATT], [Q7-RED] and (F1):
  `G_lUG_l ≤ 2 A U A + 2 (G_l−A) U (G_l−A)` (polarization and PSD), `A ≤ U_l`, bounded entries.
* `q6_core`: (F9) + (F1) give `log E exp(cΣ w_i(Kδσ)_i²) ≤ C(Θ + Tr(|K'|U^0|K'|^⊤))` (adapted from
  the POSITIVE consumer check `q6_form`); `trace_le_trRow`: the trace is at most
  `C_K² Σ_i w_i trRow(z'_i, l_i)`.
* `q6_case1_of_nodes`, `q6_case2_of_nodes`: (Q6) both cases.
* `pc_zTB1`, `pc_zTB2_of_hfix`: the fixed path costs are path costs (root `pc_theta`, `pc_V0`,
  `pc_charge`, `isPathCost_add`, `isPathCost_mono_live`).

Reused (exact names): `SCPositive.posU_nonneg`, `posUl_nonneg`, `posU_le_zero`, `posQ_nonneg`,
`hcMu_nonneg`, `hcMu_sum_one` (`SCPositiveBasic`); `Walks.green_square_sum`, `Walks.greenFn_nonneg`,
`SCPos0.pos0_bundle`, `SCPos0.posE_nonneg`, `SCPos0.greenLen_nonneg`; `SCTransport.pc_theta`,
`pc_V0`, `pc_charge`, `isPathCost_add`, `isPathCost_mono_live`, `v0_bundle` (root).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCTransportB

open Finset Walks Matrix SCPositive

/-! ## Quadratic forms -/

section qf

variable {V : Type*} [Fintype V]

/-- `Σ_{x,y} a_x U_{xy} b_y`. -/
def qf (U : Matrix V V ℝ) (a b : V → ℝ) : ℝ := ∑ x, ∑ y, a x * U x y * b y

lemma qf_eq_dot (U : Matrix V V ℝ) (a b : V → ℝ) : qf U a b = dotProduct a (U *ᵥ b) := by
  unfold qf
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Polarization: `(a+b)U(a+b) + (a−b)U(a−b) = 2aUa + 2bUb`. -/
lemma qf_polar (U : Matrix V V ℝ) (a b : V → ℝ) :
    qf U (fun x => a x + b x) (fun x => a x + b x) +
      qf U (fun x => a x - b x) (fun x => a x - b x) = 2 * qf U a a + 2 * qf U b b := by
  unfold qf
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

lemma qf_mono {U : Matrix V V ℝ} (hU : ∀ x y, 0 ≤ U x y) {a a' b b' : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) (haa : ∀ x, a x ≤ a' x) (hb : ∀ x, 0 ≤ b x) (hbb : ∀ x, b x ≤ b' x) :
    qf U a b ≤ qf U a' b' := by
  unfold qf
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h1 : a x * U x y ≤ a' x * U x y := mul_le_mul_of_nonneg_right (haa x) (hU x y)
  have h2 : 0 ≤ a' x * U x y := mul_nonneg ((ha x).trans (haa x)) (hU x y)
  exact mul_le_mul h1 (hbb y) (hb y) h2

lemma qf_le_entry {U : Matrix V V ℝ} {CU : ℝ} (hU : ∀ x y, U x y ≤ CU) {a b : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) : qf U a b ≤ CU * (∑ x, a x) * ∑ y, b y := by
  unfold qf
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have := mul_le_mul_of_nonneg_left (hU x y) (mul_nonneg (ha x) (hb y))
  nlinarith [this]

end qf

/-! ## `U^0` is positive semidefinite with bounded entries (from (F1)) -/

/-- **`U^0` is PSD** (transport.md (Q7): "by positive definiteness"): `g^⊤U g = (Ug)^⊤M(Ug) ≥ 0`
from `MU = 1` and the lower form bound `0 ≤ posQ ≤ C f^⊤Mf` of (F1). -/
theorem posU0_psd {d : ℕ} (hU : PosUStmt d) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ g : V → ℝ, 0 ≤ qf (posU G d 0) g g := by
  obtain ⟨C, hC1, H⟩ := hU
  intro V _ _ G _ hdeg g
  obtain ⟨-, -, -, -, hMU, -, hform⟩ := H V G hdeg 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
  have hf := (hform (posU G d 0 *ᵥ g)).1
  have hQ := posQ_nonneg G d hdeg (τ := 0) (fun _ => le_rfl) (posU G d 0 *ᵥ g)
  have h2 : posM G d 0 *ᵥ (posU G d 0 *ᵥ g) = g := by
    rw [mulVec_mulVec, hMU, one_mulVec]
  rw [h2] at hf
  have h1 : 0 ≤ dotProduct (posU G d 0 *ᵥ g) g := by
    by_contra hneg
    have hlt := lt_of_not_ge hneg
    nlinarith
  rw [qf_eq_dot, dotProduct_comm]
  exact h1

/-- **Bounded entries of `U^0`**: `U^0 ≤ CG` (F1) and `G(x,y)² ≤ Σ_y G(x,y)² ≤ B` (bubble). -/
theorem posU0_le {d : ℕ} (hd : 2 ≤ d) (hU : PosUStmt d) : ∃ CU : ℝ, 0 ≤ CU ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x y : V, posU G d 0 x y ≤ CU := by
  obtain ⟨C, hC1, H⟩ := hU
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  refine ⟨C * Real.sqrt (max B 0), by positivity, fun V _ _ G _ hdeg x y => ?_⟩
  obtain ⟨-, hle, -⟩ := H V G hdeg 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
  have h1 := (hle x y).2.2
  have hsq : greenFn G d x y ^ 2 ≤ max B 0 := by
    have hs := hB V G hdeg x
    have : greenFn G d x y ^ 2 ≤ ∑ y', greenFn G d x y' ^ 2 :=
      Finset.single_le_sum (f := fun y' => greenFn G d x y' ^ 2)
        (fun y' _ => sq_nonneg _) (Finset.mem_univ y)
    exact (this.trans hs).trans (le_max_left _ _)
  have hG : greenFn G d x y ≤ Real.sqrt (max B 0) :=
    Real.le_sqrt_of_sq_le hsq
  have hC0 : 0 ≤ C := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hG hC0)

/-! ## (Q7) from its nodes -/

/-- **(Q7) assembled** from [Q7-ATT], [Q7-RED] and (F1). -/
theorem q7_of_nodes {d : ℕ} (hd : 2 ≤ d) (hU : PosUStmt d) (hAtt : TrBAttStmt d)
    (hRed : TrBRedStmt d) : TrBQ7Stmt d := by
  intro Ch hCh
  obtain ⟨Ca, hCa, HA⟩ := hAtt Ch hCh
  obtain ⟨Cr, hCr, HR⟩ := hRed
  obtain ⟨CU, hCU, HU⟩ := posU0_le hd hU
  refine ⟨2 * Cr + 2 * CU * Ca ^ 2, by positivity, fun V _ _ G _ hdeg h hh hGh z l => ?_⟩
  obtain ⟨hpt, hmass⟩ := HA V G hdeg h hh hGh z l
  set a : V → ℝ := fun y => attLen G d l z y with ha
  set b : V → ℝ := fun y => greenLen G d l z y - attLen G d l z y with hb
  have ha0 : ∀ y, 0 ≤ a y := fun y => (hpt y).1
  have hb0 : ∀ y, 0 ≤ b y := fun y => by simp only [hb]; linarith [(hpt y).2.1]
  have hU0 : ∀ x y, 0 ≤ posU G d 0 x y := posU_nonneg G d 0
  have hpsd := posU0_psd hU V G hdeg
  -- the row is `a + b`
  have hrow : trRow G d l z = qf (posU G d 0) (fun x => a x + b x) (fun x => a x + b x) := by
    unfold trRow qf
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [ha, hb]; ring
  have hpol := qf_polar (posU G d 0) a b
  have hneg := hpsd (fun x => a x - b x)
  -- the attenuated part
  have hA : qf (posU G d 0) a a ≤ Cr * (SCPos0.posE G d z + ((d : ℝ)⁻¹) ^ l) := by
    refine le_trans (qf_mono hU0 ha0 (fun y => (hpt y).2.2) ha0 (fun y => (hpt y).2.2)) ?_
    have := HR V G hdeg z l
    unfold qf; exact this
  -- the lost part
  have hsb0 : 0 ≤ ∑ y, b y := Finset.sum_nonneg fun y _ => hb0 y
  have hsb : ∑ y, b y ≤ Ca * (1 + (l : ℝ)) ^ 6 * SCTransport.V0 G d h z := hmass
  have hB : qf (posU G d 0) b b ≤ CU * (Ca * (1 + (l : ℝ)) ^ 6 * SCTransport.V0 G d h z) ^ 2 := by
    refine (qf_le_entry (HU V G hdeg) hb0 hb0).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsb0 hsb 2) hCU
  have hE := SCPos0.posE_nonneg G d z
  have hdl : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
  have hV2 : 0 ≤ (1 + (l : ℝ)) ^ 12 * SCTransport.V0 G d h z ^ 2 := by positivity
  have hsplit : (Ca * (1 + (l : ℝ)) ^ 6 * SCTransport.V0 G d h z) ^ 2 =
      Ca ^ 2 * ((1 + (l : ℝ)) ^ 12 * SCTransport.V0 G d h z ^ 2) := by ring
  rw [hrow]
  unfold q7Bd
  nlinarith [mul_nonneg hCr hE, mul_nonneg hCr hdl, mul_nonneg (mul_nonneg hCU (sq_nonneg Ca)) hV2,
    mul_nonneg hCU (sq_nonneg Ca)]

/-! ## (Q6): the core reduction to the trace -/

/-- `X_i² = w_i (K δσ)_i²` for the row matrix `K' = √w K`. -/
lemma rowX_sq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ι : Type} [Fintype ι] (R : PosRows ι V) (hw : ∀ i, 0 ≤ R.wt i) (lam : V → ℝ)
    (σ : V → Bool) : ∑ i, rowX G lam R.mat σ i ^ 2 =
      ∑ i, R.wt i * (∑ y, R.coef i y * centSpin G lam σ y) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have : rowX G lam R.mat σ i = Real.sqrt (R.wt i) * ∑ y, R.coef i y * centSpin G lam σ y := by
    unfold rowX PosRows.mat; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [this, mul_pow, Real.sq_sqrt (hw i)]

/-- **(Q6) core** (transport.md §4: "By [positive comparison] (F9), the log moment is at most
`C(Θ+Tr J)`, with `J=|K'|U^τ|K'|^⊤`. Here `U^τ ≤ U = U^0` entrywise by (F1)."). Adapted from the
POSITIVE consumer check `q6_form`, with (F9) and (F1) as hypotheses. -/
theorem q6_core {d : ℕ} (hU : PosUStmt d) (hSq : PosSqStmt d) (CT : ℝ) (hCT : 0 ≤ CT) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ Θ : ℝ, 0 ≤ Θ →
        ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : PosRows ι V), (∀ i, 0 ≤ R.wt i) →
          IsF6 G d CT Θ (absMat R.mat) → ∀ lam : V → ℝ, IsSubcrit d lam →
            Real.log (∑ σ, SCProb.hcMu G lam σ *
              Real.exp (c * ∑ i, R.wt i * (∑ y, R.coef i y * centSpin G lam σ y) ^ 2)) ≤
              C * (Θ + Matrix.trace (jMat G d 0 (absMat R.mat))) := by
  obtain ⟨c, C, hc, hC, H9⟩ := hSq CT hCT
  obtain ⟨C₁, hC₁, H₁⟩ := hU
  refine ⟨c, C, hc, hC, fun V _ _ G _ hdeg Θ hΘ ι _ _ R hw hF6 lam hlam => ?_⟩
  obtain ⟨τ, hτ, -, hlaw⟩ := H9 V G hdeg Θ hΘ ι R.mat hF6
  obtain ⟨-, hUle, -⟩ := H₁ V G hdeg τ hτ
  have h1 := hlaw lam hlam
  simp only [rowX_sq G R hw lam] at h1
  have htr : Matrix.trace (jMat G d τ (absMat R.mat)) ≤
      Matrix.trace (jMat G d 0 (absMat R.mat)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hUle x y).2.1 (abs_nonneg _))
        (abs_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- **The trace of a kernel-dominated row family**: `Tr(|K'|U^0|K'|^⊤) ≤ C_K² Σ_i w_i trRow(z'_i,l_i)`
for rows `|K(i,y)| ≤ C_K G_{l_i}(z'_i,y)`. -/
theorem trace_le_trRow {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type} [Fintype ι] [DecidableEq ι] {CK : ℝ} (hCK : 0 ≤ CK)
    (R : PosRows ι V) (hR : RowsKernel G d CK R) :
    Matrix.trace (jMat G d 0 (absMat R.mat)) ≤
      CK ^ 2 * ∑ i, R.wt i * trRow G d (R.len i) (R.sorg i) := by
  unfold Matrix.trace jMat trRow
  simp only [Matrix.diag]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hw, -, hk⟩ := hR i
  have hab : ∀ y, |R.mat i y| ≤ Real.sqrt (R.wt i) * CK * greenLen G d (R.len i) (R.sorg i) y := by
    intro y
    unfold PosRows.mat
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk y) (Real.sqrt_nonneg _)
  have hsw : Real.sqrt (R.wt i) * Real.sqrt (R.wt i) = R.wt i := Real.mul_self_sqrt hw
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hU0 := posU_nonneg G d 0 x y
  have hgx := SCPos0.greenLen_nonneg G d (R.len i) (R.sorg i) x
  have hgy := SCPos0.greenLen_nonneg G d (R.len i) (R.sorg i) y
  have h1 : absMat R.mat i x * posU G d 0 x y ≤
      (Real.sqrt (R.wt i) * CK * greenLen G d (R.len i) (R.sorg i) x) * posU G d 0 x y :=
    mul_le_mul_of_nonneg_right (hab x) hU0
  have h2 : absMat R.mat i x * posU G d 0 x y * absMat R.mat i y ≤
      (Real.sqrt (R.wt i) * CK * greenLen G d (R.len i) (R.sorg i) x) * posU G d 0 x y *
        (Real.sqrt (R.wt i) * CK * greenLen G d (R.len i) (R.sorg i) y) :=
    mul_le_mul h1 (hab y) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCK) hgx) hU0)
  refine h2.trans (le_of_eq ?_)
  have : (Real.sqrt (R.wt i) * CK * greenLen G d (R.len i) (R.sorg i) x) * posU G d 0 x y *
        (Real.sqrt (R.wt i) * CK * greenLen G d (R.len i) (R.sorg i) y) =
      (Real.sqrt (R.wt i) * Real.sqrt (R.wt i)) * CK ^ 2 *
        (greenLen G d (R.len i) (R.sorg i) x * posU G d 0 x y *
          greenLen G d (R.len i) (R.sorg i) y) := by ring
  rw [this, hsw]; ring

/-! ## Elementary facts on the path-cost terms -/

lemma Sop_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ SCTransport.Sop G d f x :=
  Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hf y))

lemma V0_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (x : V) : 0 ≤ SCTransport.V0 G d h x := by
  unfold SCTransport.V0
  refine le_min zero_le_one (Sop_nonneg G d (fun y => ?_) x)
  have := SCPos0.posE_nonneg G d y
  have : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  linarith [hh y]

lemma thetaDy_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) (A : Finset V) : 0 ≤ SCTransport.thetaDy G d K A :=
  tsum_nonneg fun k => by positivity

lemma hFix_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c₀ : ℝ) (Cj : ℕ) (h : V → ℝ) (x : V) : 0 ≤ hFix G d c₀ Cj h x :=
  Finset.sum_nonneg fun z _ => mul_nonneg (div_nonneg (SCPos0.posE_nonneg G d z) (by positivity))
    (Finset.sum_nonneg fun j _ => SCPos0.greenLen_nonneg G d j x z)

lemma one_le_zTB1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (K : ℝ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) : 1 ≤ zTB1 G d K h P := by
  unfold zTB1
  have := thetaDy_nonneg G d K (SCTransport.setA G P)
  have : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v :=
    Finset.sum_nonneg fun v _ => V0_nonneg G d hh v
  linarith

lemma theta_le_zTB1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (K : ℝ) {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (P : List V) :
    SCTransport.thetaDy G d K (SCTransport.setA G P) ≤ zTB1 G d K h P := by
  unfold zTB1
  have : 0 ≤ ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d h v :=
    Finset.sum_nonneg fun v _ => V0_nonneg G d hh v
  linarith

lemma zTB1_le_zTB2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (K c₀ : ℝ) (Cj : ℕ) (h : V → ℝ) (P : List V) :
    zTB1 G d K h P ≤ zTB2 G d K c₀ Cj h P := by
  unfold zTB2
  have : 0 ≤ ∑ v ∈ SCTransport.setA G P, hFix G d c₀ Cj h v :=
    Finset.sum_nonneg fun v _ => hFix_nonneg G d c₀ Cj h v
  linarith

/-! ## (Q6) assembled -/

/-- **(Q6) case 1 assembled** from (F1), (F9), (F6) case 1 (POSITIVE interface), (Q7) and [Q6-T1]. -/
theorem q6_case1_of_nodes {d : ℕ} (hU : PosUStmt d) (hSq : PosSqStmt d) (hF6 : PosF6C1Stmt d)
    (hQ7 : TrBQ7Stmt d) (hT1 : TrBT1Stmt d) : TrBQ6C1Stmt d := by
  intro K C₁ CK Ch Cl CL hK hC₁ hCK hCh
  obtain ⟨CT, hCT, H6⟩ := hF6 K C₁ CK hK hC₁ hCK
  obtain ⟨c, Cs, hc, hCs, Hc⟩ := q6_core hU hSq CT hCT
  obtain ⟨C7, hC7, H7⟩ := hQ7 Ch hCh
  obtain ⟨CT1, hCT1, HT1⟩ := hT1 K C₁ Ch Cl CL hC₁ hCh
  refine ⟨c, Cs * (1 + CK ^ 2 * C7 * CT1), hc, by positivity,
    fun V _ _ G _ hdeg h W hh hGh hW P ι _ _ R hR hwA hlen lam hlam => ?_⟩
  have hw : ∀ i, 0 ≤ R.wt i := fun i => (hR i).1
  have hΘ := thetaDy_nonneg G d K (SCTransport.setA G P)
  have hmain := Hc V G hdeg _ hΘ ι R hw (H6 V G hdeg (SCTransport.setA G P) ι R hR hwA) lam hlam
  have htr := trace_le_trRow G hCK R hR
  have hshift : RowsShift G R := fun i => ⟨(hR i).1, (hR i).2.1⟩
  have hq : ∑ i, R.wt i * trRow G d (R.len i) (R.sorg i) ≤
      C7 * ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := H7 V G hdeg h hh hGh (R.sorg i) (R.len i)
    calc R.wt i * trRow G d (R.len i) (R.sorg i) ≤ R.wt i * (C7 * q7Bd G d h (R.sorg i) (R.len i)) :=
          mul_le_mul_of_nonneg_left this (hw i)
      _ = C7 * (R.wt i * q7Bd G d h (R.sorg i) (R.len i)) := by ring
  have hT := HT1 V G hdeg h W hh hGh hW P ι R hshift hwA hlen
  have hz := theta_le_zTB1 G d K (fun x => (hh x).1) P
  have hW0 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  set Z := zTB1 G d K h P + ∑ x, W x
  have hZ : 0 ≤ Z := by have := one_le_zTB1 G d K (fun x => (hh x).1) P; linarith
  have htrZ : Matrix.trace (jMat G d 0 (absMat R.mat)) ≤ CK ^ 2 * C7 * CT1 * Z := by
    calc Matrix.trace (jMat G d 0 (absMat R.mat))
        ≤ CK ^ 2 * ∑ i, R.wt i * trRow G d (R.len i) (R.sorg i) := htr
      _ ≤ CK ^ 2 * (C7 * (CT1 * Z)) :=
          mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hT hC7)) (sq_nonneg _)
      _ = CK ^ 2 * C7 * CT1 * Z := by ring
  calc _ ≤ Cs * (SCTransport.thetaDy G d K (SCTransport.setA G P) +
          Matrix.trace (jMat G d 0 (absMat R.mat))) := hmain
    _ ≤ Cs * (Z + CK ^ 2 * C7 * CT1 * Z) :=
        mul_le_mul_of_nonneg_left (by linarith) hCs
    _ = Cs * (1 + CK ^ 2 * C7 * CT1) * Z := by ring

/-- **(Q6) case 2 assembled** from (F1), (F9), (F6) case 2 (POSITIVE interface), (Q7) and [Q6-T2]. -/
theorem q6_case2_of_nodes {d : ℕ} (hU : PosUStmt d) (hSq : PosSqStmt d) (hF6 : PosF6C2Stmt d)
    (hQ7 : TrBQ7Stmt d) (hT2 : TrBT2Stmt d) : TrBQ6C2Stmt d := by
  intro K C₂ CK Ch c₀ B Cl CL hK hC₂ hCK hCh hc₀
  obtain ⟨CT, hCT, H6⟩ := hF6 K C₂ CK B hK hC₂ hCK
  obtain ⟨c, Cs, hc, hCs, Hc⟩ := q6_core hU hSq CT hCT
  obtain ⟨C7, hC7, H7⟩ := hQ7 Ch hCh
  obtain ⟨Cj, CT2, hCT2, HT2⟩ := hT2 K C₂ Ch c₀ B Cl CL hK hC₂ hCh hc₀
  refine ⟨Cj, c, Cs * (1 + CK ^ 2 * C7 * CT2), hc, by positivity,
    fun V _ _ G _ hdeg h W hh hGh hW P S ι _ _ R hR hS hwq hlen lam hlam => ?_⟩
  have hw : ∀ i, 0 ≤ R.wt i := fun i => (hR i).1
  have hΘ := thetaDy_nonneg G d K (SCTransport.setA G P)
  have hmain := Hc V G hdeg _ hΘ ι R hw
    (H6 V G hdeg c₀ h W (SCTransport.setA G P) S ι R hR hS hwq) lam hlam
  have htr := trace_le_trRow G hCK R hR
  have hshift : RowsShift G R := fun i => ⟨(hR i).1, (hR i).2.1⟩
  have hq : ∑ i, R.wt i * trRow G d (R.len i) (R.sorg i) ≤
      C7 * ∑ i, R.wt i * q7Bd G d h (R.sorg i) (R.len i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := H7 V G hdeg h hh hGh (R.sorg i) (R.len i)
    calc R.wt i * trRow G d (R.len i) (R.sorg i) ≤ R.wt i * (C7 * q7Bd G d h (R.sorg i) (R.len i)) :=
          mul_le_mul_of_nonneg_left this (hw i)
      _ = C7 * (R.wt i * q7Bd G d h (R.sorg i) (R.len i)) := by ring
  have hT := HT2 V G hdeg h W hh hGh hW P S ι R hshift hS hwq hlen
  have hz := (theta_le_zTB1 G d K (fun x => (hh x).1) P).trans (zTB1_le_zTB2 G d K c₀ Cj h P)
  have hW0 : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  set Z := zTB2 G d K c₀ Cj h P + ∑ x, W x
  have htrZ : Matrix.trace (jMat G d 0 (absMat R.mat)) ≤ CK ^ 2 * C7 * CT2 * Z := by
    calc Matrix.trace (jMat G d 0 (absMat R.mat))
        ≤ CK ^ 2 * ∑ i, R.wt i * trRow G d (R.len i) (R.sorg i) := htr
      _ ≤ CK ^ 2 * (C7 * (CT2 * Z)) :=
          mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hT hC7)) (sq_nonneg _)
      _ = CK ^ 2 * C7 * CT2 * Z := by ring
  calc _ ≤ Cs * (SCTransport.thetaDy G d K (SCTransport.setA G P) +
          Matrix.trace (jMat G d 0 (absMat R.mat))) := hmain
    _ ≤ Cs * (Z + CK ^ 2 * C7 * CT2 * Z) :=
        mul_le_mul_of_nonneg_left (by linarith) hCs
    _ = Cs * (1 + CK ^ 2 * C7 * CT2) * Z := by ring

/-! ## The fixed path costs are path costs -/

/-- **`zTB1` is a path cost** (transport.md §1 "For large enough fixed `K`, `1+Θ` is a path cost";
§2 "Its sum on `A` is a path cost up to addition of one"; line 3 "A finite sum of such costs has the
same property"), for every admissible extra charge family `h`. -/
theorem pc_zTB1 {d : ℕ} (hd : 2 ≤ d) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (Ch : ℝ) (h : SCTransport.ChargeFam),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, 0 ≤ h V G x ∧ h V G x ≤ Ch) →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, ∑ y, greenFn G d x y * h V G y ≤ Ch) →
      SCTransport.IsPathCost d (fun V _ _ G _ P => zTB1 G d K (h V G) P) := by
  obtain ⟨K₀, hK₀, Hθ⟩ := SCTransport.pc_theta hd
  refine ⟨K₀, hK₀, fun K hK Ch h hh hGh => ?_⟩
  have h1 := SCTransport.isPathCost_add (Hθ K hK) (SCTransport.pc_V0 hd Ch h hh hGh)
  refine SCTransport.isPathCost_mono_live (fun V _ _ G _ hdeg P => ?_)
    (fun V _ _ G _ hdeg P _ => ?_) h1
  · exact one_le_zTB1 G d K (fun x => (hh V G hdeg x).1) P
  · show zTB1 G d K (h V G) P ≤ (1 + SCTransport.thetaDy G d K (SCTransport.setA G P)) +
      (1 + ∑ v ∈ SCTransport.setA G P, SCTransport.V0 G d (h V G) v)
    unfold zTB1; linarith

/-- **`zTB2` is a path cost**, given [HFIX] (`G hFix ≤ M`; root `pc_charge`). -/
theorem pc_zTB2_of_hfix {d : ℕ} (hd : 2 ≤ d) (hfix : TrBHFixStmt d) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (Ch c₀ : ℝ) (Cj : ℕ), 0 ≤ Ch → 0 < c₀ →
    ∀ (h : SCTransport.ChargeFam),
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, 0 ≤ h V G x ∧ h V G x ≤ Ch) →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, ∑ y, greenFn G d x y * h V G y ≤ Ch) →
      SCTransport.IsPathCost d (fun V _ _ G _ P => zTB2 G d K c₀ Cj (h V G) P) := by
  obtain ⟨K₀, hK₀, H1⟩ := pc_zTB1 hd
  refine ⟨K₀, hK₀, fun K hK Ch c₀ Cj hCh hc₀ h hh hGh => ?_⟩
  obtain ⟨M, hM, HM⟩ := hfix Ch c₀ Cj hCh hc₀
  have h2 := SCTransport.pc_charge hd M (fun V _ _ G _ => hFix G d c₀ Cj (h V G))
    (fun V _ _ G _ hdeg v => hFix_nonneg G d c₀ Cj (h V G) v)
    (fun V _ _ G _ hdeg x => HM V G hdeg (h V G) (hh V G hdeg) (hGh V G hdeg) x)
  have h3 := SCTransport.isPathCost_add (H1 K hK Ch h hh hGh) h2
  refine SCTransport.isPathCost_mono_live (fun V _ _ G _ hdeg P => ?_)
    (fun V _ _ G _ hdeg P _ => ?_) h3
  · exact (one_le_zTB1 G d K (fun x => (hh V G hdeg x).1) P).trans (zTB1_le_zTB2 G d K c₀ Cj _ P)
  · show zTB2 G d K c₀ Cj (h V G) P ≤ zTB1 G d K (h V G) P +
      (1 + ∑ v ∈ SCTransport.setA G P, hFix G d c₀ Cj (h V G) v)
    unfold zTB2; linarith

end CritFPTAS.SCTransportB
