import CritFPTAS.AHRDModel
import CritFPTAS.AHM1Asm

/-!
# APPROXHYP milestone M2 (obligation `ahm2b`): the shared definitions (sorry-free)

Design: `formalization/reports/AHM2-design.md` §10 (statement review v1 and the parallel proving
plan).  This module collects every definition and proved helper that the frozen node statements
(`AHRDNodes.lean`, the skeleton) and the targets (`AHM2.lean`) use, so that node proof files
`lean/CritFPTAS/ahm2bN_<node>.lean` can import a **sorry-free** module.  It was split out of the v0
files `AHRDNodes.lean` and `AHM2.lean` without changing any definition body, except the v1 statement
changes recorded in the design report (§10.1): `ReadoutHyp` quantifies the static loss `ε` before
the constants (H1), and `poly_exp_le` reuses `va_rpow_le_exp_scaleL` (N1 (ii), proof only).

## Contents

* `levFn`, `levFn_self`, `levFn_sum` — level functions.
* `ReadoutAdm` — the admissible readout parameters; `readTorus` — the Fourier torus.
* `RDModel.bareRev` — the bare readout expectation at fixed `η`; `RDModel.tabE` — the masked live
  table expectation at fixed `η`.
* `ReadoutHyp` — the M2 hypothesis family; `V6ReadoutHyp` — its paired form.
* Helpers (proved): `poly_exp_le`, `cutL_succ_le_exp`, `cap_le`, `sqrt_le_exp_succ`.
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## Shared definitions (v0 `AHRDNodes.lean`) -/

/-- A function on the histories of one level `t`, extended by `0` to the other levels. -/
noncomputable def levFn {d : ℕ} (t : ℕ) (g : Word d t → ℝ) : Fn d :=
  fun tt w => if h : tt = t then g (h ▸ w) else 0

@[simp] theorem levFn_self {d t : ℕ} (g : Word d t → ℝ) (w : Word d t) : levFn t g t w = g w := by
  simp [levFn]

/-- **The readout parameters for which the readout model is supplied** (`ReadoutHyp`): schedule
`ξ ∈ (0,1)` (`readout.md:11`), the (R17) mass condition (T1), `B ≥ 2(d+2)` (T3), request length
`≥ C_req · H` (`packets.md:15`, "total length `q ≤ CH`"), auxiliary cap `≥ (C_aux + 1) H` (V3 R5,
binding change (d)), deterministic reads of radius `≥ rb + 2 + C_ball` (T4, `readout.md:5`). -/
def ReadoutAdm (d : ℕ) (K : RDConst) (rb : ℕ) (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ)
    (r₁ : ℕ) : Prop :=
  0 < ξ ∧ ξ < 1 ∧ (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧
    2 * (d + 2) ≤ B ∧ 0 ≤ CH ∧ (K.Creq : ℝ) * CH ≤ CQ ∧ ((K.Caux : ℝ) + 1) * CH ≤ Ccap ∧
    rb + 2 + K.Cball ≤ r₁

/-- The torus of the Fourier extraction (`readout.md:116`, "All coefficient operations in `u,z`
can be finite Fourier averages on the above circles"). -/
def readTorus (t₀ rz rv re : ℝ) : Set (Fin 6 → ℂ) :=
  {y | (∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) ∧ ‖y 3‖ = rz ∧ ‖y 4‖ = rv ∧ ‖y 5‖ = re}

namespace RDModel

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

/-- **The bare readout expectation at fixed `η`** (`readout.md:68`, "Here and below live moments
also integrate the hidden and trial variables"): `E_bare[1_𝒮 M_T ·]` over (letters, priorities),
the readout hidden data and the reverse-trial hit lengths. -/
noncomputable def bareRev (ξ : ℝ) (n : ℕ) (T : ℝ)
    (F : Word d t → (Fin t → Fin m) → 𝓜.Hd → (Fin (t + 1) → Fin (H + 1)) → ℝ) : ℝ :=
  bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
    ∑ hits : Fin (t + 1) → Fin (H + 1), (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) * F w ρ h hits)

/-- **The masked live table expectation at fixed `η`** (the space of the witness,
`readout.md:131–133`): live letters with `M_T`, the hidden priority table `Hh`
(`AHHidden.prior_table_average`), the readout hidden data, the joint draws of `readTable` and the
request labels (`readLabKernel`). -/
noncomputable def tabE (hd : 2 ≤ d) (ξ : ℝ) (n : ℕ) (T : ℝ)
    (F : Word d t → (V × MoveType V d → Fin m) → 𝓜.Hd →
      (Fin t → Fin (readTable P H κ c B Qlen r₁).k → List V) →
      (Fin t → (readLabKernel P H κ c B Qlen r₁).Lab) → ℝ) : ℝ :=
  ∑ w : Word d t, liveMass (P.toTree hd) w * maskV P n T t w *
    ∑ Hh : V × MoveType V d → Fin m, (∏ k, Qd.post (k.2.2.2 : ℕ) (Hh k)) *
      ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
        ∑ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
          jointWeight P (readTable P H κ c B Qlen r₁) t w D *
          ∑ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
            (∏ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j)
              (x j)) * F w Hh h D x

end RDModel

/-! ## Helpers (proved) -/

/-- `C (2n+2)^C e^{CT} ≤ exp((3C + C C_T + 1) L)` for `C ≥ 0`, `0 ≤ T ≤ C_T L` (`L ≥ 1`); the
middle factor is `AHM1Asm.va_rpow_le_exp_scaleL` (reused, v1 review N1 (ii)). -/
theorem poly_exp_le {C CT : ℝ} (hC : 0 ≤ C) (_hCT : 0 ≤ CT) {n : ℕ} {s T : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1 / 2) (_hT0 : 0 ≤ T) (hT1 : T ≤ CT * scaleL n s) :
    C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T) ≤
      Real.exp ((3 * C + C * CT + 1) * scaleL n s) := by
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have h1 : C ≤ Real.exp (C * scaleL n s) := by
    calc C ≤ C * scaleL n s := le_mul_of_one_le_right hC hL1
      _ ≤ Real.exp (C * scaleL n s) := by
        have := Real.add_one_le_exp (C * scaleL n s); linarith
  have h2 : (2 * (n : ℝ) + 2) ^ C ≤ Real.exp (C * scaleL n s) := by
    have := va_rpow_le_exp_scaleL (n := n) hs0 hs1 C
    rwa [abs_of_nonneg hC] at this
  have h3 : Real.exp (C * T) ≤ Real.exp (C * CT * scaleL n s) :=
    Real.exp_le_exp.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT1 hC)
  calc C * (2 * (n : ℝ) + 2) ^ C * Real.exp (C * T)
      ≤ Real.exp (C * scaleL n s) * Real.exp (C * scaleL n s) *
          Real.exp (C * CT * scaleL n s) := by
        gcongr
    _ = Real.exp ((2 * C + C * CT) * scaleL n s) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((3 * C + C * CT + 1) * scaleL n s) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith

/-! ## The hypothesis family (v0 `AHM2.lean`) -/

/-- **The readout hypothesis family** (see the module docstring and design §4).  The quantifier
order is that of `CoefRead` and of V3 §4: damping first (`interpolation.md:5`), then the static
loss `ε` of (R18) (v1, statement review H1: `readout.md:104`, "Make the static loss of (U5), the
variation losses … sufficiently small for these choices. Take the block and geometric constants for
these losses"), then the constants of the named inputs (which may depend on `ε`), then the readout
parameters, then the instance; only the abstract model is chosen per instance. -/
def ReadoutHyp (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ ε : ℝ, 0 < ε →
  ∃ K : RDConst, K.Ok ∧
  ∀ (ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ) (r₁ : ℕ),
    ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁ →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (n t : ℕ)
    (s T : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n →
    0 ≤ T →
    ∃ 𝓜 : RDModel P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
      RDHyps hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R

/-! ## Helpers of the assembly (proved; v0 `AHM2.lean`) -/

/-- `⌈CL⌉ + 1 ≤ e^{(C+2)L}` for `C ≥ 0`, `L ≥ 1`. -/
theorem cutL_succ_le_exp {C : ℝ} (hC : 0 ≤ C) {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ((cutL C n s + 1 : ℕ) : ℝ) ≤ Real.exp ((C + 2) * scaleL n s) := by
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have h := cast_ceil_add_one_le C hL1
  rw [max_eq_left hC] at h
  push_cast
  unfold cutL
  refine h.trans ?_
  have := Real.add_one_le_exp ((C + 2) * scaleL n s)
  linarith

/-- The auxiliary cap condition of RD5 from the choices of `phiRead`. -/
theorem cap_le {Caux : ℕ} {Cz : ℝ} (hCz : 0 ≤ Cz) {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1 / 2) :
    (Caux + 1) * cutL (Cz + 1) n s ≤ cutL (((Caux : ℝ) + 1) * (Cz + 1 + 1)) n s := by
  have hL1 : 1 ≤ scaleL n s := one_le_scaleL hs0 hs1
  have hL0 : 0 ≤ scaleL n s := by linarith
  have h1 : ((cutL (Cz + 1) n s : ℕ) : ℝ) < (Cz + 1) * scaleL n s + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (((Caux : ℝ) + 1) * (Cz + 1 + 1)) * scaleL n s ≤
      ((cutL (((Caux : ℝ) + 1) * (Cz + 1 + 1)) n s : ℕ) : ℝ) := Nat.le_ceil _
  have hc : (0 : ℝ) ≤ Caux := Nat.cast_nonneg _
  have key : (((Caux + 1) * cutL (Cz + 1) n s : ℕ) : ℝ) ≤
      ((cutL (((Caux : ℝ) + 1) * (Cz + 1 + 1)) n s : ℕ) : ℝ) := by
    push_cast
    calc ((Caux : ℝ) + 1) * (cutL (Cz + 1) n s : ℝ)
        ≤ ((Caux : ℝ) + 1) * ((Cz + 1) * scaleL n s + 1) :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ ≤ ((Caux : ℝ) + 1) * (Cz + 1 + 1) * scaleL n s := by nlinarith
      _ ≤ _ := h2
  exact_mod_cast key

/-- `√X ≤ e^{(c+1)L}` when `X ≤ e^{cL}`, `c ≥ 0`, `L ≥ 1`. -/
theorem sqrt_le_exp_succ {X c L : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L) (hX : X ≤ Real.exp (c * L)) :
    Real.sqrt X ≤ Real.exp ((c + 1) * L) := by
  have h1 : Real.sqrt X ≤ 1 + max X 0 := by
    rcases le_total X 0 with h | h
    · rw [Real.sqrt_eq_zero'.2 h]; positivity
    · rw [max_eq_left h]
      rcases le_total X 1 with h' | h'
      · have : Real.sqrt X ≤ 1 := Real.sqrt_le_one.mpr h'
        linarith
      · have : Real.sqrt X ≤ X := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
        linarith
  have h2 : max X 0 ≤ Real.exp (c * L) := max_le hX (Real.exp_pos _).le
  have h3 : 1 ≤ Real.exp (c * L) := Real.one_le_exp (by positivity)
  have h4 : (2 : ℝ) ≤ Real.exp L := by
    have := Real.add_one_le_exp L; linarith
  calc Real.sqrt X ≤ 1 + Real.exp (c * L) := by linarith
    _ ≤ 2 * Real.exp (c * L) := by linarith
    _ ≤ Real.exp L * Real.exp (c * L) := by gcongr
    _ = Real.exp ((c + 1) * L) := by rw [← Real.exp_add]; ring_nf

/-- The level function of a finite double sum is the double sum of the level functions. -/
theorem levFn_sum {d t : ℕ} {ι κ : Type*} (s₁ : Finset ι) (s₂ : Finset κ) (a : ι → κ → ℝ)
    (g : ι → κ → Word d t → ℝ) (tt : ℕ) (w : Word d tt) :
    levFn t (fun w => ∑ i ∈ s₁, ∑ j ∈ s₂, a i j * g i j w) tt w =
      ∑ i ∈ s₁, ∑ j ∈ s₂, a i j * levFn t (g i j) tt w := by
  unfold levFn
  split_ifs <;> simp

/-! ## The paired form -/

/-- The paired form of the M2 hypothesis: at every `δ`, the window of (V6) together with the
readout hypothesis at that window (the shape of `AHM1.V6CoefRead`). -/
def V6ReadoutHyp (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6At d Qd cZ CZ δ R ∧ ReadoutHyp d hd Qd R

end CritFPTAS.AH
