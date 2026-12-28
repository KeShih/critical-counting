import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.ConcreteD4Defs
import CritFPTAS.ConcreteD4N_refute

/-!
# READOUT-ASM v4.1: `ShortShared4 F 1` is refuted by the family's own constant side conditions

Design log `reports/COMP2-V41-design.md` §3 (task v41).  Sorry-free; standard axioms.  New file.

`ReadoutAsm4.ShortShared4 d hd Qd F tS` quantifies over **every** choice of the long-half constants
`(CB, ρu, ν, rv, c19, C19, c26, C26, B10, C10)` for which `Klong4 F … ε` is `RDConst.Ok` at every loss.  `Ok`
allows `C19 ≡ 0`.  At `t = 0` (a short instance when `tS = 1`) the field `RDHyps2.r19` then asks
`∫ bareE(exp(c19·Σ …)) dμΦ ≤ 0 · (2n+2)^0 · e^0 = 0`, while the integrand is `≥ 1` (at `t = 0`, `bareE g`
is `g` at the empty word; `μΦ` is a probability measure).

* `klong4_ok_of_side` — the side conditions `KSide4 F` make the bad choice admissible;
* `bareE_t0_ge_one` — at `t = 0`, `bareE` of a function `≥ 1` is `≥ 1`;
* `not_r19Int_zero` — at `t = 0` no model meets `r19` with `C19 ≡ 0`;
* `not_shortShared4_of_side` — `KSide4 F → ¬ ShortShared4 d hd Qd F tS` for every `1 ≤ tS`;
* `not_shortShared4_one` — **the v4.1 binder set is jointly unsatisfiable:**
  `ConcreteA4 F 1 → ConcreteD4R F 1 → ¬ ShortShared4 d hd Qd F 1` (also with `ConcreteD4 F 1`).

The instance is ConcreteD v4's `exists_t0_instance` (one vertex, `n = 1`, `t = 0`, `s = 1/4`, `T = 0`).

* `exists_tS_instance`, `exists_t1_instance` (review round 1, P5) — `InstOK4 F tS` is met at every family with
  `t = tS`, so the owner Props at `tS = 1` are not vacuous through their instance clause.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ShortShared4.N

open Finset MeasureTheory CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

variable {d m : ℕ} {Qd : Quadrature d m}

/-- The side conditions on the family's constants under which `Klong4 F …` can be `Ok`: exactly the parts of
`RDConst.Ok` that `Klong4` reads from `F` (`Comp2VSideRead.lean`, proof of `long_half4P`, `hKok`). -/
def KSide4 (F : Fam4 d Qd) : Prop :=
  0 ≤ F.Wmax ∧ 0 ≤ F.Bmax ∧ (∀ ε, 0 < ε → RD12ConstOK4 F ε) ∧ 0 < F.rvFix ∧
    (∀ B, 0 < F.ru B ∧ 0 < F.rz B ∧ F.rz B ≤ 1 ∧ 0 < F.rvv B ∧ 0 < F.re B) ∧ (∀ B C, 0 ≤ F.CQs B C)

/-- The bad admissible choice: `CB = 0`, `C19 ≡ 0`, `C26 = 0`, `B10 ≡ 0`, `C10 ≡ 0`, radii `1`. -/
def Kbad (F : Fam4 d Qd) (ε : ℝ) : RDConst :=
  Klong4 F 0 1 1 1 (fun _ => 1) (fun _ => 0) 1 0 (fun _ => 0) (fun _ _ => 0) ε

theorem klong4_ok_of_side (hd : 1 ≤ d) (F : Fam4 d Qd) (h : KSide4 F) (ε : ℝ) (hε : 0 < ε) :
    (Kbad F ε).Ok := by
  obtain ⟨hW, hB, hRD, hrv, hr, hCQ⟩ := h
  obtain ⟨hCW, hCpr, hCU, -, -, -, -, -, -⟩ := hRD ε hε
  exact ⟨one_pos, one_pos, lt_min one_pos hrv, le_rfl, hW, hB, hr, hCQ,
    RD12L.rd12_C_nonneg hd (zero_le_one.trans hCpr) hCU hε, fun _ _ => ⟨one_pos, le_rfl⟩, one_pos,
    le_rfl, fun _ _ => le_rfl⟩

/-- At `t = 0`, `bareE` of a function `≥ 1` is `≥ 1` (when `0 ≤ T`): the only word is the empty one, it is
bare-live, its mass, mask and priority weight are `1`. -/
theorem bareE_t0_ge_one {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (g : Word d 0 → (Fin 0 → Fin m) → ℝ) (hg : ∀ w ρ, 1 ≤ g w ρ) :
    1 ≤ bareE P Qd n T 0 g := by
  unfold bareE
  rw [Fintype.sum_unique]
  have hrun : (P.bareRun (default : Word d 0)).isSome = true := rfl
  rw [if_pos hrun, Fintype.sum_unique]
  have hmass : mass d 0 = 1 := by simp [mass]
  have hmask : maskBare P n T (default : Word d 0) = 1 := by
    unfold maskBare
    rw [if_pos]
    simpa using hT
  have hpost : postW Qd (default : Word d 0) (default : Fin 0 → Fin m) = 1 := by
    simp [postW]
  rw [hmass, hmask, hpost, one_mul, one_mul, one_mul]
  exact hg _ _

/-- **`r19` with `C19 ≡ 0` has no model at `t = 0`.** -/
theorem not_r19Int_zero {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (Qd : Quadrature d m) {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B)
    (ht : t = 0) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (c19 C19 : ℝ → ℝ) (hc : 0 ≤ c19 1) (hC : C19 1 = 0) :
    ¬ R19Int P Qd n T t 𝓜.base.μΦ 𝓜.Wenv c19 C19 := by
  subst ht
  intro h
  obtain ⟨hI, hle⟩ := h 1 one_pos
  have hge : ∀ η, (1 : ℝ) ≤ bareE P Qd n T 0
      (fun w _ => Real.exp (c19 1 * winSumW 0 1 (𝓜.Wenv w η))) := by
    intro η
    refine bareE_t0_ge_one P Qd n T hT _ fun w ρ => Real.one_le_exp (mul_nonneg hc ?_)
    unfold winSumW
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h1 : (1 : ℝ) ≤ ∫ η, bareE P Qd n T 0
      (fun w _ => Real.exp (c19 1 * winSumW 0 1 (𝓜.Wenv w η))) ∂𝓜.base.μΦ := by
    have := integral_mono (integrable_const (1 : ℝ)) hI hge
    simpa using this
  rw [hC] at hle
  simp at hle
  linarith

/-- **`ShortShared4 F tS` fails for every `1 ≤ tS`** once the family's constants meet the side conditions. -/
theorem not_shortShared4_of_side (hd : 2 ≤ d) (F : Fam4 d Qd) (h : KSide4 F) (tS : ℕ)
    (htS : 1 ≤ tS) : ¬ ShortShared4 d hd Qd F tS := by
  intro hS
  have hS' := hS 0 1 1 1 (fun _ => 1) (fun _ => 0) 1 0 (fun _ => 0) (fun _ _ => 0)
    (fun ε hε => klong4_ok_of_side (by omega) F h ε hε) F.R₀ le_rfl
  obtain ⟨p, x, hok, ht, -⟩ := ConcreteD4.N.exists_t0_instance hd F
  obtain ⟨hR, hrb, hbexp, hε, hpar, hs, hs2, hn, hcard, hDp, hT, -⟩ := hok
  obtain ⟨𝓜, hM⟩ := hS' p.rb hrb p.bexp hbexp p.ε hε p.ξ p.κ p.c p.B p.CH p.CQ p.Ccap p.r₁ hpar.1 x.V x.P
    x.Dp x.n x.t x.s x.T hs hs2 hn hcard hDp hT (by omega)
  exact not_r19Int_zero x.P Qd 𝓜 ht x.n x.T hT _ _ zero_le_one rfl hM.r19

/-- The side conditions follow from `ConcreteA4` and `ConcreteD4R` at any `tS`. -/
theorem kSide4_of_concrete (F : Fam4 d Qd) {tS : ℕ} (hA : ConcreteA4 F tS)
    (hD : ConcreteD4.ConcreteD4R F tS) : KSide4 F := by
  obtain ⟨-, hW, hB, hRD, -⟩ := hA
  obtain ⟨-, -, hrv, hr, hCQ, -⟩ := hD
  exact ⟨hW, hB, hRD, hrv, hr, hCQ⟩

/-- **The READOUT-ASM v4.1 binder set is jointly unsatisfiable** (for every `d ≥ 2`, `Qd`, `F`):
`ConcreteA4 F 1`, `ConcreteD4R F 1` and `ShortShared4 F 1` cannot hold together. -/
theorem not_shortShared4_one (hd : 2 ≤ d) (F : Fam4 d Qd) (hA : ConcreteA4 F 1)
    (hD : ConcreteD4.ConcreteD4R F 1) : ¬ ShortShared4 d hd Qd F 1 :=
  not_shortShared4_of_side hd F (kSide4_of_concrete F hA hD) 1 le_rfl

/-- The same with the unrepaired `ConcreteD4` (whose instance clause is the stronger `ReqDatumOK`). -/
theorem not_shortShared4_one' (hd : 2 ≤ d) (F : Fam4 d Qd) (hA : ConcreteA4 F 1)
    (hD : ConcreteD4 F 1) : ¬ ShortShared4 d hd Qd F 1 := by
  obtain ⟨-, hW, hB, hRD, -⟩ := hA
  obtain ⟨-, -, hrv, hr, hCQ, -⟩ := hD
  exact not_shortShared4_of_side hd F ⟨hW, hB, hRD, hrv, hr, hCQ⟩ 1 le_rfl

/-! ### Non-vacuity of the instance clause at `tS ≥ 1` (review round 1, P5)

The owner Props at `tS = 1` quantify over `InstOK4 F 1`; this shows that clause is met at every family, so none of
them holds vacuously through an empty instance set (LOCAL_WORKFLOW §2 rule 5).  The instance is
`ConcreteD4.N.exists_t0_instance` with `t := tS` (`t` is read only by the last clause `tS ≤ t`). -/

/-- **Every family has an admissible instance at every `tS`, with `t = tS`** (**proved**). -/
theorem exists_tS_instance (hd : 2 ≤ d) (F : Fam4 d Qd) (tS : ℕ) :
    ∃ (p : Par) (x : Instc d), InstOK4 F tS p x ∧ x.t = tS := by
  obtain ⟨p, x, hok, -, -⟩ := ConcreteD4.N.exists_t0_instance hd F
  refine ⟨p, ⟨x.V, x.P, x.Dp, x.n, tS, x.s, x.T⟩, ?_, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hok
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, le_rfl⟩

/-- **The `tS = 1` instance clause is non-vacuous** (reviewer's `exists_t1_instance`, scratch `review-v41/R1.lean`). -/
theorem exists_t1_instance (hd : 2 ≤ d) (F : Fam4 d Qd) :
    ∃ (p : Par) (x : Instc d), InstOK4 F 1 p x ∧ x.t = 1 :=
  exists_tS_instance hd F 1

end CritFPTAS.ShortShared4.N
