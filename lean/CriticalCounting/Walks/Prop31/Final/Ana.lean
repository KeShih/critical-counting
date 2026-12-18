import CriticalCounting.Walks.Prop31.Final.OneWordC
import CriticalCounting.Walks.Prop31.WordA.All

/-!
# Walks Prop 3.1, lane L18 (Final): the standing data of one call of `Prop61At` and the
analytic fields of every retained context

Paper (§9.2, B4.2.1, B4.2.4, B4.2.5, B4.2.8; §7 "Where the bounds apply"): every node used for a
retained outer prefix has a prior of cost `≤ b(D) + 100S`, so (eq:trial) gives the operator-norm
closeness of all inputs, whence `M_t ≤ C`, `‖d̃u‖ ≤ CM_t`, (eq:cancel), `‖Z_σ‖ ≤ C`.

## Contents
* `Inst0`: the standing data of one call of L6's `Prop61At` on the context `c0` (lift data of
  `sysOf`, `Trial`, admissible prior of cost `≤ V_b`, calibration `0 ≤ κ₀ ≤ 1/5`, `1 ≤ b`,
  `β ≤ 1/(8b)`, `β ≤ 1`, the row functional `bp = bpN`).
* **`std_ctx`**: lane L16's `Std` for `ctxOf σ ρ c0 p j` when `p` is retained (`RetS … S p`), with
  `c_P = S`, `c_D = V_b`.
* **`anaT_ctx`**: lane L17's `AnaT` (all analytic fields of L13's `TypeHyps`) for retained `p`,
  given the two fields `conv` (I8) and `crude` (I3) — provided by `Final/M*.lean`.
* **`hZ_ctx`**: L13's `ExtHyps.Z` (`‖Z_σ‖ ≤ C_M‖u‖`) for retained `p`.

Constants: `C_β = √(22+18d)`, `C_M = cM b‖u‖ = 320e⁵b²‖u‖`, `C = cD C_m β b`,
`P_c = Pcan d b (2 + 2C_mβ)` (lane L16), with `C_m, γ_m` from `WordA.exists_mdiv`.
Range used: `2·c_loc(n) ≤ 97·S` (`c_P + c_D + S_cut + 2c_loc = S + V_b + 2S + 2c_loc ≤ V_b + 100S`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.FC

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **The standing data of one call of `Prop61At`** on the context `c0`. -/
structure Inst0 (c0 : Ctx V d (Supp ρ)) (S Vb β : ℝ) : Prop where
  ρw : c0.ρw = rhoS ρ
  Dw : c0.Dw = (sysOf P Sst ℓ σ q ρ).Dw
  sst : c0.Sst = Sst
  scut : c0.Scut = 2 * S
  trial : (sysOf P Sst ℓ σ q ρ).Trial c0.α S c0.s Vb β
  α : 0 < c0.α
  adm : (sysOf P Sst ℓ σ q ρ).Adm c0.st c0.D
  costD : AccLe G d Sst (indS c0.D) Vb
  κ0 : 0 ≤ c0.κ₀
  κ5 : c0.κ₀ ≤ 1 / 5
  b1 : 1 ≤ c0.b
  β0 : 0 ≤ β
  βb : β ≤ 1 / (8 * c0.b)
  β1 : β ≤ 1
  hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)
  bp : c0.bp = fun v Wf β => bpN P c0.ρw c0.α c0.s c0.sg c0.κ₀ c0.b c0.u v Wf β

variable {P Sst σ q ρ}
variable {c0 : Ctx V d (Supp ρ)} {S Vb β : ℝ}

/-- **L16's `Std` for a retained context.** -/
theorem std_ctx (h : Inst0 P Sst σ q ρ c0 S Vb β) {Cm γm : ℝ} (hCm : 0 ≤ Cm)
    (hmd : ∀ (Ψ : EuclideanSpace ℂ (AsgS (Supp ρ) c0.s) ≃L[ℂ] EuclideanSpace ℂ (AsgS (Supp ρ) c0.s))
      (Y0 Y1 : AsgS (Supp ρ) c0.s → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
      ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β)
    (hβm : β ≤ γm) {p : Pref d} (hp : RetS P Sst c0.st S p) (j : Fin m) :
    Std P Sst σ q ρ (ctxOf σ ρ c0 p j) S Vb β S Vb Cm γm where
  ρw := h.ρw
  Dw := h.Dw
  sstEq := h.sst
  trial := h.trial
  α := h.α
  β0 := h.β0
  base := Base.of_adm P (ctxOf σ ρ c0 p j) Sst q h.adm j rfl (h.hq j)
  costP := hp
  costD := h.costD
  κ0 := h.κ0
  κ1 := h.κ5.trans (by norm_num)
  b1 := h.b1
  βb := h.βb
  βm := hβm
  Cm0 := hCm
  mdiv := hmd

/-- The (W1) list of a supported live word is its neighbourhood list. -/
lemma w1_nbhdList (h : Inst0 P Sst σ q ρ c0 S Vb β) (hW3 : W3live P Sst σ q ρ)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S) (j : Fin m) :
    ∀ χ, ρ.p j χ ≠ 0 → AccLe G d Sst (nbhdList P (σ j) χ) S := by
  intro χ hχ
  have hl := (hW3 j χ hχ).2.2
  have hL := (runF_isSome_iff P _ (σ j).1 (σ j).2 χ).1 hl
  refine (hW1 j χ hχ).mono (fun z => ?_) le_rfl
  rw [nbW_nomPath_eq P (h.hq j) (Live.drt_isSome P hL _) z]

/-- **The analytic fields of L13's `TypeHyps` for a retained context** (`AnaT`), given `conv`
(I8) and `crude` (I3). -/
theorem anaT_ctx (hd : 2 ≤ d) (h : Inst0 P Sst σ q ρ c0 S Vb β) (hW3 : W3live P Sst σ q ρ)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S)
    (hloc : 2 * cloc (Fintype.card V) d ≤ 97 * S)
    {Cm γm : ℝ} (hCm : 0 ≤ Cm)
    (hmd : ∀ (Ψ : EuclideanSpace ℂ (AsgS (Supp ρ) c0.s) ≃L[ℂ] EuclideanSpace ℂ (AsgS (Supp ρ) c0.s))
      (Y0 Y1 : AsgS (Supp ρ) c0.s → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
      ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β)
    (hβm : β ≤ γm) {p : Pref d} (hp : RetS P Sst c0.st S p) (j : Fin m) {Ccv Ccr : ℝ}
    (hconv : ∀ χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤
      Ccv * ‖toE (ctxOf σ ρ c0 p j).ρw (ctxOf σ ρ c0 p j).s
        (lift (ctxOf σ ρ c0 p j).ρw (ctxOf σ ρ c0 p j).α (ctxOf σ ρ c0 p j).s
          (ctxOf σ ρ c0 p j).sg (LamF P (ctxOf σ ρ c0 p j).st (ctxOf σ ρ c0 p j).p
            (ctxOf σ ρ c0 p j).D (ctxOf σ ρ c0 p j).Dw (ctxOf σ ρ c0 p j).σ₀ χ)
          (ctxOf σ ρ c0 p j).u)‖ ^ 2)
    (hcrude : ∀ χ, ρ.p j χ ≠ 0 → termOf P Sst σ q ρ c0 p j χ ≤ Ccr) :
    AnaT P ρ (ctxOf σ ρ c0 p j) (ρ.p j) (termOf P Sst σ q ρ c0 p j) Ccv Ccr
      (√(22 + 18 * d)) (cM c0.b * nrm c0.ρw c0.s c0.u) (cD Cm β c0.b)
      (Pcan d c0.b (2 + 2 * Cm * β)) := by
  have hS := std_ctx h hCm hmd hβm hp j
  have hsc : (ctxOf σ ρ c0 p j).Scut = 2 * S := h.scut
  have hr : S + Vb + (ctxOf σ ρ c0 p j).Scut + cloc (Fintype.card V) d +
      cloc (Fintype.card V) d ≤ Vb + 100 * S := by rw [hsc]; linarith
  have hrW : S + Vb + S + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤ Vb + 100 * S := by
    have : 0 ≤ S := by
      have := cloc_nonneg (Fintype.card V) d; linarith
    linarith
  have hw1 := w1_nbhdList h hW3 hW1 j
  have hbp := bpIs_ctxOf_of_eq (P := P) σ (c0 := c0) h.bp p j
  exact
    { conv := hconv
      crude := hcrude
      Ds := typeHyps_Ds hd hS (ρ.p j) hw1 hrW
      es := typeHyps_es hd hS (ρ.p j) hw1 hrW
      Do := typeHyps_Do hd hS hr
      eo := typeHyps_eo hd hS hr
      M := typeHyps_M hd hS hr
      β0 := typeHyps_β0 hd hS h.κ5 h.β1 hbp hr
      βμ := typeHyps_βμ hd hS h.κ5 h.β1 hbp hr
      cancel := typeHyps_cancel hd hS h.κ5 h.β1 hbp hr }

/-- **L13's `ExtHyps.Z` for a retained context.** -/
theorem hZ_ctx (hd : 2 ≤ d) (h : Inst0 P Sst σ q ρ c0 S Vb β)
    (hloc : 2 * cloc (Fintype.card V) d ≤ 97 * S) {Cm γm : ℝ} (hCm : 0 ≤ Cm)
    (hmd : ∀ (Ψ : EuclideanSpace ℂ (AsgS (Supp ρ) c0.s) ≃L[ℂ] EuclideanSpace ℂ (AsgS (Supp ρ) c0.s))
      (Y0 Y1 : AsgS (Supp ρ) c0.s → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
      ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β)
    (hβm : β ≤ γm) {p : Pref d} (hp : RetS P Sst c0.st S p) (j : Fin m) {H : ℕ} :
    ∀ (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j → (ctxOf σ ρ c0 p j).oC P χ t →
      ∀ γ : Word d H, (ctxOf σ ρ c0 p j).cZ P χ t γ ((ctxOf σ ρ c0 p j).cSig P χ t γ) ≤
        cM c0.b * nrm c0.ρw c0.s c0.u := by
  intro χ _ t _ ho γ
  have hS := std_ctx h hCm hmd hβm hp j
  have hsc : (ctxOf σ ρ c0 p j).Scut = 2 * S := h.scut
  have hr : S + Vb + (ctxOf σ ρ c0 p j).Scut + cloc (Fintype.card V) d ≤ Vb + 100 * S := by
    rw [hsc]; have := cloc_nonneg (Fintype.card V) d; linarith
  exact cont_Z_le hd hS χ t ho hr γ

end CriticalCounting.Walks.Prop31.Final
