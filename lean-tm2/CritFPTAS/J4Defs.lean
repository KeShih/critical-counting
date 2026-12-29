import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.ConcreteD4Defs

/-!
# J4: the constants order of `ε₀`/`M20` (and every loss-dependent D6 constant) — definitions and the clash
(`J4Defs`; sorry-free)

Job `j4` (CA-1 risk J4, `reports/CA1-design.md` §4; GAPS 2026-12-25 ~21:20 item 4); design log
`reports/J4-design.md`.  New module; no existing file is edited.

## The defect (J4)
`ReadoutAsm4.Fam4` fixes the D6 constants `K2` (among them the (A20) tilt `ε₀`, its truncation `M20`, the (K4)
fraction `ω`, the blocks) before the readout loss `p.ε`, and `ConcreteA4` asks `RD12ConstOK4 F ε` at **every**
`ε > 0` and `RepAll` at **every** admissible `p.ε`.  The source chooses these constants **after** the loss
(`readout.md:104`; `stops.md:73`; `cover.md:45`; PARAMS-SC rows 27a, 39–41, 46, 58), and `AH.ReadoutHyp2On`
(`AHM2v2Defs.lean:43`) allows it: there the model, hence `K2`, comes after `ε`.

## Contents
* §1 **the clash, Lean** (family-independent): `a20_tag_budget` — any `LocalPrices` term whose (A20) factor has
  the exact modulus `e^{ε₀·oth}` (SC-COVER `price_phi_impl`, `SCCover.lean:178`) meets `ε₀·oth ≤ ε·m/2` at loss
  `ε` (from `a20`, `tags` and `RD12ConstOK4`'s `εA·Ctag ≤ ε/2`); `a20_fixed_eps0` — at fixed `ε₀ > 0` this
  at every `ε > 0` forces `oth = 0`; `fam_a20_clash` — the same at the constants of any `Fam4` with `F.K2.Ok`
  and `∀ ε, RD12ConstOK4 F ε`.
* §2 **the repaired binders** (ε-indexed families): `ConcreteA4At F ε tS` (= `ConcreteA4 F tS` read at the one
  loss `ε`: `RD12ConstOK4 F ε` and the instance clauses only where `p.ε = ε`), `ConcreteB4At`, `UnifThr`
  (window/damping thresholds uniform in `ε`, as `ReadoutHyp2OnPos` quantifies them before `ε`), `ConcreteE`;
  the lifts `concreteA4At_of`, `concreteB4At_of`, `concreteE_const`, `unifThr_const` (the old single-family
  binders imply the new ones, so the new set is no stronger).

## Named hypotheses introduced here (LOCAL_WORKFLOW §2.6)
None as theorems' binders beyond the definitions themselves; `ConcreteA4At`, `ConcreteB4At` are the v4 owner
Props `ConcreteA4`, `ConcreteB4` (`ReadoutAsm4Defs.lean:307, 352`) restricted to the instances with `p.ε = ε`,
their clause bodies verbatim.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.J4

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4
open CritFPTAS.Probe2A6A4

/-! ## 1. The clash (J4), family-independent -/

section Clash

variable {Side Desc RA L : Type*}

/-- **The (A20) tag budget at loss `ε`** (`LocalPrices.a20`, `.tags`, `Probe2A6A4R18.lean:363`; RD12's
`εA·Ctag ≤ ε/2`, `ReadoutAsm4Defs.lean:263`): a term of a priced implicit model whose (A20) factor has the exact
modulus `e^{ε₀·oth}` (`SC.Cover.price_phi_impl`) carries `ε₀·oth ≤ ε·m/2`. -/
theorem a20_tag_budget (M : ImplModel Side Desc RA L) {d : ℕ}
    {θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside : ℝ} {p m : ℕ}
    (hM : LocalPrices M d θ CW η Cpr CU ε₁ εA Ctag εZ Cz Cside p m) (hεA : 0 ≤ εA) {ε : ℝ}
    (hAC : εA * Ctag ≤ ε / 2) {s : Side} (hs : s ∈ M.sides) (t : TermData Desc) {ε0 : ℝ} {oth : ℕ}
    (hY : ‖M.yf s t‖ = Real.exp (ε0 * oth)) : ε0 * oth ≤ ε * m / 2 := by
  have h1 := hM.a20 s hs t
  rw [hY] at h1
  have h2 : ε0 * oth ≤ εA * M.ntag s t := Real.exp_le_exp.mp h1
  have h3 : εA * (M.ntag s t : ℝ) ≤ εA * (Ctag * m) := mul_le_mul_of_nonneg_left (hM.tags s hs t) hεA
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4 : εA * (Ctag * m) ≤ ε / 2 * m := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hAC hm
  linarith

/-- **Fixed `ε₀`, every loss**: if `ε₀ > 0` and `ε₀·oth ≤ ε·m/2` at every `ε > 0`, then `oth = 0`. -/
theorem a20_fixed_eps0 {ε0 : ℝ} (hε0 : 0 < ε0) {oth m : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ε0 * oth ≤ ε * m / 2) : oth = 0 := by
  by_contra hne
  have hoth : (1 : ℝ) ≤ oth := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpos : (0 : ℝ) < ε0 / (m + 1) := div_pos hε0 (by linarith)
  have h1 := h (ε0 / (m + 1)) hpos
  have h2 : ε0 ≤ ε0 * oth := le_mul_of_one_le_right hε0.le hoth
  have h3 : ε0 / (m + 1) * m / 2 < ε0 := by
    rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **J4 at the family's constants** (family-independent): for every `Fam4` with `F.K2.Ok` and
`RD12ConstOK4 F ε` at every `ε > 0` (the constant clauses of `ConcreteA4`), if at every loss `ε > 0` some priced
implicit model at the family's prices `(F.CW ε, …, F.p12 ε)` (the `ImplRep.Prices` form of `RepAll`,
`RD12LDefs.lean:111`) has a term of interval length `m` whose (A20) factor has the exact modulus
`e^{F.K2.ε0·oth}` — the designated producer of `Prices.a20` (RD12-design §5: `le_of_eq` with
`ntag := Σ oth`, `ε_A := K.ε0`, the A20 parameter of `Inst4.K = withHc F.K2 Hc`) — then `oth = 0`.  So with
`K2` fixed before the loss, no implicit history of bounded length may carry an (A20) "other" tag. -/
theorem fam_a20_clash {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd) (hK : F.K2.Ok)
    (hRD : ∀ ε, 0 < ε → RD12ConstOK4 F ε) (len oth : ℕ)
    (hrep : ∀ ε : ℝ, 0 < ε → ∃ (Side Desc RA L : Type) (M : ImplModel Side Desc RA L) (s : Side)
      (t : TermData Desc), s ∈ M.sides ∧
      LocalPrices M d (thetaW d) (F.CW ε) (F.ηW ε) (F.Cpr ε) (F.CU ε) (F.ε₁ ε) (F.εA ε) (F.Ctag ε)
        (F.εZ ε) 0 (F.Cside ε) (F.p12 ε) len ∧
      ‖M.yf s t‖ = Real.exp (F.K2.ε0 * oth)) : oth = 0 := by
  have hε0 : 0 < F.K2.ε0 := hK.1.2.2.2.2
  refine a20_fixed_eps0 hε0 (m := len) fun ε hε => ?_
  obtain ⟨-, -, -, hεA, -, -, -, -, hAC⟩ := hRD ε hε
  obtain ⟨Side, Desc, RA, L, M, s, t, hs, hM, hY⟩ := hrep ε hε
  exact a20_tag_budget M hM hεA hAC hs t hY

end Clash

/-! ## 2. The repaired binders: ε-indexed families -/

section Owners

variable {d m : ℕ} {Qd : Quadrature d m} (F : Fam4 d Qd)

/-- **PHI-INST v4 at one loss `ε`**: `ReadoutAsm4.ConcreteA4 F tS` (`ReadoutAsm4Defs.lean:307`) with the RD12
side conditions only at `ε` and the instance clauses (verbatim, same order) only at the instances with
`p.ε = ε`. -/
def ConcreteA4At (ε : ℝ) (tS : ℕ) : Prop :=
  F.K2.Ok ∧ 0 ≤ F.Wmax ∧ 0 ≤ F.Bmax ∧ RD12ConstOK4 F ε ∧
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → p.ε = ε →
    (∀ a, 1 ≤ Hid2.ℓA (F.inst p x).X.toV2 a) ∧
    cutL p.CH x.n x.s ≤ (F.inst p x).Hc ∧
    RD4V4.UnivLocal (F.inst p x).K (F.inst p x).Gn x.t ∧
    RD4V4.ImpStatic (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    (∃ M : ℝ, RD4V4.ValsHol (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl F.rHol M) ∧
    RD4L.ValsBdd x.P (F.inst p x).X (F.inst p x).Vl ∧
    RD4L.ValsMeas4 x.P (F.inst p x).X (F.inst p x).Vl ∧
    RD4V4.ImpSplitOK (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).Ci ∧
    RD4V4.ImpFacLocal (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    CiPCent4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (cutL p.CH x.n x.s) Qd
      (F.inst p x).Ci ∧
    RD12L.RepAll (F.model p x).base (F.CW p.ε) (F.ηW p.ε) (F.Cpr p.ε) (F.CU p.ε) (F.ε₁ p.ε)
      (F.εA p.ε) (F.Ctag p.ε) (F.εZ p.ε) (F.Cside p.ε) (F.p12 p.ε) ∧
    RecHom4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl ∧
    (∀ (q : Word d x.t × (Fin x.t → Fin m)), ∀ v ∈ InterpLog.tube F.rvFix,
      SC.KID.Phi4DegBound (F.inst p x).K (RD4V4.In4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn
        (F.inst p x).Vl) x.t (F.inst p x).R7.degU (F.inst p x).R7.degZ q v) ∧
    (∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      SC.KID.CpolyDegBound x.P Qd p.R (F.inst p x).R7.degU w ρ) ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m), (x.P.bareRun w).isSome = true →
      SCB25.Z12CodeAtBare4 F.K2 x.P (F.inst p x).X.toV2 ((F.inst p x).Vl.toVals2 x.P.G) (w, ρ')
        (univ4 F.K2 (F.inst p x).Gn x.t)) ∧
    (∀ (w : Word d x.t) (ρ' : Fin x.t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ), Integrable (fun η =>
      ∑ a : (mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P)).toIn2.A20H F.K2,
        ((mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
          (SCB25.piBare x.P)).toIn2.a20Law F.K2 a : ℂ) *
          MvPolynomial.aeval (PhiIn.evalAt u z v)
            ((mkIn4Pi F.K2 x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
              (SCB25.piBare x.P)).phiPoly F.K2 x.t (w, ρ') η a v))
      ((F.inst p x).X.muPhi3 F.K2 x.P)) ∧
    CertVanishV4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl (F.inst p x).certEv ∧
    (∀ src ∈ (F.inst p x).Gn.orig, InitOK F.K2.g F.K2.c1WL src) ∧
    FieldFore (F.model p x) ∧ FieldEnvBd (F.model p x) F.Wmax ∧ FieldBslBd (F.model p x) F.Bmax ∧
    (x.t = 0 → ∀ hd0 : 0 < d, Z3Gen (F.inst p x).K (F.inst p x).Gn hd0 ∧
      Z3Val (mkIn4Pi (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P)) hd0 ∧
      1 ≤ (F.inst p x).R7.degZ)

/-- **KID-EXPAND v4 at one loss `ε`**: `ReadoutAsm4.ConcreteB4 F tS` (`ReadoutAsm4Defs.lean:352`) at the instances
with `p.ε = ε` (body verbatim). -/
def ConcreteB4At (ε : ℝ) (tS : ℕ) : Prop :=
  ∀ (p : Par) (x : Instc d), InstOK4 F tS p x → p.ε = ε → 1 ≤ x.t →
    ∀ (w : Word d x.t) (ρ : Fin x.t → Fin m), x.P.live w →
      SC.KID.KIDHyps4 (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (SCB25.piBare x.P) w ρ Qd p.R

/-- The old owner Prop gives the one-loss form (**proved**; pure weakening). -/
theorem concreteA4At_of {ε : ℝ} (hε : 0 < ε) {tS : ℕ} (h : ConcreteA4 F tS) : ConcreteA4At F ε tS :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1 ε hε, fun p x hok _ => h.2.2.2.2 p x hok⟩

/-- The old owner Prop gives the one-loss form (**proved**; pure weakening). -/
theorem concreteB4At_of (ε : ℝ) {tS : ℕ} (h : ConcreteB4 F tS) : ConcreteB4At F ε tS :=
  fun p x hok _ => h p x hok

/-- **The one-loss forms are exactly a decoupling of the old owner Prop** (**proved**): `ConcreteA4 F tS` holds iff
`ConcreteA4At F ε tS` holds at every loss `ε > 0` (so the copied clause body is the old one, and at a constant
family nothing else changes). -/
theorem concreteA4_iff_at {tS : ℕ} : ConcreteA4 F tS ↔ ∀ ε : ℝ, 0 < ε → ConcreteA4At F ε tS := by
  constructor
  · intro h ε hε
    exact concreteA4At_of F hε h
  · intro h
    obtain ⟨hK, hW, hB, -, -⟩ := h 1 one_pos
    exact ⟨hK, hW, hB, fun ε hε => (h ε hε).2.2.2.1,
      fun p x hok => (h p.ε hok.2.2.2.1).2.2.2.2 p x hok rfl⟩

/-- The same for KID-EXPAND (**proved**). -/
theorem concreteB4_iff_at {tS : ℕ} : ConcreteB4 F tS ↔ ∀ ε : ℝ, ConcreteB4At F ε tS :=
  ⟨fun h ε => concreteB4At_of F ε h, fun h p x hok => h p.ε p x hok rfl⟩

end Owners

section Fam

variable {d m : ℕ} {Qd : Quadrature d m}

/-- **Uniform thresholds** of an ε-indexed family: the window, damping and exponent thresholds of every member
are bounded by `R₀`, `rb₀`, `bexp₀` (`ShortShared4AH.lean:35`: `HReadPosStmt` quantifies `R`, `rb`, `bexp`
before the loss). -/
def UnifThr (G : ℝ → Fam4 d Qd) (R₀ rb₀ : ℕ) (bexp₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (G ε).R₀ ≤ R₀ ∧ (G ε).rb₀ ≤ rb₀ ∧ ∀ rb, (G ε).bexp₀ rb ≤ bexp₀ rb

/-- **The repaired owner binders (J4)**: at every loss `ε > 0` the member `G ε` meets PHI-INST and KID-EXPAND at
that loss and the loss-free owner Props `ConcreteC4`, `ConcreteD4R` (`ReadoutAsm4Defs.lean:362`,
`ConcreteD4Defs`), all at `tS`. -/
def ConcreteE (G : ℝ → Fam4 d Qd) (tS : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ConcreteA4At (G ε) ε tS ∧ ConcreteB4At (G ε) ε tS ∧ ConcreteC4 (G ε) tS ∧
    ConcreteD4.ConcreteD4R (G ε) tS

/-- **The old binders give the new ones** (constant family; **proved**): the J4 binder set is no stronger than the
v4.1 one. -/
theorem concreteE_const (F : Fam4 d Qd) {tS : ℕ} (hA : ConcreteA4 F tS) (hB : ConcreteB4 F tS)
    (hC : ConcreteC4 F tS) (hD : ConcreteD4.ConcreteD4R F tS) : ConcreteE (fun _ => F) tS :=
  fun ε hε => ⟨concreteA4At_of F hε hA, concreteB4At_of F ε hB, hC, hD⟩

/-- **At a constant family the J4 binders are exactly the v4.1 binders** (**proved**). -/
theorem concreteE_const_iff (F : Fam4 d Qd) {tS : ℕ} :
    ConcreteE (fun _ => F) tS ↔
      ConcreteA4 F tS ∧ ConcreteB4 F tS ∧ ConcreteC4 F tS ∧ ConcreteD4.ConcreteD4R F tS := by
  constructor
  · intro h
    obtain ⟨-, -, hC, hD⟩ := h 1 one_pos
    refine ⟨(concreteA4_iff_at F).mpr fun ε hε => (h ε hε).1, ?_, hC, hD⟩
    exact (concreteB4_iff_at F).mpr fun ε => by
      rcases lt_or_ge 0 ε with hε | hε
      · exact (h ε hε).2.1
      · intro p x hok hpe
        have h0 : 0 < p.ε := hok.2.2.2.1
        rw [hpe] at h0
        exact absurd h0 (not_lt.mpr hε)
  · rintro ⟨hA, hB, hC, hD⟩
    exact concreteE_const F hA hB hC hD

/-- A constant family has uniform thresholds (**proved**). -/
theorem unifThr_const (F : Fam4 d Qd) : UnifThr (fun _ => F) F.R₀ F.rb₀ F.bexp₀ :=
  fun _ _ => ⟨le_rfl, le_rfl, fun _ => le_rfl⟩

end Fam

end CritFPTAS.J4
