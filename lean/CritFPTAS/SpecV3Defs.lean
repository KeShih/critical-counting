import CritFPTAS.AlgTSpec

/-!
# SPEC-V3, part 1: the precision record, layer CCP and the four V3 specifications

Design and frozen hashes: `formalization/reports/SPECV3-design.md`.
Source: `reports/simplify/COMPUTABLE-SIMPLIFIED.md` §1.1 (interface changes (A) and (B)) and §3
Step 1; coordinator decisions Q1–Q3, Q5 in `GAPS.md` (last section, 2026-12-23 ~13:30).

This file contains **definitions and proved elementary bridges only** (no `sorry`). It is added
alongside the frozen v2 specifications of `AlgTSpec.lean`, which stay unchanged (decision Q3).

## (A) The precision record

`Prec = (kθ, kp, kc)` (§1.1(A), "Adopted form"): `kθ` fixes `θ = 1/(kθ+1)` and the clipping
constant, `kp` is the CIT precision exponent, `kc` the compression exponent.  A computable
procedure is a family `Prec → …ProcT d`; the specifications below are stated **at fixed table
constants** `(a, CJ, k₀)` (`ContactIntSpecTAt`, `CompressSpecTAt`), the size exponent `C` is
quantified **after** the precision (inside the `…At` specs), and `PrecFamSpecV3` is the corrected
form of contact.md R4: `∃ kθ, ∀ a CJ k₀, ∃ kp₀ kc₀, ∀ kp ≥ kp₀, ∀ kc ≥ kc₀, …` (monotone in
`kp`/`kc` at fixed `kθ`).  The ill-formed R4 (a single `κ` with `∀ κ ≥ κ₀` and `C` before `κ`) is
not used.

## (B) The contractive-chain property

`ObjRepT.layerApply o j M` is the layer map `Λ_j(M) : E^r → E^r`,
`(Λ_j(M) z)_p = Σ_i Σ_q C_{j,i}[p,q] M_{κ_i} z_q` (learner.md §5.1); `agg_succ_eq_layerApply`
checks that it is exactly one step of the aggregate of `GramSDP.mpObjective` (by `rfl`).
`ObjRepT.LayerCCP o t`: for every `j < t`, every real inner product space `E` and every key datum
`M` with `‖M κ‖ ≤ 1`, `Σ_p ‖Λ_j(M) z_p‖² ≤ (1 + 1/(t+1))² Σ_p ‖z_p‖²` — the ℓ² operator bound
`‖Λ_j(M)‖ ≤ θ_t` on `WithLp 2 (Fin r → E)` (`layerCCP_iff_withLp`).

## The specifications

* `LinOracleSpecCCP` — `LinOracleSpecT` with the accuracy clause required only for `LayerCCP`
  objectives; admissibility, gauge `≤ 1` and the size clause for **every** objective (learner review
  P1: `repIterT_good` uses them on arbitrary inputs).
* `CompressSpecTAt hd a CJ k₀` — the body of `CompressSpecT` at fixed constants
  (`compressSpecT_iff_at` is `Iff.rfl`: the body is verbatim).
* `ContactIntSpecTAt hd tab a CJ k₀` — the body of `ContactIntSpecT` at fixed constants, plus
  `LayerCCP` of both outputs at level `t`, under the same hypotheses (`contactIntSpecT_of_at`
  checks that the body is verbatim).
* `ContactFamAt`, `CompressFamAt`, `PrecFamSpecV3` — the precision-family forms;
  `PrecFamSpecV3.exists_prec` extracts one precision for given constants.
* `DampSpecT` is unchanged and not restated.

## Hypotheses

None: this file states definitions.  Non-vacuity (P16) is proved in `SpecV3NonVac.lean`; the
accuracy theorem `proposition_accuracy_v3` is in `SpecV3Prop.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-! ## (A) The precision record -/

/-- **The precision record** (COMPUTABLE-SIMPLIFIED.md §1.1(A), "Adopted form: A record
`Prec = (kθ, kp, kc)`. `kθ` fixes `θ = 1/(kθ+1)` and the clipping constant. … `kp ≥ C_θ(a, CJ, k₀)`
is the CIT precision exponent. `kc ≥ C_S` is the compression exponent."). -/
structure Prec where
  /-- `θ = 1/(kθ+1)` and the clipping constant (depends on `d` only) -/
  kθ : ℕ
  /-- the CIT precision exponent -/
  kp : ℕ
  /-- the compression exponent -/
  kc : ℕ
  deriving DecidableEq

namespace Prec

/-- `Prec ≃ ℕ × ℕ × ℕ`. -/
def equivProd : Prec ≃ ℕ × ℕ × ℕ where
  toFun p := (p.kθ, p.kp, p.kc)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The precision record is first-order constant data (MILESTONE-A-STATEMENT.md E13, `κA`). -/
instance : Countable Prec := Countable.of_equiv (ℕ × ℕ × ℕ) equivProd.symm

end Prec

/-! ## (B) Layer maps and the contractive-chain property -/

namespace ObjRepT

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **The layer map `Λ_j(M) : E^r → E^r`** of a layered objective (learner.md §5.1: "the layer map
is `Λ_j(M) : E^r → E^r`, `(Λ_j(M)z)_p = Σ_{i: time κ_i = j} Σ_q C_i[p,q] M_{κ_i} z_q`"); the
restriction to entries of time `j` is built into `o.cores`. -/
noncomputable def layerApply (o : ObjRepT V d) (j : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z : Fin o.r → E) : Fin o.r → E :=
  fun p => ∑ i, ∑ q, o.cores j i p q • M (o.ent.get i).1 (z q)

/-- **The layer map is one step of the aggregate** of `mpObjective` (learner.md §5.1:
"`agg_{j+1} = Λ_j(M) agg_j`"). -/
theorem agg_succ_eq_layerApply (o : ObjRepT V d) (j : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u : E) :
    agg o.cores o.fR (o.keyOps M) u (j + 1) = o.layerApply j M (agg o.cores o.fR (o.keyOps M) u j) :=
  rfl

/-- **The contractive-chain property on `t` layers** (COMPUTABLE-SIMPLIFIED.md §1.1(B):
"`LayerCCP o t`: for every `j < t`, every real inner product space `E` and every key datum `M`
with `‖M_κ‖ ≤ 1`, the layer map `Λ_j(M) : E^r → E^r` (ℓ² norm, `WithLp 2`) has
`‖Λ_j(M)‖ ≤ θ_t := 1 + 1/(t+1)`"), stated with the ℓ² norm squared,
`‖z‖² = Σ_p ‖z_p‖²` (learner.md §5.1: "The norm on `E^r` is `‖z‖² = Σ_p ‖z_p‖²`"). -/
def LayerCCP (o : ObjRepT V d) (t : ℕ) : Prop :=
  ∀ j < t, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E), (∀ κ, ‖M κ‖ ≤ 1) → ∀ z : Fin o.r → E,
      ∑ p, ‖o.layerApply j M z p‖ ^ 2 ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2 * ∑ p, ‖z p‖ ^ 2

theorem one_le_ccpBound (t : ℕ) : (1 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := by
  have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  linarith

/-- **`LayerCCP` is the operator-norm bound on `WithLp 2 (Fin r → E)`.** -/
theorem layerCCP_iff_withLp (o : ObjRepT V d) (t : ℕ) :
    o.LayerCCP t ↔ ∀ j < t, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (M : TKey V d → E →L[ℝ] E), (∀ κ, ‖M κ‖ ≤ 1) → ∀ z : Fin o.r → E,
        ‖(WithLp.toLp 2 (o.layerApply j M z) : PiLp 2 fun _ : Fin o.r => E)‖ ≤
          (1 + 1 / ((t : ℝ) + 1)) * ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin o.r => E)‖ := by
  have hθ : (0 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := le_trans zero_le_one (one_le_ccpBound t)
  have key : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : Fin o.r → E),
      ‖(WithLp.toLp 2 w : PiLp 2 fun _ : Fin o.r => E)‖ ^ 2 = ∑ p, ‖w p‖ ^ 2 := by
    intro E _ _ w
    rw [PiLp.norm_sq_eq_of_L2]
  constructor
  · intro h j hj E _ _ M hM z
    have h1 := h j hj E M hM z
    rw [← key, ← key, ← mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hθ (norm_nonneg _))
      two_ne_zero).1 h1
  · intro h j hj E _ _ M hM z
    have h1 := h j hj E M hM z
    rw [← key, ← key, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

end ObjRepT

/-! ## The V3 specifications -/

section Specs

variable {d : ℕ}

/-- **LIN-ORACLE under the contractive-chain property** (COMPUTABLE-SIMPLIFIED.md §1.1(B):
"`LinOracleSpecCCP` keeps admissibility, gauge `≤ 1` and the size clause for **every** objective,
and asks for `optT − η₀ ≤ valRep` only under `LayerCCP o t`"; §3 Step 1).  One constant `C` before
all inputs; the optimum is the defined `optT` of `LinOracleSpecT`. -/
def LinOracleSpecCCP (linOracle : LinOracleProcT d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
    (linOracle V o t η₀).Admissible ∧ (linOracle V o t η₀).gauge ≤ 1 ∧
    (o.LayerCCP t → o.optT t - η₀ ≤ o.valRep t (linOracle V o t η₀)) ∧
    (linOracle V o t η₀).size ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C

/-- `LinOracleSpecT` implies `LinOracleSpecCCP` (the accuracy hypothesis is unused). -/
theorem linOracleSpecCCP_of_linOracleSpecT {linOracle : LinOracleProcT d}
    (h : LinOracleSpecT linOracle) : LinOracleSpecCCP linOracle := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun V _ _ o t η₀ hη => by
    obtain ⟨h1, h2, h3, h4⟩ := hC V o t η₀ hη
    exact ⟨h1, h2, fun _ => h3, h4⟩⟩

/-- **INTEG-COMPRESS at fixed table constants** (COMPUTABLE-SIMPLIFIED.md §3 Step 1:
"`CompressSpecTAt hd (a CJ : ℝ) (k₀ : ℕ) (cp : CompressProcT d) : Prop := ∃ C : ℕ, ∀ V …
(body of CompressSpecT at these constants)`").  The body is verbatim (`compressSpecT_iff_at`). -/
def CompressSpecTAt (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (compress : CompressProcT d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (t : ℕ) (m : MixRepT V d) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
    m.Admissible → m.gauge ≤ 1 →
      (compress V P 𝔗 t m η).Admissible ∧ (compress V P 𝔗 t m η).gauge ≤ 1 ∧
      (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
        (compress V P 𝔗 t m η).size ≤ (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
      (P.toTree hd).levelNormSq (m.eval P 𝔗 - (compress V P 𝔗 t m η).eval P 𝔗) t ≤ (η : ℝ) ^ 2

/-- **The frozen `CompressSpecT` is `CompressSpecTAt` at every set of constants** (definitional:
the body is verbatim). -/
theorem compressSpecT_iff_at (hd : 2 ≤ d) (compress : CompressProcT d) :
    CompressSpecT hd compress ↔
      ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ → CompressSpecTAt hd a CJ k₀ compress :=
  Iff.rfl

/-- **INTEG-CONTACT at fixed table constants, with the CCP clause** (COMPUTABLE-SIMPLIFIED.md §3
Step 1: "`ContactIntSpecTAt hd tab (a CJ : ℝ) (k₀ : ℕ) (ci : ContactIntProcT d) : Prop := ∃ C : ℕ,
∀ V … (body of ContactIntSpecT at these constants) ∧ (ci V P tabs Lv x t η).1.LayerCCP t ∧
(ci V P tabs Lv x t η).2.LayerCCP t`"; §1.1(B): "`ContactIntSpecTAt` adds `LayerCCP` of both
outputs").  The first conjunct is verbatim the body of `ContactIntSpecT` (`contactIntSpecT_of_at`);
the CCP clause holds under the same hypotheses. -/
def ContactIntSpecTAt (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (a CJ : ℝ) (k₀ : ℕ)
    (contactInt : ContactIntProcT d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
          (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |(contactInt V P tabs Lv x t η).1.valT t M u v -
            a5Fst hd P (P.tableFactor tab) (evalPairL P tabs x)
              (slice t (readFn P (tabs t) u v M))| ≤ η ∧
        |(contactInt V P tabs Lv x t η).2.valT t M u v -
            a5Snd hd P (P.tableFactor tab) (evalPairL P tabs x)
              (slice t (readFn P (tabs t) u v M))| ≤ η) ∧
      ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
        (contactInt V P tabs Lv x t η).1.size + (contactInt V P tabs Lv x t η).2.size ≤
          (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
      (contactInt V P tabs Lv x t η).1.LayerCCP t ∧ (contactInt V P tabs Lv x t η).2.LayerCCP t

/-- **Forgetting the CCP clause gives the frozen `ContactIntSpecT`** (the body is verbatim). -/
theorem contactIntSpecT_of_at (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {contactInt : ContactIntProcT d}
    (h : ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ → ContactIntSpecTAt hd tab a CJ k₀ contactInt) :
    ContactIntSpecT hd tab contactInt := by
  intro a CJ k₀ ha hCJ
  obtain ⟨C, hC⟩ := h a CJ k₀ ha hCJ
  exact ⟨C, fun V _ _ P tabs Lv x t η ρ hη htc h1 h2 hg => (hC V P tabs Lv x t η ρ hη htc h1 h2 hg).1⟩

/-- **The contact family at a fixed `kθ`** (COMPUTABLE-SIMPLIFIED.md §3 Step 5: "`citN_spec`:
`∃ kθ, ∀ a CJ k₀, 0 < a → 0 ≤ CJ → ∃ kp₀, ∀ kp ≥ kp₀, ∃ C,` …"; the size exponent `C` is inside
`ContactIntSpecTAt`, after the precision). -/
def ContactFamAt (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (kθ : ℕ)
    (contactF : Prec → ContactIntProcT d) : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ → ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
    ContactIntSpecTAt hd tab a CJ k₀ (contactF ⟨kθ, kp, kc⟩)

/-- **The compression family at a fixed `kθ`** (COMPUTABLE-SIMPLIFIED.md §3 Step 7:
"`compressSpecTAt_compressQ : ∃ kc₀ kp₀, ∀ kc ≥ kc₀, ∀ kp ≥ kp₀, CompressSpecTAt … (compressQ p)`"),
with the thresholds chosen after the table constants. -/
def CompressFamAt (hd : 2 ≤ d) (kθ : ℕ) (compressF : Prec → CompressProcT d) : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ → ∃ kp₀ kc₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp → kc₀ ≤ kc →
    CompressSpecTAt hd a CJ k₀ (compressF ⟨kθ, kp, kc⟩)

/-- **The precision-family specification** (the corrected form of contact.md R4,
COMPUTABLE-SIMPLIFIED.md §1.1(A): "Monotonicity in `kp` and `kc` for fixed `kθ` … The size exponent
`C` is quantified **after** the precision"; §3 Step 8: "A common `p` is obtained by taking maxima,
using the monotonicity in `kp` and `kc`"): one `kθ` for both families, then for all table
constants thresholds `kp₀`, `kc₀`, then every larger precision works. -/
def PrecFamSpecV3 (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    (compressF : Prec → CompressProcT d) (contactF : Prec → ContactIntProcT d) : Prop :=
  ∃ kθ : ℕ, ContactFamAt hd tab kθ contactF ∧ CompressFamAt hd kθ compressF

/-- **One precision for given table constants** (Step 8: maxima of the thresholds). -/
theorem PrecFamSpecV3.exists_prec {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt}
    {compressF : Prec → CompressProcT d} {contactF : Prec → ContactIntProcT d}
    (h : PrecFamSpecV3 hd tab compressF contactF) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a)
    (hCJ : 0 ≤ CJ) :
    ∃ p : Prec, CompressSpecTAt hd a CJ k₀ (compressF p) ∧
      ContactIntSpecTAt hd tab a CJ k₀ (contactF p) := by
  obtain ⟨kθ, hI, hC⟩ := h
  obtain ⟨kp₁, hI'⟩ := hI a CJ k₀ ha hCJ
  obtain ⟨kp₂, kc₂, hC'⟩ := hC a CJ k₀ ha hCJ
  exact ⟨⟨kθ, max kp₁ kp₂, kc₂⟩, hC' _ _ (le_max_right _ _) le_rfl,
    hI' _ _ (le_max_left _ _)⟩

end Specs

end CritFPTAS
