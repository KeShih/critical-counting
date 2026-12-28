import CritFPTAS.SpecV3Defs
import CritFPTAS.AlgTCost

/-!
# SPEC-V3, part 4: the endpoint bound of the contact objectives (statement review v1, item P1)

Design, frozen hashes and the review: `formalization/reports/SPECV3-design.md` §10–§11.
Source: `reports/simplify/computable/learner.md` §5.1, "Definition (CCP). `o` is *(c, θ)-contractive
on `t` layers* if: `‖f‖₂ ≤ c` and `‖e‖₂ ≤ c`; for every `j < t`, every `E` and every such `M`,
`‖Λ_j(M)‖ ≤ θ`", and §5.1 (after Lemma 2): "the contact objective `o_t(x)` is
`(c_t, θ_t)`-contractive with `c_t ≤ √#terms + θ_t Σ|σ_i| ≤ poly(size x, ρ)`";
`COMPUTABLE-SIMPLIFIED.md` §1.2 (LO-PERC): "Compute `c(o) := ⌈max(1, ‖f‖₂, ‖e‖₂)⌉` … time is
polynomial in `c(o)`", status table: "on the run, `c(o) ≤ poly` (via `a5_term_decomp`,
`Σ|σ| ≤ C₁(ρ+1)`, and CIT-N endpoints) [SKETCH], cost layer".

`ObjRepT.LayerCCP` (SpecV3Defs) keeps only the `θ` half of the `(c, θ)` definition.  The `c` half
is stated here, **separately**, so that the frozen `ContactIntSpecTAt` (and with it
`proposition_accuracy_v3`, `v3_specs_satisfiable`) is unchanged: the accuracy layer does not need
it, the cost layer (MS-A: LO-PERC's time is polynomial in `c(o)`) does.

This file contains **definitions and proved elementary bridges only** (no `sorry`).

## Definitions

* `ObjRepT.EndpointLE o B` — `‖f‖₂ ≤ B` and `‖e‖₂ ≤ B` (stated with squares).
* `ContactEndpointAt a CJ k₀ ci` — one exponent `C` (before all inputs); under the hypotheses of
  `ContactIntSpecTAt` (verbatim) and a `TabBound`, both outputs satisfy `EndpointLE` with the bound
  `X ^ C`, `X` the size expression of the size clause of `ContactIntSpecT` (verbatim).
* `ContactEndpointFamAt kθ contactF` — the family form, in the quantifier order of `ContactFamAt`.
* `PrecFamSpecV3E` — `PrecFamSpecV3` with the endpoint family at the **same** `kθ`: the target of
  CIT-N / CONTACT-ASM is `ContactFamAt ∧ ContactEndpointFamAt` (review P1).
* `RunEndpointBoundT c tabsF cp lo ci D` — the run-level form (in the style of `RunPolyBoundT`):
  every oracle input of the run (= every contact output met by `linPairT`) has endpoints
  `≤ (n + N + 2)^D`.  This is the clause the cost layer consumes.

## Bridges (proved here)

* `PrecFamSpecV3E.toPrecFamSpecV3`, `PrecFamSpecV3E.exists_prec`.

## Non-vacuity (P16)

`ContactEndpointAt` alone is a bound (the zero procedure meets it).  Its content is in the
conjunction with `ContactIntSpecTAt`: that the conjunction is satisfiable is **INTERFACE-PENDING**
(to be discharged by CIT-N's `contactQ`); the normalization witness `normCI` of `SpecV3NonVac`
violates the endpoint clause (`SpecV3.not_contactEndpointAt_normRoot`, `SpecV3NonVac.lean`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset

namespace ObjRepT

variable {V : Type*} {d : ℕ}

/-- **The endpoint bound** (learner.md §5.1, "Definition (CCP) … `‖f‖₂ ≤ c` and `‖e‖₂ ≤ c`"),
stated with squared ℓ² norms of the rational endpoint vectors cast to `ℝ`. -/
def EndpointLE (o : ObjRepT V d) (B : ℝ) : Prop :=
  ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 ≤ B ^ 2 ∧ ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ B ^ 2

end ObjRepT

section Specs

variable {d : ℕ}

/-- **The endpoint clause of INTEG-CONTACT at fixed table constants** (learner.md §5.1: "the
contact objective `o_t(x)` is `(c_t, θ_t)`-contractive with `c_t ≤ √#terms + θ_t Σ|σ_i| ≤
poly(size x, ρ)`"; statement review P1(ii)).  One exponent `C` before all inputs; the hypotheses
are verbatim those of `ContactIntSpecTAt`, plus the `TabBound` of the size clause; the bound is the
size clause's polynomial `X ^ C` (weaker than the source's `poly(size x, ρ)`). -/
def ContactEndpointAt (a CJ : ℝ) (k₀ : ℕ) (contactInt : ContactIntProcT d) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
    ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
      (contactInt V P tabs Lv x t η).1.EndpointLE
          (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C
            : ℕ) : ℝ) ∧
      (contactInt V P tabs Lv x t η).2.EndpointLE
          (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C
            : ℕ) : ℝ)

/-- **The endpoint family at a fixed `kθ`** (statement review P1(iii)), in the quantifier order of
`ContactFamAt`: for all table constants a threshold `kp₀`, then every larger `kp` (and every `kc`). -/
def ContactEndpointFamAt (kθ : ℕ) (contactF : Prec → ContactIntProcT d) : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ → ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
    ContactEndpointAt a CJ k₀ (contactF ⟨kθ, kp, kc⟩)

/-- **The precision-family specification with endpoints**: `PrecFamSpecV3` with the endpoint family
at the same `kθ` (statement review P1: "make the CIT-N/CONTACT-ASM target `ContactFamAt ∧
ContactEndpointFamAt`"). -/
def PrecFamSpecV3E (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    (compressF : Prec → CompressProcT d) (contactF : Prec → ContactIntProcT d) : Prop :=
  ∃ kθ : ℕ, ContactFamAt hd tab kθ contactF ∧ ContactEndpointFamAt kθ contactF ∧
    CompressFamAt hd kθ compressF

/-- Forgetting the endpoint family. -/
theorem PrecFamSpecV3E.toPrecFamSpecV3 {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt}
    {compressF : Prec → CompressProcT d} {contactF : Prec → ContactIntProcT d}
    (h : PrecFamSpecV3E hd tab compressF contactF) : PrecFamSpecV3 hd tab compressF contactF := by
  obtain ⟨kθ, hI, -, hC⟩ := h
  exact ⟨kθ, hI, hC⟩

/-- **One precision for given table constants, with endpoints** (maxima of the three thresholds). -/
theorem PrecFamSpecV3E.exists_prec {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt}
    {compressF : Prec → CompressProcT d} {contactF : Prec → ContactIntProcT d}
    (h : PrecFamSpecV3E hd tab compressF contactF) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a)
    (hCJ : 0 ≤ CJ) :
    ∃ p : Prec, CompressSpecTAt hd a CJ k₀ (compressF p) ∧
      ContactIntSpecTAt hd tab a CJ k₀ (contactF p) ∧ ContactEndpointAt a CJ k₀ (contactF p) := by
  obtain ⟨kθ, hI, hE, hC⟩ := h
  obtain ⟨kp₁, hI'⟩ := hI a CJ k₀ ha hCJ
  obtain ⟨kp₃, hE'⟩ := hE a CJ k₀ ha hCJ
  obtain ⟨kp₂, kc₂, hC'⟩ := hC a CJ k₀ ha hCJ
  refine ⟨⟨kθ, max (max kp₁ kp₃) kp₂, kc₂⟩, hC' _ _ (le_max_right _ _) le_rfl,
    hI' _ _ ((le_max_left _ _).trans (le_max_left _ _)),
    hE' _ _ ((le_max_right _ _).trans (le_max_left _ _))⟩

end Specs

section Run

variable {d : ℕ}

/-- **The endpoint bound on the run, for one exponent `D`** (COMPUTABLE-SIMPLIFIED.md §1.2 status
table: "on the run, `c(o) ≤ poly` … [SKETCH], cost layer"; statement review P1, optional
run-level form): on every problem, every damping vector in the sandwich and every `N ≥ 1`, at
every step `j` and every level `t`, both contact objectives that `linPairT` hands to the oracle
(the arguments are those of the contact clause of `RunPolyBoundT`, verbatim) have endpoints
`≤ (n + N + 2)^D`; so `c(o) ≤ (n + N + 2)^D` for every oracle input of the run. -/
def RunEndpointBoundT (c : AlgConsts) (tabsF : TableCon d) (compress : CompressProcT d)
    (linOracle : LinOracleProcT d) (contactInt : ContactIntProcT d) (D : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (N : ℕ),
    1 ≤ N → P.DampSandwich (fun v => (Dp v : ℝ)) (Fintype.card V) →
    ∀ (j : ℕ) (t : Fin (Fintype.card V)),
      (contactInt V P (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ))
          (Fintype.card V) (scalePairL (c.R d (Fintype.card V) (epsN N))
            (runT c tabsF compress linOracle contactInt V P Dp N j)) t
          (c.etaLT d (Fintype.card V) (epsN N))).1.EndpointLE
        (((Fintype.card V + N + 2) ^ D : ℕ) : ℝ) ∧
      (contactInt V P (tabsF P Dp (Fintype.card V) (c.s d (Fintype.card V) (epsN N) : ℝ))
          (Fintype.card V) (scalePairL (c.R d (Fintype.card V) (epsN N))
            (runT c tabsF compress linOracle contactInt V P Dp N j)) t
          (c.etaLT d (Fintype.card V) (epsN N))).2.EndpointLE
        (((Fintype.card V + N + 2) ^ D : ℕ) : ℝ)

end Run

end CritFPTAS
