import CritFPTAS.Spec
import CritFPTAS.PartitionFunction
import CritFPTAS.AlgRat
import CriticalCounting.Ising.Cost.TimeM

/-!
# Milestone A: the top-level statement

Revision 2 (2026-12-23), after three independent statement audits
(`reports/milestoneA-audit/audit-1.md`, `audit-2.md`, `audit-3.md`). The design, the disposition of
every audit problem and the consequences for the plan are in
`formalization/reports/MILESTONE-A-STATEMENT.md`. Milestone A is defined in `REUSE_AUDIT.md` §7,
and the cost standard in `LOCAL_WORKFLOW.md` §1.

This file contains **definitions and proved elementary lemmas only**. It proves no part of the
FPTAS.

## What Lean referees, and what it does not (read first)

The owner's criterion (2026-12-23) is that the top-level FPTAS statement be correct, with Lean
refereeing everything below it. Under the TimeM cost standard this holds for one half of the
statement.

* **Accuracy and value: refereed by Lean.** A proof of the target theorem `fptas_milestoneA`
  (below) checks two things: the named function `fptasCore Δ K` satisfies the accuracy clause of
  `Spec.FPTAS` verbatim, and the named mirror returns the same value on every input.
* **Time: not refereed by the statement.** The clause `time_le` says only that the named mirror
  *declares* a charge of at most `P(|inputEnc x|)`.
  - Whether those charges are honest is a property of the **text** of the mirror. No Lean
    proposition about the mirror as a function can express it
    (`MilestoneAVacCost.mirror_eta`, `MilestoneAVacCost.shallow_indistinguishable`).
  - `MilestoneAHeadline.brute_force` (proved below): exact brute force, which is computable and
    exponential, together with a mirror that undercharges, satisfies the headline with
    `κ = Unit`.
* **The trusted base of the time claim** is therefore:
  - this statement;
  - the full text of every definition reachable from `fptasCoreM`;
  - the prices of the imported TimeM primitives and routines.

  The review of that text is specified below (C0–C10), together with the mechanical guards G1–G4.
  The previous headlines `ising_fptas` and `hardcore_qptas` had the same trusted base.
* Only two routes make the time half refereed by Lean: `Spec.FPTAS` (TM2; Milestone B, paused)
  and Milestone A′ (one reviewed interpreter for a deep-embedded program class; deferred).

## Status

Milestone A is **not provable today**.
- Its accuracy clause is unconditional. The current chain proves it only from `ApproxHypT`, which
  M1 reduces to the open hypotheses `I2Hyp`, `V9Hyp` and `V6CoefRead`.
- The target theorem takes **no arguments**. A version that takes these hypotheses is a
  conditional result, not Milestone A.
- Several planned computable procedures rest on mathematics labelled [SKETCH] (report §7).

## The top-level statement

`MilestoneAHeadline κ core coreM` is a closed `Prop`, frozen together with `MilestoneA` and
`MilestoneAConsts`. It says: for every `Δ ≥ 3` there are constant data `K : κ Δ` and a polynomial
`P : Polynomial ℕ` such that `MilestoneA Δ (core Δ K) (coreM Δ K) P`. That is, on **every** input
`x : FPTASInput` (`Spec.lean`: `n` in unary, an edge list, and `m` in unary with `ε = 1/m`):
* `val_eq`: `(coreM Δ K x).val = core Δ K x`;
* `accuracy`: if `x.Admissible Δ` and `1 ≤ x.m`, then
  `|core Δ K x / Z_{x.graph}(λ_c(Δ−1)) − 1| ≤ 1/m`, against the real hard-core partition
  function `Z` of `PartitionFunction.lean`. This is verbatim the accuracy clause of `Spec.FPTAS`;
* `time_le`: `(coreM Δ K x).time ≤ P.eval |inputEnc x|`.

`MilestoneAHeadline.iff_expanded` states this fully unfolded. The target theorem is

    theorem fptas_milestoneA : MilestoneAHeadline κA fptasCore fptasCoreM

Its acceptance conditions are:
- `κA`, `fptasCore` and `fptasCoreM` are fixed ordinary definitions;
- the theorem takes no arguments;
- `#print axioms` stays within `propext`, `Classical.choice` and `Quot.sound`;
- G1–G4 pass, and the review C0–C10 is recorded.

**Non-constructive in the algorithm data.**
- `∃ K` ranges over algorithm data, not only over constants of the time bound. The algorithm data
  are the HYP-M local table, `AlgConsts`, the precision record and the readout parameters.
- The headline therefore proves that **some** member of the computable family `fptasCore Δ K` is
  an FPTAS. It does not exhibit `K`.
- This matches `Spec.FPTAS`, which is `∃ f`. It differs from the previous headlines, whose
  algorithms `hcAlg` and `isingAlgM` were explicit. The only existential constants there were the
  time-bound constants `C'`, `K'` of `hardcore_qptas`.
- Owner sign-off is pending (report §0).

## Conventions (justified in the report, §2)

* **Accuracy `ε = 1/m`, `m` in unary.** This is the convention of `Spec.FPTAS`. With it,
  "polynomial in `1/ε`" is the same as "polynomial in the input length". `accuracy_conversion`
  turns any rational `ε ∈ (0,1]` into `m = ⌈1/ε⌉ ≤ 1/ε + 1`. See `MilestoneA.relative_error`.
* **The time is bounded for every input**, by a polynomial in `|inputEnc x|`. This is the measure
  of `TM2ComputableInPolyTime`.
  - The bound cannot be `P(n + m)` for all inputs. Non-canonical inputs, such as an edge listed
    `10^9` times, can be arbitrarily long for fixed `n` and `m`. An honest mirror must read the
    whole list, because the last entry can change `Z`.
  - On canonical inputs, `MilestoneA.time_le_poly_nm` gives the `P_Δ(n + m)` form of
    `REUSE_AUDIT.md` §7.
* **`P : Polynomial ℕ`.** Every value of this type is a polynomial, and the type is the one used
  by `TM2ComputableInPolyTime.time`. `monoBound C k = C·(X+2)^k` is a convenience form.

## The range of `Δ` (proved)

The headline assumes `3 ≤ Δ`, and it must:
* `MilestoneA.not_accuracy_le_one` and `MilestoneA.false_of_le_one` prove that for `Δ ≤ 1` the
  predicate is **false** for every algorithm. Here `lamc 0 = −1`, and one isolated vertex has
  `Z = 0`.
* `MilestoneA.trivial_at_two` proves that for `Δ = 2` it is **trivial**. Here `lamc 1 = 0` by
  `x/0 = 0`, so `Z = 1`, and the honest mirror `pure 1` satisfies it.

## What the guards guarantee, and what they do not

* Two guards apply to the core:
  - `core` and `coreM` are computable. The audit must check this with G1, because a definition
    inside a `noncomputable section` is made noncomputable silently.
  - `[Countable (κ Δ)]`.

  Together they guarantee only that `core Δ K` is a computable function of the input relative to
  finitely describable constant data. That is necessary for the word "algorithm". They are **no
  barrier to the trivial solution**: `MilestoneAHeadline.brute_force` passes both. The accuracy
  clause is satisfiable classically (`accuracy_classically_satisfiable`) and also computably
  (`zBrute_accuracy`).
* **`κ Δ` holds first-order constant data only.** Allowed are `ℕ`, `ℤ`, `ℚ`, `Bool`, finite
  products, `Σ` over `ℕ`, lists, and functions on a `Fintype` domain (finite tables). The review
  treats reading `K` as constant cost, which is honest only for such data.
* **Program codes are excluded from `κ`, as a simplification.** The vacuity hazard is `∃` over
  mirrors whose charges are declared, not `∃` over codes. Over a fixed, honestly charged
  first-order interpreter with no expensive opcode at constant price, `∃` over codes would be a
  genuine complexity claim; that is Milestone A′. Such an interpreter would add review load, and
  the plan does not need it.

## Honest-charging review of `fptasCoreM`: items C0–C10 (report §4.3)

Each item is a review obligation on the text of the mirror. An **atom** is one of the following:
- a variable bound by `←`, or a constant-time component of one;
- a field of `K`;
- a closed literal;
- an input field (`x.n`, `x.m`, `x.edges`);
- a parameter of the mirror definition that is an atom at every call site.

* **C0. Scope.** The review covers every definition with result type `TimeM _` reachable from
  `fptasCoreM`, and every pure function in an argument position inside one. The kernel consists
  of the imported `Ising/Cost/TimeM.lean` primitives, the listed routines with time lemmas
  (`solveM`, `herdM`), and at most one new cost-kernel file.
* **C1. Argument discipline.** Every argument of every priced primitive, combinator and routine is
  an atom, or a constant-size constructor of atoms. This covers `getL`'s list **and default**, the
  lists of `mapL filterL allL lengthL sumL`, and every operand.
  - Exceptions go on an allow-list, each with a dominance argument. Example: `List.finRange k`
    consumed by a combinator that charges at least `k + 1`.
* **C2. No free post-processing.** `pure`, `return` and a pure `let` are applied only to
  constant-size constructors of atoms. `<$>`, `<*>` and `let mut` are not used (G3).
* **C3. Control.** A branch is taken only on a `Bool` atom produced by a charged comparison, or by
  a `certify` of a charged computation. A `match` is only on atoms. There is no `dite`/`decide` on
  a Prop that depends on the input.
* **C4. Loops.** A loop is either a combinator over atom lists, or structural recursion over an
  atom list or an atom counter in which every step is charged at least `1`.
  - There is no `for`, `forIn`, `while`, `partial` or `Id.run`.
  - Iteration counts are bounded in the time proof.
* **C5. Functions as data.** Every function-typed argument is a table materialized at a charged
  cost (`fun i => l.getD i d` with `l` an atom), or a table in `K` or in the input. This covers
  `readF`, `readM`, `readV`, and `solveM`'s `A` and `y`.
* **C6. Routines.** A routine counts as priced only together with its time lemma, and only if C1
  and C5 hold at each of its call sites.
* **C7. Declared prices.** Every `charge`/`tick` outside the kernel, and every modelling
  undercharge (T2/T4 type, e.g. `getL` ignoring entry size), is listed with a dominance argument.
* **C8. Value.** `fptasCoreM_val` is proved by unfolding with the `val` lemmas. `fptasCore` does
  not occur in the mirror's call tree.
* **C9. Input and time.**
  - The following are charged: edge-list traversal, endpoint comparisons with `n`,
    deduplication, the degree check, and both rejection paths (non-admissible input and
    `m = 0`). `MilestoneA.inputEnc_length_ge_edges` is the budget.
  - Iteration counts and bit sizes are bounded in the time proof. The primitives charge
    `(sA+sB+1)²`.
* **C10. Reflectable fragment.** The mirror uses only kernel primitives and combinators,
  structural recursion and bounded loops. Then Milestone A′ can later be obtained by reflection,
  with a definitional equation.

**Mechanical guards** (coordinator: `Audit.lean` and the inventory check):
* **G1.** `Lean.isNoncomputable env n = false` for `fptasCore`, `fptasCoreM` and every mirror
  definition. There is no `noncomputable section` around them.
* **G2.** `charge`, `tick`, `TimeM.mk` and anonymous `TimeM` constructors appear only in kernel
  files (grep). `certify` is allowed elsewhere, because it keeps the value and the time
  (`time_certify`).
* **G3.** The following are banned in mirror files (grep): `<$>`, `Functor.map`, `<*>`, `for`,
  `let mut`, `while`, `Id.run`, `partial`, `noncomputable`, `Classical`, `Nat.find`, and
  `.toList` on a `Finset` or `Multiset`.
* **G4.** A direct-constant inventory of each mirror definition (meta command). Every constant
  outside the allow-list is a one-line review item, and `fptasCore` must be absent.

## Transfer to `Spec.FPTAS` (Milestone B, paused)

* `MilestoneA.fptas_of_polyTime`: Milestone A and **any** polynomial-time TM2 machine for the same
  `alg` give `FPTAS Δ`. The proof is `⟨alg, hTM, h.accuracy⟩`: the accuracy clause *is* the one in
  `FPTAS`.
* `MilestoneAHeadline.ultimateTarget_of_polyTime`: the headline, together with such machines for
  the witnessing cores, gives `UltimateTarget`.
* `TM2Simulation alg algM` and `MilestoneA.fptas_of_simulation`.
  - **Caveat (proved).** `TM2Simulation.ofPolyTime` makes a simulation of one given mirror
    uninformative.
  - The TimeM bound transfers to TM2 only through a **generic** compiler: Milestone A′ (CPROG)
    followed by TM2-SIM, both deferred. C10 keeps that route cheap.

## Corollaries (the informal claim)

* `MilestoneA.relative_error` covers every simple graph `G` on `Fin n` with maximum degree `≤ Δ`
  and every rational `ε ∈ (0,1]`. On the canonical input with `m = ⌈1/ε⌉` it gives:
  - `|alg/Z_G(λ_c) − 1| ≤ ε`;
  - `val` equals `alg`;
  - `time ≤ P(n + ⌈1/ε⌉ + 2 + n²(2n+3))`.
* `MilestoneA.time_le_canonical`, `MilestoneA.time_le_poly_nm`: the time bound on canonical
  inputs, of the form `(P ∘ 5(X+1)³)(n + m)`.
* `MilestoneA.inputEnc_length_ge_edges`: `n + m + 2 + 3·#edges ≤ |inputEnc x|`.

## Non-vacuity and vacuity (proved)

* `MilestoneA.not_accuracy_const` (`3 ≤ Δ`): no constant output satisfies the accuracy clause.
* `MilestoneA.closed_exists_vacuous`: `∃ alg algM P, MilestoneA Δ alg algM P` is a theorem.
* `MilestoneAHeadline.brute_force`: the headline holds for exact brute force with a mirror that
  undercharges.

So "Milestone A holds" is a claim about the **named, reviewed** definitions. It is not a property
of the `Prop` alone, and it does **not** replace `UltimateTarget`.
-/

namespace CritFPTAS

open CriticalCounting.Ising.Cost (TimeM)
open Turing

/-! ## The predicate -/

/-- **Milestone A for given definitions** (`REUSE_AUDIT.md` §7). Constants `Δ` and `P` come first,
then every input. The three clauses are:
* the mirror's value is the algorithm's value;
* unconditional accuracy `|alg x / Z − 1| ≤ 1/m` against the real hard-core partition function at
  `λ_c(Δ − 1)` on every admissible input with `m ≥ 1`, verbatim as in `Spec.FPTAS`;
* time at most `P(|inputEnc x|)` on every input.

**Lean referees the first two clauses. It does not referee the honesty of the charges in the
third.** The time clause means "polynomial time" only for a mirror whose text passes the review
C0–C10 of the module docstring. The closed form `∃ alg algM P, MilestoneA Δ alg algM P` is
provable (`MilestoneA.closed_exists_vacuous`; compare `givenMirror_vacuous`). -/
structure MilestoneA (Δ : ℕ) (alg : FPTASInput → ℚ) (algM : FPTASInput → TimeM ℚ)
    (P : Polynomial ℕ) : Prop where
  /-- The mirror computes the algorithm's value. -/
  val_eq : ∀ x : FPTASInput, (algM x).val = alg x
  /-- Unconditional accuracy, verbatim the accuracy clause of `Spec.FPTAS`. -/
  accuracy : ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
    |((alg x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ)
  /-- Charged time polynomial in the input length, on **every** input. -/
  time_le : ∀ x : FPTASInput, (algM x).time ≤ P.eval (inputEnc x).length

/-- **Milestone A at one `Δ`, with `Δ`-constant data.** Fixed computable definitions `core`,
`coreM` take a constant `K` from a countable type `κ`. Examples of such constants are the
algorithm constants, the HYP-M local table, the readout-table parameters and the precision record.
`K` and the polynomial are quantified before every input, so neither depends on the input.

What the side conditions do and do not guarantee:
* Computability of `core` (checked by G1) and `[Countable κ]` make `core K` a computable function
  relative to finitely describable data. They are no barrier to trivial solutions
  (`MilestoneAHeadline.brute_force`).
* Honest charging of `coreM` is a review obligation (C0–C10).
* `κ` holds first-order constant data only (module docstring). -/
def MilestoneAConsts (Δ : ℕ) (κ : Type) [Countable κ] (core : κ → FPTASInput → ℚ)
    (coreM : κ → FPTASInput → TimeM ℚ) : Prop :=
  ∃ (K : κ) (P : Polynomial ℕ), MilestoneA Δ (core K) (coreM K) P

/-- **The top-level statement of Milestone A** (frozen; the target theorem is
`fptas_milestoneA : MilestoneAHeadline κA fptasCore fptasCoreM`, with no arguments).

For every `Δ ≥ 3` there are constant data `K : κ Δ` and a polynomial `P` such that:
* the mirror `coreM Δ K` has the value of `core Δ K` on every input;
* `core Δ K` meets the accuracy clause of `Spec.FPTAS` on every admissible input;
* the mirror's charged time is at most `P(|inputEnc x|)` on every input.

The restriction `3 ≤ Δ` is necessary. The predicate is false for `Δ ≤ 1`
(`MilestoneA.false_of_le_one`) and trivial for `Δ = 2` (`MilestoneA.trivial_at_two`). Lean
referees accuracy and value. Honest charging of `coreM` is a review obligation, because the `Prop`
holds for brute force with an undercharging mirror (`MilestoneAHeadline.brute_force`). -/
def MilestoneAHeadline (κ : ℕ → Type) [∀ Δ, Countable (κ Δ)]
    (core : (Δ : ℕ) → κ Δ → FPTASInput → ℚ)
    (coreM : (Δ : ℕ) → κ Δ → FPTASInput → TimeM ℚ) : Prop :=
  ∀ Δ : ℕ, 3 ≤ Δ → MilestoneAConsts Δ (κ Δ) (core Δ) (coreM Δ)

/-- **The headline, fully unfolded.** This is the text to read when checking the top statement. -/
theorem MilestoneAHeadline.iff_expanded {κ : ℕ → Type} [∀ Δ, Countable (κ Δ)]
    {core : (Δ : ℕ) → κ Δ → FPTASInput → ℚ} {coreM : (Δ : ℕ) → κ Δ → FPTASInput → TimeM ℚ} :
    MilestoneAHeadline κ core coreM ↔
      ∀ Δ : ℕ, 3 ≤ Δ → ∃ (K : κ Δ) (P : Polynomial ℕ),
        (∀ x : FPTASInput, (coreM Δ K x).val = core Δ K x) ∧
        (∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
          |((core Δ K x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ)) ∧
        (∀ x : FPTASInput, (coreM Δ K x).time ≤ P.eval (inputEnc x).length) := by
  constructor
  · intro h Δ hΔ
    obtain ⟨K, P, hK⟩ := h Δ hΔ
    exact ⟨K, P, hK.val_eq, hK.accuracy, hK.time_le⟩
  · intro h Δ hΔ
    obtain ⟨K, P, h1, h2, h3⟩ := h Δ hΔ
    exact ⟨K, P, ⟨h1, h2, h3⟩⟩

/-! ## Polynomial helpers -/

namespace MilestoneA

/-- Evaluation of a polynomial with natural coefficients is monotone. -/
theorem polyNat_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- The convenience form `C·(X+2)^k`. -/
noncomputable def monoBound (C k : ℕ) : Polynomial ℕ :=
  Polynomial.C C * (Polynomial.X + 2) ^ k

@[simp] theorem monoBound_eval (C k L : ℕ) : (monoBound C k).eval L = C * (L + 2) ^ k := by
  simp [monoBound]

/-- `5(X+1)³`, which dominates the canonical input length as a function of `n + m`. -/
noncomputable def canonCube : Polynomial ℕ := Polynomial.C 5 * (Polynomial.X + 1) ^ 3

theorem canonCube_eval (k : ℕ) : canonCube.eval k = 5 * (k + 1) ^ 3 := by
  simp [canonCube]

theorem canonical_len_le_cube (n m : ℕ) :
    n + m + 2 + n ^ 2 * (2 * n + 3) ≤ 5 * (n + m + 1) ^ 3 := by
  have h1 : n ^ 2 * (2 * n + 3) ≤ (n + m) ^ 2 * (2 * (n + m) + 3) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right n m) 2) (by omega)
  have h2 : (n + m) ^ 2 * (2 * (n + m) + 3) + (n + m) + 2 ≤ 5 * (n + m + 1) ^ 3 := by
    set k := n + m
    ring_nf
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
  omega

/-- Input-reading budget: the encoding has at least three symbols per listed edge. -/
theorem inputEnc_length_ge_edges (x : FPTASInput) :
    x.n + x.m + 2 + 3 * x.edges.length ≤ (inputEnc x).length := by
  have hsum : 3 * x.edges.length ≤ (x.edges.map fun a : ℕ × ℕ =>
      1 + (encNat a.1).length + 1 + (encNat a.2).length + 1).sum := by
    have h := List.card_nsmul_le_sum (x.edges.map fun a : ℕ × ℕ =>
      1 + (encNat a.1).length + 1 + (encNat a.2).length + 1) 3 (by
      intro k hk
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk
      omega)
    simpa [mul_comm] using h
  simp only [inputEnc, encUnary, List.length_append, List.length_replicate,
    List.length_singleton, List.length_flatMap]
  omega

/-! ## Corollaries of the predicate -/

variable {Δ : ℕ} {alg : FPTASInput → ℚ} {algM : FPTASInput → TimeM ℚ} {P : Polynomial ℕ}

/-- The time bound on canonical inputs, through `inputEnc_length_le`. -/
theorem time_le_canonical (h : MilestoneA Δ alg algM P) (x : FPTASInput) (hx : x.Canonical) :
    (algM x).time ≤ P.eval (x.n + x.m + 2 + x.n ^ 2 * (2 * x.n + 3)) :=
  (h.time_le x).trans (polyNat_eval_mono P (inputEnc_length_le x hx))

/-- **The `P_Δ(n + m)` form** of `REUSE_AUDIT.md` §7, on canonical inputs. -/
theorem time_le_poly_nm (h : MilestoneA Δ alg algM P) (x : FPTASInput) (hx : x.Canonical) :
    (algM x).time ≤ (P.comp canonCube).eval (x.n + x.m) := by
  rw [Polynomial.eval_comp, canonCube_eval]
  exact (h.time_le_canonical x hx).trans (polyNat_eval_mono P (canonical_len_le_cube _ _))

/-- **The informal claim.** For every simple graph of maximum degree `≤ Δ` and every rational
`ε ∈ (0,1]`, the algorithm, run on the canonical input with `m = ⌈1/ε⌉`, has the following
properties:
* relative error at most `ε`;
* its mirror has the same value;
* its mirror's time is at most `P(n + ⌈1/ε⌉ + 2 + n²(2n+3))`, a polynomial in `n` and `1/ε`,
  since `⌈1/ε⌉ ≤ 1/ε + 1`. -/
theorem relative_error (h : MilestoneA Δ alg algM P) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, (Finset.univ.filter (G.Adj v)).card ≤ Δ) →
      ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((alg (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℚ) : ℝ) / Z G (lamc (Δ - 1)) Finset.univ - 1|
            ≤ (ε : ℝ) ∧
        (algM (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)).val = alg (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) ∧
        (algM (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)).time ≤
          P.eval (n + ⌈1 / ε⌉₊ + 2 + n ^ 2 * (2 * n + 3)) := by
  intro n G _ hdeg ε hε0 hε1
  obtain ⟨hm1, hmε, _⟩ := accuracy_conversion hε0 hε1
  obtain ⟨hcan, hgraph, hmx⟩ := FPTASInput.ofGraph_spec n G ⌈1 / ε⌉₊
  refine ⟨?_, h.val_eq _, ?_⟩
  · have hZeq : ∀ (H : SimpleGraph (Fin n)) (i : DecidableRel H.Adj), H = G →
        @Z (Fin n) H i (lamc (Δ - 1)) Finset.univ = Z G (lamc (Δ - 1)) Finset.univ := by
      intro H i hH; subst hH; congr
    have hdegeq : ∀ (H : SimpleGraph (Fin n)) (i : DecidableRel H.Adj), H = G → ∀ v,
        (@Finset.filter _ (H.Adj v) (i v) Finset.univ).card =
          (Finset.univ.filter (G.Adj v)).card := by
      intro H i hH v; subst hH; congr
    have hadm : (FPTASInput.ofGraph n G ⌈1 / ε⌉₊).Admissible Δ := fun v =>
      (hdegeq _ (FPTASInput.graphDecidable (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)) hgraph v).le.trans
        (hdeg v)
    have hg := h.accuracy _ hadm (by rw [hmx]; exact hm1)
    have hZ := hZeq _ (FPTASInput.graphDecidable (FPTASInput.ofGraph n G ⌈1 / ε⌉₊)) hgraph
    rw [hmx] at hg
    calc |((alg (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℚ) : ℝ) / Z G (lamc (Δ - 1)) Finset.univ - 1|
        = |((alg (FPTASInput.ofGraph n G ⌈1 / ε⌉₊) : ℚ) : ℝ) /
            Z (FPTASInput.ofGraph n G ⌈1 / ε⌉₊).graph (lamc (Δ - 1)) Finset.univ - 1| := by
          rw [← hZ]; rfl
      _ ≤ 1 / (⌈1 / ε⌉₊ : ℝ) := hg
      _ ≤ ε := hmε
  · have := h.time_le_canonical _ hcan
    simpa [hmx, FPTASInput.ofGraph] using this

/-! ## Transfer to `Spec.FPTAS` -/

/-- **Transfer, accuracy part.** Milestone A for `alg`, together with any polynomial-time TM2
machine for the same `alg`, gives `FPTAS Δ`. The TimeM clauses are not used. -/
theorem fptas_of_polyTime (h : MilestoneA Δ alg algM P)
    (hTM : Nonempty (TM2ComputableInPolyTime inputEnc outputEnc alg)) : FPTAS Δ :=
  ⟨alg, hTM, h.accuracy⟩

end MilestoneA

/-- **A TM2 simulation of a TimeM mirror** with polynomial overhead. It is a Mathlib machine that,
on `inputEnc x`, halts with `outputEnc (alg x)` within `overhead((algM x).time + |inputEnc x|)`
steps. It has meaning for the mirror only when it comes from a **generic** compiler for a class of
costed programs (`TM2Simulation.ofPolyTime`). -/
structure TM2Simulation (alg : FPTASInput → ℚ) (algM : FPTASInput → TimeM ℚ) extends
    TM2ComputableAux Computability.Γ' Computability.Γ' where
  /-- The polynomial simulation overhead. -/
  overhead : Polynomial ℕ
  /-- The machine outputs `alg x` within the overhead of the mirror's time. -/
  outputsFun : ∀ x : FPTASInput,
    TM2OutputsInTime tm (List.map inputAlphabet.invFun (inputEnc x))
      (Option.some (List.map outputAlphabet.invFun (outputEnc (alg x))))
      (overhead.eval ((algM x).time + (inputEnc x).length))

namespace TM2Simulation

variable {alg : FPTASInput → ℚ} {algM : FPTASInput → TimeM ℚ}

/-- A simulation together with a polynomial TimeM bound gives a polynomial-time machine. -/
noncomputable def toPolyTime (S : TM2Simulation alg algM) (P : Polynomial ℕ)
    (hP : ∀ x, (algM x).time ≤ P.eval (inputEnc x).length) :
    TM2ComputableInPolyTime inputEnc outputEnc alg where
  toTM2ComputableAux := S.toTM2ComputableAux
  time := S.overhead.comp (P + Polynomial.X)
  outputsFun x :=
    { toEvalsTo := (S.outputsFun x).toEvalsTo
      steps_le_m := by
        refine (S.outputsFun x).steps_le_m.trans ?_
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact MilestoneA.polyNat_eval_mono _ (Nat.add_le_add_right (hP x) _) }

/-- **Caveat.** Any polynomial-time machine for `alg` is a simulation of **every** mirror `algM`,
dishonest ones included. A simulation of one given mirror therefore carries no information about
that mirror's charges. -/
def ofPolyTime (algM : FPTASInput → TimeM ℚ) (h : TM2ComputableInPolyTime inputEnc outputEnc alg) :
    TM2Simulation alg algM where
  toTM2ComputableAux := h.toTM2ComputableAux
  overhead := h.time
  outputsFun x :=
    { toEvalsTo := (h.outputsFun x).toEvalsTo
      steps_le_m := (h.outputsFun x).steps_le_m.trans
        (MilestoneA.polyNat_eval_mono _ (Nat.le_add_left _ _)) }

end TM2Simulation

/-- **Transfer through a simulation.** Milestone A and a TM2 simulation of the mirror give
`FPTAS Δ`, with the polynomial `overhead ∘ (P + X)`. -/
theorem MilestoneA.fptas_of_simulation {Δ : ℕ} {alg : FPTASInput → ℚ}
    {algM : FPTASInput → TimeM ℚ} {P : Polynomial ℕ} (h : MilestoneA Δ alg algM P)
    (S : TM2Simulation alg algM) : FPTAS Δ :=
  h.fptas_of_polyTime ⟨S.toPolyTime P h.time_le⟩

/-- **Transfer for the headline shape with constants.** It needs a polynomial-time TM2 machine
for the core, at every constant `K` that witnesses Milestone A. For finite `K` such a machine can
hard-code `K`. -/
theorem MilestoneAConsts.fptas_of_polyTime {Δ : ℕ} {κ : Type} [Countable κ]
    {core : κ → FPTASInput → ℚ} {coreM : κ → FPTASInput → TimeM ℚ}
    (h : MilestoneAConsts Δ κ core coreM)
    (hTM : ∀ (K : κ) (P : Polynomial ℕ), MilestoneA Δ (core K) (coreM K) P →
      Nonempty (TM2ComputableInPolyTime inputEnc outputEnc (core K))) : FPTAS Δ := by
  obtain ⟨K, P, hK⟩ := h
  exact hK.fptas_of_polyTime (hTM K P hK)

/-! ## Non-vacuity and vacuity -/

namespace MilestoneA

/-- The input with no vertex. -/
abbrev emptyInput (m : ℕ) : FPTASInput := ⟨0, [], m⟩

/-- The input with one vertex and no edge. -/
abbrev vertexInput (m : ℕ) : FPTASInput := ⟨1, [], m⟩

theorem Z_emptyInput (m : ℕ) (lam : ℝ) : Z (emptyInput m).graph lam Finset.univ = 1 := by
  have : (Finset.univ : Finset (Fin (emptyInput m).n)) = ∅ := Finset.univ_eq_empty
  rw [this, Z_empty]

theorem Z_vertexInput (m : ℕ) (lam : ℝ) : Z (vertexInput m).graph lam Finset.univ = 1 + lam := by
  have hv : (0 : Fin (vertexInput m).n) ∈ (Finset.univ : Finset (Fin (vertexInput m).n)) :=
    Finset.mem_univ _
  rw [Z_delete lam hv]
  have h1 : (Finset.univ : Finset (Fin (vertexInput m).n)).erase 0 = ∅ := by
    ext i; simp [Fin.fin_one_eq_zero i]
  have h2 : delN (vertexInput m).graph (Finset.univ : Finset (Fin (vertexInput m).n)) 0 = ∅ := by
    unfold delN; rw [h1]; simp
  simp only [h1, h2, Z_empty, mul_one]

theorem emptyInput_admissible (m Δ : ℕ) : (emptyInput m).Admissible Δ := fun v => Fin.elim0 v

theorem vertexInput_admissible (m Δ : ℕ) (hΔ : 1 ≤ Δ) : (vertexInput m).Admissible Δ := fun _ =>
  (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; exact hΔ)

/-- **Non-vacuity of the accuracy clause.** For `Δ ≥ 3` no constant output satisfies it: the empty
graph has `Z = 1` and one isolated vertex has `Z = 1 + λ_c` with `λ_c > 0`. -/
theorem not_accuracy_const {Δ : ℕ} (hΔ : 3 ≤ Δ) (c : ℚ) :
    ¬ ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |((c : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  intro h
  set lam := lamc (Δ - 1) with hlam
  have hl : 0 < lam := lamc_pos (by omega)
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 + lam) / lam)
  have hgt1 : (1 : ℝ) < (2 + lam) / lam := by rw [lt_div_iff₀ hl]; linarith
  have hmR : (1 : ℝ) < m := hgt1.trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmR.le
  have hmpos : (0 : ℝ) < m := by linarith
  have e0 := h (emptyInput m) (emptyInput_admissible m Δ) hm1
  have e1 := h (vertexInput m) (vertexInput_admissible m Δ (by omega)) hm1
  rw [Z_emptyInput, div_one] at e0
  rw [Z_vertexInput] at e1
  have hm' : ((emptyInput m).m : ℝ) = m := rfl
  have hm'' : ((vertexInput m).m : ℝ) = m := rfl
  rw [hm'] at e0
  rw [hm''] at e1
  have hlm : 2 + lam < lam * m := by rwa [div_lt_iff₀ hl, mul_comm] at hm
  have hc0 : (c : ℝ) ≤ 1 + 1 / (m : ℝ) := by linarith [(abs_le.1 e0).2]
  have h1pos : (0 : ℝ) < 1 + lam := by linarith
  have hc1 : 1 - 1 / (m : ℝ) ≤ (c : ℝ) / (1 + lam) := by linarith [(abs_le.1 e1).1]
  rw [le_div_iff₀ h1pos] at hc1
  have key : (1 - 1 / (m : ℝ)) * (1 + lam) ≤ 1 + 1 / (m : ℝ) := hc1.trans hc0
  have key2 : (m - 1) * (1 + lam) ≤ m + 1 := by
    have := mul_le_mul_of_nonneg_left key hmpos.le
    field_simp at this
    nlinarith
  nlinarith

/-- **The accuracy clause alone is satisfiable classically**, by density of `ℚ`: some function,
chosen noncomputably, satisfies it. It is also satisfiable **computably**, by exact brute force
(`zBrute_accuracy`). So computability of `alg` (G1) is necessary for the word "algorithm", but it
is no barrier to a trivial solution. The content of Milestone A lies in the time clause, for a
mirror whose text is honestly charged (review C0–C10). -/
theorem accuracy_classically_satisfiable {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ alg : FPTASInput → ℚ, ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |((alg x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  have hl : 0 ≤ lamc (Δ - 1) := (lamc_pos (by omega)).le
  have key : ∀ x : FPTASInput, ∃ q : ℚ, 1 ≤ x.m →
      |((q : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
    intro x
    set Zx := Z x.graph (lamc (Δ - 1)) Finset.univ with hZx
    have hZ : 0 < Zx := Z_pos hl _
    have hδ : 0 < Zx / ((x.m : ℝ) + 1) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Zx - Zx / ((x.m : ℝ) + 1) <
      Zx + Zx / ((x.m : ℝ) + 1) by linarith)
    refine ⟨q, fun hm => ?_⟩
    have hm' : (1 : ℝ) ≤ x.m := by exact_mod_cast hm
    have habs : |(q : ℝ) - Zx| ≤ Zx / ((x.m : ℝ) + 1) := by
      rw [abs_le]; constructor <;> linarith
    rw [div_sub_one hZ.ne', abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    calc |(q : ℝ) - Zx| ≤ Zx / ((x.m : ℝ) + 1) := habs
      _ ≤ Zx / (x.m : ℝ) := div_le_div_of_nonneg_left hZ.le (by linarith) (by linarith)
      _ = 1 / (x.m : ℝ) * Zx := by ring
  choose alg halg using key
  exact ⟨alg, fun x _ hm => halg x hm⟩

/-- **The closed existential form is vacuous**: it is a theorem. So "Milestone A holds" must name
fixed, reviewed definitions. The witness is a classical `alg` with the zero-cost mirror
`fun x => charge (alg x) 0` (`givenMirror_vacuous`) and `P = 0`. For the headline shape with a
computable core, see `MilestoneAHeadline.brute_force`. -/
theorem closed_exists_vacuous {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (alg : FPTASInput → ℚ) (algM : FPTASInput → TimeM ℚ) (P : Polynomial ℕ),
      MilestoneA Δ alg algM P := by
  obtain ⟨alg, halg⟩ := accuracy_classically_satisfiable hΔ
  exact ⟨alg, fun x => TimeM.charge (alg x) 0, 0,
    ⟨fun _ => rfl, halg, fun _ => Nat.zero_le _⟩⟩

/-! ## The range of `Δ`: false for `Δ ≤ 1`, trivial for `Δ = 2` -/

/-- At activity `0` the partition function is `1`. -/
theorem Z_zero_activity {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Z G 0 S = 1 := by
  unfold Z
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro b _ hb
    rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hb))]
  · intro h
    exfalso; apply h
    unfold indepSets
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    intro a ha; simp at ha

/-- **`Δ ≤ 1`: the accuracy clause is unsatisfiable.** Here `lamc 0 = −1`, one isolated vertex has
`Z = 0`, and `|q/0 − 1| = 1 > 1/2`. -/
theorem not_accuracy_le_one {Δ : ℕ} (hΔ : Δ ≤ 1) (alg : FPTASInput → ℚ) :
    ¬ ∀ x : FPTASInput, x.Admissible Δ → 1 ≤ x.m →
      |((alg x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  intro h
  have hl : lamc (Δ - 1) = -1 := by
    have : Δ - 1 = 0 := by omega
    rw [this]; simp [lamc]
  have hadm : (vertexInput 2).Admissible Δ := by
    intro v
    have : (Finset.univ.filter ((vertexInput 2).graph.Adj v)) = ∅ := by
      ext w
      simp [FPTASInput.graph_adj]
    rw [this]; simp
  have e := h (vertexInput 2) hadm (by decide)
  rw [Z_vertexInput, hl] at e
  norm_num at e

/-- For `Δ ≤ 1`, `MilestoneA Δ` is false for every algorithm, mirror and polynomial. -/
theorem false_of_le_one {Δ : ℕ} (hΔ : Δ ≤ 1) (alg : FPTASInput → ℚ)
    (algM : FPTASInput → TimeM ℚ) (P : Polynomial ℕ) : ¬ MilestoneA Δ alg algM P :=
  fun h => not_accuracy_le_one hΔ alg h.accuracy

/-- **`Δ = 2`: the predicate is trivial.** Here `lamc 1 = 0` by Lean's `x/0 = 0`, so `Z = 1`, and
the honest constant mirror `pure 1` (time `0`) satisfies Milestone A. -/
theorem trivial_at_two : MilestoneA 2 (fun _ => 1) (fun _ => pure 1) 0 := by
  refine ⟨fun _ => rfl, fun x _ hm => ?_, fun _ => by simp⟩
  have hl : lamc (2 - 1) = 0 := by simp [lamc]
  rw [hl, Z_zero_activity]
  simp only [Rat.cast_one, div_one, sub_self, abs_zero]
  positivity

/-! ## Exact brute force: computable, exponential, and accurate -/

/-- **Exact brute force** (a counterexample only): the exact `Z` as a rational, by summing over
every independent set. It is an ordinary computable definition with exponential running time. -/
def zBrute (Δ : ℕ) (x : FPTASInput) : ℚ :=
  ∑ I ∈ indepSets x.graph Finset.univ, lamcQ (Δ - 1) ^ I.card

theorem zBrute_cast (Δ : ℕ) (x : FPTASInput) :
    ((zBrute Δ x : ℚ) : ℝ) = Z x.graph (lamc (Δ - 1)) Finset.univ := by
  simp [zBrute, Z, lamcQ_cast]

/-- Brute force meets the accuracy clause exactly, for `Δ ≥ 3`. -/
theorem zBrute_accuracy {Δ : ℕ} (hΔ : 3 ≤ Δ) (x : FPTASInput) (_ : x.Admissible Δ)
    (hm : 1 ≤ x.m) :
    |((zBrute Δ x : ℚ) : ℝ) / Z x.graph (lamc (Δ - 1)) Finset.univ - 1| ≤ 1 / (x.m : ℝ) := by
  have hZ : 0 < Z x.graph (lamc (Δ - 1)) Finset.univ := Z_pos (lamc_pos (by omega)).le _
  rw [zBrute_cast, div_self hZ.ne', sub_self, abs_zero]
  positivity

end MilestoneA

/-! ## The headline: vacuity exhibit and transfer to `UltimateTarget` -/

namespace MilestoneAHeadline

/-- **The headline `Prop` holds for exact brute force with an undercharging mirror**, with
`κ = Unit` (countable), a computable core and a computable mirror. So the `Prop` alone certifies
no running time. "Milestone A holds" is a claim about the named definitions `κA`, `fptasCore`,
`fptasCoreM`, and the time half rests on the review C0–C10 of the mirror's text. Further exhibits,
each built from one whitelisted primitive (`getL`, `readF`, `<$>`, `mapL`, `for`), are in
`MilestoneAVacCost.lean`. -/
theorem brute_force :
    MilestoneAHeadline (fun _ => Unit) (fun Δ _ => MilestoneA.zBrute Δ)
      (fun Δ _ x => TimeM.charge (MilestoneA.zBrute Δ x) 0) :=
  fun _ hΔ => ⟨(), 0, ⟨fun _ => rfl, fun x hx hm => MilestoneA.zBrute_accuracy hΔ x hx hm,
    fun _ => Nat.zero_le _⟩⟩

/-- **Transfer to Milestone B.** The headline, together with a polynomial-time TM2 machine for each
witnessing core, gives `UltimateTarget`. The accuracy clause is reused unchanged. -/
theorem ultimateTarget_of_polyTime {κ : ℕ → Type} [∀ Δ, Countable (κ Δ)]
    {core : (Δ : ℕ) → κ Δ → FPTASInput → ℚ} {coreM : (Δ : ℕ) → κ Δ → FPTASInput → TimeM ℚ}
    (h : MilestoneAHeadline κ core coreM)
    (hTM : ∀ Δ, 3 ≤ Δ → ∀ (K : κ Δ) (P : Polynomial ℕ), MilestoneA Δ (core Δ K) (coreM Δ K) P →
      Nonempty (TM2ComputableInPolyTime inputEnc outputEnc (core Δ K))) : UltimateTarget :=
  fun Δ hΔ => (h Δ hΔ).fptas_of_polyTime (hTM Δ hΔ)

end MilestoneAHeadline

end CritFPTAS
