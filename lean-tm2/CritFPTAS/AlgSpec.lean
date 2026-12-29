import CritFPTAS.AlgRep

/-!
# Milestone A, layer 2: procedure specifications (Props about given functions)

Design: `formalization/reports/ALG-DESIGN.md` §2; audit `GAPS.md` P16.  Representations:
`CritFPTAS.AlgRep`.  Revised after the non-vacuity review of 2026-12-22.

Every procedure below is a **universally quantified function** on finite rational data (and the
directed problem it runs on); its specification is a `Prop`.  The specifications are the open
obligations of the integration / oracle layer, used as **explicit hypotheses** (never as sorried
theorems).  P16 rules: (1) the constant `C` is quantified before every input; (2) procedures are
functions, never `∃ comp : TimeM`; (3) outputs lie in an explicit restricted class (`MixRep`/`ObjRep`
with a size bound); (4) the linear oracle's optimum is defined (`ObjRep.optAt := sSup`).

The table shape — view radius `ρ` of the representations, outcome alphabet `Fin (k+1)`, view
radius `ρo` of the objectives — is fixed before `C` (constants of the algorithm), so ALG-DESIGN's
`T` in `(n + ⌈1/η⌉ + T)^C` is absorbed into `C`; `n = Fintype.card V`.

## The specifications

* `CompressSpec hd compress` (I18, integration §5): for every admissible gauge-`≤ 1` input `m` and
  rational `η > 0`, `compress V P m η` is admissible of gauge `≤ 1`, of size `≤ (n + ⌈1/η⌉ + 2)^C`
  — **independent of `m.size`** — and within `η` of `m` in the live second norm `Σ_{t<N} ‖·‖²_{μ_t}`.
* `LinOracleSpec linOracle` (§4, §4.1): for every rational objective `o : ObjRep d ρo`,
  `linOracle V P o η₀` is an admissible gauge-`≤ 1` `MixRep d ρ k` whose objective is within `η₀` of
  `ObjRep.optAt P ρ o := sSup` of the objective over the **real radius-`ρ` gauge ball**
  `InGaugeAt P ρ 1`, with size `≤ (n + size o + ⌈1/η₀⌉ + 2)^C`.
* `ContactIntSpec hd tab contactInt` (§4): for every admissible rational state `x` and `η > 0`, the
  two output objectives are within `η` of the two components of the negated (A5) functional at
  `evalPair P x`, **uniformly over every radius-`ρ` contact reading** (real data, any test space),
  with size `≤ (n + size x + ⌈1/η⌉ + 2)^C`.

## What changed after the review, and why

* **Radius of the optimum (main finding).**  The previous `LinOracleSpec` took `opt` over the
  all-radius ball `InGauge P 1`; the review proved it unsatisfiable for every `(ρ, k)` (ported as
  `CritFPTAS.AlgVac.not_linOracleSpecAll`: a radius-`(ρ+1)` reading beats all radius-`ρ` readings by
  a constant on a path problem whose first two moves have equal radius-`ρ` views;
  `AlgVac.optAt_lt_optAll`).  The optimum is now taken
  over the radius-`ρ` ball, which is exactly the class the outputs live in (up to rational data:
  AlgRep (a)/(b)).  `ContactIntSpec` is correspondingly required only on radius-`ρ` readings; on
  readings of larger radius it would ask the radius-`ρo` objective to separate histories that a
  radius-`ρ` learner never needs to separate.  The learner itself now runs on the radius-`ρ` ball
  (`CritFPTAS.AlgLearner`, `CritFPTAS.AlgRun`).
* **Degenerate alphabet.**  Outcomes range over `Fin (k+1)`, never empty (AlgRep).
* **Cost.**  No cost clause appears here: over a *given* (universally quantified) TimeM mirror a
  cost clause is met by `charge _ 0` and has no content (`CritFPTAS.givenMirror_vacuous`, file AlgScalar).
  These three specs carry **mathematical** content (each is an approximation theorem with explicit
  size bounds, `C` before inputs, refuted for the trivial procedures below); a noncomputable
  procedure may satisfy them.  Computational content is stated for deep-embedded programs
  (`CritFPTAS.ScalarIntTMSpec`, file AlgScalar: an `SProg` with finite control).

## Non-vacuity (proved)

* `not_compressSpec_id`: the identity violates the size bound (inputs of size `> 4^C`);
  `not_compressSpec_zero`: the zero procedure violates the error bound (on `δ_∅`).
* `not_linOracleSpec_zero`: the zero procedure is not within `1/2` of the optimum of the root
  objective (`δ_∅` is a radius-`ρ` reading, so the optimum is `≥ 1`).  The exact real optimizer is
  excluded by type (the output must be a rational `MixRep`).
* `not_contactIntSpec_zero`: the zero objective is not within `1/2` of (A5): moving the state by
  `(0, δ_∅)` moves the (A5) value at the radius-`ρ` reading `δ_∅` by `2·loss(0, δ_∅) ≥ 2`
  (`loss_zero_rootInd_ge`).

Satisfiability of the three specs is the open mathematics (compression §5; SDP + ellipsoid +
layer-free extraction §4.1; contact integration §4) and is **not** proved.
-/

namespace CritFPTAS

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## A one-vertex directed problem (for the refutations) -/

/-- The directed problem on one vertex with no edges: the root is live, every move fails. -/
def trivProblem (d : ℕ) : DirectedProblem Unit d where
  G := ⊥
  decAdj := fun _ _ => isFalse (by simp)
  S := {()}
  root := ()
  root_mem := Finset.mem_singleton_self _
  slots := fun _ _ _ => none
  slot_adj := by intro v p j u h; cases h
  slot_inj := by intro v p j k u h; cases h
  slot_cover := by intro v p u _ hadj; simp at hadj

/-- The live norm at level `0` is the square of the root value. -/
theorem levelNormSq_zero_eq {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (f : Fn d) :
    (P.toTree hd).levelNormSq f 0 = f 0 (hroot d) ^ 2 := by
  classical
  unfold DeletionTree.levelNormSq
  rw [Fintype.sum_unique, word_zero_eq default,
    if_pos (show (P.toTree hd).live (hroot d) from P.live_root)]
  simp [mass]

/-- The number of live levels is positive (the root is live). -/
theorem card_S_pos {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    0 < P.S.card :=
  Finset.card_pos.2 ⟨_, P.root_mem⟩

/-- The live second norm summed over levels dominates the root value squared. -/
theorem sq_root_le_sum_levelNormSq {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (f : Fn d) :
    f 0 (hroot d) ^ 2 ≤ ∑ t ∈ Finset.range P.S.card, (P.toTree hd).levelNormSq f t := by
  rw [← levelNormSq_zero_eq hd P f]
  exact Finset.single_le_sum (f := fun t => (P.toTree hd).levelNormSq f t)
    (fun t _ => (P.toTree hd).levelNormSq_nonneg f t) (Finset.mem_range.2 (card_S_pos P))

/-! ## Rational objectives (matrix-product weights on histories) -/

/-- **A rational objective** of view radius `ρo`: view-indexed rational cores `C`, rational
endpoints `f, e`.  Its weight on a history `w` is `e · C(view, ℓ_t) ⋯ C(view, ℓ_1) f` along the live
run of `w` (`0` past a dead prefix). -/
structure ObjRep (d ρo : ℕ) where
  /-- width -/
  r : ℕ
  /-- the cores -/
  C : BallView d ρo → Letter d → Matrix (Fin r) (Fin r) ℚ
  /-- initial vector -/
  f : Fin r → ℚ
  /-- final vector -/
  e : Fin r → ℚ

namespace ObjRep

variable {V : Type*} [DecidableEq V] {d ρo : ℕ}

/-- The aggregate vector of the objective along a history. -/
def vec (P : DirectedProblem V d) (o : ObjRep d ρo) : (t : ℕ) → Word d t → Fin o.r → ℚ
  | 0, _ => o.f
  | t + 1, w =>
    match P.run (Fin.tail w) with
    | some st => o.C (P.ballView ρo st) (w 0) *ᵥ vec P o t (Fin.tail w)
    | none => 0

/-- The rational weight of a history. -/
def wt (P : DirectedProblem V d) (o : ObjRep d ρo) (t : ℕ) (w : Word d t) : ℚ :=
  o.e ⬝ᵥ o.vec P t w

/-- **The value of the objective** on a function: `Σ_{t<N} Σ_w wt(t,w) g(t,w)`. -/
noncomputable def val (P : DirectedProblem V d) (o : ObjRep d ρo) (g : Fn d) : ℝ :=
  ∑ t ∈ Finset.range P.S.card, ∑ w : Word d t, (o.wt P t w : ℝ) * g t w

/-- The value as a linear functional. -/
noncomputable def valL (P : DirectedProblem V d) (o : ObjRep d ρo) : Fn d →ₗ[ℝ] ℝ where
  toFun := o.val P
  map_add' g h := by
    simp only [val, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => by ring

@[simp] theorem valL_apply (P : DirectedProblem V d) (o : ObjRep d ρo) (g : Fn d) :
    o.valL P g = o.val P g := rfl

/-- **The defined optimum** (rule R4) over the radius-`ρ` unit gauge ball: the supremum of the
objective over `InGaugeAt P ρ 1` (real coefficients, real readings of radius `ρ`). -/
noncomputable def optAt (P : DirectedProblem V d) (ρ : ℕ) (o : ObjRep d ρo) : ℝ :=
  sSup (o.val P '' {g | InGaugeAt P ρ 1 g})

/-- Size: width plus the bit lengths of all cores and endpoints. -/
def size (o : ObjRep d ρo) : ℕ :=
  o.r + ∑ view, ∑ ℓ, ∑ i, ∑ j, sizeQ (o.C view ℓ i j) + ∑ i, (sizeQ (o.f i) + sizeQ (o.e i))

/-- The objective is bounded on the radius-`ρ` unit gauge ball. -/
theorem bddAbove_val (P : DirectedProblem V d) (ρ : ℕ) (o : ObjRep d ρo) :
    BddAbove (o.val P '' {g | InGaugeAt P ρ 1 g}) := by
  refine ⟨∑ t ∈ Finset.range P.S.card, ∑ w : Word d t, |(o.wt P t w : ℝ)|, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun w _ => ?_
  calc (o.wt P t w : ℝ) * g t w ≤ |(o.wt P t w : ℝ) * g t w| := le_abs_self _
    _ = |(o.wt P t w : ℝ)| * |g t w| := abs_mul _ _
    _ ≤ |(o.wt P t w : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left ((InGaugeAt.inGauge hg).abs_le t w) (abs_nonneg _)
    _ = |(o.wt P t w : ℝ)| := mul_one _

theorem val_le_optAt (P : DirectedProblem V d) {ρ : ℕ} (o : ObjRep d ρo) {g : Fn d}
    (hg : InGaugeAt P ρ 1 g) : o.val P g ≤ o.optAt P ρ :=
  le_csSup (o.bddAbove_val P ρ) ⟨g, hg, rfl⟩

/-- The empty objective (value `0`). -/
def zero : ObjRep d ρo := ⟨0, fun _ _ => 0, Fin.elim0, Fin.elim0⟩

theorem val_zero (P : DirectedProblem V d) (g : Fn d) : (zero : ObjRep d ρo).val P g = 0 := by
  unfold val
  refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun w _ => ?_
  have : (zero : ObjRep d ρo).wt P t w = 0 := by
    have : IsEmpty (Fin (zero : ObjRep d ρo).r) := Fin.isEmpty'
    simp [wt, dotProduct]
  rw [this]; simp

/-- The root objective: width `1`, zero cores, `f = e = 1`; its value is the root value. -/
def rootObj : ObjRep d ρo := ⟨1, fun _ _ => 0, fun _ => 1, fun _ => 1⟩

theorem val_rootObj (P : DirectedProblem V d) (g : Fn d) :
    (rootObj : ObjRep d ρo).val P g = g 0 (hroot d) := by
  unfold val
  rw [Finset.sum_eq_single 0]
  · rw [Fintype.sum_unique, word_zero_eq default]
    have : (rootObj : ObjRep d ρo).wt P 0 (hroot d) = 1 := by
      show ∑ _i : Fin 1, (1 : ℚ) * 1 = 1
      simp
    rw [this]; simp
  · intro t _ ht
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    refine Finset.sum_eq_zero fun w _ => ?_
    have : (rootObj : ObjRep d ρo).wt P (t + 1) w = 0 := by
      unfold wt vec
      split
      · have hC0 : ∀ v ℓ, (rootObj : ObjRep d ρo).C v ℓ = 0 := fun _ _ => rfl
        rw [hC0, Matrix.zero_mulVec]; exact dotProduct_zero _
      · exact dotProduct_zero _
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_range.2 (card_S_pos P)) h

end ObjRep

/-! ## The (A5) objective, componentwise -/

section A5

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The negated (A5) objective at state `x`, first component:
`g ↦ -2⟨𝓡(pin x), 𝓡(free (g, 0))⟩` (to be **maximized**). -/
noncomputable def a5Fst (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d)
    (g : Fn d) : ℝ :=
  -(2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin (g, 0)))

/-- The negated (A5) objective at state `x`, second component. -/
noncomputable def a5Snd (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d)
    (g : Fn d) : ℝ :=
  -(2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin (0, g)))

end A5

/-! ## Procedure types -/

/-- A compression procedure: problem, input representation, rational accuracy ↦ representation. -/
abbrev CompressProc (d ρ k : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → MixRep d ρ k → ℚ →
    MixRep d ρ k

/-- A linear-oracle procedure: problem, rational objective (radius `ρo`), rational accuracy ↦
representation (radius `ρ`). -/
abbrev LinOracleProc (d ρ k ρo : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → ObjRep d ρo → ℚ →
    MixRep d ρ k

/-- A contact-integration procedure: problem, rational state, rational accuracy ↦ the two
objective components. -/
abbrev ContactIntProc (d ρ k ρo : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → RepPair d ρ k → ℚ →
    ObjRep d ρo × ObjRep d ρo

/-! ## The specifications -/

section Specs

variable {d ρ k ρo : ℕ}

/-- **INTEG-COMPRESS (I18, integration §5).**  One constant `C` (before every input) such that on
every problem, every admissible gauge-`≤ 1` input `m` and rational `η > 0`, the output is admissible
of gauge `≤ 1`, has size `≤ (n + ⌈1/η⌉ + 2)^C` **independent of `m`**, and is within `η` of `m` in
the live second norm. -/
def CompressSpec (hd : 2 ≤ d) (compress : CompressProc d ρ k) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (m : MixRep d ρ k)
    (η : ℚ), 0 < η → m.Admissible → m.gauge ≤ 1 →
      (compress V P m η).Admissible ∧ (compress V P m η).gauge ≤ 1 ∧
      (compress V P m η).size ≤ (Fintype.card V + ⌈η⁻¹⌉₊ + 2) ^ C ∧
      ∑ t ∈ Finset.range P.S.card,
        (P.toTree hd).levelNormSq (m.eval P - (compress V P m η).eval P) t ≤ (η : ℝ) ^ 2

/-- **LIN-ORACLE (§4, §4.1).**  One constant `C` such that for every problem, rational objective
`o` and `η₀ > 0`, the output is an admissible gauge-`≤ 1` rational representation of radius `ρ`
whose objective is within `η₀` of the **defined** optimum `o.optAt P ρ = sSup` over the real
radius-`ρ` gauge ball, of size `≤ (n + size o + ⌈1/η₀⌉ + 2)^C`. -/
def LinOracleSpec (linOracle : LinOracleProc d ρ k ρo) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (o : ObjRep d ρo)
    (η₀ : ℚ), 0 < η₀ →
      (linOracle V P o η₀).Admissible ∧ (linOracle V P o η₀).gauge ≤ 1 ∧
      o.optAt P ρ - η₀ ≤ o.val P ((linOracle V P o η₀).eval P) ∧
      (linOracle V P o η₀).size ≤ (Fintype.card V + o.size + ⌈η₀⁻¹⌉₊ + 2) ^ C

/-- **INTEG-CONTACT (§4).**  One constant `C` such that for every problem, every admissible
rational state `x` and `η > 0`, the two output objectives approximate the two components of the
negated (A5) functional at `evalPair P x` to `η`, **uniformly over all radius-`ρ` contact readings**
(real data, any test space), with size `≤ (n + size x + ⌈1/η⌉ + 2)^C`.  The step factor is the
table factor of `tab` (the HYP-M table). -/
def ContactIntSpec (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    (contactInt : ContactIntProc d ρ k ρo) : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (x : RepPair d ρ k)
    (η : ℚ), 0 < η → x.1.Admissible → x.2.Admissible →
      (∀ g : Fn d, IsContactReadingAt P ρ g →
        |(contactInt V P x η).1.val P g - a5Fst hd P (P.tableFactor tab) (evalPair P x) g| ≤ η ∧
        |(contactInt V P x η).2.val P g - a5Snd hd P (P.tableFactor tab) (evalPair P x) g| ≤ η) ∧
      (contactInt V P x η).1.size + (contactInt V P x η).2.size ≤
        (Fintype.card V + x.1.size + x.2.size + ⌈η⁻¹⌉₊ + 2) ^ C

end Specs

/-! ## Non-vacuity: trivial procedures fail -/

section NonVacuity

variable {d ρ k ρo : ℕ}

/-- A representation with `L` zero-coefficient terms (admissible, gauge `0`, size `≥ L`). -/
def MixRep.padded (L : ℕ) : MixRep d ρ k := ⟨L, fun _ => 0, fun _ => CPRep.triv⟩

theorem MixRep.padded_admissible (L : ℕ) : (MixRep.padded L : MixRep d ρ k).Admissible :=
  fun _ => CPRep.triv_admissible

theorem MixRep.padded_gauge (L : ℕ) : (MixRep.padded L : MixRep d ρ k).gauge = 0 := by
  simp [MixRep.gauge, MixRep.padded]

/-- **The identity is not a compression**: it violates the size bound, which is independent of
the input. -/
theorem not_compressSpec_id (hd : 2 ≤ d) :
    ¬ CompressSpec (ρ := ρ) (k := k) hd (fun _ _ _ _ m _ => m) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, hsize, -⟩ := hC Unit (trivProblem d) (MixRep.padded (4 ^ C + 1)) 1 one_pos
    (MixRep.padded_admissible _) (by rw [MixRep.padded_gauge]; norm_num)
  have h1 : (MixRep.padded (4 ^ C + 1) : MixRep d ρ k).len ≤
      (MixRep.padded (4 ^ C + 1) : MixRep d ρ k).size := MixRep.len_le_size _
  simp only [inv_one, Nat.ceil_one, Fintype.card_unit, Nat.reduceAdd] at hsize
  have h3 : (MixRep.padded (4 ^ C + 1) : MixRep d ρ k).len = 4 ^ C + 1 := rfl
  omega

/-- **The zero procedure is not a compression**: it violates the error bound on `δ_∅`. -/
theorem not_compressSpec_zero (hd : 2 ≤ d) :
    ¬ CompressSpec (ρ := ρ) (k := k) hd (fun _ _ _ _ _ _ => MixRep.zero) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, -, herr⟩ := hC Unit (trivProblem d) (MixRep.single 1 CPRep.rootRep) (1 / 2)
    (by norm_num) (fun _ => CPRep.rootRep_admissible) (by rw [MixRep.gauge_single]; norm_num)
  have hR0 := sq_root_le_sum_levelNormSq hd (trivProblem d)
    ((MixRep.single 1 CPRep.rootRep : MixRep d ρ k).eval (trivProblem d) -
      (MixRep.zero : MixRep d ρ k).eval (trivProblem d))
  rw [MixRep.eval_zero, sub_zero, MixRep.eval_single, CPRep.eval_rootRep] at hR0
  simp only [] at herr
  rw [MixRep.eval_zero, sub_zero, MixRep.eval_single, CPRep.eval_rootRep] at herr
  have hv : ((((1 : ℚ) : ℝ) • rootInd d) 0 (hroot d)) = 1 := by simp [rootInd]
  rw [hv] at hR0
  have : (((1 / 2 : ℚ)) : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [this] at herr
  have := hR0.trans herr
  norm_num at this

/-- **The zero procedure is not a linear oracle**: on the root objective, whose optimum over the
radius-`ρ` ball is `≥ 1` (attained by the radius-`ρ` reading `δ_∅`), it returns objective `0`. -/
theorem not_linOracleSpec_zero :
    ¬ LinOracleSpec (d := d) (ρ := ρ) (k := k) (ρo := ρo) (fun _ _ _ _ _ _ => MixRep.zero) := by
  rintro ⟨C, hC⟩
  obtain ⟨-, -, hopt, -⟩ := hC Unit (trivProblem d) ObjRep.rootObj (1 / 2) (by norm_num)
  have h1 : (1 : ℝ) ≤ (ObjRep.rootObj : ObjRep d ρo).optAt (trivProblem d) ρ := by
    have := ObjRep.val_le_optAt (trivProblem d) (ObjRep.rootObj : ObjRep d ρo)
      (isContactReadingAt_rootInd (trivProblem d) ρ).inGaugeAt_one
    rwa [ObjRep.val_rootObj, show rootInd d 0 (hroot d) = 1 by simp [rootInd]] at this
  rw [MixRep.eval_zero, ObjRep.val_rootObj] at hopt
  simp only [Pi.zero_apply] at hopt
  have : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [this] at hopt
  linarith

end NonVacuity

/-! ## `loss(0, δ_∅) ≥ 1` on every problem (for the contact refutation) -/

section LossRoot

variable {V : Type*} [DecidableEq V] {d : ℕ}

theorem Xs_rootInd_nonneg (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d)
    (π : Equiv.Perm (Fin d)) : ∀ i : ℕ, 0 ≤ (P.toTree hd).Xs b (rootInd d) (hroot d) π i
  | 0 => by
    simp only [DeletionTree.Xs, rootInd]
    exact div_nonneg zero_le_one (qd_pos hd).le
  | i + 1 => by
    have ih := Xs_rootInd_nonneg hd P b π i
    have hq := qd_pos hd
    simp only [DeletionTree.Xs]
    split_ifs
    · simp [rootInd]
    · exact div_nonneg ih hq.le
    · exact ih

/-- **`loss(0, δ_∅) ≥ 1`**: at the (live) root the last residual is `0 − 1 − X_d/d ≤ −1` for every
order, and the root carries mass `1`. -/
theorem loss_zero_rootInd_ge (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) :
    1 ≤ (P.toTree hd).loss b 0 (rootInd d) := by
  classical
  set T := P.toTree hd
  have hres : ∀ π : Equiv.Perm (Fin d), 1 ≤ (T.res b 0 (rootInd d) (hroot d) π (Fin.last d)) ^ 2 := by
    intro π
    have hX := Xs_rootInd_nonneg hd P b π d
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hr : T.res b 0 (rootInd d) (hroot d) π (Fin.last d) =
        0 - 1 - T.Xs b (rootInd d) (hroot d) π d / d := by
      simp [DeletionTree.res, rootInd, T]
    rw [hr]
    have : 0 ≤ T.Xs b (rootInd d) (hroot d) π d / d := div_nonneg hX hd0.le
    nlinarith
  have hterm : ∀ t ∈ Finset.range P.S.card, 0 ≤ ∑ w : Word d t,
      (if T.live w then mass d t * (((d.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), (T.res b 0 (rootInd d) w π k) ^ 2) else 0) := by
    intro t _
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact mul_nonneg (DeletionTree.mass_nonneg' t) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact le_rfl
  have h0 := Finset.single_le_sum hterm (Finset.mem_range.2 (card_S_pos P))
  refine le_trans ?_ h0
  rw [Fintype.sum_unique, word_zero_eq default,
    if_pos (show T.live (hroot d) from P.live_root)]
  simp only [mass, pow_zero, one_mul]
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hsum : ((d.factorial : ℕ) : ℝ) ≤ ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1),
      (T.res b 0 (rootInd d) (hroot d) π k) ^ 2 := by
    calc ((d.factorial : ℕ) : ℝ) = ∑ _π : Equiv.Perm (Fin d), (1 : ℝ) := by
          simp [Fintype.card_perm]
      _ ≤ ∑ π : Equiv.Perm (Fin d), (T.res b 0 (rootInd d) (hroot d) π (Fin.last d)) ^ 2 :=
          Finset.sum_le_sum fun π _ => hres π
      _ ≤ _ := Finset.sum_le_sum fun π _ =>
          Finset.single_le_sum (f := fun k => (T.res b 0 (rootInd d) (hroot d) π k) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [le_inv_mul_iff₀ hfac, mul_one]
  exact hsum

/-- Moving the state by `(0, s δ_∅)` moves the second (A5) component at `δ_∅` by
`-2 s loss(0, δ_∅)`. -/
theorem a5Snd_shift (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (s : ℝ) :
    a5Snd hd P b (0, s • rootInd d) (rootInd d) - a5Snd hd P b 0 (rootInd d) =
      -(2 * s * (P.toTree hd).loss b 0 (rootInd d)) := by
  set T := P.toTree hd
  have hpin : pinRoot ((0 : Fn d), s • rootInd d) = rootPair d + s • ((0 : Fn d), rootInd d) := by
    refine Prod.ext ?_ ?_
    · simp [pinRoot, rootPair]
    · simp [pinRoot, rootPair]
  have hfree : freeLin ((0 : Fn d), rootInd d) = ((0 : Fn d), rootInd d) := by
    refine Prod.ext ?_ rfl
    simp [freeLin]
  unfold a5Snd
  rw [hpin, pinRoot_zero, hfree, ← T.inner_resLin, ← T.inner_resLin, map_add, map_smul,
    inner_add_left, real_inner_smul_left, T.inner_resLin, T.inner_resLin, T.lossInner_self]
  dsimp only
  ring

/-- **The zero procedure is not a contact integrator**: two admissible states differing by
`(0, δ_∅)` have (A5) values at the radius-`ρ` reading `δ_∅` differing by `≥ 2`, so the constant `0`
cannot be within `1/2` of both. -/
theorem not_contactIntSpec_zero (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) {ρ k ρo : ℕ} :
    ¬ ContactIntSpec (ρ := ρ) (k := k) (ρo := ρo) hd tab
      (fun _ _ _ _ _ _ => (ObjRep.zero, ObjRep.zero)) := by
  rintro ⟨C, hC⟩
  set P := trivProblem d
  have hg := isContactReadingAt_rootInd P ρ
  obtain ⟨h0, -⟩ := hC Unit P (MixRep.zero, MixRep.zero) (1 / 2) (by norm_num)
    MixRep.zero_admissible MixRep.zero_admissible
  obtain ⟨h1, -⟩ := hC Unit P (MixRep.zero, MixRep.single 1 CPRep.rootRep) (1 / 2) (by norm_num)
    MixRep.zero_admissible (fun _ => CPRep.rootRep_admissible)
  have e0 := (h0 _ hg).2
  have e1 := (h1 _ hg).2
  simp only [ObjRep.val_zero, zero_sub, abs_neg] at e0 e1
  have hx0 : evalPair P ((MixRep.zero, MixRep.zero) : RepPair d ρ k) = 0 := by
    simp [evalPair]
  have hx1 : evalPair P ((MixRep.zero, MixRep.single 1 CPRep.rootRep) : RepPair d ρ k) =
      (0, (1 : ℝ) • rootInd d) := by
    simp only [evalPair, MixRep.eval_zero, MixRep.eval_single, CPRep.eval_rootRep, Rat.cast_one]
  rw [hx0] at e0
  rw [hx1] at e1
  have hshift := a5Snd_shift hd P (P.tableFactor tab) 1
  have hloss := loss_zero_rootInd_ge hd P (P.tableFactor tab)
  have hhalf : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at e0 e1
  have := abs_sub_abs_le_abs_sub (a5Snd hd P (P.tableFactor tab) (0, (1 : ℝ) • rootInd d) (rootInd d))
    (a5Snd hd P (P.tableFactor tab) 0 (rootInd d))
  have h2 := abs_le.1 e0
  have h3 := abs_le.1 e1
  linarith

end LossRoot

end CritFPTAS
