import CriticalCounting.Integration.TapesGeneral.Induction
import CriticalCounting.Integration.TapesGeneral.Components

/-!
# Tape 2 with Markov raw tapes: the local integrators are fixed-arity Markov integrals

Composes `Components.lean` (the unary bottom-up oracle of the paragraph "Locally normalized
component tapes" of Appendix A of *Critical Ising and Hard-Core Counting: compact
self-contained proof*) with the fixed-arity procedure of `Induction.lean`:

> Insert each child's conditional expectation at its launch state, taking value one when
> inactive, and integrate these unary terms with `h_a^x` by the preceding lemma. Divide by the
> one local `Q_a^x` and clip … where `0 ≤ h_a^x ≤ 1` is a product of fixed-arity factors local to
> its raw tape … a single local state gives its launch and entry label.

## Setting (`MarkovComp`)

Components `Fin C`; for component `a` and entry `x` a raw Markov forest `raw a x` on `Fin N` with
alphabet `σ`, acceptance `h = ∏_k (hfs a x k)` (factors of arity `≤ r`, values in `[0, 1]`),
`Q_a^x = E h > 0`; unary real observations `obsf a x w`; each component `c` is launched at the
node `launch c` of its parent's tape, with entry label `lab c (state)` (`none`: inactive).

* `numer a x v`: the level-`r` procedure `arityOut` on `raw a x` with the factor list
  `numFs` = acceptance factors, unary observation factors, and for each child `c` the unary
  factor `lift(v_c)(lab c ·)` at its launch node (clipped, which is the identity on the unit
  disk; non-children give `1`);
* `den a x`: the level-`r` procedure on `raw a x` with the acceptance factors.

## Main results

* `localAccurate`: these integrators are `LocalAccurate` with tolerance `errB Ms N r |σ|`.
* `markov_total_error`: the bottom-up oracle built on them satisfies
  `∑_{roots} ∑_x π(x)|orc − trueV| ≤ ∑_b ∑_x act · 4 errB / Q_b^x`, and
  `markov_total_error_floor`: if every `Q_b^x ≥ q > 0` (the paper's `Q ≥ e^{−CE}`) and the
  root laws have mass `≤ 1`, the total error is `≤ 4 C errB / q`.

## Deviations from the paper

* Real observations (the fixed-arity procedure is formalized for real factors); common `N` and
  `σ` for all components.
* No cost model; `numer` is a real number computed by `arityOut` (exact arithmetic).
-/

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

open CriticalCounting.Integration.Tapes

theorem clip_of_norm_le {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (h : ‖z‖ ≤ 1) : clip z = z := by
  unfold clip; exact if_pos h

/-- A unary factor `ω ↦ g(ω_w)`. -/
def unaryFactor {N : ℕ} {σ : Type*} (w : Fin N) (g : σ → ℝ) (hg : ∀ s, |g s| ≤ 1) :
    Factor N σ where
  supp := {w}
  φ ω := g (ω w)
  dependsOn := by
    intro ω ω' h
    show g (ω w) = g (ω' w)
    rw [h w (by simp)]
  abs_le ω := hg _

theorem unaryFactor_arity {N : ℕ} {σ : Type*} (w : Fin N) (g : σ → ℝ) (hg : ∀ s, |g s| ≤ 1) :
    (unaryFactor w g hg).arity = 1 := Finset.card_singleton w

/-- Component tapes with raw Markov forests and acceptance products of fixed-arity factors. -/
structure MarkovComp (C N : ℕ) (σ : Type) [Fintype σ] (X : Type*) where
  par : Fin C → Option (Fin C)
  par_lt : ∀ a p, par a = some p → p < a
  /-- the raw Markov forest of component `a` at entry `x` -/
  raw : Fin C → X → MarkovForest N σ
  Kh : ℕ
  /-- the acceptance factors -/
  hfs : Fin C → X → Fin Kh → Factor N σ
  hfs_nonneg : ∀ a x k ω, 0 ≤ (hfs a x k).φ ω
  Q_pos : ∀ a x, 0 < (raw a x).integralFactors (hfs a x)
  /-- unary observations -/
  obsf : Fin C → X → Fin N → σ → ℝ
  obsf_le : ∀ a x w s, |obsf a x w s| ≤ 1
  /-- launch node of component `c` in its parent's tape, and its entry label there -/
  launch : Fin C → Fin N
  lab : Fin C → σ → Option X

namespace MarkovComp

variable {C N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {X : Type*}
  (E : MarkovComp C N σ X)

/-- The underlying component tapes (tape space `Fin N → σ`, real observations). -/
noncomputable def toComp : CompTapes C X (Fin N → σ) ℝ where
  par := E.par
  par_lt := E.par_lt
  P a x ω := (E.raw a x).law ω
  P_nonneg a x ω := (E.raw a x).law_nonneg ω
  h a x ω := prodFactors (E.hfs a x) ω
  h_nonneg a x ω := Finset.prod_nonneg fun k _ => E.hfs_nonneg a x k ω
  h_le_one a x ω := (le_abs_self _).trans (abs_prodFactors_le _ _)
  Q_pos a x := E.Q_pos a x
  obs a x ω := ∏ w, E.obsf a x w (ω w)
  obs_le a x ω := by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun w _ => E.obsf_le a x w _
  ent c ω := E.lab c (ω (E.launch c))

theorem toComp_Q (a : Fin C) (x : X) :
    E.toComp.Q a x = (E.raw a x).integralFactors (E.hfs a x) := rfl

/-- The observation factors of component `a` at entry `x`. -/
def obsFactor (a : Fin C) (x : X) (w : Fin N) : Factor N σ :=
  unaryFactor w (E.obsf a x w) (E.obsf_le a x w)

/-- The child factor of `c` for the child table `v`: the (clipped) child value at the launch
state of `c` if `c` is a child of `a`, else `1`. -/
noncomputable def childFactor (a : Fin C) (v : Fin C → X → ℝ) (c : Fin C) : Factor N σ :=
  if c ∈ E.toComp.children a then
    unaryFactor (E.launch c) (fun s => clip (liftV (v c) (E.lab c s)))
      (fun s => by rw [← Real.norm_eq_abs]; exact norm_clip_le _)
  else oneFactor N σ

/-- The numerator factor list: acceptance, unary observations, unary child terms. -/
noncomputable def numFs (a : Fin C) (x : X) (v : Fin C → X → ℝ) :
    Fin (E.Kh + N + C) → Factor N σ :=
  Fin.append (Fin.append (E.hfs a x) (E.obsFactor a x)) (E.childFactor a v)

theorem numFs_arity_le {r : ℕ} (hr : 1 ≤ r) (harity : ∀ a x k, (E.hfs a x k).arity ≤ r)
    (a : Fin C) (x : X) (v : Fin C → X → ℝ) (i : Fin (E.Kh + N + C)) :
    (E.numFs a x v i).arity ≤ r := by
  unfold numFs
  refine Fin.addCases (fun j => ?_) (fun c => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun w => ?_) j
    · rw [Fin.append_left]; exact harity a x k
    · rw [Fin.append_right, obsFactor, unaryFactor_arity]; exact hr
  · rw [Fin.append_right, childFactor]
    split_ifs
    · rw [unaryFactor_arity]; exact hr
    · rw [oneFactor_arity]; exact Nat.zero_le _

theorem prodFactors_numFs (a : Fin C) (x : X) (v : Fin C → X → ℝ) (hv : ∀ c x', ‖v c x'‖ ≤ 1)
    (ω : Fin N → σ) :
    prodFactors (E.numFs a x v) ω =
      prodFactors (E.hfs a x) ω * (∏ w, E.obsf a x w (ω w)) *
        ∏ c ∈ E.toComp.children a, liftV (v c) (E.toComp.ent c ω) := by
  unfold prodFactors numFs
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun c => c ∈ E.toComp.children a)]
  have h1 : ∏ c ∈ univ.filter (fun c => c ∈ E.toComp.children a), (E.childFactor a v c).φ ω =
      ∏ c ∈ E.toComp.children a, liftV (v c) (E.toComp.ent c ω) := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun c hc => ?_
    simp only [childFactor, hc, if_true]
    show clip (liftV (v c) (E.lab c (ω (E.launch c)))) = liftV (v c) (E.lab c (ω (E.launch c)))
    exact clip_of_norm_le (norm_liftV_le _ (hv c) _)
  have h2 : ∏ c ∈ univ.filter (fun c => c ∉ E.toComp.children a), (E.childFactor a v c).φ ω =
      1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : c ∉ E.toComp.children a := (Finset.mem_filter.1 hc).2
    simp only [childFactor, hc', if_false]
    rfl
  rw [h1, h2, mul_one]

/-- The local numerator integrator: the level-`r` fixed-arity procedure. -/
noncomputable def numer (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r : ℕ) (a : Fin C) (x : X)
    (v : Fin C → X → ℝ) : ℝ :=
  arityOut Ms hMs r σ (E.raw a x) (E.numFs a x v)

/-- The local denominator integrator: the level-`r` fixed-arity procedure on `h`. -/
noncomputable def den (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r : ℕ) (a : Fin C) (x : X) : ℝ :=
  arityOut Ms hMs r σ (E.raw a x) (E.hfs a x)

/-- **The fixed-arity procedure gives accurate local integrators.** -/
theorem localAccurate (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) {r : ℕ} (hr : 1 ≤ r)
    (harity : ∀ a x k, (E.hfs a x k).arity ≤ r) :
    E.toComp.LocalAccurate (E.numer Ms hMs r) (E.den Ms hMs r)
      (fun _ _ => errB Ms N r (Fintype.card σ)) := by
  refine ⟨fun a x => ?_, fun a x v hv => ?_⟩
  · rw [toComp_Q]
    exact arityOut_error Ms hMs r σ (E.raw a x) (E.hfs a x) (harity a x)
  · have h := arityOut_error Ms hMs r σ (E.raw a x) (E.numFs a x v)
      (E.numFs_arity_le hr harity a x v)
    have e : ∑ ω, ((E.toComp.wt a x ω : ℝ) : ℝ) * E.toComp.obs a x ω *
        ∏ c ∈ E.toComp.children a, liftV (v c) (E.toComp.ent c ω) =
        (E.raw a x).integralFactors (E.numFs a x v) := by
      unfold MarkovForest.integralFactors MarkovForest.integral
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [E.prodFactors_numFs a x v hv ω]
      have hw : E.toComp.wt a x ω = (E.raw a x).law ω * prodFactors (E.hfs a x) ω := rfl
      have ho : E.toComp.obs a x ω = ∏ w, E.obsf a x w (ω w) := rfl
      rw [hw, ho]
      ring
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [e, Real.norm_eq_abs]
    exact h

variable [Fintype X] [DecidableEq X]

/-- **Tape 2 with Markov raw tapes: errors add over the components.** -/
theorem markov_total_error (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) {r : ℕ} (hr : 1 ≤ r)
    (harity : ∀ a x k, (E.hfs a x k).arity ≤ r) (π : Fin C → X → ℝ) (hπ : ∀ a x, 0 ≤ π a x) :
    ∑ a ∈ univ.filter (fun a : Fin C => E.par a = none), ∑ x,
        π a x * |E.toComp.orc (E.numer Ms hMs r) (E.den Ms hMs r) a x - E.toComp.trueV a x| ≤
      ∑ b, ∑ x, E.toComp.act π b x * (4 * errB Ms N r (Fintype.card σ) / E.toComp.Q b x) := by
  have h := E.toComp.orc_total_error (E.numer Ms hMs r) (E.den Ms hMs r)
    (fun _ _ => errB Ms N r (Fintype.card σ)) (E.localAccurate Ms hMs hr harity) π hπ
  simp only [Real.norm_eq_abs] at h
  exact h

/-- **Tape 2 with Markov raw tapes, normalization floor.** If every local normalization is
`≥ q > 0` and the root entry laws have mass `≤ 1`, the total error is at most
`4 C errB / q`: the floor is paid once, not multiplied over the depth. -/
theorem markov_total_error_floor (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) {r : ℕ} (hr : 1 ≤ r)
    (harity : ∀ a x k, (E.hfs a x k).arity ≤ r) {q : ℝ} (hq : 0 < q)
    (hQ : ∀ a x, q ≤ (E.raw a x).integralFactors (E.hfs a x)) (π : Fin C → X → ℝ)
    (hπ : ∀ a x, 0 ≤ π a x) (hπ1 : ∀ a, E.par a = none → ∑ x, π a x ≤ 1) :
    ∑ a ∈ univ.filter (fun a : Fin C => E.par a = none), ∑ x,
        π a x * |E.toComp.orc (E.numer Ms hMs r) (E.den Ms hMs r) a x - E.toComp.trueV a x| ≤
      4 * C * (errB Ms N r (Fintype.card σ) / q) := by
  have hE0 : 0 ≤ errB Ms N r (Fintype.card σ) := errB_nonneg Ms N r _
  refine E.toComp.orc_total_error_rel (E.numer Ms hMs r) (E.den Ms hMs r)
    (fun _ _ => errB Ms N r (Fintype.card σ)) (E.localAccurate Ms hMs hr harity)
    (div_nonneg hE0 hq.le) (fun b x => ?_) π hπ hπ1 |>.trans' (le_of_eq ?_)
  · rw [toComp_Q, div_mul_eq_mul_div, le_div_iff₀ hq]
    exact mul_le_mul_of_nonneg_left (hQ b x) hE0
  · rfl

end MarkovComp

end CriticalCounting.Integration.TapesGeneral
