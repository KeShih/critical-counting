import CritFPTAS.PublicTableDraw
import CritFPTAS.AlgTSpec
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# (I14) on the public-table model: definitions and the frozen statement

Design: `formalization/reports/I14-design.md`.  Audit: `GAPS.md` P16 (the old
`CritFPTAS.continuation_vector_decomp` in `IntegVector.lean` is trivially true: one term `a = b`).

Source: `proof/integration.md` §2, lines 44–50:

> At a cut fix the incoming dart at the next position. For an arbitrary product of contractions on
> the enlarged alphabet define `b(P)` to be the vector obtained by applying the adjoint of the
> continuation to the terminal vector and averaging over the continuation and its draws, imposing
> full survival. The continuation need not know anything about past trials. Its raw suffix `Q` has
> the internally live law from this dart, ignoring previous erasures, with an extra survival
> indicator against those erasures. This is an exact expression with the original masses. For every
> fixed `0<θ<1`, there is an approximation in live prefix `L²` at this dart of error `ε`,
> `b(P) ≃ ∑_{S⊆D(P)} a_S`, `∑_S θ^{-|S|}‖a_S‖² ≤ ((n+2)/ε)^{C_θ}`.  (I14)
> The bound is independent of the dimensions of the contraction product.

and line 34: "Write `v(P)` for the indicator vector of departure sites of a live word, `D(P)` for its
set of departure types including the issuing sites."

## Reading of `a_S` (forced by the uses in §3–§5)

§3 defines `V` by its columns `θ^{|S|/2} 1{S ⊆ D(P)}`; §4 bounds `‖R ∑_S a_S‖` by
`‖RV‖ (∑_S θ^{-|S|}‖a_S‖²)^{1/2}` ((I17)), and §5 pairs `∑_S a_S` with `y ⊗ y` through the kernel
`K(P,W) = (1+θ)^{|D(P)∩D(W)|}`.  Both steps need `a_S(P) = 1{S ⊆ D(P)} · c_S` with a **fixed**
vector `c_S ∈ E`, and `‖a_S‖` meaning `‖c_S‖_E`.  The proof in §2 produces exactly this form: the
coefficients are "the integrated coefficients" of an inclusion–exclusion expansion in the
categorical site indicators.  So the approximant class here is
`approx c P = ∑_S 1{S ⊆ D(P)} c_S` with `c : Finset (V × MoveType V d) → E`.

## Definitions (all sorry-free)

The full word of length `j + m` is the suffix `q : Word d m` (most recent letter first) followed by
the prefix `p : Word d j`: `joinW q p`.

* `prefixW w` — the prefix of length `j` of a word of length `j + m`.
* `sufProd P 𝔗 M w` — the continuation: the product of the draw-averaged table steps
  (`tableStep`) at the last `m` departures of the full word `w`, acting after the prefix.  Every
  factor sees the full history (time, incoming dart, raw letter, reports of past types), exactly as
  in `tableAgg`.
* `contVec P 𝔗 M v j m p` — **`b(P)`**: `∑_q mass(q) 1{joinW q p live} · (sufProd (joinW q p))† v`.
  Full survival is the liveness of the joined word; `live_joinW_iff` says it is the run of the
  suffix from the prefix's end state.  Splitting it into the source's "internally live law from this
  dart, ignoring previous erasures" times "an extra survival indicator against those erasures" is
  part of proof-DAG node `contVec_eq_coeff_sum` (`IntegT14Nodes.lean`).
* `endDart P p` — the incoming dart `(pred, cur)` at the next position, on live prefixes.
* `typeSet P p` — **`D(P)`**: the pairs `(v, H(v))` with `H = pastType` (site, move type).
* `approx P c p`, `wNorm θ c`, `errSq P 𝔗 M v j m δ c` — the approximant, the weighted coefficient
  norm and the squared error in live prefix `L²` at the dart `δ` (original, unnormalized masses).

## Results

* `split_identity` (**proved**): the live integral of a table reading at level `j + m` equals
  `∑_p mass(p) 1{p live} ⟪b(p), x(p)⟫` with `x(p) = tableAgg … j p` the prefix vector.  This is the
  sanity check of the definition of `b`.
* `continuation_vector_decomp_T` — **(I14)**, frozen here and stated and **proved** verbatim in
  `IntegT14Final.lean` (splice 2026-12-23; `pp.all` type identical, standard axioms).

Non-vacuity: `IntegT14NonVac.lean`.  Proof DAG (nodes, the proved interpolation / Möbius /
assembly steps, and the derivation of this statement from the nodes):
`IntegT14Nodes.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I14

open Finset
open scoped RealInnerProductSpace

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-! ## Words: suffix ++ prefix -/

/-- The full word "prefix `p` (length `j`), then suffix `q` (length `m`)", most recent letter
first: the first `m` letters are those of `q`. -/
def joinW {j : ℕ} : ∀ {m : ℕ}, Word d m → Word d j → Word d (j + m)
  | 0, _, p => p
  | _ + 1, q, p => Fin.cons (q 0) (joinW (Fin.tail q) p)

/-- The prefix of length `j` of a word of length `j + m` (drop the `m` most recent letters). -/
def prefixW {j : ℕ} : ∀ {m : ℕ}, Word d (j + m) → Word d j
  | 0, w => w
  | m + 1, w => prefixW (m := m) (Fin.tail w)

theorem prefixW_joinW {j : ℕ} : ∀ {m : ℕ} (q : Word d m) (p : Word d j), prefixW (joinW q p) = p
  | 0, _, _ => rfl
  | m + 1, q, p => by
    show prefixW (m := m) (Fin.tail (Fin.cons (q 0) (joinW (Fin.tail q) p) : Word d (j + m + 1))) =
      p
    rw [Fin.tail_cons]
    exact prefixW_joinW _ _

/-- Sums over words of length `t + 1` split off the most recent letter. -/
theorem sum_word_succ {X : Type*} [AddCommMonoid X] (t : ℕ) (g : Word d (t + 1) → X) :
    ∑ u : Word d (t + 1), g u = ∑ ℓ : Letter d, ∑ w : Word d t, g (Fin.cons ℓ w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Letter d)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Sums over words of length `j + m` are sums over (suffix, prefix) pairs. -/
theorem sum_joinW {X : Type*} [AddCommMonoid X] {j : ℕ} : ∀ {m : ℕ} (f : Word d (j + m) → X),
    ∑ w : Word d (j + m), f w = ∑ q : Word d m, ∑ p : Word d j, f (joinW q p)
  | 0, f => by
    show ∑ w : Word d j, f w = ∑ q : Word d 0, ∑ p : Word d j, f p
    simp
  | m + 1, f => by
    rw [show (∑ w : Word d (j + (m + 1)), f w) = ∑ ℓ : Letter d, ∑ w : Word d (j + m),
      f (Fin.cons ℓ w) from sum_word_succ (j + m) f, sum_word_succ m]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [sum_joinW (m := m) (fun w => f (Fin.cons ℓ w))]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    show f (Fin.cons ℓ (joinW q p)) = f (Fin.cons ((Fin.cons ℓ q : Word d (m + 1)) 0)
      (joinW (Fin.tail (Fin.cons ℓ q : Word d (m + 1))) p))
    rw [Fin.cons_zero, Fin.tail_cons]

/-- `mass (j + m) = mass j · mass m`. -/
theorem mass_add (j m : ℕ) : mass d (j + m) = mass d j * mass d m := by
  unfold mass
  rw [pow_add]

/-! ## Runs from a state, and the liveness of a joined word -/

section Run

variable (P : DirectedProblem V d)

/-- Run a word (most recent letter first) from a given state. -/
def runFrom (st : WalkState V) : ∀ {m : ℕ}, Word d m → Option (WalkState V)
  | 0, _ => some st
  | _ + 1, q => (runFrom st (Fin.tail q)).bind fun st' => P.step st' (q 0)

/-- The run of a joined word is the run of the suffix from the end state of the prefix. -/
theorem run_joinW {j : ℕ} : ∀ {m : ℕ} (q : Word d m) (p : Word d j),
    P.run (joinW q p) = (P.run p).bind fun st => runFrom P st q
  | 0, q, p => by
    show P.run p = (P.run p).bind fun st => some st
    cases P.run p <;> rfl
  | m + 1, q, p => by
    show (P.run (joinW (Fin.tail q) p)).bind (fun st => P.step st (q 0)) = _
    rw [run_joinW (m := m) (Fin.tail q) p]
    cases P.run p with
    | none => rfl
    | some st => rfl

/-- The incoming dart `(pred, cur)` at the next position after a live history (`none` if dead). -/
def endDart {j : ℕ} (p : Word d j) : Option (Option V × V) :=
  (P.run p).map fun st => (st.pred, st.cur)

/-- A history with an end dart is live. -/
theorem live_of_endDart {j : ℕ} {p : Word d j} {δ : Option V × V} (h : endDart P p = some δ) :
    P.live p := by
  unfold endDart at h
  unfold DirectedProblem.live
  cases hr : P.run p with
  | none => simp [hr] at h
  | some st => rfl

end Run

/-- A joined word is live iff the prefix is live and the suffix runs from the prefix's end state.
(The source's split into "the internally live law from this dart, ignoring previous erasures, with
an extra survival indicator against those erasures" is the next step, inside node
`contVec_eq_coeff_sum`.) -/
theorem live_joinW_iff (P : DirectedProblem V d) {j m : ℕ} (q : Word d m) (p : Word d j) :
    P.live (joinW q p) ↔ ∃ st, P.run p = some st ∧ (runFrom P st q).isSome = true := by
  unfold DirectedProblem.live
  rw [run_joinW P q p]
  cases P.run p with
  | none => simp
  | some st => simp

/-- Liveness of a full word implies liveness of its prefix. -/
theorem live_prefixW (P : DirectedProblem V d) {j : ℕ} : ∀ {m : ℕ} (w : Word d (j + m)),
    P.live w → P.live (prefixW w)
  | 0, _, h => h
  | m + 1, w, h => by
    have h' : P.live (Fin.tail w) := by
      have := P.live_of_ext (Fin.tail w) (w 0)
      rw [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w] at this
      exact this h
    exact live_prefixW P (m := m) (Fin.tail w) h'

theorem live_of_live_joinW (P : DirectedProblem V d) {j m : ℕ} (q : Word d m) (p : Word d j)
    (h : P.live (joinW q p)) : P.live p := by
  have := live_prefixW P (joinW q p) h
  rwa [prefixW_joinW] at this

/-! ## The continuation and the adjoint continuation vector `b(P)` -/

section Cont

variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The continuation** from the cut `j` over the last `m` departures of the full word
`w : Word d (j + m)`: the product of the draw-averaged table steps `tableStep` (each step sees the
full history: time, incoming dart, raw letter and the reported past types), acting after the
prefix vector.  By conditional independence of the trials at different departures this is the
average over the draws of the pathwise products (`drawAvg_eq`). -/
noncomputable def sufProd (M : TableMats V d 𝔗.k E) {j : ℕ} :
    ∀ {m : ℕ}, Word d (j + m) → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | m + 1, w => tableStep P 𝔗 M (Fin.tail w) (w 0) ∘L sufProd M (m := m) (Fin.tail w)

/-- **The prefix vector** `x(P)` at the cut `j`: the draw-averaged product of the first `j` steps
applied to the initial vector (integration.md §5: "Let `x(P)` be the prefix vector averaged over
the draws"). -/
noncomputable abbrev prefVec (u : E) (M : TableMats V d 𝔗.k E) (j : ℕ) (p : Word d j) : E :=
  tableAgg P 𝔗 u M j p

/-- The reading factors at the cut: the full aggregate is the continuation applied to the prefix
vector. -/
theorem tableAgg_split (u : E) (M : TableMats V d 𝔗.k E) {j : ℕ} :
    ∀ {m : ℕ} (w : Word d (j + m)),
      tableAgg P 𝔗 u M (j + m) w = sufProd P 𝔗 M w (prefVec P 𝔗 u M j (prefixW w))
  | 0, _ => rfl
  | m + 1, w => by
    show tableStep P 𝔗 M (Fin.tail w) (w 0) (tableAgg P 𝔗 u M (j + m) (Fin.tail w)) = _
    rw [tableAgg_split u M (m := m) (Fin.tail w)]
    rfl

variable [CompleteSpace E]

open Classical in
/-- **`b(P)`, the adjoint continuation vector** at the cut `j` (integration.md lines 44–48):
"applying the adjoint of the continuation to the terminal vector and averaging over the
continuation and its draws, imposing full survival … This is an exact expression with the original
masses."  The continuation `q` ranges over all raw suffixes of length `m` with their original mass
`mass d m`, and full survival is the liveness of the joined word (`live_joinW_iff`).  The draws are
averaged inside `sufProd` (per-step averages; `drawAvg_eq`). -/
noncomputable def contVec (M : TableMats V d 𝔗.k E) (v : E) (j m : ℕ) (p : Word d j) : E :=
  ∑ q : Word d m, (if P.live (joinW q p) then mass d m else 0) •
    ContinuousLinearMap.adjoint (sufProd P 𝔗 M (joinW q p)) v

open Classical in
/-- **Splitting identity** (sanity check of `contVec`): for every initial vector `u`, the live
integral of the reading `⟪v, tableAgg u M · ⟫` at level `j + m` (original masses) equals
`∑_p mass(p) 1{p live} ⟪b(p), x(p)⟫`. -/
theorem split_identity (u v : E) (M : TableMats V d 𝔗.k E) (j m : ℕ) :
    ∑ w : Word d (j + m), (if P.live w then mass d (j + m) else 0) *
        ⟪v, tableAgg P 𝔗 u M (j + m) w⟫ =
      ∑ p : Word d j, (if P.live p then mass d j else 0) *
        ⟪contVec P 𝔗 M v j m p, prefVec P 𝔗 u M j p⟫ := by
  rw [sum_joinW, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold contVec
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left, tableAgg_split P 𝔗 u M,
    prefixW_joinW, RCLike.conj_to_real]
  by_cases hq : P.live (joinW q p)
  · have hp := live_of_live_joinW P q p hq
    rw [if_pos hq, if_pos hq, if_pos hp, mass_add]
    ring
  · rw [if_neg hq, if_neg hq]
    ring

end Cont

/-! ## Departure types and the structured approximant class -/

section Class

variable [Fintype V] (P : DirectedProblem V d)

/-- **`D(P)`, the set of departure types including the issuing sites** (integration.md line 34):
the pairs `(v, H(v))` where `H(v) = pastType P p v` is the move type (incoming-dart tail, raw
letter) of `v`'s departure in the strict past of `p`.  On a live history each site departs at most
once, so `D(P)` has at most one type per site. -/
def typeSet {j : ℕ} (p : Word d j) : Finset (V × MoveType V d) :=
  Finset.univ.filter fun x => P.pastType p x.1 = some x.2

/-- **The structured approximant** `∑_S 1{S ⊆ D(P)} c_S` with **fixed** vectors `c_S ∈ E`, `S`
ranging over all (finitely many) finite sets of types. -/
noncomputable def approx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Finset (V × MoveType V d) → E) {j : ℕ} (p : Word d j) : E :=
  ∑ S, if S ⊆ typeSet P p then c S else 0

/-- **The weighted coefficient norm** `∑_S θ^{-|S|} ‖c_S‖²`. -/
noncomputable def wNorm {V' : Type*} [Fintype V'] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (θ : ℝ) (c : Finset V' → E) : ℝ :=
  ∑ S, θ⁻¹ ^ S.card * ‖c S‖ ^ 2

open Classical in
/-- **The squared error in live prefix `L²` at the dart `δ`** (original masses):
`∑_{p : |p| = j, endDart p = δ} mass(p) ‖b(p) − ∑_S 1{S ⊆ D(p)} c_S‖²`. -/
noncomputable def errSq (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (M : TableMats V d 𝔗.k E) (v : E) (j m : ℕ)
    (δ : Option V × V) (c : Finset (V × MoveType V d) → E) : ℝ :=
  ∑ p : Word d j, (if endDart P p = some δ then mass d j else 0) *
    ‖contVec P 𝔗 M v j m p - approx P c p‖ ^ 2

end Class

/-! The frozen (I14) statement `continuation_vector_decomp_T` is stated and proved, verbatim, in
`IntegT14Final.lean` (downstream of the proof DAG in `IntegT14Nodes.lean`). -/

end I14

end CritFPTAS
