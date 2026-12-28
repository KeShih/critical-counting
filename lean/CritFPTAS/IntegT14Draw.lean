import CritFPTAS.IntegT14I12
import CritFPTAS.IntegT14A2

/-!
# (I14) proof DAG: draw sequences along a suffix run, query sites, step sums

Helper for node N-COEFF (`coeff_bound`) and (I15).  A suffix `q` (most recent letter first) runs
from a state `st` (the dart state, ignoring previous erasures); at the step after the history `q'`
(time `j + |q'|`) the `k` trials draw a joint tuple `T` with the product law.  A draw sequence
`D : Fin i → Fin k → List V` lists the joint tuples, `D 0` at the most recent step.

* `stepPF`, `stepW` — the joint support and law at a step (a point mass on `fun _ => []` at an
  internally dead step);
* `drawSupp`, `drawW` — the joint support and law of draw sequences (independent steps);
  `sum_drawSupp_succ`, `sum_drawW`, `drawW_nonneg`;
* `qSitesAt`, `stepQ` — the query sites of a step: the tuple sites and the closed
  `Gs`-neighbourhood of the arrival ("Include in each tuple the bounded-radius sites whose old
  types decide whether the new arrival was already erased");
* `Fset`, `hitsN` — the queried sites `F` of a suffix and the count `N` of steps with a query in a
  set (integration.md line 60);
* `stepSum`, `drawExp_le` — conditional independence: the draw average of `exp(∑_steps φ)` is at
  most `exp(∑_steps β)` when each step satisfies `E exp φ ≤ exp β`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace I14

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)
variable (𝔗 : PublicTable V d)

/-- Draw sequences of length `i`. -/
abbrev DrawSeq (V : Type*) (k i : ℕ) := Fin i → Fin k → List V

/-- The joint support at the step after the internal history `q` (time `j + |q|`). -/
def stepPF (st : WalkState V) (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d) :
    Finset (Fin 𝔗.k → List V) :=
  match runFrom P st q with
  | some s => Fintype.piFinset (fun x => 𝔗.supp x (j + i) s.pred s.cur ℓ)
  | none => {fun _ => []}

/-- The joint law at the step after `q`. -/
noncomputable def stepW (st : WalkState V) (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) : ℝ :=
  match runFrom P st q with
  | some s => ∏ x, (𝔗.law x (j + i) s.pred s.cur ℓ (T x) : ℝ)
  | none => 1

theorem stepW_nonneg (st : WalkState V) (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) : 0 ≤ stepW P 𝔗 st j q ℓ T := by
  unfold stepW
  split
  · exact 𝔗.prod_law_nonneg _ _ _ _ _
  · exact zero_le_one

theorem sum_stepW (st : WalkState V) (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d) :
    ∑ T ∈ stepPF P 𝔗 st j q ℓ, stepW P 𝔗 st j q ℓ T = 1 := by
  unfold stepPF stepW
  split
  · exact 𝔗.sum_prod_law _ _ _ _
  · simp

/-- The joint support of draw sequences along `q`. -/
def drawSupp (st : WalkState V) (j : ℕ) : ∀ {i : ℕ}, Word d i → Finset (DrawSeq V 𝔗.k i)
  | 0, _ => {fun x => x.elim0}
  | _ + 1, q => ((stepPF P 𝔗 st j (Fin.tail q) (q 0)) ×ˢ drawSupp st j (Fin.tail q)).image
      fun p => Fin.cons p.1 p.2

/-- The law of draw sequences along `q` (independent steps). -/
noncomputable def drawW (st : WalkState V) (j : ℕ) : ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → ℝ
  | 0, _, _ => 1
  | _ + 1, q, D => stepW P 𝔗 st j (Fin.tail q) (q 0) (D 0) * drawW st j (Fin.tail q) (Fin.tail D)

theorem drawW_nonneg (st : WalkState V) (j : ℕ) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i), 0 ≤ drawW P 𝔗 st j q D
  | 0, _, _ => zero_le_one
  | _ + 1, q, D => mul_nonneg (stepW_nonneg P 𝔗 st j _ _ _) (drawW_nonneg st j _ _)

/-- Sums over draw sequences split off the most recent step. -/
theorem sum_drawSupp_succ {X : Type*} [AddCommMonoid X] (st : WalkState V) (j : ℕ) {i : ℕ}
    (q : Word d (i + 1)) (f : DrawSeq V 𝔗.k (i + 1) → X) :
    ∑ D ∈ drawSupp P 𝔗 st j q, f D =
      ∑ T ∈ stepPF P 𝔗 st j (Fin.tail q) (q 0), ∑ D' ∈ drawSupp P 𝔗 st j (Fin.tail q),
        f (Fin.cons T D') := by
  show ∑ D ∈ ((stepPF P 𝔗 st j (Fin.tail q) (q 0)) ×ˢ drawSupp P 𝔗 st j (Fin.tail q)).image
      (fun p => (Fin.cons p.1 p.2 : DrawSeq V 𝔗.k (i + 1))), f D = _
  rw [Finset.sum_image (fun p _ p' _ h => by
    have h1 := congrFun h 0
    have h2 : Fin.tail (Fin.cons p.1 p.2 : DrawSeq V 𝔗.k (i + 1)) =
        Fin.tail (Fin.cons p'.1 p'.2 : DrawSeq V 𝔗.k (i + 1)) := by rw [h]
    simp only [Fin.cons_zero] at h1
    simp only [Fin.tail_cons] at h2
    exact Prod.ext h1 h2), Finset.sum_product]

theorem drawW_cons (st : WalkState V) (j : ℕ) {i : ℕ} (q : Word d (i + 1))
    (T : Fin 𝔗.k → List V) (D' : DrawSeq V 𝔗.k i) :
    drawW P 𝔗 st j q (Fin.cons T D') =
      stepW P 𝔗 st j (Fin.tail q) (q 0) T * drawW P 𝔗 st j (Fin.tail q) D' := by
  show stepW P 𝔗 st j (Fin.tail q) (q 0) ((Fin.cons T D' : DrawSeq V 𝔗.k (i + 1)) 0) *
    drawW P 𝔗 st j (Fin.tail q) (Fin.tail (Fin.cons T D' : DrawSeq V 𝔗.k (i + 1))) = _
  rw [Fin.cons_zero, Fin.tail_cons]

theorem sum_drawW (st : WalkState V) (j : ℕ) :
    ∀ {i : ℕ} (q : Word d i), ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D = 1
  | 0, q => by simp [drawSupp, drawW]
  | i + 1, q => by
    rw [sum_drawSupp_succ]
    simp only [drawW_cons, ← Finset.mul_sum, sum_drawW st j (Fin.tail q), mul_one]
    exact sum_stepW P 𝔗 st j _ _

/-! ## Query sites -/

open Classical in
/-- The closed `Gs`-neighbourhood of the arrival of a step (empty if the step fails). -/
noncomputable def arrNbhd (s : WalkState V) (ℓ : Letter d) : Finset V :=
  match P.step s ℓ with
  | some s' => insert s'.cur (Finset.univ.filter fun z => (I12.Gs P).Adj s'.cur z)
  | none => ∅

/-- The query sites of a step from the state `s` with letter `ℓ` and joint tuple `T`: the drawn
sites and the closed `Gs`-neighbourhood of the arrival. -/
noncomputable def qSitesAt (s : WalkState V) (ℓ : Letter d) (T : Fin 𝔗.k → List V) : Finset V :=
  (Finset.univ.biUnion fun x => (T x).toFinset) ∪ arrNbhd P s ℓ

/-- The query sites of the step after the internal history `q`. -/
noncomputable def stepQ (st : WalkState V) {i : ℕ} (q : Word d i) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) : Finset V :=
  match runFrom P st q with
  | some s => qSitesAt P 𝔗 s ℓ T
  | none => ∅

/-- The set `F` of queried sites along a suffix with its draws. -/
noncomputable def Fset (st : WalkState V) : ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → Finset V
  | 0, _, _ => ∅
  | _ + 1, q, D => stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∪ Fset st (Fin.tail q) (Fin.tail D)

/-- A sum over the steps of a suffix with its draws: `∑_i φ(q_{<i}, ℓ_i, D_i)`. -/
noncomputable def stepSum (φ : ∀ {i : ℕ}, Word d i → Letter d → (Fin 𝔗.k → List V) → ℝ) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → ℝ
  | 0, _, _ => 0
  | _ + 1, q, D => φ (Fin.tail q) (q 0) (D 0) + stepSum φ (Fin.tail q) (Fin.tail D)

/-- A sum over the steps of a suffix (no draws). -/
noncomputable def stepSum0 (β : ∀ {i : ℕ}, Word d i → Letter d → ℝ) :
    ∀ {i : ℕ}, Word d i → ℝ
  | 0, _ => 0
  | _ + 1, q => β (Fin.tail q) (q 0) + stepSum0 β (Fin.tail q)

/-- **Conditional independence of the draws** (integration.md line 57): if every step satisfies
`E_T exp(φ) ≤ exp(β)`, the draw average of `exp(∑_steps φ)` is at most `exp(∑_steps β)`. -/
theorem drawExp_le (st : WalkState V) (j : ℕ)
    (φ : ∀ {i : ℕ}, Word d i → Letter d → (Fin 𝔗.k → List V) → ℝ)
    (β : ∀ {i : ℕ}, Word d i → Letter d → ℝ)
    (hstep : ∀ {i : ℕ} (q : Word d i) (ℓ : Letter d),
      ∑ T ∈ stepPF P 𝔗 st j q ℓ, stepW P 𝔗 st j q ℓ T * Real.exp (φ q ℓ T) ≤
        Real.exp (β q ℓ)) :
    ∀ {i : ℕ} (q : Word d i),
      ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * Real.exp (stepSum 𝔗 φ q D) ≤
        Real.exp (stepSum0 β q)
  | 0, q => by simp [drawSupp, drawW, stepSum, stepSum0]
  | i + 1, q => by
    rw [sum_drawSupp_succ]
    have ih := drawExp_le st j φ β hstep (Fin.tail q)
    calc ∑ T ∈ stepPF P 𝔗 st j (Fin.tail q) (q 0), ∑ D' ∈ drawSupp P 𝔗 st j (Fin.tail q),
          drawW P 𝔗 st j q (Fin.cons T D') *
            Real.exp (stepSum 𝔗 φ q (Fin.cons T D'))
        = ∑ T ∈ stepPF P 𝔗 st j (Fin.tail q) (q 0),
            stepW P 𝔗 st j (Fin.tail q) (q 0) T * Real.exp (φ (Fin.tail q) (q 0) T) *
              ∑ D' ∈ drawSupp P 𝔗 st j (Fin.tail q), drawW P 𝔗 st j (Fin.tail q) D' *
                Real.exp (stepSum 𝔗 φ (Fin.tail q) D') := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D' _ => ?_
          rw [drawW_cons]
          have : stepSum 𝔗 φ q (Fin.cons T D') =
              φ (Fin.tail q) (q 0) T + stepSum 𝔗 φ (Fin.tail q) D' := by
            show φ (Fin.tail q) (q 0) ((Fin.cons T D' : DrawSeq V 𝔗.k (i + 1)) 0) +
              stepSum 𝔗 φ (Fin.tail q) (Fin.tail (Fin.cons T D' : DrawSeq V 𝔗.k (i + 1))) = _
            rw [Fin.cons_zero, Fin.tail_cons]
          rw [this, Real.exp_add]
          ring
      _ ≤ ∑ T ∈ stepPF P 𝔗 st j (Fin.tail q) (q 0),
            stepW P 𝔗 st j (Fin.tail q) (q 0) T * Real.exp (φ (Fin.tail q) (q 0) T) *
              Real.exp (stepSum0 β (Fin.tail q)) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ih
            (mul_nonneg (stepW_nonneg P 𝔗 st j _ _ _) (Real.exp_pos _).le)
      _ = (∑ T ∈ stepPF P 𝔗 st j (Fin.tail q) (q 0),
            stepW P 𝔗 st j (Fin.tail q) (q 0) T * Real.exp (φ (Fin.tail q) (q 0) T)) *
              Real.exp (stepSum0 β (Fin.tail q)) := by rw [Finset.sum_mul]
      _ ≤ Real.exp (β (Fin.tail q) (q 0)) * Real.exp (stepSum0 β (Fin.tail q)) :=
          mul_le_mul_of_nonneg_right (hstep _ _) (Real.exp_pos _).le
      _ = Real.exp (stepSum0 β q) := by
          rw [← Real.exp_add]
          rfl

/-- `∑_{z ∈ F} w_z ≤ ∑_steps ∑_{z ∈ Q_i} w_z` for nonnegative weights. -/
theorem sum_Fset_le (st : WalkState V) (w : V → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i),
      ∑ z ∈ Fset P 𝔗 st q D, w z ≤
        stepSum 𝔗 (fun q' ℓ T => ∑ z ∈ stepQ P 𝔗 st q' ℓ T, w z) q D
  | 0, _, _ => by simp [Fset, stepSum]
  | i + 1, q, D => by
    show ∑ z ∈ stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∪ Fset P 𝔗 st (Fin.tail q) (Fin.tail D),
      w z ≤ ∑ z ∈ stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0), w z +
        stepSum 𝔗 (fun q' ℓ T => ∑ z ∈ stepQ P 𝔗 st q' ℓ T, w z) (Fin.tail q) (Fin.tail D)
    have hu := Finset.sum_union_inter (s₁ := stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0))
      (s₂ := Fset P 𝔗 st (Fin.tail q) (Fin.tail D)) (f := w)
    have hi : 0 ≤ ∑ z ∈ stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩
        Fset P 𝔗 st (Fin.tail q) (Fin.tail D), w z := Finset.sum_nonneg fun z _ => hw z
    have ih := sum_Fset_le st w hw (Fin.tail q) (Fin.tail D)
    linarith

end I14
end CritFPTAS
