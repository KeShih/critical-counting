import CritFPTAS.AlgTSpec
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Satisfiability of `ContactIntSpecT`, part 1: the reductions at the top

Design: `formalization/reports/I4-design.md`.  Target: `CritFPTAS.I4.exists_contactIntSpecT`
(file `IntegT4Nodes.lean`): **for every `d ≥ 2`, every radius `rt` and every local table
`tab : LocalTable d rt` there is a procedure `contactInt` with `ContactIntSpecT hd tab contactInt`.**
`Proposition.lean` obtains the HYP-M table existentially (`∃ r tab …, ∀ procedures, specs → …`), so
the statement for every table is what the consumer needs, and it is also the strongest form.

This file proves the reductions that need no mathematics of integration.md:

* **N0 `contactIntSpecT_of_exists`** (proved).  `ContactIntSpecT` has no cost clause, but its
  procedure sees neither the table constants `(a, CJ, k₀)` nor the radius `ρ`.  The procedure
  `contactIntMin` returns an accurate output of **minimal size** (`Nat.find`).  Accuracy does not
  depend on `(a, CJ, k₀, ρ)`, so for every choice of them the minimal output is no larger than the
  witness of the existence statement `ContactExists`.
* **N1 `contactAcc_of_accC`** (proved).  It suffices to check accuracy on **complete** spaces:
  `valT` and `readFn` are unchanged when `E` is replaced by `UniformSpace.Completion E` and every
  key operator by its continuous extension (a contraction again).  The frozen (I14) needs
  `[CompleteSpace E]` (for the adjoint), so every later node assumes it.
* **N2 `a5Fst_slice`, `a5Snd_slice`** (proved).  On a level slice the (A5) components are finite
  linear combinations `∑_{w : Word d t} α(w) g(t, w)` with weights `α(w) = a5(pointFn t w)`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## The existence form of the specification -/

section Defs

variable (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)

/-- **Accuracy of a candidate output** of contact integration (the first clause of
`ContactIntSpecT`), on every real inner-product space. -/
def ContactAcc (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ)
    (o : ObjRepT V d × ObjRepT V d) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
    |o.1.valT t M u v - a5Fst hd P (P.tableFactor tab) (evalPairL P tabs x)
        (slice t (readFn P (tabs t) u v M))| ≤ η ∧
    |o.2.valT t M u v - a5Snd hd P (P.tableFactor tab) (evalPairL P tabs x)
        (slice t (readFn P (tabs t) u v M))| ≤ η

/-- Accuracy on **complete** real inner-product spaces only. -/
def ContactAccC (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ)
    (o : ObjRepT V d × ObjRepT V d) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
    |o.1.valT t M u v - a5Fst hd P (P.tableFactor tab) (evalPairL P tabs x)
        (slice t (readFn P (tabs t) u v M))| ≤ η ∧
    |o.2.valT t M u v - a5Snd hd P (P.tableFactor tab) (evalPairL P tabs x)
        (slice t (readFn P (tabs t) u v M))| ≤ η

/-- **The size clause of `ContactIntSpecT`** for a candidate output, exponent `C`, radius `ρ`. -/
def SizeOK (C : ℕ) (V : Type) [Fintype V] [DecidableEq V] (tabs : ℕ → PublicTable V d) (Lv : ℕ)
    (x : LPair V d Lv) (t : ℕ) (η : ℚ) (ρ : ℕ) (o : ObjRepT V d × ObjRepT V d) : Prop :=
  ∀ K Ns mm B : ℕ, (∀ t', TabBound (tabs t') K Ns mm B) →
    o.1.size + o.2.size ≤
      (Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ C

/-- **`ContactIntSpecT` in existence form**: same quantifiers, but an output is only required to
exist for each input (no procedure). -/
def ContactExists : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      ∃ o, ContactAcc hd tab V P tabs Lv x t η o ∧ SizeOK C V tabs Lv x t η ρ o

/-- The existence form with accuracy on complete spaces only. -/
def ContactExistsC : Prop :=
  ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (Lv : ℕ) (x : LPair V d Lv) (t : ℕ) (η : ℚ) (ρ : ℕ), 0 < η →
    (∀ t', TabConst a CJ k₀ (tabs t')) → x.1.Adm → x.2.Adm →
    (∀ t' : Fin Lv, (x.1 t').gauge ≤ ρ ∧ (x.2 t').gauge ≤ ρ) →
      ∃ o, ContactAccC hd tab V P tabs Lv x t η o ∧ SizeOK C V tabs Lv x t η ρ o

open Classical in
/-- **The minimal-size procedure**: an accurate output of minimal total size, if one exists
(otherwise the zero pair).  It is noncomputable; `ContactIntSpecT` has no cost clause. -/
noncomputable def contactIntMin : ContactIntProcT d := fun V _ _ P tabs Lv x t η =>
  if h : ∃ n : ℕ, ∃ o : ObjRepT V d × ObjRepT V d,
      ContactAcc hd tab V P tabs Lv x t η o ∧ o.1.size + o.2.size = n then
    Classical.choose (Nat.find_spec h)
  else (ObjRepT.zero, ObjRepT.zero)

end Defs

section N0

variable {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt}

open Classical in
/-- **N0 (proved): the existence form implies the specification**, with the procedure
`contactIntMin`.  The procedure cannot see `(a, CJ, k₀)` or `ρ`; the minimal accurate output is no
larger than the existence witness for any of them. -/
theorem contactIntSpecT_of_exists (h : ContactExists hd tab) :
    ContactIntSpecT hd tab (contactIntMin hd tab) := by
  intro a CJ k₀ ha hCJ
  obtain ⟨C, hC⟩ := h a CJ k₀ ha hCJ
  refine ⟨C, fun V _ _ P tabs Lv x t η ρ hη htc h1 h2 hg => ?_⟩
  obtain ⟨o, hacc, hsz⟩ := hC V P tabs Lv x t η ρ hη htc h1 h2 hg
  have hex : ∃ n : ℕ, ∃ o : ObjRepT V d × ObjRepT V d,
      ContactAcc hd tab V P tabs Lv x t η o ∧ o.1.size + o.2.size = n := ⟨_, o, hacc, rfl⟩
  have key : ContactAcc hd tab V P tabs Lv x t η (contactIntMin hd tab V P tabs Lv x t η) ∧
      (contactIntMin hd tab V P tabs Lv x t η).1.size +
          (contactIntMin hd tab V P tabs Lv x t η).2.size ≤ o.1.size + o.2.size := by
    unfold contactIntMin
    rw [dif_pos hex]
    obtain ⟨hA, hS⟩ := Classical.choose_spec (Nat.find_spec hex)
    exact ⟨hA, by rw [hS]; exact Nat.find_min' hex ⟨o, hacc, rfl⟩⟩
  exact ⟨key.1, fun K Ns mm B hTB => key.2.trans (hsz K Ns mm B hTB)⟩

end N0

/-! ## N1: accuracy on complete spaces suffices (completion) -/

section Completion

open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The completion embedding as a continuous linear map. -/
noncomputable abbrev ιC : E →L[ℝ] Completion E := Completion.toComplL

/-- The continuous extension of an operator to the completion. -/
noncomputable def extC (T : E →L[ℝ] E) : Completion E →L[ℝ] Completion E :=
  ((ιC : E →L[ℝ] Completion E).comp T).extend ιC

theorem extC_coe (T : E →L[ℝ] E) (x : E) : extC T (ιC x) = ιC (T x) :=
  ContinuousLinearMap.extend_eq _ (Completion.denseRange_coe) (Completion.isUniformInducing_coe E) x

theorem norm_ιC (x : E) : ‖(ιC : E →L[ℝ] Completion E) x‖ = ‖x‖ := Completion.norm_coe x

theorem norm_extC_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) : ‖extC T‖ ≤ 1 := by
  have h2 : ‖(ιC : E →L[ℝ] Completion E).comp T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [ContinuousLinearMap.comp_apply, norm_ιC, one_mul]
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have h1 := ContinuousLinearMap.opNorm_extend_le (N := 1)
    ((ιC : E →L[ℝ] Completion E).comp T) Completion.denseRange_coe
    (fun x => by rw [NNReal.coe_one, one_mul, norm_ιC])
  rw [NNReal.coe_one, one_mul] at h1
  exact h1.trans h2

theorem inner_ιC (x y : E) :
    ⟪(ιC : E →L[ℝ] Completion E) x, (ιC : E →L[ℝ] Completion E) y⟫ = ⟪x, y⟫ :=
  Completion.inner_coe x y

/-- The matrix-product aggregate commutes with the completion. -/
theorem agg_extC {m r : ℕ} (C : ℕ → Fin m → Matrix (Fin r) (Fin r) ℝ) (f : Fin r → ℝ)
    (A : ℕ → Fin m → E →L[ℝ] E) (u : E) :
    ∀ j p, agg C f (fun j i => extC (A j i)) (ιC u) j p = ιC (agg C f A u j p)
  | 0, p => by simp only [agg, map_smul]
  | j + 1, p => by
    simp only [agg, agg_extC C f A u j, extC_coe, map_sum, map_smul]

variable {V : Type} [DecidableEq V]

theorem valT_extC (o : ObjRepT V d) (t : ℕ) (M : TKey V d → E →L[ℝ] E) (u v : E) :
    o.valT t (fun κ => extC (M κ)) (ιC u) (ιC v) = o.valT t M u v := by
  unfold ObjRepT.valT mpObjective
  have : o.keyOps (fun κ => extC (M κ)) = fun j i => extC (o.keyOps M j i) := rfl
  rw [this]
  simp only [agg_extC, ← map_smul, ← map_sum, inner_ιC]

theorem tableAgg_extC (P : DirectedProblem V d) (𝔗 : PublicTable V d) (N : TableMats V d 𝔗.k E)
    (u : E) : ∀ (t : ℕ) (w : Word d t),
    tableAgg P 𝔗 (ιC u) (fun j p c ℓ o => extC (N j p c ℓ o)) t w = ιC (tableAgg P 𝔗 u N t w)
  | 0, _ => rfl
  | t + 1, w => by
    simp only [tableAgg]
    rw [tableAgg_extC P 𝔗 N u t (Fin.tail w)]
    unfold tableStep
    cases P.run (Fin.tail w) with
    | none => rfl
    | some st =>
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, extC_coe, map_sum,
        map_smul]

theorem readFn_extC (P : DirectedProblem V d) (𝔗 : PublicTable V d) (M : TKey V d → E →L[ℝ] E)
    (u v : E) : readFn P 𝔗 (ιC u) (ιC v) (fun κ => extC (M κ)) = readFn P 𝔗 u v M := by
  funext t w
  unfold readFn
  have : toTM (fun κ => extC (M κ)) 𝔗.k = fun j p c ℓ o => extC (toTM M 𝔗.k j p c ℓ o) := rfl
  rw [this, tableAgg_extC, inner_ιC]

theorem unitData_extC {u v : E} {M : TKey V d → E →L[ℝ] E} (h : UnitData u v M) :
    UnitData (ιC u) (ιC v) (fun κ => extC (M κ)) :=
  ⟨by rw [norm_ιC]; exact h.1, by rw [norm_ιC]; exact h.2.1, fun κ => norm_extC_le (h.2.2 κ)⟩

end Completion

section N1

variable {hd : 2 ≤ d} {rt : ℕ} {tab : LocalTable d rt}

/-- **N1 (proved): accuracy on complete spaces implies accuracy on all spaces.** -/
theorem contactAcc_of_accC {V : Type} [Fintype V] [DecidableEq V] {P : DirectedProblem V d}
    {tabs : ℕ → PublicTable V d} {Lv : ℕ} {x : LPair V d Lv} {t : ℕ} {η : ℚ}
    {o : ObjRepT V d × ObjRepT V d} (h : ContactAccC hd tab V P tabs Lv x t η o) :
    ContactAcc hd tab V P tabs Lv x t η o := by
  intro E _ _ u v M hU
  have := h (UniformSpace.Completion E) (ιC u) (ιC v) (fun κ => extC (M κ)) (unitData_extC hU)
  rwa [valT_extC, valT_extC, readFn_extC] at this

theorem contactExists_of_C (h : ContactExistsC hd tab) : ContactExists hd tab := by
  intro a CJ k₀ ha hCJ
  obtain ⟨C, hC⟩ := h a CJ k₀ ha hCJ
  refine ⟨C, fun V _ _ P tabs Lv x t η ρ hη htc h1 h2 hg => ?_⟩
  obtain ⟨o, hacc, hsz⟩ := hC V P tabs Lv x t η ρ hη htc h1 h2 hg
  exact ⟨o, contactAcc_of_accC hacc, hsz⟩

/-- **Assembly of the top two reductions**: `ContactExistsC ⇒ ∃ procedure meeting the spec`. -/
theorem exists_contactIntSpecT_of_C (h : ContactExistsC hd tab) :
    ∃ contactInt : ContactIntProcT d, ContactIntSpecT hd tab contactInt :=
  ⟨contactIntMin hd tab, contactIntSpecT_of_exists (contactExists_of_C h)⟩

end N1

/-! ## N2: on a level slice the (A5) components are finite weighted sums -/

section Slice

open Classical in
/-- The indicator of the single history `w` at level `t`. -/
noncomputable def pointFn (t : ℕ) (w : Word d t) : Fn d := fun t' w' =>
  if h : t' = t then (if (h ▸ w' : Word d t) = w then 1 else 0) else 0

/-- **A level slice is the finite combination of point indicators.** -/
theorem slice_eq_sum_pointFn (t : ℕ) (g : Fn d) :
    slice t g = ∑ w : Word d t, g t w • pointFn t w := by
  classical
  funext t' w'
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [slice_apply, Pi.smul_apply, smul_eq_mul, pointFn]
  by_cases h : t' = t
  · subst h
    simp
  · simp [h]

variable {V : Type*} [DecidableEq V]

/-- **N2 (proved), first component**: `a5Fst x (slice t g) = ∑_w g(t,w) · a5Fst x (pointFn t w)`. -/
theorem a5Fst_slice (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d) (t : ℕ)
    (g : Fn d) :
    a5Fst hd P b x (slice t g) = ∑ w : Word d t, g t w * a5Fst hd P b x (pointFn t w) := by
  rw [← a5FstL_apply, slice_eq_sum_pointFn, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, a5FstL_apply, smul_eq_mul]

/-- **N2 (proved), second component.** -/
theorem a5Snd_slice (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d) (t : ℕ)
    (g : Fn d) :
    a5Snd hd P b x (slice t g) = ∑ w : Word d t, g t w * a5Snd hd P b x (pointFn t w) := by
  rw [← a5SndL_apply, slice_eq_sum_pointFn, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, a5SndL_apply, smul_eq_mul]

end Slice

end I4

end CritFPTAS
