import CritFPTAS.SCGenOrdPath
import CritFPTAS.SCGenS1
import CritFPTAS.SCClockHC

/-!
# SCGEN v1 API: function covariances for ORDERED-PATH, bridges to `SCClock`, S1 indicator lemma

Obligation `sngen` (design log `reports/SCGEN-design.md` §11 statement review, §12 parallel plan).
Sorry-free.  Everything here was added by the v1 statement review (2026-12-23):

* **Review item 3 (ORDERED-PATH, function covariances).** `proof/clocks.md` §2 (`:70`): "For the
  column at `z`, start a covariance descent at `z`, stopping at first entrance to a given function's
  support and bounding its conditional oscillation by a constant."  This needs
  `Cov_T(σ_z, f)` for a local function `f`, not only the spin–spin `op_cov`.  New fixed definitions
  (field-generic, valid at complex labels like the rest of ORDERED-PATH): `Ef` (expectation),
  `covFf` (`Cov_T(σ_i, f)`), `opDeltaF` (the conditional difference
  `E_{T−N[v]} f(· ∪ {v}) − E_{T−v} f`), `opathsUN`/`opathsU` (ordered paths stopped at the first
  entrance to a set `U`), `opEnd` (last node of a path).  The path formula itself (`op_cov_fun`) and
  its nodes are in the template `SCGenOrdPathFun.lean`.
* **Review item 2 (reuse).** `SCClockHC` is a root module: bridges at `K = ℝ`
  `Zf_eq_Zw`, `Ef_eq_hcE`, `covFf_eq_hcCov` (all `rfl`), `occf_eq_hcOcc`, `covf_eq_hcCov`, so the
  CLOCKS consumers (`hcE`, `hcCov`) can use ORDERED-PATH directly.  Also `occf_eq_Ef`, `covFf_occ`
  (the spin–spin covariance is the case `f = σ_j`).
* **Review item 5 (S1).** `mlExt_indicator`: `mlExt g (1_x) = g x`, so the right side of `lemmaS1`
  `Σ_x bernW u x · g x^h` is the source's `E_{M′∼⊗Bern(u)} F(M′)^h` with `F = mlExt g`.

Reused: `CritFPTAS.SCGen.Zf`, `occf`, `occ2f`, `covf`, `varf`, `kids`, `IsSlotOrder`, `opathW`,
`mlExt`, `bernW` (round 0); `CritFPTAS.SCClock.Zw`, `hcE`, `occ`, `hcOcc`, `hcCov` (`SCClockHC`,
root); `CritFPTAS.indepSets`, `delN` (main line); Mathlib `Finset.sum_filter`,
`Finset.sum_eq_single`, `Finset.prod_eq_one`, `Finset.prod_eq_zero`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen

open Finset

section Defs

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- Expectation `E_T f` of a configuration function under the hard-core law of `G[T]`, weights in
a field `K` (`= SCClock.hcE` at `K = ℝ`, `Ef_eq_hcE`). -/
def Ef (b : V → K) (T : Finset V) (f : Finset V → K) : K :=
  (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * f J) / Zf G b T

/-- Covariance of the spin `σ_i` with a configuration function `f`:
`Cov_T(σ_i, f) = E_T[σ_i f] − E_T[σ_i] E_T[f]` (`= SCClock.hcCov (occ i) f` at `K = ℝ`). -/
def covFf (b : V → K) (T : Finset V) (i : V) (f : Finset V → K) : K :=
  Ef G b T (fun J => (if i ∈ J then 1 else 0) * f J) -
    Ef G b T (fun J => if i ∈ J then 1 else 0) * Ef G b T f

/-- The conditional difference at `v`: `Δ_T(v, f) = E_{T−N[v]} f(· ∪ {v}) − E_{T−v} f`
(`σ_v = 1` against `σ_v = 0`); at the end of a covariance descent this is the term bounded by the
conditional oscillation of `f`. -/
def opDeltaF (b : V → K) (T : Finset V) (v : V) (f : Finset V → K) : K :=
  Ef G b (delN G T v) (fun J => f (insert v J)) - Ef G b (T.erase v) f

/-- Ordered paths from `(T, i)` that stop at their first entrance to `U` (fuel `n`); a path is the
list of its nodes `(T_h, v_h)`, `h ≥ 1` (the root is not listed). -/
def opathsUN (ord : Finset V → V → List V) :
    ℕ → Finset V → V → Finset V → List (List (Finset V × V))
  | 0, _, _, _ => []
  | n + 1, T, i, U =>
      if i ∈ U then [[]] else
        (kids (T.erase i) (ord T i)).flatMap
          (fun p => (opathsUN ord n p.1 p.2 U).map (fun γ => p :: γ))

/-- Ordered paths from `(T, i)` stopped at the first entrance to `U` (fuel `|T| + 1`). -/
def opathsU (ord : Finset V → V → List V) (T : Finset V) (i : V) (U : Finset V) :
    List (List (Finset V × V)) :=
  opathsUN ord (T.card + 1) T i U

/-- The last node of a path from the root `p` (the root itself for the empty path). -/
def opEnd (p : Finset V × V) (Γ : List (Finset V × V)) : Finset V × V := Γ.getLast?.getD p

end Defs

section Bridges

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {K : Type*} [Field K]

/-- At `K = ℝ`, `Zf` is `SCClock.Zw` (root, `SCClockHC`). -/
theorem Zf_eq_Zw (b : V → ℝ) (T : Finset V) : Zf G b T = SCClock.Zw G b T := rfl

/-- At `K = ℝ`, `Ef` is `SCClock.hcE`. -/
theorem Ef_eq_hcE (b : V → ℝ) (T : Finset V) (f : Finset V → ℝ) :
    Ef G b T f = SCClock.hcE G b T f := rfl

/-- At `K = ℝ`, `covFf` is `SCClock.hcCov` with the occupation indicator. -/
theorem covFf_eq_hcCov (b : V → ℝ) (T : Finset V) (i : V) (f : Finset V → ℝ) :
    covFf G b T i f = SCClock.hcCov G b T (SCClock.occ i) f := rfl

/-- The occupancy is the expectation of the occupation indicator. -/
theorem occf_eq_Ef (b : V → K) (T : Finset V) (j : V) :
    occf G b T j = Ef G b T (fun J => if j ∈ J then 1 else 0) := by
  unfold occf Ef
  congr 1
  rw [sum_filter]
  exact sum_congr rfl fun J _ => by by_cases h : j ∈ J <;> simp [h]

/-- The joint occupancy is the expectation of the product of the indicators. -/
theorem occ2f_eq_Ef (b : V → K) (T : Finset V) (i j : V) :
    occ2f G b T i j =
      Ef G b T (fun J => (if i ∈ J then 1 else 0) * (if j ∈ J then 1 else 0)) := by
  unfold occ2f Ef
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun J _ => ?_
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [hi, hj]

/-- At `K = ℝ`, `occf` is `SCClock.hcOcc`. -/
theorem occf_eq_hcOcc (b : V → ℝ) (T : Finset V) (z : V) :
    occf G b T z = SCClock.hcOcc G b T z := occf_eq_Ef b T z

/-- The spin–spin covariance is the function covariance at `f = σ_j`. -/
theorem covFf_occ (b : V → K) (T : Finset V) (i j : V) :
    covFf G b T i (fun J => if j ∈ J then 1 else 0) = covf G b T i j := by
  unfold covFf covf
  rw [← occ2f_eq_Ef, ← occf_eq_Ef, ← occf_eq_Ef]

/-- At `K = ℝ`, `covf` is `SCClock.hcCov` of the two occupation indicators. -/
theorem covf_eq_hcCov (b : V → ℝ) (T : Finset V) (i j : V) :
    covf G b T i j = SCClock.hcCov G b T (SCClock.occ i) (SCClock.occ j) := by
  rw [← covFf_occ]
  rfl

end Bridges

section S1

variable {n : ℕ}

/-- **S1 at the vertices** (review item 5): the multilinear extension takes the vertex value at a
`0/1` point, `mlExt g (1_x) = g x`; hence `Σ_x bernW u x · g x^h` in `lemmaS1` is
`E_{M′∼⊗Bern(u)} F(M′)^h` for `F = mlExt g`. -/
theorem mlExt_indicator (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    mlExt g (fun i => if x i then 1 else 0) = g x := by
  unfold mlExt
  rw [sum_eq_single x]
  · have h1 : bernW (fun i => if x i then (1 : ℝ) else 0) x = 1 := by
      unfold bernW
      exact prod_eq_one fun i _ => by cases h : x i <;> simp [h]
    rw [h1, mul_one]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have h0 : bernW (fun i => if x i then (1 : ℝ) else 0) y = 0 := by
      unfold bernW
      refine prod_eq_zero (mem_univ i) ?_
      cases hyi : y i <;> cases hxi : x i <;> simp_all
    rw [h0, mul_zero]
  · intro h
    exact absurd (mem_univ x) h

end S1

end CritFPTAS.SCGen
