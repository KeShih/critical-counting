import CriticalCounting.Walks.HardCore.BridgeFeat

/-!
# Walks/HardCore/BridgeCheck: the computed `σ²` is the exact minimum of (3.10)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3
(lane HC-bridge, deliverable 1(b)):

> With `c'` the coefficients of all unknowns in (3.8), compute
>   `σ² = min_{c'} {∑_{i,j} ‖E_{i,j}‖²_{2,ν_t} + 2^{-2l}‖c'‖²_2}`.                          (3.10)
> … Each coefficient vector can be restricted to the span of the sample feature vectors, since the
> orthogonal part only adds a penalty. With `K` from (3.6) at order `l`, using span coefficients `b`
> gives sample values `Kb` and squared norm `bᵀKb`. Dependent directions may be dropped.

## Results

* `kerMat_symm`, `kerMat_psd`: HC-alg's kernel matrix `K_{kk'} = B_l(m(P_k, P_{k'}))` is symmetric
  and positive semidefinite (a Gram matrix), for an injective port numbering.
* `featI`, `coefI`, `constI`, `maskI`, `restrictI`: (3.10) as an instance of the generic problem of
  `BridgeFeat.lean` (features: cylinders of order `≤ l` at the sample points; blocks and rows:
  `(i, j)` with `j < J`).  `resF_restrict`, **`checkObj_eq_objF`**: for auxiliaries of order `≤ l`
  the objective (3.10) (`checkObj` of `Accept.lean`, on the sample `ν = wfun out`) is this instance.
* **`checkObj_auxKer_le`** (deliverable 1(b)): with `β` the span coefficients returned by the
  second solve (`betaOf (checkSolV …)`), the kernel-form auxiliaries `auxKer β` minimise (3.10)
  over every auxiliary choice `c'` of order `≤ l`.  Together with HC-alg's `objQ_cast`
  (`objQ(β) = checkObj(auxKer β)`) the computed `σ²` is the paper's minimum (3.10)
  (`objQ_le_checkObj` in `BridgeChain.lean`).

## Deviations

* The minimum is over auxiliaries of order `≤ l` (the paper's "linear combinations of the current
  order-`l` cylinders"), as in HC-complete's `LevelChecksPass`.
* Requires `PortInj P` (HC-sample's computable `agreeC` equals `agree` only then) and positive
  sample weights (HC-sample's `sample_spec`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (st : HState V d)

lemma sum_eq_sum_order {t l : ℕ} (F : Pat V d t → ℝ) (hF : ∀ p, l < order p → F p = 0) :
    ∑ p, F p = ∑ c : {c : Pat V d t // order c ≤ l}, F c.1 := by
  rw [← sum_subset (subset_univ ({p : Pat V d t | order p ≤ l} : Finset _))
    (fun p _ hp => by simp only [mem_filter, mem_univ, true_and, not_le] at hp; exact hF p hp)]
  rw [sum_subtype _ (p := fun c => order c ≤ l) (by simp)]

/-- The kernel matrix is symmetric. -/
lemma kerMat_symm (hP : PortInj P) (l : ℕ) {t N : ℕ} (pts : Fin N → Word d t) (k k' : Fin N) :
    kerMat P st l pts k k' = kerMat P st l pts k' k := by
  have h : ((kerMat P st l pts k k' : ℚ) : ℝ) = ((kerMat P st l pts k' k : ℚ) : ℝ) := by
    rw [kerMat_cast_kerG P st hP, kerMat_cast_kerG P st hP]
    unfold kerG
    exact sum_congr rfl fun j _ => mul_comm _ _
  exact_mod_cast h

/-- The kernel matrix is positive semidefinite (a Gram matrix). -/
lemma kerMat_psd (hP : PortInj P) (l : ℕ) {t N : ℕ} (pts : Fin N → Word d t) (b : Fin N → ℚ) :
    0 ≤ ∑ k, ∑ k', b k * b k' * kerMat P st l pts k k' := by
  have hR : (0 : ℝ) ≤ ((∑ k, ∑ k', b k * b k' * kerMat P st l pts k k' : ℚ) : ℝ) := by
    push_cast
    simp_rw [kerMat_cast_kerG P st hP]
    rw [← l2sq_coefOf]
    exact sum_nonneg fun j _ => sq_nonneg _
  exact_mod_cast hR

section Inst

variable {t : ℕ} (J l : ℕ) (b0 : ℚ) (out : List (Word d t × ℚ))
  (x : Fin out.length → Fin (d + 1) → ℚ)

/-- The features of the instance: the cylinders of order `≤ l` at the sample points. -/
noncomputable def featI : {c : Pat V d t // order c ≤ l} → Fin out.length → ℝ :=
  fun c k => cyl P st c.1 out[k].1

/-- The coefficients `a_{k,(i,j),(i',j')}` of the instance. -/
noncomputable def coefI : Fin out.length → Fin (d + 1) × Fin J → Fin (d + 1) × Fin J → ℝ :=
  fun k r b => coefG J (fun i => (x k i : ℝ)) r.1 r.2 b.1 b.2

/-- The constants of the instance. -/
noncomputable def constI : Fin out.length → Fin (d + 1) × Fin J → ℝ :=
  fun k r => constG J (b0 : ℝ) (fun i => (x k i : ℝ)) r.1 r.2

/-- The penalty mask: `0` on the dummy block `(0, 0)`. -/
def maskI : Fin (d + 1) × Fin J → ℝ := fun b => if (b.2 : ℕ) = 0 ∧ (b.1 : ℕ) = 0 then 0 else 1

/-- Restriction of auxiliary coefficient vectors to the blocks `j < J` and orders `≤ l`. -/
def restrictI (c' : AuxCoef V d t) : Fin (d + 1) × Fin J → {c : Pat V d t // order c ≤ l} → ℝ :=
  fun b c => c' b.1 b.2 c.1

variable (pR : Word d t → ℝ) (pnR : Word d (t + 1) → ℝ)
  (hx : ∀ k i, (x k i : ℝ) = xVec P st pR pnR i out[k].1)

include hx in
lemma resF_restrict (hJ : 0 < J) (c' : AuxCoef V d t) (hc' : ∀ i j, OrderLE l (c' i j))
    (k : Fin out.length) (r : Fin (d + 1) × Fin J) :
    resF (featI P st l out) (coefI J out x) (constI J b0 out x) (restrictI J l c') k r
      = resE P st J (b0 : ℝ) pR pnR c' r.1 r.2 out[k].1 := by
  rw [resE_eq_EG, EG_affine hJ _ _ _ _ r.2.isLt]
  have hxk : (fun i => xVec P st pR pnR i out[k].1) = fun i => (x k i : ℝ) :=
    funext fun i => (hx k i).symm
  rw [hxk]
  unfold resF constI
  congr 1
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i' _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j' => coefG J (fun i => (x k i : ℝ)) r.1 r.2 i' j'
    * linCyl P st (c' i' j') out[k].1)]
  refine sum_congr rfl fun j' _ => ?_
  unfold coefI featVal restrictI featI
  congr 1
  unfold linCyl
  rw [sum_eq_sum_order (l := l) _ (fun p hp => by rw [hc' i' j' p hp, zero_mul])]

include hx in
/-- **(3.10) as a penalised least-squares problem in feature space** (for auxiliaries of order
`≤ l`). -/
lemma checkObj_eq_objF (hJ : 0 < J) (hpos : ∀ p ∈ out, 0 < p.2) (c' : AuxCoef V d t)
    (hc' : ∀ i j, OrderLE l (c' i j)) :
    checkObj P st J l (b0 : ℝ) pR pnR (Sample.wfun out) c'
      = objF (featI P st l out) (fun k => (out[k].2 : ℝ)) (coefI J out x) (constI J b0 out x)
          ((2⁻¹ : ℝ) ^ (2 * l)) (maskI J) (restrictI J l c') := by
  have hν : ∀ w, 0 ≤ Sample.wfun out w := by
    intro w
    unfold Sample.wfun
    refine List.sum_nonneg fun y hy => ?_
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hy
    exact_mod_cast (hpos q hq).le
  unfold checkObj objF
  congr 1
  · simp_rw [l2_sq hν, sum_wfun_fin]
    conv_rhs => simp only [Fintype.sum_prod_type, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ k : Fin out.length, (out[k].2 : ℝ) *
      resE P st J (b0 : ℝ) pR pnR c' i j out[k].1 ^ 2)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [resF_restrict P st J l b0 out x pR pnR hx hJ c' hc' k (i, j)]
  · congr 1
    unfold auxPen
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j = 0 ∧ (i : ℕ) = 0 then 0
      else l2sq (c' i j))]
    refine sum_congr rfl fun j _ => ?_
    unfold maskI restrictI
    split_ifs
    · simp
    · rw [one_mul]
      unfold l2sq
      rw [sum_eq_sum_order (l := l) _ (fun p hp => by rw [hc' i j p hp]; ring)]

include hx in
/-- **(b) The computed auxiliaries minimise (3.10) over all auxiliaries of order `≤ l`.**  With
`β` the span coefficients returned by the second solve (`checkSolV`, read by `betaOf`), the
kernel-form auxiliaries `auxKer β` attain the minimum of the objective (3.10) over **every**
coefficient choice `c'` of order `≤ l` (not only those in the span of the sample features). -/
theorem checkObj_auxKer_le (hP : PortInj P) (hJ : 0 < J) (hpos : ∀ p ∈ out, 0 < p.2)
    (c' : AuxCoef V d t) (hc' : ∀ i j, OrderLE l (c' i j)) :
    checkObj P st J l (b0 : ℝ) pR pnR (Sample.wfun out)
        (auxKer P st l (fun k : Fin out.length => out[k].1) (fun i j k =>
          (betaOf J (checkSolV J l b0 (fun k => out[k].2)
            (kerMat P st l fun k : Fin out.length => out[k].1) x) i j k : ℝ)))
      ≤ checkObj P st J l (b0 : ℝ) pR pnR (Sample.wfun out) c' := by
  set pts : Fin out.length → Word d t := fun k => out[k].1 with hpts
  set W : Fin out.length → ℚ := fun k => out[k].2 with hWdef
  set Kl := kerMat P st l pts with hKl
  set z := Solve.solve _ (checkMat J l W Kl x) (checkRhs J b0 W Kl x) with hz
  have hβ : betaOf J (checkSolV J l b0 W Kl x) = unflat z := by
    rw [betaOf_eq]
    congr 1
    funext v
    rw [checkSolV_get]
  rw [hβ]
  set βR : Fin (d + 1) → ℕ → Fin out.length → ℝ := fun i j k => (unflat z i j k : ℝ) with hβR
  have hW : ∀ k, 0 < W k := fun k => hpos _ (List.getElem_mem _)
  rw [checkObj_eq_objF P st J l b0 out x pR pnR hx hJ hpos _ (orderLE_auxKer P st l pts βR),
    checkObj_eq_objF P st J l b0 out x pR pnR hx hJ hpos c' hc']
  have hspan : restrictI J l (auxKer P st l pts βR)
      = spanCoef (featI P st l out) (fun b k => βR b.1 b.2 k) := by
    funext b c
    simp only [restrictI, auxKer, coefPat, coefOf, cylFeat, spanCoef, featI, c.2, dif_pos]
    rfl
  rw [hspan]
  refine objF_min _ _ _ _ _ _ (fun k => by exact_mod_cast (hW k).le) (by positivity)
    (fun b => by unfold maskI; split_ifs <;> norm_num) _ ?_ _
  intro b k'
  -- the rational block normal equations, cast to `ℝ`
  have hblock := checkSol_block l b0 W Kl x hJ (fun k => (hW k).le)
    (kerMat_symm P st hP l pts) (kerMat_psd P st hP l pts) b.1 b.2 k'
  rw [← hz] at hblock
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hblock
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_inv,
    Rat.cast_ofNat, Rat.cast_zero] at hR
  rw [← hR]
  refine sum_congr rfl fun k _ => ?_
  have hK1 : ∑ c, featI P st l out c k' * featI P st l out c k = (Kl k' k : ℝ) := by
    rw [hKl, kerMat_cast_kerG P st hP]
    rfl
  have hres : ∀ r : Fin (d + 1) × Fin J,
      resF (featI P st l out) (coefI J out x) (constI J b0 out x)
        (spanCoef (featI P st l out) fun b k => βR b.1 b.2 k) k r
      = (EQ J b0 Kl x (unflat z) k r.1 r.2 : ℝ) := by
    intro r
    rw [← hspan, resF_restrict P st J l b0 out x pR pnR hx hJ _ (orderLE_auxKer P st l pts βR),
      resE_auxKer, EQ_cast P st J l b0 pts Kl (fun k k' => kerMat_cast P st hP l pts k k') x pR pnR
        (fun k i => hx k i)]
  rw [hK1]
  congr 1
  simp only [hres]
  congr 1
  · congr 1
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold coefI
    rw [← coefG_cast, coefB_eq_coefG]
  · unfold maskI
    split_ifs <;> simp [hβR]

end Inst

end CriticalCounting.Walks.HardCore.Alg
