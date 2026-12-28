import CritFPTAS.UADATTensor
import CritFPTAS.UADATLocal

/-!
# UA-DA-T, part 4: partial-sum counters on a ball read (algorithm.md §3)

Source (verbatim), `proof/algorithm.md` §3: "Use two partial-sum counters, for `H` rounded down and
for `log(D/U)` rounded on a mesh `1/(n+1)`. Their translations, killed outside the finite ranges,
are contractions. … A scalar multiplying the translation corrects the second rounding error in the
exponential … Restore this constant over the whole path and the exponential of the second counter in
the terminal vector. Its norm is `e^{O(H₀)}` times a polynomial in `n`."

A **counter** with values in `{0, …, K}` is the monomial reading on the ball read of radius `R` with
initial vector `e_0`, step matrices `sc • T_{inc}` (translation `e_k ↦ e_{k+inc}`, killed when
`k + inc > K`, times a scalar `sc ∈ [0,1]`), where the increment `inc` and the scalar `sc` are
ball-local quantities of the move, and terminal vector `φ / ‖φ‖`.  Its value is
`(∏ sc) · φ(Σ inc)` when the sum stays `≤ K` and `0` otherwise (the counter only increases, so being
killed at some step is the same as ending above `K`); dead histories do not move the counter
(the table step is the identity there), hence `liveSumN`, `liveProd`.

* `liveSumN`, `liveProd` — sums / products over the live prefix steps of a history.
* `counter_monoGauge` **(COUNTER)** — the counter is a monomial reading of gauge `‖φ‖₂`.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `Σ_{s < t, P_s live} inc(P_s, ℓ_s)` (a counter does not move at dead histories). -/
noncomputable def liveSumN (inc : ∀ t : ℕ, Word d t → Letter d → ℕ) : ∀ t : ℕ, Word d t → ℕ
  | 0, _ => 0
  | t + 1, w => liveSumN inc t (Fin.tail w) +
      if (P.run (Fin.tail w)).isSome then inc t (Fin.tail w) (w 0) else 0

/-- `∏_{s < t, P_s live} sc(P_s, ℓ_s)`. -/
noncomputable def liveProd (sc : Factor d) : Fn d
  | 0, _ => 1
  | t + 1, w => liveProd sc t (Fin.tail w) *
      if (P.run (Fin.tail w)).isSome then sc t (Fin.tail w) (w 0) else 1

variable [Fintype V]

/-- **A step of a reading on a ball read** is the matrix at the actual ball report. -/
theorem tableStep_ballRead (R : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TableMats V d (PublicTable.ballRead P R).k E) {t : ℕ} (w : Word d t) {st : WalkState V}
    (hst : P.run w = some st) (ℓ : Letter d) :
    tableStep P (PublicTable.ballRead P R) M w ℓ =
      M t st.pred st.cur ℓ (fun _ => P.ballRep R w st.cur) := by
  simp only [tableStep, hst]
  have hsupp : (Fintype.piFinset fun i => (PublicTable.ballRead P R).supp i t st.pred st.cur ℓ) =
      {fun _ => (P.gsBall R st.cur).toList} :=
    Fintype.piFinset_singleton (fun _ => (P.gsBall R st.cur).toList)
  rw [hsupp, Finset.sum_singleton]
  have hlaw : ∏ i : Fin (PublicTable.ballRead P R).k,
      (((PublicTable.ballRead P R).law i t st.pred st.cur ℓ (P.gsBall R st.cur).toList : ℚ) : ℝ)
        = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp [PublicTable.ballRead]
  rw [hlaw, one_smul]
  rfl

end DirectedProblem

/-! ## Translations killed above `K` -/

section Shift

variable (K : ℕ)

/-- The image of `e_j` under the translation by `δ`, killed above `K`. -/
noncomputable def shiftTgt (δ : ℕ) (j : Fin (K + 1)) : EuclideanSpace ℝ (Fin (K + 1)) :=
  if h : (j : ℕ) + δ ≤ K then EuclideanSpace.single ⟨(j : ℕ) + δ, Nat.lt_succ_of_le h⟩ 1 else 0

/-- The translation by `δ` killed above `K`, as a continuous linear map of `ℓ²{0..K}`. -/
noncomputable def shiftCLM (δ : ℕ) : EuclideanSpace ℝ (Fin (K + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (K + 1)) :=
  ∑ j, (EuclideanSpace.proj j).smulRight (shiftTgt K δ j)

variable {K}

theorem shiftCLM_apply (δ : ℕ) (x : EuclideanSpace ℝ (Fin (K + 1))) :
    shiftCLM K δ x = ∑ j, x.ofLp j • shiftTgt K δ j := by
  simp only [shiftCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem shiftCLM_single (δ : ℕ) (j : Fin (K + 1)) :
    shiftCLM K δ (EuclideanSpace.single j 1) = shiftTgt K δ j := by
  rw [shiftCLM_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [EuclideanSpace.single_apply, hb]
  · simp

theorem norm_shiftTgt_le (δ : ℕ) (j : Fin (K + 1)) : ‖shiftTgt K δ j‖ ≤ 1 := by
  unfold shiftTgt
  split_ifs <;> simp

theorem inner_shiftTgt (δ : ℕ) {j j' : Fin (K + 1)} (h : j ≠ j') :
    ⟪shiftTgt K δ j, shiftTgt K δ j'⟫ = 0 := by
  unfold shiftTgt
  split_ifs with h1 h2
  · rw [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
    have : (⟨(j' : ℕ) + δ, Nat.lt_succ_of_le h2⟩ : Fin (K + 1)) ≠ ⟨(j : ℕ) + δ, Nat.lt_succ_of_le h1⟩ := by
      intro he
      apply h
      ext
      have := congrArg Fin.val he
      simp only at this
      omega
    have hv : (j : ℕ) ≠ j' := fun e => h (Fin.ext e)
    simp [this, hv]
  · simp
  · simp
  · simp

theorem orthoCols_smul_shift {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (δ : ℕ) :
    OrthoCols (α • shiftCLM K δ) := by
  refine ⟨fun j => ?_, fun j j' hjj' => ?_⟩
  · rw [ContinuousLinearMap.smul_apply, shiftCLM_single, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h0]
    have := norm_shiftTgt_le (K := K) δ j
    nlinarith [norm_nonneg (shiftTgt K δ j)]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, shiftCLM_single,
      shiftCLM_single, inner_smul_left, inner_smul_right, inner_shiftTgt δ hjj']
    simp

/-- The translation acts on basis vectors as `e_k ↦ e_{k+δ}` or `0` above `K`. -/
theorem shiftCLM_state (δ : ℕ) (k : ℕ) (a : ℝ) :
    shiftCLM K δ (if h : k ≤ K then a • EuclideanSpace.single ⟨k, Nat.lt_succ_of_le h⟩ (1 : ℝ) else 0) =
      if h : k + δ ≤ K then a • EuclideanSpace.single ⟨k + δ, Nat.lt_succ_of_le h⟩ (1 : ℝ) else 0 := by
  split_ifs with h1 h2 h2
  · rw [map_smul, shiftCLM_single]
    unfold shiftTgt
    rw [dif_pos h2]
  · rw [map_smul, shiftCLM_single]
    unfold shiftTgt
    rw [dif_neg h2, smul_zero]
  · omega
  · exact map_zero _

end Shift

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)

/-- **COUNTER** (algorithm.md §3, "partial-sum counters … Their translations, killed outside the
finite ranges, are contractions. … the exponential of the second counter in the terminal vector").
For ball-local increments `inc ∈ ℕ` and scalars `sc ∈ [0,1]` (radius `R`) and any terminal weights
`φ` on `{0, …, K}`, the function `(∏ sc) · φ(Σ inc) · 1{Σ inc ≤ K}` has monomial gauge `‖φ‖₂` on the
ball read of radius `R`. -/
theorem counter_monoGauge (R K : ℕ) {inc : ∀ t : ℕ, Word d t → Letter d → ℕ} {sc : Factor d}
    (hinc : P.BallLocal R inc) (hsc : P.BallLocal R sc)
    (hsc01 : ∀ t (w : Word d t) ℓ, P.live w → 0 ≤ sc t w ℓ ∧ sc t w ℓ ≤ 1)
    (φ : Fin (K + 1) → ℝ) :
    InMonoGauge P (PublicTable.ballRead P R) (Real.sqrt (∑ k, φ k ^ 2))
      (fun t w => P.liveProd sc t w *
        if h : P.liveSumN inc t w ≤ K then φ ⟨P.liveSumN inc t w, Nat.lt_succ_of_le h⟩ else 0) := by
  classical
  obtain ⟨fi, hfi⟩ := hinc
  obtain ⟨fs, hfs⟩ := hsc
  set clamp : ℝ → ℝ := fun x => max 0 (min 1 x) with hclamp
  have hclamp01 : ∀ x, 0 ≤ clamp x ∧ clamp x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  -- the matrices
  set M : TableMats V d (PublicTable.ballRead P R).k (EuclideanSpace ℝ (Fin (K + 1))) :=
    fun t p c ℓ o => clamp (fs t p c ℓ (o ⟨0, Nat.one_pos⟩)) • shiftCLM K (fi t p c ℓ (o ⟨0, Nat.one_pos⟩))
    with hM
  -- the state along a history
  set state : Fn d → ∀ t : ℕ, Word d t → EuclideanSpace ℝ (Fin (K + 1)) := fun _ t w =>
    if h : P.liveSumN inc t w ≤ K then
      P.liveProd sc t w • EuclideanSpace.single ⟨P.liveSumN inc t w, Nat.lt_succ_of_le h⟩ (1 : ℝ)
    else 0 with hstate
  have hagg : ∀ (t : ℕ) (w : Word d t),
      tableAgg P (PublicTable.ballRead P R) (EuclideanSpace.single 0 1) M t w = state 0 t w := by
    intro t
    induction t with
    | zero =>
      intro w
      simp [tableAgg, hstate, liveSumN, liveProd]
    | succ t ih =>
      intro w
      rw [tableAgg, ih]
      rcases hst : P.run (Fin.tail w) with _ | st
      · -- dead prefix: the identity, and the counter does not move
        simp only [tableStep, hst, ContinuousLinearMap.id_apply, hstate, liveSumN, liveProd,
          Option.isSome_none, Bool.false_eq_true, if_false, add_zero, mul_one]
      · have hlive : P.live (Fin.tail w) := by simp [live, hst]
        have hl' : (P.run (Fin.tail w)).isSome = true := hlive
        rw [P.tableStep_ballRead R M (Fin.tail w) hst (w 0)]
        simp only [hM]
        rw [← hfs t (Fin.tail w) st (w 0) hst, ← hfi t (Fin.tail w) st (w 0) hst]
        have hc : clamp (sc t (Fin.tail w) (w 0)) = sc t (Fin.tail w) (w 0) := by
          obtain ⟨h0, h1⟩ := hsc01 t (Fin.tail w) (w 0) hlive
          simp only [hclamp, min_eq_right h1, max_eq_right h0]
        rw [hc, ContinuousLinearMap.smul_apply]
        simp only [hstate]
        have e := shiftCLM_state (K := K) (inc t (Fin.tail w) (w 0)) (P.liveSumN inc t (Fin.tail w))
          (P.liveProd sc t (Fin.tail w))
        rw [e]
        simp only [liveSumN, liveProd, if_pos hl']
        split_ifs
        · rw [smul_smul, mul_comm]
        · rw [smul_zero]
  -- the reading
  set nφ : ℝ := Real.sqrt (∑ k, φ k ^ 2) with hnφ
  have hnφ' : ‖(WithLp.toLp 2 φ : EuclideanSpace ℝ (Fin (K + 1)))‖ = nφ := by
    rw [EuclideanSpace.norm_eq]; simp [hnφ]
  by_cases h0 : nφ = 0
  · -- `φ = 0`
    have hφ0 : ∀ k, φ k = 0 := by
      intro k
      have hs : ∑ k, φ k ^ 2 = 0 := by
        have := Real.sqrt_eq_zero'.1 h0
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (φ k)]
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (φ k)).1 hs k (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    refine ⟨0, fun _ _ => 0, by rw [abs_zero]; exact Real.sqrt_nonneg _, ?_, fun t w => ?_⟩
    · exact ⟨Unit, inferInstance, inferInstance, 0, 0, fun _ _ _ _ _ => 0, by simp, by simp,
        fun _ _ _ _ _ => ⟨fun j => by simp, fun j j' _ => by simp⟩, fun t w => by simp⟩
    · simp only [zero_mul]
      split_ifs
      · rw [hφ0, mul_zero]
      · rw [mul_zero]
  · have hpos : 0 < nφ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    set v : EuclideanSpace ℝ (Fin (K + 1)) := nφ⁻¹ • WithLp.toLp 2 φ with hv
    have hvn : ‖v‖ ≤ 1 := by
      rw [hv, norm_smul, hnφ', Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
        inv_mul_cancel₀ h0]
    refine ⟨nφ, fun t w => ⟪v, tableAgg P (PublicTable.ballRead P R) (EuclideanSpace.single 0 1) M t w⟫,
      by rw [abs_of_pos hpos], ⟨Fin (K + 1), inferInstance, inferInstance, EuclideanSpace.single 0 1, v, M,
        by simp, hvn, fun t p c ℓ o => orthoCols_smul_shift (hclamp01 _).1 (hclamp01 _).2 _,
        fun t w => rfl⟩, fun t w => ?_⟩
    dsimp only
    rw [hagg]
    simp only [hstate]
    split_ifs with hk
    · rw [inner_smul_right, EuclideanSpace.inner_single_right, hv]
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul, one_mul]
      simp only [starRingEnd_apply, star_trivial]
      field_simp
    · simp

end DirectedProblem

end CritFPTAS
