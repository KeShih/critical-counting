import CritFPTAS.PublicTableAppend
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# UA-DA-T, part 3: pointwise products of readings (algorithm.md §2)

Source (verbatim), `proof/algorithm.md` §2: "One matrix at each departure reads all trials jointly,
also seeing the current raw data. Trials at different departures are conditionally independent given
the raw path. … A bounded number of products can use independent sets of trials, adding the
majorants."  And §3: "A multiplier equal to `D/U` … Use two partial-sum counters … Their
translations, killed outside the finite ranges, are contractions."

The `D/U` multiplier is a reading whose matrices act on a finite coordinate space `ℓ²(κ)` (the
counter values) by *monomial* matrices (a translation killed outside the range, times a scalar in
`[0,1]`).  Its pointwise product with an arbitrary table reading is again a table reading, on the
concatenated table, with matrices `M₁(o₁) ⊗ M₂(o₂)`.  We avoid abstract tensor products: the space
is `PiLp 2 (κ → E)` (`E ⊗ ℓ²(κ) ≅ ℓ²(κ; E)`), the operator is
`(M₁ ⊗ B) x = (k ↦ Σ_j B_{kj} • M₁ (x j))`, and it is a contraction when `‖M₁‖ ≤ 1` and the columns
`B e_j` of `B` are pairwise orthogonal of norm `≤ 1` (`OrthoCols`), since then
`‖(M₁ ⊗ B) x‖² = Σ_j ‖M₁ x_j‖² ‖B e_j‖² ≤ ‖x‖²`.  By independence of the two trial groups the
draw average of the tensor step is the tensor of the draw averages (`sum_piFinset_append`,
`PublicTable.prod_law_append`), so the aggregate is `agg₁ ⊗ agg₂` and the reading is `g₁ · g₂`.

* `OrthoCols`, `IsMonoReading` (a table reading whose matrices have orthogonal columns of norm
  `≤ 1`), `InMonoGauge` (a scaled one), `inMonoGauge_const`, `InMonoGauge.mono`.
* `InGaugeT.mul_mono` **(TENSOR)**: `f` of gauge `N₁` on `𝔗₁` times `m` of mono gauge `N₂` on `𝔗₂`
  has gauge `N₁ N₂` on `𝔗₁.append 𝔗₂`.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-- A linear map of `ℓ²(κ)` whose columns `B e_j` are pairwise orthogonal of norm at most one
(e.g. a translation killed outside a range, times a scalar in `[0,1]`). -/
def OrthoCols {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) : Prop :=
  (∀ j, ‖B (EuclideanSpace.single j 1)‖ ≤ 1) ∧
    ∀ j j', j ≠ j' → ⟪B (EuclideanSpace.single j 1), B (EuclideanSpace.single j' 1)⟫ = 0

section Mono

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- A **monomial reading** of a table: a table reading on a finite coordinate space `ℓ²(κ)` whose
matrices all have orthogonal columns of norm `≤ 1` (`OrthoCols`); e.g. the partial-sum counters of
algorithm.md §3. -/
def IsMonoReading (P : DirectedProblem V d) (𝔗 : PublicTable V d) (g : Fn d) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : EuclideanSpace ℝ κ)
    (M : TableMats V d 𝔗.k (EuclideanSpace ℝ κ)),
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (∀ t p c ℓ o, OrthoCols (M t p c ℓ o)) ∧
      ∀ t (w : Word d t), g t w = ⟪v, tableAgg P 𝔗 u M t w⟫

/-- `f` is `c` times a monomial reading with `|c| ≤ N`. -/
def InMonoGauge (P : DirectedProblem V d) (𝔗 : PublicTable V d) (N : ℝ) (f : Fn d) : Prop :=
  ∃ (c : ℝ) (g : Fn d), |c| ≤ N ∧ IsMonoReading P 𝔗 g ∧ ∀ t (w : Word d t), f t w = c * g t w

theorem InMonoGauge.mono {P : DirectedProblem V d} {𝔗 : PublicTable V d} {N N' : ℝ} {f : Fn d}
    (h : InMonoGauge P 𝔗 N f) (hNN : N ≤ N') : InMonoGauge P 𝔗 N' f := by
  obtain ⟨c, g, hc, hg, hf⟩ := h
  exact ⟨c, g, hc.trans hNN, hg, hf⟩

/-- **Constants** are monomial readings (`κ = Unit`, identity matrices). -/
theorem inMonoGauge_const (P : DirectedProblem V d) (𝔗 : PublicTable V d) (x : ℝ) :
    InMonoGauge P 𝔗 |x| (fun _ _ => x) := by
  set e : EuclideanSpace ℝ Unit := EuclideanSpace.single () 1 with he
  have hagg : ∀ (t : ℕ) (w : Word d t),
      tableAgg P 𝔗 e (fun _ _ _ _ _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ Unit)) t w = e := by
    intro t
    induction t with
    | zero => intro w; rfl
    | succ t ih =>
      intro w
      rw [tableAgg, tableStep_const_id, ih]
      rfl
  have hn : ‖e‖ = 1 := by rw [he, EuclideanSpace.norm_single, norm_one]
  refine ⟨x, fun _ _ => 1, le_rfl, ⟨Unit, inferInstance, inferInstance, e, e,
    fun _ _ _ _ _ => ContinuousLinearMap.id ℝ _, hn.le, hn.le, fun t p c ℓ o => ⟨?_, ?_⟩,
    fun t w => ?_⟩, fun t w => by ring⟩
  · intro j
    simp
  · intro j j' hjj'
    exact absurd (Subsingleton.elim j j') hjj'
  · rw [hagg, real_inner_self_eq_norm_sq, hn]
    norm_num

end Mono

section TensorOps

variable {κ E : Type} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `x ⊗ y = (k ↦ y_k • x)` in `ℓ²(κ; E)`. -/
noncomputable def tens (x : E) (y : EuclideanSpace ℝ κ) : PiLp 2 (fun _ : κ => E) :=
  WithLp.toLp 2 (fun k => y.ofLp k • x)

/-- `(A ⊗ B) x = (k ↦ Σ_j (B e_j)_k • A x_j)`. -/
noncomputable def tensorOp (A : E →L[ℝ] E) (B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) :
    PiLp 2 (fun _ : κ => E) →L[ℝ] PiLp 2 (fun _ : κ => E) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun k => ∑ j, (B (EuclideanSpace.single j 1)).ofLp k •
      (A ∘L PiLp.proj 2 (fun _ : κ => E) j))

theorem tensorOp_apply (A : E →L[ℝ] E) (B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ)
    (x : PiLp 2 (fun _ : κ => E)) (k : κ) :
    (tensorOp A B x).ofLp k = ∑ j, (B (EuclideanSpace.single j 1)).ofLp k • A (x.ofLp j) := by
  simp [tensorOp]

theorem euclid_expand (y : EuclideanSpace ℝ κ) :
    y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [Pi.single_apply]

theorem tensorOp_tens (A : E →L[ℝ] E) (B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ)
    (x : E) (y : EuclideanSpace ℝ κ) : tensorOp A B (tens x y) = tens (A x) (B y) := by
  ext k
  rw [tensorOp_apply]
  simp only [tens, map_smul]
  conv_rhs => rw [euclid_expand y]
  rw [map_sum]
  simp only [map_smul, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm, mul_smul]

theorem inner_tens (x x' : E) (y y' : EuclideanSpace ℝ κ) :
    ⟪tens x y, tens x' y'⟫ = ⟪x, x'⟫ * ⟪y, y'⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tens, inner_smul_left, inner_smul_right]
  simp
  ring

theorem norm_tens (x : E) (y : EuclideanSpace ℝ κ) : ‖tens x y‖ = ‖x‖ * ‖y‖ := by
  have h := inner_tens x x y y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem tens_sum_left {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ι → E) (y : EuclideanSpace ℝ κ) :
    tens (∑ i ∈ s, a i • x i) y = ∑ i ∈ s, a i • tens (x i) y := by
  ext k
  simp [tens, Finset.smul_sum, smul_comm (y.ofLp k)]

theorem tens_sum_right {ι : Type*} (s : Finset ι) (b : ι → ℝ) (x : E)
    (y : ι → EuclideanSpace ℝ κ) :
    tens x (∑ i ∈ s, b i • y i) = ∑ i ∈ s, b i • tens x (y i) := by
  ext k
  simp [tens, Finset.sum_smul, mul_smul]

theorem tensorOp_id (x : E) (y : EuclideanSpace ℝ κ) :
    tensorOp (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) (tens x y) =
      tens x y := by
  rw [tensorOp_tens]; rfl

/-- `‖A ⊗ B‖ ≤ 1` for a contraction `A` and `B` with orthogonal columns of norm `≤ 1`. -/
theorem norm_tensorOp_le {A : E →L[ℝ] E} {B : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hA : ‖A‖ ≤ 1) (hB : OrthoCols B) : ‖tensorOp A B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hdecomp : tensorOp A B x = ∑ j, tens (A (x.ofLp j)) (B (EuclideanSpace.single j 1)) := by
    ext k
    rw [tensorOp_apply]
    simp [tens]
  have hsq : ‖tensorOp A B x‖ ^ 2 =
      ∑ j, ‖A (x.ofLp j)‖ ^ 2 * ‖B (EuclideanSpace.single j 1)‖ ^ 2 := by
    rw [hdecomp, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_tens]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    · intro j' _ hj'
      rw [hB.2 j j' (Ne.symm hj'), mul_zero]
    · simp
  have hx : ‖x‖ ^ 2 = ∑ j, ‖x.ofLp j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ x
  have hle : ‖tensorOp A B x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hsq, hx]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ‖A (x.ofLp j)‖ ≤ ‖x.ofLp j‖ :=
      (A.le_opNorm _).trans (by nlinarith [norm_nonneg (x.ofLp j)])
    have h2 := hB.1 j
    have h1' : ‖A (x.ofLp j)‖ ^ 2 ≤ ‖x.ofLp j‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2' : ‖B (EuclideanSpace.single j 1)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (B (EuclideanSpace.single j 1))]
    nlinarith [sq_nonneg ‖A (x.ofLp j)‖, sq_nonneg ‖B (EuclideanSpace.single j 1)‖]
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

end TensorOps

section Tensor

variable {V : Type*} [DecidableEq V] {d : ℕ} {P : DirectedProblem V d}

/-- The draw average of tensor matrices on `𝔗₁ ⊕ 𝔗₂`, applied to a tensor, is the tensor of the
draw averages (independent trial groups). -/
theorem tableStep_tensor {𝔗₁ 𝔗₂ : PublicTable V d} {E κ : Type} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M₁ : TableMats V d 𝔗₁.k E)
    (M₂ : TableMats V d 𝔗₂.k (EuclideanSpace ℝ κ)) {t : ℕ} (w : Word d t) (ℓ : Letter d)
    (x : E) (y : EuclideanSpace ℝ κ) :
    tableStep P (𝔗₁.append 𝔗₂) (fun t p c ℓ o => tensorOp (M₁ t p c ℓ (fun i => o (Fin.castAdd 𝔗₂.k i)))
        (M₂ t p c ℓ (fun j => o (Fin.natAdd 𝔗₁.k j)))) w ℓ (tens x y) =
      tens (tableStep P 𝔗₁ M₁ w ℓ x) (tableStep P 𝔗₂ M₂ w ℓ y) := by
  rcases h : P.run w with _ | st
  · simp only [tableStep, h, ContinuousLinearMap.id_apply]
  · simp only [tableStep, h]
    rw [PublicTable.append_supp_eval]
    rw [ContinuousLinearMap.sum_apply]
    refine (sum_piFinset_append (m := 𝔗₁.k) (n := 𝔗₂.k) _ _ (fun T =>
      ((∏ i : Fin (𝔗₁.append 𝔗₂).k, ((𝔗₁.append 𝔗₂).law i t st.pred st.cur ℓ (T i) : ℝ)) •
        tensorOp (M₁ t st.pred st.cur ℓ (fun i => P.report w T (Fin.castAdd 𝔗₂.k i)))
          (M₂ t st.pred st.cur ℓ (fun j => P.report w T (Fin.natAdd 𝔗₁.k j)))) (tens x y))).trans ?_
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    rw [tens_sum_left]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [tens_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [PublicTable.prod_law_append, tensorOp_tens, smul_smul]
    simp only [DirectedProblem.report, Fin.append_left, Fin.append_right]
    rfl

/-- **TENSOR** (algorithm.md §2–§3): the pointwise product of a function of table gauge `N₁` on
`𝔗₁` and a function of monomial gauge `N₂` on `𝔗₂` has table gauge `N₁ N₂` on the concatenation
`𝔗₁.append 𝔗₂` (independent sets of trials; matrices `M₁(o₁) ⊗ M₂(o₂)` on `ℓ²(κ; E)`). -/
theorem InGaugeT.mul_mono {𝔗₁ 𝔗₂ : PublicTable V d} {N₁ N₂ : ℝ} {f m : Fn d}
    (hf : InGaugeT P 𝔗₁ N₁ f) (hm : InMonoGauge P 𝔗₂ N₂ m) :
    InGaugeT P (𝔗₁.append 𝔗₂) (N₁ * N₂) (fun t w => f t w * m t w) := by
  have hN₁ := hf.nonneg
  obtain ⟨ι, hι, c, g, hc, hg, hfg⟩ := hf
  obtain ⟨c₂, g₂, hc₂, ⟨κ, _, _, u₂, v₂, M₂, hu₂, hv₂, hM₂, hg₂⟩, hm⟩ := hm
  -- each product of readings is a reading
  have hprod : ∀ i, IsTableReading P (𝔗₁.append 𝔗₂) (fun t w => g i t w * g₂ t w) := by
    intro i
    obtain ⟨E, i1, i2, u, v, M, hu, hv, hM, hgi⟩ := hg i
    refine ⟨PiLp 2 (fun _ : κ => E), inferInstance, inferInstance, tens u u₂, tens v v₂,
      fun t p c ℓ o => tensorOp (M t p c ℓ (fun i => o (Fin.castAdd 𝔗₂.k i)))
        (M₂ t p c ℓ (fun j => o (Fin.natAdd 𝔗₁.k j))),
      ?_, ?_, fun t p c ℓ o => norm_tensorOp_le (hM _ _ _ _ _) (hM₂ _ _ _ _ _), fun t w => ?_⟩
    · rw [norm_tens]; nlinarith [norm_nonneg u, norm_nonneg u₂]
    · rw [norm_tens]; nlinarith [norm_nonneg v, norm_nonneg v₂]
    · have hagg : ∀ (t : ℕ) (w : Word d t), tableAgg P (𝔗₁.append 𝔗₂) (tens u u₂)
          (fun t p c ℓ o => tensorOp (M t p c ℓ (fun i => o (Fin.castAdd 𝔗₂.k i)))
            (M₂ t p c ℓ (fun j => o (Fin.natAdd 𝔗₁.k j)))) t w =
          tens (tableAgg P 𝔗₁ u M t w) (tableAgg P 𝔗₂ u₂ M₂ t w) := by
        intro t
        induction t with
        | zero => intro w; rfl
        | succ t ih =>
          intro w
          rw [tableAgg, ih, tableStep_tensor]
          rfl
      dsimp only
      rw [hgi, hg₂, hagg, inner_tens]
  refine ⟨ι, hι, fun i => c i * c₂, fun i => fun t w => g i t w * g₂ t w, ?_, hprod, fun t w => ?_⟩
  · calc ∑ i, |c i * c₂| = (∑ i, |c i|) * |c₂| := by rw [Finset.sum_mul]; simp [abs_mul]
      _ ≤ N₁ * N₂ := mul_le_mul hc hc₂ (abs_nonneg _) hN₁
  · dsimp only
    rw [hfg, hm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Tensor

end CritFPTAS
