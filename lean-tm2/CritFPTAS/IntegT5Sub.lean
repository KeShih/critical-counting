import CritFPTAS.IntegT5
import CritFPTAS.IntegT4Chain
import CritFPTAS.IntegT4KFac
import CritFPTAS.AHAssembly
import CritFPTAS.IntegT4MPSB

/-!
# Satisfiability of `CompressSpecT`, part 2: the sub-nodes of the real compression REAL

Design: `formalization/reports/I5-design.md` (§3, REAL sub-DAG).  Source: integration.md §5.

The real compression REAL (`IntegT5Nodes.compress_real`) inserts orthogonal projections `Π_j` of
the product's own space at the cuts `j = 0, 1, …` ("At cut `j`, include the orthogonal projections
already inserted at earlier cuts"), each chosen so that the discarded part `y(P) = (1−Π_j) x(P)` of
the prefix vectors has a small covariance ((I18)), and then expresses the projected product in an
orthonormal basis of the sum of the retained spaces ("Finally express the product in orthonormal
bases of the retained spaces").  The nodes here are the four ingredients:

* **INTW** `readFn_intertwine` (proved): data intertwined by a fixed operator have the same reading.
* **BASIS** `exists_small_basis` (proved): a reading whose endpoints and operators live in a
  subspace `W` is a reading of unit data on `EuclideanSpace ℝ (Fin (finrank W))` (orthonormal basis of
  `W`; "express the product in orthonormal bases of the retained spaces").
* **ETRUNC** `etrunc` (proved, from `I4.spectral_trunc`): for finitely many weighted vectors
  `x(P)` there is a subspace `W` with `finrank W · γ² ≤ ∑ μμ'⟨x,x'⟩²` such that every `e ⊥ W` has
  `∑ μ ⟨e, x⟩² ≤ γ ‖e‖²` (existence replaces the power iteration / trace drop of §5).
* **CUTSQ** `cut_sq_err` (proved): the (I18) bound of one cut, via (I14) with doubled trials.  A
  process `Y` evolving by the product's own table steps from cut `s` on has squared live norm at
  level `s + m` at most `(n+1)²(ε + ((n+2)/ε)^C γ)` once `∑ μμ' ⟨Y_s(P), Y_s(W)⟩² ≤ γ⁴`.
  Source: "The squared change in the final live second norm equals the integral with input
  `y(P) ⊗ y(P)` and suffix given by the tensor square test using two independent draws on the same
  path. Apply (I14) to that suffix with doubled trials. … `≤ ε + ((n+2)/ε)^{C'} γ^{1/4}`."
* **TELE** `echain_tele` (proved): the telescoping over the cuts of the E-space projected chain
  `echain` (Minkowski in the live level norm, `levelNorm_add_le`).

Also proved: `tabConst_double` (the doubled table `𝔗.append 𝔗` has constants
`(a, CJ + CJ, k₀ + k₀)`), `echain_zero`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CritFPTAS

namespace I5

variable {d : ℕ}

/-! ## INTW: intertwined data have the same reading (proved) -/

section Intertwine

variable {V : Type*} [DecidableEq V]
variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E']

theorem tableStep_intertwine (P : DirectedProblem V d) (𝔗 : PublicTable V d) (π : E' →L[ℝ] E)
    {M : TableMats V d 𝔗.k E} {M' : TableMats V d 𝔗.k E'}
    (hM : ∀ j p c ℓ o, π ∘L M' j p c ℓ o = M j p c ℓ o ∘L π) {t : ℕ} (w : Word d t)
    (ℓ : Letter d) (y : E') : π (tableStep P 𝔗 M' w ℓ y) = tableStep P 𝔗 M w ℓ (π y) := by
  unfold tableStep
  cases P.run w with
  | none => rfl
  | some st =>
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum,
      map_smul]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    exact congrArg (fun f : E' →L[ℝ] E => f y) (hM _ _ _ _ _)

theorem tableAgg_intertwine (P : DirectedProblem V d) (𝔗 : PublicTable V d) (π : E' →L[ℝ] E)
    {M : TableMats V d 𝔗.k E} {M' : TableMats V d 𝔗.k E'}
    (hM : ∀ j p c ℓ o, π ∘L M' j p c ℓ o = M j p c ℓ o ∘L π) {u : E} {u' : E'} (hu : π u' = u) :
    ∀ (t : ℕ) (w : Word d t), π (tableAgg P 𝔗 u' M' t w) = tableAgg P 𝔗 u M t w
  | 0, _ => hu
  | t + 1, w => by
    simp only [tableAgg]
    rw [tableStep_intertwine P 𝔗 π hM, tableAgg_intertwine P 𝔗 π hM hu t (Fin.tail w)]

/-- **INTW (proved): intertwined key-space data have the same reading.** -/
theorem readFn_intertwine (P : DirectedProblem V d) (𝔗 : PublicTable V d) (π : E' →L[ℝ] E)
    {M : TKey V d → E →L[ℝ] E} {M' : TKey V d → E' →L[ℝ] E'}
    (hM : ∀ κ, π ∘L M' κ = M κ ∘L π) {u v : E} {u' v' : E'} (hu : π u' = u)
    (hv : ∀ y, ⟪v', y⟫ = ⟪v, π y⟫) : readFn P 𝔗 u' v' M' = readFn P 𝔗 u v M := by
  funext t w
  unfold readFn
  rw [hv, tableAgg_intertwine P 𝔗 π (M := toTM M 𝔗.k) (M' := toTM M' 𝔗.k)
    (fun j p c ℓ o => hM _) hu t w]

end Intertwine

/-! ## BASIS: a reading inside a subspace is a reading on `Fin (finrank W)` (proved) -/

section Basis

variable {V : Type} [DecidableEq V]

/-- **BASIS (proved).**  integration.md §5: "Finally express the product in orthonormal bases of
the retained spaces."  If the endpoints lie in `W` and every key operator maps into `W`, the
reading is that of unit data on `EuclideanSpace ℝ (Fin (finrank W))` (the operators `U* M U` for the
isometry `U` of an orthonormal basis of `W`). -/
theorem exists_small_basis {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {u v : EuclideanSpace ℝ (Fin r)}
    {M : TKey V d → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hU : UnitData u v M) (hu : u ∈ W) (hv : v ∈ W) (hM : ∀ κ x, M κ x ∈ W) :
    ∃ (D : ℕ) (u' v' : EuclideanSpace ℝ (Fin D))
      (M' : TKey V d → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)),
      D = Module.finrank ℝ W ∧ UnitData u' v' M' ∧
      ∀ (P : DirectedProblem V d) (𝔗 : PublicTable V d),
        readFn P 𝔗 u' v' M' = readFn P 𝔗 u v M := by
  classical
  let b := stdOrthonormalBasis ℝ W
  let U : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).toContinuousLinearMap
  let Ut : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    b.repr.toLinearIsometry.toContinuousLinearMap ∘L W.orthogonalProjectionOnto
  have hU_apply : ∀ y, U y = (b.repr.symm y : EuclideanSpace ℝ (Fin r)) := fun y => rfl
  have hUt_apply : ∀ x, Ut x = b.repr (W.orthogonalProjectionOnto x) := fun x => rfl
  have hUUt : ∀ x ∈ W, U (Ut x) = x := by
    intro x hx
    rw [hU_apply, hUt_apply, LinearIsometryEquiv.symm_apply_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
  have hUn : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [hU_apply, one_mul]
    show ‖((b.repr.symm y : W) : EuclideanSpace ℝ (Fin r))‖ ≤ ‖y‖
    have h1 : ‖((b.repr.symm y : W) : EuclideanSpace ℝ (Fin r))‖ = ‖(b.repr.symm y : W)‖ := rfl
    rw [h1, LinearIsometryEquiv.norm_map]
  have hUtn : ‖Ut‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hUt_apply, LinearIsometryEquiv.norm_map, one_mul]
    exact W.norm_orthogonalProjectionOnto_apply_le x
  have hUtle : ∀ x, ‖Ut x‖ ≤ ‖x‖ := fun x => by
    calc ‖Ut x‖ ≤ ‖Ut‖ * ‖x‖ := Ut.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hUtn (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  refine ⟨Module.finrank ℝ W, Ut u, Ut v, fun κ => Ut ∘L M κ ∘L U, rfl,
    ⟨(hUtle u).trans hU.1, (hUtle v).trans hU.2.1, fun κ => ?_⟩, fun P 𝔗 => ?_⟩
  · calc ‖Ut ∘L M κ ∘L U‖ ≤ ‖Ut‖ * (‖M κ‖ * ‖U‖) :=
          (Ut.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((M κ).opNorm_comp_le U)
            (norm_nonneg _))
      _ ≤ 1 * (1 * 1) := by
          gcongr
          exact hU.2.2 κ
      _ = 1 := by norm_num
  · refine readFn_intertwine P 𝔗 U (fun κ => ?_) (hUUt u hu) (fun y => ?_)
    · ext1 y
      simp only [ContinuousLinearMap.comp_apply]
      exact hUUt _ (hM κ _)
    · rw [hUt_apply, hU_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩]
      conv_lhs => rw [← b.repr.apply_symm_apply y]
      rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]

end Basis

/-! ## ETRUNC: spectral truncation in the product's own space (proved) -/

section Trunc

/-- **ETRUNC (proved, from `I4.spectral_trunc`).**  For weights `μ ≥ 0` on a finite set and
vectors `x(P) ∈ ℝ^r`, and `γ > 0`, there is a subspace `W` (the retained space) with
`finrank W · γ² ≤ ∑_{P,P'} μμ' ⟨x(P), x(P')⟩²` such that every direction `e ⊥ W` carries
`∑_P μ ⟨e, x(P)⟩² ≤ γ ‖e‖²`, i.e. the discarded covariance `(1−Π) Cov (1−Π)` has operator norm
`≤ γ` ((I18); "If no such column remains, `Q = R` satisfies (I18)").  The kept directions are
`∑_P μ(P) φ_k(P) x(P)` for the `L²(μ)` eigenfunctions `φ_k` of the Gram kernel with eigenvalue
`> γ`. -/
theorem etrunc {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (x : ι → EuclideanSpace ℝ (Fin r)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin r)),
      (Module.finrank ℝ W : ℝ) * γ ^ 2 ≤ ∑ p, ∑ p', μ p * μ p' * ⟪x p, x p'⟫ ^ 2 ∧
      ∀ e ∈ Wᗮ, ∑ p, μ p * ⟪e, x p⟫ ^ 2 ≤ γ * ‖e‖ ^ 2 := by
  classical
  obtain ⟨m, φ, hcount, -, hres⟩ :=
    I4.spectral_trunc μ hμ (fun (i : Fin r) (p : ι) => x p i) hγ
  set w : Fin m → EuclideanSpace ℝ (Fin r) := fun k => ∑ p', (μ p' * φ k p') • x p' with hw
  refine ⟨Submodule.span ℝ (Set.range w), ?_, ?_⟩
  · have hK : ∀ p p', ∑ i, x p i * x p' i = ⟪x p, x p'⟫ := fun p p' => (I4.euc_inner _ _).symm
    simp only [hK] at hcount
    have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤ m := by
      have := finrank_range_le_card (R := ℝ) w
      simpa [Set.finrank] using this
    have hfr' : (Module.finrank ℝ (Submodule.span ℝ (Set.range w)) : ℝ) ≤ m := by
      exact_mod_cast hfr
    nlinarith [sq_nonneg γ]
  · intro e he
    have h0 : ∀ k, ∑ p', μ p' * φ k p' * ⟪e, x p'⟫ = 0 := by
      intro k
      have hwk : w k ∈ Submodule.span ℝ (Set.range w) := Submodule.subset_span ⟨k, rfl⟩
      have h1 := Submodule.inner_right_of_mem_orthogonal hwk he
      rw [real_inner_comm, hw, inner_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [inner_smul_right]
    have hz := hres (fun i => e i)
    have hE : ∀ p, ∑ i, e i * x p i = ⟪e, x p⟫ := fun p => (I4.euc_inner _ _).symm
    simp only [hE, h0, mul_zero, Finset.sum_const_zero, sub_zero] at hz
    have hn : ∑ i, e i ^ 2 = ‖e‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq e).symm
    rw [hn] at hz
    exact hz

end Trunc

/-! ## The doubled table -/

/-- **The doubled table has fixed constants** `(a, CJ + CJ, k₀ + k₀)` (proved). -/
theorem tabConst_double {V : Type*} [Fintype V] [DecidableEq V] {a CJ : ℝ} {k₀ : ℕ}
    {𝔗 : PublicTable V d} (h : TabConst a CJ k₀ 𝔗) :
    TabConst a (CJ + CJ) (k₀ + k₀) (𝔗.append 𝔗) := by
  obtain ⟨hk, J, hJ, hA⟩ := h
  refine ⟨?_, _, RowColBounded_add hJ hJ, PublicTable.A2_append _ _ hA hA⟩
  show 𝔗.k + 𝔗.k ≤ k₀ + k₀
  omega

/-! ## Helpers for CUTSQ (proved): tensor squares, `‖b(P)‖ ≤ 1`, the split up to the horizon,
the projected part at one dart -/

section CutHelpers

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_tmix_tmix {r : ℕ} (y y' : EuclideanSpace ℝ (Fin r)) (z z' : E) :
    ⟪I4.tmix y z, I4.tmix y' z'⟫ = ⟪y, y'⟫ * ⟪z, z'⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [I4.tmix, PiLp.toLp_apply, real_inner_smul_left, real_inner_smul_right]
  simp
  ring

theorem norm_tmix {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) (z : E) :
    ‖I4.tmix y z‖ = ‖y‖ * ‖z‖ := by
  have h := inner_tmix_tmix y y z z
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).1 h

variable {V : Type} [Fintype V] [DecidableEq V]

theorem norm_sufProd_le (P : DirectedProblem V d) (𝔗 : PublicTable V d) {M : TableMats V d 𝔗.k E}
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {j : ℕ} :
    ∀ {m : ℕ} (w : Word d (j + m)), ‖I14.sufProd P 𝔗 M w‖ ≤ 1
  | 0, _ => ContinuousLinearMap.norm_id_le
  | m + 1, w => by
    show ‖tableStep P 𝔗 M (Fin.tail w) (w 0) ∘L I14.sufProd P 𝔗 M (m := m) (Fin.tail w)‖ ≤ 1
    calc _ ≤ ‖tableStep P 𝔗 M (Fin.tail w) (w 0)‖ * ‖I14.sufProd P 𝔗 M (m := m) (Fin.tail w)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (tableStep_norm_le P 𝔗 hM _ _) (norm_sufProd_le P 𝔗 hM _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `‖b(P)‖ ≤ 1` for contractions and a unit terminal vector. -/
theorem norm_contVec_le (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    [CompleteSpace E] {M : TableMats V d 𝔗.k E} (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) {v : E}
    (hv : ‖v‖ ≤ 1) (j m : ℕ) (p : Word d j) : ‖I14.contVec P 𝔗 M v j m p‖ ≤ 1 := by
  classical
  unfold I14.contVec
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _q : Word d m, mass d m := Finset.sum_le_sum fun q _ => ?_
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I4.card_word_mass hd]
  have hx : ‖ContinuousLinearMap.adjoint (I14.sufProd P 𝔗 M (I14.joinW q p)) v‖ ≤ 1 := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint (I14.sufProd P 𝔗 M (I14.joinW q p))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖I14.sufProd P 𝔗 M (I14.joinW q p)‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_le_mul (norm_sufProd_le P 𝔗 hM _) hv (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm : 0 ≤ mass d m := by unfold mass; positivity
  rw [norm_smul]
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg hm]
    calc mass d m * _ ≤ mass d m * 1 := mul_le_mul_of_nonneg_left hx hm
      _ = mass d m := mul_one _
  · rw [norm_zero, zero_mul]; exact hm

/-- `proc_eq_sufProd` with the step hypothesis only up to the horizon. -/
theorem proc_eq_sufProd_lt (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k E) (D : (t : ℕ) → Word d t → E) (s m₀ : ℕ)
    (hD : ∀ t, s ≤ t → t < s + m₀ → ∀ w : Word d (t + 1),
      D (t + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D t (Fin.tail w))) :
    ∀ (m : ℕ), m ≤ m₀ → ∀ (w : Word d (s + m)),
      D (s + m) w = I14.sufProd P 𝔗 M w (D s (I14.prefixW w))
  | 0, _, _ => rfl
  | m + 1, hm, w => by
    have h1 : D (s + m + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D (s + m) (Fin.tail w)) :=
      hD (s + m) (by omega) (by omega) w
    refine h1.trans ?_
    rw [proc_eq_sufProd_lt P 𝔗 M D s m₀ hD m (by omega) (Fin.tail w)]
    rfl

open Classical in
/-- `I4.split_gen` with the step hypothesis only up to the horizon `s + m`. -/
theorem split_gen_lt (P : DirectedProblem V d) (𝔗 : PublicTable V d) [CompleteSpace E]
    (M : TableMats V d 𝔗.k E) (v : E) (D : (t : ℕ) → Word d t → E) (s m : ℕ)
    (hD : ∀ t, s ≤ t → t < s + m → ∀ w : Word d (t + 1),
      D (t + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (D t (Fin.tail w))) :
    ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) * ⟪v, D (s + m) w⟫ =
      ∑ p : Word d s, (if P.live p then mass d s else 0) *
        ⟪I14.contVec P 𝔗 M v s m p, D s p⟫ := by
  rw [I14.sum_joinW, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold I14.contVec
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    proc_eq_sufProd_lt P 𝔗 M D s m hD m le_rfl, I14.prefixW_joinW, RCLike.conj_to_real]
  by_cases hq : P.live (I14.joinW q p)
  · have hp := I14.live_of_live_joinW P q p hq
    rw [if_pos hq, if_pos hq, if_pos hp, I14.mass_add]
    ring
  · rw [if_neg hq, if_neg hq]
    ring

end CutHelpers

section DartBound

variable {ι : Type*} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `∑ μ |φ| ≤ 1` for a unit function of `L²(μ)` and `∑ μ ≤ 1`. -/
theorem sum_mul_abs_le_one (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hμ1 : ∑ p, μ p ≤ 1) (φ : ι → ℝ)
    (hφ : ∑ p, μ p * φ p * φ p = 1) : ∑ p, μ p * |φ p| ≤ 1 := by
  calc ∑ p, μ p * |φ p|
      = ∑ p, Real.sqrt (μ p) * (Real.sqrt (μ p) * |φ p|) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hμ p)]
    _ ≤ Real.sqrt (∑ p, Real.sqrt (μ p) ^ 2) *
        Real.sqrt (∑ p, (Real.sqrt (μ p) * |φ p|) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ 1 * 1 := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) zero_le_one
        · rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
          refine Real.sqrt_le_sqrt ?_
          simp only [Real.sq_sqrt (hμ _)]
          exact hμ1
        · rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
          refine Real.sqrt_le_sqrt (le_of_eq ?_)
          rw [← hφ]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_pow, Real.sq_sqrt (hμ _), sq_abs]
          ring
    _ = 1 := one_mul 1

/-- The coefficient `∑_p μ φ(p) X(p)` of the tensor squares is small when the second moment of the
discarded vectors is small: `‖∑ μ φ X‖² ≤ (∑∑ νν'⟨y,y'⟩²)^{1/2}` (Cauchy–Schwarz over pairs). -/
theorem norm_coef_le (μ ν : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hμν : ∀ p, μ p ≤ ν p) (φ : ι → ℝ)
    (hφ : ∑ p, μ p * φ p * φ p = 1) (y : ι → E) (hy : ∀ p, ‖y p‖ ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hΓ : ∑ p, ∑ p', ν p * ν p' * ⟪y p, y p'⟫ ^ 2 ≤ γ ^ 4) (X : ι → F)
    (hX : ∀ p p', ⟪X p, X p'⟫ = ⟪y p, y p'⟫ ^ 2) :
    ‖∑ p, (μ p * φ p) • X p‖ ≤ γ := by
  set c := ∑ p, (μ p * φ p) • X p with hc
  have hg0 : ∀ p p', 0 ≤ ⟪y p, y p'⟫ ^ 2 := fun p p' => sq_nonneg _
  have hg1 : ∀ p p', ⟪y p, y p'⟫ ^ 2 ≤ 1 := by
    intro p p'
    have h1 : |⟪y p, y p'⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
      (by nlinarith [hy p, hy p', norm_nonneg (y p), norm_nonneg (y p')])
    have := sq_le_one_iff_abs_le_one (⟪y p, y p'⟫) |>.2 h1
    exact this
  have hsq : ‖c‖ ^ 2 = ∑ p, ∑ p', (Real.sqrt (μ p * μ p') * (φ p * φ p')) *
      (Real.sqrt (μ p * μ p') * ⟪y p, y p'⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, hc, sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [inner_sum, inner_smul_left, RCLike.conj_to_real, inner_smul_right, hX]
    refine Finset.sum_congr rfl fun p' _ => ?_
    have : Real.sqrt (μ p * μ p') * Real.sqrt (μ p * μ p') = μ p * μ p' :=
      Real.mul_self_sqrt (mul_nonneg (hμ p) (hμ p'))
    calc _ = (μ p * μ p') * (φ p * φ p') * ⟪y p, y p'⟫ ^ 2 := by ring
      _ = (Real.sqrt (μ p * μ p') * Real.sqrt (μ p * μ p')) * (φ p * φ p') *
          ⟪y p, y p'⟫ ^ 2 := by rw [this]
      _ = _ := by ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι × ι))
    (fun x => Real.sqrt (μ x.1 * μ x.2) * (φ x.1 * φ x.2))
    (fun x => Real.sqrt (μ x.1 * μ x.2) * ⟪y x.1, y x.2⟫ ^ 2)
  simp only [Finset.univ_product_univ.symm, Finset.sum_product] at hCS
  have h1 : ∑ p, ∑ p', (Real.sqrt (μ p * μ p') * (φ p * φ p')) ^ 2 = 1 := by
    have e : ∀ p p', (Real.sqrt (μ p * μ p') * (φ p * φ p')) ^ 2 =
        (μ p * φ p * φ p) * (μ p' * φ p' * φ p') := by
      intro p p'
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ p) (hμ p'))]
      ring
    simp only [e, ← Finset.mul_sum, hφ, mul_one]
  have h2 : ∑ p, ∑ p', (Real.sqrt (μ p * μ p') * ⟪y p, y p'⟫ ^ 2) ^ 2 ≤ γ ^ 4 := by
    refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_) hΓ
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hμ p) (hμ p'))]
    have e1 : (⟪y p, y p'⟫ ^ 2) ^ 2 ≤ ⟪y p, y p'⟫ ^ 2 := by
      have := hg1 p p'
      have := hg0 p p'
      nlinarith
    have e2 : μ p * μ p' ≤ ν p * ν p' :=
      mul_le_mul (hμν p) (hμν p') (hμ p') ((hμ p).trans (hμν p))
    calc μ p * μ p' * (⟪y p, y p'⟫ ^ 2) ^ 2 ≤ μ p * μ p' * ⟪y p, y p'⟫ ^ 2 :=
          mul_le_mul_of_nonneg_left e1 (mul_nonneg (hμ p) (hμ p'))
      _ ≤ ν p * ν p' * ⟪y p, y p'⟫ ^ 2 := mul_le_mul_of_nonneg_right e2 (hg0 p p')
  rw [h1, Real.sqrt_one, one_mul] at hCS
  have h3 : Real.sqrt (∑ p, ∑ p', (Real.sqrt (μ p * μ p') * ⟪y p, y p'⟫ ^ 2) ^ 2) ≤ γ ^ 2 := by
    rw [show γ ^ 2 = Real.sqrt (γ ^ 4) by
      rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt h2
  have hc2 : ‖c‖ ^ 2 ≤ γ ^ 2 := by rw [hsq]; exact hCS.trans h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hγ two_ne_zero).1 hc2

/-- **The projected part at one dart**: `|∑ μ ⟨b, Π X⟩| ≤ #φ · γ`. -/
theorem abs_sum_inner_proj_le (μ ν : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hμν : ∀ p, μ p ≤ ν p)
    (hμ1 : ∑ p, μ p ≤ 1) {mφ : ℕ} (φ : Fin mφ → ι → ℝ)
    (hφ : ∀ k, ∑ p, μ p * φ k p * φ k p = 1) (b : ι → F) (hb : ∀ p, ‖b p‖ ≤ 1)
    (y : ι → E) (hy : ∀ p, ‖y p‖ ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ)
    (hΓ : ∑ p, ∑ p', ν p * ν p' * ⟪y p, y p'⟫ ^ 2 ≤ γ ^ 4) (X : ι → F)
    (hX : ∀ p p', ⟪X p, X p'⟫ = ⟪y p, y p'⟫ ^ 2) :
    |∑ p, μ p * ⟪b p, ∑ k, φ k p • ∑ p', (μ p' * φ k p') • X p'⟫| ≤ mφ * γ := by
  set c : Fin mφ → F := fun k => ∑ p', (μ p' * φ k p') • X p' with hc
  have e : ∑ p, μ p * ⟪b p, ∑ k, φ k p • c k⟫ = ∑ k, ⟪∑ p, (μ p * φ k p) • b p, c k⟫ := by
    have e1 : ∀ p, μ p * ⟪b p, ∑ k, φ k p • c k⟫ = ∑ k, (μ p * φ k p) * ⟪b p, c k⟫ := by
      intro p
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, mul_assoc]
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
  show |∑ p, μ p * ⟪b p, ∑ k, φ k p • c k⟫| ≤ mφ * γ
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |⟪∑ p, (μ p * φ k p) • b p, c k⟫| ≤ ∑ _k : Fin mφ, 1 * γ :=
        Finset.sum_le_sum fun k _ => by
          refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_
            (norm_coef_le μ ν hμ hμν (φ k) (hφ k) y hy hγ hΓ X hX) (norm_nonneg _) zero_le_one)
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
            (sum_mul_abs_le_one μ hμ hμ1 (φ k) (hφ k)))
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ p)]
          calc μ p * |φ k p| * ‖b p‖ ≤ μ p * |φ k p| * 1 :=
                mul_le_mul_of_nonneg_left (hb p) (mul_nonneg (hμ p) (abs_nonneg _))
            _ = μ p * |φ k p| := mul_one _
    _ = mφ * γ := by simp

end DartBound

/-! ## CUTSQ: the (I18) bound of one cut (proved) -/

section Cut

open Classical in
/-- **CUTSQ — the error of one cut in the live second norm** (integration.md §5, (I18)).

Source: "If a subspace is discarded with orthogonal projection `Q`, let `y(P)=Qx(P)` and suppose
`‖E_{μ_j} y(P)y(P)^⊤‖ ≤ γ`. The squared change in the final live second norm equals the integral
with input `y(P) ⊗ y(P)` and suffix given by the tensor square test using two independent draws on
the same path. Apply (I14) to that suffix with doubled trials. At one dart use Cauchy–Schwarz to
bound this integral by `ε + ((n+2)/ε)^C (∬ K(P,W)|⟨y(P),y(W)⟩|² dμ_j dμ_j)^{1/2} ≤ ε +
((n+2)/ε)^{C'} γ^{1/4}`. … Restrictions to a dart preserve those bounds by positivity."

Formal reading.  The constants `(a, CJ, k₀)` come first, then `C`; then the problem, the table
with these constants, a rational contraction product `A` of any width `r` (the suffix is the
**given** product, as in the source's order of insertion "starting from the input side"), a unit
terminal vector `v`, a cut `s` and **any** process `Y` that evolves by the table steps of `A` from
cut `s` on, with `‖Y_s(P)‖ ≤ 1` (in the application `Y_s = (1 − Π_s) x(P)`).  If the kernel-free
second moment `Γ = ∑_{P,P'} μ_s(P) μ_s(P') ⟨Y_s(P), Y_s(P')⟩²` (`= ‖E y yᵀ‖²_HS`, which is
`≤ γ' · tr` when `‖E y yᵀ‖ ≤ γ'`) is at most `γ⁴`, then the squared live norm of `⟨v, Y⟩` at every
level `s + m` is at most `(n+1)²(ε + ((n+2)/ε)^C γ)`.  (`(n+1)²` bounds the number of darts;
`γ⁴` in place of the source's `γ` absorbs the fourth root.)

Proof plan (I5-design.md §3, CUTSQ): doubled table `𝔗₂ = 𝔗.append 𝔗` (`tabConst_double`),
joint operators `I4.jops 𝔗.k (s+m) AR (ratOp ∘ A)` with `AR j p c ℓ L = A (j,p,c,ℓ,L)` (norm `≤ 1`,
`I4.norm_tensorOp_le`), terminal vector `I4.tmix v v`; the doubled process `tmix (Y t) (Y t)`
evolves by joint steps (`I4.tableStep_joint`), and `⟪tmix v v, tmix y y⟫ = ⟪v, y⟫²`; `I4.split_gen`
on `𝔗₂` turns the left side into `∑_δ ∑_P dartMass_δ ⟪b₂(P), tmix (Y_s P) (Y_s P)⟫`
(`I4.liveMass_eq_sum_dartMass`); at each dart `I4.subspace_exists` (constants
`(a, CJ+CJ, k₀+k₀)`, accuracy `ε`) bounds the part off `span φ` by `ε`, and the part on `span φ` by
`#φ · max_k ‖∑ μ_δ φ_k b₂‖ ‖∑ μ_δ φ_k tmix y y‖ ≤ ((n+2)/ε)^C · 1 · Γ^{1/4}` (Cauchy–Schwarz
twice, `‖b₂‖ ≤ 1`, `|⟨y,y'⟩| ≤ 1`). -/
theorem cut_sq_err (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (r : ℕ) (A : TKey V d → Matrix (Fin r) (Fin r) ℚ), (∀ κ, IsContrQ (A κ)) →
      ∀ (v : EuclideanSpace ℝ (Fin r)), ‖v‖ ≤ 1 →
      ∀ (s : ℕ) (Y : (t : ℕ) → Word d t → EuclideanSpace ℝ (Fin r)),
        (∀ t, s ≤ t → ∀ w : Word d (t + 1),
          Y (t + 1) w = tableStep P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) (Fin.tail w) (w 0)
            (Y t (Fin.tail w))) →
        (∀ p, ‖Y s p‖ ≤ 1) →
        ∀ (ε γ : ℝ), 0 < ε → ε ≤ 1 → 0 ≤ γ →
        ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
            (if P.live p' then mass d s else 0) * ⟪Y s p, Y s p'⟫ ^ 2 ≤ γ ^ 4 →
        ∀ m : ℕ, ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
            ⟪v, Y (s + m) w⟫ ^ 2 ≤
          ((Fintype.card V : ℝ) + 1) ^ 2 *
            (ε + (((Fintype.card V : ℝ) + 2) / ε) ^ C * γ) := by
  obtain ⟨C, hSUB⟩ := I4.subspace_exists hd a (CJ + CJ) (k₀ + k₀) ha (by linarith)
  refine ⟨C, fun V _ _ P 𝔗 htc r A hA v hv s Y hY hY1 ε γ hε hε1 hγ hΓ m => ?_⟩
  have hd1 : 1 ≤ d := by omega
  set n := Fintype.card V with hn
  set Mκ : TKey V d → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun κ => ratOp (A κ) with hMκ
  set AR : I4.KMats V d r := fun j p c ℓ L => A (j, p, c, ℓ, L) with hAR
  set M₂ : TableMats V d (𝔗.append 𝔗).k (I4.TSp (EuclideanSpace ℝ (Fin r)) r) :=
    toTM (I4.jops 𝔗.k (s + m) AR Mκ) (𝔗.append 𝔗).k with hM₂
  set v₂ : I4.TSp (EuclideanSpace ℝ (Fin r)) r := I4.tmix v v with hv₂
  set D₂ : (t : ℕ) → Word d t → I4.TSp (EuclideanSpace ℝ (Fin r)) r :=
    fun t w => I4.tmix (Y t w) (Y t w) with hD₂
  have hM₂n : ∀ t p c ℓ o, ‖M₂ t p c ℓ o‖ ≤ 1 := by
    intro t p c ℓ o
    simp only [hM₂, toTM, I4.jops]
    refine I4.norm_tensorOp_le ?_ (hA _)
    split_ifs
    · exact (hA _).norm_le
    · exact ContinuousLinearMap.norm_id_le
  have hv₂n : ‖v₂‖ ≤ 1 := by
    rw [hv₂, norm_tmix]; nlinarith [norm_nonneg v]
  have hstep : ∀ t, s ≤ t → t < s + m → ∀ w : Word d (t + 1),
      D₂ (t + 1) w = tableStep P (𝔗.append 𝔗) M₂ (Fin.tail w) (w 0) (D₂ t (Fin.tail w)) := by
    intro t hs ht w
    simp only [hD₂, hM₂]
    rw [I4.tableStep_joint P 𝔗 𝔗 (s + m) AR Mκ (Fin.tail w) (w 0)]
    have hMU : tableStep P 𝔗 (toTM (I4.MU Mκ (s + m)) 𝔗.k) (Fin.tail w) (w 0) =
        tableStep P 𝔗 (toTM Mκ 𝔗.k) (Fin.tail w) (w 0) :=
      I4.tableStep_congr_time P 𝔗 (fun p c ℓ o => by simp [toTM, I4.MU, ht]) _ _
    have hK : I4.kMatsE (k := 𝔗.k) AR = toTM Mκ 𝔗.k := rfl
    rw [hMU, hK, ← hY t hs w]
  have hL : ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
        ⟪v, Y (s + m) w⟫ ^ 2 =
      ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) * ⟪v₂, D₂ (s + m) w⟫ := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hv₂, hD₂, inner_tmix_tmix, sq]
  rw [hL, split_gen_lt P (𝔗.append 𝔗) M₂ v₂ D₂ s m hstep]
  set b₂ := I14.contVec P (𝔗.append 𝔗) M₂ v₂ s m with hb₂
  have hb₂n : ∀ p, ‖b₂ p‖ ≤ 1 := fun p => norm_contVec_le hd1 P (𝔗.append 𝔗) hM₂n hv₂n s m p
  set X : Word d s → I4.TSp (EuclideanSpace ℝ (Fin r)) r := D₂ s with hX
  have hXX : ∀ p p', ⟪X p, X p'⟫ = ⟪Y s p, Y s p'⟫ ^ 2 := by
    intro p p'; simp only [hX, hD₂, inner_tmix_tmix, sq]
  have hXn : ∀ p, ‖X p‖ ≤ 1 := by
    intro p; simp only [hX, hD₂, norm_tmix]; nlinarith [hY1 p, norm_nonneg (Y s p)]
  have hdarts : ∑ p : Word d s, (if P.live p then mass d s else 0) * ⟪b₂ p, X p⟫ =
      ∑ δ : Option V × V, ∑ p, I4.dartMass P δ p * ⟪b₂ p, X p⟫ := by
    simp only [I4.liveMass_eq_sum_dartMass P, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hdarts]
  set K := (((n : ℝ) + 2) / ε) ^ C with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hper : ∀ δ : Option V × V, ∑ p, I4.dartMass P δ p * ⟪b₂ p, X p⟫ ≤ ε + K * γ := by
    intro δ
    obtain ⟨mφ, φ, hcount, hortho, hsub⟩ := hSUB V P s δ ε hε hε1
    have h1 := hsub (𝔗.append 𝔗) (tabConst_double htc) (I4.TSp (EuclideanSpace ℝ (Fin r)) r)
      M₂ v₂ hM₂n hv₂n m X
    have hμ := I4.dartMass_nonneg P δ (j := s)
    have hμ1 := I4.sum_dartMass_le P hd1 (t := s) δ
    have hμν : ∀ p : Word d s, I4.dartMass P δ p ≤ (if P.live p then mass d s else 0) := by
      intro p
      rw [I4.liveMass_eq_sum_dartMass P]
      exact Finset.single_le_sum (f := fun δ' => I4.dartMass P δ' p)
        (fun δ' _ => I4.dartMass_nonneg P δ' p) (Finset.mem_univ δ)
    have hsq : Real.sqrt (∑ p, I4.dartMass P δ p * ‖X p‖ ^ 2) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      refine Real.sqrt_le_sqrt (le_trans (Finset.sum_le_sum fun p _ => ?_) hμ1)
      have : ‖X p‖ ^ 2 ≤ 1 := by nlinarith [hXn p, norm_nonneg (X p)]
      calc I4.dartMass P δ p * ‖X p‖ ^ 2 ≤ I4.dartMass P δ p * 1 :=
            mul_le_mul_of_nonneg_left this (hμ p)
        _ = I4.dartMass P δ p := mul_one _
    have h2 := abs_sum_inner_proj_le (I4.dartMass P δ) (fun p => if P.live p then mass d s else 0)
      hμ hμν hμ1 φ (fun k => by simpa using hortho k k) b₂ hb₂n (Y s) hY1 hγ hΓ X hXX
    have e : ∑ p, I4.dartMass P δ p * ⟪b₂ p, X p⟫ =
        ∑ p, I4.dartMass P δ p * ⟪b₂ p, X p - I4.wProj P δ φ X p⟫ +
        ∑ p, I4.dartMass P δ p * ⟪b₂ p, I4.wProj P δ φ X p⟫ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_add, ← inner_add_right, sub_add_cancel]
    have hm : (mφ : ℝ) * γ ≤ K * γ := mul_le_mul_of_nonneg_right hcount hγ
    have h1' : |∑ p, I4.dartMass P δ p * ⟪b₂ p, X p - I4.wProj P δ φ X p⟫| ≤ ε :=
      h1.trans (by nlinarith [Real.sqrt_nonneg (∑ p, I4.dartMass P δ p * ‖X p‖ ^ 2)])
    rw [e]
    have h2' : |∑ p, I4.dartMass P δ p * ⟪b₂ p, I4.wProj P δ φ X p⟫| ≤ mφ * γ := h2
    linarith [le_abs_self (∑ p, I4.dartMass P δ p * ⟪b₂ p, X p - I4.wProj P δ φ X p⟫),
      le_abs_self (∑ p, I4.dartMass P δ p * ⟪b₂ p, I4.wProj P δ φ X p⟫)]
  calc ∑ δ : Option V × V, ∑ p, I4.dartMass P δ p * ⟪b₂ p, X p⟫
      ≤ ∑ _δ : Option V × V, (ε + K * γ) := Finset.sum_le_sum fun δ _ => hper δ
    _ = ((n : ℝ) + 1) * n * (ε + K * γ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_option]
        push_cast
        ring
    _ ≤ ((n : ℝ) + 1) ^ 2 * (ε + K * γ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

end Cut

/-! ## The E-space projected chain and TELE -/

section EChain

variable {V : Type} [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The chain with projections `Pr j` of the product's own space at the cuts `j < s`** (no
projection from cut `s` on).  `echain … 0 = tableAgg` (`echain_zero`). -/
noncomputable def echain (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k E) (Pr : ℕ → E →L[ℝ] E) (u : E) (s : ℕ) : (t : ℕ) → Word d t → E
  | 0 => fun _ => if 0 < s then Pr 0 u else u
  | t + 1 => fun w => (if t + 1 < s then Pr (t + 1) else ContinuousLinearMap.id ℝ E)
      (tableStep P 𝔗 M (Fin.tail w) (w 0) (echain P 𝔗 M Pr u s t (Fin.tail w)))

/-- With no projected cut the chain is the aggregate of the reading. -/
theorem echain_zero (P : DirectedProblem V d) (𝔗 : PublicTable V d) (M : TableMats V d 𝔗.k E)
    (Pr : ℕ → E →L[ℝ] E) (u : E) : ∀ (t : ℕ), echain P 𝔗 M Pr u 0 t = tableAgg P 𝔗 u M t
  | 0 => by funext w; simp [echain, tableAgg]
  | t + 1 => by
    funext w
    simp only [echain, Nat.not_lt_zero, if_false, tableAgg]
    rw [echain_zero P 𝔗 M Pr u t]
    rfl

open Classical in
/-- **TELE (proved): telescoping over the cuts.**  If the change of the reading at level `t`
caused by the projection at cut `s` has squared live norm `≤ e_s²` for every `s < t`, then the
reading of `(u, v, M)` and the reading through the chain projected at all cuts `< t` differ by at
most `∑_{s<t} e_s` in the live level-`t` norm (integration.md §5: "Summing over darts and choosing
`ε` then `γ` sufficiently small … gives at most `η/(2(t+1))` change in norm per cut"). -/
theorem echain_tele (hd : 2 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k E) (Pr : ℕ → E →L[ℝ] E) (u v : E) (t : ℕ) (e : ℕ → ℝ)
    (he0 : ∀ s, 0 ≤ e s)
    (he : ∀ s < t, ∑ w : Word d t, (if P.live w then mass d t else 0) *
      ⟪v, echain P 𝔗 M Pr u s t w - echain P 𝔗 M Pr u (s + 1) t w⟫ ^ 2 ≤ e s ^ 2) :
    (P.toTree hd).levelNormSq (fun t' w => ⟪v, tableAgg P 𝔗 u M t' w⟫ -
      ⟪v, echain P 𝔗 M Pr u t t' w⟫) t ≤ (∑ s ∈ Finset.range t, e s) ^ 2 := by
  set T := P.toTree hd with hT
  set f : ℕ → Fn d := fun s t' w => ⟪v, echain P 𝔗 M Pr u s t' w⟫ with hf
  have hlns : ∀ F : Fn d, T.levelNormSq F t =
      ∑ w : Word d t, (if P.live w then mass d t else 0) * F t w ^ 2 := by
    intro F
    unfold DeletionTree.levelNormSq
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : P.live w
    · have h' : T.live w := h
      rw [if_pos h', if_pos h]
    · have h' : ¬ T.live w := h
      rw [if_neg h', if_neg h, zero_mul]
  have hstep : ∀ s < t, Real.sqrt (T.levelNormSq (f s - f (s + 1)) t) ≤ e s := by
    intro s hs
    rw [Real.sqrt_le_left (he0 s), hlns]
    refine le_trans (le_of_eq ?_) (he s hs)
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hf, Pi.sub_apply, inner_sub_right]
  have key : ∀ k, k ≤ t →
      Real.sqrt (T.levelNormSq (f 0 - f k) t) ≤ ∑ s ∈ Finset.range k, e s := by
    intro k
    induction k with
    | zero =>
      intro _
      have : f 0 - f 0 = 0 := sub_self _
      rw [this, hlns]
      simp
    | succ k ih =>
      intro hk
      have e1 : f 0 - f (k + 1) = (f 0 - f k) + (f k - f (k + 1)) := by abel
      rw [e1, Finset.sum_range_succ]
      exact (AH.levelNorm_add_le T _ _ t).trans
        (add_le_add (ih (by omega)) (hstep k (by omega)))
  have hg : (fun t' w => ⟪v, tableAgg P 𝔗 u M t' w⟫ - ⟪v, echain P 𝔗 M Pr u t t' w⟫ : Fn d) =
      f 0 - f t := by
    funext t' w
    simp only [hf, Pi.sub_apply, echain_zero]
  rw [hg]
  have h1 := key t le_rfl
  have h0 : 0 ≤ T.levelNormSq (f 0 - f t) t := AH.levelNormSq_nonneg' T _ t
  calc T.levelNormSq (f 0 - f t) t = Real.sqrt (T.levelNormSq (f 0 - f t) t) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ (∑ s ∈ Finset.range t, e s) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

end EChain

end I5

end CritFPTAS
