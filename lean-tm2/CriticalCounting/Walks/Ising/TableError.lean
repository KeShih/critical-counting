import CriticalCounting.Walks.Ising.Table
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Walks/Ising/TableError: the local error bound (2.6) for the table of signed lists

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1,
"Compression" (TeX lines ~146–153).

> Fix a turn at `v`. Restrict to `|S| = h` with the predecessor in `S` and `v ∉ S`. Hold the
> supplied approximation `F̂_b` fixed and let `U*_ab` solve (2.4) with that input. The update
> preserves the unit `ℓ¹` ball since the direct and retry coordinates of the input are disjoint.
> It contracts there by a factor at most `1 − 1/d`. Each compression gives `L²(µ_h)` error at most
> `√(D/M)` in the `ℓ¹` norm on the `D` darts, by Lemma 1.1. Thus for the final iterate `Û_ab` the
> local error `δ_ab = ‖Û_ab − U*_ab‖₁` satisfies
>   `0 ≤ δ_ab ≤ 2,   ‖δ_ab‖_{2,µ_h} ≤ (1 − 1/d)^J + d √(D/M) =: η`.                     (2.6)
> Set `δ_ab = 0` outside the indicated sets. Restriction can only decrease the compression error.

## Proof structure

* `wnorm µ f = (∑_S µ(S) f(S)²)^{1/2}`, the `L²(µ_h)` seminorm of a real function of the set;
  Minkowski (`wnorm_add_le`) via `EuclideanSpace ℝ (Finset V)`.
* **Lemma 1.1 in `L²(µ_h)`** (`compress_err`): the Hilbert space is
  `EuclideanSpace ℝ (Finset V × D)`, a list `L` is embedded as `(S, e) ↦ √µ(S) · ans L S e`
  (`scale`); the inner products are the casts of the stored entries `gramAt (gramTab …)`
  (`= gramDP` by `Table.gramAt_gramTab`, `= gram` by `Lists.gramDP_eq` since every dart is in
  `ds`; `Walks/Ising/Gram.lean`), each list has
  norm at most one since `µ_h` has total mass at most one (`Lists.sum_setLaw_le_one`).  Hence
  `∑_S µ_h(S) ‖(compressed − mixture)(S)‖₂² ≤ 1/M` and, by `ℓ¹ ≤ √D ℓ²`,
  `∑_S µ_h(S) ‖(compressed − mixture)(S)‖₁² ≤ D/M` (`compress_err_l1`).
* **Contraction** (`step_le`): for `v = head a ∉ S` and a turn `Q_ab ≠ 0`, with
  `κ = ∑_{c≠a} Q_cb F̂_c` (`|κ| ≤ 1 − 1/d` by `retry_le`), the splice answer is
  `P_S F̂ − κ u`, `U* = P_S F̂ − κ U*`, hence `splice − U* = −κ (u − U*)`.
* **Unit ball** (`l1_ustar_le`): `‖P_S F̂‖₁ + ∑_{head c = v} |F̂_c| ≤ ‖F̂‖₁ ≤ 1` (disjoint
  coordinates), so `‖U*‖₁ ≤ ‖P_S F̂‖₁ / (1 − |κ|) ≤ 1`.
* **Iteration** (`wnorm_errIter_le`): `E_{j+1} ≤ (1 − 1/d) E_j + C_j` pointwise, where `E_j` is the
  `ℓ¹` error of the `j`th iterate restricted to the indicated sets and `C_j` the `ℓ¹` compression
  error; Minkowski and `(1 − 1/d) d + 1 = d` give `‖E_j‖_{2,µ_h} ≤ (1 − 1/d)^j + d √(D/M)`.

## Main results

* `Table.localErr_le_two`: `δ_ab(S) ≤ 2` for `|S| = h`, `v ∉ S`, `Q_ab ≠ 0` (every `S` with
  `head a ∉ S`, in fact).
* `Table.localErr_L2` (**(2.6)**): under `(N.map (↑)).Valid d` and `1 ≤ M`, for every level `h`
  and turn `Q_ab ≠ 0`,
  `∑_S µ_h(S) (1_{Indicated h S a} δ_ab(S))² ≤ ((1 − 1/d)^J + d √(card D / M))²`.
* `Table.table_hyps`: the five hypotheses consumed by (2.8) (`TurnNet.Valid.accuracy` in
  `Walks/Ising/PropagateAccuracy.lean`) in one statement.

## Deviations

* The bound holds for every level `h` (for `h = 0` no set is indicated); the hypothesis
  "predecessor in `S`" of `Indicated` is not used.
* `δ_ab ≤ 2` is proved for every `S` with `head a ∉ S` (not only indicated sets).
* The decidability instance of `Indicated` in the statement of (2.6) is a parameter, so the
  consumer can use its own instance.
* `1 ≤ M` is assumed (with `M = 0` Lean's `√(D/0) = 0` would make the bound false and the
  compression returns the empty mixture).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CriticalCounting.Walks.Ising

namespace Table

open Lists

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]

/-! ### The weighted `L²` seminorm on functions of the set -/

section WNorm

/-- `‖f‖_{2,µ} = (∑_S µ(S) f(S)²)^{1/2}`. -/
noncomputable def wnorm (μ : Finset V → ℝ) (f : Finset V → ℝ) : ℝ := √(∑ S, μ S * f S ^ 2)

variable {μ : Finset V → ℝ}

lemma wnorm_nonneg (f : Finset V → ℝ) : 0 ≤ wnorm μ f := Real.sqrt_nonneg _

lemma sq_wnorm (hμ : ∀ S, 0 ≤ μ S) (f : Finset V → ℝ) :
    wnorm μ f ^ 2 = ∑ S, μ S * f S ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun S _ => mul_nonneg (hμ S) (sq_nonneg _))

lemma wnorm_eq_norm (hμ : ∀ S, 0 ≤ μ S) (f : Finset V → ℝ) :
    wnorm μ f =
      ‖(WithLp.toLp 2 (fun S => √(μ S) * f S) : EuclideanSpace ℝ (Finset V))‖ := by
  rw [EuclideanSpace.norm_eq, wnorm]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, mul_pow, Real.sq_sqrt (hμ S)]

/-- Minkowski's inequality in `L²(µ)`. -/
lemma wnorm_add_le (hμ : ∀ S, 0 ≤ μ S) (f g : Finset V → ℝ) :
    wnorm μ (f + g) ≤ wnorm μ f + wnorm μ g := by
  rw [wnorm_eq_norm hμ, wnorm_eq_norm hμ, wnorm_eq_norm hμ]
  have : (WithLp.toLp 2 (fun S => √(μ S) * (f + g) S) : EuclideanSpace ℝ (Finset V)) =
      WithLp.toLp 2 (fun S => √(μ S) * f S) + WithLp.toLp 2 (fun S => √(μ S) * g S) := by
    rw [← WithLp.toLp_add]
    congr 1
    funext S
    simp [mul_add]
  rw [this]
  exact norm_add_le _ _

lemma wnorm_mono (hμ : ∀ S, 0 ≤ μ S) {f g : Finset V → ℝ} (h0 : ∀ S, 0 ≤ f S)
    (h : ∀ S, f S ≤ g S) : wnorm μ f ≤ wnorm μ g := by
  unfold wnorm
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hμ S)
  exact pow_le_pow_left₀ (h0 S) (h S) 2

lemma wnorm_const_mul {c : ℝ} (hc : 0 ≤ c) (f : Finset V → ℝ) :
    wnorm μ (fun S => c * f S) = c * wnorm μ f := by
  unfold wnorm
  have : ∑ S, μ S * (c * f S) ^ 2 = c ^ 2 * ∑ S, μ S * f S ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma wnorm_le_of_sq_le {f : Finset V → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ S, μ S * f S ^ 2 ≤ c ^ 2) : wnorm μ f ≤ c := by
  unfold wnorm
  calc √(∑ S, μ S * f S ^ 2) ≤ √(c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

lemma wnorm_le_one (hμ : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S ≤ 1) {f : Finset V → ℝ}
    (hf : ∀ S, |f S| ≤ 1) : wnorm μ f ≤ 1 := by
  refine wnorm_le_of_sq_le zero_le_one ?_
  calc ∑ S, μ S * f S ^ 2 ≤ ∑ S, μ S * 1 :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
          ((sq_le_one_iff_abs_le_one _).2 (hf S)) (hμ S)
    _ ≤ 1 ^ 2 := by simpa using hμ1

end WNorm

/-! ### Lemma 1.1 in `L²(µ_h)`: the compression error -/

section Compress

/-- The embedding of functions `Finset V × D → ℝ` into `L²(µ)` with Euclidean dart coordinates:
`f ↦ ((S, e) ↦ √µ(S) f(S, e))`. -/
noncomputable def scale (μ : Finset V → ℝ) :
    (Finset V × D → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Finset V × D) where
  toFun f := WithLp.toLp 2 fun p => √(μ p.1) * f p
  map_add' f g := by ext p; simp [mul_add]
  map_smul' c f := by ext p; simp; ring

variable {μ : Finset V → ℝ}

lemma inner_scale (hμ : ∀ S, 0 ≤ μ S) (f g : Finset V × D → ℝ) :
    ⟪scale μ f, scale μ g⟫ = ∑ S, μ S * ∑ e, f (S, e) * g (S, e) := by
  change ⟪(WithLp.toLp 2 fun p => √(μ p.1) * f p : EuclideanSpace ℝ (Finset V × D)),
    WithLp.toLp 2 fun p => √(μ p.1) * g p⟫ = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [show √(μ S) * g (S, e) * (√(μ S) * f (S, e)) =
    (√(μ S) * √(μ S)) * (f (S, e) * g (S, e)) by ring, Real.mul_self_sqrt (hμ S)]

lemma norm_scale_sq (hμ : ∀ S, 0 ≤ μ S) (f : Finset V × D → ℝ) :
    ‖scale μ f‖ ^ 2 = ∑ S, μ S * ∑ e, f (S, e) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_scale hμ]
  simp only [sq]

/-- The answers of a list as one function of `(S, e)`. -/
noncomputable def ansv (N : TurnNet V D ℚ) (L : SList D) : Finset V × D → ℝ :=
  fun p => ans N L p.1 p.2

/-- The answers of a mixture as one function of `(S, e)`. -/
lemma mans_eq_sum_ansv (N : TurnNet V D ℚ) (m : Mix D) :
    (fun p : Finset V × D => mans N m p.1 p.2) = (m.map fun q => (q.1 : ℝ) • ansv N q.2).sum := by
  induction m with
  | nil => funext p; simp
  | cons q m ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    funext p
    simp [mans_cons, ansv]

theorem norm_scale_ansv_le (N : TurnNet V D ℚ) (hμ : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S ≤ 1)
    (L : SList D) : ‖scale μ (ansv N L)‖ ≤ 1 := by
  have h2 : ‖scale μ (ansv N L)‖ ^ 2 ≤ 1 := by
    rw [norm_scale_sq hμ]
    calc ∑ S, μ S * ∑ e, ansv N L (S, e) ^ 2 ≤ ∑ S, μ S * 1 :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (sum_sq_ans_le N L S) (hμ S)
      _ ≤ 1 := by simpa using hμ1
  nlinarith [norm_nonneg (scale μ (ansv N L))]

/-- **Lemma 1.1 in `L²(µ_h)`.** Compressing a probability mixture with the greedy herd (using the
rational Gram matrix `gramTab`) has squared `L²(µ_h)` error (Euclidean dart coordinates) at most
`1/M`. -/
theorem compress_err (N : TurnNet V D ℚ) {ds : List D} (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D)
    (h : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hQ : ∀ a b, 0 ≤ (N.map ((↑) : ℚ → ℝ)).Q a b)
    (hrow : ∀ a, ∑ b, (N.map ((↑) : ℚ → ℝ)).Q a b ≤ 1) {m : Mix D} (hm : IsProb m) :
    ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
      ∑ e, (mans N (compress N ds x b₀ h M m) S e - mans N m S e) ^ 2 ≤ 1 / M := by
  set μ := (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h with hμdef
  have hμ : ∀ S, 0 ≤ μ S := setLaw_nonneg _ hQ x b₀ h
  have hμ1 : ∑ S, μ S ≤ 1 := sum_setLaw_le_one _ hQ hrow x b₀ h
  set w : Fin m.length → ℚ := fun i => m[i].1 with hw
  set K : Fin m.length → Fin m.length → ℚ := fun i j => gramAt (gramTab N ds x b₀ h m) i j
    with hK
  set v : Fin m.length → EuclideanSpace ℝ (Finset V × D) := fun i => scale μ (ansv N m[i].2)
    with hv
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => norm_scale_ansv_le N hμ hμ1 _
  have hw0 : ∀ i, 0 ≤ w i := fun i => hm.1 _ (List.getElem_mem _)
  have hw1 : ∑ i, w i = 1 := by
    have := Fin.sum_univ_fun_getElem m Prod.fst
    simp only [hw]
    rw [← hm.2, mass]
    simp [this]
  have hKv : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫ := by
    intro i j
    rw [hv, inner_scale hμ, hK]
    dsimp only
    rw [gramAt_gramTab, gramDP_eq N hds, cast_gram_eq]
    rfl
  have H := norm_herd_sub_le M hM w K v hv1 hw0 hw1 hKv
  -- identify the vector of Lemma 1.1
  have hX : (M : ℝ)⁻¹ • ((herd M w K).map v).sum - ∑ i, (w i : ℝ) • v i =
      scale μ (fun p => mans N (compress N ds x b₀ h M m) p.1 p.2 - mans N m p.1 p.2) := by
    have e1 : (fun p : Finset V × D => mans N (compress N ds x b₀ h M m) p.1 p.2) =
        (M : ℝ)⁻¹ • ((herd M w K).map fun i => ansv N m[i].2).sum := by
      simp only [compress]
      rw [mans_eq_sum_ansv, List.map_map, List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp
    have e2 : (fun p : Finset V × D => mans N m p.1 p.2) =
        ∑ i, (w i : ℝ) • ansv N m[i].2 := by
      rw [mans_eq_sum_ansv]
      exact (Fin.sum_univ_fun_getElem m fun q => (q.1 : ℝ) • ansv N q.2).symm
    have e3 : (fun p : Finset V × D => mans N (compress N ds x b₀ h M m) p.1 p.2 - mans N m p.1 p.2)
        = (fun p : Finset V × D => mans N (compress N ds x b₀ h M m) p.1 p.2) -
          (fun p : Finset V × D => mans N m p.1 p.2) := rfl
    rw [e3, e1, e2, map_sub, map_smul, map_list_sum, map_sum, List.map_map]
    simp only [map_smul, hv]
    rfl
  rw [hX] at H
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have H2 := pow_le_pow_left₀ (norm_nonneg _) H 2
  rw [norm_scale_sq hμ, div_pow, one_pow, Real.sq_sqrt hM0.le] at H2
  exact H2

/-- The compression error in the `ℓ¹` norm on the darts: `∑_S µ_h(S) ‖·‖₁² ≤ D/M`. -/
theorem compress_err_l1 (N : TurnNet V D ℚ) {ds : List D} (hds : ∀ b, b ∈ ds) (x : V) (b₀ : D)
    (h : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (hQ : ∀ a b, 0 ≤ (N.map ((↑) : ℚ → ℝ)).Q a b)
    (hrow : ∀ a, ∑ b, (N.map ((↑) : ℚ → ℝ)).Q a b ≤ 1) {m : Mix D} (hm : IsProb m) :
    ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
      TurnNet.l1 (mans N (compress N ds x b₀ h M m) S - mans N m S) ^ 2 ≤
        (Fintype.card D : ℝ) / M := by
  have hμ : ∀ S, 0 ≤ (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S := setLaw_nonneg _ hQ x b₀ h
  have hcs : ∀ f : D → ℝ, TurnNet.l1 f ^ 2 ≤ (Fintype.card D : ℝ) * ∑ e, f e ^ 2 := by
    intro f
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset D)) (f := fun e => |f e|)
    simpa [TurnNet.l1, sq_abs] using this
  calc ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
        TurnNet.l1 (mans N (compress N ds x b₀ h M m) S - mans N m S) ^ 2
      ≤ ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S * ((Fintype.card D : ℝ) *
          ∑ e, (mans N (compress N ds x b₀ h M m) S e - mans N m S e) ^ 2) :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hcs _) (hμ S)
    _ = (Fintype.card D : ℝ) * ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
          ∑ e, (mans N (compress N ds x b₀ h M m) S e - mans N m S e) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun S _ => by ring
    _ ≤ (Fintype.card D : ℝ) * (1 / M) :=
        mul_le_mul_of_nonneg_left (compress_err N hds x b₀ h hM hQ hrow hm) (Nat.cast_nonneg _)
    _ = (Fintype.card D : ℝ) / M := by ring

end Compress

/-! ### One splice step: contraction and the unit ball -/

section Step

variable {N : TurnNet V D ℚ} {d : ℕ}

/-- For a turn `Q_ab ≠ 0`, the retry sum of `contStar` (over all `c ≠ a`) is `retryR` (over
`c ≠ a` with `head c = head a`). -/
theorem sum_erase_eq_retryR (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) (f : D → ℝ) :
    ∑ c ∈ univ.erase a, (N.map ((↑) : ℚ → ℝ)).Q c b * f c = retryR N a b f := by
  have htb : N.tail b = N.head a := by simpa using hN.Q_support a b hab
  rw [retryR, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rfl
  · have : (N.map ((↑) : ℚ → ℝ)).Q c b = 0 := by
      by_contra h0
      have h1 : N.tail b = N.head c := by simpa using hN.Q_support c b h0
      exact hc (h1.symm.trans htb)
    rw [this, zero_mul]

/-- The `ℓ¹` mass of `f` on the retry darts `c ≠ a` with `head c = head a`. -/
noncomputable def atV (N : TurnNet V D ℚ) (a : D) (f : D → ℝ) : ℝ :=
  ∑ c ∈ (univ.erase a).filter (fun c => N.head c = N.head a), |f c|

lemma atV_nonneg (a : D) (f : D → ℝ) : 0 ≤ atV N a f :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- `|∑_{c≠a} Q_cb f_c| ≤ (1 − 1/d) ∑_{c≠a, head c = v} |f_c|` ("`Q_cb ≤ 1 − 1/d`"). -/
theorem abs_retryR_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) (f : D → ℝ) :
    |retryR N a b f| ≤ (1 - 1 / (d : ℝ)) * atV N a f := by
  unfold retryR atV
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  obtain ⟨hc1, hcv⟩ := mem_filter.1 hc
  have hca : c ≠ a := (mem_erase.1 hc1).1
  have hQ0 : (0 : ℝ) ≤ (N.Q c b : ℝ) := by simpa using hN.Q_nonneg c b
  have hQ1 : (N.Q c b : ℝ) ≤ 1 - 1 / (d : ℝ) := by
    simpa using hN.retry_le a b c hab hcv hca
  rw [abs_mul, abs_of_nonneg hQ0]
  exact mul_le_mul_of_nonneg_right hQ1 (abs_nonneg _)

/-- The direct and retry coordinates are disjoint:
`‖P_S f‖₁ + ∑_{c≠a, head c = v} |f_c| ≤ ‖f‖₁` for `v = head a ∉ S`. -/
theorem l1_projS_add_atV_le {a : D} {S : Finset V} (hv : N.head a ∉ S) (f : D → ℝ) :
    TurnNet.l1 ((N.map ((↑) : ℚ → ℝ)).projS S f) + atV N a f ≤ TurnNet.l1 f := by
  have h1 : TurnNet.l1 ((N.map ((↑) : ℚ → ℝ)).projS S f) =
      ∑ e, if N.head e ∈ S then |f e| else 0 := by
    unfold TurnNet.l1
    refine sum_congr rfl fun e _ => ?_
    by_cases he : N.head e ∈ S
    · have : (N.map ((↑) : ℚ → ℝ)).projS S f e = f e := if_pos he
      rw [this, if_pos he]
    · have : (N.map ((↑) : ℚ → ℝ)).projS S f e = 0 := if_neg he
      rw [this, if_neg he, abs_zero]
  have h2 : atV N a f ≤ ∑ e, if N.head e = N.head a then |f e| else 0 := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨mem_univ _, hc.2⟩
  rw [h1]
  refine (add_le_add le_rfl h2).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases h3 : N.head e ∈ S
  · have h4 : N.head e ≠ N.head a := fun h => hv (h ▸ h3)
    simp [h3, h4]
  · split_ifs <;> simp

/-- The fixed point `U*` of (2.4) with the input `F` (solved form, retry sum `retryR`). -/
noncomputable def ustar (N : TurnNet V D ℚ) (a b : D) (F : D → ℝ) (S : Finset V) : D → ℝ :=
  (1 + retryR N a b F)⁻¹ • (N.map ((↑) : ℚ → ℝ)).projS S F

theorem contStar_eq_ustar (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) (Fh : Finset V → D → D → ℝ) (S : Finset V) :
    (N.map ((↑) : ℚ → ℝ)).contStar Fh S a b = ustar N a b (Fh (insert (N.head a) S) b) S := by
  unfold TurnNet.contStar ustar
  rw [sum_erase_eq_retryR hN hab (Fh (insert ((N.map ((↑) : ℚ → ℝ)).head a) S) b)]
  rfl

lemma two_le_real (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) : (2 : ℝ) ≤ d := by
  exact_mod_cast hN.two_le

/-- The retry coefficient of an input of `ℓ¹` norm at most one is at most `1 − 1/d`. -/
theorem abs_retryR_le_of_l1 (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) {S : Finset V} (hv : N.head a ∉ S) {F : D → ℝ}
    (hF1 : TurnNet.l1 F ≤ 1) : |retryR N a b F| ≤ 1 - 1 / (d : ℝ) := by
  have hd := two_le_real hN
  have hκ0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hat : atV N a F ≤ 1 := by
    have := l1_projS_add_atV_le hv F
    have := l1_nonneg ((N.map ((↑) : ℚ → ℝ)).projS S F)
    linarith
  exact (abs_retryR_le hN hab F).trans (mul_le_of_le_one_right hκ0 hat)

/-- **The update preserves the unit `ℓ¹` ball**: `‖U*‖₁ ≤ 1` when `‖F‖₁ ≤ 1`. -/
theorem l1_ustar_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) {S : Finset V} (hv : N.head a ∉ S) {F : D → ℝ}
    (hF1 : TurnNet.l1 F ≤ 1) : TurnNet.l1 (ustar N a b F S) ≤ 1 := by
  have hd := two_le_real hN
  have hd' : 0 < 1 / (d : ℝ) := by positivity
  have hsplit := l1_projS_add_atV_le hv F
  have hκ := abs_retryR_le hN hab F
  have hat0 := atV_nonneg (N := N) a F
  have hκ' : |retryR N a b F| ≤ atV N a F := by
    refine hκ.trans ?_
    have : 1 - 1 / (d : ℝ) ≤ 1 := by linarith
    nlinarith
  have hκ1 := abs_retryR_le_of_l1 hN hab hv hF1
  have hlow := neg_abs_le (retryR N a b F)
  have hpos : 0 < 1 + retryR N a b F := by linarith
  unfold ustar
  rw [l1_smul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  linarith

/-- **Contraction of one splice step** (pointwise in `S`, `v = head a ∉ S`, turn `Q_ab ≠ 0`):
`‖splice(F̂, m)(S) − U*(S)‖₁ ≤ (1 − 1/d) ‖m(S) − U*(S)‖₁` for a mixture `m` of mass one. -/
theorem step_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) {S : Finset V} (hv : N.head a ∉ S) {Fb m : Mix D}
    (hF1 : TurnNet.l1 (mans N Fb (insert (N.head a) S)) ≤ 1) (hm : mass m = 1) :
    TurnNet.l1 (mans N (splice N a b Fb m) S -
        ustar N a b (mans N Fb (insert (N.head a) S)) S) ≤
      (1 - 1 / (d : ℝ)) *
        TurnNet.l1 (mans N m S - ustar N a b (mans N Fb (insert (N.head a) S)) S) := by
  have hκ := abs_retryR_le_of_l1 hN hab hv hF1
  have hd := two_le_real hN
  have hd' : 0 < 1 / (d : ℝ) := by positivity
  have hlow := neg_abs_le (retryR N a b (mans N Fb (insert (N.head a) S)))
  have hκ1 : 1 + retryR N a b (mans N Fb (insert (N.head a) S)) ≠ 0 := by
    intro h0; linarith
  rw [mans_splice N a b Fb m S hv, hm]
  have key : ((1 : ℚ) : ℝ) • (N.map ((↑) : ℚ → ℝ)).projS S (mans N Fb (insert (N.head a) S)) -
      retryR N a b (mans N Fb (insert (N.head a) S)) • mans N m S -
        ustar N a b (mans N Fb (insert (N.head a) S)) S =
      (-retryR N a b (mans N Fb (insert (N.head a) S))) •
        (mans N m S - ustar N a b (mans N Fb (insert (N.head a) S)) S) := by
    unfold ustar
    funext e
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_one, one_mul]
    field_simp
    ring
  rw [key, l1_smul, abs_neg]
  exact mul_le_mul_of_nonneg_right hκ (l1_nonneg _)

end Step

/-! ### The iteration of step 2 and (2.6) -/

section Iteration

variable {N : TurnNet V D ℚ} {d : ℕ}

open Classical in
/-- The `ℓ¹` error `‖U_j(S) − U*_ab(S)‖₁` of the `j`th iterate of step 2 at level `h`,
restricted to the indicated sets (zero elsewhere). -/
noncomputable def errIter (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ)
    (a b : D) (j : ℕ) (S : Finset V) : ℝ :=
  if (N.map ((↑) : ℚ → ℝ)).Indicated h S a then
    TurnNet.l1 (mans N (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) j) S -
      (N.map ((↑) : ℚ → ℝ)).contStar (Fh N x b₀ M J ds) S a b)
  else 0

/-- The `ℓ¹` compression error of the `(j+1)`st iterate of step 2 at level `h`. -/
noncomputable def cmpErr (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ)
    (a b : D) (j : ℕ) (S : Finset V) : ℝ :=
  TurnNet.l1 (mans N (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) (j + 1)) S -
    mans N (splice N a b (tblF N x b₀ M J ds (h + 1) b)
      (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) j)) S)

lemma errIter_nonneg (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) (a b : D) (j : ℕ)
    (S : Finset V) : 0 ≤ errIter N x b₀ M J ds h a b j S := by
  unfold errIter
  split_ifs
  · exact l1_nonneg _
  · exact le_rfl

/-- On an indicated set, the table's `F̂_b(S+v)` is the answer of the level-`(h+1)` mixture and
`U*` is `ustar` of it. -/
theorem contStar_tbl (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) (M J : ℕ)
    (ds : List D) {h : ℕ} {a b : D} (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) {S : Finset V}
    (hcard : S.card = h) (hv : N.head a ∉ S) :
    (N.map ((↑) : ℚ → ℝ)).contStar (Fh N x b₀ M J ds) S a b =
      ustar N a b (mans N (tblF N x b₀ M J ds (h + 1) b) (insert (N.head a) S)) S := by
  rw [contStar_eq_ustar hN hab]
  congr 1
  change mans N (tblF N x b₀ M J ds (insert (N.head a) S).card b) (insert (N.head a) S) = _
  rw [card_insert_of_notMem hv, hcard]

theorem errIter_succ_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) (j : ℕ) (S : Finset V) :
    errIter N x b₀ M J ds h a b (j + 1) S ≤
      (1 - 1 / (d : ℝ)) * errIter N x b₀ M J ds h a b j S + cmpErr N x b₀ M J ds h a b j S := by
  have hF := isProb_tblF hN x b₀ hM J hds (h + 1) b
  have hQ : ∀ c, c ≠ a → N.head c = N.head a → 0 ≤ N.Q c b ∧ N.Q c b ≤ 1 :=
    fun c _ _ => ⟨Q_nonneg_of_valid hN c b, Q_le_one_of_valid hN c b⟩
  have hit := isProb_iterU N ds x b₀ h hM a b hF hQ j
  unfold errIter
  by_cases hI : (N.map ((↑) : ℚ → ℝ)).Indicated h S a
  · rw [if_pos hI, if_pos hI]
    obtain ⟨hcard, -, hv⟩ := hI
    have hv' : N.head a ∉ S := hv
    rw [contStar_tbl hN x b₀ M J ds hab hcard hv']
    set Us := ustar N a b (mans N (tblF N x b₀ M J ds (h + 1) b) (insert (N.head a) S)) S
    have hstep := step_le hN hab hv' (l1_mans_le_one N hF _) hit.2 (Fb := tblF N x b₀ M J ds (h + 1) b)
    unfold cmpErr
    have htri := l1_add_le
      (mans N (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) (j + 1)) S -
        mans N (splice N a b (tblF N x b₀ M J ds (h + 1) b)
          (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) j)) S)
      (mans N (splice N a b (tblF N x b₀ M J ds (h + 1) b)
          (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) j)) S - Us)
    rw [sub_add_sub_cancel] at htri
    linarith
  · rw [if_neg hI, if_neg hI, mul_zero, zero_add]
    exact l1_nonneg _

theorem errIter_zero_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) (S : Finset V) :
    errIter N x b₀ M J ds h a b 0 S ≤ 1 := by
  have hF := isProb_tblF hN x b₀ hM J hds (h + 1) b
  unfold errIter
  split_ifs with hI
  · obtain ⟨hcard, -, hv⟩ := hI
    rw [contStar_tbl hN x b₀ M J ds hab hcard hv]
    have h0 : mans N (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) 0) S = 0 := by
      simp [iterU, mans_cons]
    rw [h0, zero_sub, l1_neg]
    exact l1_ustar_le hN hab hv (l1_mans_le_one N hF _)
  · exact zero_le_one

theorem wnorm_cmpErr_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) (a b : D) (j : ℕ) :
    wnorm ((N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h) (cmpErr N x b₀ M J ds h a b j) ≤
      √((Fintype.card D : ℝ) / M) := by
  have hF := isProb_tblF hN x b₀ hM J hds (h + 1) b
  have hQ : ∀ c, c ≠ a → N.head c = N.head a → 0 ≤ N.Q c b ∧ N.Q c b ≤ 1 :=
    fun c _ _ => ⟨Q_nonneg_of_valid hN c b, Q_le_one_of_valid hN c b⟩
  have hit := isProb_iterU N ds x b₀ h hM a b hF hQ j
  have hsp := isProb_splice N a b hF hit hQ
  refine wnorm_le_of_sq_le (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (by positivity)]
  exact compress_err_l1 N hds x b₀ h hM hN.Q_nonneg hN.row_le hsp

/-- **The iteration**: `‖E_j‖_{2,µ_h} ≤ (1 − 1/d)^j + d √(D/M)`. -/
theorem wnorm_errIter_le (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) {a b : D}
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) (j : ℕ) :
    wnorm ((N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h) (errIter N x b₀ M J ds h a b j) ≤
      (1 - 1 / (d : ℝ)) ^ j + d * √((Fintype.card D : ℝ) / M) := by
  set μ := (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h with hμdef
  have hμ : ∀ S, 0 ≤ μ S := setLaw_nonneg _ hN.Q_nonneg x b₀ h
  have hμ1 : ∑ S, μ S ≤ 1 := sum_setLaw_le_one _ hN.Q_nonneg hN.row_le x b₀ h
  have hd := two_le_real hN
  have hd0 : (0 : ℝ) < d := by linarith
  have hκ0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hd0]; linarith
  set r := √((Fintype.card D : ℝ) / M)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  induction j with
  | zero =>
    have h1 : wnorm μ (errIter N x b₀ M J ds h a b 0) ≤ 1 :=
      wnorm_le_one hμ hμ1 fun S => by
        rw [abs_of_nonneg (errIter_nonneg x b₀ M J ds h a b 0 S)]
        exact errIter_zero_le hN x b₀ hM J hds h hab S
    simp only [pow_zero]
    nlinarith
  | succ j ih =>
    have hmono : wnorm μ (errIter N x b₀ M J ds h a b (j + 1)) ≤
        wnorm μ ((fun S => (1 - 1 / (d : ℝ)) * errIter N x b₀ M J ds h a b j S) +
          cmpErr N x b₀ M J ds h a b j) :=
      wnorm_mono hμ (errIter_nonneg x b₀ M J ds h a b (j + 1))
        (errIter_succ_le hN x b₀ hM J hds h hab j)
    have hadd := wnorm_add_le hμ (fun S => (1 - 1 / (d : ℝ)) * errIter N x b₀ M J ds h a b j S)
      (cmpErr N x b₀ M J ds h a b j)
    rw [wnorm_const_mul hκ0] at hadd
    have hc := wnorm_cmpErr_le hN x b₀ hM J hds h a b j
    have key : (1 - 1 / (d : ℝ)) * d + 1 = d := by field_simp; ring
    calc wnorm μ (errIter N x b₀ M J ds h a b (j + 1))
        ≤ (1 - 1 / (d : ℝ)) * wnorm μ (errIter N x b₀ M J ds h a b j) + r := by linarith
      _ ≤ (1 - 1 / (d : ℝ)) * ((1 - 1 / (d : ℝ)) ^ j + d * r) + r := by
          gcongr
      _ = (1 - 1 / (d : ℝ)) ^ (j + 1) + ((1 - 1 / (d : ℝ)) * d + 1) * r := by ring
      _ = (1 - 1 / (d : ℝ)) ^ (j + 1) + d * r := by rw [key]

/-- On an indicated set the restricted local error of the table is the error of the final
iterate. -/
theorem ite_localErr_eq (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) (a b : D)
    [∀ S, Decidable ((N.map ((↑) : ℚ → ℝ)).Indicated h S a)] (S : Finset V) :
    (if (N.map ((↑) : ℚ → ℝ)).Indicated h S a then
        (N.map ((↑) : ℚ → ℝ)).localErr (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) S a b else 0) =
      errIter N x b₀ M J ds h a b J S := by
  unfold errIter
  by_cases hI : (N.map ((↑) : ℚ → ℝ)).Indicated h S a
  · rw [if_pos hI, if_pos hI]
    unfold TurnNet.localErr
    congr 2
    change mans N (tblU N x b₀ M J ds S.card a b) S = _
    rw [hI.1]
    rfl
  · rw [if_neg hI, if_neg hI]

end Iteration

/-! ### The main statements -/

section Main

variable {N : TurnNet V D ℚ} {d : ℕ}

/-- **`δ_ab ≤ 2`** for every `S` with `head a ∉ S` and every turn `Q_ab ≠ 0`. -/
theorem localErr_le_two (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) {S : Finset V} {a b : D}
    (hv : N.head a ∉ S) (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0) :
    (N.map ((↑) : ℚ → ℝ)).localErr (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) S a b ≤ 2 := by
  unfold TurnNet.localErr
  rw [contStar_eq_ustar hN hab, sub_eq_add_neg]
  refine (l1_add_le _ _).trans ?_
  rw [l1_neg]
  have h1 := l1_Uh_le hN x b₀ hM J hds S a b
  have h2 := l1_ustar_le hN hab hv (l1_Fh_le hN x b₀ hM J hds (insert (N.head a) S) b)
  linarith

/-- **(2.6)** for the table: for every level `h` and every turn `Q_ab ≠ 0`,
`∑_S µ_h(S) (1_{Indicated h S a} δ_ab(S))² ≤ η²` with `η = (1 − 1/d)^J + d √(D/M)`. -/
theorem localErr_L2 (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) (a b : D)
    (hab : (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0)
    [∀ S, Decidable ((N.map ((↑) : ℚ → ℝ)).Indicated h S a)] :
    ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
        (if (N.map ((↑) : ℚ → ℝ)).Indicated h S a then
          (N.map ((↑) : ℚ → ℝ)).localErr (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) S a b
        else 0) ^ 2 ≤
      ((1 - 1 / (d : ℝ)) ^ J + d * √((Fintype.card D : ℝ) / M)) ^ 2 := by
  have hμ : ∀ S, 0 ≤ (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S :=
    setLaw_nonneg _ hN.Q_nonneg x b₀ h
  simp_rw [ite_localErr_eq x b₀ M J ds h a b]
  rw [← sq_wnorm hμ]
  exact pow_le_pow_left₀ (wnorm_nonneg _) (wnorm_errIter_le hN x b₀ hM J hds h hab J) 2

/-- The constant `η = (1 − 1/d)^J + d √(D/M)` is nonnegative. -/
theorem eta_nonneg (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (M J : ℕ) :
    0 ≤ (1 - 1 / (d : ℝ)) ^ J + d * √((Fintype.card D : ℝ) / M) := by
  have hd := two_le_real hN
  have hκ0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  positivity

/-- **The table satisfies the hypotheses of (2.8)** (`TurnNet.Valid.accuracy`): `F̂` is assembled
from `Û`, `‖F̂‖₁ ≤ 1`, `δ ≤ 2` on indicated sets, and (2.6) at every level `h ≥ 1` for every turn,
with `η = (1 − 1/d)^J + d √(D/M) ≥ 0`. -/
theorem table_hyps (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V) (b₀ : D) {M : ℕ}
    (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds)
    [∀ h S a, Decidable ((N.map ((↑) : ℚ → ℝ)).Indicated h S a)] :
    (N.map ((↑) : ℚ → ℝ)).Assembled (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) ∧
    (∀ S a, TurnNet.l1 (Fh N x b₀ M J ds S a) ≤ 1) ∧
    (0 ≤ (1 - 1 / (d : ℝ)) ^ J + d * √((Fintype.card D : ℝ) / M)) ∧
    (∀ h S a b, (N.map ((↑) : ℚ → ℝ)).Indicated h S a → (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0 →
      (N.map ((↑) : ℚ → ℝ)).localErr (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) S a b ≤ 2) ∧
    (∀ h, 1 ≤ h → ∀ a b, (N.map ((↑) : ℚ → ℝ)).Q a b ≠ 0 →
      ∑ S, (N.map ((↑) : ℚ → ℝ)).setLaw x b₀ h S *
        (if (N.map ((↑) : ℚ → ℝ)).Indicated h S a then
          (N.map ((↑) : ℚ → ℝ)).localErr (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) S a b
        else 0) ^ 2 ≤
      ((1 - 1 / (d : ℝ)) ^ J + d * √((Fintype.card D : ℝ) / M)) ^ 2) :=
  ⟨assembled N x b₀ M J ds hds, fun S a => l1_Fh_le hN x b₀ hM J hds S a, eta_nonneg hN M J,
    fun _ _ _ _ hI hab => localErr_le_two hN x b₀ hM J hds hI.2.2 hab,
    fun h _ a b hab => localErr_L2 hN x b₀ hM J hds h a b hab⟩

end Main

end Table

end CriticalCounting.Walks.Ising
