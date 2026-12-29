import CritFPTAS.IntegT14
import CritFPTAS.InterpLog
import CritFPTAS.IntegT14Cx
import CritFPTAS.IntegT14I12
import CritFPTAS.IntegT14A2
import CritFPTAS.IntegI13
import CritFPTAS.IntegT14I15

/-!
# (I14) on public tables: the proof DAG

Design: `formalization/reports/I14-design.md` §4.  Source: `proof/integration.md` §2, lines 52–77.

The frozen statement `CritFPTAS.I14.continuation_vector_decomp_T` (`IntegT14.lean`) is derived
here from three stated nodes, so the decomposition is checked to compose with exactly the frozen
quantifiers and normalization (`continuation_vector_decomp_T_of_nodes`).

## Definitions (sorry-free)

* `Assign V d`, `residH`, `dartState`, `intType`, `repType` — old-type assignments, the residual set
  they leave, the internal run of the suffix from the dart ignoring previous erasures, and the type
  reported at a suffix step ("prefer the internal suffix type").
* `interpExp d T = 1 + |T| + (d + 2)` — the interpolation exponent `1 + m_i` (tuple size plus the
  closed neighbourhood of the arrival, whose old types decide survival).
* `survH`, `stepPoly`, `polyMul`, `sufPoly` — the interpolated factor
  `M_i(0) + w^{1+m_i}(M_i(P) − M_i(0))`, averaged over the step's draws, as an operator polynomial.
* `coeffVec … H j m k` — the Taylor coefficient `β_k(H)` of `b_w` at `w = 0`.
* `lookup`, `IsGraph`, `Realizable`, `coeffMob` — the Möbius (inclusion–exclusion) coefficients
  `c_{k,S}` on realizable type sets at distinct sites.
* `mobius` — the Möbius coefficient on the Boolean lattice.

## Proved nodes

* `sum_mobius` — Möbius inversion on the Boolean lattice.
* `approx_coeffMob` — the exact expansion `β_k(D(P)) = ∑_S 1{S ⊆ D(P)} c_{k,S}`.
* `interp_L2` — the logarithmic-substitution interpolation in real live-prefix `L²` form, from the
  proved scalar lemma `InterpLog.log_subst_interpolation` (only Cauchy's estimate; `b_w` is a
  polynomial, so the unproved holomorphic version `AH.log_subst_interpolation_hol` is not needed).
* `assembly` — interpolation + expansions + weighted bounds ⇒ the (I14) conclusion.
* `final_bound` — the numerical step `(K+1)∑_{k≤K}(n+2)^{C₂}C^k ≤ ((n+2)/ε)^{C_θ}`.
* `continuation_vector_decomp_T_of_nodes` — the frozen statement from the nodes.

## The three nodes (each docstring quotes its source sentences) — all proved (round 1)

* `contVec_eq_coeff_sum` (N-ASSIGN) — `b = b_1`; `b` depends on the prefix only through its types.
  Proof: section "Proof of node N-ASSIGN".
* `tube_bound` (N-TUBE) — `‖b_z‖ ≤ (n+2)^C` in complexified live-prefix `L²` on a fixed tube.
  Proof: section "Proof of node N-TUBE" (helpers `IntegT14Cx`, `IntegT14A2`, `IntegT14I12`).
* `coeff_bound` (N-COEFF) — `∑_S θ^{-|S|}‖c_{k,S}‖² ≤ (n+2)^C C_θ^k` at darts whose current vertex
  lies in `S` (round-1 statement change, design report §9).  Proof: section "Proof of node N-COEFF"
  (helpers `IntegT14Draw`, `IntegT14I15` with (I15) `I15_full`).

Hence `continuation_vector_decomp_T_of_nodes`, the frozen statement, depends only on `propext`,
`Classical.choice`, `Quot.sound`.  Build order: `IntegT14`, `IntegT14NonVac`, `IntegT14Cx`,
`IntegT14I12`, `IntegT14A2`, `IntegT14Draw`, `IntegT14I15`, `IntegT14Nodes`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace I14

open Finset
open scoped RealInnerProductSpace

section Mobius

variable {α : Type*} [DecidableEq α] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Möbius (inclusion–exclusion) coefficient of a function of finite sets. -/
noncomputable def mobius (g : Finset α → E) (S : Finset α) : E :=
  ∑ S' ∈ S.powerset, ((-1 : ℝ) ^ (S \ S').card) • g S'

theorem sum_filter_superset_neg_one (D S' : Finset α) (h : S' ⊆ D) :
    ∑ S ∈ D.powerset.filter (fun S => S' ⊆ S), ((-1 : ℝ) ^ (S \ S').card) =
      if S' = D then 1 else 0 := by
  have hbij : ∑ S ∈ D.powerset.filter (fun S => S' ⊆ S), ((-1 : ℝ) ^ (S \ S').card) =
      ∑ U ∈ (D \ S').powerset, ((-1 : ℝ) ^ U.card) := by
    refine Finset.sum_nbij' (fun S => S \ S') (fun U => U ∪ S') ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro U hU
      simp only [mem_filter, mem_powerset] at hU ⊢
      exact ⟨union_subset (hU.trans sdiff_subset) h, subset_union_right⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact sdiff_union_of_subset hS.2
    · intro U hU
      simp only [mem_powerset] at hU
      rw [union_sdiff_right]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hU sdiff_disjoint)
    · intro S _
      rfl
  rw [hbij]
  have hz := Finset.sum_powerset_neg_one_pow_card (x := D \ S')
  have hz' : ∑ U ∈ (D \ S').powerset, ((-1 : ℝ) ^ U.card) =
      if D \ S' = ∅ then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at this
    rw [this]
  rw [hz']
  have hiff : D \ S' = ∅ ↔ S' = D := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => Finset.Subset.antisymm h h', fun h' => h' ▸ le_rfl⟩
  by_cases hD : S' = D
  · rw [if_pos (hiff.2 hD), if_pos hD]
  · rw [if_neg (fun h' => hD (hiff.1 h')), if_neg hD]

/-- **Möbius inversion on the Boolean lattice** (integration.md line 71: "This is inclusion and
exclusion, taking for a type set `S` at distinct sites the alternating sum over assignments
supported on its subsets with other sites empty."): `∑_{S ⊆ D} mobius g S = g D`. -/
theorem sum_mobius (g : Finset α → E) (D : Finset α) :
    ∑ S ∈ D.powerset, mobius g S = g D := by
  unfold mobius
  rw [Finset.sum_comm' (t' := D.powerset) (s' := fun S' => D.powerset.filter (fun S => S' ⊆ S))
    (fun S S' => by
      simp only [mem_powerset, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩)]
  have : ∀ S' ∈ D.powerset, ∑ S ∈ D.powerset.filter (fun S => S' ⊆ S),
      ((-1 : ℝ) ^ (S \ S').card) • g S' = if S' = D then g S' else 0 := by
    intro S' hS'
    rw [← Finset.sum_smul, sum_filter_superset_neg_one D S' (mem_powerset.1 hS')]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' D.powerset D (fun S' => g S'), if_pos
    (mem_powerset_self D)]

end Mobius


section Interp

/-- **Interpolation node in real live-prefix `L²` form** (`proof/integration.md` line 58: "The
logarithmic substitution preceding (V8) in pivots now gives an approximation to `b_1` by the first
`k+1` Taylor coefficients at zero with weights of modulus at most one and
`k=O(1+\log((n+2)/\epsilon))`. This use of the substitution requires only Cauchy's estimate.").

The complexified `L²(μ)` norm of `b_z = ∑_k z^k β_k` (real vectors `β_k`) is written in real form,
`∑_i μ_i (‖∑_k Re(z^k) β_k(i)‖² + ‖∑_k Im(z^k) β_k(i)‖²)`.  Proved from the scalar lemma
`InterpLog.log_subst_interpolation` by duality: the polynomial `z ↦ ⟨e, b_z⟩_μ` with `e` the error. -/
theorem interp_L2 (r : ℝ) (hr : 0 < r) :
    ∃ (K₀ : ℝ) (lam : ℕ → ℕ → ℝ), 0 < K₀ ∧ (∀ K k, 0 ≤ lam K k ∧ lam K k ≤ 1) ∧
      (∀ K k, K < k → lam K k = 0) ∧
      ∀ {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (μ : ι → ℝ) (β : ℕ → ι → E) (D : ℕ) (B ξ : ℝ), (∀ i, 0 ≤ μ i) → 0 < ξ → 0 ≤ B →
        (∀ z ∈ InterpLog.tube r, ∑ i, μ i * (‖∑ k ∈ range (D + 1), (z ^ k).re • β k i‖ ^ 2 +
            ‖∑ k ∈ range (D + 1), (z ^ k).im • β k i‖ ^ 2) ≤ B ^ 2) →
        ∀ K : ℕ, K₀ * (1 + Real.log (max 1 (B / ξ))) ≤ K →
          ∑ i, μ i * ‖∑ k ∈ range (D + 1), β k i - ∑ k ∈ range (D + 1), lam K k • β k i‖ ^ 2
            ≤ ξ ^ 2 := by
  obtain ⟨K₀, lam, hK₀, hlam, hlam0, hI⟩ := InterpLog.log_subst_interpolation r hr
  refine ⟨K₀, lam, hK₀, hlam, hlam0, ?_⟩
  intro ι _ E _ _ μ β D B ξ hμ hξ hB htube K hK
  set e : ι → E := fun i => ∑ k ∈ range (D + 1), β k i - ∑ k ∈ range (D + 1), lam K k • β k i
    with he
  set N2 : ℝ := ∑ i, μ i * ‖e i‖ ^ 2 with hN2def
  have hN2 : 0 ≤ N2 := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)
  show N2 ≤ ξ ^ 2
  rcases hN2.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  set N := Real.sqrt N2 with hNdef
  have hN : 0 < N := Real.sqrt_pos.2 hpos
  have hNN : N * N = N2 := Real.mul_self_sqrt hN2
  set x : ℕ → ℝ := fun k => ∑ i, μ i * ⟪e i, β k i⟫ with hx
  set a : ℕ → ℂ := fun k => ((x k : ℝ) : ℂ) with ha
  have hlin : ∀ w : ℕ → ℝ, ∑ k ∈ range (D + 1), w k * x k =
      ∑ i, μ i * ⟪e i, ∑ k ∈ range (D + 1), w k • β k i⟫ := by
    intro w
    simp only [hx, inner_sum, real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hCS : ∀ R : ι → E, (∑ i, μ i * ⟪e i, R i⟫) ^ 2 ≤ N2 * ∑ i, μ i * ‖R i‖ ^ 2 := by
    intro R
    have h1 : |∑ i, μ i * ⟪e i, R i⟫| ≤
        ∑ i, (Real.sqrt (μ i) * ‖e i‖) * (Real.sqrt (μ i) * ‖R i‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hμ i)]
      have : Real.sqrt (μ i) * ‖e i‖ * (Real.sqrt (μ i) * ‖R i‖) = μ i * (‖e i‖ * ‖R i‖) := by
        rw [show Real.sqrt (μ i) * ‖e i‖ * (Real.sqrt (μ i) * ‖R i‖) =
          (Real.sqrt (μ i) * Real.sqrt (μ i)) * (‖e i‖ * ‖R i‖) by ring,
          Real.mul_self_sqrt (hμ i)]
      rw [this]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hμ i)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (μ i) * ‖e i‖)
      (fun i => Real.sqrt (μ i) * ‖R i‖)
    have h3 : ∀ f : ι → ℝ, ∑ i, (Real.sqrt (μ i) * f i) ^ 2 = ∑ i, μ i * f i ^ 2 :=
      fun f => Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hμ i)]
    rw [h3, h3] at h2
    calc (∑ i, μ i * ⟪e i, R i⟫) ^ 2 = |∑ i, μ i * ⟪e i, R i⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i, (Real.sqrt (μ i) * ‖e i‖) * (Real.sqrt (μ i) * ‖R i‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
  have hpoly : ∀ z ∈ InterpLog.tube r, ‖InterpLog.polyEval D a z‖ ≤ N * B := by
    intro z hz
    set Rr : ι → E := fun i => ∑ k ∈ range (D + 1), (z ^ k).re • β k i with hRr
    set Ri : ι → E := fun i => ∑ k ∈ range (D + 1), (z ^ k).im • β k i with hRi
    have hre : (InterpLog.polyEval D a z).re = ∑ i, μ i * ⟪e i, Rr i⟫ := by
      rw [hRr, ← hlin]
      simp [InterpLog.polyEval, a, Complex.re_sum, Complex.mul_re]
    have him : (InterpLog.polyEval D a z).im = ∑ i, μ i * ⟪e i, Ri i⟫ := by
      rw [hRi, ← hlin]
      simp [InterpLog.polyEval, a, Complex.im_sum, Complex.mul_im]
    have hsq : ‖InterpLog.polyEval D a z‖ ^ 2 ≤ (N * B) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him]
      have := htube z hz
      calc _ ≤ N2 * ∑ i, μ i * ‖Rr i‖ ^ 2 + N2 * ∑ i, μ i * ‖Ri i‖ ^ 2 :=
            add_le_add (hCS Rr) (hCS Ri)
        _ = N2 * ∑ i, μ i * (‖Rr i‖ ^ 2 + ‖Ri i‖ ^ 2) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ N2 * B ^ 2 := mul_le_mul_of_nonneg_left this hN2
        _ = (N * B) ^ 2 := by rw [mul_pow, sq N, hNN]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hsum : ∑ k ∈ range (D + 1), (1 - lam K k) * x k = N2 := by
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have : ∑ k ∈ range (D + 1), (1 - lam K k) • β k i = e i := by
      simp only [he, sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [this, real_inner_self_eq_norm_sq]
  have hval : InterpLog.polyEval D a 1 - ∑ k ∈ range (D + 1), (lam K k : ℂ) • a k =
      ((N2 : ℝ) : ℂ) := by
    rw [← hsum]
    simp only [InterpLog.polyEval, one_pow, a, smul_eq_mul, ← Finset.sum_sub_distrib]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by ring
  have hmain := hI D a (N * B) (N * ξ) (mul_pos hN hξ) hpoly K
    (by rwa [mul_div_mul_left _ _ hN.ne'])
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hN2] at hmain
  have hNξ : N ≤ ξ := by nlinarith
  calc N2 = N * N := hNN.symm
    _ ≤ ξ * ξ := mul_le_mul hNξ hNξ hN.le hξ.le
    _ = ξ ^ 2 := (sq ξ).symm

end Interp

section Assembly

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The approximant is linear in the coefficient family. -/
theorem approx_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (c : ι → Finset (V × MoveType V d) → E) {j : ℕ} (p : Word d j) :
    approx P (∑ k ∈ s, w k • c k) p = ∑ k ∈ s, w k • approx P (c k) p := by
  unfold approx
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_apply]
  split_ifs
  · simp only [Pi.smul_apply]
  · simp

/-- The approximant as a sum over the subsets of `D(P)`. -/
theorem approx_eq_sum_powerset (c : Finset (V × MoveType V d) → E) {j : ℕ} (p : Word d j) :
    approx P c p = ∑ S ∈ (typeSet P p).powerset, c S := by
  unfold approx
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp

/-- **Assembly node** (`proof/integration.md` line 77: "(I14) follows by the triangle inequality in
the weighted norm"): an interpolation estimate `b ≈ ∑_{k ≤ K} λ_k β_k` (weights in `[0,1]`) in live
prefix `L²` at the dart, together with exact expansions `β_k(P) = ∑_S 1{S ⊆ D(P)} c_{k,S}` at the
dart with weighted norms `≤ B_k`, gives the (I14) conclusion for `c = ∑_k λ_k c_k`, with weighted
norm `≤ (K+1) ∑_k B_k`. -/
theorem assembly (𝔗 : PublicTable V d) [CompleteSpace E] (M : TableMats V d 𝔗.k E) (v : E)
    (j m : ℕ) (δ : Option V × V) (θ ε : ℝ) (hθ : 0 < θ) (K : ℕ) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k ∧ lam k ≤ 1) (β : ℕ → Word d j → E)
    (c : ℕ → Finset (V × MoveType V d) → E) (B : ℕ → ℝ)
    (hexp : ∀ k ∈ range (K + 1), ∀ p : Word d j, endDart P p = some δ →
      β k p = approx P (c k) p)
    (hw : ∀ k ∈ range (K + 1), wNorm θ (c k) ≤ B k)
    (hint : ∑ p : Word d j, (if endDart P p = some δ then mass d j else 0) *
        ‖contVec P 𝔗 M v j m p - ∑ k ∈ range (K + 1), lam k • β k p‖ ^ 2 ≤ ε ^ 2) :
    wNorm θ (∑ k ∈ range (K + 1), lam k • c k) ≤ (K + 1) * ∑ k ∈ range (K + 1), B k ∧
      errSq P 𝔗 M v j m δ (∑ k ∈ range (K + 1), lam k • c k) ≤ ε ^ 2 := by
  constructor
  · have hθ' : 0 ≤ θ⁻¹ := inv_nonneg.2 hθ.le
    have hpt : ∀ S, ‖(∑ k ∈ range (K + 1), lam k • c k) S‖ ^ 2 ≤
        (K + 1) * ∑ k ∈ range (K + 1), ‖c k S‖ ^ 2 := by
      intro S
      rw [Finset.sum_apply]
      have h1 : ‖∑ k ∈ range (K + 1), (lam k • c k) S‖ ≤ ∑ k ∈ range (K + 1), ‖c k S‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hlam k).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hlam k).2
      have h2 := sq_sum_le_card_mul_sum_sq (s := range (K + 1)) (f := fun k => ‖c k S‖)
      rw [Finset.card_range] at h2
      push_cast at h2
      calc ‖∑ k ∈ range (K + 1), (lam k • c k) S‖ ^ 2
          ≤ (∑ k ∈ range (K + 1), ‖c k S‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := h2
    calc wNorm θ (∑ k ∈ range (K + 1), lam k • c k)
        ≤ ∑ S, θ⁻¹ ^ S.card * ((K + 1) * ∑ k ∈ range (K + 1), ‖c k S‖ ^ 2) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (pow_nonneg hθ' _)
      _ = (K + 1) * ∑ k ∈ range (K + 1), wNorm θ (c k) := by
          unfold wNorm
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => by ring
      _ ≤ (K + 1) * ∑ k ∈ range (K + 1), B k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw) (by positivity)
  · refine le_trans (le_of_eq ?_) hint
    unfold errSq
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : endDart P p = some δ
    · rw [if_pos hp, approx_sum_smul]
      have : ∑ k ∈ range (K + 1), lam k • approx P (c k) p =
          ∑ k ∈ range (K + 1), lam k • β k p :=
        Finset.sum_congr rfl fun k hk => by rw [hexp k hk p hp]
      rw [this]
    · rw [if_neg hp, zero_mul, zero_mul]

end Assembly

section Coeff

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)

/-- An old-type assignment: `H v` is the move type of `v`'s departure before the cut, or `none`. -/
abbrev Assign (V : Type*) (d : ℕ) := V → Option (MoveType V d)

open Classical in
/-- The residual vertex set left by the old departures recorded in `H` (cf. `mem_R_iff`): vertices
of `S` that have not departed and were not deleted as an earlier slot of an old departure. -/
noncomputable def residH (H : Assign V d) : Finset V :=
  P.S.filter fun z => H z = none ∧
    ∀ (x : V) (mt : MoveType V d), H x = some mt → z ∉ P.earlierAt x mt.1 mt.2

/-- The walk state at the dart `δ` **ignoring previous erasures** (remaining set `S`). -/
def dartState (δ : Option V × V) : WalkState V := ⟨P.S, δ.2, δ.1⟩

/-- Internal past types of a suffix run from the dart, ignoring previous erasures. -/
def intType (δ : Option V × V) : ∀ {i : ℕ}, Word d i → V → Option (MoveType V d)
  | 0, _, _ => none
  | _ + 1, q, a =>
    match runFrom P (dartState P δ) (Fin.tail q) with
    | some st => if st.cur = a then some (st.pred, q 0) else intType δ (Fin.tail q) a
    | none => intType δ (Fin.tail q) a

/-- The type reported at a suffix step for the old assignment `H`: "For inconsistent assignments
one can prefer the internal suffix type in any original past query". -/
def repType (δ : Option V × V) (H : Assign V d) {i : ℕ} (q : Word d i) (a : V) :
    Option (MoveType V d) :=
  match intType P δ q a with
  | some mt => some mt
  | none => H a

/-- The interpolation exponent `1 + m_i` of a joint draw: the tuple size plus the `≤ d + 2` sites
of the arrival's closed neighbourhood ("Include in each tuple the bounded-radius sites whose old
types decide whether the new arrival was already erased"). -/
def interpExp (d : ℕ) {k : ℕ} (T : Fin k → List V) : ℕ := 1 + (∑ x, (T x).length) + (d + 2)

section Poly

variable (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (M : TableMats V d 𝔗.k E)

/-- Survival of a suffix step against the old erasures of `H` (`1` if the step fails internally;
that case is killed by the internal-liveness indicator). -/
noncomputable def survH (H : Assign V d) (st : WalkState V) (ℓ : Letter d) : ℝ :=
  match P.step st ℓ with
  | some st' => if st'.cur ∈ residH P H then 1 else 0
  | none => 1

/-- **The interpolated step factor** as a polynomial in `w` (coefficient sequence), integration.md
line 52–54: "let `M_i(P)` denote the adjoint factor including survival at step `i` … Write `M_i(0)`
for empty old types. For the tuple of size `m_i` interpolate by `M_i(0)+w^{1+m_i}(M_i(P)-M_i(0))`."
Averaged over the joint draw `T` of the step (time `j + i`, dart and letter from the internal run). -/
noncomputable def stepPoly (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ} (q : Word d i)
    (ℓ : Letter d) : ℕ → (E →L[ℝ] E) :=
  match runFrom P (dartState P δ) q with
  | none => fun k => if k = 0 then ContinuousLinearMap.id ℝ E else 0
  | some st => fun k =>
    ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x (j + i) st.pred st.cur ℓ),
      (∏ x, (𝔗.law x (j + i) st.pred st.cur ℓ (T x) : ℝ)) •
        ((if k = 0 then
            M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a))
          else 0) +
         (if k = interpExp d T then
            survH P H st ℓ •
                M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, repType P δ H q a)) -
              M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a))
          else 0))

/-- Product of operator polynomials (`A` acts after `B`). -/
noncomputable def polyMul (A B : ℕ → (E →L[ℝ] E)) : ℕ → (E →L[ℝ] E) :=
  fun k => ∑ x ∈ range (k + 1), A x ∘L B (k - x)

/-- The interpolated continuation of a suffix, as an operator polynomial in `w`. -/
noncomputable def sufPoly (δ : Option V × V) (H : Assign V d) (j : ℕ) :
    ∀ {m : ℕ}, Word d m → ℕ → (E →L[ℝ] E)
  | 0, _ => fun k => if k = 0 then ContinuousLinearMap.id ℝ E else 0
  | _ + 1, q => polyMul (stepPoly P 𝔗 M δ H j (Fin.tail q) (q 0)) (sufPoly δ H j (Fin.tail q))

variable [CompleteSpace E]

open Classical in
/-- **Taylor coefficients `β_k(H)` of the integrated continuation `b_w`** at the dart `δ` for the
old assignment `H` ("Let `b_w` be the integrated continuation"): the suffix has the internally
live law from the dart (original masses), the survival against old erasures sits in the factors. -/
noncomputable def coeffVec (v : E) (δ : Option V × V) (H : Assign V d) (j m k : ℕ) : E :=
  ∑ q : Word d m, (if (runFrom P (dartState P δ) q).isSome then mass d m else 0) •
    ContinuousLinearMap.adjoint (sufPoly P 𝔗 M δ H j q k) v

end Poly

open Classical in
/-- The assignment read off a type set (the unique type at each site of a graph). -/
noncomputable def lookup (S : Finset (V × MoveType V d)) : Assign V d :=
  fun a => if h : ∃ mt, (a, mt) ∈ S then some (Classical.choose h) else none

/-- A type set has at most one type per site. -/
def IsGraph (S : Finset (V × MoveType V d)) : Prop := ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y

/-- A type set is **realizable**: each of its types is a possible past type at a site of `S`
(`pastTypesAt`: the incoming-dart tail is `none` or a `G[S]`-neighbour).  "There is at most one
such departure and there are at most `C_d` types per vertex" (algorithm.md §2). -/
def Realizable (S : Finset (V × MoveType V d)) : Prop :=
  ∀ x ∈ S, x.1 ∈ P.S ∧ some x.2 ∈ P.pastTypesAt x.1

theorem realizable_typeSet {j : ℕ} (p : Word d j) : Realizable P (typeSet P p) := by
  intro x hx
  have hx' := (Finset.mem_filter.1 hx).2
  refine ⟨P.mem_S_of_pastType p hx', ?_⟩
  rw [← hx']
  exact P.pastType_mem p x.1

theorem isGraph_typeSet {j : ℕ} (p : Word d j) : IsGraph (typeSet P p) := by
  intro x hx y hy hxy
  simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rw [hxy, hy] at hx
  exact Prod.ext hxy (Option.some.inj hx).symm

theorem lookup_typeSet {j : ℕ} (p : Word d j) : lookup (typeSet P p) = P.pastType p := by
  funext a
  unfold lookup
  split_ifs with h
  · have hc := (Finset.mem_filter.1 (Classical.choose_spec h)).2
    exact hc.symm
  · cases hp : P.pastType p a with
    | none => rfl
    | some mt =>
      exact absurd ⟨mt, by simp [typeSet, hp]⟩ h

section MobCoeff

variable (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E] (M : TableMats V d 𝔗.k E)

open Classical in
/-- **The coefficient vectors `c_{k,S}` of order `k`**: the Möbius (inclusion–exclusion) coefficients
of `S' ↦ β_k(lookup S')` on realizable type sets at distinct sites (integration.md line 71: "taking
for a type set `S` at distinct sites the alternating sum over assignments supported on its subsets
with other sites empty"), `0` on all other sets.  The categorical variable at a site ranges over its
possible types only; without this restriction the count "at most `C_d` types per vertex" behind
`coeff_bound` fails (a contraction may react to impossible reports). -/
noncomputable def coeffMob (v : E) (δ : Option V × V) (j m k : ℕ)
    (S : Finset (V × MoveType V d)) : E :=
  if IsGraph S ∧ Realizable P S then mobius (fun S' => coeffVec P 𝔗 M v δ (lookup S') j m k) S
  else 0

/-- **Expansion node** (proved; integration.md line 71: "For fixed suffix and draws expand this
coefficient as a multilinear polynomial in categorical site indicators with empty state as zero.
This is inclusion and exclusion"): `β_k(D(P)) = ∑_S 1{S ⊆ D(P)} c_{k,S}` exactly. -/
theorem approx_coeffMob (v : E) (δ : Option V × V) (j m k : ℕ) (p : Word d j) :
    approx P (coeffMob P 𝔗 M v δ j m k) p = coeffVec P 𝔗 M v δ (P.pastType p) j m k := by
  rw [approx_eq_sum_powerset, ← lookup_typeSet P p,
    ← sum_mobius (fun S' => coeffVec P 𝔗 M v δ (lookup S') j m k) (typeSet P p)]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hG : IsGraph S := fun x hx y hy hxy =>
    isGraph_typeSet P p x (Finset.mem_powerset.1 hS hx) y (Finset.mem_powerset.1 hS hy) hxy
  have hR : Realizable P S := fun x hx => realizable_typeSet P p x (Finset.mem_powerset.1 hS hx)
  simp only [coeffMob, if_pos (And.intro hG hR)]

end MobCoeff

end Coeff

/-! ## Proof of node N-ASSIGN (`contVec_eq_coeff_sum`)

* `PolyDegLE`, `polyMul_degLE`, `polyMul_eval` — operator polynomials of bounded degree; evaluation
  at `w = 1` is multiplicative above the degree.
* `liftSt`, `step_liftSt`, `runFrom_liftSt` — the actual run after a prefix with residual set `R₀`
  is the internal run (from the dart, ignoring previous erasures) cut down to `R₀`, while every
  arrival lies in `R₀`.
* `residH_pastType` — the residual set read off the old types is the actual residual set
  (`mem_R_iff`); `pastType_joinW` — the reported type at a suffix step is `repType`.
* `degBound`, `stepPoly_degLE`, `sufPoly_degLE`, `stepPoly_eval_some` — a uniform degree bound and
  the value `∑_T law(T) • survH • M(rep)` of a step factor at `w = 1`.
* `sufProd_eq_sufPoly_eval` — the survival split: `1{joinW q p live} • sufProd = 1{q internally
  live} • (sufPoly at w = 1)`.
-/

section AssignProof

variable {d : ℕ}

/-! ### Operator polynomials: degree and evaluation at `w = 1` -/

section PolyEval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem polyMul_degLE {A B : ℕ → (E →L[ℝ] E)} {a b : ℕ} (hA : PolyDegLE A a)
    (hB : PolyDegLE B b) : PolyDegLE (polyMul A B) (a + b) := by
  intro k hk
  unfold polyMul
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.mem_range] at hx
  by_cases hxa : a < x
  · rw [hA x hxa, ContinuousLinearMap.zero_comp]
  · rw [hB (k - x) (by omega), ContinuousLinearMap.comp_zero]

theorem polyMul_eval {A B : ℕ → (E →L[ℝ] E)} {a b : ℕ} (hA : PolyDegLE A a)
    (hB : PolyDegLE B b) {N : ℕ} (hN : a + b ≤ N) :
    ∑ k ∈ range (N + 1), polyMul A B k =
      (∑ k ∈ range (a + 1), A k) ∘L (∑ k ∈ range (b + 1), B k) := by
  unfold polyMul
  rw [Finset.sum_range_diag_flip (N + 1) (fun x y => A x ∘L B y)]
  have h1 : ∀ x ∈ range (N + 1), ∑ y ∈ range (N + 1 - x), A x ∘L B y =
      A x ∘L ∑ y ∈ range (b + 1), B y := by
    intro x hx
    simp only [Finset.mem_range] at hx
    rw [← ContinuousLinearMap.comp_finsetSum]
    by_cases hxa : a < x
    · rw [hA x hxa, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
    · have : N + 1 - x = (N - x) + 1 := by omega
      rw [this, sum_range_of_degLE hB (by omega)]
  rw [Finset.sum_congr rfl h1, ← ContinuousLinearMap.finsetSum_comp,
    sum_range_of_degLE hA (by omega : a ≤ N)]

end PolyEval

/-! ### The actual run versus the internal run -/

section Runs

variable {V : Type*} [DecidableEq V] (P : DirectedProblem V d)

/-- The state `st` with its remaining set cut down to `R0` (the actual state after a prefix whose
residual set is `R0`, when `st` is the internal state ignoring previous erasures). -/
def liftSt (R0 : Finset V) (st : WalkState V) : WalkState V := ⟨st.R ∩ R0, st.cur, st.pred⟩

theorem step_liftSt (R0 : Finset V) (st : WalkState V) (ℓ : Letter d) :
    P.step (liftSt R0 st) ℓ = (P.step st ℓ).bind
      (fun st' => if st'.cur ∈ R0 then some (liftSt R0 st') else none) := by
  have he : P.earlier (liftSt R0 st) ℓ.1 ℓ.2 = P.earlier st ℓ.1 ℓ.2 := rfl
  unfold DirectedProblem.step
  simp only [liftSt] at he ⊢
  rw [he]
  cases hs : P.slots st.cur st.pred (ℓ.1 ℓ.2) with
  | none => rfl
  | some u =>
    by_cases hu : u ∈ st.R
    · by_cases hu0 : u ∈ R0
      · have h1 : u ∈ st.R ∩ R0 := Finset.mem_inter.2 ⟨hu, hu0⟩
        simp only [h1, hu, hu0, if_true, Option.bind_some, Option.some.injEq,
          WalkState.mk.injEq, and_true]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
        tauto
      · have h1 : u ∉ st.R ∩ R0 := fun h => hu0 (Finset.mem_inter.1 h).2
        simp only [h1, hu, hu0, if_true, if_false, Option.bind_some]
    · have h1 : u ∉ st.R ∩ R0 := fun h => hu (Finset.mem_inter.1 h).1
      simp only [h1, hu, if_false, Option.bind_none]

theorem runFrom_liftSt (R0 : Finset V) (st0 : WalkState V) :
    ∀ {i : ℕ} (q : Word d i) (sa : WalkState V), runFrom P (liftSt R0 st0) q = some sa →
      ∃ si, runFrom P st0 q = some si ∧ sa = liftSt R0 si
  | 0, q, sa, h => by
    simp only [runFrom, Option.some.injEq] at h
    exact ⟨st0, rfl, h.symm⟩
  | i + 1, q, sa, h => by
    simp only [runFrom] at h
    obtain ⟨sb, hb, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨si', hi', rfl⟩ := runFrom_liftSt R0 st0 (Fin.tail q) sb hb
    rw [step_liftSt] at hs
    obtain ⟨s'', h'', hc⟩ := Option.bind_eq_some_iff.1 hs
    split_ifs at hc with hcur
    refine ⟨s'', ?_, (Option.some.inj hc).symm⟩
    simp only [runFrom, hi', Option.bind_some, h'']

end Runs


/-! ### Prefix data at the dart -/

section Prefix

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)

theorem run_of_endDart {j : ℕ} {p : Word d j} {δ : Option V × V} (h : endDart P p = some δ) :
    ∃ st, P.run p = some st ∧ δ = (st.pred, st.cur) := by
  unfold endDart at h
  cases hr : P.run p with
  | none => simp [hr] at h
  | some st =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨st, rfl, h.symm⟩

theorem liftSt_dartState {st : WalkState V} (hR : st.R ⊆ P.S) :
    liftSt st.R (dartState P (st.pred, st.cur)) = st := by
  cases st with
  | mk R c pr =>
    simp only [liftSt, dartState, WalkState.mk.injEq, and_true]
    exact Finset.inter_eq_right.2 hR

theorem residH_pastType {j : ℕ} {p : Word d j} {st : WalkState V} (h : P.run p = some st) :
    residH P (P.pastType p) = st.R := by
  ext z
  rw [P.mem_R_iff p st h z]
  simp only [residH, Finset.mem_filter]

theorem pastType_joinW {j : ℕ} (p : Word d j) {st : WalkState V} (hp : P.run p = some st)
    (hR : st.R ⊆ P.S) : ∀ {i : ℕ} (q : Word d i), (runFrom P st q).isSome = true → ∀ a,
      P.pastType (joinW q p) a = repType P (st.pred, st.cur) (P.pastType p) q a
  | 0, q, _, a => by
    show P.pastType p a = _
    simp [repType, intType]
  | i + 1, q, hq, a => by
    have hq' : runFrom P st (m := i + 1) q =
        (runFrom P st (Fin.tail q)).bind fun st' => P.step st' (q 0) := rfl
    rw [hq'] at hq
    obtain ⟨sb, hb⟩ : ∃ sb, runFrom P st (Fin.tail q) = some sb := by
      cases h : runFrom P st (Fin.tail q) with
      | none => rw [h] at hq; simp at hq
      | some sb => exact ⟨sb, rfl⟩
    have hb' := hb
    rw [← liftSt_dartState P hR] at hb'
    obtain ⟨si, hi, hsb⟩ := runFrom_liftSt P st.R _ (Fin.tail q) sb hb'
    have IH := pastType_joinW p hp hR (Fin.tail q) (by rw [hb]; rfl) a
    have hrun : P.run (Fin.tail (Fin.cons (q 0) (joinW (Fin.tail q) p) : Word d (j + i + 1))) =
        some (liftSt st.R si) := by
      rw [Fin.tail_cons, run_joinW, hp, ← hsb]
      exact hb
    show P.pastType (Fin.cons (q 0) (joinW (Fin.tail q) p) : Word d (j + i + 1)) a = _
    rw [P.pastType_succ_of_run _ hrun, Fin.tail_cons, Fin.cons_zero]
    simp only [repType, intType, hi, liftSt]
    by_cases hc : si.cur = a
    · simp [hc]
    · simp only [hc, if_false]
      rw [IH]
      rfl

end Prefix

/-! ### Degree bound and evaluation of the interpolated factors -/

section StepEval

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗.k E)

/-- A degree bound for all interpolated step factors at times `j + i`, `i < m`. -/
noncomputable def degBound (j m : ℕ) : ℕ :=
  ((range m) ×ˢ (univ : Finset (Option V × V × Letter d))).sup fun x =>
    (Fintype.piFinset fun y => 𝔗.supp y (j + x.1) x.2.1 x.2.2.1 x.2.2.2).sup (interpExp d)

theorem interpExp_le_degBound {j m i : ℕ} (hi : i < m) (pr : Option V) (c : V) (ℓ : Letter d)
    {T : Fin 𝔗.k → List V} (hT : T ∈ Fintype.piFinset fun y => 𝔗.supp y (j + i) pr c ℓ) :
    interpExp d T ≤ degBound 𝔗 j m := by
  have h1 : interpExp d T ≤
      (Fintype.piFinset fun y => 𝔗.supp y (j + i) pr c ℓ).sup (interpExp d) :=
    Finset.le_sup (f := interpExp d) hT
  refine h1.trans ?_
  unfold degBound
  have hx : (i, pr, c, ℓ) ∈ (range m) ×ˢ (univ : Finset (Option V × V × Letter d)) :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_univ _⟩
  have h2 := Finset.le_sup (f := fun x : ℕ × Option V × V × Letter d =>
    (Fintype.piFinset fun y => 𝔗.supp y (j + x.1) x.2.1 x.2.2.1 x.2.2.2).sup (interpExp d)) hx
  exact h2

theorem stepPoly_degLE (δ : Option V × V) (H : Assign V d) {j m i : ℕ} (hi : i < m)
    (q : Word d i) (ℓ : Letter d) :
    PolyDegLE (stepPoly P 𝔗 M δ H j q ℓ) (degBound 𝔗 j m) := by
  intro k hk
  unfold stepPoly
  cases h : runFrom P (dartState P δ) q with
  | none =>
    simp only
    rw [if_neg (by omega)]
  | some st =>
    simp only
    refine Finset.sum_eq_zero fun T hT => ?_
    have he := interpExp_le_degBound 𝔗 hi st.pred st.cur ℓ hT
    rw [if_neg (by omega), if_neg (by omega), add_zero, smul_zero]

theorem stepPoly_eval_none (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ}
    (q : Word d i) (ℓ : Letter d) (h : runFrom P (dartState P δ) q = none) (N : ℕ) :
    ∑ k ∈ range (N + 1), stepPoly P 𝔗 M δ H j q ℓ k = ContinuousLinearMap.id ℝ E := by
  unfold stepPoly
  rw [h]
  simp only
  rw [Finset.sum_ite_eq' (range (N + 1)) 0, if_pos (Finset.mem_range.2 (Nat.succ_pos N))]

theorem stepPoly_eval_some (δ : Option V × V) (H : Assign V d) {j m i : ℕ} (hi : i < m)
    (q : Word d i) (ℓ : Letter d) {st : WalkState V} (h : runFrom P (dartState P δ) q = some st)
    {N : ℕ} (hN : degBound 𝔗 j m ≤ N) :
    ∑ k ∈ range (N + 1), stepPoly P 𝔗 M δ H j q ℓ k =
      ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x (j + i) st.pred st.cur ℓ),
        (∏ x, (𝔗.law x (j + i) st.pred st.cur ℓ (T x) : ℝ)) •
          (survH P H st ℓ •
            M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, repType P δ H q a))) := by
  unfold stepPoly
  rw [h]
  simp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  have he := interpExp_le_degBound 𝔗 hi st.pred st.cur ℓ hT
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' (range (N + 1)) 0,
    Finset.sum_ite_eq' (range (N + 1)) (interpExp d T),
    if_pos (Finset.mem_range.2 (Nat.succ_pos N)), if_pos (Finset.mem_range.2 (by omega)),
    add_sub_cancel]

theorem sufPoly_degLE (δ : Option V × V) (H : Assign V d) {j m : ℕ} :
    ∀ {i : ℕ} (q : Word d i), i ≤ m →
      PolyDegLE (sufPoly P 𝔗 M δ H j q) (i * degBound 𝔗 j m)
  | 0, q, _ => by
    intro k hk
    show (if k = 0 then ContinuousLinearMap.id ℝ E else 0) = 0
    rw [if_neg (by omega)]
  | i + 1, q, hi => by
    have h := polyMul_degLE (stepPoly_degLE P 𝔗 M δ H (j := j) (m := m) (i := i) (by omega)
      (Fin.tail q) (q 0)) (sufPoly_degLE δ H (j := j) (m := m) (i := i) (Fin.tail q) (by omega))
    rw [show degBound 𝔗 j m + i * degBound 𝔗 j m = (i + 1) * degBound 𝔗 j m by ring] at h
    show PolyDegLE (polyMul (stepPoly P 𝔗 M δ H j (Fin.tail q) (q 0))
      (sufPoly P 𝔗 M δ H j (Fin.tail q))) _
    exact h

end StepEval


/-! ### The continuation equals the interpolated continuation at `w = 1` -/

section Claim

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗.k E)

open Classical in
/-- **The survival split** (integration.md line 44): for a live prefix `p` with end state `st`, the
continuation over a suffix `q` with full survival equals the interpolated continuation at `w = 1`
for the old assignment `pastType p`, with the internally live indicator from the dart. -/
theorem sufProd_eq_sufPoly_eval {j m : ℕ} (p : Word d j) {st : WalkState V}
    (hp : P.run p = some st) (hR : st.R ⊆ P.S) :
    ∀ {i : ℕ} (q : Word d i), i ≤ m →
      (if P.live (joinW q p) then sufProd P 𝔗 M (joinW q p) else 0) =
        (if (runFrom P (dartState P (st.pred, st.cur)) q).isSome then
          ∑ k ∈ range (i * degBound 𝔗 j m + 1),
            sufPoly P 𝔗 M (st.pred, st.cur) (P.pastType p) j q k else 0)
  | 0, q, _ => by
    have hl : P.live (joinW q p) := by
      show (P.run p).isSome = true
      rw [hp]; rfl
    have h0 : (runFrom P (dartState P (st.pred, st.cur)) q).isSome = true := rfl
    rw [if_pos hl, if_pos h0]
    show ContinuousLinearMap.id ℝ E =
      ∑ k ∈ range (0 * degBound 𝔗 j m + 1), (if k = 0 then ContinuousLinearMap.id ℝ E else 0)
    simp
  | i + 1, q, hi => by
    have IH := sufProd_eq_sufPoly_eval p hp hR (m := m) (i := i) (Fin.tail q) (by omega)
    -- the evaluation of the product polynomial
    have hsplit : ∑ k ∈ range ((i + 1) * degBound 𝔗 j m + 1), sufPoly P 𝔗 M (st.pred, st.cur) (P.pastType p) j q k =
        (∑ k ∈ range (degBound 𝔗 j m + 1), stepPoly P 𝔗 M (st.pred, st.cur) (P.pastType p) j (Fin.tail q) (q 0) k) ∘L
          (∑ k ∈ range (i * degBound 𝔗 j m + 1), sufPoly P 𝔗 M (st.pred, st.cur) (P.pastType p) j (Fin.tail q) k) := by
      show ∑ k ∈ range ((i + 1) * degBound 𝔗 j m + 1), polyMul (stepPoly P 𝔗 M (st.pred, st.cur) (P.pastType p) j (Fin.tail q) (q 0))
        (sufPoly P 𝔗 M (st.pred, st.cur) (P.pastType p) j (Fin.tail q)) k = _
      exact polyMul_eval (stepPoly_degLE P 𝔗 M (st.pred, st.cur) (P.pastType p) (j := j) (m := m) (i := i) (by omega) _ _)
        (sufPoly_degLE P 𝔗 M (st.pred, st.cur) (P.pastType p) (j := j) (m := m) (Fin.tail q) (by omega)) (le_of_eq (by ring))
    rw [hsplit]
    -- unfold the continuation one step
    have hsuf : sufProd P 𝔗 M (joinW q p) =
        tableStep P 𝔗 M (joinW (Fin.tail q) p) (q 0) ∘L sufProd P 𝔗 M (joinW (Fin.tail q) p) := by
      show tableStep P 𝔗 M (Fin.tail (Fin.cons (q 0) (joinW (Fin.tail q) p) : Word d (j + i + 1)))
          ((Fin.cons (q 0) (joinW (Fin.tail q) p) : Word d (j + i + 1)) 0) ∘L
        sufProd P 𝔗 M (m := i)
          (Fin.tail (Fin.cons (q 0) (joinW (Fin.tail q) p) : Word d (j + i + 1))) = _
      rw [Fin.tail_cons, Fin.cons_zero]
    rw [hsuf]
    have hrunq : P.run (joinW q p) = runFrom P st q := by rw [run_joinW, hp]; rfl
    have hrunq' : P.run (joinW (Fin.tail q) p) = runFrom P st (Fin.tail q) := by
      rw [run_joinW, hp]; rfl
    have hstepq : runFrom P st q = (runFrom P st (Fin.tail q)).bind fun s => P.step s (q 0) := rfl
    have hintq : runFrom P (dartState P (st.pred, st.cur)) q =
        (runFrom P (dartState P (st.pred, st.cur)) (Fin.tail q)).bind fun s => P.step s (q 0) := rfl
    have hlive : ∀ {t : ℕ} (w : Word d t), P.live w ↔ (P.run w).isSome = true := fun _ => Iff.rfl
    cases ha : runFrom P st (Fin.tail q) with
    | none =>
      have hnl : ¬ P.live (joinW q p) := by
        rw [hlive, hrunq, hstepq, ha]; simp
      have hnl' : ¬ P.live (joinW (Fin.tail q) p) := by
        rw [hlive, hrunq', ha]; simp
      rw [if_neg hnl]
      rw [if_neg hnl'] at IH
      by_cases hI : (runFrom P (dartState P (st.pred, st.cur)) (Fin.tail q)).isSome = true
      · rw [if_pos hI] at IH
        rw [← IH, ContinuousLinearMap.comp_zero]
        simp
      · have hI' : ¬ (runFrom P (dartState P (st.pred, st.cur)) q).isSome = true := by
          rw [hintq]
          cases hh : runFrom P (dartState P (st.pred, st.cur)) (Fin.tail q) with
          | none => simp
          | some _ => rw [hh] at hI; simp at hI
        rw [if_neg hI']
    | some sa =>
      have ha' := ha
      rw [← liftSt_dartState P hR] at ha'
      obtain ⟨si, hsi, rfl⟩ := runFrom_liftSt P st.R _ (Fin.tail q) sa ha'
      have hl' : P.live (joinW (Fin.tail q) p) := by rw [hlive, hrunq', ha]; rfl
      have hsi' : (runFrom P (dartState P (st.pred, st.cur)) (Fin.tail q)).isSome = true := by rw [hsi]; rfl
      rw [if_pos hl', if_pos hsi'] at IH
      rw [IH]
      -- the table step at the live history `joinW (tail q) p`
      have hrun' : P.run (joinW (Fin.tail q) p) = some (liftSt st.R si) := by rw [hrunq', ha]
      have hpt := pastType_joinW P p hp hR (Fin.tail q) (by rw [ha]; rfl)
      have htab : tableStep P 𝔗 M (joinW (Fin.tail q) p) (q 0) =
          ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x (j + i) si.pred si.cur (q 0)),
            (∏ x, (𝔗.law x (j + i) si.pred si.cur (q 0) (T x) : ℝ)) •
              M (j + i) si.pred si.cur (q 0)
                (fun x => (T x).map fun a => (a, repType P (st.pred, st.cur) (P.pastType p) (Fin.tail q) a)) := by
        unfold tableStep
        rw [hrun']
        simp only [liftSt]
        refine Finset.sum_congr rfl fun T _ => ?_
        congr 2
        funext x
        exact List.map_congr_left fun a _ => by rw [hpt a]
      have hev := stepPoly_eval_some P 𝔗 M (st.pred, st.cur) (P.pastType p) (j := j) (m := m) (i := i) (by omega)
        (Fin.tail q) (q 0) hsi (N := degBound 𝔗 j m) le_rfl
      rw [hev, htab]
      have hstep_a : runFrom P st q = (P.step si (q 0)).bind
          (fun st' => if st'.cur ∈ st.R then some (liftSt st.R st') else none) := by
        rw [hstepq, ha, Option.bind_some, step_liftSt]
      have hstep_i : runFrom P (dartState P (st.pred, st.cur)) q = P.step si (q 0) := by
        rw [hintq, hsi, Option.bind_some]
      have hres : residH P (P.pastType p) = st.R := residH_pastType P hp
      cases hs : P.step si (q 0) with
      | none =>
        have hnl : ¬ P.live (joinW q p) := by
          rw [hlive, hrunq, hstep_a, hs]; simp
        have hni : ¬ (runFrom P (dartState P (st.pred, st.cur)) q).isSome = true := by
          rw [hstep_i, hs]; simp
        rw [if_neg hnl, if_neg hni]
      | some s' =>
        have hsurv : survH P (P.pastType p) si (q 0) = if s'.cur ∈ st.R then 1 else 0 := by
          unfold survH
          rw [hs]
          simp only [hres]
        have hli : (runFrom P (dartState P (st.pred, st.cur)) q).isSome = true := by rw [hstep_i, hs]; rfl
        rw [if_pos hli, hsurv]
        by_cases hc : s'.cur ∈ st.R
        · have hl : P.live (joinW q p) := by
            rw [hlive, hrunq, hstep_a, hs, Option.bind_some, if_pos hc]; rfl
          rw [if_pos hl, if_pos hc]
          simp only [one_smul]
        · have hnl : ¬ P.live (joinW q p) := by
            rw [hlive, hrunq, hstep_a, hs, Option.bind_some, if_neg hc]; simp
          rw [if_neg hnl, if_neg hc]
          simp only [zero_smul, smul_zero, Finset.sum_const_zero, ContinuousLinearMap.zero_comp]

end Claim

section Final

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (M : TableMats V d 𝔗.k E)

theorem contVec_eq_coeff_sum_proof (v : E) (j m : ℕ) (δ : Option V × V) :
    ∃ D : ℕ, (∀ (H : Assign V d) (k : ℕ), D < k → coeffVec P 𝔗 M v δ H j m k = 0) ∧
      ∀ p : Word d j, endDart P p = some δ →
        contVec P 𝔗 M v j m p = ∑ k ∈ range (D + 1), coeffVec P 𝔗 M v δ (P.pastType p) j m k := by
  refine ⟨m * degBound 𝔗 j m, ?_, ?_⟩
  · intro H k hk
    unfold coeffVec
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [sufPoly_degLE P 𝔗 M δ H (j := j) (m := m) q le_rfl k hk, map_zero,
      _root_.zero_apply, smul_zero]
  · intro p hp
    obtain ⟨st, hst, rfl⟩ := run_of_endDart P hp
    have hR : st.R ⊆ P.S := (P.run_inv p st hst).sub
    unfold contVec coeffVec
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.smul_sum, ← _root_.sum_apply, ← map_sum]
    have h := sufProd_eq_sufPoly_eval P 𝔗 M (m := m) p hst hR q le_rfl
    classical
    by_cases hl : P.live (joinW q p)
    · rw [if_pos hl] at h
      by_cases hi : (runFrom P (dartState P (st.pred, st.cur)) q).isSome = true
      · rw [if_pos hi] at h
        rw [if_pos hl, if_pos hi, h]
      · rw [if_neg hi] at h
        rw [if_pos hl, if_neg hi, h, map_zero, _root_.zero_apply, smul_zero,
          zero_smul]
    · rw [if_neg hl] at h
      by_cases hi : (runFrom P (dartState P (st.pred, st.cur)) q).isSome = true
      · rw [if_pos hi] at h
        rw [if_neg hl, if_pos hi, ← h, map_zero, _root_.zero_apply, smul_zero,
          zero_smul]
      · rw [if_neg hl, if_neg hi, zero_smul, zero_smul]

end Final

end AssignProof

/-! ## Proof of node N-TUBE (`tube_bound`)

integration.md lines 56–58.  Helpers: `IntegT14Cx` (complex evaluation in real-pair form,
N-FACTOR `Cx.factor_pn_le`, `Cx.shape_pn_le`), `IntegT14A2` (joint-tuple (A2), tube weight,
neighbourhood matrix, Schur bound), `IntegT14I12` ((I12) from a state with `|S| ≤ n`).

* `adjPoly`, `adjPoly_polyMul`, `adjPoly_stepPoly_some` — adjoint polynomials; the adjoint step
  factor has the interpolation shape `∑_T w_T (1{k=0} A_T + 1{k=e_T} (B_T − A_T))`;
* `untouched_eq` — a step whose tuple and arrival neighbourhood avoid the old departure sites
  is not interpolated ("`1_{tuple touches P}`");
* `step_pn_le` — the step factor on the tube has norm `≤ 1 + r K_a ∑_{v∈F} J'(cur, v)`;
* `sufPoly_pn_le`, `nprod_le_exp` — the suffix product is at most
  `exp(r K_a v(Q)ᵀ J' v(P))` ("Conditional independence and (A2) bound the mean of the product of
  the norms by `\exp(C_a r v(Q)^\top Jv(P))`");
* `pair_coeffVec` — `b_z` (real and imaginary parts) is the mixture over suffixes;
* `tube_bound_proof` — Cauchy–Schwarz, then (I13) `bilinear_exp_moment` with the two (I12)
  self-moments ("Thus by (I13) and Jensen the norm of `b_w` in live prefix `L²` is at most
  `(n+2)^C` throughout a fixed tube").
-/

section TubeProof

variable {d : ℕ}

section AdjPoly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The coefficientwise adjoint of an operator polynomial. -/
noncomputable def adjPoly (A : ℕ → (E →L[ℝ] E)) : ℕ → (E →L[ℝ] E) :=
  fun k => ContinuousLinearMap.adjoint (A k)

theorem adjPoly_degLE {A : ℕ → (E →L[ℝ] E)} {a : ℕ} (h : PolyDegLE A a) :
    PolyDegLE (adjPoly A) a := by
  intro k hk
  simp [adjPoly, h k hk]

theorem adjPoly_polyMul (A B : ℕ → (E →L[ℝ] E)) :
    adjPoly (polyMul A B) = fun k => ∑ x ∈ range (k + 1), adjPoly B x ∘L adjPoly A (k - x) := by
  funext k
  simp only [adjPoly, polyMul, map_sum, ContinuousLinearMap.adjoint_comp]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_range] at hx
  rw [show k + 1 - 1 - x = k - x by omega, show k - (k - x) = x by omega]

end AdjPoly


section Step

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (M : TableMats V d 𝔗.k E)

/-- The adjoint step polynomial at an internally live step has the interpolation shape. -/
theorem adjPoly_stepPoly_some (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ}
    (q : Word d i) (ℓ : Letter d) {st : WalkState V}
    (h : runFrom P (dartState P δ) q = some st) :
    adjPoly (stepPoly P 𝔗 M δ H j q ℓ) = fun k =>
      ∑ T ∈ Fintype.piFinset (fun x => 𝔗.supp x (j + i) st.pred st.cur ℓ),
        (∏ x, (𝔗.law x (j + i) st.pred st.cur ℓ (T x) : ℝ)) •
          ((if k = 0 then ContinuousLinearMap.adjoint
              (M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a)))
            else 0) +
           (if k = interpExp d T then
              ContinuousLinearMap.adjoint (survH P H st ℓ •
                M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, repType P δ H q a))) -
              ContinuousLinearMap.adjoint
                (M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a)))
            else 0)) := by
  funext k
  unfold adjPoly stepPoly
  rw [h]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  rw [map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp [map_sub]

/-- **Untouched steps are not interpolated**: if no site with an old type lies in the tuple, at
the arrival, or next to the arrival, then the factor with old types equals the factor without. -/
theorem untouched_eq (δ : Option V × V) (H : Assign V d) (F : Finset V)
    (hF : ∀ a, H a ≠ none → a ∈ F) (hFS : ∀ a ∈ F, a ∈ P.S) (j : ℕ) {i : ℕ} (q : Word d i)
    (ℓ : Letter d) (st : WalkState V) (hst : st.R ⊆ P.S) (T : Fin 𝔗.k → List V)
    (hT : ∀ v ∈ F, (∀ x, v ∉ T x) ∧
      ∀ s', P.step st ℓ = some s' → v ≠ s'.cur ∧ ¬ (I12.Gs P).Adj s'.cur v) :
    survH P H st ℓ •
        M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, repType P δ H q a)) =
      M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a)) := by
  have hrep : (fun x => (T x).map fun a => (a, repType P δ H q a)) =
      (fun x => (T x).map fun a => (a, intType P δ q a)) := by
    funext x
    refine List.map_congr_left fun a ha => ?_
    unfold repType
    cases hi : intType P δ q a with
    | some mt => rfl
    | none =>
      simp only
      by_contra hne
      have haF : a ∈ F := hF a (fun h0 => hne (by rw [h0]))
      exact (hT a haF).1 x ha
  have hsurv : survH P H st ℓ = 1 := by
    unfold survH
    cases hs : P.step st ℓ with
    | none => rfl
    | some s' =>
      simp only
      rw [if_pos]
      obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs
      simp only [residH, Finset.mem_filter]
      refine ⟨hst huR, ?_, ?_⟩
      · by_contra hne
        exact ((hT u (hF u hne)).2 _ hs).1 rfl
      · intro x mt hx hux
        have hxF := hF x (by rw [hx]; exact Option.some_ne_none _)
        obtain ⟨j', -, hj'⟩ := P.mem_earlier.1 hux
        have hadj : P.G.Adj x u := (P.slot_adj _ _ _ _ hj').1
        exact ((hT x hxF).2 _ hs).2 ⟨hadj.symm, hst huR, hFS x hxF⟩
  rw [hrep, hsurv, one_smul]

theorem survH_cases (H : Assign V d) (st : WalkState V) (ℓ : Letter d) :
    survH P H st ℓ = 0 ∨ survH P H st ℓ = 1 := by
  unfold survH
  split
  · split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inr rfl

theorem norm_survH_smul_le (H : Assign V d) (st : WalkState V) (ℓ : Letter d) {A : E →L[ℝ] E}
    (hA : ‖A‖ ≤ 1) : ‖survH P H st ℓ • A‖ ≤ 1 := by
  rcases survH_cases P H st ℓ with h | h <;> rw [h]
  · simp
  · rw [one_smul]; exact hA

/-- **The step factor on the tube** (integration.md lines 56–57): at an internally live step with
current vertex `c`, the complexified adjoint factor has norm
`≤ 1 + r K_a ∑_{v ∈ F} (1+C_J)^{k₀} (J(c,v) + nbr2(c,v))`, `F` the sites with old types. -/
theorem step_pn_le {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a) (hCJ : 0 ≤ CJ) {J : V → V → ℝ}
    (hJ : RowColBounded J CJ) (hA2 : 𝔗.A2 a J) (hk : 𝔗.k ≤ k₀)
    (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (δ : Option V × V) (H : Assign V d) (F : Finset V)
    (hF : ∀ a, H a ≠ none → a ∈ F) (hFS : ∀ a ∈ F, a ∈ P.S) (j m : ℕ) {i : ℕ} (hi : i < m)
    (q : Word d i) (ℓ : Letter d) {st : WalkState V}
    (h : runFrom P (dartState P δ) q = some st) (hc : st.cur ∈ st.R) (hst : st.R ⊆ P.S)
    {r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a / 2) {z : ℂ} (hz : z ∈ InterpLog.tube r) (y : E × E) :
    Cx.pn (Cx.cxEval (adjPoly (stepPoly P 𝔗 M δ H j q ℓ)) (degBound 𝔗 j m) z y) ≤
      (1 + r * tubeK d a * ∑ v ∈ F, (1 + CJ) ^ k₀ * (J st.cur v + nbr2 P st.cur v)) *
        Cx.pn y := by
  classical
  rw [adjPoly_stepPoly_some P 𝔗 M δ H j q ℓ h]
  set PF := Fintype.piFinset (fun x => 𝔗.supp x (j + i) st.pred st.cur ℓ) with hPF
  set w : (Fin 𝔗.k → List V) → ℝ := fun T => ∏ x, (𝔗.law x (j + i) st.pred st.cur ℓ (T x) : ℝ)
    with hw
  set Mi : (Fin 𝔗.k → List V) → E →L[ℝ] E := fun T =>
    M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a)) with hMi
  set Mr : (Fin 𝔗.k → List V) → E →L[ℝ] E := fun T =>
    M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, repType P δ H q a)) with hMr
  have hw0 : ∀ T, 0 ≤ w T := fun T => 𝔗.prod_law_nonneg _ _ _ _ T
  have hnA : ∀ T, ‖ContinuousLinearMap.adjoint (Mi T)‖ ≤ 1 := fun T => by
    rw [LinearIsometryEquiv.norm_map]; exact hM _ _ _ _ _
  have hnB : ∀ T, ‖ContinuousLinearMap.adjoint (survH P H st ℓ • Mr T)‖ ≤ 1 := fun T => by
    rw [LinearIsometryEquiv.norm_map]; exact norm_survH_smul_le P H st ℓ (hM _ _ _ _ _)
  have hN : ∀ T ∈ PF, interpExp d T ≤ degBound 𝔗 j m := fun T hT =>
    interpExp_le_degBound 𝔗 hi st.pred st.cur ℓ hT
  refine (Cx.shape_pn_le PF w hw0 (fun T => ContinuousLinearMap.adjoint (Mi T))
    (fun T => ContinuousLinearMap.adjoint (survH P H st ℓ • Mr T)) hnA hnB
    (fun T => interpExp d T) hN hr hz y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Cx.pn_nonneg y)
  set K := tubeK d a with hK
  have hK0 : 0 < K := tubeK_pos d ha
  set es : (Fin 𝔗.k → List V) → ℝ := fun T => Real.exp (a * ∑ x, ((T x).length : ℝ)) with hes
  set cnt : (Fin 𝔗.k → List V) → V → ℝ := fun T v =>
    (∑ x, if v ∈ T x then (1 : ℝ) else 0) + nbr2 P st.cur v with hcnt
  have hcnt0 : ∀ T v, 0 ≤ cnt T v := fun T v =>
    add_nonneg (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num) (nbr2_nonneg P _ _)
  -- the touch bound for one joint tuple
  have hTb : ∀ T ∈ PF, (if ContinuousLinearMap.adjoint (Mi T) =
        ContinuousLinearMap.adjoint (survH P H st ℓ • Mr T) then 0
      else 2 * (interpExp d T : ℝ) * r * (1 + r) ^ (interpExp d T - 1)) ≤
      r * K * (es T * ∑ v ∈ F, cnt T v) := by
    intro T _
    split_ifs with hAB
    · exact mul_nonneg (mul_nonneg hr hK0.le) (mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun v _ => hcnt0 T v))
    · have htouch : ∃ v ∈ F, 1 ≤ cnt T v := by
        by_contra hnt
        push Not at hnt
        apply hAB
        congr 1
        refine (untouched_eq P 𝔗 M δ H F hF hFS j q ℓ st hst T fun v hv => ⟨fun x hvx => ?_,
          fun s' hs' => ⟨fun hvs => ?_, fun hadj => ?_⟩⟩).symm
        · have h1 : 1 ≤ ∑ x', (if v ∈ T x' then (1 : ℝ) else 0) :=
            le_trans (by rw [if_pos hvx]) (Finset.single_le_sum (f := fun x' =>
              if v ∈ T x' then (1 : ℝ) else 0) (fun x' _ => by split_ifs <;> norm_num)
              (Finset.mem_univ x))
          have := hnt v hv
          simp only [hcnt] at this
          linarith [nbr2_nonneg P st.cur v]
        · obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs'
          have hcu : (I12.Gs P).Adj st.cur u := ⟨(P.slot_adj _ _ _ _ hu).1, hst hc, hst huR⟩
          have h1 := le_nbr2 P hcu (Or.inl hvs)
          have := hnt v hv
          simp only [hcnt] at this
          linarith [Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
            (show (0 : ℝ) ≤ if v ∈ T x then 1 else 0 by split_ifs <;> norm_num))]
        · obtain ⟨u, hu, huR, rfl⟩ := P.step_eq_some hs'
          have hcu : (I12.Gs P).Adj st.cur u := ⟨(P.slot_adj _ _ _ _ hu).1, hst hc, hst huR⟩
          have h1 := le_nbr2 P hcu (Or.inr hadj)
          have := hnt v hv
          simp only [hcnt] at this
          linarith [Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
            (show (0 : ℝ) ≤ if v ∈ T x then 1 else 0 by split_ifs <;> norm_num))]
      obtain ⟨v, hv, hv1⟩ := htouch
      have hsum1 : 1 ≤ ∑ v ∈ F, cnt T v :=
        hv1.trans (Finset.single_le_sum (fun v _ => hcnt0 T v) hv)
      have hg := tube_weight_le d (∑ x, (T x).length) ha hr hra
      have hcast : Real.exp (a * ((∑ x, (T x).length : ℕ) : ℝ)) = es T := by
        simp only [hes]; push_cast; rfl
      rw [hcast] at hg
      have hie : interpExp d T = 1 + (∑ x, (T x).length) + (d + 2) := rfl
      rw [hie]
      calc 2 * ((1 + (∑ x, (T x).length) + (d + 2) : ℕ) : ℝ) * r *
            (1 + r) ^ (1 + (∑ x, (T x).length) + (d + 2) - 1)
          ≤ r * K * es T := hg
        _ = r * K * (es T * 1) := by ring
        _ ≤ r * K * (es T * ∑ v ∈ F, cnt T v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum1 (Real.exp_pos _).le)
              (mul_nonneg hr hK0.le)
  have hsumw : ∑ T ∈ PF, w T = 1 := 𝔗.sum_prod_law _ _ _ _
  calc ∑ T ∈ PF, w T * (1 + if ContinuousLinearMap.adjoint (Mi T) =
          ContinuousLinearMap.adjoint (survH P H st ℓ • Mr T) then 0
        else 2 * (interpExp d T : ℝ) * r * (1 + r) ^ (interpExp d T - 1))
      ≤ ∑ T ∈ PF, w T * (1 + r * K * (es T * ∑ v ∈ F, cnt T v)) :=
        Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (hTb T hT)) (hw0 T)
    _ = 1 + r * K * ∑ v ∈ F, (∑ T ∈ PF, w T * es T * (∑ x, if v ∈ T x then (1 : ℝ) else 0) +
          nbr2 P st.cur v * ∑ T ∈ PF, w T * es T) := by
        have e1 : ∑ T ∈ PF, w T * (1 + r * K * (es T * ∑ v ∈ F, cnt T v)) =
            ∑ T ∈ PF, w T + ∑ T ∈ PF, ∑ v ∈ F, r * K * (w T * es T * cnt T v) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, mul_add, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun v _ => by ring
        have e2 : ∑ T ∈ PF, ∑ v ∈ F, r * K * (w T * es T * cnt T v) =
            r * K * ∑ v ∈ F, (∑ T ∈ PF, w T * es T * (∑ x, if v ∈ T x then (1 : ℝ) else 0) +
              nbr2 P st.cur v * ∑ T ∈ PF, w T * es T) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum, Finset.mul_sum (s := PF) (a := nbr2 P st.cur v),
            ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          simp only [hcnt]
          ring
        rw [e1, e2, hsumw]
    _ ≤ 1 + r * K * ∑ v ∈ F, ((1 + CJ) ^ k₀ * J st.cur v + nbr2 P st.cur v * (1 + CJ) ^ k₀) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
          add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (nbr2_nonneg P _ _)))
          (mul_nonneg hr hK0.le))
        · exact joint_exp_mem_le 𝔗 ha.le hCJ hJ hA2 hk _ _ _ _ v
        · exact joint_exp_le 𝔗 hCJ hJ hA2 hk _ _ _ _
    _ = 1 + r * K * ∑ v ∈ F, (1 + CJ) ^ k₀ * (J st.cur v + nbr2 P st.cur v) := by
        congr 2
        refine Finset.sum_congr rfl fun v _ => by ring

end Step

section ProdBound

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (M : TableMats V d 𝔗.k E)

/-- The norm bound of one step factor: `1 + ρ X(cur)` at an internally live step. -/
noncomputable def nstep (δ : Option V × V) (ρ : ℝ) (X : V → ℝ) {i : ℕ} (q : Word d i) : ℝ :=
  match runFrom P (dartState P δ) q with
  | some st => 1 + ρ * X st.cur
  | none => 1

/-- The product of the step bounds along a suffix. -/
noncomputable def nprod (δ : Option V × V) (ρ : ℝ) (X : V → ℝ) : ∀ {i : ℕ}, Word d i → ℝ
  | 0, _ => 1
  | _ + 1, q => nstep P δ ρ X (Fin.tail q) * nprod δ ρ X (Fin.tail q)

theorem nstep_nonneg (δ : Option V × V) {ρ : ℝ} {X : V → ℝ} (hρX : ∀ c, 0 ≤ ρ * X c) {i : ℕ}
    (q : Word d i) : 0 ≤ nstep P δ ρ X q := by
  unfold nstep
  split
  · linarith [hρX ‹WalkState V›.cur]
  · exact zero_le_one

theorem nprod_nonneg (δ : Option V × V) {ρ : ℝ} {X : V → ℝ} (hρX : ∀ c, 0 ≤ ρ * X c) :
    ∀ {i : ℕ} (q : Word d i), 0 ≤ nprod P δ ρ X q
  | 0, _ => zero_le_one
  | _ + 1, q => mul_nonneg (nstep_nonneg P δ hρX _) (nprod_nonneg δ hρX (Fin.tail q))

/-- The step bound at an internally dead step (the factor is the identity). -/
theorem step_pn_none (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ} (q : Word d i)
    (ℓ : Letter d) (h : runFrom P (dartState P δ) q = none) (N : ℕ) (z : ℂ) (y : E × E) :
    Cx.cxEval (adjPoly (stepPoly P 𝔗 M δ H j q ℓ)) N z y = y := by
  unfold Cx.cxEval adjPoly stepPoly
  rw [h]
  simp only
  rw [Finset.sum_eq_single 0]
  · simp [Cx.cmul_one, ContinuousLinearMap.adjoint_id]
    rfl
  · intro k _ hk
    simp [hk, Cx.dg_zero, Cx.cmul_zero]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h0

/-- **The suffix bound**: the complexified adjoint interpolated continuation of a suffix has norm
at most the product of the step bounds. -/
theorem sufPoly_pn_le (δ : Option V × V) (H : Assign V d) (j m : ℕ) {ρ : ℝ} {X : V → ℝ}
    (hρX : ∀ c, 0 ≤ ρ * X c) (z : ℂ)
    (hstep : ∀ i < m, ∀ (q : Word d i) (ℓ : Letter d) (y : E × E),
      Cx.pn (Cx.cxEval (adjPoly (stepPoly P 𝔗 M δ H j q ℓ)) (degBound 𝔗 j m) z y) ≤
        nstep P δ ρ X q * Cx.pn y) :
    ∀ {i : ℕ} (q : Word d i), i ≤ m → ∀ y : E × E,
      Cx.pn (Cx.cxEval (adjPoly (sufPoly P 𝔗 M δ H j q)) (i * degBound 𝔗 j m) z y) ≤
        nprod P δ ρ X q * Cx.pn y
  | 0, q, _, y => by
    have : Cx.cxEval (adjPoly (sufPoly P 𝔗 M δ H j q)) (0 * degBound 𝔗 j m) z y = y := by
      unfold Cx.cxEval adjPoly
      show ∑ k ∈ range (0 * degBound 𝔗 j m + 1), Cx.cmul (z ^ k) (Cx.dg
        (ContinuousLinearMap.adjoint (if k = 0 then ContinuousLinearMap.id ℝ E else 0)) y) = y
      simp [Cx.cmul_one, ContinuousLinearMap.adjoint_id]
      rfl
    rw [this]
    exact le_of_eq (one_mul _).symm
  | i + 1, q, hi, y => by
    have hpoly : adjPoly (sufPoly P 𝔗 M δ H j q) = fun k => ∑ x ∈ range (k + 1),
        adjPoly (sufPoly P 𝔗 M δ H j (Fin.tail q)) x ∘L
          adjPoly (stepPoly P 𝔗 M δ H j (Fin.tail q) (q 0)) (k - x) :=
      adjPoly_polyMul _ _
    rw [hpoly, Cx.cxEval_mul (adjPoly_degLE (sufPoly_degLE P 𝔗 M δ H (j := j) (m := m)
      (Fin.tail q) (by omega))) (adjPoly_degLE (stepPoly_degLE P 𝔗 M δ H (j := j) (m := m)
      (i := i) (by omega) (Fin.tail q) (q 0))) (le_of_eq (by ring))]
    have h1 := sufPoly_pn_le δ H j m hρX z hstep (Fin.tail q) (by omega)
      (Cx.cxEval (adjPoly (stepPoly P 𝔗 M δ H j (Fin.tail q) (q 0))) (degBound 𝔗 j m) z y)
    have h2 := hstep i (by omega) (Fin.tail q) (q 0) y
    show _ ≤ nstep P δ ρ X (Fin.tail q) * nprod P δ ρ X (Fin.tail q) * Cx.pn y
    calc _ ≤ nprod P δ ρ X (Fin.tail q) *
          Cx.pn (Cx.cxEval (adjPoly (stepPoly P 𝔗 M δ H j (Fin.tail q) (q 0)))
            (degBound 𝔗 j m) z y) := h1
      _ ≤ nprod P δ ρ X (Fin.tail q) * (nstep P δ ρ X (Fin.tail q) * Cx.pn y) :=
          mul_le_mul_of_nonneg_left h2 (nprod_nonneg P δ hρX _)
      _ = _ := by ring

/-- **The product of the step bounds** along an internally live suffix is at most
`exp(ρ ∑_{c ∈ sites} X(c))` (distinct departure sites). -/
theorem nprod_le_exp (δ : Option V × V) {ρ : ℝ} {X : V → ℝ} (hρX : ∀ c, 0 ≤ ρ * X c)
    (hc : δ.2 ∈ P.S) : ∀ {i : ℕ} (q : Word d i),
      (runFrom P (dartState P δ) q).isSome = true →
      nprod P δ ρ X q ≤ Real.exp (ρ * ∑ c ∈ sitesFrom P (dartState P δ) q, X c)
  | 0, q, _ => by
    show (1 : ℝ) ≤ Real.exp (ρ * ∑ c ∈ (∅ : Finset V), X c)
    simp
  | i + 1, q, hq => by
    have hdc : (dartState P δ).cur ∈ (dartState P δ).R := hc
    have hdR : (dartState P δ).R ⊆ P.S := subset_refl _
    rw [runFrom_succ] at hq
    obtain ⟨s0, h0⟩ : ∃ s0, runFrom P (dartState P δ) (Fin.tail q) = some s0 := by
      cases h : runFrom P (dartState P δ) (Fin.tail q) with
      | none => rw [h] at hq; simp at hq
      | some s0 => exact ⟨s0, rfl⟩
    have ih := nprod_le_exp δ hρX hc (Fin.tail q) (by rw [h0]; rfl)
    obtain ⟨hc0, -⟩ := pathFrom_inv P _ hdc hdR (Fin.tail q) s0 h0
    have hnot : s0.cur ∉ sitesFrom P (dartState P δ) (Fin.tail q) := fun hm =>
      sitesFrom_disjoint P _ hdc hdR (Fin.tail q) s0 h0 _ hm hc0
    rw [sitesFrom_succ_of_run P _ q h0, Finset.sum_insert hnot]
    have hns : nstep P δ ρ X (Fin.tail q) = 1 + ρ * X s0.cur := by
      unfold nstep; rw [h0]
    show nstep P δ ρ X (Fin.tail q) * nprod P δ ρ X (Fin.tail q) ≤ _
    rw [hns, mul_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (ρ * X s0.cur)]) ih
      (nprod_nonneg P δ hρX _) (Real.exp_pos _).le

open Classical in
/-- The complexified integrated continuation at `z` (real and imaginary parts) as a mixture of
the complexified suffix polynomials. -/
theorem pair_coeffVec (v : E) (δ : Option V × V) (H : Assign V d) (j m N : ℕ) (z : ℂ) :
    ((∑ k ∈ range (N + 1), (z ^ k).re • coeffVec P 𝔗 M v δ H j m k,
      ∑ k ∈ range (N + 1), (z ^ k).im • coeffVec P 𝔗 M v δ H j m k) : E × E) =
      ∑ q : Word d m, (if (runFrom P (dartState P δ) q).isSome then mass d m else 0) •
        Cx.cxEval (adjPoly (sufPoly P 𝔗 M δ H j q)) N z (v, 0) := by
  simp only [Cx.cxEval_mk_zero, coeffVec, adjPoly]
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_comm (z ^ k).re]
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_comm (z ^ k).im]

end ProdBound

section Final

theorem sum_ind_mul_ind {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) :
    ∑ u, (if u ∈ A then (1 : ℝ) else 0) * (if u ∈ B then 1 else 0) = ((A ∩ B).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u => u ∈ A ∩ B)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ A ∩ B) (fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hu
    by_cases hA : u ∈ A
    · rw [if_neg (fun hB => hu ⟨hA, hB⟩), mul_zero]
    · rw [if_neg hA, zero_mul]), add_zero]
  have : (Finset.univ.filter fun u => u ∈ A ∩ B) = A ∩ B := by ext; simp
  rw [this]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_inter] at hu
  rw [if_pos hu.1, if_pos hu.2, mul_one, Nat.cast_one]

theorem sum_ind_bilin {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) (K : V → V → ℝ) :
    ∑ u, ∑ v, (if u ∈ A then (1 : ℝ) else 0) * K u v * (if v ∈ B then 1 else 0) =
      ∑ u ∈ A, ∑ v ∈ B, K u v := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => u ∉ A) (fun u hu => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.sum_eq_zero fun v _ => by rw [if_neg hu]; ring), add_zero]
  have hA : (Finset.univ.filter fun u => u ∈ A) = A := by ext; simp
  rw [hA]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ B)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun v => v ∉ B) (fun v hv => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [if_neg hv]; ring), add_zero]
  have hB : (Finset.univ.filter fun v => v ∈ B) = B := by ext; simp
  rw [hB]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [if_pos hu, if_pos hv]; ring

theorem coeffVec_eq_zero_of_gt {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : TableMats V d 𝔗.k E) (v : E) (δ : Option V × V) (H : Assign V d)
    (j m k : ℕ) (hk : m * degBound 𝔗 j m < k) : coeffVec P 𝔗 M v δ H j m k = 0 := by
  unfold coeffVec
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [sufPoly_degLE P 𝔗 M δ H (j := j) (m := m) q le_rfl k hk, map_zero,
    _root_.zero_apply, smul_zero]

theorem departSites_subset_S {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
    {j : ℕ} (p : Word d j) (hp : P.live p) : ∀ a ∈ P.departSites p, a ∈ P.S := by
  rw [departSites_eq_sitesFrom]
  intro a ha
  have hr : (rootSt P).cur ∈ (rootSt P).R := P.root_mem
  have hl : (runFrom P (rootSt P) p).isSome = true := by
    rw [← run_eq_runFrom_root]; exact hp
  exact sitesFrom_subset_S P (rootSt P) hr (subset_refl _) p hl ha

theorem numeric_tube (n : ℕ) (C₁ : ℝ) :
    C₁ * ((n : ℝ) + 1) ^ C₁ ≤ (((n : ℝ) + 2) ^ ⌈C₁⌉₊) ^ 2 := by
  set N := ⌈C₁⌉₊
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have h1 : C₁ ≤ ((n : ℝ) + 2) ^ N := by
    calc C₁ ≤ (N : ℝ) := Nat.le_ceil _
      _ ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ ((n : ℝ) + 2) ^ N := pow_le_pow_left₀ (by norm_num) hn2 N
  have h2 : ((n : ℝ) + 1) ^ C₁ ≤ ((n : ℝ) + 2) ^ N := by
    calc ((n : ℝ) + 1) ^ C₁ ≤ ((n : ℝ) + 1) ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
            (Nat.le_ceil _)
      _ = ((n : ℝ) + 1) ^ N := Real.rpow_natCast _ _
      _ ≤ ((n : ℝ) + 2) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
  calc C₁ * ((n : ℝ) + 1) ^ C₁ ≤ ((n : ℝ) + 2) ^ N * ((n : ℝ) + 2) ^ N :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (((n : ℝ) + 2) ^ N) ^ 2 := by ring

open Classical in
theorem tube_bound_proof (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (r : ℝ) (C : ℕ), 0 < r ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V d 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V) (D : ℕ),
        (∀ (H : Assign V d) (k : ℕ), D < k → coeffVec P 𝔗 M v δ H j m k = 0) →
        ∀ z ∈ InterpLog.tube r,
          ∑ p : Word d j, (if endDart P p = some δ then mass d j else 0) *
            (‖∑ k ∈ range (D + 1), (z ^ k).re • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 +
              ‖∑ k ∈ range (D + 1), (z ^ k).im • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2)
            ≤ ((((n : ℝ) + 2) ^ C) ^ 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hI12⟩ := intersection_exp_moment_from hd
  set K := tubeK d a with hK
  have hK0 : 0 < K := tubeK_pos d ha
  set κ : ℝ := (1 + CJ) ^ k₀ * (CJ + (((d : ℝ) + 1) + ((d : ℝ) + 1) ^ 2)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set r : ℝ := min (a / 2) (c₁ / (2 * K * κ + 1)) with hr
  have hr0 : 0 < r := lt_min (by linarith) (div_pos hc₁ (by positivity))
  refine ⟨r, ⌈C₁⌉₊, hr0, ?_⟩
  intro V _ _ P n hn 𝔗 hTab E _ _ _ M v hM hv j m δ D hD z hz
  obtain ⟨hk, J, hJ, hA2⟩ := hTab
  have hRHS : (0 : ℝ) ≤ ((((n : ℝ) + 2) ^ ⌈C₁⌉₊) ^ 2) := by positivity
  by_cases hex : ∃ p₀ : Word d j, endDart P p₀ = some δ
  swap
  · push Not at hex
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun p _ => ?_)) hRHS
    rw [if_neg (hex p), zero_mul]
  obtain ⟨p₀, hp₀⟩ := hex
  obtain ⟨st₀, hst₀, rfl⟩ := run_of_endDart P hp₀
  have I₀ := P.run_inv p₀ st₀ hst₀
  have hcS : st₀.cur ∈ P.S := I₀.sub I₀.cur_mem
  set δ : Option V × V := (st₀.pred, st₀.cur) with hδ
  set dS := dartState P δ with hdS
  have hdc : dS.cur ∈ dS.R := hcS
  have hdR : dS.R ⊆ P.S := subset_refl _
  set D₁ := degBound 𝔗 j m with hD₁
  set J' : V → V → ℝ := fun u w => (1 + CJ) ^ k₀ * (J u w + nbr2 P u w) with hJ'
  have hJ'0 : ∀ u w, 0 ≤ J' u w := fun u w =>
    mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg (hJ.1 u w) (nbr2_nonneg P u w))
  set ρ : ℝ := r * K with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hr0.le hK0.le
  have hra : r ≤ a / 2 := min_le_left _ _
  set w : Word d m → ℝ := fun q => if (runFrom P dS q).isSome then mass d m else 0 with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => by
    simp only [hw]; split_ifs
    · exact I12.mass_nonneg _
    · exact le_rfl
  set μ : Word d j → ℝ := fun p => if endDart P p = some δ then mass d j else 0 with hμ
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by
    simp only [hμ]; split_ifs
    · exact I12.mass_nonneg _
    · exact le_rfl
  set E2 : Word d m → Word d j → ℝ := fun q p =>
    ∑ c ∈ sitesFrom P dS q, ∑ u ∈ P.departSites p, J' c u with hE2
  -- the per-prefix bound
  have hper : ∀ p : Word d j, endDart P p = some δ →
      Real.sqrt (‖∑ k ∈ range (D + 1), (z ^ k).re • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 +
        ‖∑ k ∈ range (D + 1), (z ^ k).im • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2) ≤
      ∑ q, w q * Real.exp (ρ * E2 q p) := by
    intro p hp
    have hpl : P.live p := live_of_endDart P hp
    set H := P.pastType p with hH
    set F := P.departSites p with hF
    have hFH : ∀ x, H x ≠ none → x ∈ F := fun x hx => (pastType_ne_none_iff P p x).1 hx
    have hFS : ∀ x ∈ F, x ∈ P.S := departSites_subset_S P p hpl
    set X : V → ℝ := fun c => ∑ u ∈ F, J' c u with hX
    have hρX : ∀ c, 0 ≤ ρ * X c := fun c =>
      mul_nonneg hρ0 (Finset.sum_nonneg fun u _ => hJ'0 c u)
    -- truncation at `m * D₁`
    have htr : ∀ f : ℕ → ℝ, ∑ k ∈ range (D + 1), f k • coeffVec P 𝔗 M v δ H j m k =
        ∑ k ∈ range (m * D₁ + 1), f k • coeffVec P 𝔗 M v δ H j m k := by
      intro f
      have h1 := sum_range_of_degLE (A := fun k => f k • coeffVec P 𝔗 M v δ H j m k)
        (fun k hk => by simp only [hD H k hk, smul_zero]) (le_max_left D (m * D₁))
      have h2 := sum_range_of_degLE (A := fun k => f k • coeffVec P 𝔗 M v δ H j m k)
        (fun k hk => by simp only [coeffVec_eq_zero_of_gt P 𝔗 M v δ H j m k hk, smul_zero])
        (le_max_right D (m * D₁))
      rw [← h1, h2]
    rw [htr (fun k => (z ^ k).re), htr (fun k => (z ^ k).im)]
    rw [← Cx.pn_mk, pair_coeffVec P 𝔗 M v δ H j m (m * D₁) z]
    refine (Cx.pn_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [Cx.pn_smul, abs_of_nonneg (hw0 q)]
    by_cases hql : (runFrom P dS q).isSome = true
    · refine mul_le_mul_of_nonneg_left ?_ (hw0 q)
      have hstep : ∀ i < m, ∀ (q' : Word d i) (ℓ : Letter d) (y : E × E),
          Cx.pn (Cx.cxEval (adjPoly (stepPoly P 𝔗 M δ H j q' ℓ)) D₁ z y) ≤
            nstep P δ ρ X q' * Cx.pn y := by
        intro i hi q' ℓ y
        cases hq' : runFrom P dS q' with
        | none =>
          rw [step_pn_none P 𝔗 M δ H j q' ℓ hq' D₁ z y]
          unfold nstep
          rw [hq', one_mul]
        | some st =>
          obtain ⟨hc', hR', -⟩ := pathFrom_inv P dS hdc hdR q' st hq'
          have := step_pn_le P 𝔗 M ha hCJ hJ hA2 hk hM δ H F hFH hFS j m hi q' ℓ hq' hc' hR'
            hr0.le hra hz y
          unfold nstep
          rw [hq']
          exact this
      have h1 := sufPoly_pn_le P 𝔗 M δ H j m hρX z hstep q le_rfl (v, 0)
      rw [Cx.pn_mk_zero] at h1
      have h2 := nprod_le_exp P δ hρX hcS q hql
      calc Cx.pn (Cx.cxEval (adjPoly (sufPoly P 𝔗 M δ H j q)) (m * D₁) z (v, 0))
          ≤ nprod P δ ρ X q * ‖v‖ := h1
        _ ≤ nprod P δ ρ X q * 1 :=
            mul_le_mul_of_nonneg_left hv (nprod_nonneg P δ hρX q)
        _ ≤ Real.exp (ρ * E2 q p) := by
            rw [mul_one]; exact h2
    · simp only [hw, if_neg hql, zero_mul, le_refl]
  -- Cauchy–Schwarz in the suffix
  have hsumw : ∑ q, w q ≤ 1 := by
    calc ∑ q, w q ≤ ∑ _q : Word d m, mass d m := Finset.sum_le_sum fun q _ => by
          simp only [hw]; split_ifs
          · exact le_rfl
          · exact I12.mass_nonneg _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
          unfold mass
          have hc : Fintype.card (Letter d) = d.factorial * d := by
            simp [Fintype.card_prod, Fintype.card_perm]
          rw [hc]
          have : (0 : ℝ) < ((d.factorial * d : ℕ) : ℝ) := by
            have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
            exact_mod_cast this
          push_cast
          rw [← mul_pow, mul_inv_cancel₀ (by push_cast at this; exact this.ne'), one_pow]
  have hCS : ∀ p, (∑ q, w q * Real.exp (ρ * E2 q p)) ^ 2 ≤
      ∑ q, w q * Real.exp ((2 * ρ) * E2 q p) := by
    intro p
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => Real.sqrt (w q))
      (fun q => Real.sqrt (w q) * Real.exp (ρ * E2 q p))
    have e1 : ∑ q, Real.sqrt (w q) * (Real.sqrt (w q) * Real.exp (ρ * E2 q p)) =
        ∑ q, w q * Real.exp (ρ * E2 q p) := Finset.sum_congr rfl fun q _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 q)]
    have e2 : ∑ q, Real.sqrt (w q) ^ 2 = ∑ q, w q :=
      Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hw0 q)
    have e3 : ∑ q, (Real.sqrt (w q) * Real.exp (ρ * E2 q p)) ^ 2 =
        ∑ q, w q * Real.exp ((2 * ρ) * E2 q p) := Finset.sum_congr rfl fun q _ => by
      rw [mul_pow, Real.sq_sqrt (hw0 q), ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e1, e2, e3] at h
    refine h.trans ?_
    calc (∑ q, w q) * ∑ q, w q * Real.exp ((2 * ρ) * E2 q p)
        ≤ 1 * ∑ q, w q * Real.exp ((2 * ρ) * E2 q p) :=
          mul_le_mul_of_nonneg_right hsumw (Finset.sum_nonneg fun q _ =>
            mul_nonneg (hw0 q) (Real.exp_pos _).le)
      _ = _ := one_mul _
  -- the bilinear moment
  set B : ℝ := C₁ * ((n : ℝ) + 1) ^ C₁ with hB
  have hrow : ∀ u, ∑ w', J' u w' ≤ κ := fun u => by
    simp only [hJ', hκ, ← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hJ.2.1 u) (nbr2_row_le P u))
      (pow_nonneg (by linarith) _)
  have hcol : ∀ w', ∑ u, J' u w' ≤ κ := fun w' => by
    simp only [hJ', hκ, ← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hJ.2.2 w') (nbr2_col_le P w'))
      (pow_nonneg (by linarith) _)
  have hop : 2 * ρ * κ ≤ c₁ := by
    have hr2 : r ≤ c₁ / (2 * K * κ + 1) := min_le_right _ _
    have hpos : 0 < 2 * K * κ + 1 := by positivity
    rw [le_div_iff₀ hpos] at hr2
    have : 2 * ρ * κ = r * (2 * K * κ) := by rw [hρ]; ring
    rw [this]
    nlinarith [mul_nonneg hr0.le (show (0 : ℝ) ≤ 2 * K * κ by positivity)]
  have hXm : ∑ q, ∑ q', w q * w q' * Real.exp (c₁ * ∑ u,
      (if u ∈ sitesFrom P dS q then (1 : ℝ) else 0) *
        (if u ∈ sitesFrom P dS q' then (1 : ℝ) else 0)) ≤ B := by
    refine le_trans (le_of_eq ?_) (hI12 V P n hn dS hdc hdR m m)
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [sum_ind_mul_ind]
    simp only [hw]
    by_cases h1 : (runFrom P dS q).isSome = true <;>
      by_cases h2 : (runFrom P dS q').isSome = true <;> simp [h1, h2]
  have hYm : ∑ p, ∑ p', μ p * μ p' * Real.exp (c₁ * ∑ u,
      (if u ∈ P.departSites p then (1 : ℝ) else 0) *
        (if u ∈ P.departSites p' then (1 : ℝ) else 0)) ≤ B := by
    have hrc : (rootSt P).cur ∈ (rootSt P).R := P.root_mem
    refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_)
      (hI12 V P n hn (rootSt P) hrc (subset_refl _) j j)
    rw [sum_ind_mul_ind, departSites_eq_sitesFrom, departSites_eq_sitesFrom,
      ← run_eq_runFrom_root, ← run_eq_runFrom_root]
    simp only [hμ]
    by_cases h1 : endDart P p = some δ
    · by_cases h2 : endDart P p' = some δ
      · rw [if_pos h1, if_pos h2, if_pos ⟨live_of_endDart P h1, live_of_endDart P h2⟩]
      · rw [if_neg h2, mul_zero, zero_mul]
        split_ifs
        · exact mul_nonneg (mul_nonneg (I12.mass_nonneg _) (I12.mass_nonneg _))
            (Real.exp_pos _).le
        · exact le_rfl
    · rw [if_neg h1, zero_mul, zero_mul]
      split_ifs
      · exact mul_nonneg (mul_nonneg (I12.mass_nonneg _) (I12.mass_nonneg _))
          (Real.exp_pos _).le
      · exact le_rfl
  have hbil := bilinear_exp_moment w (fun q u => if u ∈ sitesFrom P dS q then (1 : ℝ) else 0)
    μ (fun p u => if u ∈ P.departSites p then (1 : ℝ) else 0) hw0 hμ0
    (fun q u => by split_ifs <;> norm_num) (fun p u => by split_ifs <;> norm_num) J' hJ'0
    hc₁.le (by positivity : (0 : ℝ) ≤ 2 * ρ)
    (fun x y hx hy => schur_bound J' κ hJ'0 hrow hcol x y hx hy) hop hXm hYm
  have hE2 : ∀ q p, ∑ u, ∑ u', (if u ∈ sitesFrom P dS q then (1 : ℝ) else 0) * J' u u' *
      (if u' ∈ P.departSites p then (1 : ℝ) else 0) = E2 q p := fun q p => by
    rw [sum_ind_bilin]
  simp only [hE2] at hbil
  -- assemble
  calc ∑ p : Word d j, (if endDart P p = some δ then mass d j else 0) *
        (‖∑ k ∈ range (D + 1), (z ^ k).re • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 +
          ‖∑ k ∈ range (D + 1), (z ^ k).im • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2)
      ≤ ∑ p, μ p * ∑ q, w q * Real.exp ((2 * ρ) * E2 q p) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : endDart P p = some δ
        · simp only [hμ, if_pos hp]
          refine mul_le_mul_of_nonneg_left ?_ (I12.mass_nonneg _)
          refine le_trans ?_ (hCS p)
          have hs := hper p hp
          have hnn : 0 ≤ ‖∑ k ∈ range (D + 1), (z ^ k).re •
              coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 +
              ‖∑ k ∈ range (D + 1), (z ^ k).im • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 :=
            by positivity
          calc _ = (Real.sqrt (‖∑ k ∈ range (D + 1), (z ^ k).re •
                coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 +
                ‖∑ k ∈ range (D + 1), (z ^ k).im •
                  coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
            _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
        · simp only [hμ, if_neg hp, zero_mul, le_refl]
    _ = ∑ q, ∑ p, w q * μ p * Real.exp ((2 * ρ) * E2 q p) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        ring
    _ ≤ B := hbil
    _ ≤ _ := numeric_tube n C₁

end Final

end TubeProof

/-! ## Proof of node N-COEFF (`coeff_bound`)

integration.md lines 60–77.  Helpers: `IntegT14Draw` (draw sequences, query sites), `IntegT14I15`
((I15) `I15_full`).

* `stepA`, `stepΔ`, `stepE`, `stepPolyD`, `stepPoly_eq_sum`, `sufPolyD`, `sufPoly_eq_draws` — the
  interpolated continuation is the draw average of per-draw products;
* `selProd`, `selWt`, `sufPolyD_eq_sel` — selection expansion ("every term with selected
  differences");
* `stepΔ_congr`, `stepΔ_eq_zero`, `selProd_congr`, `selProd_eq_zero`, `norm_selProd_le`,
  `selWt_bounds` — locality in the old types, vanishing of untouched differences, norms, and "at
  most `j` queried addresses over those differences";
* `mobius_eq_zero_of_insert`, `norm_mobius_le`, `mobius_sum_smul`, `lookup_insert_ne`,
  `mobSel_le` — inclusion and exclusion: only sets at queried sites with every selected step
  touched survive;
* `Xs`, `coeffMob_eq`, `Xs_le`, `sum_touch_pow`, `hitsN_mono` — the per-copy bound
  `2^{|S|} ρ^{-k}(1+2ρ)^N`;
* `Xset`, `card_Xset_le`, `sum_S_le` — "The possible common sets number at most
  `ρ^{-j}(1+C_dρ)^{|F∩F'|}`";
* `coeff_bound_proof` — two copies, the counts, `1+x ≤ e^x`, and (I15).
-/

section CoeffProof

variable {d : ℕ}

section PerDraw

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (M : TableMats V d 𝔗.k E)

/-- The uninterpolated factor of a step for a fixed joint tuple (`M_i(0)`; identity if dead). -/
noncomputable def stepA (δ : Option V × V) (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) : E →L[ℝ] E :=
  match runFrom P (dartState P δ) q with
  | some st => M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a))
  | none => ContinuousLinearMap.id ℝ E

/-- The difference `M_i(P) − M_i(0)` of a step for a fixed joint tuple (`0` if dead). -/
noncomputable def stepΔ (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ} (q : Word d i)
    (ℓ : Letter d) (T : Fin 𝔗.k → List V) : E →L[ℝ] E :=
  match runFrom P (dartState P δ) q with
  | some st => survH P H st ℓ •
      M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, repType P δ H q a)) -
      M (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a))
  | none => 0

/-- The interpolation exponent of a step (`0` if dead). -/
noncomputable def stepE (δ : Option V × V) {i : ℕ} (q : Word d i) (T : Fin 𝔗.k → List V) : ℕ :=
  match runFrom P (dartState P δ) q with
  | some _ => interpExp d T
  | none => 0

/-- The interpolated factor of a step for a fixed joint tuple. -/
noncomputable def stepPolyD (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ} (q : Word d i)
    (ℓ : Letter d) (T : Fin 𝔗.k → List V) : ℕ → (E →L[ℝ] E) := fun k =>
  (if k = 0 then stepA P 𝔗 M δ j q ℓ T else 0) +
    (if k = stepE P 𝔗 δ q T then stepΔ P 𝔗 M δ H j q ℓ T else 0)

theorem stepPoly_eq_sum (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ} (q : Word d i)
    (ℓ : Letter d) :
    stepPoly P 𝔗 M δ H j q ℓ = fun k => ∑ T ∈ stepPF P 𝔗 (dartState P δ) j q ℓ,
      stepW P 𝔗 (dartState P δ) j q ℓ T • stepPolyD P 𝔗 M δ H j q ℓ T k := by
  funext k
  unfold stepPoly stepPF stepW stepPolyD stepA stepΔ stepE
  cases h : runFrom P (dartState P δ) q with
  | none =>
    simp only [Finset.sum_singleton, one_smul]
    split_ifs <;> simp
  | some st => rfl

/-- The interpolated continuation of a suffix for a fixed draw sequence. -/
noncomputable def sufPolyD (δ : Option V × V) (H : Assign V d) (j : ℕ) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → ℕ → (E →L[ℝ] E)
  | 0, _, _ => fun k => if k = 0 then ContinuousLinearMap.id ℝ E else 0
  | _ + 1, q, D => polyMul (stepPolyD P 𝔗 M δ H j (Fin.tail q) (q 0) (D 0))
      (sufPolyD δ H j (Fin.tail q) (Fin.tail D))

theorem polyMul_sum_smul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ) (b : κ → ℝ)
    (A : ι → ℕ → (E →L[ℝ] E)) (B : κ → ℕ → (E →L[ℝ] E)) (k : ℕ) :
    polyMul (fun x => ∑ i ∈ s, a i • A i x) (fun x => ∑ l ∈ t, b l • B l x) k =
      ∑ i ∈ s, ∑ l ∈ t, (a i * b l) • polyMul (A i) (B l) k := by
  unfold polyMul
  simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

/-- **Draw expansion**: the interpolated continuation is the draw average of the per-draw
products. -/
theorem sufPoly_eq_draws (δ : Option V × V) (H : Assign V d) (j : ℕ) :
    ∀ {i : ℕ} (q : Word d i), sufPoly P 𝔗 M δ H j q = fun k =>
      ∑ D ∈ drawSupp P 𝔗 (dartState P δ) j q, drawW P 𝔗 (dartState P δ) j q D •
        sufPolyD P 𝔗 M δ H j q D k
  | 0, q => by
    funext k
    simp [sufPoly, sufPolyD, drawSupp, drawW]
  | i + 1, q => by
    funext k
    have ih := sufPoly_eq_draws δ H j (Fin.tail q)
    show polyMul (stepPoly P 𝔗 M δ H j (Fin.tail q) (q 0)) (sufPoly P 𝔗 M δ H j (Fin.tail q)) k = _
    rw [ih, stepPoly_eq_sum, polyMul_sum_smul, sum_drawSupp_succ]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun D' _ => ?_
    rw [drawW_cons]
    show _ = _ • polyMul (stepPolyD P 𝔗 M δ H j (Fin.tail q) (q 0)
      ((Fin.cons T D' : DrawSeq V 𝔗.k (i + 1)) 0)) (sufPolyD P 𝔗 M δ H j (Fin.tail q)
        (Fin.tail (Fin.cons T D' : DrawSeq V 𝔗.k (i + 1)))) k
    rw [Fin.cons_zero, Fin.tail_cons]

/-- The product along a suffix with the factors `Δ` at the selected steps and `A` elsewhere. -/
noncomputable def selProd (δ : Option V × V) (H : Assign V d) (j : ℕ) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → (Fin i → Bool) → (E →L[ℝ] E)
  | 0, _, _, _ => ContinuousLinearMap.id ℝ E
  | _ + 1, q, D, sel =>
    (if sel 0 then stepΔ P 𝔗 M δ H j (Fin.tail q) (q 0) (D 0)
      else stepA P 𝔗 M δ j (Fin.tail q) (q 0) (D 0)) ∘L
      selProd δ H j (Fin.tail q) (Fin.tail D) (Fin.tail sel)

/-- The total exponent of the selected steps. -/
noncomputable def selWt (δ : Option V × V) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → (Fin i → Bool) → ℕ
  | 0, _, _, _ => 0
  | _ + 1, q, D, sel => (if sel 0 then stepE P 𝔗 δ (Fin.tail q) (D 0) else 0) +
      selWt δ (Fin.tail q) (Fin.tail D) (Fin.tail sel)

theorem sum_bool_fun_succ {X : Type*} [AddCommMonoid X] (i : ℕ) (f : (Fin (i + 1) → Bool) → X) :
    ∑ sel, f sel = ∑ b : Bool, ∑ sel' : Fin i → Bool, f (Fin.cons b sel') := by
  rw [← (Fin.consEquiv (fun _ : Fin (i + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem selWt_cons (δ : Option V × V) {i : ℕ} (q : Word d (i + 1)) (D : DrawSeq V 𝔗.k (i + 1))
    (b : Bool) (sel' : Fin i → Bool) :
    selWt P 𝔗 δ q D (Fin.cons b sel') = (if b then stepE P 𝔗 δ (Fin.tail q) (D 0) else 0) +
      selWt P 𝔗 δ (Fin.tail q) (Fin.tail D) sel' := by
  show (if (Fin.cons b sel' : Fin (i + 1) → Bool) 0 then _ else 0) +
    selWt P 𝔗 δ (Fin.tail q) (Fin.tail D) (Fin.tail (Fin.cons b sel' : Fin (i + 1) → Bool)) = _
  rw [Fin.cons_zero, Fin.tail_cons]

theorem selProd_cons (δ : Option V × V) (H : Assign V d) (j : ℕ) {i : ℕ} (q : Word d (i + 1))
    (D : DrawSeq V 𝔗.k (i + 1)) (b : Bool) (sel' : Fin i → Bool) :
    selProd P 𝔗 M δ H j q D (Fin.cons b sel') =
      (if b then stepΔ P 𝔗 M δ H j (Fin.tail q) (q 0) (D 0)
        else stepA P 𝔗 M δ j (Fin.tail q) (q 0) (D 0)) ∘L
        selProd P 𝔗 M δ H j (Fin.tail q) (Fin.tail D) sel' := by
  show (if (Fin.cons b sel' : Fin (i + 1) → Bool) 0 then _ else _) ∘L
    selProd P 𝔗 M δ H j (Fin.tail q) (Fin.tail D) (Fin.tail (Fin.cons b sel' : Fin (i + 1) → Bool))
      = _
  rw [Fin.cons_zero, Fin.tail_cons]

/-- **Selection expansion** of the per-draw product (integration.md line 71: "every term with
selected differences"). -/
theorem sufPolyD_eq_sel (δ : Option V × V) (H : Assign V d) (j : ℕ) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i) (k : ℕ),
      sufPolyD P 𝔗 M δ H j q D k =
        ∑ sel, if selWt P 𝔗 δ q D sel = k then selProd P 𝔗 M δ H j q D sel else 0
  | 0, q, D, k => by
    show (if k = 0 then ContinuousLinearMap.id ℝ E else 0) =
      ∑ _sel : Fin 0 → Bool, if 0 = k then ContinuousLinearMap.id ℝ E else 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      one_smul]
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk.symm]
    · rw [if_neg hk, if_neg (Ne.symm hk)]
  | i + 1, q, D, k => by
    have ih := fun n => sufPolyD_eq_sel δ H j (Fin.tail q) (Fin.tail D) n
    have hL : sufPolyD P 𝔗 M δ H j q D k =
        stepA P 𝔗 M δ j (Fin.tail q) (q 0) (D 0) ∘L
          sufPolyD P 𝔗 M δ H j (Fin.tail q) (Fin.tail D) k +
        (if stepE P 𝔗 δ (Fin.tail q) (D 0) ≤ k then
          stepΔ P 𝔗 M δ H j (Fin.tail q) (q 0) (D 0) ∘L
            sufPolyD P 𝔗 M δ H j (Fin.tail q) (Fin.tail D) (k - stepE P 𝔗 δ (Fin.tail q) (D 0))
          else 0) := by
      show ∑ x ∈ range (k + 1), ((if x = 0 then stepA P 𝔗 M δ j (Fin.tail q) (q 0) (D 0) else 0) +
          (if x = stepE P 𝔗 δ (Fin.tail q) (D 0) then
            stepΔ P 𝔗 M δ H j (Fin.tail q) (q 0) (D 0) else 0)) ∘L
          sufPolyD P 𝔗 M δ H j (Fin.tail q) (Fin.tail D) (k - x) = _
      simp only [ContinuousLinearMap.add_comp, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h
      · by_cases hek : stepE P 𝔗 δ (Fin.tail q) (D 0) ≤ k
        · rw [if_pos hek, Finset.sum_eq_single (stepE P 𝔗 δ (Fin.tail q) (D 0))]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hek)) h
        · rw [if_neg hek]
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_range] at hx
          rw [if_neg (by omega), ContinuousLinearMap.zero_comp]
    rw [hL, sum_bool_fun_succ, Fintype.sum_bool]
    simp only [selWt_cons, selProd_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [add_comm (stepA P 𝔗 M δ j (Fin.tail q) (q 0) (D 0) ∘L _)]
    congr 1
    · by_cases hek : stepE P 𝔗 δ (Fin.tail q) (D 0) ≤ k
      · rw [if_pos hek, ih (k - stepE P 𝔗 δ (Fin.tail q) (D 0)),
          ContinuousLinearMap.comp_finsetSum]
        refine Finset.sum_congr rfl fun sel' _ => ?_
        by_cases hw : selWt P 𝔗 δ (Fin.tail q) (Fin.tail D) sel' =
            k - stepE P 𝔗 δ (Fin.tail q) (D 0)
        · rw [if_pos hw, if_pos (by omega)]
        · rw [if_neg hw, if_neg (by omega), ContinuousLinearMap.comp_zero]
      · rw [if_neg hek]
        refine (Finset.sum_eq_zero fun sel' _ => ?_).symm
        rw [if_neg (by omega)]
    · rw [ih k, ContinuousLinearMap.comp_finsetSum]
      refine Finset.sum_congr rfl fun sel' _ => ?_
      split_ifs <;> first | rfl | simp

end PerDraw

section Local

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (M : TableMats V d 𝔗.k E)

theorem mem_arrNbhd {s s' : WalkState V} {ℓ : Letter d} (hs : P.step s ℓ = some s') (z : V) :
    z ∈ arrNbhd P s ℓ ↔ z = s'.cur ∨ (I12.Gs P).Adj s'.cur z := by
  unfold arrNbhd
  rw [hs]
  simp

/-- `H` has its old types inside `B`. -/
def SuppIn (H : Assign V d) (B : Finset V) : Prop := ∀ a, H a ≠ none → a ∈ B

theorem stepΔ_congr (δ : Option V × V) (H₁ H₂ : Assign V d) (h₁ : SuppIn H₁ P.S)
    (h₂ : SuppIn H₂ P.S) (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d)
    (T : Fin 𝔗.k → List V) (hS : (dartState P δ).R ⊆ P.S)
    (hag : ∀ a ∈ stepQ P 𝔗 (dartState P δ) q ℓ T, H₁ a = H₂ a) :
    stepΔ P 𝔗 M δ H₁ j q ℓ T = stepΔ P 𝔗 M δ H₂ j q ℓ T := by
  unfold stepΔ
  cases hq : runFrom P (dartState P δ) q with
  | none => rfl
  | some st =>
    simp only
    have hstQ : stepQ P 𝔗 (dartState P δ) q ℓ T = qSitesAt P 𝔗 st ℓ T := by
      unfold stepQ; rw [hq]
    rw [hstQ] at hag
    have hRst : st.R ⊆ P.S := by
      by_cases hc : (dartState P δ).cur ∈ (dartState P δ).R
      · exact (pathFrom_inv P _ hc hS q st hq).2.1
      · -- the internal run never shrinks below `S`-membership of arrivals
        have : ∀ {i : ℕ} (q : Word d i) (st : WalkState V),
            runFrom P (dartState P δ) q = some st → st.R ⊆ P.S := by
          intro i q
          induction i with
          | zero => intro st h; cases h; exact hS
          | succ i ih =>
            intro st h
            rw [runFrom_succ] at h
            obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
            exact (sdiff_subset.trans (erase_subset _ _)).trans (ih (Fin.tail q) s0 h0)
        exact this q st hq
    have hrep : (fun x => (T x).map fun a => (a, repType P δ H₁ q a)) =
        (fun x => (T x).map fun a => (a, repType P δ H₂ q a)) := by
      funext x
      refine List.map_congr_left fun a ha => ?_
      have haQ : a ∈ qSitesAt P 𝔗 st ℓ T := Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, List.mem_toFinset.2 ha⟩)
      unfold repType
      rw [hag a haQ]
    have hsurv : survH P H₁ st ℓ = survH P H₂ st ℓ := by
      unfold survH
      cases hs : P.step st ℓ with
      | none => rfl
      | some s' =>
        simp only
        have hu : s'.cur ∈ arrNbhd P st ℓ := by
          unfold arrNbhd; rw [hs]; exact Finset.mem_insert_self _ _
        have huQ : s'.cur ∈ qSitesAt P 𝔗 st ℓ T := Finset.mem_union_right _ hu
        obtain ⟨u, hslot, huR, hs'⟩ := P.step_eq_some hs
        have huS : s'.cur ∈ P.S := by rw [hs']; exact hRst huR
        have hiff : s'.cur ∈ residH P H₁ ↔ s'.cur ∈ residH P H₂ := by
          simp only [residH, Finset.mem_filter]
          rw [hag _ huQ]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, h2, fun x mt hx hux => ?_⟩
            have hxS : x ∈ P.S := h₂ x (by rw [hx]; exact Option.some_ne_none _)
            obtain ⟨j', -, hj'⟩ := P.mem_earlier.1 hux
            have hadj : P.G.Adj x s'.cur := (P.slot_adj _ _ _ _ hj').1
            have hxN : x ∈ qSitesAt P 𝔗 st ℓ T := by
              exact Finset.mem_union_right _ ((mem_arrNbhd P hs x).2
                (Or.inr ⟨hadj.symm, huS, hxS⟩))
            exact h3 x mt ((hag x hxN).trans hx) hux
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, h2, fun x mt hx hux => ?_⟩
            have hxS : x ∈ P.S := h₁ x (by rw [hx]; exact Option.some_ne_none _)
            obtain ⟨j', -, hj'⟩ := P.mem_earlier.1 hux
            have hadj : P.G.Adj x s'.cur := (P.slot_adj _ _ _ _ hj').1
            have hxN : x ∈ qSitesAt P 𝔗 st ℓ T := by
              exact Finset.mem_union_right _ ((mem_arrNbhd P hs x).2
                (Or.inr ⟨hadj.symm, huS, hxS⟩))
            exact h3 x mt ((hag x hxN).symm.trans hx) hux
        by_cases h1 : s'.cur ∈ residH P H₁
        · rw [if_pos h1, if_pos (hiff.1 h1)]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]
    rw [hrep, hsurv]

theorem stepΔ_eq_zero (δ : Option V × V) (H : Assign V d) (hH : SuppIn H P.S) (j : ℕ) {i : ℕ}
    (q : Word d i) (ℓ : Letter d) (T : Fin 𝔗.k → List V) (hS : (dartState P δ).R ⊆ P.S)
    (hnone : ∀ a ∈ stepQ P 𝔗 (dartState P δ) q ℓ T, H a = none) :
    stepΔ P 𝔗 M δ H j q ℓ T = 0 := by
  have h0 : SuppIn (fun _ => none : Assign V d) P.S := fun a h => absurd rfl h
  have hc := stepΔ_congr P 𝔗 M δ H (fun _ => none) hH h0 j q ℓ T hS hnone
  rw [hc]
  unfold stepΔ
  cases hq : runFrom P (dartState P δ) q with
  | none => rfl
  | some st =>
    simp only
    have hF : ∀ a, (fun _ => none : Assign V d) a ≠ none → a ∈ (∅ : Finset V) :=
      fun a h => absurd rfl h
    rw [untouched_eq P 𝔗 M δ (fun _ => none) ∅ hF (fun a ha => absurd ha (Finset.notMem_empty a))
      j q ℓ st (by
        have : ∀ {i : ℕ} (q : Word d i) (st : WalkState V),
            runFrom P (dartState P δ) q = some st → st.R ⊆ P.S := by
          intro i q
          induction i with
          | zero => intro st h; cases h; exact hS
          | succ i ih =>
            intro st h
            rw [runFrom_succ] at h
            obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
            exact (sdiff_subset.trans (erase_subset _ _)).trans (ih (Fin.tail q) s0 h0)
        exact this q st hq) T (fun v hv => absurd hv (Finset.notMem_empty v)), sub_self]

/-- The query sites of the selected steps. -/
noncomputable def Usel (δ : Option V × V) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → (Fin i → Bool) → Finset V
  | 0, _, _, _ => ∅
  | _ + 1, q, D, sel =>
    (if sel 0 then stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) else ∅) ∪
      Usel δ (Fin.tail q) (Fin.tail D) (Fin.tail sel)

/-- Every selected step queries a site of `B`. -/
def touchAll (δ : Option V × V) (B : Finset V) :
    ∀ {i : ℕ}, Word d i → DrawSeq V 𝔗.k i → (Fin i → Bool) → Prop
  | 0, _, _, _ => True
  | _ + 1, q, D, sel =>
    (sel 0 = true → (stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty) ∧
      touchAll δ B (Fin.tail q) (Fin.tail D) (Fin.tail sel)

/-- The number of selected steps. -/
def nsel : ∀ {i : ℕ}, (Fin i → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, sel => (if sel 0 then 1 else 0) + nsel (Fin.tail sel)

theorem runFrom_dart_R (δ : Option V × V) (hS : (dartState P δ).R ⊆ P.S) :
    ∀ {i : ℕ} (q : Word d i) (st : WalkState V),
      runFrom P (dartState P δ) q = some st → st.R ⊆ P.S := by
  intro i q
  induction i with
  | zero => intro st h; cases h; exact hS
  | succ i ih =>
    intro st h
    rw [runFrom_succ] at h
    obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, -, -, rfl⟩ := P.step_eq_some hs
    exact (sdiff_subset.trans (erase_subset _ _)).trans (ih (Fin.tail q) s0 h0)

theorem selProd_congr (δ : Option V × V) (H₁ H₂ : Assign V d) (h₁ : SuppIn H₁ P.S)
    (h₂ : SuppIn H₂ P.S) (j : ℕ) (hS : (dartState P δ).R ⊆ P.S) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i) (sel : Fin i → Bool),
      (∀ a ∈ Usel P 𝔗 δ q D sel, H₁ a = H₂ a) →
      selProd P 𝔗 M δ H₁ j q D sel = selProd P 𝔗 M δ H₂ j q D sel
  | 0, _, _, _, _ => rfl
  | i + 1, q, D, sel, hag => by
    have hU : Usel P 𝔗 δ q D sel = (if sel 0 then stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0)
        (D 0) else ∅) ∪ Usel P 𝔗 δ (Fin.tail q) (Fin.tail D) (Fin.tail sel) := rfl
    rw [hU] at hag
    have ih := selProd_congr δ H₁ H₂ h₁ h₂ j hS (Fin.tail q) (Fin.tail D) (Fin.tail sel)
      (fun a ha => hag a (Finset.mem_union_right _ ha))
    show (if sel 0 then _ else _) ∘L _ = (if sel 0 then _ else _) ∘L _
    rw [ih]
    by_cases hs : sel 0 = true
    · rw [if_pos hs, if_pos hs, stepΔ_congr P 𝔗 M δ H₁ H₂ h₁ h₂ j (Fin.tail q) (q 0) (D 0) hS
        (fun a ha => hag a (Finset.mem_union_left _ (by rw [if_pos hs]; exact ha)))]
    · rw [if_neg hs, if_neg hs]

theorem selProd_eq_zero (δ : Option V × V) (H : Assign V d) (B : Finset V) (hB : B ⊆ P.S)
    (hH : SuppIn H B) (j : ℕ) (hS : (dartState P δ).R ⊆ P.S) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i) (sel : Fin i → Bool),
      ¬ touchAll P 𝔗 δ B q D sel → selProd P 𝔗 M δ H j q D sel = 0
  | 0, _, _, _, h => absurd trivial h
  | i + 1, q, D, sel, h => by
    have hHS : SuppIn H P.S := fun a ha => hB (hH a ha)
    show (if sel 0 then _ else _) ∘L _ = 0
    have h' : ¬ ((sel 0 = true → (stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩
        B).Nonempty) ∧ touchAll P 𝔗 δ B (Fin.tail q) (Fin.tail D) (Fin.tail sel)) := h
    by_cases h1 : sel 0 = true → (stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩
        B).Nonempty
    · have h2 : ¬ touchAll P 𝔗 δ B (Fin.tail q) (Fin.tail D) (Fin.tail sel) :=
        fun h2 => h' ⟨h1, h2⟩
      rw [selProd_eq_zero δ H B hB hH j hS (Fin.tail q) (Fin.tail D) (Fin.tail sel) h2,
        ContinuousLinearMap.comp_zero]
    · push Not at h1
      obtain ⟨hs, hemp⟩ := h1
      rw [if_pos hs, stepΔ_eq_zero P 𝔗 M δ H hHS j (Fin.tail q) (q 0) (D 0) hS (fun a ha => by
        by_contra hne
        have := hH a hne
        have hmem : a ∈ stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩ B :=
          Finset.mem_inter.2 ⟨ha, this⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty a hmem), ContinuousLinearMap.zero_comp]

theorem norm_stepA_le (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (δ : Option V × V) (j : ℕ) {i : ℕ}
    (q : Word d i) (ℓ : Letter d) (T : Fin 𝔗.k → List V) : ‖stepA P 𝔗 M δ j q ℓ T‖ ≤ 1 := by
  unfold stepA
  split
  · exact hM _ _ _ _ _
  · exact ContinuousLinearMap.norm_id_le

theorem norm_stepΔ_le (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (δ : Option V × V) (H : Assign V d)
    (j : ℕ) {i : ℕ} (q : Word d i) (ℓ : Letter d) (T : Fin 𝔗.k → List V) :
    ‖stepΔ P 𝔗 M δ H j q ℓ T‖ ≤ 2 := by
  unfold stepΔ
  cases hq : runFrom P (dartState P δ) q with
  | none => simp
  | some st =>
    simp only
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_survH_smul_le P H st ℓ (hM (j + i) st.pred st.cur ℓ
      (fun x => (T x).map fun a => (a, repType P δ H q a)))
    have h2 := hM (j + i) st.pred st.cur ℓ (fun x => (T x).map fun a => (a, intType P δ q a))
    linarith

theorem norm_selProd_le (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (δ : Option V × V)
    (H : Assign V d) (j : ℕ) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i) (sel : Fin i → Bool),
      ‖selProd P 𝔗 M δ H j q D sel‖ ≤ 2 ^ nsel sel
  | 0, _, _, _ => ContinuousLinearMap.norm_id_le.trans (by simp [nsel])
  | i + 1, q, D, sel => by
    show ‖(if sel 0 then _ else _) ∘L selProd P 𝔗 M δ H j (Fin.tail q) (Fin.tail D)
      (Fin.tail sel)‖ ≤ 2 ^ ((if sel 0 then 1 else 0) + nsel (Fin.tail sel))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [pow_add]
    refine mul_le_mul ?_ (norm_selProd_le hM δ H j (Fin.tail q) (Fin.tail D) (Fin.tail sel))
      (norm_nonneg _) (by positivity)
    by_cases hs : sel 0 = true
    · rw [if_pos hs, if_pos hs, pow_one]; exact norm_stepΔ_le P 𝔗 M hM δ H j _ _ _
    · rw [if_neg hs, if_neg hs, pow_zero]; exact norm_stepA_le P 𝔗 M hM δ j _ _ _

theorem card_arrNbhd_le (s : WalkState V) (ℓ : Letter d) : (arrNbhd P s ℓ).card ≤ d + 2 := by
  classical
  unfold arrNbhd
  cases hs : P.step s ℓ with
  | none => simp
  | some s' =>
    simp only
    refine (Finset.card_insert_le _ _).trans ?_
    have h := I12.Gs_degree_le P s'.cur
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at h
    have : (Finset.univ.filter fun z => (I12.Gs P).Adj s'.cur z).card ≤ d + 1 := by
      convert h using 2
    omega

theorem card_qSitesAt_lt (s : WalkState V) (ℓ : Letter d) (T : Fin 𝔗.k → List V) :
    (qSitesAt P 𝔗 s ℓ T).card < interpExp d T := by
  unfold qSitesAt interpExp
  refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
  have h1 : (Finset.univ.biUnion fun x => (T x).toFinset).card ≤ ∑ x, (T x).length :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => List.toFinset_card_le _)
  have h2 := card_arrNbhd_le P s ℓ
  omega

theorem selWt_bounds (δ : Option V × V) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i) (sel : Fin i → Bool),
      (runFrom P (dartState P δ) q).isSome = true →
      nsel sel ≤ selWt P 𝔗 δ q D sel ∧ (Usel P 𝔗 δ q D sel).card ≤ selWt P 𝔗 δ q D sel
  | 0, _, _, _, _ => by simp [nsel, selWt, Usel]
  | i + 1, q, D, sel, hq => by
    rw [runFrom_succ] at hq
    obtain ⟨s0, h0⟩ : ∃ s0, runFrom P (dartState P δ) (Fin.tail q) = some s0 := by
      cases h : runFrom P (dartState P δ) (Fin.tail q) with
      | none => rw [h] at hq; simp at hq
      | some s0 => exact ⟨s0, rfl⟩
    obtain ⟨ih1, ih2⟩ := selWt_bounds δ (Fin.tail q) (Fin.tail D) (Fin.tail sel) (by rw [h0]; rfl)
    have hE : stepE P 𝔗 δ (Fin.tail q) (D 0) = interpExp d (D 0) := by
      unfold stepE; rw [h0]
    have hQ : stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) = qSitesAt P 𝔗 s0 (q 0) (D 0) := by
      unfold stepQ; rw [h0]
    have hc := card_qSitesAt_lt P 𝔗 s0 (q 0) (D 0)
    have he1 : 1 ≤ interpExp d (D 0) := by unfold interpExp; omega
    show (if sel 0 then 1 else 0) + nsel (Fin.tail sel) ≤
        (if sel 0 then stepE P 𝔗 δ (Fin.tail q) (D 0) else 0) +
          selWt P 𝔗 δ (Fin.tail q) (Fin.tail D) (Fin.tail sel) ∧
      ((if sel 0 then stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) else ∅) ∪
        Usel P 𝔗 δ (Fin.tail q) (Fin.tail D) (Fin.tail sel)).card ≤
        (if sel 0 then stepE P 𝔗 δ (Fin.tail q) (D 0) else 0) +
          selWt P 𝔗 δ (Fin.tail q) (Fin.tail D) (Fin.tail sel)
    rw [hE, hQ]
    refine ⟨?_, (Finset.card_union_le _ _).trans ?_⟩
    · split_ifs <;> omega
    · split_ifs
      · omega
      · simp only [Finset.card_empty, zero_add]; omega

end Local

section Mob

theorem mobius_eq_zero_of_insert {α : Type*} [DecidableEq α] {X : Type*} [AddCommGroup X]
    [Module ℝ X] (g : Finset α → X) (S : Finset α) (x : α) (hx : x ∈ S)
    (hloc : ∀ S' ⊆ S.erase x, g (insert x S') = g S') : mobius g S = 0 := by
  unfold mobius
  have hS : S = insert x (S.erase x) := (Finset.insert_erase hx).symm
  rw [hS, Finset.sum_powerset_insert (Finset.notMem_erase x S)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' := Finset.mem_powerset.1 ht
  rw [hloc t ht']
  have hxt : x ∉ t := fun h => (Finset.notMem_erase x S) (ht' h)
  have hcard : (insert x (S.erase x) \ t).card = (insert x (S.erase x) \ insert x t).card + 1 := by
    have h1 : insert x (S.erase x) \ t = insert x (insert x (S.erase x) \ insert x t) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hy : y = x
        · exact Or.inl hy
        · exact Or.inr ⟨h1, fun h => h.elim hy h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hxt⟩
        · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    rw [h1, Finset.card_insert_of_notMem (by simp)]
  rw [hcard, pow_succ, ← add_smul]
  simp

theorem norm_mobius_le {α : Type*} [DecidableEq α] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (g : Finset α → X) (S : Finset α) (B : ℝ)
    (hg : ∀ S' ⊆ S, ‖g S'‖ ≤ B) : ‖mobius g S‖ ≤ 2 ^ S.card * B := by
  unfold mobius
  refine (norm_sum_le _ _).trans ?_
  calc ∑ S' ∈ S.powerset, ‖((-1 : ℝ) ^ (S \ S').card) • g S'‖
      ≤ ∑ _S' ∈ S.powerset, B := Finset.sum_le_sum fun S' hS' => by
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hg S' (Finset.mem_powerset.1 hS')
    _ = 2 ^ S.card * B := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring

theorem mobius_sum_smul {α ι : Type*} [DecidableEq α] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (s : Finset ι) (c : ι → ℝ) (g : ι → Finset α → X) (S : Finset α) :
    mobius (fun S' => ∑ i ∈ s, c i • g i S') S = ∑ i ∈ s, c i • mobius (g i) S := by
  unfold mobius
  simp only [Finset.smul_sum, smul_comm _ (c _)]
  exact Finset.sum_comm

variable {V : Type*} [DecidableEq V] {d' : ℕ}

theorem lookup_insert_ne (x : V × MoveType V d') (S' : Finset (V × MoveType V d')) (b : V)
    (hb : b ≠ x.1) : lookup (insert x S') b = lookup S' b := by
  have hmem : ∀ mt, (b, mt) ∈ insert x S' ↔ (b, mt) ∈ S' := by
    intro mt
    rw [Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact absurd (congrArg Prod.fst h) hb
      · exact h
    · exact Or.inr
  have hpred : (fun mt => (b, mt) ∈ insert x S') = (fun mt => (b, mt) ∈ S') :=
    funext fun mt => propext (hmem mt)
  have hch : ∀ (p q : MoveType V d' → Prop) (_ : p = q) (h₁ : ∃ a, p a) (h₂ : ∃ a, q a),
      Classical.choose h₁ = Classical.choose h₂ := by
    intro p q hpq h₁ h₂; subst hpq; rfl
  unfold lookup
  split_ifs with h1 h2 h2
  · rw [hch _ _ hpred h1 h2]
  · exact absurd (by obtain ⟨mt, h⟩ := h1; exact ⟨mt, (hmem mt).1 h⟩) h2
  · exact absurd (by obtain ⟨mt, h⟩ := h2; exact ⟨mt, (hmem mt).2 h⟩) h1
  · rfl

end Mob

section Term

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (M : TableMats V d 𝔗.k E)

theorem lookup_ne_none {S' : Finset (V × MoveType V d)} {a : V} (h : lookup S' a ≠ none) :
    ∃ mt, (a, mt) ∈ S' := by
  unfold lookup at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem suppIn_lookup {S S' : Finset (V × MoveType V d)} (hS' : S' ⊆ S) :
    SuppIn (lookup S') (S.image Prod.fst) := by
  intro a ha
  obtain ⟨mt, hmt⟩ := lookup_ne_none ha
  exact Finset.mem_image.2 ⟨(a, mt), hS' hmt, rfl⟩

theorem sites_subset_S {S : Finset (V × MoveType V d)} (hR : Realizable P S) :
    S.image Prod.fst ⊆ P.S := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  exact (hR x hx).1

theorem Usel_subset_Fset (δ : Option V × V) (j : ℕ) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i) (sel : Fin i → Bool),
      Usel P 𝔗 δ q D sel ⊆ Fset P 𝔗 (dartState P δ) q D
  | 0, _, _, _ => by simp [Usel]
  | i + 1, q, D, sel => by
    show (if sel 0 then stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) else ∅) ∪
      Usel P 𝔗 δ (Fin.tail q) (Fin.tail D) (Fin.tail sel) ⊆
      stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∪
        Fset P 𝔗 (dartState P δ) (Fin.tail q) (Fin.tail D)
    refine Finset.union_subset_union ?_ (Usel_subset_Fset δ j (Fin.tail q) (Fin.tail D)
      (Fin.tail sel))
    split_ifs
    · exact le_rfl
    · exact Finset.empty_subset _

open Classical in
/-- **The selected Möbius term**: for a realizable graph `S`, the Möbius coefficient of the selected
product vanishes unless the sites of `S` are queried by the selected steps and every selected step
meets them; otherwise its norm is at most `2^{|S|+#sel}`. -/
theorem mobSel_le (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (v : E) (hv : ‖v‖ ≤ 1)
    (δ : Option V × V) (j : ℕ) (hS : (dartState P δ).R ⊆ P.S) {i : ℕ} (q : Word d i)
    (D : DrawSeq V 𝔗.k i) (sel : Fin i → Bool) (S : Finset (V × MoveType V d))
    (hR : Realizable P S) :
    ‖mobius (fun S' => ContinuousLinearMap.adjoint
        (selProd P 𝔗 M δ (lookup S') j q D sel) v) S‖ ≤
      if S.image Prod.fst ⊆ Usel P 𝔗 δ q D sel ∧
          touchAll P 𝔗 δ (S.image Prod.fst) q D sel then 2 ^ S.card * 2 ^ nsel sel else 0 := by
  classical
  have hsupp : ∀ S' ⊆ S, SuppIn (lookup S') P.S := fun S' hS' a ha =>
    sites_subset_S P hR (suppIn_lookup hS' a ha)
  split_ifs with hc
  · refine norm_mobius_le _ S _ fun S' _ => ?_
    calc ‖ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v‖
        ≤ ‖ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 ^ nsel sel * 1 := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul (norm_selProd_le P 𝔗 M hM δ _ j q D sel) hv (norm_nonneg _)
            (by positivity)
      _ = 2 ^ nsel sel := mul_one _
  · rw [norm_le_zero_iff]
    rcases not_and_or.1 hc with h1 | h2
    · obtain ⟨a, ha, haU⟩ := Finset.not_subset.1 h1
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      refine mobius_eq_zero_of_insert _ S x hx fun S' hS' => ?_
      have hS'S : S' ⊆ S := hS'.trans (Finset.erase_subset _ _)
      have hins : insert x S' ⊆ S := Finset.insert_subset hx hS'S
      rw [selProd_congr P 𝔗 M δ (lookup (insert x S')) (lookup S') (hsupp _ hins) (hsupp _ hS'S)
        j hS q D sel fun b hb => lookup_insert_ne x S' b (fun h => haU (h ▸ hb))]
    · unfold mobius
      refine Finset.sum_eq_zero fun S' hS' => ?_
      have hS'S := Finset.mem_powerset.1 hS'
      show _ • ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v = 0
      rw [selProd_eq_zero P 𝔗 M δ (lookup S') (S.image Prod.fst) (sites_subset_S P hR)
        (suppIn_lookup hS'S) j hS q D sel h2, map_zero, _root_.zero_apply, smul_zero]

end Term

section Copy

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (M : TableMats V d 𝔗.k E)

/-- The Möbius coefficient of one copy (suffix and draws) at order `k`. -/
noncomputable def Xs (v : E) (δ : Option V × V) (j k : ℕ) (S : Finset (V × MoveType V d)) {i : ℕ}
    (q : Word d i) (D : DrawSeq V 𝔗.k i) : E :=
  ∑ sel, if selWt P 𝔗 δ q D sel = k then
    mobius (fun S' => ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v) S
  else 0

open Classical in
theorem coeffMob_eq (v : E) (δ : Option V × V) (j m k : ℕ) (S : Finset (V × MoveType V d)) :
    coeffMob P 𝔗 M v δ j m k S = if IsGraph S ∧ Realizable P S then
      ∑ q : Word d m, (if (runFrom P (dartState P δ) q).isSome then mass d m else 0) •
        ∑ D ∈ drawSupp P 𝔗 (dartState P δ) j q, drawW P 𝔗 (dartState P δ) j q D •
          Xs P 𝔗 M v δ j k S q D
    else 0 := by
  unfold coeffMob
  split_ifs with h
  · have hcv : (fun S' => coeffVec P 𝔗 M v δ (lookup S') j m k) = fun S' =>
        ∑ q : Word d m, (if (runFrom P (dartState P δ) q).isSome then mass d m else 0) •
          ∑ D ∈ drawSupp P 𝔗 (dartState P δ) j q, drawW P 𝔗 (dartState P δ) j q D •
            ∑ sel, if selWt P 𝔗 δ q D sel = k then
              ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v else 0 := by
      funext S'
      unfold coeffVec
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      rw [sufPoly_eq_draws]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
      refine Finset.sum_congr rfl fun D _ => ?_
      congr 1
      rw [sufPolyD_eq_sel]
      simp only [map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun sel _ => ?_
      split_ifs <;> simp
    rw [hcv, mobius_sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [mobius_sum_smul]
    refine Finset.sum_congr rfl fun D _ => ?_
    congr 1
    unfold Xs
    rw [show (fun S' => ∑ sel, if selWt P 𝔗 δ q D sel = k then
        ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v else 0) =
        fun S' => ∑ sel ∈ Finset.univ, (if selWt P 𝔗 δ q D sel = k then (1 : ℝ) else 0) •
          ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v by
      funext S'; refine Finset.sum_congr rfl fun sel _ => ?_; split_ifs <;> simp,
      mobius_sum_smul]
    refine Finset.sum_congr rfl fun sel _ => ?_
    split_ifs <;> simp
  · rfl

open Classical in
/-- The number of selections touching `B`: `∑_{sel} 1{touchAll B} y^{#sel} = (1+y)^{N_B}`. -/
theorem sum_touch_pow (δ : Option V × V) (B : Finset V) (y : ℝ) :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i),
      ∑ sel, (if touchAll P 𝔗 δ B q D sel then y ^ nsel sel else 0) =
        (1 + y) ^ hitsN P 𝔗 (dartState P δ) B q D
  | 0, _, _ => by simp [touchAll, nsel, hitsN]
  | i + 1, q, D => by
    have ih := sum_touch_pow δ B y (Fin.tail q) (Fin.tail D)
    rw [sum_bool_fun_succ, Fintype.sum_bool]
    have htA : ∀ (b : Bool) (sel' : Fin i → Bool), touchAll P 𝔗 δ B q D (Fin.cons b sel') ↔
        ((b = true → (stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty) ∧
          touchAll P 𝔗 δ B (Fin.tail q) (Fin.tail D) sel') := by
      intro b sel'
      show ((Fin.cons b sel' : Fin (i + 1) → Bool) 0 = true → _) ∧
        touchAll P 𝔗 δ B (Fin.tail q) (Fin.tail D) (Fin.tail (Fin.cons b sel' : Fin (i + 1) → Bool))
          ↔ _
      rw [Fin.cons_zero, Fin.tail_cons]
    have hns : ∀ (b : Bool) (sel' : Fin i → Bool),
        nsel (Fin.cons b sel' : Fin (i + 1) → Bool) = (if b then 1 else 0) + nsel sel' := by
      intro b sel'
      show (if (Fin.cons b sel' : Fin (i + 1) → Bool) 0 then 1 else 0) +
        nsel (Fin.tail (Fin.cons b sel' : Fin (i + 1) → Bool)) = _
      rw [Fin.cons_zero, Fin.tail_cons]
    have hh : hitsN P 𝔗 (dartState P δ) B q D =
        (if (stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty then 1 else 0) +
          hitsN P 𝔗 (dartState P δ) B (Fin.tail q) (Fin.tail D) := rfl
    simp only [htA, hns]
    rw [hh, pow_add, ← ih]
    by_cases hne : (stepQ P 𝔗 (dartState P δ) (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty
    · simp only [hne, if_true, true_implies, Bool.false_eq_true, false_implies, true_and,
        ↓reduceIte, zero_add, pow_one, pow_add]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun sel' _ => by split_ifs <;> ring
    · simp only [hne, Bool.false_eq_true, true_and, ↓reduceIte,
        zero_add, pow_zero, one_mul, imp_false, not_true_eq_false, false_and, Finset.sum_const_zero,
        add_zero, not_false_eq_true]

theorem hitsN_mono (st : WalkState V) {B B' : Finset V} (hB : B ⊆ B') :
    ∀ {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i),
      hitsN P 𝔗 st B q D ≤ hitsN P 𝔗 st B' q D
  | 0, _, _ => le_rfl
  | i + 1, q, D => by
    show (if (stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty then 1 else 0) +
      hitsN P 𝔗 st B (Fin.tail q) (Fin.tail D) ≤
      (if (stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩ B').Nonempty then 1 else 0) +
      hitsN P 𝔗 st B' (Fin.tail q) (Fin.tail D)
    have ih := hitsN_mono st hB (Fin.tail q) (Fin.tail D)
    have hm : (stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩ B).Nonempty →
        (stepQ P 𝔗 st (Fin.tail q) (q 0) (D 0) ∩ B').Nonempty :=
      fun h => h.mono (Finset.inter_subset_inter_left hB)
    split_ifs <;> first | omega | (exfalso; tauto)

theorem card_eq_card_sites {S : Finset (V × MoveType V d)} (hG : IsGraph S) :
    S.card = (S.image Prod.fst).card :=
  (Finset.card_image_of_injOn fun x hx y hy hxy => hG x hx y hy hxy).symm

theorem pow_le_rho {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {n k : ℕ} (hn : n ≤ k) :
    (2 : ℝ) ^ n ≤ ρ⁻¹ ^ k * (2 * ρ) ^ n := by
  rw [mul_pow, ← mul_assoc, mul_comm (ρ⁻¹ ^ k)]
  have h1 : 1 ≤ ρ⁻¹ ^ k * ρ ^ n := by
    rw [show ρ⁻¹ ^ k = ρ⁻¹ ^ (k - n) * ρ⁻¹ ^ n by rw [← pow_add]; congr 1; omega, mul_assoc,
      ← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow, mul_one]
    exact one_le_pow₀ (one_le_inv_iff₀.2 ⟨hρ0, hρ1⟩)
  calc (2 : ℝ) ^ n = 2 ^ n * 1 := (mul_one _).symm
    _ ≤ 2 ^ n * (ρ⁻¹ ^ k * ρ ^ n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

open Classical in
/-- **The per-copy coefficient bound** (integration.md lines 71–74): for an internally live suffix,
the order-`k` Möbius coefficient of one copy at a realizable graph `S` vanishes unless the sites of
`S` are queried and `|S| ≤ k`, and is otherwise at most `2^{|S|} ρ^{-k} (1+2ρ)^{N}`. -/
theorem Xs_le (hM : ∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) (v : E) (hv : ‖v‖ ≤ 1) (δ : Option V × V)
    (j k : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {i : ℕ} (q : Word d i) (D : DrawSeq V 𝔗.k i)
    (hq : (runFrom P (dartState P δ) q).isSome = true) (S : Finset (V × MoveType V d))
    (hG : IsGraph S) (hR : Realizable P S) :
    ‖Xs P 𝔗 M v δ j k S q D‖ ≤
      if S.image Prod.fst ⊆ Fset P 𝔗 (dartState P δ) q D ∧ S.card ≤ k then
        2 ^ S.card * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ hitsN P 𝔗 (dartState P δ) (S.image Prod.fst) q D)
      else 0 := by
  have hS : (dartState P δ).R ⊆ P.S := subset_refl _
  unfold Xs
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ sel, ‖if selWt P 𝔗 δ q D sel = k then mobius (fun S' =>
      ContinuousLinearMap.adjoint (selProd P 𝔗 M δ (lookup S') j q D sel) v) S else 0‖ ≤
      if selWt P 𝔗 δ q D sel = k ∧ S.image Prod.fst ⊆ Usel P 𝔗 δ q D sel ∧
        touchAll P 𝔗 δ (S.image Prod.fst) q D sel then 2 ^ S.card * 2 ^ nsel sel else 0 := by
    intro sel
    by_cases hw : selWt P 𝔗 δ q D sel = k
    · rw [if_pos hw]
      refine (mobSel_le P 𝔗 M hM v hv δ j hS q D sel S hR).trans (le_of_eq ?_)
      by_cases hc : S.image Prod.fst ⊆ Usel P 𝔗 δ q D sel ∧
          touchAll P 𝔗 δ (S.image Prod.fst) q D sel
      · rw [if_pos hc, if_pos ⟨hw, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · rw [if_neg hw, norm_zero, if_neg (fun h => hw h.1)]
  refine (Finset.sum_le_sum fun sel _ => hterm sel).trans ?_
  have hcs := card_eq_card_sites hG
  split_ifs with hcond
  · calc ∑ sel, (if selWt P 𝔗 δ q D sel = k ∧ S.image Prod.fst ⊆ Usel P 𝔗 δ q D sel ∧
          touchAll P 𝔗 δ (S.image Prod.fst) q D sel then (2 : ℝ) ^ S.card * 2 ^ nsel sel else 0)
        ≤ ∑ sel, 2 ^ S.card * (if touchAll P 𝔗 δ (S.image Prod.fst) q D sel then
            ρ⁻¹ ^ k * (2 * ρ) ^ nsel sel else 0) := by
          refine Finset.sum_le_sum fun sel _ => ?_
          by_cases h1 : selWt P 𝔗 δ q D sel = k ∧ S.image Prod.fst ⊆ Usel P 𝔗 δ q D sel ∧
              touchAll P 𝔗 δ (S.image Prod.fst) q D sel
          · rw [if_pos h1, if_pos h1.2.2]
            refine mul_le_mul_of_nonneg_left (pow_le_rho hρ0 hρ1 ?_) (by positivity)
            have := (selWt_bounds P 𝔗 δ q D sel hq).1
            omega
          · rw [if_neg h1]
            refine mul_nonneg (by positivity) ?_
            split_ifs
            · positivity
            · exact le_rfl
      _ = 2 ^ S.card * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ hitsN P 𝔗 (dartState P δ) (S.image Prod.fst) q D) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← sum_touch_pow P 𝔗 δ (S.image Prod.fst) (2 * ρ) q D, Finset.mul_sum]
          refine Finset.sum_congr rfl fun sel _ => ?_
          split_ifs <;> simp
  · refine le_of_eq (Finset.sum_eq_zero fun sel _ => ?_)
    rw [if_neg]
    rintro ⟨hw, hU, -⟩
    apply hcond
    have hb := selWt_bounds P 𝔗 δ q D sel hq
    refine ⟨hU.trans (Usel_subset_Fset P 𝔗 δ j q D sel), ?_⟩
    have := Finset.card_le_card hU
    omega

end Copy

section Count

variable {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)

/-- The realizable types over the sites of `B`. -/
noncomputable def Xset (B : Finset V) : Finset (V × MoveType V d) :=
  Finset.univ.filter fun x => x.1 ∈ B ∧ some x.2 ∈ P.pastTypesAt x.1

theorem card_Xset_le (B : Finset V) :
    (Xset P B).card ≤ (1 + (d + 2) * Fintype.card (Letter d)) * B.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := B) (fun x hx =>
    (Finset.mem_filter.1 hx).2.1)]
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_trans ?_ (P.card_pastTypesAt_le a)
  refine Finset.card_le_card_of_injOn (fun x => some x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Xset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rw [← hx.2]
    exact hx.1.2
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Xset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) (Option.some.inj hxy)

open Classical in
theorem sum_S_le (B : Finset V) (k : ℕ) {y ρ : ℝ} (hy : 0 ≤ y) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∑ S : Finset (V × MoveType V d), (if IsGraph S ∧ Realizable P S ∧ S.image Prod.fst ⊆ B ∧
        S.card ≤ k then y ^ S.card else 0) ≤
      ρ⁻¹ ^ k * (1 + ρ * y) ^ ((1 + (d + 2) * Fintype.card (Letter d)) * B.card) := by
  have hsub : ∀ S : Finset (V × MoveType V d), Realizable P S → S.image Prod.fst ⊆ B →
      S ⊆ Xset P B := by
    intro S hR hB x hx
    simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB (Finset.mem_image_of_mem _ hx), (hR x hx).2⟩
  calc ∑ S : Finset (V × MoveType V d), (if IsGraph S ∧ Realizable P S ∧
          S.image Prod.fst ⊆ B ∧ S.card ≤ k then y ^ S.card else 0)
      ≤ ∑ S ∈ (Xset P B).powerset, ρ⁻¹ ^ k * (ρ * y) ^ S.card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => S ⊆ Xset P B)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun S => ¬ S ⊆ Xset P B) (fun S hS => by
          rw [Finset.mem_filter] at hS
          rw [if_neg (fun h => hS.2 (hsub S h.2.1 h.2.2.1))]), add_zero]
        have : (Finset.univ.filter fun S => S ⊆ Xset P B) = (Xset P B).powerset := by
          ext S; simp
        rw [this]
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs with h
        · rw [mul_pow, ← mul_assoc]
          have h1 : 1 ≤ ρ⁻¹ ^ k * ρ ^ S.card := by
            rw [show ρ⁻¹ ^ k = ρ⁻¹ ^ (k - S.card) * ρ⁻¹ ^ S.card by
              rw [← pow_add]; congr 1; omega, mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ0.ne',
              one_pow, mul_one]
            exact one_le_pow₀ (one_le_inv_iff₀.2 ⟨hρ0, hρ1⟩)
          nlinarith [pow_nonneg hy S.card]
        · positivity
    _ = ρ⁻¹ ^ k * (1 + ρ * y) ^ (Xset P B).card := by
        rw [← Finset.mul_sum]
        congr 1
        have h := Finset.sum_pow_mul_eq_add_pow (ρ * y) 1 (Xset P B)
        simp only [one_pow, mul_one] at h
        rw [h, add_comm]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (card_Xset_le P B))
          (by positivity)
        have : 0 ≤ ρ * y := mul_nonneg hρ0.le hy
        linarith

end Count

section FinalCoeff

theorem sum_swap4 {α β γ : Type*} {X : Type*} [AddCommMonoid X] (sS : Finset α) (sq : Finset β)
    (A : β → Finset γ) (f : α → β → β → γ → γ → X) :
    ∑ S ∈ sS, ∑ q ∈ sq, ∑ q' ∈ sq, ∑ D' ∈ A q', ∑ D ∈ A q, f S q q' D' D =
      ∑ q ∈ sq, ∑ q' ∈ sq, ∑ D' ∈ A q', ∑ D ∈ A q, ∑ S ∈ sS, f S q q' D' D := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D' _ => ?_
  rw [Finset.sum_comm]

theorem one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp (x * n) := by
  calc (1 + x) ^ n ≤ (Real.exp x) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
    _ = Real.exp (x * n) := by rw [← Real.exp_nat_mul]; ring_nf

open Classical in
theorem coeff_bound_proof (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (C : ℕ) (Cθ : ℝ), 1 ≤ Cθ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V d 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V), δ.2 ∈ P.S → ∀ (k : ℕ),
        wNorm θ (coeffMob P 𝔗 M v δ j m k) ≤ ((n : ℝ) + 2) ^ C * Cθ ^ k := by
  obtain ⟨t₀, C₁, ht₀, hC₁, hI15⟩ := I15_full hd a CJ ha hCJ
  set qd : ℕ := 1 + (d + 2) * Fintype.card (Letter d) with hqd
  have hqd0 : (0 : ℝ) ≤ qd := Nat.cast_nonneg _
  set ρ : ℝ := min 1 (t₀ / (4 * (qd : ℝ) / θ + 2)) with hρ
  have hden : 0 < 4 * (qd : ℝ) / θ + 2 := by positivity
  have hρ0 : 0 < ρ := lt_min one_pos (div_pos ht₀ hden)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hτ : ρ * (4 * (qd : ℝ) / θ + 2) ≤ t₀ := by
    have h := min_le_right 1 (t₀ / (4 * (qd : ℝ) / θ + 2))
    rw [← hρ, le_div_iff₀ hden] at h
    exact h
  refine ⟨2 * ⌈C₁⌉₊, ρ⁻¹ ^ 3, one_le_pow₀ (one_le_inv_iff₀.2 ⟨hρ0, hρ1⟩), ?_⟩
  intro V _ _ P n hn 𝔗 hTab E _ _ _ M v hM hv j m δ hδ k
  obtain ⟨-, J, hJ, hA2⟩ := hTab
  set st := dartState P δ with hst
  have hc : st.cur ∈ st.R := hδ
  have hR : st.R ⊆ P.S := subset_refl _
  set w : Word d m → ℝ := fun q => if (runFrom P st q).isSome then mass d m else 0 with hw
  have hw0 : ∀ q, 0 ≤ w q := fun q => by
    simp only [hw]; split_ifs
    · exact I12.mass_nonneg _
    · exact le_rfl
  have hW0 : ∀ (q : Word d m) (D : DrawSeq V 𝔗.k m), 0 ≤ drawW P 𝔗 st j q D :=
    fun q D => drawW_nonneg P 𝔗 st j q D
  set b : Finset (V × MoveType V d) → Word d m → DrawSeq V 𝔗.k m → ℝ := fun S q D =>
    if S.image Prod.fst ⊆ Fset P 𝔗 st q D ∧ S.card ≤ k then
      2 ^ S.card * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ hitsN P 𝔗 st (S.image Prod.fst) q D) else 0 with hb
  have hb0 : ∀ S q D, 0 ≤ b S q D := fun S q D => by
    simp only [hb]; split_ifs
    · positivity
    · exact le_rfl
  set G : Finset (V × MoveType V d) → ℝ := fun S => if IsGraph S ∧ Realizable P S then 1 else 0
    with hG
  have hG0 : ∀ S, 0 ≤ G S := fun S => by simp only [hG]; split_ifs <;> norm_num
  -- Step 1: the coefficient at `S` is a mixture of copies
  have h1 : ∀ S, θ⁻¹ ^ S.card * ‖coeffMob P 𝔗 M v δ j m k S‖ ^ 2 ≤
      θ⁻¹ ^ S.card * G S * (∑ q, w q * ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
        b S q D) ^ 2 := by
    intro S
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [coeffMob_eq]
    simp only [hG]
    split_ifs with hGR
    · rw [one_mul]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hw0 q)]
      by_cases hq : (runFrom P st q).isSome = true
      · refine mul_le_mul_of_nonneg_left ?_ (hw0 q)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hW0 q D)]
        exact mul_le_mul_of_nonneg_left (Xs_le P 𝔗 M hM v hv δ j k hρ0 hρ1 q D hq S hGR.1 hGR.2)
          (hW0 q D)
      · simp only [hw, if_neg hq, zero_mul, le_refl]
    · simp
  -- Step 2: the pair bound
  have h2 : ∀ q D q' D', ∑ S, θ⁻¹ ^ S.card * G S * (b S q D * b S q' D') ≤
      (ρ⁻¹ ^ 3) ^ k * Real.exp (t₀ * (((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ) +
        (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ) + (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ))) := by
    intro q D q' D'
    set N := hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D
    set N' := hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D'
    have hpt : ∀ S, θ⁻¹ ^ S.card * G S * (b S q D * b S q' D') ≤
        (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N')) *
          (if IsGraph S ∧ Realizable P S ∧ S.image Prod.fst ⊆ Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D' ∧ S.card ≤ k then
            (4 * θ⁻¹) ^ S.card else 0) := by
      intro S
      simp only [hG, hb]
      by_cases hGR : IsGraph S ∧ Realizable P S
      · by_cases h1 : S.image Prod.fst ⊆ Fset P 𝔗 st q D ∧ S.card ≤ k
        · by_cases h2 : S.image Prod.fst ⊆ Fset P 𝔗 st q' D' ∧ S.card ≤ k
          · rw [if_pos hGR, if_pos h1, if_pos h2, if_pos ⟨hGR.1, hGR.2,
              Finset.subset_inter h1.1 h2.1, h1.2⟩]
            have hN1 : (1 + 2 * ρ) ^ hitsN P 𝔗 st (S.image Prod.fst) q D ≤ (1 + 2 * ρ) ^ N :=
              pow_le_pow_right₀ (by linarith) (hitsN_mono P 𝔗 st h2.1 q D)
            have hN2 : (1 + 2 * ρ) ^ hitsN P 𝔗 st (S.image Prod.fst) q' D' ≤ (1 + 2 * ρ) ^ N' :=
              pow_le_pow_right₀ (by linarith) (hitsN_mono P 𝔗 st h1.1 q' D')
            have e4 : (4 * θ⁻¹) ^ S.card = θ⁻¹ ^ S.card * (2 ^ S.card * 2 ^ S.card) := by
              rw [show (4 : ℝ) * θ⁻¹ = 2 * 2 * θ⁻¹ by norm_num, mul_pow, mul_pow]; ring
            rw [e4]
            have hk : 0 ≤ ρ⁻¹ ^ k := by positivity
            calc θ⁻¹ ^ S.card * 1 * (2 ^ S.card * (ρ⁻¹ ^ k *
                  (1 + 2 * ρ) ^ hitsN P 𝔗 st (S.image Prod.fst) q D) *
                (2 ^ S.card * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ hitsN P 𝔗 st (S.image Prod.fst) q' D')))
                ≤ θ⁻¹ ^ S.card * 1 * (2 ^ S.card * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N) *
                  (2 ^ S.card * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N'))) := by
                  gcongr
              _ = _ := by ring
          · rw [if_neg h2]; simp only [mul_zero, mul_one]
            split_ifs <;> positivity
        · rw [if_neg h1]; simp only [zero_mul, mul_zero]
          split_ifs <;> positivity
      · rw [if_neg hGR, mul_zero, zero_mul]
        refine mul_nonneg (by positivity) ?_
        split_ifs
        · positivity
        · exact le_rfl
    calc ∑ S, θ⁻¹ ^ S.card * G S * (b S q D * b S q' D')
        ≤ ∑ S, (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N')) *
          (if IsGraph S ∧ Realizable P S ∧ S.image Prod.fst ⊆ Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D' ∧ S.card ≤ k then
            (4 * θ⁻¹) ^ S.card else 0) := Finset.sum_le_sum fun S _ => hpt S
      _ = (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N')) *
          ∑ S, (if IsGraph S ∧ Realizable P S ∧ S.image Prod.fst ⊆ Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D' ∧
            S.card ≤ k then (4 * θ⁻¹) ^ S.card else 0) := by rw [Finset.mul_sum]
      _ ≤ (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N * (ρ⁻¹ ^ k * (1 + 2 * ρ) ^ N')) *
          (ρ⁻¹ ^ k * (1 + ρ * (4 * θ⁻¹)) ^ (qd * (Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card)) :=
          mul_le_mul_of_nonneg_left (sum_S_le P _ k (by positivity) hρ0 hρ1) (by positivity)
      _ = (ρ⁻¹ ^ 3) ^ k * ((1 + 2 * ρ) ^ N * (1 + 2 * ρ) ^ N' *
          (1 + ρ * (4 * θ⁻¹)) ^ (qd * (Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card)) := by ring
      _ ≤ (ρ⁻¹ ^ 3) ^ k * (Real.exp (2 * ρ * N) * Real.exp (2 * ρ * N') *
          Real.exp (ρ * (4 * θ⁻¹) * (qd * (Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℕ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (mul_le_mul (one_add_pow_le_exp (by positivity) N)
            (one_add_pow_le_exp (by positivity) N') (by positivity) (by positivity))
            (one_add_pow_le_exp (by positivity) _) (by positivity) (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          push_cast
          have hc0 : (0 : ℝ) ≤ ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ) := Nat.cast_nonneg _
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
          have hN0' : (0 : ℝ) ≤ (N' : ℝ) := Nat.cast_nonneg _
          have e1 : ρ * (4 * θ⁻¹) * ((qd : ℝ) * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ)) =
              (ρ * (4 * (qd : ℝ) / θ)) * ((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ) := by
            field_simp
          rw [e1]
          have h4 : ρ * (4 * (qd : ℝ) / θ) ≤ t₀ := by
            have : 0 ≤ ρ * 2 := by positivity
            nlinarith [hτ]
          have h5 : 2 * ρ ≤ t₀ := by
            have : 0 ≤ ρ * (4 * (qd : ℝ) / θ) := by positivity
            nlinarith [hτ]
          nlinarith [mul_le_mul_of_nonneg_right h4 hc0, mul_le_mul_of_nonneg_right h5 hN0,
            mul_le_mul_of_nonneg_right h5 hN0']
  -- Step 3: assemble
  have hI := hI15 V P n hn 𝔗 J hJ hA2 st hc hR j m t₀ ht₀.le le_rfl
  calc wNorm θ (coeffMob P 𝔗 M v δ j m k)
      = ∑ S, θ⁻¹ ^ S.card * ‖coeffMob P 𝔗 M v δ j m k S‖ ^ 2 := rfl
    _ ≤ ∑ S, θ⁻¹ ^ S.card * G S * (∑ q, w q * ∑ D ∈ drawSupp P 𝔗 st j q,
          drawW P 𝔗 st j q D * b S q D) ^ 2 := Finset.sum_le_sum fun S _ => h1 S
    _ = ∑ S, ∑ q, ∑ q', ∑ D' ∈ drawSupp P 𝔗 st j q', ∑ D ∈ drawSupp P 𝔗 st j q,
          w q * w q' * (drawW P 𝔗 st j q' D' * (drawW P 𝔗 st j q D *
            (θ⁻¹ ^ S.card * G S * (b S q D * b S q' D')))) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [Finset.sum_comm]
        rw [show θ⁻¹ ^ S.card * G S * ((w q * ∑ D ∈ drawSupp P 𝔗 st j q,
            drawW P 𝔗 st j q D * b S q D) * (w q' * ∑ D' ∈ drawSupp P 𝔗 st j q',
              drawW P 𝔗 st j q' D' * b S q' D')) = θ⁻¹ ^ S.card * G S * (w q * w q') *
            ((∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D * b S q D) *
              (∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' * b S q' D')) by ring,
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D' _ => ?_
        ring
    _ = ∑ q, ∑ q', ∑ D' ∈ drawSupp P 𝔗 st j q', ∑ D ∈ drawSupp P 𝔗 st j q, ∑ S,
          w q * w q' * (drawW P 𝔗 st j q' D' * (drawW P 𝔗 st j q D *
            (θ⁻¹ ^ S.card * G S * (b S q D * b S q' D')))) :=
        sum_swap4 Finset.univ Finset.univ (fun q => drawSupp P 𝔗 st j q) _
    _ ≤ ∑ q, ∑ q', ∑ D' ∈ drawSupp P 𝔗 st j q', ∑ D ∈ drawSupp P 𝔗 st j q,
          w q * w q' * (drawW P 𝔗 st j q' D' * (drawW P 𝔗 st j q D *
            ((ρ⁻¹ ^ 3) ^ k * Real.exp (t₀ * (((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ) +
              (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ) + (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ)))))) := by
        refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ =>
          Finset.sum_le_sum fun D' _ => Finset.sum_le_sum fun D _ => ?_
        rw [show ∑ S, w q * w q' * (drawW P 𝔗 st j q' D' * (drawW P 𝔗 st j q D *
            (θ⁻¹ ^ S.card * G S * (b S q D * b S q' D')))) = w q * w q' *
            (drawW P 𝔗 st j q' D' * (drawW P 𝔗 st j q D *
              ∑ S, θ⁻¹ ^ S.card * G S * (b S q D * b S q' D'))) by
          simp only [Finset.mul_sum]]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h2 q D q' D') (hW0 q D)) (hW0 q' D'))
          (mul_nonneg (hw0 q) (hw0 q'))
    _ = (ρ⁻¹ ^ 3) ^ k * ∑ q : Word d m, ∑ q' : Word d m, w q * w q' *
          ∑ D' ∈ drawSupp P 𝔗 st j q', drawW P 𝔗 st j q' D' *
            ∑ D ∈ drawSupp P 𝔗 st j q, drawW P 𝔗 st j q D *
              Real.exp (t₀ * (((Fset P 𝔗 st q D ∩ Fset P 𝔗 st q' D').card : ℝ) +
                (hitsN P 𝔗 st (Fset P 𝔗 st q' D') q D : ℝ) +
                (hitsN P 𝔗 st (Fset P 𝔗 st q D) q' D' : ℝ))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ =>
          Finset.sum_congr rfl fun D' _ => Finset.sum_congr rfl fun D _ => ?_
        ring
    _ ≤ (ρ⁻¹ ^ 3) ^ k * (C₁ * ((n : ℝ) + 1) ^ C₁) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ (ρ⁻¹ ^ 3) ^ k * (((n : ℝ) + 2) ^ ⌈C₁⌉₊) ^ 2 :=
        mul_le_mul_of_nonneg_left (numeric_tube n C₁) (by positivity)
    _ = ((n : ℝ) + 2) ^ (2 * ⌈C₁⌉₊) * (ρ⁻¹ ^ 3) ^ k := by rw [← pow_mul]; ring

end FinalCoeff

end CoeffProof

section Nodes

variable {d : ℕ}

/-- **Node N-ASSIGN: `b = b_1`, and `b` depends on the prefix only through its types**
(integration.md lines 44 and 52–56: "Its raw suffix `Q` has the internally live law from this
dart, ignoring previous erasures, with an extra survival indicator against those erasures. This is
an exact expression with the original masses." and "It is a contraction and depends on the prefix
only by the queried types. For inconsistent assignments one can prefer the internal suffix type in
any original past query, testing the old erasures separately. All necessary answers are functions
of the suffix, tuples and old types. Write `M_i(0)` for empty old types. For the tuple of size `m_i`
interpolate by `M_i(0)+w^{1+m_i}(M_i(P)-M_i(0))`. Let `b_w` be the integrated continuation.").

There is a degree bound `D` (independent of the assignment) beyond which the Taylor coefficients
vanish, and at every prefix ending at the dart `δ` the continuation vector `b(P)` is the value at
`w = 1` of the interpolated continuation for the old assignment `H = pastType P`. -/
theorem contVec_eq_coeff_sum {V : Type*} [DecidableEq V] [Fintype V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : TableMats V d 𝔗.k E) (v : E) (j m : ℕ) (δ : Option V × V) :
    ∃ D : ℕ, (∀ (H : Assign V d) (k : ℕ), D < k → coeffVec P 𝔗 M v δ H j m k = 0) ∧
      ∀ p : Word d j, endDart P p = some δ →
        contVec P 𝔗 M v j m p = ∑ k ∈ range (D + 1), coeffVec P 𝔗 M v δ (P.pastType p) j m k :=
  contVec_eq_coeff_sum_proof P 𝔗 M v j m δ

/-- **Node N-TUBE: the tube bound** (integration.md lines 56–58: "On `[0,1]` these factors are
contractions. At distance at most `r` from that segment each factor has norm at most
`1+C_a r e^{a m_i}1_{\{tuple touches P\}}` for fixed small `r>0`, by bounding
`2(1+m_i)(1+r)^{m_i}`. Conditional independence and (A2) bound the mean of the product of the norms
by `\exp(C_a r v(Q)^\top Jv(P))`. Thus by (I13) and Jensen the norm of `b_w` in live prefix `L²` is
at most `(n+2)^C` throughout a fixed tube.").

The complexified live-prefix-`L²` norm at the dart, in real form, of `b_z = ∑_{k ≤ D} z^k β_k` is at
most `(n+2)^C` on the tube of radius `r`; `r` and `C` depend only on `d` and the table constants. -/
theorem tube_bound (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ (r : ℝ) (C : ℕ), 0 < r ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V d 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V) (D : ℕ),
        (∀ (H : Assign V d) (k : ℕ), D < k → coeffVec P 𝔗 M v δ H j m k = 0) →
        ∀ z ∈ InterpLog.tube r,
          ∑ p : Word d j, (if endDart P p = some δ then mass d j else 0) *
            (‖∑ k ∈ range (D + 1), (z ^ k).re • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2 +
              ‖∑ k ∈ range (D + 1), (z ^ k).im • coeffVec P 𝔗 M v δ (P.pastType p) j m k‖ ^ 2)
            ≤ ((((n : ℝ) + 2) ^ C) ^ 2) :=
  tube_bound_proof hd a CJ k₀ ha hCJ

/-- **Node N-COEFF: the coefficient bound** (integration.md lines 71–77: "Thus the coefficient
norm in the first copy is at most `2^{|S|+j}\sum_{l\le j}\binom Nl\le 4^j\rho^{-j}(1+\rho)^N`. The
possible common sets number at most `\rho^{-j}(1+C_d\rho)^{|F\cap F'|}`. Apply (I15) with
sufficiently small `ρ` to the product of both bounds, including `θ^{-j}`. This gives a squared
coefficient sum at order `j` bounded by `(n+2)^C C_θ^j`").

For the Möbius coefficients `c_{k,S}` of the order-`k` Taylor coefficient:
`∑_S θ^{-|S|}‖c_{k,S}‖² ≤ (n+2)^C C_θ^k`, with `C, C_θ` depending only on `d`, the table constants
and `θ`, at every dart whose current vertex lies in `S` (the darts at which prefixes end; round-1
statement change, design report §9).  Uses (I15) `I15_full`. -/
theorem coeff_bound (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (C : ℕ) (Cθ : ℝ), 1 ≤ Cθ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V d 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V), δ.2 ∈ P.S → ∀ (k : ℕ),
        wNorm θ (coeffMob P 𝔗 M v δ j m k) ≤ ((n : ℝ) + 2) ^ C * Cθ ^ k :=
  coeff_bound_proof hd a CJ k₀ ha hCJ θ hθ0 hθ1

/-- The numerical step of the assembly: with `K = ⌈K₀(1 + log⁺((n+2)^{C₁}/ε))⌉`,
`(K+1) ∑_{k ≤ K} (n+2)^{C₂} C_θ'^k ≤ ((n+2)/ε)^{⌈C₂ + A log(4C_θ')⌉}`, `A = K₀(C₁+3)+2`. -/
theorem final_bound (K₀ : ℝ) (hK₀ : 0 < K₀) (C₁ C₂ : ℕ) (Cθ' : ℝ) (hCθ' : 1 ≤ Cθ') (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((⌈K₀ * (1 + Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε)))⌉₊ : ℝ) + 1) *
        ∑ k ∈ range (⌈K₀ * (1 + Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε)))⌉₊ + 1),
          ((n : ℝ) + 2) ^ C₂ * Cθ' ^ k ≤
      (((n : ℝ) + 2) / ε) ^ ⌈(C₂ : ℝ) + (K₀ * ((C₁ : ℝ) + 3) + 2) * Real.log (4 * Cθ')⌉₊ := by
  set A : ℝ := K₀ * ((C₁ : ℝ) + 3) + 2 with hA
  set K : ℕ := ⌈K₀ * (1 + Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε)))⌉₊ with hKdef
  set x : ℝ := ((n : ℝ) + 2) / ε with hxdef
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hx : (n : ℝ) + 2 ≤ x := le_div_self (by linarith) hε hε1
  have hx2 : 2 ≤ x := hn2.trans hx
  have hx0 : 0 < x := by linarith
  have hinv : 1 / ε ≤ x := div_le_div_of_nonneg_right (by linarith) hε.le
  set L : ℝ := Real.log x with hL
  have hL2 : 1 / 2 ≤ L := by
    have h1 := Real.one_sub_inv_le_log_of_pos hx0
    have h2 : x⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hx2
    linarith
  have hmax : max 1 ((((n : ℝ) + 2) ^ C₁) / ε) ≤ x ^ (C₁ + 1) := by
    refine max_le (one_le_pow₀ (by linarith)) ?_
    calc (((n : ℝ) + 2) ^ C₁) / ε = ((n : ℝ) + 2) ^ C₁ * (1 / ε) := by ring
      _ ≤ x ^ C₁ * x := mul_le_mul (pow_le_pow_left₀ (by linarith) hx C₁) hinv (by positivity)
          (by positivity)
      _ = x ^ (C₁ + 1) := (pow_succ x C₁).symm
  have hlog : Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε)) ≤ ((C₁ : ℝ) + 1) * L := by
    calc _ ≤ Real.log (x ^ (C₁ + 1)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
      _ = ((C₁ : ℝ) + 1) * L := by rw [Real.log_pow]; push_cast; ring
  have hlog0 : 0 ≤ Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε)) :=
    Real.log_nonneg (le_max_left _ _)
  have hK : (K : ℝ) ≤ A * L := by
    have h1 : (K : ℝ) < K₀ * (1 + Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε))) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : K₀ * (1 + Real.log (max 1 ((((n : ℝ) + 2) ^ C₁) / ε))) ≤
        K₀ * (1 + ((C₁ : ℝ) + 1) * L) := mul_le_mul_of_nonneg_left (by linarith) hK₀.le
    have h3 : K₀ * (1 + ((C₁ : ℝ) + 1) * L) + 1 ≤ A * L := by
      rw [hA]
      nlinarith [mul_nonneg hK₀.le (show (0 : ℝ) ≤ 2 * L - 1 by linarith)]
    linarith
  have hsum : ∑ k ∈ range (K + 1), ((n : ℝ) + 2) ^ C₂ * Cθ' ^ k ≤
      ((K : ℝ) + 1) * (((n : ℝ) + 2) ^ C₂ * Cθ' ^ K) := by
    calc ∑ k ∈ range (K + 1), ((n : ℝ) + 2) ^ C₂ * Cθ' ^ k
        ≤ ∑ _k ∈ range (K + 1), ((n : ℝ) + 2) ^ C₂ * Cθ' ^ K :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hCθ' (by simp only [Finset.mem_range] at hk; omega)) (by positivity)
      _ = ((K : ℝ) + 1) * (((n : ℝ) + 2) ^ C₂ * Cθ' ^ K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hK2 : ((K : ℝ) + 1) ^ 2 ≤ 4 ^ K := by
    have h : (K : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
    calc ((K : ℝ) + 1) ^ 2 ≤ (2 ^ K) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = 4 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hlog4 : 0 ≤ Real.log (4 * Cθ') := Real.log_nonneg (by linarith)
  have e1 : Real.exp (K * Real.log (4 * Cθ')) = (4 * Cθ') ^ K := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have e2 : Real.exp (C₂ * L) = x ^ C₂ := by rw [Real.exp_nat_mul, Real.exp_log hx0]
  have e3 : Real.exp (⌈(C₂ : ℝ) + A * Real.log (4 * Cθ')⌉₊ * L) =
      x ^ ⌈(C₂ : ℝ) + A * Real.log (4 * Cθ')⌉₊ := by
    rw [Real.exp_nat_mul, Real.exp_log hx0]
  rw [← e3]
  calc ((K : ℝ) + 1) * ∑ k ∈ range (K + 1), ((n : ℝ) + 2) ^ C₂ * Cθ' ^ k
      ≤ ((K : ℝ) + 1) * (((K : ℝ) + 1) * (((n : ℝ) + 2) ^ C₂ * Cθ' ^ K)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((K : ℝ) + 1) ^ 2 * (((n : ℝ) + 2) ^ C₂ * Cθ' ^ K) := by ring
    _ ≤ 4 ^ K * (((n : ℝ) + 2) ^ C₂ * Cθ' ^ K) :=
        mul_le_mul_of_nonneg_right hK2 (by positivity)
    _ = ((n : ℝ) + 2) ^ C₂ * (4 * Cθ') ^ K := by rw [mul_pow]; ring
    _ ≤ x ^ C₂ * Real.exp (A * Real.log (4 * Cθ') * L) := by
        refine mul_le_mul (pow_le_pow_left₀ (by linarith) hx C₂) ?_ (by positivity)
          (by positivity)
        rw [← e1]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (((C₂ : ℝ) + A * Real.log (4 * Cθ')) * L) := by
        rw [← e2, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (⌈(C₂ : ℝ) + A * Real.log (4 * Cθ')⌉₊ * L) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith))

/-- **(I14) from the nodes** — the proof DAG composes to exactly the frozen statement
`continuation_vector_decomp_T` (same quantifiers, same normalization).  Uses the nodes
`tube_bound`, `coeff_bound`, `contVec_eq_coeff_sum` and the nodes `interp_L2`,
`approx_coeffMob`, `assembly`, `final_bound`. -/
theorem continuation_vector_decomp_T_of_nodes (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a)
    (hCJ : 0 ≤ CJ) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cθ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V d 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ c : Finset (V × MoveType V d) → E,
          wNorm θ c ≤ (((n : ℝ) + 2) / ε) ^ Cθ ∧ errSq P 𝔗 M v j m δ c ≤ ε ^ 2 := by
  obtain ⟨r, C₁, hr, hT⟩ := tube_bound hd a CJ k₀ ha hCJ
  obtain ⟨K₀, lam, hK₀, hlam, hlam0, hI⟩ := interp_L2 r hr
  obtain ⟨C₂, Cθ', hCθ', hC⟩ := coeff_bound hd a CJ k₀ ha hCJ θ hθ0 hθ1
  refine ⟨⌈(C₂ : ℝ) + (K₀ * ((C₁ : ℝ) + 3) + 2) * Real.log (4 * Cθ')⌉₊, ?_⟩
  intro V _ _ P n hn 𝔗 hTab E _ _ _ M v hM hv j m δ ε hε hε1
  by_cases hδS : δ.2 ∈ P.S
  swap
  · -- no prefix ends at a dart whose current vertex is outside `S`: the zero family works
    refine ⟨0, ?_, ?_⟩
    · unfold wNorm
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero]
      have : (0 : ℝ) < ((n : ℝ) + 2) / ε := div_pos (by positivity) hε
      positivity
    · unfold errSq
      rw [Finset.sum_eq_zero fun p _ => ?_]
      · positivity
      · rw [if_neg, zero_mul]
        intro hp
        obtain ⟨st, hst, rfl⟩ := run_of_endDart P hp
        exact hδS ((P.run_inv p st hst).sub (P.run_inv p st hst).cur_mem)
  obtain ⟨D, hD, hb⟩ := contVec_eq_coeff_sum P 𝔗 M v j m δ
  set B : ℝ := ((n : ℝ) + 2) ^ C₁ with hB
  set K : ℕ := ⌈K₀ * (1 + Real.log (max 1 (B / ε)))⌉₊ with hKdef
  set μ : Word d j → ℝ := fun p => if endDart P p = some δ then mass d j else 0 with hμ
  set β : ℕ → Word d j → E := fun k p => coeffVec P 𝔗 M v δ (P.pastType p) j m k with hβ
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by
    simp only [hμ]
    split_ifs
    · unfold mass; positivity
    · exact le_rfl
  have hint := hI μ β D B ε hμ0 hε (by positivity)
    (hT V P n hn 𝔗 hTab E M v hM hv j m δ D hD) K (Nat.le_ceil _)
  have hsumeq : ∀ p, ∑ k ∈ range (D + 1), lam K k • β k p =
      ∑ k ∈ range (K + 1), lam K k • β k p := by
    intro p
    have h1 : ∑ k ∈ range (D + 1), lam K k • β k p =
        ∑ k ∈ range (max D K + 1), lam K k • β k p := by
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
      simp only [Finset.mem_range] at hk hk'
      simp only [hβ, hD _ k (by omega), smul_zero]
    have h2 : ∑ k ∈ range (K + 1), lam K k • β k p =
        ∑ k ∈ range (max D K + 1), lam K k • β k p := by
      refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k hk hk' => ?_
      simp only [Finset.mem_range] at hk hk'
      rw [hlam0 K k (by omega), zero_smul]
    rw [h1, h2]
  have hint' : ∑ p : Word d j, (if endDart P p = some δ then mass d j else 0) *
      ‖contVec P 𝔗 M v j m p - ∑ k ∈ range (K + 1), lam K k • β k p‖ ^ 2 ≤ ε ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) hint
    by_cases hp : endDart P p = some δ
    · simp only [hμ, if_pos hp]
      rw [hb p hp, hsumeq p]
    · simp only [hμ, if_neg hp, zero_mul]
  obtain ⟨hw, herr⟩ := assembly P 𝔗 M v j m δ θ ε hθ0 K (lam K) (hlam K) β
    (fun k => coeffMob P 𝔗 M v δ j m k) (fun k => ((n : ℝ) + 2) ^ C₂ * Cθ' ^ k)
    (fun k _ p _ => (approx_coeffMob P 𝔗 M v δ j m k p).symm)
    (fun k _ => hC V P n hn 𝔗 hTab E M v hM hv j m δ hδS k) hint'
  exact ⟨_, le_trans hw (final_bound K₀ hK₀ C₁ C₂ Cθ' hCθ' n ε hε hε1), herr⟩

end Nodes

end I14
end CritFPTAS
