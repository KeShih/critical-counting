import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCClockEst

/-!
# SC-OBS (obligation `scobs`): node `lr_taylor` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.lr_taylor).
Frozen statement: `SCObsSubNodes.lean:33` (`CritFPTAS.SCObs.lr_taylor : LrTaylorStmt`, proposition
`SCObsDefsPlan.lean:131`), may assume: none.

Source (observations.md §3): "For any `h'` in the box the covariance estimate bounds the log moment
above its tangent by half the sum of the analogous differences for the conjugates."

Proof. Put `δ = h' − h`, `X_I = σ(I) − p` and `α_I = π_{S,k}(I) e^{⟨h, X_I⟩}`, `c_I = ⟨δ, X_I⟩`, so
that `tiltMom(h + uδ) = Σ_I α_I e^{u c_I}`.
1. `lr_taylor_lse` (calculus core, any finite family): if the tilted variance `m''/m − (m'/m)²` of
   `m(u) = Σ α e^{uc}` is at most `K` on `[0,1]`, then `log m(1) ≤ log m(0) + m'(0)/m(0) + K/2`
   (two applications of `antitoneOn_of_hasDerivWithinAt_nonpos`, as in `SCProb.herbst`).
2. `lr_taylor_post` (`postE_eq_hcE`, `actK_eq_exp`): the posterior expectation of
   `f · e^{⟨g, X⟩}` is a positive constant times `Σ_{J ⊆ V−N[S] indep} ∏_{v∈J} actObs lam D t_k g v ·
   f(S ∪ J)`; so the tilted variance is a variance under the hard-core law on `availU H S` at
   `actObs lam D t_k (h + uδ)`, and `c(S ∪ J) = Σ_i δ_i σ_i(J) + c₀` there.
3. `lr_taylor_var`: that variance is `Σ_{ij} δ_iδ_j hcCov(σ_i, σ_j)`.
4. `O4Bounds` (ii) at `T = availU H S`, `t = t_k ≥ 0`, tilt `h + uδ` (in the box for `u ∈ [0,1]`),
   with `x_i = δ_i/√w_i`: `√w_i x_i = δ_i` (`δ_i = 0` where `w_i = 0`, forced by the box), and
   `Σ x_i² = Σ_{w_i>0} δ_i²/w_i`. So `K = C₁ Σ_{w_i>0} δ_i²/w_i`.
5. `m'(0)/m(0) = Σ_i tiltMean_i δ_i` (definition of `tiltMean`).

Main theorem `CritFPTAS.SCObs.N.lr_taylor` (§11.2 convention); `N.lr_taylor_proof` is the same
theorem under the name requested by the prover task. Both have the frozen type `LrTaylorStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SCClock

/-! ## Abstract one-dimensional facts -/

section abstract

variable {ι : Type*}

/-- **Second-order bound for a log-sum-exp** (the calculus core of `lr_taylor`). For weights
`α ≥ 0` with positive total mass and slopes `c`, write `m(u) = Σ α e^{uc}`; if the tilted variance
`m''/m − (m'/m)²` is at most `K` on `[0,1]`, then `log m(1) ≤ log m(0) + m'(0)/m(0) + K/2`. -/
theorem lr_taylor_lse (s : Finset ι) (α c : ι → ℝ) (hα : ∀ I ∈ s, 0 ≤ α I)
    (h0 : 0 < ∑ I ∈ s, α I) (K : ℝ)
    (hvar : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∑ I ∈ s, α I * (c I ^ 2 * Real.exp (u * c I))) / (∑ I ∈ s, α I * Real.exp (u * c I)) -
        ((∑ I ∈ s, α I * (c I * Real.exp (u * c I))) /
          (∑ I ∈ s, α I * Real.exp (u * c I))) ^ 2 ≤ K) :
    Real.log (∑ I ∈ s, α I * Real.exp (c I)) ≤
      Real.log (∑ I ∈ s, α I) + (∑ I ∈ s, α I * c I) / (∑ I ∈ s, α I) + K / 2 := by
  set m0 : ℝ → ℝ := fun u => ∑ I ∈ s, α I * Real.exp (u * c I) with hm0
  set m1 : ℝ → ℝ := fun u => ∑ I ∈ s, α I * (c I * Real.exp (u * c I)) with hm1
  set m2 : ℝ → ℝ := fun u => ∑ I ∈ s, α I * (c I ^ 2 * Real.exp (u * c I)) with hm2
  have hpos : ∀ u, 0 < m0 u := by
    intro u
    obtain ⟨I, hI, hαI⟩ : ∃ I ∈ s, 0 < α I := by
      by_contra hcon
      push Not at hcon
      have : ∑ I ∈ s, α I = 0 := sum_eq_zero fun I hI => le_antisymm (hcon I hI) (hα I hI)
      linarith
    exact lt_of_lt_of_le (mul_pos hαI (Real.exp_pos _))
      (single_le_sum (f := fun I => α I * Real.exp (u * c I))
        (fun J hJ => mul_nonneg (hα J hJ) (Real.exp_pos _).le) hI)
  have hlin : ∀ (I : ι) (u : ℝ), HasDerivAt (fun u => u * c I) (c I) u := by
    intro I u
    simpa using (hasDerivAt_id' u).mul_const (c I)
  have hd0 : ∀ u, HasDerivAt m0 (m1 u) u := by
    intro u
    have h : ∀ I ∈ s, HasDerivAt (fun u => α I * Real.exp (u * c I))
        (α I * (c I * Real.exp (u * c I))) u := by
      intro I _
      exact ((hlin I u).exp.const_mul (α I)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum h
  have hd1 : ∀ u, HasDerivAt m1 (m2 u) u := by
    intro u
    have h : ∀ I ∈ s, HasDerivAt (fun u => α I * (c I * Real.exp (u * c I)))
        (α I * (c I ^ 2 * Real.exp (u * c I))) u := by
      intro I _
      exact (((hlin I u).exp.const_mul (c I)).const_mul (α I)).congr_deriv (by ring)
    exact HasDerivAt.fun_sum h
  have hg : ∀ u, HasDerivAt (fun u => Real.log (m0 u)) (m1 u / m0 u) u :=
    fun u => (hd0 u).log (hpos u).ne'
  have hr : ∀ u, HasDerivAt (fun u => m1 u / m0 u)
      ((m2 u * m0 u - m1 u * m1 u) / m0 u ^ 2) u :=
    fun u => (hd1 u).div (hd0 u) (hpos u).ne'
  have hr' : ∀ u, 0 ≤ u → u ≤ 1 → (m2 u * m0 u - m1 u * m1 u) / m0 u ^ 2 ≤ K := by
    intro u hu0 hu1
    have hv := hvar u hu0 hu1
    have e : (m2 u * m0 u - m1 u * m1 u) / m0 u ^ 2 = m2 u / m0 u - (m1 u / m0 u) ^ 2 := by
      have := (hpos u).ne'
      field_simp
    rw [e]
    exact hv
  -- `ψ(u) = m'(u)/m(u) − K u` is antitone on `[0,1]`
  set ψ : ℝ → ℝ := fun u => m1 u / m0 u - K * u with hψdef
  have hψd : ∀ u, HasDerivAt ψ ((m2 u * m0 u - m1 u * m1 u) / m0 u ^ 2 - K * 1) u :=
    fun u => (hr u).sub ((hasDerivAt_id' u).const_mul K)
  have hψ : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun u => (m2 u * m0 u - m1 u * m1 u) / m0 u ^ 2 - K * 1)
      (fun x _ => (hψd x).continuousAt.continuousWithinAt) ?_ ?_
    · intro x _
      exact (hψd x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have := hr' x hx.1.le hx.2.le
      linarith
  -- `φ(u) = log m(u) − u m'(0)/m(0) − (K/2) u²` is antitone on `[0,1]`
  set φ : ℝ → ℝ := fun u => Real.log (m0 u) - u * (m1 0 / m0 0) - K / 2 * (u * u) with hφdef
  have hφd : ∀ u, HasDerivAt φ
      (m1 u / m0 u - 1 * (m1 0 / m0 0) - K / 2 * (1 * u + u * 1)) u :=
    fun u => ((hg u).sub ((hasDerivAt_id' u).mul_const _)).sub
      (((hasDerivAt_id' u).mul (hasDerivAt_id' u)).const_mul _)
  have hφ : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (f' := fun u => m1 u / m0 u - 1 * (m1 0 / m0 0) - K / 2 * (1 * u + u * 1))
      (fun x _ => (hφd x).continuousAt.continuousWithinAt) ?_ ?_
    · intro x _
      exact (hφd x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h := hψ ⟨le_refl (0 : ℝ), zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
      simp only [hψdef, mul_zero, sub_zero] at h
      linarith
  have h01 := hφ ⟨le_refl (0 : ℝ), zero_le_one⟩ ⟨zero_le_one, le_refl (1 : ℝ)⟩ zero_le_one
  have e1 : m0 1 = ∑ I ∈ s, α I * Real.exp (c I) := by simp [hm0]
  have e0 : m0 0 = ∑ I ∈ s, α I := by simp [hm0]
  have e0' : m1 0 = ∑ I ∈ s, α I * c I := by simp [hm1]
  simp only [hφdef] at h01
  rw [← e1, ← e0, ← e0']
  linarith

/-- **Variance of a linear statistic** under a probability weight `ρ` (finite sum): the variance of
`Σ_i δ_i a_i + c₀` is `Σ_{i,j} δ_iδ_j Cov(a_i, a_j)`. -/
theorem lr_taylor_var {V : Type*} [Fintype V] (s : Finset ι) (ρ : ι → ℝ)
    (hρ : ∑ J ∈ s, ρ J = 1) (a : ι → V → ℝ) (δ : V → ℝ) (c0 : ℝ) :
    ∑ J ∈ s, ρ J * (∑ i, δ i * a J i + c0) ^ 2 - (∑ J ∈ s, ρ J * (∑ i, δ i * a J i + c0)) ^ 2 =
      ∑ i, ∑ j, δ i * δ j * (∑ J ∈ s, ρ J * (a J i * a J j) -
        (∑ J ∈ s, ρ J * a J i) * (∑ J ∈ s, ρ J * a J j)) := by
  set L : ι → ℝ := fun J => ∑ i, δ i * a J i with hL
  have e1 : ∑ J ∈ s, ρ J * (L J + c0) ^ 2 =
      ∑ J ∈ s, ρ J * L J ^ 2 + 2 * c0 * ∑ J ∈ s, ρ J * L J + c0 ^ 2 := by
    have : ∀ J, ρ J * (L J + c0) ^ 2 = ρ J * L J ^ 2 + 2 * c0 * (ρ J * L J) + c0 ^ 2 * ρ J :=
      fun J => by ring
    rw [sum_congr rfl fun J _ => this J, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      hρ, mul_one]
  have e2 : ∑ J ∈ s, ρ J * (L J + c0) = ∑ J ∈ s, ρ J * L J + c0 := by
    rw [sum_congr rfl fun J _ => mul_add (ρ J) (L J) c0, sum_add_distrib, ← sum_mul, hρ, one_mul]
  have e3 : ∑ J ∈ s, ρ J * L J ^ 2 = ∑ i, ∑ j, δ i * δ j * ∑ J ∈ s, ρ J * (a J i * a J j) := by
    have : ∀ J, ρ J * L J ^ 2 = ∑ i, ∑ j, δ i * δ j * (ρ J * (a J i * a J j)) := by
      intro J
      rw [hL, sq, Fintype.sum_mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun J _ => this J, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  have e4 : ∑ J ∈ s, ρ J * L J = ∑ i, δ i * ∑ J ∈ s, ρ J * a J i := by
    simp only [hL, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun J _ => by ring
  have e5 : (∑ i, δ i * ∑ J ∈ s, ρ J * a J i) ^ 2 =
      ∑ i, ∑ j, δ i * δ j * ((∑ J ∈ s, ρ J * a J i) * ∑ J ∈ s, ρ J * a J j) := by
    rw [sq, Fintype.sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  show ∑ J ∈ s, ρ J * (L J + c0) ^ 2 - (∑ J ∈ s, ρ J * (L J + c0)) ^ 2 = _
  rw [e1, e2, e3, e4]
  have e6 : ∀ i j, δ i * δ j * (∑ J ∈ s, ρ J * (a J i * a J j) -
      (∑ J ∈ s, ρ J * a J i) * (∑ J ∈ s, ρ J * a J j)) =
      δ i * δ j * ∑ J ∈ s, ρ J * (a J i * a J j) -
        δ i * δ j * ((∑ J ∈ s, ρ J * a J i) * ∑ J ∈ s, ρ J * a J j) := fun i j => by ring
  simp only [e6, sum_sub_distrib]
  rw [← e5]
  ring

end abstract

/-! ## The tilted clock posterior is a hard-core law -/

section concrete

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The clock experiment of `clockOf` satisfies the elementary hypotheses. -/
theorem lr_taylor_valid {lam : V → ℝ} (D : Finset V) {ε : ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) : (clockOf H lam D ε).Valid :=
  ⟨hlam, hε0, hε1.le⟩

/-- `actK k · e^{g} = actObs lam D t_k g` (`actK_eq_exp`). -/
theorem lr_taylor_actK {lam : V → ℝ} (D : Finset V) {ε : ℝ} (hε1 : ε < 1) (k : ℕ) (g : V → ℝ)
    (v : V) : (clockOf H lam D ε).actK k v * Real.exp (g v) = actObs lam D (gridT ε k) g v := by
  rw [ClockData.actK_eq_exp (M := clockOf H lam D ε) hε1]
  unfold actObs
  by_cases hv : v ∈ D
  · have hv' : v ∈ (clockOf H lam D ε).B := hv
    rw [if_pos hv', if_pos hv]
    show lam v * Real.exp (-(gridT ε k)) * Real.exp (g v) = lam v * Real.exp (g v - gridT ε k)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have hv' : v ∉ (clockOf H lam D ε).B := hv
    rw [if_neg hv', if_neg hv, sub_zero]
    rfl

/-- The available set of the clock experiment is `availU` (pattern of `SCObsN_done`). -/
theorem lr_taylor_avail (lam : V → ℝ) (D : Finset V) (ε : ℝ) (S : Finset V) :
    (clockOf H lam D ε).avail S = availU H S := by
  ext v
  rw [ClockData.mem_avail]
  unfold availU
  rw [mem_filter]
  exact Iff.rfl

/-- `postE_eq_hcE` for `clockOf`, on `availU`. -/
theorem lr_taylor_postE {lam : V → ℝ} (D : Finset V) {ε : ℝ} (hM : (clockOf H lam D ε).Valid)
    {S : Finset V} (hS : S ∈ indepSets H univ) (k : ℕ) (f : Finset V → ℝ) :
    (clockOf H lam D ε).postE S k f =
      hcE H ((clockOf H lam D ε).actK k) (availU H S) (fun J => f (S ∪ J)) := by
  rw [ClockData.postE_eq_hcE hM hS k f, lr_taylor_avail]
  rfl

/-- A set independent in `V − N[S]` is disjoint from `S`. -/
theorem lr_taylor_disj {S J : Finset V} (hJ : J ∈ indepSets H (availU H S)) : Disjoint S J := by
  rw [Finset.disjoint_left]
  intro u huS huJ
  have hu := (mem_indepSets.mp hJ).1 huJ
  simp only [availU, mem_filter, mem_univ, true_and] at hu
  exact hu.1 huS

/-- On `S ∪ J` with `J` independent in `V − N[S]`, the tilt splits as `e^{κ} ∏_{v∈J} e^{g_v}`. -/
theorem lr_taylor_exp {S J : Finset V} (hJ : J ∈ indepSets H (availU H S)) (g p : V → ℝ) :
    Real.exp (∑ i, g i * (occ i (S ∪ J) - p i)) =
      Real.exp (∑ i ∈ S, g i - ∑ i, g i * p i) * ∏ v ∈ J, Real.exp (g v) := by
  have hdisj : Disjoint S J := lr_taylor_disj H hJ
  have hsum : ∑ i, g i * (occ i (S ∪ J) - p i) =
      ∑ i ∈ S, g i + ∑ i ∈ J, g i - ∑ i, g i * p i := by
    have e : ∀ i, g i * (occ i (S ∪ J) - p i) = (if i ∈ S ∪ J then g i else 0) - g i * p i := by
      intro i
      unfold occ
      split_ifs <;> ring
    rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, sum_ite_mem, univ_inter,
      sum_union hdisj]
  rw [hsum, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  ring

/-- **The tilted clock posterior** (`postE_eq_hcE`, `actK_eq_exp`): the posterior expectation of
`f · e^{⟨g, σ − p⟩}` is a positive constant times the unnormalized hard-core sum on `V − N[S]` at
the activities `actObs lam D t_k g`, with `S` pinned. -/
theorem lr_taylor_post {lam : V → ℝ} (D : Finset V) {ε : ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (p : V → ℝ) {S : Finset V} (hS : S ∈ indepSets H univ) (k : ℕ)
    (g : V → ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ f : Finset V → ℝ,
      (clockOf H lam D ε).postE S k (fun I => f I * Real.exp (∑ i, g i * (occ i I - p i))) =
        A * ∑ J ∈ indepSets H (availU H S), (∏ v ∈ J, actObs lam D (gridT ε k) g v) * f (S ∪ J) := by
  have hM := lr_taylor_valid H D hlam hε0 hε1
  refine ⟨Real.exp (∑ i ∈ S, g i - ∑ i, g i * p i) /
    Zw H ((clockOf H lam D ε).actK k) (availU H S),
    div_pos (Real.exp_pos _) (Zw_pos (G := H) (ClockData.actK_nonneg hM k) _), fun f => ?_⟩
  rw [lr_taylor_postE H D hM hS]
  unfold hcE
  rw [div_mul_eq_mul_div, mul_sum]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  simp only []
  rw [lr_taylor_exp H hJ g p]
  have e : ∏ v ∈ J, actObs lam D (gridT ε k) g v =
      (∏ v ∈ J, (clockOf H lam D ε).actK k v) * ∏ v ∈ J, Real.exp (g v) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun v _ => (lr_taylor_actK H D hε1 k g v).symm
  rw [e]
  ring

/-- `hcE` as a sum against the normalized weights. -/
theorem lr_taylor_hcE_eq (b : V → ℝ) (T : Finset V) (f : Finset V → ℝ) :
    hcE H b T f = ∑ J ∈ indepSets H T, (∏ v ∈ J, b v) / Zw H b T * f J := by
  unfold hcE
  rw [sum_div]
  exact sum_congr rfl fun J _ => by ring

/-- `occ` is additive over a disjoint union. -/
theorem lr_taylor_occ_union {S J : Finset V} (hdisj : Disjoint S J) (i : V) :
    occ i (S ∪ J) = occ i J + occ i S := by
  unfold occ
  by_cases hS : i ∈ S <;> by_cases hJ : i ∈ J
  · exact absurd hJ (Finset.disjoint_left.mp hdisj hS)
  · simp [hS, hJ]
  · simp [hS, hJ]
  · simp [hS, hJ]

end concrete

/-! ## The node theorem -/

/-- **LR-TAYLOR** (frozen `SCObsSubNodes.lean:33`, proposition `SCObsDefsPlan.lean:131`;
observations.md §3: "For any `h'` in the box the covariance estimate bounds the log moment above its
tangent by half the sum of the analogous differences for the conjugates"). May assume: none.

Proof: with `δ = h' − h`, `g(u) = log tiltMom(h + uδ)` is a log-sum-exp in `u` over the clock
posterior (`lr_taylor_lse`); its second derivative is the tilted variance of `⟨δ, σ − p⟩`, which is
the hard-core variance `Σ_{ij} δ_iδ_j Cov(σ_i, σ_j)` on `V − N[S]` at `actObs lam D t_k (h + uδ)`
(`lr_taylor_post`, `lr_taylor_var`), bounded by `O4Bounds` (ii) with `x_i = δ_i/√w_i` (the segment
stays in the box; `δ_i = 0` where `w_i = 0`). -/
theorem lr_taylor : LrTaylorStmt := by
  intro V _ _ H _ lam D w J q h₀ C₁ hlam hw hO4 ε hε0 hε1 p S hS k h h' hh hh'
  set M := clockOf H lam D ε with hMdef
  have hM : M.Valid := lr_taylor_valid H D hlam hε0 hε1
  set δ : V → ℝ := fun i => h' i - h i with hδ
  set α : Finset V → ℝ := fun I => M.postLaw S k I * Real.exp (∑ i, h i * (occ i I - p i))
    with hα
  set c : Finset V → ℝ := fun I => ∑ i, δ i * (occ i I - p i) with hc
  set hs : ℝ → V → ℝ := fun u i => h i + u * δ i with hhs
  -- the moments of the segment are those of the tilted posterior
  have hF : ∀ (u : ℝ) (f : Finset V → ℝ),
      ∑ I ∈ indepSets M.G M.S, α I * (f I * Real.exp (u * c I)) =
        M.postE S k (fun I => f I * Real.exp (∑ i, hs u i * (occ i I - p i))) := by
    intro u f
    unfold ClockData.postE
    refine sum_congr rfl fun I _ => ?_
    have e : ∑ i, hs u i * (occ i I - p i) = ∑ i, h i * (occ i I - p i) + u * c I := by
      simp only [hhs, hc, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    beta_reduce
    rw [e, Real.exp_add]
    simp only [hα]
    ring
  -- the segment stays in the box; `δ = 0` off the support of `w`
  have hbox : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → inBox h₀ w (hs u) := by
    intro u hu0 hu1 i
    have e : hs u i = (1 - u) * h i + u * h' i := by
      simp only [hhs, hδ]
      ring
    rw [e]
    calc |(1 - u) * h i + u * h' i| ≤ |(1 - u) * h i| + |u * h' i| := abs_add_le _ _
      _ = (1 - u) * |h i| + u * |h' i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - u),
            abs_of_nonneg hu0]
      _ ≤ (1 - u) * (h₀ * w i) + u * (h₀ * w i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hh i) (by linarith))
            (mul_le_mul_of_nonneg_left (hh' i) hu0)
      _ = h₀ * w i := by ring
  have hδ0 : ∀ i, w i = 0 → δ i = 0 := by
    intro i hwi
    have h1 := hh i
    have h2 := hh' i
    rw [hwi, mul_zero] at h1 h2
    have e1 : h i = 0 := abs_nonpos_iff.mp h1
    have e2 : h' i = 0 := abs_nonpos_iff.mp h2
    simp only [hδ, e1, e2, sub_zero]
  have ht : 0 ≤ gridT ε k :=
    le_trans (mul_nonneg (Nat.cast_nonneg k) hε0) (gridT_bounds hε1 k).1
  have hsx : ∀ i, Real.sqrt (w i) * (δ i / Real.sqrt (w i)) = δ i := by
    intro i
    rcases (hw i).lt_or_eq with hpos | hzero
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
    · rw [hδ0 i hzero.symm]
      simp
  set Q : ℝ := ∑ i ∈ suppW w, δ i ^ 2 / w i with hQ
  have hx2 : ∑ i, (δ i / Real.sqrt (w i)) ^ 2 = Q := by
    rw [hQ]
    unfold suppW
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (hw i)]
    split_ifs with hpos
    · rfl
    · have : w i = 0 := le_antisymm (not_lt.mp hpos) (hw i)
      rw [this, div_zero]
  -- the variance bound along the segment
  have hvar : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∑ I ∈ indepSets M.G M.S, α I * (c I ^ 2 * Real.exp (u * c I))) /
          (∑ I ∈ indepSets M.G M.S, α I * Real.exp (u * c I)) -
        ((∑ I ∈ indepSets M.G M.S, α I * (c I * Real.exp (u * c I))) /
          (∑ I ∈ indepSets M.G M.S, α I * Real.exp (u * c I))) ^ 2 ≤ C₁ * Q := by
    intro u hu0 hu1
    obtain ⟨A, hA, hAf⟩ := lr_taylor_post H D hlam hε0 hε1 p hS k (hs u)
    set b := actObs lam D (gridT ε k) (hs u) with hb
    set T := availU H S with hT
    have hbnn : ∀ v, 0 ≤ b v := fun v => mul_nonneg (hlam v) (Real.exp_pos _).le
    set Z := Zw H b T with hZ
    have hZpos : 0 < Z := Zw_pos hbnn T
    set ρ : Finset V → ℝ := fun J => (∏ v ∈ J, b v) / Z with hρ
    have hρ1 : ∑ J ∈ indepSets H T, ρ J = 1 := by
      simp only [hρ]
      rw [← sum_div]
      exact div_self hZpos.ne'
    have hW : ∀ f : Finset V → ℝ, ∑ I ∈ indepSets M.G M.S, α I * (f I * Real.exp (u * c I)) =
        A * Z * ∑ J ∈ indepSets H T, ρ J * f (S ∪ J) := by
      intro f
      rw [hF u f, hAf f, mul_assoc]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun J _ => ?_
      simp only [hρ]
      field_simp
    have h0 : ∑ I ∈ indepSets M.G M.S, α I * Real.exp (u * c I) = A * Z := by
      have e := hW (fun _ => 1)
      simp only [one_mul, mul_one] at e
      rw [e, hρ1, mul_one]
    have h1 := hW c
    have h2 := hW (fun I => c I ^ 2)
    have hAZ : A * Z ≠ 0 := (mul_pos hA hZpos).ne'
    rw [h0, h1, h2, mul_div_cancel_left₀ _ hAZ, mul_div_cancel_left₀ _ hAZ]
    -- `c(S ∪ J) = Σ_i δ_i σ_i(J) + c₀` on the support
    set c0 : ℝ := ∑ i, δ i * (occ i S - p i) with hc0
    have hcJ : ∀ J ∈ indepSets H T, c (S ∪ J) = ∑ i, δ i * occ i J + c0 := by
      intro J hJ
      have hdisj := lr_taylor_disj H hJ
      simp only [hc, hc0]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [lr_taylor_occ_union hdisj]
      ring
    have e1 : ∑ J ∈ indepSets H T, ρ J * c (S ∪ J) =
        ∑ J ∈ indepSets H T, ρ J * (∑ i, δ i * occ i J + c0) :=
      sum_congr rfl fun J hJ => by rw [hcJ J hJ]
    have e2 : ∑ J ∈ indepSets H T, ρ J * c (S ∪ J) ^ 2 =
        ∑ J ∈ indepSets H T, ρ J * (∑ i, δ i * occ i J + c0) ^ 2 :=
      sum_congr rfl fun J hJ => by rw [hcJ J hJ]
    rw [e1, e2, lr_taylor_var (indepSets H T) ρ hρ1 (fun J i => occ i J) δ c0]
    have hcov : ∀ i j, hcCov H b T (occ i) (occ j) =
        ∑ J ∈ indepSets H T, ρ J * (occ i J * occ j J) -
          (∑ J ∈ indepSets H T, ρ J * occ i J) * (∑ J ∈ indepSets H T, ρ J * occ j J) := by
      intro i j
      unfold hcCov
      rw [lr_taylor_hcE_eq, lr_taylor_hcE_eq, lr_taylor_hcE_eq]
    simp only [← hcov]
    obtain ⟨-, hO4ii, -, -⟩ := hO4 T (gridT ε k) (hs u) ht (hbox u hu0 hu1)
    have hq := hO4ii (fun i => δ i / Real.sqrt (w i))
    simp only [hsx] at hq
    rw [hx2] at hq
    exact hq
  -- positivity and the tangent
  have hpos0 : 0 < ∑ I ∈ indepSets M.G M.S, α I := by
    obtain ⟨A, hA, hAf⟩ := lr_taylor_post H D hlam hε0 hε1 p hS k h
    have e' : ∑ I ∈ indepSets M.G M.S, α I =
        M.postE S k (fun I => 1 * Real.exp (∑ i, h i * (occ i I - p i))) := by
      unfold ClockData.postE
      refine sum_congr rfl fun I _ => ?_
      simp only [hα, one_mul]
    rw [e', hAf (fun _ => 1)]
    simp only [mul_one]
    exact mul_pos hA (Zw_pos (G := H) (fun v => mul_nonneg (hlam v) (Real.exp_pos _).le) _)
  have hm0 : ∑ I ∈ indepSets M.G M.S, α I = tiltMom M p h S k := rfl
  have hgrad : (∑ I ∈ indepSets M.G M.S, α I * c I) / (∑ I ∈ indepSets M.G M.S, α I) =
      ∑ i, tiltMean M p h S k i * (h' i - h i) := by
    rw [hm0]
    unfold tiltMean
    simp only [div_mul_eq_mul_div]
    rw [← sum_div]
    congr 1
    unfold ClockData.postE
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    simp only [hα, hc, hδ, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hm1 : ∑ I ∈ indepSets M.G M.S, α I * Real.exp (c I) = tiltMom M p h' S k := by
    have e := hF 1 (fun _ => 1)
    simp only [one_mul] at e
    rw [e]
    unfold tiltMom
    congr 1
    funext I
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [hhs, hδ]
    ring
  have key := lr_taylor_lse (indepSets M.G M.S) α c
    (fun I _ => mul_nonneg (ClockData.postLaw_nonneg hM S k I) (Real.exp_pos _).le) hpos0
    (C₁ * Q) hvar
  rw [hgrad, hm1, hm0] at key
  linarith

/-- `lr_taylor` under the name requested by the prover task (type verbatim the frozen statement). -/
theorem lr_taylor_proof : LrTaylorStmt := lr_taylor

end CritFPTAS.SCObs.N
