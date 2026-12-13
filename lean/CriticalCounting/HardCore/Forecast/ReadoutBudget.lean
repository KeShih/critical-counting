import CriticalCounting.HardCore.Forecast.SignedSwap

/-!
# Appendix E: finite readout envelope to a concrete polynomial degree

The factor 4^R in replacement is paid explicitly. Stability, the actual
integrated envelope bound and the physical estimates remain hypotheses.

Integration notes (review). Proved for any finite product law μ: union_activated (Activated holds for every readout that factors through the union ⋃_i E_i(x_i) ∪ ⋃_{i∈I} E_i(y_i); fold the fixed prior and last-step erasures into G and extend E_i to all seed values); plus_spike (plus_c g δ_∅ at Q equals c_|Q| ∂_Q g(∅), which discharges the identification listed as open in TriangularReadout); cutoff_pays (k ≥ R + ⌈4e^a R²/α²⌉ gives C(k+1,R) c_R² ≥ (4e^a)^R); tail_weighted (the base-averaged form of (II), c_R² Σ_{|Q|=R} E_{x,y}|∂_Q F_x(∅)|² ≤ C, gives a squared ANOVA tail ≤ C e^{-aR}); tail_of_majorant (C = M²K through StableFamily.majorize). The paper's 2^R gain is not used: the 4^R is paid by the larger cutoff. Converting e^{-aR} to e^{-aL} through R ≥ C0 L is left to the caller. Hypotheses, not proved here: the StableFamily itself; the envelope budget K, which integrates over all base draws, including discarded ones, and carries the analytic content of (II) in absolute-value form (it needs the absolute stack bound, the order induction (I), field smallness and a crude bound on exceptional draws); that the physical fields factor through the erasure union and are cube-valued on every draw, including off-validity unions (the zero-on-invalidity target is not union-symmetric). Also not proved: discard and selector accounting, undoing the conditioning, and ForecastTheorem. This is a conditional derivative-budget-to-tail transfer, not the physical forecast.

Contributed through the Dot helper handoff resumed-forecast-20261213/validity/readout-budget (sha256 5b78ba1f...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastSwap

open Finset Seeds Integration ForecastLayers

variable {m : ℕ} {Ω : Fin m → Type*}

/-- A concrete union model discharging precisely the activation symmetries. -/
def erased {β : Type*} [DecidableEq β] (E : ∀ i, Ω i → Finset β)
    (x : Vec Ω) (I : Finset (Fin m)) (y : Vec Ω) :=
  (univ.biUnion (fun i => E i (x i))) ∪ (I.biUnion (fun i => E i (y i)))

lemma erased_flip {β : Type*} [DecidableEq β] (E : ∀ i, Ω i → Finset β)
    (I : Finset (Fin m)) {a : Fin m} (ha : a ∈ I) (x y : Vec Ω) :
    erased E (flipAt {a} x y) I (flipAt {a} y x) = erased E x I y := by
  have sub (u v : Vec Ω) : erased E (flipAt {a} u v) I (flipAt {a} v u) ⊆ erased E u I v := by
    intro z hz
    rcases mem_union.mp hz with left | right
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp left
      by_cases he : i = a
      · subst i
        exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, by simpa [flipAt, Triangular.keep] using hi⟩)
      · exact mem_union_left _ (mem_biUnion.mpr
          ⟨i, mem_univ _, by simpa [flipAt, Triangular.keep, he] using hi⟩)
    · obtain ⟨i, hI, hi⟩ := mem_biUnion.mp right
      by_cases he : i = a
      · subst i
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_univ _, by simpa [flipAt, Triangular.keep] using hi⟩)
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨i, hI, by simpa [flipAt, Triangular.keep, he] using hi⟩)
  apply Subset.antisymm (sub x y)
  simpa only [flipAt, Triangular.keep_keep] using sub (flipAt {a} x y) (flipAt {a} y x)

theorem union_activated {β : Type*} [DecidableEq β] (E : ∀ i, Ω i → Finset β)
    (G : Finset β → ℝ) :
    Activated (fun x => G (univ.biUnion fun i => E i (x i)))
      (fun x I y => G (erased E x I y)) :=
  ⟨fun x y => by simp [erased], fun I _ h x y => congrArg G (erased_flip E I h x y)⟩

/-- R ensures a positive denominator. The factor 4 explicitly pays for
all signed orientations after squaring. -/
def cutoff (R : ℕ) (α a : ℝ) : ℕ :=
  R + ⌈4 * Real.exp a * (R : ℝ)^2 / α^2⌉₊

theorem cutoff_pays {α : ℝ} (hα : 0 < α) (a : ℝ) (R k : ℕ) (hk : cutoff R α a ≤ k) :
    (4 * Real.exp a)^R ≤ ((k+1).choose R : ℝ) * (Triangular.weight α R)^2 := by
  let D := k + 1 + 1 - R
  have hbase : 4 * Real.exp a * (R : ℝ)^2 ≤ (D : ℝ) * α^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hα)).mp
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈4 * Real.exp a * (R : ℝ)^2 / α^2⌉₊ ≤ D by
      unfold D; unfold cutoff at hk; omega)
  have hp : (0 : ℝ) < R.factorial := by exact_mod_cast Nat.factorial_pos R
  have hf : (R.factorial : ℝ) ≤ (R : ℝ)^R := by exact_mod_cast Nat.factorial_le_pow R
  have hc : (D : ℝ)^R ≤ ((k+1).choose R : ℝ) * R.factorial := by
    rw [mul_comm]
    exact_mod_cast (show D^R ≤ R.factorial * (k+1).choose R by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.pow_sub_le_descFactorial (k+1) R)
  rw [Triangular.weight_sq, ← mul_div_assoc, le_div_iff₀ hp]
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = (4 * Real.exp a)^R * (R.factorial : ℝ)^2 := by ring
    _ ≤ (4 * Real.exp a)^R * ((R : ℝ)^R)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hf 2) (by positivity)
    _ = (4 * Real.exp a * (R : ℝ)^2)^R := by
      rw [mul_pow (4 * Real.exp a), ← pow_mul (R : ℝ), Nat.mul_comm R 2, pow_mul]
    _ ≤ ((D : ℝ) * α^2)^R := pow_le_pow_left₀ (by positivity) hbase R
    _ = (D : ℝ)^R * (α^R)^2 := by
      rw [mul_pow, ← pow_mul α, Nat.mul_comm 2 R, pow_mul]
    _ ≤ (((k+1).choose R : ℝ) * R.factorial) * (α^R)^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

/-- The spike on the empty activation. -/
def spike (Ω : Fin m → Type*) (T : Finset (Fin m)) (_ : Vec Ω) : ℝ :=
  if T = ∅ then 1 else 0

lemma plus_spike (α : ℝ) (g : Finset (Fin m) → Vec Ω → ℝ)
    (Q : Finset (Fin m)) (y : Vec Ω) :
    Triangular.plus (Triangular.weight α) g (spike Ω) Q y =
      Triangular.weight α Q.card * Triangular.diff g Q ∅ y := by
  unfold Triangular.plus
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset Q))]
  · simp [spike, Triangular.coeff, Triangular.weight]
  · intro T _ hT
    simp [spike, hT]

variable [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {μ : ∀ i, Ω i → ℝ}
  {f : Vec Ω → ℝ} {F : Vec Ω → Finset (Fin m) → Vec Ω → ℝ}

omit [∀ i, DecidableEq (Ω i)] in
lemma pairSq_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (D : Vec Ω → Vec Ω → ℝ) :
    0 ≤ pairSq μ D :=
  sum_nonneg fun p _ => mul_nonneg
    (mul_nonneg (pmass_nonneg hμ0 p.1) (pmass_nonneg hμ0 p.2)) (sq_nonneg _)

/-- From the weighted squared derivative cost (with exceptions already paid)
to a passing-product truncation estimate. -/
theorem tail_weighted (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (hf : Activated f F) {α : ℝ} (hα : 0 < α) (a : ℝ) (R k : ℕ)
    (hk : cutoff R α a ≤ k) (C : ℝ)
    (hC : (Triangular.weight α R)^2 *
      (∑ Q ∈ (univ : Finset (Fin m)).powersetCard R, pairSq μ (row F Q)) ≤ C) :
    ∑ x, pmass μ x * (f x - anovaTrunc μ k f x)^2 ≤ C * Real.exp (-a * (R : ℝ)) := by
  let D := ∑ Q ∈ (univ : Finset (Fin m)).powersetCard R, pairSq μ (row F Q)
  let E := ∑ x, pmass μ x * (f x - anovaTrunc μ k f x)^2
  let N : ℝ := (k+1).choose R
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (show R ≤ k + 1 by unfold cutoff at hk; omega)
  have hD : 0 ≤ D := sum_nonneg fun Q _ => pairSq_nonneg hμ0 _
  rw [show -a * (R : ℝ) = -((R : ℝ) * a) by ring, Real.exp_neg, Real.exp_nat_mul,
    ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (Real.exp_pos _) _)).mpr
  apply (mul_le_mul_iff_right₀ hN).mp
  calc
    N * (E * (Real.exp a)^R) = (N * E) * (Real.exp a)^R := (mul_assoc _ _ _).symm
    _ ≤ (4^R * D) * (Real.exp a)^R :=
      mul_le_mul_of_nonneg_right (replacement_bound hμ0 hμ1 hf R k) (by positivity)
    _ = (4 * Real.exp a)^R * D := by rw [mul_pow]; ring
    _ ≤ (N * (Triangular.weight α R)^2) * D :=
      mul_le_mul_of_nonneg_right (cutoff_pays hα a R k hk) hD
    _ ≤ N * C := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC hN.le

variable {J σ : Type*} {I : Finset J} {z : J → σ → ℝ}
  {ℱ : ℕ → (σ → ℝ) → Prop} {M : ℝ}

/-- A common nonnegative majorant, taking the same base x in every row Q. -/
def envRow (Y : Vec Ω → Finset (Fin m) → Vec Ω → σ) (z : J → σ → ℝ) (I : Finset J)
    (α : ℝ) (R : ℕ) (Q : Finset (Fin m)) (x y : Vec Ω) : ℝ :=
  Triangular.envelope (Triangular.weight α) I
    (fun i => Triangular.readout (Y x) (z i)) (spike Ω) R Q y

omit [∀ i, DecidableEq (Ω i)] in
theorem cost_of_majorant (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hs : Triangular.StableFamily I z ℱ M) {α : ℝ} (hα : 0 < α)
    (Y : Vec Ω → Finset (Fin m) → Vec Ω → σ) (R : ℕ) (G : σ → ℝ) (hG : ℱ R G) :
    (Triangular.weight α R)^2 *
      (∑ Q ∈ (univ : Finset (Fin m)).powersetCard R,
        pairSq μ (row (fun x => Triangular.readout (Y x) G) Q)) ≤
    M^2 * ∑ Q ∈ (univ : Finset (Fin m)).powersetCard R, pairSq μ (envRow Y z I α R Q) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  unfold pairSq
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  have he := hs.majorize (fun k => (Triangular.weight_pos hα k).ne') (Y p.1)
    (spike Ω) R G hG Q (mem_powersetCard.mp hQ).2.le p.2
  rw [plus_spike, (mem_powersetCard.mp hQ).2] at he
  have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow, mul_pow] at hsq
  rw [mul_left_comm ((Triangular.weight α R)^2), mul_left_comm (M^2)]
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (pmass_nonneg hμ0 _) (pmass_nonneg hμ0 _))

/-- A finite row-to-tail bridge, conditional on stability, symmetry and the
actual integrated envelope bound. If k≥m the actual truncation is exact. -/
theorem tail_of_majorant (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (hs : Triangular.StableFamily I z ℱ M) {α : ℝ} (hα : 0 < α)
    (Y : Vec Ω → Finset (Fin m) → Vec Ω → σ) (R : ℕ) (G : σ → ℝ) (hG : ℱ R G)
    (hf : Activated f (fun x => Triangular.readout (Y x) G)) (a : ℝ) (K : ℝ)
    (hK : ∑ Q ∈ (univ : Finset (Fin m)).powersetCard R, pairSq μ (envRow Y z I α R Q) ≤ K) :
    let k := cutoff R α a
    ∑ x, pmass μ x * (f x - anovaTrunc μ k f x)^2 ≤
      (M^2 * K) * Real.exp (-a * (R : ℝ)) := by
  exact tail_weighted hμ0 hμ1 hf hα a R _ le_rfl _
    ((cost_of_majorant hμ0 hs hα Y R G hG).trans (mul_le_mul_of_nonneg_left hK (sq_nonneg M)))

end CriticalCounting.ForecastSwap
