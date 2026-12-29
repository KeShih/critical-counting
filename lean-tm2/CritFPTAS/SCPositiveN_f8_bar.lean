import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[F8-BAR]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table, hint "F8-BAR") and §16
(round-1 prover result). Proves `f8_bar_proof : PosF8BarStmt` (frozen statement
`SCPositiveSplit.lean:215`). No `may_assume` edges. AI work, not human-reviewed.

Source (positive.md §4): "Otherwise `A` is entrywise nonnegative with positive diagonal. The function
`½u^⊤Au−Σ_a log u_a` on the positive orthant attains its minimum in the interior by coercivity and
the logarithmic barrier. There `u_a(Au)_a=1` and `u^⊤Au=k`."

Proof.
* `Φ(u) = ½ u^⊤Au − Σ_a log u_a` (`F8Bar.barPhi`).
* Coercivity (`F8Bar.phi_lb`): for `u > 0`, `A ≥ 0` entrywise gives `u^⊤Au ≥ Σ_a A_aa u_a²`, and
  `½αx² − log x ≥ −1/(2α)` (`log x ≤ x − 1`), so `Φ(u) ≥ (½A_aa u_a² − log u_a) − C` for every
  coordinate `a`, with `C = Σ_a 1/(2A_aa)`.
* The box `K = Π_a [ε, M_a]`, `ε = exp(−(R+1))`, `M_a = max 1 (2(R+2)/A_aa)`, `R = |Φ(1)| + C`,
  is compact and contains the all-ones vector; a minimizer `u` on `K` exists
  (`IsCompact.exists_isMinOn`), and `Φ(u) ≤ Φ(1)` forces `ε < u_a < M_a` for every `a`.
* `K` is a neighbourhood of `u` (`set_pi_mem_nhds`, `Icc_mem_nhds`), so `u` is a local minimum;
  along the line `t ↦ u + t e_a` (`IsLocalMin.comp_continuous`) Fermat's rule
  (`IsLocalMin.hasDerivAt_eq_zero`) gives `½((Au)_a + (A^⊤u)_a) − 1/u_a = 0`, and `A` is symmetric
  (`Matrix.PosSemidef.isHermitian`, `Matrix.IsHermitian.apply`).
* `k = 0` needs no separate case (all sums and products are empty).

Reused (Mathlib): `IsCompact.exists_isMinOn`, `isCompact_univ_pi`, `isCompact_Icc`, `set_pi_mem_nhds`,
`Icc_mem_nhds`, `IsMinOn.isLocalMin`, `IsLocalMin.comp_continuous`, `IsLocalMin.hasDerivAt_eq_zero`,
`HasDerivAt.fun_sum`, `HasDerivAt.mul`, `HasDerivAt.log`, `HasDerivAt.const_mul`,
`ContinuousOn.log`, `continuousOn_finsetSum`, `Real.log_le_sub_one_of_pos`,
`Matrix.PosSemidef.isHermitian`, `Matrix.IsHermitian.apply`, `Finset.single_le_sum`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

namespace F8Bar

variable {k : ℕ} (A : Fin k → Fin k → ℝ)

/-- The barrier objective `Φ(u) = ½ u^⊤Au − Σ_a log u_a` (positive.md §4). -/
def barPhi (u : Fin k → ℝ) : ℝ :=
  1 / 2 * ∑ i, ∑ j, u i * A i j * u j - ∑ i, Real.log (u i)

/-- `u^⊤Au ≥ Σ_a A_aa u_a²` for `u ≥ 0` and `A ≥ 0` entrywise. -/
lemma quad_ge_diag (hA0 : ∀ a b, 0 ≤ A a b) (u : Fin k → ℝ) (hu : ∀ i, 0 < u i) :
    ∑ i, A i i * u i ^ 2 ≤ ∑ i, ∑ j, u i * A i j * u j := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.single_le_sum (f := fun j => u i * A i j * u j)
    (fun j _ => mul_nonneg (mul_nonneg (hu i).le (hA0 i j)) (hu j).le) (Finset.mem_univ i)
  calc A i i * u i ^ 2 = u i * A i i * u i := by ring
    _ ≤ _ := h

/-- The scalar barrier bound `½αx² − log x ≥ −1/(2α)` for `α, x > 0`. -/
lemma scal_lb {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    -(1 / (2 * α)) ≤ 1 / 2 * α * x ^ 2 - Real.log x := by
  have hl := Real.log_le_sub_one_of_pos hx
  have h : 1 / 2 * α * x ^ 2 - x + 1 / (2 * α) = (α * x - 1) ^ 2 / (2 * α) := by
    field_simp; ring
  have h0 : 0 ≤ (α * x - 1) ^ 2 / (2 * α) := by positivity
  linarith

/-- **Coercivity.** For `u > 0` and every coordinate `a`,
`Φ(u) ≥ (½A_aa u_a² − log u_a) − Σ_i 1/(2A_ii)`. -/
lemma phi_lb (hA0 : ∀ a b, 0 ≤ A a b) (hdiag : ∀ a, 0 < A a a) (u : Fin k → ℝ)
    (hu : ∀ i, 0 < u i) (a : Fin k) :
    (1 / 2 * A a a * u a ^ 2 - Real.log (u a)) - ∑ i, 1 / (2 * A i i) ≤ barPhi A u := by
  have hq := quad_ge_diag A hA0 u hu
  have hg : ∀ i, 0 ≤ 1 / 2 * A i i * u i ^ 2 - Real.log (u i) + 1 / (2 * A i i) := fun i => by
    have := scal_lb (hdiag i) (hu i); linarith
  have h1 := Finset.single_le_sum
    (f := fun i => 1 / 2 * A i i * u i ^ 2 - Real.log (u i) + 1 / (2 * A i i))
    (fun i _ => hg i) (Finset.mem_univ a)
  have h2 : ∑ i, (1 / 2 * A i i * u i ^ 2 - Real.log (u i) + 1 / (2 * A i i)) =
      1 / 2 * ∑ i, A i i * u i ^ 2 - ∑ i, Real.log (u i) + ∑ i, 1 / (2 * A i i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  have hca : 0 ≤ 1 / (2 * A a a) := by have := hdiag a; positivity
  unfold barPhi
  linarith

/-- The barrier equations for a symmetric, entrywise nonnegative kernel with positive diagonal
(the content of [F8-BAR]; positive semidefiniteness is used only through symmetry). -/
theorem barrier_exists (hsym : ∀ i j, A j i = A i j) (hA0 : ∀ a b, 0 ≤ A a b)
    (hdiag : ∀ a, 0 < A a a) :
    ∃ u : Fin k → ℝ, (∀ a, 0 < u a) ∧ ∀ a, u a * ∑ b, A a b * u b = 1 := by
  -- constants of the box
  set C : ℝ := ∑ i, 1 / (2 * A i i) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by have := hdiag i; positivity
  set Φ₁ : ℝ := barPhi A (fun _ => 1) with hΦ₁
  set R : ℝ := |Φ₁| + C with hR
  have hR0 : 0 ≤ R := by positivity
  set ε : ℝ := Real.exp (-(R + 1)) with hεdef
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set M : Fin k → ℝ := fun i => max 1 (2 * (R + 2) / A i i) with hMdef
  set K : Set (Fin k → ℝ) := Set.pi Set.univ (fun i => Set.Icc ε (M i)) with hKdef
  have hKc : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
  have h1K : (fun _ => (1 : ℝ)) ∈ K := fun i _ => ⟨hε1, le_max_left _ _⟩
  have hpos : ∀ u ∈ K, ∀ i, 0 < u i := fun u hu i =>
    lt_of_lt_of_le hε (hu i (Set.mem_univ i)).1
  have hcont : ContinuousOn (barPhi A) K := by
    unfold barPhi
    apply ContinuousOn.sub
    · exact (by fun_prop :
        Continuous fun u : Fin k → ℝ => 1 / 2 * ∑ i, ∑ j, u i * A i j * u j).continuousOn
    · change ContinuousOn (fun u : Fin k → ℝ => ∑ i, Real.log (u i)) K
      exact continuousOn_finsetSum (Finset.univ : Finset (Fin k)) fun i _ =>
        ContinuousOn.log (continuous_apply i).continuousOn fun u hu => (hpos u hu i).ne'
  -- the minimizer on the box
  obtain ⟨u, huK, humin⟩ := hKc.exists_isMinOn ⟨_, h1K⟩ hcont
  have hu := hpos u huK
  have hle : barPhi A u ≤ Φ₁ := humin h1K
  have hΦabs : Φ₁ ≤ |Φ₁| := le_abs_self _
  -- it lies in the interior of the box
  have hint : ∀ a, ε < u a ∧ u a < M a := by
    intro a
    obtain ⟨hlo, hhi⟩ := huK a (Set.mem_univ a)
    have hlb := phi_lb A hA0 hdiag u hu a
    constructor
    · refine lt_of_le_of_ne hlo fun heq => ?_
      rw [← heq] at hlb
      have h0 : 0 ≤ 1 / 2 * A a a * ε ^ 2 := by have := hdiag a; positivity
      have hlog : Real.log ε = -(R + 1) := Real.log_exp _
      linarith
    · refine lt_of_le_of_ne hhi fun heq => ?_
      rw [heq] at hlb
      have hMa : 1 ≤ M a := le_max_left _ _
      have hMb : 2 * (R + 2) / A a a ≤ M a := le_max_right _ _
      have hαM : 2 * (R + 2) ≤ A a a * M a := by
        rw [div_le_iff₀ (hdiag a)] at hMb; linarith
      have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < M a)
      have hq : R ≤ 1 / 2 * A a a * M a ^ 2 - M a := by
        nlinarith [mul_le_mul_of_nonneg_left hαM (by linarith : (0 : ℝ) ≤ M a),
          mul_le_mul_of_nonneg_left hMa (by linarith : (0 : ℝ) ≤ R + 1)]
      linarith
  -- local minimum and Fermat's rule along the coordinate lines
  have hnhds : K ∈ nhds u :=
    set_pi_mem_nhds Set.finite_univ fun i _ => Icc_mem_nhds (hint i).1 (hint i).2
  have hloc : IsLocalMin (barPhi A) u := humin.isLocalMin hnhds
  refine ⟨u, hu, fun a => ?_⟩
  let ℓ : ℝ → (Fin k → ℝ) := fun t i => u i + t * (if i = a then 1 else 0)
  have hℓ0 : ℓ 0 = u := by funext i; simp [ℓ]
  have hℓc : Continuous ℓ := by
    refine continuous_pi fun i => ?_
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hloc' : IsLocalMin (barPhi A ∘ ℓ) 0 := by
    apply IsLocalMin.comp_continuous _ hℓc.continuousAt
    rw [hℓ0]; exact hloc
  have hd : ∀ i, HasDerivAt (fun t => ℓ t i) (if i = a then 1 else 0) 0 := fun i => by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).mul_const (if i = a then (1 : ℝ) else 0)).const_add
      (u i)
  have hq : ∀ i j, HasDerivAt (fun t => ℓ t i * A i j * ℓ t j)
      ((if i = a then 1 else 0) * A i j * u j + u i * A i j * (if j = a then 1 else 0)) 0 := by
    intro i j
    have h := ((hd i).mul_const (A i j)).mul (hd j)
    have e0 : ∀ m, ℓ 0 m = u m := fun m => by rw [hℓ0]
    rw [e0 i, e0 j] at h
    exact h
  have hl : ∀ i, HasDerivAt (fun t => Real.log (ℓ t i)) ((if i = a then 1 else 0) / u i) 0 := by
    intro i
    have h := (hd i).log (by rw [hℓ0]; exact (hu i).ne')
    rw [hℓ0] at h
    exact h
  have hD : HasDerivAt (barPhi A ∘ ℓ)
      (1 / 2 * ∑ i, ∑ j, ((if i = a then 1 else 0) * A i j * u j +
          u i * A i j * (if j = a then 1 else 0)) - ∑ i, (if i = a then 1 else 0) / u i) 0 :=
    ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hq i j).const_mul
      (1 / 2 : ℝ)).sub (HasDerivAt.fun_sum fun i _ => hl i)
  have h0 := hloc'.hasDerivAt_eq_zero hD
  have hs1 : ∑ i, ∑ j, ((if i = a then 1 else 0) * A i j * u j +
      u i * A i j * (if j = a then 1 else 0)) = 2 * ∑ b, A a b * u b := by
    simp only [Finset.sum_add_distrib]
    have e1 : ∀ i, ∑ j, (if i = a then (1 : ℝ) else 0) * A i j * u j =
        if i = a then ∑ j, A a j * u j else 0 := by
      intro i
      split_ifs with h
      · subst h; simp
      · simp
    have e2 : ∀ i, ∑ j, u i * A i j * (if j = a then (1 : ℝ) else 0) = u i * A i a := by
      intro i; simp
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [two_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hsym a i]; ring
  have hs2 : ∑ i, (if i = a then (1 : ℝ) else 0) / u i = 1 / u a := by
    simp [ite_div]
  rw [hs1, hs2] at h0
  have hua := (hu a).ne'
  have hS : ∑ b, A a b * u b = 1 / u a := by linarith
  rw [hS]
  field_simp

end F8Bar

/-- **[F8-BAR]** (positive.md §4: "Otherwise `A` is entrywise nonnegative with positive diagonal.
The function `½u^⊤Au−Σ_a log u_a` on the positive orthant attains its minimum in the interior by
coercivity and the logarithmic barrier. There `u_a(Au)_a=1` and `u^⊤Au=k`."). -/
theorem f8_bar_proof : PosF8BarStmt := by
  intro k A hA hA0 hdiag
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    simpa [star_trivial] using hA.isHermitian.apply i j
  exact F8Bar.barrier_exists (fun i j => A i j) hsym hA0 hdiag

end CritFPTAS.SCPositive
