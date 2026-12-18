import CriticalCounting.Walks.Prop31.Anova.Decomp

/-!
# The doubled product space and selections

Paper (§4, "Replacing intervals"): *"Let `Δ_Q` take differences replacing the coordinates of `Q`
by independent copies."*  and ("Restoring legality"): *"For general coordinates, draw two
independent values each and choose one by a fair bit."*

Both arguments live on the doubled space: two independent draws `ω₀, ω₁` of the product law.
For a selection pattern `c : ι → Bool` the point `sel c ω₀ ω₁` takes coordinate `j` from `ω₁`
if `c j` and from `ω₀` otherwise.

Main results.
* `E2_sel`: `sel c ω₀ ω₁` has the product law.
* `E2_pure` (core orthogonality): for `u` depending only on `A` and centered in each coordinate
  of `A`, and `v` likewise for `A'`,
  `E[u(sel c ω₀ ω₁) · conj v(sel c' ω₀ ω₁)] = [A = A' ∧ c = c' on A] · E[u · conj v]`.
  (If the patterns differ at some `j ∈ A`, or `j ∈ A \ A'`, integrate out the copy of
  coordinate `j` read by `u`; it is not read by the other factor.)

No deviations.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v u' v'

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

/-- Selection: coordinate `j` from `ω₁` if `c j`, else from `ω₀`. -/
def sel (c : ι → Bool) (ω₀ ω₁ : ∀ i, Ω i) : ∀ i, Ω i := fun j => if c j then ω₁ j else ω₀ j

lemma sel_eq_piecewise (c : ι → Bool) (ω₀ ω₁ : ∀ i, Ω i) :
    sel c ω₀ ω₁ = (univ.filter (fun j => c j = true)).piecewise ω₁ ω₀ := by
  funext j
  by_cases h : c j = true <;> simp [sel, h]

lemma sel_update_one {c : ι → Bool} {j : ι} (hc : c j = true) (ω₀ ω₁ : ∀ i, Ω i) (a : Ω j) :
    sel c ω₀ (update ω₁ j a) = update (sel c ω₀ ω₁) j a := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [sel, hc]
  · simp [sel, hi]

lemma sel_update_one' {c : ι → Bool} {j : ι} (hc : c j = false) (ω₀ ω₁ : ∀ i, Ω i) (a : Ω j) :
    sel c ω₀ (update ω₁ j a) = sel c ω₀ ω₁ := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [sel, hc]
  · simp [sel, hi]

lemma sel_update_zero {c : ι → Bool} {j : ι} (hc : c j = false) (ω₀ ω₁ : ∀ i, Ω i) (a : Ω j) :
    sel c (update ω₀ j a) ω₁ = update (sel c ω₀ ω₁) j a := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [sel, hc]
  · simp [sel, hi]

lemma sel_update_zero' {c : ι → Bool} {j : ι} (hc : c j = true) (ω₀ ω₁ : ∀ i, Ω i) (a : Ω j) :
    sel c (update ω₀ j a) ω₁ = sel c ω₀ ω₁ := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [sel, hc]
  · simp [sel, hi]

namespace PW

variable (P : PW Ω)

local notation "cj" => starRingEnd ℂ

section Module

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Fubini for two product spaces. -/
lemma E_comm {ι' : Type u'} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type v'}
    [∀ i, Fintype (Ω' i)] (Q : PW Ω') (F : (∀ i, Ω i) → (∀ i, Ω' i) → M) :
    P.E (fun x => Q.E (fun y => F x y)) = Q.E (fun y => P.E (fun x => F x y)) := by
  simp only [E, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => smul_comm _ _ _

/-- Expectation on the doubled space. -/
def E2 (F : (∀ i, Ω i) → (∀ i, Ω i) → M) : M := P.E (fun ω₀ => P.E (fun ω₁ => F ω₀ ω₁))

lemma E2_swap (F : (∀ i, Ω i) → (∀ i, Ω i) → M) :
    P.E2 F = P.E (fun ω₁ => P.E (fun ω₀ => F ω₀ ω₁)) := P.E_comm P F

/-- The selected point has the product law. -/
lemma E2_sel (c : ι → Bool) (h : (∀ i, Ω i) → M) :
    P.E2 (fun ω₀ ω₁ => h (sel c ω₀ ω₁)) = P.E h := by
  have : ∀ ω₀, P.E (fun ω₁ => h (sel c ω₀ ω₁)) = P.avg (univ.filter (fun j => c j = true)) h ω₀ :=
    fun ω₀ => by simp only [E, avg, sel_eq_piecewise]
  simp only [E2, this, E_avg]

lemma E2_sum {κ : Type*} (s : Finset κ) (F : κ → (∀ i, Ω i) → (∀ i, Ω i) → M) :
    P.E2 (fun ω₀ ω₁ => ∑ k ∈ s, F k ω₀ ω₁) = ∑ k ∈ s, P.E2 (F k) := by
  simp only [E2, P.E_sum]

lemma E2_const_mul (c : ℂ) (F : (∀ i, Ω i) → (∀ i, Ω i) → ℂ) :
    P.E2 (fun ω₀ ω₁ => c * F ω₀ ω₁) = c * P.E2 F := by
  simp only [E2, E, mul_sum, mul_smul_comm]

end Module

lemma conj_E (F : (∀ i, Ω i) → ℂ) : cj (P.E F) = P.E (fun ω => cj (F ω)) := by
  simp [E, map_sum, Complex.real_smul]

lemma ofReal_E2 (F : (∀ i, Ω i) → (∀ i, Ω i) → ℝ) :
    ((P.E2 F : ℝ) : ℂ) = P.E2 (fun ω ω' => (F ω ω' : ℂ)) := by
  simp only [E2, ofReal_E]

lemma conj_E2 (F : (∀ i, Ω i) → (∀ i, Ω i) → ℂ) :
    cj (P.E2 F) = P.E2 (fun ω₀ ω₁ => cj (F ω₀ ω₁)) := by
  simp only [E2, conj_E]

/-- The basic vanishing: the factor `u ∘ sel c` is centered in the copy of coordinate `j` that
it reads, and the other factor does not read that copy. -/
lemma E2_zero {j : ι} {c c' : ι → Bool} {u v : (∀ i, Ω i) → ℂ}
    (hu : P.intOut j u = fun _ => 0) (hv : IndepOf j v ∨ c' j ≠ c j) :
    P.E2 (fun ω₀ ω₁ => u (sel c ω₀ ω₁) * cj (v (sel c' ω₀ ω₁))) = 0 := by
  cases hc : c j
  · -- integrate out `ω₀ j`
    rw [E2_swap]
    have : ∀ ω₁, P.E (fun ω₀ => u (sel c ω₀ ω₁) * cj (v (sel c' ω₀ ω₁))) = 0 := by
      intro ω₁
      simp_rw [mul_comm (u _)]
      refine P.E_mul_eq_zero (j := j) ?_ ?_
      · intro ω₀ a
        rcases hv with hv | hv
        · cases hc' : c' j
          · simp only [sel_update_zero hc', hv _ a]
          · simp only [sel_update_zero' hc']
        · have hc' : c' j = true := by rw [hc] at hv; simpa using hv
          simp only [sel_update_zero' hc']
      · funext ω₀
        simp only [intOut, sel_update_zero hc]
        exact congrFun hu _
    simp only [this]
    exact P.E_zero
  · -- integrate out `ω₁ j`
    have : ∀ ω₀, P.E (fun ω₁ => u (sel c ω₀ ω₁) * cj (v (sel c' ω₀ ω₁))) = 0 := by
      intro ω₀
      simp_rw [mul_comm (u _)]
      refine P.E_mul_eq_zero (j := j) ?_ ?_
      · intro ω₁ a
        rcases hv with hv | hv
        · cases hc' : c' j
          · simp only [sel_update_one' hc']
          · simp only [sel_update_one hc', hv _ a]
        · have hc' : c' j = false := by rw [hc] at hv; simpa using hv
          simp only [sel_update_one' hc']
      · funext ω₁
        simp only [intOut, sel_update_one hc]
        exact congrFun hu _
    unfold E2
    simp only [this]
    exact P.E_zero

/-- Core orthogonality on the doubled space. -/
theorem E2_pure {A A' : Finset ι} {u v : (∀ i, Ω i) → ℂ} (hu : DepOn A u)
    (hu' : ∀ j ∈ A, P.intOut j u = fun _ => 0) (hv : DepOn A' v)
    (hv' : ∀ j ∈ A', P.intOut j v = fun _ => 0) (c c' : ι → Bool) :
    P.E2 (fun ω₀ ω₁ => u (sel c ω₀ ω₁) * cj (v (sel c' ω₀ ω₁))) =
      if A = A' ∧ ∀ j ∈ A, c j = c' j then P.ip u v else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hcc⟩ := h
    have : ∀ ω₀ ω₁, u (sel c ω₀ ω₁) = u (sel c' ω₀ ω₁) := fun ω₀ ω₁ =>
      hu _ _ fun j hj => by simp [sel, hcc j hj]
    simp only [this]
    exact P.E2_sel c' (fun ω => u ω * cj (v ω))
  · by_cases hAA : A = A'
    · subst hAA
      have : ∃ j ∈ A, c j ≠ c' j := by
        by_contra hne
        exact h ⟨rfl, fun j hj => by_contra fun hcj => hne ⟨j, hj, hcj⟩⟩
      obtain ⟨j, hj, hcj⟩ := this
      exact P.E2_zero (hu' j hj) (Or.inr (Ne.symm hcj))
    · by_cases hsub : A ⊆ A'
      · have : ¬ A' ⊆ A := fun h' => hAA (Subset.antisymm hsub h')
        obtain ⟨j, hjA', hjA⟩ := not_subset.1 this
        rw [← map_eq_zero (f := cj), conj_E2]
        have := P.E2_zero (c := c') (c' := c) (hv' j hjA') (Or.inl (hu.indepOf hjA))
        rw [← this]
        congr 1
        funext ω₀ ω₁
        simp [mul_comm]
      · obtain ⟨j, hjA, hjA'⟩ := not_subset.1 hsub
        exact P.E2_zero (hu' j hjA) (Or.inl (hv.indepOf hjA'))

/-- `E2_pure` for ANOVA components. -/
theorem E2_anova (A A' : Finset ι) (f g : (∀ i, Ω i) → ℂ) (c c' : ι → Bool) :
    P.E2 (fun ω₀ ω₁ => P.anova A f (sel c ω₀ ω₁) * cj (P.anova A' g (sel c' ω₀ ω₁))) =
      if A = A' ∧ ∀ j ∈ A, c j = c' j then P.ip (P.anova A f) (P.anova A' g) else 0 :=
  P.E2_pure (P.depOn_anova A f) (fun _ hj => P.intOut_anova hj f) (P.depOn_anova A' g)
    (fun _ hj => P.intOut_anova hj g) c c'

end PW

end CriticalCounting.Walks.Prop31.Anova
