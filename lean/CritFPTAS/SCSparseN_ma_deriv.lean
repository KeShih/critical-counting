import CritFPTAS.SCSparseDefsPlan

/-!
# SPARSE-CORE sub-node [MA-DERIV] `ma_deriv`

Proves `MADerivStmt` (`SCSparseDefsPlan.lean:61`, `SCSparseSubNodes.lean:27`; `proof/sparse.md:66`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCSparse

open Finset

section helpers

variable {V : Type} [DecidableEq V]

/-- Multiaffinity is preserved by the finite-difference partial derivative `dPart` (`SCSparseDefsPlan.lean:61`). -/
private lemma ma_deriv_isMultiAffine_dPart (Y' : Finset V) (F : (V → ℂ) → ℂ)
    (hF : IsMultiAffine Y' F) (i : V) : IsMultiAffine Y' (dPart F i) := by
  refine ⟨?_, ?_⟩
  · intro y y' hyy'
    have hupd : ∀ c : ℂ, F (Function.update y i c) = F (Function.update y' i c) := fun c =>
      hF.1 _ _ fun k hk => by
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki, hyy' k hk]
    simp only [dPart, hupd 1, hupd 0]
  · intro k hk y
    by_cases hki : k = i
    · subst hki
      have hconst : ∀ c : ℂ, dPart F k (Function.update y k c) = dPart F k y := fun c => by
        simp only [dPart, Function.update_idem]
      change dPart F k y =
        dPart F k (Function.update y k 0) +
          y k * (dPart F k (Function.update y k 1) - dPart F k (Function.update y k 0))
      rw [hconst 0, hconst 1]
      ring
    · have h1 := hF.2 k hk (Function.update y i 1)
      have h0 := hF.2 k hk (Function.update y i 0)
      rw [Function.update_of_ne hki] at h1 h0
      have hc : ∀ a b : ℂ,
          Function.update (Function.update y i a) k b =
            Function.update (Function.update y k b) i a := fun a b =>
        Function.update_comm (Ne.symm hki) a b y
      simp only [dPart] at h1 h0 ⊢
      rw [hc 1 0, hc 1 1] at h1
      rw [hc 0 0, hc 0 1] at h0
      rw [h1, h0]
      ring

/-- Restricting a multiaffine function by pinning `j ∉ S` to `0` stays multiaffine on `S` (`SCSparseDefsPlan.lean:61`). -/
private lemma ma_deriv_isMultiAffine_pinZero {j : V} {S : Finset V} (hj : j ∉ S)
    {F : (V → ℂ) → ℂ} (hF : IsMultiAffine (insert j S) F) :
    IsMultiAffine S (fun y => F (Function.update y j 0)) := by
  refine ⟨?_, ?_⟩
  · intro y y' hyy'
    exact hF.1 _ _ fun k hk => by
      rcases mem_insert.1 hk with rfl | hkS
      · simp
      · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
        simp [Function.update_of_ne hkj, hyy' k hkS]
  · intro k hkS y
    have hkj : k ≠ j := fun h => hj (h ▸ hkS)
    have hstep := hF.2 k (mem_insert_of_mem hkS) (Function.update y j 0)
    rw [Function.update_of_ne hkj] at hstep
    have hc : ∀ b : ℂ,
        Function.update (Function.update y j 0) k b =
          Function.update (Function.update y k b) j 0 := fun b =>
      Function.update_comm (Ne.symm hkj) 0 b y
    simp only [dPart] at hstep ⊢
    rw [hc 0, hc 1] at hstep
    exact hstep

/-- `dPart F j` for `j ∉ S` depends only on `S` and is multiaffine on `S` (`SCSparseDefsPlan.lean:61`). -/
private lemma ma_deriv_isMultiAffine_dPart_drop {j : V} {S : Finset V} (hj : j ∉ S)
    {F : (V → ℂ) → ℂ} (hF : IsMultiAffine (insert j S) F) :
    IsMultiAffine S (dPart F j) := by
  refine ⟨?_, fun k hkS => (ma_deriv_isMultiAffine_dPart (insert j S) F hF j).2 k (mem_insert_of_mem hkS)⟩
  intro y y' hyy'
  have hupd : ∀ c : ℂ, F (Function.update y j c) = F (Function.update y' j c) := fun c =>
    hF.1 _ _ fun k hk => by
      rcases mem_insert.1 hk with rfl | hkS
      · simp
      · have hkj : k ≠ j := fun h => hj (h ▸ hkS)
        simp [Function.update_of_ne hkj, hyy' k hkS]
  simp only [dPart, hupd 1, hupd 0]

/-- Directional derivative of a multiaffine function along a real-parametrized line (`SCSparseDefsPlan.lean:61`). -/
private lemma ma_deriv_hasDerivAt_line (Y' : Finset V) (F : (V → ℂ) → ℂ)
    (hF : IsMultiAffine Y' F) (a h : V → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v))
      (∑ i ∈ Y', dPart F i (fun v => a v + (θ : ℂ) * h v) * h i) θ := by
  induction Y' using Finset.induction_on generalizing F with
  | empty =>
    have hconst : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) = fun _ => F a := by
      funext t
      exact hF.1 _ _ fun _ hi => absurd hi (notMem_empty _)
    rw [hconst, sum_empty]
    exact hasDerivAt_const θ (F a)
  | @insert j S hj ih =>
    let G₀ : (V → ℂ) → ℂ := fun y => F (Function.update y j 0)
    let G₁ : (V → ℂ) → ℂ := dPart F j
    have hG₀ : IsMultiAffine S G₀ := ma_deriv_isMultiAffine_pinZero hj hF
    have hG₁ : IsMultiAffine S G₁ := ma_deriv_isMultiAffine_dPart_drop hj hF
    have hsplit : ∀ y : V → ℂ, F y = G₀ y + y j * G₁ y := hF.2 j (mem_insert_self j S)
    have hd_off : ∀ k ∈ S, ∀ y : V → ℂ, dPart F k y = dPart G₀ k y + y j * dPart G₁ k y := by
      intro k hkS y
      have hjk : j ≠ k := fun h => hj (h ▸ hkS)
      simp only [dPart]
      rw [hsplit (Function.update y k 1), hsplit (Function.update y k 0),
        Function.update_of_ne hjk, Function.update_of_ne hjk]
      ring
    have hz : HasDerivAt (fun t : ℝ => a j + (t : ℂ) * h j) (h j) θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const (h j)).const_add (a j)
    have hcomb := (ih G₀ hG₀).add (hz.mul (ih G₁ hG₁))
    have hfun : (fun t : ℝ => F (fun v => a v + (t : ℂ) * h v)) =
        fun t : ℝ => G₀ (fun v => a v + (t : ℂ) * h v) +
          (a j + (t : ℂ) * h j) * G₁ (fun v => a v + (t : ℂ) * h v) :=
      funext fun t => hsplit (fun v => a v + (t : ℂ) * h v)
    rw [hfun]
    refine hcomb.congr_deriv ?_
    rw [sum_insert hj]
    set zθ : V → ℂ := fun v => a v + (θ : ℂ) * h v
    have hsum_eq :
        ∑ k ∈ S, dPart F k zθ * h k =
          (∑ k ∈ S, dPart G₀ k zθ * h k) + zθ j * ∑ k ∈ S, dPart G₁ k zθ * h k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hkS => ?_
      rw [hd_off k hkS zθ]
      ring
    rw [hsum_eq]
    change (∑ k ∈ S, dPart G₀ k zθ * h k) +
        (h j * G₁ zθ + zθ j * ∑ k ∈ S, dPart G₁ k zθ * h k) =
      G₁ zθ * h j + ((∑ k ∈ S, dPart G₀ k zθ * h k) + zθ j * ∑ k ∈ S, dPart G₁ k zθ * h k)
    ring

end helpers

/-- **[MA-DERIV]** (`SCSparseDefsPlan.lean:61`, `SCSparseSubNodes.lean:27`). -/
theorem ma_deriv_proof : MADerivStmt := by
  intro V _ Y' F hF
  exact ⟨fun i _ => ma_deriv_isMultiAffine_dPart Y' F hF i, ma_deriv_hasDerivAt_line Y' F hF⟩

namespace N

/-- **[MA-DERIV]** `N.ma_deriv` (`SCSparseDefsPlan.lean:61`, `PlanSigs.lean:60`). -/
theorem ma_deriv : MADerivStmt :=
  ma_deriv_proof

end N

end SCSparse
end CritFPTAS
