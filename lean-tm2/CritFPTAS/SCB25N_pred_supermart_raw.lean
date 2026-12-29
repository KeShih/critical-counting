import CritFPTAS.SCB25Defs

/-!
# SC-B25 node `pred_supermart_raw` (`proof/combination.md:82`; ported from `ProbePRED.lean` sha256 `a905e2b6…`)
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCB25

open Finset Real
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_congr)
open CritFPTAS.SCProb (pathSum pathSum_nil pathSum_sub pathSum_const_mul azumaW)

private theorem slotUniform_of_swap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {d : ℕ}
    (q : α → ℝ) (slot : α → Fin d) (side : α → β)
    (e : Fin d → Fin d → α ≃ α) (hq : ∀ x x' a, q (e x x' a) = q a)
    (hside : ∀ x x' a, side (e x x' a) = side a)
    (hslot : ∀ x x' a, slot (e x x' a) = Equiv.swap x x' (slot a)) :
    SlotUniform q slot side := by
  intro r x
  set S : Fin d → ℝ := fun x => ∑ a, (if side a = r ∧ slot a = x then q a else 0) with hS
  have hsym : ∀ x', S x' = S x := by
    intro x'
    simp only [hS]
    refine Fintype.sum_equiv (e x' x) _ _ fun a => ?_
    rw [hq, hside, hslot]
    have hiff : (Equiv.swap x' x (slot a) = x) ↔ (slot a = x') := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [hiff]
  have htot : ∑ x', S x' = ∑ a, if side a = r then q a else 0 := by
    simp only [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : side a = r <;> simp [h]
  rw [← htot, Finset.sum_congr rfl (fun x' _ => hsym x'), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem raw_uniform (d : ℕ) : SlotUniform (rawLaw d) rawSlot (fun _ : Letter d => ()) :=
  slotUniform_of_swap _ _ _
    (fun x x' => (Equiv.mulLeft (Equiv.swap x x')).prodCongr (Equiv.refl _))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x x' ℓ => by simp [rawSlot, Equiv.Perm.mul_apply])

private theorem rawLaw_kernel (d : ℕ) (hd : 1 ≤ d) :
    IsKernel (fun (_ : List (Letter d)) => rawLaw d) := by
  have hne : 0 < Fintype.card (Letter d) := Fintype.card_pos_iff.mpr ⟨(1, ⟨0, hd⟩)⟩
  refine ⟨fun _ _ => by unfold rawLaw; positivity, fun _ => ?_⟩
  simp only [rawLaw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem step_centred_B {α : Type*} [Fintype α] {d : ℕ} (q : α → ℝ) (slot : α → Fin d)
    (hU : SlotUniform q slot (fun _ => ())) (l : Fin d → ℂ) :
    ∑ a, (q a : ℂ) * linIncB slot l a = 0 := by
  unfold linIncB
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hmul : ∑ a, (q a : ℂ) * (slotMul d (slot a) x * l x) =
      l x * ∑ a, (q a : ℂ) * slotMul d (slot a) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hmul]
  have h0 : ∑ a, (q a : ℂ) * slotMul d (slot a) x = 0 := by
    have h := hU () x
    simp only [true_and, if_true] at h
    have e : ∑ a, (q a : ℂ) * slotMul d (slot a) x =
        ((∑ a, q a : ℝ) : ℂ) -
          (d : ℂ) * ((∑ a, if slot a = x then q a else 0 : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold slotMul
      by_cases h2 : slot a = x <;> simp [h2]; ring
    rw [e, ← h]
    push_cast
    ring
  rw [h0, mul_zero]

private theorem re_centred_B {α : Type*} [Fintype α] {d : ℕ} (q : α → ℝ) (slot : α → Fin d)
    (hU : SlotUniform q slot (fun _ => ())) (live : List α → Prop) [DecidablePred live]
    (l : List α → Fin d → ℂ) (v : List α) :
    ∑ a, q a * ReL slot live l v a = 0 := by
  have hc : ∑ a, (q a : ℂ) * linIncB slot (frozen live l v) a = 0 := by
    by_cases hv : live v
    · simp only [frozen, if_pos hv]
      exact step_centred_B q slot hU (l v)
    · simp [frozen, if_neg hv, linIncB]
  have hre := congrArg Complex.re hc
  rw [Complex.re_sum] at hre
  simpa [ReL, Complex.re_ofReal_mul] using hre

/-- Proof of node `pred_supermart_raw` (`proof/combination.md:82`). -/
theorem pred_supermart_raw_proof {d : ℕ} (hd : 1 ≤ d) (live : List (Letter d) → Prop)
    [DecidablePred live] (l : List (Letter d) → Fin d → ℂ) (p : ℝ) (n : ℕ) :
    ex (fun _ => rawLaw d) n [] (fun v => Real.exp (2 * p * pathSum (ReL rawSlot live l) v -
      2 * p ^ 2 * pathSum (fun v _ => Bj live l v ^ 2) v)) ≤ 1 := by
  have hκ := rawLaw_kernel d hd
  have hU := raw_uniform d
  have h := azumaW hκ (ReL rawSlot live l) (Bj live l) (2 * p) n []
    (fun u _ => by simpa using re_centred_B (rawLaw d) rawSlot hU live l u)
    (fun u _ a => by
      simpa [ReL, Bj] using (Complex.abs_re_le_norm _).trans (linIncB_norm_le rawSlot (frozen live l u) a))
  simp only [pathSum_nil, Real.exp_zero] at h
  refine le_of_eq_of_le (ex_congr n [] fun u _ => ?_) h
  congr 1
  rw [pathSum_sub, pathSum_const_mul]
  have : pathSum (fun v _ => (2 * p) ^ 2 * Bj live l v ^ 2 / 2) ([] ++ u) =
      2 * p ^ 2 * pathSum (fun v _ => Bj live l v ^ 2) ([] ++ u) := by
    rw [← pathSum_const_mul]
    congr 1; funext v a; ring
  rw [this]

end CritFPTAS.SCB25
