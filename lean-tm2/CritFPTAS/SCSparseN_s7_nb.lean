import CritFPTAS.SCSparseDefsNodes
import Mathlib.Analysis.MeanInequalities

/-!
# SPARSE-CORE node [S7] `s7_nb`

Frozen statement: `S7Stmt d` (`SCSparseDefs.lean:432`), template `SCSparseNodes.lean:49`.
Source: `proof/sparse.md:78-82` and G4 L4 (`reports/simplify/spincore/G4-sparse-arms-forest-obs-chain.md:200-211`).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCArms CritFPTAS.IntersectionBound

/-! ## Section 1: L^q operator norm bounds on nonnegative matrices -/

section opbound

variable {V : Type*} [Fintype V]

/-- Pointwise `L^q → L^q` bound for a nonnegative kernel `K`. -/
private def OpBound (q : ℝ) (K : V → V → ℝ) (B : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
    ∑ x, (∑ y, K x y * f y) ^ q ≤ B ^ q * ∑ y, f y ^ q

private lemma opBound_mono {q B : ℝ} {K₁ K₂ : V → V → ℝ} (hq : 1 < q)
    (hK₁ : ∀ x y, 0 ≤ K₁ x y) (hle : ∀ x y, K₁ x y ≤ K₂ x y) (h₂ : OpBound q K₂ B) :
    OpBound q K₁ B := by
  intro f hf
  refine le_trans (sum_le_sum fun x _ => Real.rpow_le_rpow
    (sum_nonneg fun y _ => mul_nonneg (hK₁ x y) (hf y))
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hle x y) (hf y)) (by linarith)) (h₂ f hf)

private lemma opBound_bound_mono {q B₁ B₂ : ℝ} {K : V → V → ℝ} (hq : 1 < q)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hK : OpBound q K B₁) : OpBound q K B₂ := by
  intro f hf
  refine (hK f hf).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB₁ hB (by linarith)) ?_
  exact sum_nonneg fun y _ => Real.rpow_nonneg (hf y) q

private lemma opBound_comp {q B₁ B₂ : ℝ} {K K₁ K₂ : V → V → ℝ} (hq : 1 < q)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hK : ∀ x z, 0 ≤ K x z)
    (_hK₁ : ∀ x y, 0 ≤ K₁ x y) (hK₂ : ∀ y z, 0 ≤ K₂ y z)
    (hle : ∀ x z, K x z ≤ ∑ y, K₁ x y * K₂ y z)
    (h₁ : OpBound q K₁ B₁) (h₂ : OpBound q K₂ B₂) :
    OpBound q K (B₁ * B₂) := by
  intro f hf
  let g : V → ℝ := fun y => ∑ z, K₂ y z * f z
  have hg : ∀ y, 0 ≤ g y := fun y => sum_nonneg fun z _ => mul_nonneg (hK₂ y z) (hf z)
  have hstep : ∀ x, ∑ z, K x z * f z ≤ ∑ y, K₁ x y * g y := by
    intro x
    calc ∑ z, K x z * f z
        ≤ ∑ z, (∑ y, K₁ x y * K₂ y z) * f z :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hle x z) (hf z)
      _ = ∑ z, ∑ y, K₁ x y * (K₂ y z * f z) := by
          refine sum_congr rfl fun z _ => ?_
          rw [sum_mul]; refine sum_congr rfl fun y _ => by ring
      _ = ∑ y, ∑ z, K₁ x y * (K₂ y z * f z) := sum_comm
      _ = ∑ y, K₁ x y * g y := sum_congr rfl fun y _ => (mul_sum ..).symm
  calc ∑ x, (∑ z, K x z * f z) ^ q
      ≤ ∑ x, (∑ y, K₁ x y * g y) ^ q :=
        sum_le_sum fun x _ => Real.rpow_le_rpow
          (sum_nonneg fun z _ => mul_nonneg (hK x z) (hf z)) (hstep x) (by linarith)
    _ ≤ B₁ ^ q * ∑ y, g y ^ q := h₁ g hg
    _ ≤ B₁ ^ q * (B₂ ^ q * ∑ z, f z ^ q) :=
        mul_le_mul_of_nonneg_left (h₂ f hf) (Real.rpow_nonneg hB₁ q)
    _ = (B₁ * B₂) ^ q * ∑ z, f z ^ q := by rw [← mul_assoc, Real.mul_rpow hB₁ hB₂]

private lemma opBound_zero {q : ℝ} (hq : 1 < q) : OpBound (V := V) q (fun _ _ => 0) 0 := by
  intro f _
  simp [Real.zero_rpow (by linarith : q ≠ 0)]

private lemma opBound_add {q B₁ B₂ : ℝ} {K₁ K₂ : V → V → ℝ} (hq : 1 < q)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hK₁ : ∀ x y, 0 ≤ K₁ x y) (hK₂ : ∀ x y, 0 ≤ K₂ x y)
    (h₁ : OpBound q K₁ B₁) (h₂ : OpBound q K₂ B₂) :
    OpBound q (fun x y => K₁ x y + K₂ x y) (B₁ + B₂) := by
  intro f hf
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  have h1q0 : 0 ≤ 1 / q := by positivity
  let g₁ : V → ℝ := fun x => ∑ y, K₁ x y * f y
  let g₂ : V → ℝ := fun x => ∑ y, K₂ x y * f y
  have hg₁ : ∀ x, 0 ≤ g₁ x := fun x => sum_nonneg fun y _ => mul_nonneg (hK₁ x y) (hf y)
  have hg₂ : ∀ x, 0 ≤ g₂ x := fun x => sum_nonneg fun y _ => mul_nonneg (hK₂ x y) (hf y)
  have hSf : 0 ≤ ∑ y, f y ^ q := sum_nonneg fun y _ => Real.rpow_nonneg (hf y) q
  have hSg₁ : 0 ≤ ∑ x, g₁ x ^ q := sum_nonneg fun x _ => Real.rpow_nonneg (hg₁ x) q
  have hSg₂ : 0 ≤ ∑ x, g₂ x ^ q := sum_nonneg fun x _ => Real.rpow_nonneg (hg₂ x) q
  have hS12 : 0 ≤ ∑ x, (g₁ x + g₂ x) ^ q :=
    sum_nonneg fun x _ => Real.rpow_nonneg (add_nonneg (hg₁ x) (hg₂ x)) q
  have hnorm₁ : (∑ x, g₁ x ^ q) ^ (1 / q) ≤ B₁ * (∑ y, f y ^ q) ^ (1 / q) := by
    calc (∑ x, g₁ x ^ q) ^ (1 / q)
        ≤ (B₁ ^ q * ∑ y, f y ^ q) ^ (1 / q) := Real.rpow_le_rpow hSg₁ (h₁ f hf) h1q0
      _ = (B₁ ^ q) ^ (1 / q) * (∑ y, f y ^ q) ^ (1 / q) :=
          Real.mul_rpow (Real.rpow_nonneg hB₁ q) hSf
      _ = B₁ * (∑ y, f y ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hB₁, mul_one_div_cancel hqne, Real.rpow_one]
  have hnorm₂ : (∑ x, g₂ x ^ q) ^ (1 / q) ≤ B₂ * (∑ y, f y ^ q) ^ (1 / q) := by
    calc (∑ x, g₂ x ^ q) ^ (1 / q)
        ≤ (B₂ ^ q * ∑ y, f y ^ q) ^ (1 / q) := Real.rpow_le_rpow hSg₂ (h₂ f hf) h1q0
      _ = (B₂ ^ q) ^ (1 / q) * (∑ y, f y ^ q) ^ (1 / q) :=
          Real.mul_rpow (Real.rpow_nonneg hB₂ q) hSf
      _ = B₂ * (∑ y, f y ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul hB₂, mul_one_div_cancel hqne, Real.rpow_one]
  have hmink : (∑ x, (g₁ x + g₂ x) ^ q) ^ (1 / q) ≤ (B₁ + B₂) * (∑ y, f y ^ q) ^ (1 / q) := by
    calc (∑ x, (g₁ x + g₂ x) ^ q) ^ (1 / q)
        ≤ (∑ x, g₁ x ^ q) ^ (1 / q) + (∑ x, g₂ x ^ q) ^ (1 / q) :=
          Real.Lp_add_le_of_nonneg (s := univ) (by linarith) (fun x _ => hg₁ x) (fun x _ => hg₂ x)
      _ ≤ B₁ * (∑ y, f y ^ q) ^ (1 / q) + B₂ * (∑ y, f y ^ q) ^ (1 / q) :=
          add_le_add hnorm₁ hnorm₂
      _ = (B₁ + B₂) * (∑ y, f y ^ q) ^ (1 / q) := by ring
  have heq : ∀ x, ∑ y, (K₁ x y + K₂ x y) * f y = g₁ x + g₂ x := fun x => by
    simp only [add_mul, sum_add_distrib, g₁, g₂]
  simp_rw [heq]
  calc ∑ x, (g₁ x + g₂ x) ^ q
      = ((∑ x, (g₁ x + g₂ x) ^ q) ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul hS12, one_div_mul_cancel hqne, Real.rpow_one]
    _ ≤ ((B₁ + B₂) * (∑ y, f y ^ q) ^ (1 / q)) ^ q :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS12 _) hmink hq0.le
    _ = (B₁ + B₂) ^ q * ((∑ y, f y ^ q) ^ (1 / q)) ^ q :=
        Real.mul_rpow (add_nonneg hB₁ hB₂) (Real.rpow_nonneg hSf _)
    _ = (B₁ + B₂) ^ q * ∑ y, f y ^ q := by
        rw [← Real.rpow_mul hSf, one_div_mul_cancel hqne, Real.rpow_one]

private lemma opBound_sum {ι : Type*} [DecidableEq ι] {q : ℝ} (hq : 1 < q)
    (S : Finset ι) (K : ι → V → V → ℝ) (B : ι → ℝ)
    (hB : ∀ i ∈ S, 0 ≤ B i) (hK : ∀ i ∈ S, ∀ x y, 0 ≤ K i x y)
    (hOp : ∀ i ∈ S, OpBound q (K i) (B i)) :
    OpBound q (fun x y => ∑ i ∈ S, K i x y) (∑ i ∈ S, B i) := by
  induction S using Finset.induction_on with
  | empty => simpa using opBound_zero (V := V) hq
  | @insert a S ha ih =>
    have hBa : 0 ≤ B a := hB a (mem_insert_self a S)
    have hBS : 0 ≤ ∑ i ∈ S, B i := sum_nonneg fun i hi => hB i (mem_insert_of_mem hi)
    have hKa : ∀ x y, 0 ≤ K a x y := hK a (mem_insert_self a S)
    have hKS : ∀ x y, 0 ≤ ∑ i ∈ S, K i x y := fun x y =>
      sum_nonneg fun i hi => hK i (mem_insert_of_mem hi) x y
    have hOpS := ih (fun i hi => hB i (mem_insert_of_mem hi))
      (fun i hi => hK i (mem_insert_of_mem hi)) (fun i hi => hOp i (mem_insert_of_mem hi))
    have hsum := opBound_add hq hBa hBS hKa hKS (hOp a (mem_insert_self a S)) hOpS
    simpa [sum_insert ha] using hsum

/-- Schur's test in `L^q` (`q > 1`) via weighted Hölder (`G4 L4`). -/
private lemma opBound_schur {q R C : ℝ} {K : V → V → ℝ} (hq : 1 < q)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y ≤ R) (hcol : ∀ y, ∑ x, K x y ≤ C) :
    OpBound q K (R ^ (1 - q⁻¹) * C ^ q⁻¹) := by
  intro f hf
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  have hqm1 : 0 ≤ q - 1 := by linarith
  have hpow : (R ^ (1 - q⁻¹) * C ^ q⁻¹) ^ q = R ^ (q - 1) * C := by
    rw [Real.mul_rpow (Real.rpow_nonneg hR _) (Real.rpow_nonneg hC _),
      ← Real.rpow_mul hR, ← Real.rpow_mul hC]
    have h1 : (1 - q⁻¹) * q = q - 1 := by field_simp
    have h2 : q⁻¹ * q = 1 := inv_mul_cancel₀ hqne
    rw [h1, h2, Real.rpow_one]
  rw [hpow]
  have hpt : ∀ x, (∑ y, K x y * f y) ^ q ≤ R ^ (q - 1) * ∑ y, K x y * f y ^ q := by
    intro x
    have hsumK : 0 ≤ ∑ y, K x y := sum_nonneg fun y _ => hK x y
    have hsumKf : 0 ≤ ∑ y, K x y * f y ^ q :=
      sum_nonneg fun y _ => mul_nonneg (hK x y) (Real.rpow_nonneg (hf y) q)
    have h1 := Real.inner_le_weight_mul_Lp_of_nonneg univ (by linarith : 1 ≤ q) (K x) f (hK x) hf
    have h2 : (∑ y, K x y * f y) ^ q ≤
        ((∑ y, K x y) ^ (1 - q⁻¹) * (∑ y, K x y * f y ^ q) ^ q⁻¹) ^ q :=
      Real.rpow_le_rpow (sum_nonneg fun y _ => mul_nonneg (hK x y) (hf y)) h1 hq0.le
    have h3 : ((∑ y, K x y) ^ (1 - q⁻¹) * (∑ y, K x y * f y ^ q) ^ q⁻¹) ^ q =
        (∑ y, K x y) ^ (q - 1) * (∑ y, K x y * f y ^ q) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hsumK _) (Real.rpow_nonneg hsumKf _),
        ← Real.rpow_mul hsumK, ← Real.rpow_mul hsumKf]
      have h1' : (1 - q⁻¹) * q = q - 1 := by field_simp
      have h2' : q⁻¹ * q = 1 := inv_mul_cancel₀ hqne
      rw [h1', h2', Real.rpow_one]
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsumK (hrow x) hqm1) hsumKf)
  calc ∑ x, (∑ y, K x y * f y) ^ q
      ≤ ∑ x, R ^ (q - 1) * ∑ y, K x y * f y ^ q := sum_le_sum fun x _ => hpt x
    _ = R ^ (q - 1) * ∑ x, ∑ y, K x y * f y ^ q := (mul_sum ..).symm
    _ = R ^ (q - 1) * ∑ y, (∑ x, K x y) * f y ^ q := by
        congr 1; rw [sum_comm]; exact sum_congr rfl fun y _ => (sum_mul ..).symm
    _ ≤ R ^ (q - 1) * ∑ y, C * f y ^ q :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hcol y) (Real.rpow_nonneg (hf y) q)) (Real.rpow_nonneg hR _)
    _ = R ^ (q - 1) * C * ∑ y, f y ^ q := by rw [← mul_sum, mul_assoc]

private lemma opBound_schur_symm {q C : ℝ} {K : V → V → ℝ} (hq : 1 < q)
    (hC : 0 ≤ C) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y ≤ C) (hcol : ∀ y, ∑ x, K x y ≤ C) :
    OpBound q K C := by
  have h := opBound_schur hq hC hC hK hrow hcol
  have heq : C ^ (1 - q⁻¹) * C ^ q⁻¹ = C := by
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · have hq0 : 0 < q := by linarith
      have h1 : 1 - q⁻¹ ≠ 0 := sub_ne_zero.2 (ne_of_gt (inv_lt_one_of_one_lt₀ hq))
      rw [Real.zero_rpow h1, zero_mul]
    · rw [← Real.rpow_add hCpos, sub_add_cancel, Real.rpow_one]
  rwa [heq] at h

end opbound

/-! ## Section 2: Nonbacktracking walks and `nbP` -/

section nbw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma isNBW_iff : ∀ {w : List V}, IsNBW G w ↔
    w ≠ [] ∧ (∀ i (hi : i + 1 < w.length), G.Adj w[i] w[i + 1]) ∧
      (∀ i (hi : i + 2 < w.length), w[i] ≠ w[i + 2])
  | [] => by simp [IsNBW]
  | [a] => by simp [IsNBW]
  | [a, b] => by
      constructor
      · intro hab
        refine ⟨by simp, ?_, fun i hi => by simp at hi⟩
        intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa [IsNBW] using hab
      · rintro ⟨-, hadj, -⟩
        simpa [IsNBW] using hadj 0 (by simp)
  | a :: b :: c :: l => by
      constructor
      · intro ⟨hab, hac, htl⟩
        obtain ⟨-, hadj, hne⟩ := isNBW_iff.1 htl
        refine ⟨by simp, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simpa using hab
          | succ k => exact hadj k (by simp at hi ⊢; omega)
        · intro i hi
          cases i with
          | zero => simpa using hac
          | succ k => exact hne k (by simp at hi ⊢; omega)
      · rintro ⟨-, hadj, hne⟩
        refine ⟨by simpa using hadj 0 (by simp), by simpa using hne 0 (by simp), ?_⟩
        refine isNBW_iff.2 ⟨by simp, ?_, ?_⟩
        · intro i hi; exact hadj (i + 1) (by simp at hi ⊢; omega)
        · intro i hi; exact hne (i + 1) (by simp at hi ⊢; omega)

private lemma mem_nbw_iff {l : ℕ} {w : List V} :
    w ∈ SCGen.nbw G l ↔ w.length = l + 1 ∧ IsNBW G w := by
  classical
  unfold SCGen.nbw
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hnb⟩
    exact ⟨List.length_ofFn, hnb⟩
  · rintro ⟨hl, hnb⟩
    refine ⟨⟨fun i : Fin (l + 1) => w[i.1]'(by omega), ?_⟩, hnb⟩
    refine List.ext_getElem (by simp [hl]) fun i hi _ => by rw [List.getElem_ofFn]

private lemma isNBW_take {w : List V} (h : IsNBW G w) {k : ℕ} (hk : k < w.length) :
    IsNBW G (w.take (k + 1)) := by
  obtain ⟨-, hadj, hne⟩ := isNBW_iff.1 h
  refine isNBW_iff.2 ⟨?_, ?_, ?_⟩
  · intro h0; have hlen : (w.take (k + 1)).length = 0 := by rw [h0]; rfl
    rw [List.length_take] at hlen; omega
  · intro i hi
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take]
    exact hadj i (by omega)
  · intro i hi
    simp only [List.length_take] at hi
    rw [List.getElem_take, List.getElem_take]
    exact hne i (by omega)

private lemma isNBW_drop {w : List V} (h : IsNBW G w) {k : ℕ} (hk : k < w.length) :
    IsNBW G (w.drop k) := by
  obtain ⟨-, hadj, hne⟩ := isNBW_iff.1 h
  refine isNBW_iff.2 ⟨?_, ?_, ?_⟩
  · intro h0; have := congrArg List.length h0; rw [List.length_drop] at this; simp at this; omega
  · intro i hi
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    have h1 := hadj (k + i) (by omega)
    simpa only [show k + i + 1 = k + (i + 1) by omega] using h1
  · intro i hi
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    have h1 := hne (k + i) (by omega)
    simpa only [show k + i + 2 = k + (i + 2) by omega] using h1

private lemma isNBW_reverse {w : List V} (h : IsNBW G w) : IsNBW G w.reverse := by
  obtain ⟨hne0, hadj, hne⟩ := isNBW_iff.1 h
  refine isNBW_iff.2 ⟨by simpa using hne0, ?_, ?_⟩
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have h1 := (hadj (w.length - 1 - (i + 1)) (by omega)).symm
    simpa only [show w.length - 1 - (i + 1) + 1 = w.length - 1 - i by omega] using h1
  · intro i hi
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have h1 := (hne (w.length - 1 - (i + 2)) (by omega)).symm
    simpa only [show w.length - 1 - (i + 2) + 2 = w.length - 1 - i by omega] using h1

private lemma head?_eq_some_getElem {w : List V} (h : 0 < w.length) {x : V} :
    w.head? = some x ↔ w[0] = x := by
  cases w with
  | nil => simp at h
  | cons a l => simp

private lemma getLast?_eq_some_getElem {w : List V} (h : 0 < w.length) {y : V} :
    w.getLast? = some y ↔ w[w.length - 1] = y := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos h
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]

private lemma nbP_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) :
    0 ≤ nbP G d l x y := by
  unfold nbP; positivity

private lemma nbP_symm (G : SimpleGraph V) [DecidableRel G.Adj] (d l : ℕ) (x y : V) :
    nbP G d l x y = nbP G d l y x := by
  classical
  unfold nbP
  congr 1
  norm_cast
  refine Finset.card_nbij List.reverse ?_ ?_ ?_
  · intro w hw
    simp only [mem_coe, mem_filter, mem_nbw_iff] at hw ⊢
    exact ⟨⟨by rw [List.length_reverse]; exact hw.1.1, isNBW_reverse hw.1.2⟩,
      by rw [List.head?_reverse]; exact hw.2.2, by rw [List.getLast?_reverse]; exact hw.2.1⟩
  · intro w₁ _ w₂ _ h; exact List.reverse_injective h
  · intro w hw
    simp only [mem_coe, mem_filter, mem_nbw_iff] at hw
    refine ⟨w.reverse, ?_, List.reverse_reverse w⟩
    simp only [mem_coe, mem_filter, mem_nbw_iff]
    exact ⟨⟨by rw [List.length_reverse]; exact hw.1.1, isNBW_reverse hw.1.2⟩,
      by rw [List.head?_reverse]; exact hw.2.2, by rw [List.getLast?_reverse]; exact hw.2.1⟩

private lemma nbP_submul (G : SimpleGraph V) [DecidableRel G.Adj] (d a b : ℕ) (x z : V) :
    nbP G d (a + b) x z ≤ ∑ y, nbP G d a x y * nbP G d b y z := by
  classical
  unfold nbP
  have hpow : ((d : ℝ)⁻¹) ^ (a + b) = ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ b := pow_add _ a b
  rw [hpow]
  have hrhs : ∑ y, (((d : ℝ)⁻¹) ^ a *
        (((SCGen.nbw G a).filter (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ)) *
      (((d : ℝ)⁻¹) ^ b *
        (((SCGen.nbw G b).filter (fun c => c.head? = some y ∧ c.getLast? = some z)).card : ℝ)) =
      ((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ b *
        ∑ y, ((((SCGen.nbw G a).filter (fun c => c.head? = some x ∧ c.getLast? = some y)).card *
          ((SCGen.nbw G b).filter (fun c => c.head? = some y ∧ c.getLast? = some z)).card : ℕ) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    push_cast; ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  norm_cast
  let S := (SCGen.nbw G (a + b)).filter (fun c => c.head? = some x ∧ c.getLast? = some z)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : List V => c.getD a x) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_le_sum fun y _ => ?_
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun c => (c.take (a + 1), c.drop a)) ?_ ?_
  · intro c hc
    simp only [mem_coe, mem_filter, mem_nbw_iff] at hc
    obtain ⟨⟨⟨hlen, hnb⟩, hhd, hlt⟩, hmid⟩ := hc
    have ha_lt : a < c.length := by omega
    have hc_a : c[a] = y := by simpa [List.getD_eq_getElem?_getD, ha_lt] using hmid
    have hl1 : (c.take (a + 1)).length = a + 1 := by rw [List.length_take]; omega
    have hl2 : (c.drop a).length = b + 1 := by rw [List.length_drop]; omega
    simp only [mem_coe, mem_product, mem_filter, mem_nbw_iff]
    refine ⟨⟨⟨hl1, isNBW_take hnb ha_lt⟩, ?_, ?_⟩,
      ⟨⟨hl2, isNBW_drop hnb ha_lt⟩, ?_, ?_⟩⟩
    · rw [head?_eq_some_getElem (by omega)]
      rw [head?_eq_some_getElem (by omega)] at hhd
      simpa using hhd
    · rw [getLast?_eq_some_getElem (by omega)]
      simp only [hl1, Nat.add_sub_cancel, List.getElem_take]
      exact hc_a
    · rw [head?_eq_some_getElem (by omega)]
      simp [hc_a]
    · rw [getLast?_eq_some_getElem (by omega)]
      rw [getLast?_eq_some_getElem (by omega)] at hlt
      simp only [hl2, Nat.add_sub_cancel, List.getElem_drop]
      simpa only [show a + b = c.length - 1 by omega] using hlt
  · intro c₁ _ c₂ _ h
    simp only [Prod.mk.injEq] at h
    have ht : c₁.take a = c₂.take a := by
      have := congrArg (List.take a) h.1
      simpa [List.take_take, min_eq_left (Nat.le_succ a)] using this
    rw [← List.take_append_drop a c₁, ← List.take_append_drop a c₂, ht, h.2]

private lemma nbP_zero_le (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x y : V) :
    nbP G d 0 x y ≤ if x = y then 1 else 0 := by
  classical
  unfold nbP
  simp only [pow_zero, one_mul]
  let S := (SCGen.nbw G 0).filter (fun c => c.head? = some x ∧ c.getLast? = some y)
  by_cases hxy : x = y
  · rw [if_pos hxy]
    have hsub : S ⊆ {[x]} := by
      intro c hc
      simp only [S, mem_filter, mem_nbw_iff] at hc
      match c, hc.1.1, hc.2.1 with
      | [a], _, ha => simp at ha; subst ha; simp
    exact_mod_cast (card_le_card hsub).trans (by simp)
  · rw [if_neg hxy]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      simp only [S, mem_filter, mem_nbw_iff] at hc
      match c, hc.1.1, hc.2.1, hc.2.2 with
      | [a], _, ha, hb => simp at ha hb; exact hxy (ha.symm.trans hb)
    simp [S, hempty]

private lemma nbP_zero_opBound {q : ℝ} (hq : 1 < q) (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : OpBound q (nbP G d 0) 1 := by
  refine opBound_mono hq (nbP_nonneg G d 0) (nbP_zero_le G d) ?_
  refine opBound_schur_symm hq zero_le_one (fun x y => by split_ifs <;> norm_num) ?_ ?_
  · intro x; simp
  · intro y; simp

private lemma nbP_row_sum_le {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (l : ℕ) (x : V) : ∑ y, nbP G d l x y ≤ 2 := by
  classical
  cases l with
  | zero =>
    calc ∑ y, nbP G d 0 x y
        ≤ ∑ y, (if x = y then (1 : ℝ) else 0) := sum_le_sum fun y _ => nbP_zero_le G d x y
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  | succ m =>
    unfold nbP
    rw [← mul_sum]
    have hsum_card : ∑ y, (((SCGen.nbw G (m + 1)).filter
        (fun c => c.head? = some x ∧ c.getLast? = some y)).card : ℝ) =
        (((SCGen.nbw G (m + 1)).filter (fun c => c.head? = some x)).card : ℝ) := by
      norm_cast
      symm
      rw [Finset.card_eq_sum_card_fiberwise (f := fun c : List V => c.getD (m + 1) x) (t := univ)
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun y _ => congrArg Finset.card ?_
      ext c
      simp only [mem_filter, mem_nbw_iff]
      constructor
      · rintro ⟨⟨⟨hl, hnb⟩, hhd⟩, hgd⟩
        refine ⟨⟨hl, hnb⟩, hhd, ?_⟩
        rw [getLast?_eq_some_getElem (by omega)]
        have hlt : m + 1 < c.length := by omega
        have h1 : c[m + 1]'hlt = y := by simpa [List.getD_eq_getElem?_getD, hlt] using hgd
        simpa only [show m + 1 = c.length - 1 by omega] using h1
      · rintro ⟨⟨hl, hnb⟩, hhd, hlt⟩
        refine ⟨⟨⟨hl, hnb⟩, hhd⟩, ?_⟩
        rw [getLast?_eq_some_getElem (by omega)] at hlt
        have hlt' : m + 1 < c.length := by omega
        have h1 : c[m + 1]'hlt' = y := by simpa only [show c.length - 1 = m + 1 by omega] using hlt
        simpa [List.getD_eq_getElem?_getD, hlt'] using h1
    rw [hsum_card]
    let S := (SCGen.nbw G (m + 1)).filter (fun c => c.head? = some x)
    have hmaps : ∀ c ∈ S, c.getD 1 x ∈ G.neighborFinset x := by
      intro c hc
      simp only [S, mem_filter, mem_nbw_iff] at hc
      obtain ⟨⟨hl, hnb⟩, hhd⟩ := hc
      have h1 : 1 < c.length := by omega
      have h0 : c[0]'(by omega) = x := (head?_eq_some_getElem (by omega)).1 hhd
      have hadj := (isNBW_iff.1 hnb).2.1 0 h1
      rw [h0] at hadj
      rw [SimpleGraph.mem_neighborFinset]
      simpa [List.getD_eq_getElem?_getD, h1] using hadj
    have hcard_le : (S.card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ m := by
      have hf := Finset.card_eq_sum_card_fiberwise (f := fun c : List V => c.getD 1 x) hmaps
      rw [hf, Nat.cast_sum]
      calc ∑ u ∈ G.neighborFinset x, ((S.filter (fun c => c.getD 1 x = u)).card : ℝ)
          ≤ ∑ _u ∈ G.neighborFinset x, (d : ℝ) ^ m := by
            refine sum_le_sum fun u _ => ?_
            refine IntersectionBound.card_nbw_le hdeg m x u _ fun Q hQ => ?_
            simp only [S, mem_filter, mem_nbw_iff] at hQ
            obtain ⟨⟨⟨hl, hnb⟩, hhd⟩, hu⟩ := hQ
            refine ⟨hnb, hl, ?_⟩
            rcases Q with _ | ⟨a, _ | ⟨b, r⟩⟩
            · simp at hl
            · simp at hl
            · simp only [List.head?_cons, Option.some.injEq] at hhd
              simp only [List.getD_cons_succ, List.getD_cons_zero] at hu
              subst hhd; subst hu; rfl
        _ = ((G.neighborFinset x).card : ℝ) * (d : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact_mod_cast hdeg x
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    calc ((d : ℝ)⁻¹) ^ (m + 1) * (S.card : ℝ)
        ≤ ((d : ℝ)⁻¹) ^ (m + 1) * (((d : ℝ) + 1) * (d : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = ((d : ℝ) + 1) * (d : ℝ)⁻¹ * (((d : ℝ)⁻¹) ^ m * (d : ℝ) ^ m) := by rw [pow_succ]; ring
      _ = ((d : ℝ) + 1) * (d : ℝ)⁻¹ := by
          rw [← mul_pow, inv_mul_cancel₀ hdpos.ne', one_pow, mul_one]
      _ ≤ 2 := by
          rw [add_mul, mul_inv_cancel₀ hdpos.ne', one_mul]
          have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
          linarith

private lemma nbP_opBound_le_two {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) : OpBound q (nbP G d l) 2 := by
  refine opBound_schur_symm hq (by norm_num) (nbP_nonneg G d l)
    (nbP_row_sum_le hd hdeg l) fun y => ?_
  simp_rw [nbP_symm G d l _ y]
  exact nbP_row_sum_le hd hdeg l y

end nbw

/-! ## Section 3: Forest operators, descendant bounds and forest NBWs -/

section forest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `h`-fold parent iteration in the BFS forest (`parentIter par 0 x = some x`). -/
private def parentIter (par : V → Option V) : ℕ → V → Option V
  | 0, x => some x
  | h + 1, x => (par x).bind (parentIter par h)

private lemma parentIter_add (par : V → Option V) (a b : ℕ) (x : V) :
    parentIter par (a + b) x = (parentIter par a x).bind (parentIter par b) := by
  induction a generalizing x with
  | zero => simp [parentIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [parentIter, Option.bind_assoc]
    congr 1; funext y; exact ih y

private lemma parentIter_succ_right (par : V → Option V) (h : ℕ) (x : V) :
    parentIter par (h + 1) x = (parentIter par h x).bind par := by
  rw [parentIter_add]
  congr 1; funext y
  simp only [parentIter]
  cases par y <;> rfl

private lemma par_some {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) {x y : V} (h : par x = some y) :
    H.Adj x y ∧ depth H X y + 1 = depth H X x := by
  have hx : Rooted H X x ∧ x ∉ X := by
    by_contra hc
    have h' : x ∈ X ∨ ¬ Rooted H X x := by tauto
    rw [(hpar x).2 h'] at h
    cases h
  obtain ⟨y', hy', hadj, hdep⟩ := (hpar x).1 hx
  obtain rfl := Option.some.inj (h.symm.trans hy')
  exact ⟨hadj, hdep⟩

private lemma parentIter_depth {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (hpar : IsBFSForest H X par) :
    ∀ {h : ℕ} {x z : V}, parentIter par h x = some z → depth H X z + h = depth H X x
  | 0, _, _, h => by simp [parentIter] at h; subst h; omega
  | h + 1, x, z, heq => by
      simp only [parentIter, Option.bind_eq_some_iff] at heq
      obtain ⟨y, hxy, hyz⟩ := heq
      have h1 := (par_some hpar hxy).2
      have h2 := parentIter_depth hpar hyz
      omega

private lemma card_children_of_nonroot {d : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {y p : V} (hyp : par y = some p) :
    (univ.filter (fun x => par x = some y)).card ≤ d := by
  have hsub : univ.filter (fun x => par x = some y) ⊆ (H.neighborFinset y).erase p := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have h1 := par_some hpar hx
    have h2 := par_some hpar hyp
    rw [mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, h1.1.symm⟩
    rintro rfl; omega
  have hp : p ∈ H.neighborFinset y := by
    rw [SimpleGraph.mem_neighborFinset]; exact (par_some hpar hyp).1
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hp, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have := hdeg y
  omega

private lemma card_children_le {d : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (z : V) :
    (univ.filter (fun x => par x = some z)).card ≤ d + 1 := by
  have hsub : univ.filter (fun x => par x = some z) ⊆ H.neighborFinset z := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [SimpleGraph.mem_neighborFinset]
    exact (par_some hpar hx).1.symm
  have h1 := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  exact h1.trans (hdeg z)

private lemma card_parentIter_of_nonroot {d : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) :
    ∀ (h : ℕ) {y p : V}, par y = some p →
      (univ.filter (fun x => parentIter par h x = some y)).card ≤ d ^ h
  | 0, y, _, _ => by
      have hsub : univ.filter (fun x => parentIter par 0 x = some y) ⊆ {y} := by
        intro x hx; simp [parentIter] at hx; simp [hx]
      exact (card_le_card hsub).trans (by simp)
  | h + 1, y, p, hyp => by
      classical
      let S := univ.filter (fun x => parentIter par (h + 1) x = some y)
      let C := univ.filter (fun w => par w = some y)
      have hmaps : ∀ x ∈ S, (parentIter par h x).getD y ∈ C := by
        intro x hx
        simp only [S, mem_filter, mem_univ, true_and, parentIter_succ_right,
          Option.bind_eq_some_iff] at hx
        obtain ⟨w, hxw, hwy⟩ := hx
        simp [C, hxw, hwy]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (parentIter par h x).getD y) hmaps]
      calc ∑ w ∈ C, (S.filter (fun x => (parentIter par h x).getD y = w)).card
          ≤ ∑ _w ∈ C, d ^ h := by
            refine sum_le_sum fun w hw => ?_
            have hwy : par w = some y := (mem_filter.1 hw).2
            have hsub : S.filter (fun x => (parentIter par h x).getD y = w) ⊆
                univ.filter (fun x => parentIter par h x = some w) := by
              intro x hx
              simp only [S, mem_filter, mem_univ, true_and, parentIter_succ_right,
                Option.bind_eq_some_iff] at hx ⊢
              obtain ⟨⟨w', hxw', -⟩, hget⟩ := hx
              rw [hxw'] at hget; simp only [Option.getD_some] at hget; subst hget; exact hxw'
            exact (card_le_card hsub).trans (card_parentIter_of_nonroot hdeg hpar h hwy)
        _ = C.card * d ^ h := by rw [sum_const, smul_eq_mul]
        _ ≤ d * d ^ h := Nat.mul_le_mul_right _ (card_children_of_nonroot hdeg hpar hyp)
        _ = d ^ (h + 1) := by ring

private lemma card_parentIter_le {d : ℕ} (hd : 1 ≤ d) {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (h : ℕ) (z : V) :
    (univ.filter (fun x => parentIter par h x = some z)).card ≤ 2 * d ^ h := by
  cases h with
  | zero =>
    have hsub : univ.filter (fun x => parentIter par 0 x = some z) ⊆ {z} := by
      intro x hx; simp [parentIter] at hx; simp [hx]
    have h1 := (card_le_card hsub).trans (by simp : ({z} : Finset V).card ≤ 1)
    simp only [pow_zero, mul_one]; omega
  | succ h =>
    classical
    let S := univ.filter (fun x => parentIter par (h + 1) x = some z)
    let C := univ.filter (fun w => par w = some z)
    have hmaps : ∀ x ∈ S, (parentIter par h x).getD z ∈ C := by
      intro x hx
      simp only [S, mem_filter, mem_univ, true_and, parentIter_succ_right,
        Option.bind_eq_some_iff] at hx
      obtain ⟨w, hxw, hwz⟩ := hx
      simp [C, hxw, hwz]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (parentIter par h x).getD z) hmaps]
    calc ∑ w ∈ C, (S.filter (fun x => (parentIter par h x).getD z = w)).card
        ≤ ∑ _w ∈ C, d ^ h := by
          refine sum_le_sum fun w hw => ?_
          have hwz : par w = some z := (mem_filter.1 hw).2
          have hsub : S.filter (fun x => (parentIter par h x).getD z = w) ⊆
              univ.filter (fun x => parentIter par h x = some w) := by
            intro x hx
            simp only [S, mem_filter, mem_univ, true_and, parentIter_succ_right,
              Option.bind_eq_some_iff] at hx ⊢
            obtain ⟨⟨w', hxw', -⟩, hget⟩ := hx
            rw [hxw'] at hget; simp only [Option.getD_some] at hget; subst hget; exact hxw'
          exact (card_le_card hsub).trans (card_parentIter_of_nonroot hdeg hpar h hwz)
      _ = C.card * d ^ h := by rw [sum_const, smul_eq_mul]
      _ ≤ (d + 1) * d ^ h := Nat.mul_le_mul_right _ (card_children_le hdeg hpar z)
      _ ≤ (2 * d) * d ^ h := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * d ^ (h + 1) := by ring

/-- The up-step forest operator `U_h(x, z) = d^{-h}` when `z` is the `h`-th parent of `x`. -/
private def upOp (par : V → Option V) (d h : ℕ) (x z : V) : ℝ :=
  if parentIter par h x = some z then ((d : ℝ)⁻¹) ^ h else 0

/-- The down-step forest operator `D_h(z, y) = U_h(y, z)`. -/
private def downOp (par : V → Option V) (d h : ℕ) (z y : V) : ℝ :=
  upOp par d h y z

private lemma upOp_nonneg (par : V → Option V) (d h : ℕ) (x z : V) : 0 ≤ upOp par d h x z := by
  unfold upOp; split_ifs <;> positivity

private lemma downOp_nonneg (par : V → Option V) (d h : ℕ) (z y : V) :
    0 ≤ downOp par d h z y := upOp_nonneg par d h y z

private lemma upOp_row_sum_le (par : V → Option V) (d h : ℕ) (x : V) :
    ∑ z, upOp par d h x z ≤ ((d : ℝ)⁻¹) ^ h := by
  unfold upOp
  cases hp : parentIter par h x with
  | none => simp
  | some z₀ =>
    have : ∀ z : V, (if some z₀ = some z then ((d : ℝ)⁻¹) ^ h else 0) =
        if z = z₀ then ((d : ℝ)⁻¹) ^ h else 0 := fun z => by
      by_cases hzz : z = z₀
      · subst hzz; simp
      · rw [if_neg (fun heq => hzz (Option.some.inj heq).symm), if_neg hzz]
    simp_rw [this]
    simp

private lemma upOp_col_sum_le {d : ℕ} (hd : 1 ≤ d) {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (h : ℕ) (z : V) :
    ∑ x, upOp par d h x z ≤ 2 := by
  unfold upOp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcard : ((univ.filter (fun x => parentIter par h x = some z)).card : ℝ) ≤
      2 * (d : ℝ) ^ h := by exact_mod_cast card_parentIter_le hd hdeg hpar h z
  calc ((univ.filter (fun x => parentIter par h x = some z)).card : ℝ) * ((d : ℝ)⁻¹) ^ h
      ≤ (2 * (d : ℝ) ^ h) * ((d : ℝ)⁻¹) ^ h := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * ((d : ℝ) ^ h * ((d : ℝ)⁻¹) ^ h) := by ring
    _ = 2 := by rw [← mul_pow, mul_inv_cancel₀ hdpos.ne', one_pow, mul_one]

private lemma upOp_opBound {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (h : ℕ) :
    OpBound q (upOp par d h) (2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ h) := by
  set α := min q⁻¹ (1 - q⁻¹)
  have hdi0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hsch := opBound_schur hq (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ h) (by norm_num : (0 : ℝ) ≤ 2)
    (upOp_nonneg par d h) (upOp_row_sum_le par d h) (upOp_col_sum_le (by omega) hdeg hpar h)
  refine opBound_bound_mono hq (by positivity) ?_ hsch
  have h1 : (((d : ℝ)⁻¹) ^ h) ^ (1 - q⁻¹) ≤ (((d : ℝ)⁻¹) ^ α) ^ h := by
    rw [← Real.rpow_natCast ((d : ℝ)⁻¹) h, ← Real.rpow_mul hdi0.le, mul_comm,
      Real.rpow_mul hdi0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hdi0.le _)
      (Real.rpow_le_rpow_of_exponent_ge hdi0 hdi1 (min_le_right _ _)) h
  have h2 : (2 : ℝ) ^ q⁻¹ ≤ 2 := by
    calc (2 : ℝ) ^ q⁻¹ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hq.le)
      _ = 2 := Real.rpow_one 2
  calc (((d : ℝ)⁻¹) ^ h) ^ (1 - q⁻¹) * (2 : ℝ) ^ q⁻¹
      ≤ (((d : ℝ)⁻¹) ^ α) ^ h * 2 :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (by positivity)
    _ = 2 * (((d : ℝ)⁻¹) ^ α) ^ h := mul_comm _ _

private lemma downOp_opBound {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (h : ℕ) :
    OpBound q (downOp par d h) (2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ h) := by
  set α := min q⁻¹ (1 - q⁻¹)
  have hdi0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hsch := opBound_schur hq (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ h)
    (downOp_nonneg par d h)
    (fun z => upOp_col_sum_le (by omega) hdeg hpar h z)
    (fun y => upOp_row_sum_le par d h y)
  refine opBound_bound_mono hq (by positivity) ?_ hsch
  have h1 : (((d : ℝ)⁻¹) ^ h) ^ q⁻¹ ≤ (((d : ℝ)⁻¹) ^ α) ^ h := by
    rw [← Real.rpow_natCast ((d : ℝ)⁻¹) h, ← Real.rpow_mul hdi0.le, mul_comm,
      Real.rpow_mul hdi0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hdi0.le _)
      (Real.rpow_le_rpow_of_exponent_ge hdi0 hdi1 (min_le_left _ _)) h
  have h2 : (2 : ℝ) ^ (1 - q⁻¹) ≤ 2 := by
    have hq0 : 0 < q⁻¹ := inv_pos.2 (by linarith)
    calc (2 : ℝ) ^ (1 - q⁻¹) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  exact mul_le_mul h2 h1 (Real.rpow_nonneg (by positivity) _) (by norm_num)

/-- Forest nonbacktracking walk predicate in `H[T]`: NBW with no chord steps. -/
private def IsForestNBW (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (T : Finset V) (w : List V) : Prop :=
  IsNBW (SCClkRows.restr H T) w ∧
    ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1])

private lemma forest_step_dichotomy {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} (hTr : ∀ v ∈ T, Rooted H X v)
    {u v : V} (hadj : (SCClkRows.restr H T).Adj u v) (hnc : ¬ IsChord H X par s(u, v)) :
    par u = some v ∨ par v = some u := by
  have hfe : IsForestEdge par s(u, v) := by
    by_contra hnf
    apply hnc
    refine ⟨(SimpleGraph.mem_edgeSet _).2 hadj.1, ?_, hnf⟩
    intro z hz
    rcases Sym2.mem_iff.1 hz with hz | hz
    · rw [hz]; exact hTr u hadj.2.1
    · rw [hz]; exact hTr v hadj.2.2
  obtain ⟨a, b, hab, hpab⟩ := hfe
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hpab
  · exact Or.inr hpab

private lemma forest_nbw_up_down {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} (hTr : ∀ v ∈ T, Rooted H X v)
    {w : List V} {l : ℕ} (hl : w.length = l + 1) (hw : IsForestNBW H X par T w) :
    ∃ a, ∃ ha : a ≤ l,
      (∀ i (hi : i < a), par (w[i]'(by omega)) = some (w[i + 1]'(by omega))) ∧
      (∀ i (_ha : a ≤ i) (hi : i < l), par (w[i + 1]'(by omega)) = some (w[i]'(by omega))) := by
  classical
  obtain ⟨hnb, hnc⟩ := hw
  obtain ⟨-, hadj, hne⟩ := isNBW_iff.1 hnb
  have hstep : ∀ i (hi : i < l),
      par (w[i]'(by omega)) = some (w[i + 1]'(by omega)) ∨
        par (w[i + 1]'(by omega)) = some (w[i]'(by omega)) := fun i hi =>
    forest_step_dichotomy hTr (hadj i (by omega)) (hnc i (by omega))
  let D := (range l).filter (fun i =>
    ∃ hi : i < l, par (w[i + 1]'(by omega)) = some (w[i]'(by omega)))
  by_cases hDe : D.Nonempty
  · let a := D.min' hDe
    have haD : a ∈ D := min'_mem D hDe
    have ha_lt : a < l := mem_range.1 (mem_filter.1 haD).1
    have ha_down : par (w[a + 1]'(by omega)) = some (w[a]'(by omega)) := (mem_filter.1 haD).2.2
    have hdown_all : ∀ k (hk : a + k < l),
        par (w[a + k + 1]'(by omega)) = some (w[a + k]'(by omega)) := by
      intro k
      induction k with
      | zero => intro _; simpa using ha_down
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        rcases hstep (a + k + 1) (by omega) with hup | hdn
        · exfalso
          have heq : w[a + k]'(by omega) = w[a + k + 2]'(by omega) :=
            Option.some.inj (hprev.symm.trans hup)
          exact hne (a + k) (by omega) heq
        · simpa only [show a + (k + 1) = a + k + 1 by omega] using hdn
    refine ⟨a, ha_lt.le, ?_, ?_⟩
    · intro i hi
      rcases hstep i (by omega) with hup | hdn
      · exact hup
      · have hiD : i ∈ D := mem_filter.2 ⟨mem_range.2 (by omega), ⟨by omega, hdn⟩⟩
        have := min'_le D i hiD
        omega
    · intro i hai hi
      have h1 := hdown_all (i - a) (by omega)
      simpa only [show a + (i - a) = i by omega] using h1
  · refine ⟨l, le_rfl, ?_, fun i ha hi => by omega⟩
    intro i hi
    rcases hstep i hi with hup | hdn
    · exact hup
    · exfalso
      exact hDe ⟨i, mem_filter.2 ⟨mem_range.2 hi, ⟨hi, hdn⟩⟩⟩

private lemma up_steps_parentIter {par : V → Option V} {w : List V} {a : ℕ}
    (ha : a < w.length)
    (hup : ∀ i (hi : i < a), par (w[i]'(by omega)) = some (w[i + 1]'(by omega))) :
    ∀ k (_hk : k ≤ a), parentIter par k (w[0]'(by omega)) = some (w[k]'(by omega)) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [parentIter_succ_right, ih (by omega), Option.bind_some]
    exact hup k (by omega)

private lemma down_steps_parentIter {par : V → Option V} {w : List V} {a l : ℕ}
    (hl : w.length = l + 1) (hal : a ≤ l)
    (hdn : ∀ i (_ha : a ≤ i) (hi : i < l), par (w[i + 1]'(by omega)) = some (w[i]'(by omega))) :
    ∀ k (_hk : k ≤ l - a), parentIter par k (w[l]'(by omega)) = some (w[l - k]'(by omega)) := by
  intro k
  induction k with
  | zero => intro _; simp [parentIter]
  | succ k ih =>
    intro hk
    rw [parentIter_succ_right, ih (by omega), Option.bind_some]
    have hidx : l - (k + 1) + 1 = l - k := by omega
    have := hdn (l - (k + 1)) (by omega) (by omega)
    simpa [hidx] using this

private lemma forest_nbw_eq_of_same_split {par : V → Option V} {w₁ w₂ : List V} {a l : ℕ}
    (hl₁ : w₁.length = l + 1) (hl₂ : w₂.length = l + 1) (hal : a ≤ l)
    (h0 : w₁[0]'(by omega) = w₂[0]'(by omega))
    (hl : w₁[l]'(by omega) = w₂[l]'(by omega))
    (hup₁ : ∀ i (hi : i < a), par (w₁[i]'(by omega)) = some (w₁[i + 1]'(by omega)))
    (hdn₁ : ∀ i (_ha : a ≤ i) (hi : i < l), par (w₁[i + 1]'(by omega)) = some (w₁[i]'(by omega)))
    (hup₂ : ∀ i (hi : i < a), par (w₂[i]'(by omega)) = some (w₂[i + 1]'(by omega)))
    (hdn₂ : ∀ i (_ha : a ≤ i) (hi : i < l), par (w₂[i + 1]'(by omega)) = some (w₂[i]'(by omega))) :
    w₁ = w₂ := by
  refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
  by_cases hia : i ≤ a
  · have e1 := up_steps_parentIter (by omega) hup₁ i hia
    have e2 := up_steps_parentIter (by omega) hup₂ i hia
    rw [h0] at e1
    exact Option.some.inj (e1.symm.trans e2)
  · have e1 := down_steps_parentIter hl₁ hal hdn₁ (l - i) (by omega)
    have e2 := down_steps_parentIter hl₂ hal hdn₂ (l - i) (by omega)
    have hsub : l - (l - i) = i := by omega
    rw [hl] at e1
    simpa [hsub] using Option.some.inj (e1.symm.trans e2)

private lemma forest_nbw_unique_aux {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} (hpar : IsBFSForest H X par)
    {w₁ w₂ : List V} {l₁ l₂ a₁ a₂ : ℕ}
    (hl₁ : w₁.length = l₁ + 1) (hl₂ : w₂.length = l₂ + 1)
    (ha₁ : a₁ ≤ l₁) (ha₂ : a₂ ≤ l₂)
    (hnb₂ : IsNBW (SCClkRows.restr H T) w₂)
    (h0 : w₁[0]'(by omega) = w₂[0]'(by omega))
    (hl : w₁[l₁]'(by omega) = w₂[l₂]'(by omega))
    (hup₁ : ∀ i (hi : i < a₁), par (w₁[i]'(by omega)) = some (w₁[i + 1]'(by omega)))
    (hdn₁ : ∀ i (_ha : a₁ ≤ i) (hi : i < l₁), par (w₁[i + 1]'(by omega)) = some (w₁[i]'(by omega)))
    (hup₂ : ∀ i (hi : i < a₂), par (w₂[i]'(by omega)) = some (w₂[i + 1]'(by omega)))
    (hdn₂ : ∀ i (_ha : a₂ ≤ i) (hi : i < l₂), par (w₂[i + 1]'(by omega)) = some (w₂[i]'(by omega))) :
    ¬ (a₁ < a₂) := by
  intro hlt
  have hp₁ := up_steps_parentIter (by omega) hup₁ a₁ le_rfl
  have hq₁ := down_steps_parentIter hl₁ ha₁ hdn₁ (l₁ - a₁) le_rfl
  have hsub₁ : l₁ - (l₁ - a₁) = a₁ := by omega
  simp only [hsub₁] at hq₁
  have hp₂ := up_steps_parentIter (by omega) hup₂ a₂ le_rfl
  have hq₂ := down_steps_parentIter hl₂ ha₂ hdn₂ (l₂ - a₂) le_rfl
  have hsub₂ : l₂ - (l₂ - a₂) = a₂ := by omega
  simp only [hsub₂] at hq₂
  have hd_p₁ := parentIter_depth hpar hp₁
  have hd_q₁ := parentIter_depth hpar hq₁
  have hd_p₂ := parentIter_depth hpar hp₂
  have hd_q₂ := parentIter_depth hpar hq₂
  rw [h0] at hd_p₁; rw [hl] at hd_q₁
  have hbal : a₁ + (l₂ - a₂) = a₂ + (l₁ - a₁) := by omega
  set k := a₂ - a₁ - 1
  have hk_a : a₂ - 1 = a₁ + k := by omega
  have hk_b : (l₂ - a₂) - 1 = (l₁ - a₁) + k := by omega
  have hleft : parentIter par (a₂ - 1) (w₂[0]'(by omega)) =
      some (w₂[a₂ - 1]'(by omega)) :=
    up_steps_parentIter (by omega) hup₂ (a₂ - 1) (by omega)
  have hright : parentIter par ((l₂ - a₂) - 1) (w₂[l₂]'(by omega)) =
      some (w₂[a₂ + 1]'(by omega)) := by
    have := down_steps_parentIter hl₂ ha₂ hdn₂ ((l₂ - a₂) - 1) (by omega)
    have hidx : l₂ - ((l₂ - a₂) - 1) = a₂ + 1 := by omega
    simpa [hidx] using this
  have heq₁ : parentIter par (a₂ - 1) (w₂[0]'(by omega)) =
      parentIter par k (w₁[a₁]'(by omega)) := by
    rw [hk_a, parentIter_add, ← h0, hp₁, Option.bind_some]
  have heq₂ : parentIter par ((l₂ - a₂) - 1) (w₂[l₂]'(by omega)) =
      parentIter par k (w₁[a₁]'(by omega)) := by
    rw [hk_b, parentIter_add, ← hl, hq₁, Option.bind_some]
  have hsame : w₂[a₂ - 1]'(by omega) = w₂[a₂ + 1]'(by omega) :=
    Option.some.inj (hleft.symm.trans (heq₁.trans (heq₂.symm.trans hright)))
  have hne := (isNBW_iff.1 hnb₂).2.2 (a₂ - 1) (by omega)
  have hidx2 : a₂ - 1 + 2 = a₂ + 1 := by omega
  simp only [hidx2] at hne
  exact hne hsame

/-- Between any two vertices there is at most one forest nonbacktracking walk of any length. -/
private lemma forest_nbw_unique {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} (hpar : IsBFSForest H X par)
    (hTr : ∀ v ∈ T, Rooted H X v) {w₁ w₂ : List V}
    (hw₁ : IsForestNBW H X par T w₁) (hw₂ : IsForestNBW H X par T w₂)
    (hhd : w₁.head? = w₂.head?) (hlt : w₁.getLast? = w₂.getLast?) :
    w₁ = w₂ := by
  have hne₁ : w₁ ≠ [] := (isNBW_iff.1 hw₁.1).1
  have hne₂ : w₂ ≠ [] := (isNBW_iff.1 hw₂.1).1
  obtain ⟨l₁, hl₁⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne₁).ne'
  obtain ⟨l₂, hl₂⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne₂).ne'
  obtain ⟨a₁, ha₁, hup₁, hdn₁⟩ := forest_nbw_up_down hTr hl₁ hw₁
  obtain ⟨a₂, ha₂, hup₂, hdn₂⟩ := forest_nbw_up_down hTr hl₂ hw₂
  have h0 : w₁[0]'(by omega) = w₂[0]'(by omega) := by
    have e1 := (head?_eq_some_getElem (w := w₁) (by omega)).2 rfl
    rw [hhd] at e1
    exact ((head?_eq_some_getElem (w := w₂) (by omega)).1 e1).symm
  have hl : w₁[l₁]'(by omega) = w₂[l₂]'(by omega) := by
    have e1 : w₁.getLast? = some (w₁[l₁]'(by omega)) :=
      (getLast?_eq_some_getElem (w := w₁) (by omega)).2 (by simp [hl₁])
    rw [hlt] at e1
    have e2 := (getLast?_eq_some_getElem (w := w₂) (by omega)).1 e1
    simpa [hl₂] using e2.symm
  have h12 := forest_nbw_unique_aux hpar hl₁ hl₂ ha₁ ha₂ hw₂.1 h0 hl hup₁ hdn₁ hup₂ hdn₂
  have h21 := forest_nbw_unique_aux hpar hl₂ hl₁ ha₂ ha₁ hw₁.1 h0.symm hl.symm hup₂ hdn₂ hup₁ hdn₁
  have haeq : a₁ = a₂ := by omega
  have hp₁ := up_steps_parentIter (by omega) hup₁ a₁ le_rfl
  have hq₁ := down_steps_parentIter hl₁ ha₁ hdn₁ (l₁ - a₁) le_rfl
  have hsub₁ : l₁ - (l₁ - a₁) = a₁ := by omega
  simp only [hsub₁] at hq₁
  have hp₂ := up_steps_parentIter (by omega) hup₂ a₂ le_rfl
  have hq₂ := down_steps_parentIter hl₂ ha₂ hdn₂ (l₂ - a₂) le_rfl
  have hsub₂ : l₂ - (l₂ - a₂) = a₂ := by omega
  simp only [hsub₂] at hq₂
  have hd_p₁ := parentIter_depth hpar hp₁
  have hd_q₁ := parentIter_depth hpar hq₁
  have hd_p₂ := parentIter_depth hpar hp₂
  have hd_q₂ := parentIter_depth hpar hq₂
  rw [h0] at hd_p₁; rw [hl] at hd_q₁
  have hleq : l₁ = l₂ := by omega
  subst haeq; subst hleq
  exact forest_nbw_eq_of_same_split hl₁ hl₂ ha₁ h0 hl hup₁ hdn₁ hup₂ hdn₂

open Classical in
/-- Weighted count of forest NBWs of length `l` in `H[T]` from `x` to `y`. -/
private def forestP (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (T : Finset V) (d l : ℕ) (x y : V) : ℝ :=
  ((d : ℝ)⁻¹) ^ l *
    (((SCGen.nbw (SCClkRows.restr H T) l).filter (fun w =>
      w.head? = some x ∧ w.getLast? = some y ∧
        ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1]))).card : ℝ)

private lemma forestP_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (T : Finset V) (d l : ℕ) (x y : V) :
    0 ≤ forestP H X par T d l x y := by
  unfold forestP; positivity

private lemma forestP_le {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} (hpar : IsBFSForest H X par)
    (hTr : ∀ v ∈ T, Rooted H X v) (d l : ℕ) (x y : V) :
    forestP H X par T d l x y ≤
      ∑ a ∈ range (l + 1), ∑ z, upOp par d a x z * downOp par d (l - a) z y := by
  classical
  unfold forestP
  set S := (SCGen.nbw (SCClkRows.restr H T) l).filter (fun w =>
    w.head? = some x ∧ w.getLast? = some y ∧
      ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1]))
  rcases S.eq_empty_or_nonempty with hSe | ⟨w, hw⟩
  · rw [hSe]; simp only [card_empty, Nat.cast_zero, mul_zero]
    exact sum_nonneg fun a _ => sum_nonneg fun z _ =>
      mul_nonneg (upOp_nonneg par d a x z) (downOp_nonneg par d (l - a) z y)
  · have hcard1 : S.card ≤ 1 := by
      refine Finset.card_le_one.2 fun w₁ hw₁ w₂ hw₂ => ?_
      simp only [S, mem_filter, mem_nbw_iff] at hw₁ hw₂
      exact forest_nbw_unique hpar hTr ⟨hw₁.1.2, hw₁.2.2.2⟩ ⟨hw₂.1.2, hw₂.2.2.2⟩
        (hw₁.2.1.trans hw₂.2.1.symm) (hw₁.2.2.1.trans hw₂.2.2.1.symm)
    simp only [S, mem_filter, mem_nbw_iff] at hw
    obtain ⟨⟨hl, hnb⟩, hhd, hlt, hnc⟩ := hw
    obtain ⟨a, hal, hup, hdn⟩ := forest_nbw_up_down hTr hl ⟨hnb, hnc⟩
    have hx : w[0]'(by omega) = x := (head?_eq_some_getElem (by omega)).1 hhd
    have hy : w[l]'(by omega) = y := by
      have := (getLast?_eq_some_getElem (by omega)).1 hlt
      simpa [hl] using this
    let z := w[a]'(by omega)
    have hup_z : parentIter par a x = some z := by
      rw [← hx]; exact up_steps_parentIter (by omega) hup a le_rfl
    have hdn_z : parentIter par (l - a) y = some z := by
      rw [← hy]
      have := down_steps_parentIter hl hal hdn (l - a) le_rfl
      have hsub : l - (l - a) = a := by omega
      simpa [hsub, z] using this
    have hterm : upOp par d a x z * downOp par d (l - a) z y = ((d : ℝ)⁻¹) ^ l := by
      simp only [upOp, downOp, hup_z, hdn_z, ↓reduceIte, ← pow_add, Nat.add_sub_cancel' hal]
    calc ((d : ℝ)⁻¹) ^ l * (S.card : ℝ)
        ≤ ((d : ℝ)⁻¹) ^ l * 1 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard1) (by positivity)
      _ = upOp par d a x z * downOp par d (l - a) z y := by rw [mul_one, hterm]
      _ ≤ ∑ z', upOp par d a x z' * downOp par d (l - a) z' y :=
          Finset.single_le_sum (fun z' _ =>
            mul_nonneg (upOp_nonneg par d a x z') (downOp_nonneg par d (l - a) z' y)) (mem_univ z)
      _ ≤ ∑ a' ∈ range (l + 1), ∑ z', upOp par d a' x z' * downOp par d (l - a') z' y :=
          Finset.single_le_sum (fun a' _ => sum_nonneg fun z' _ =>
            mul_nonneg (upOp_nonneg par d a' x z') (downOp_nonneg par d (l - a') z' y))
            (mem_range.2 (Nat.lt_succ_of_le hal))

private lemma forestP_opBound {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {T : Finset V} (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hTr : ∀ v ∈ T, Rooted H X v) (l : ℕ) :
    OpBound q (forestP H X par T d l)
      (4 * ((l : ℝ) + 1) * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ l) := by
  set ρ := ((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))
  have hρ0 : 0 ≤ ρ := by positivity
  refine opBound_mono hq (forestP_nonneg H X par T d l) (forestP_le hpar hTr d l) ?_
  have hsum := opBound_sum hq (range (l + 1))
    (fun a x y => ∑ z, upOp par d a x z * downOp par d (l - a) z y)
    (fun _ => 4 * ρ ^ l)
    (fun _ _ => by positivity)
    (fun a _ x y => sum_nonneg fun z _ =>
      mul_nonneg (upOp_nonneg par d a x z) (downOp_nonneg par d (l - a) z y))
    (fun a ha => by
      have hal : a ≤ l := Nat.le_of_lt_succ (mem_range.1 ha)
      have hcomp := opBound_comp hq (by positivity) (by positivity)
        (fun x y => sum_nonneg fun z _ =>
          mul_nonneg (upOp_nonneg par d a x z) (downOp_nonneg par d (l - a) z y))
        (upOp_nonneg par d a) (downOp_nonneg par d (l - a))
        (fun _ _ => le_rfl)
        (upOp_opBound hq hd hdeg hpar a)
        (downOp_opBound hq hd hdeg hpar (l - a))
      have heq : 2 * ρ ^ a * (2 * ρ ^ (l - a)) = 4 * ρ ^ l := by
        calc 2 * ρ ^ a * (2 * ρ ^ (l - a))
            = 4 * (ρ ^ a * ρ ^ (l - a)) := by ring
          _ = 4 * ρ ^ l := by rw [← pow_add, Nat.add_sub_cancel' hal]
      rwa [heq] at hcomp)
  have hB : ∑ _a ∈ range (l + 1), (4 * ρ ^ l) = 4 * ((l : ℝ) + 1) * ρ ^ l := by
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rwa [hB] at hsum

end forest

/-! ## Section 4: Uncrowded chords and middle-segment uniqueness -/

section chords

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma mem_chords_iff {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {e : Sym2 V} : e ∈ chords H X par ↔ IsChord H X par e := by
  unfold chords; simp

private lemma chord_unique {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {T : Finset V} {L : ℕ} (hT : ∀ v ∈ T, v ∉ crowdSet H X par L)
    {x y₁ y₂ : V} (hx : x ∈ T)
    (h1 : IsChord H X par s(x, y₁)) (h2 : IsChord H X par s(x, y₂)) : y₁ = y₂ := by
  by_contra hne
  apply hT x hx
  unfold crowdSet
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨s(x, y₁), mem_chords_iff.2 h1, ⟨s(x, y₂), mem_chords_iff.2 h2, ?_, ?_⟩,
    Sym2.mem_mk_left _ _⟩
  · intro h; exact hne (Sym2.congr_right.1 h).symm
  · exact ⟨x, Sym2.mem_mk_left _ _, x, Sym2.mem_mk_left _ _, Walk.nil, Nat.zero_le _⟩

private lemma walk_of_list {H : SimpleGraph V} {w : List V}
    (hadj : ∀ i (hi : i + 1 < w.length), H.Adj w[i] w[i + 1]) :
    ∀ (k i : ℕ) (hik : i + k < w.length),
      ∃ p : H.Walk (w[i]'(by omega)) (w[i + k]'hik), p.length = k
  | 0, i, _ => ⟨Walk.nil, rfl⟩
  | k + 1, i, hik => by
      obtain ⟨p, hp⟩ := walk_of_list hadj k (i + 1) (by omega)
      have h1 : H.Adj (w[i]'(by omega)) (w[i + 1]'(by omega)) := hadj i (by omega)
      have hidx : i + 1 + k = i + (k + 1) := by omega
      refine ⟨Walk.cons h1 (p.copy rfl (by simp [hidx])), ?_⟩
      simp [hp]

private lemma nbw_chords_eq {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} {L : ℕ}
    (hT : ∀ v ∈ T, v ∉ crowdSet H X par L) {w : List V}
    (hnb : IsNBW (SCClkRows.restr H T) w) (hlen : w.length ≤ L + 1)
    {i j : ℕ} (hi : i + 1 < w.length) (hj : j + 1 < w.length)
    (hci : IsChord H X par s(w[i], w[i + 1]))
    (hcj : IsChord H X par s(w[j], w[j + 1])) :
    s(w[i], w[i + 1]) = s(w[j], w[j + 1]) := by
  have haux : ∀ {a b : ℕ} (ha : a + 1 < w.length) (hb : b + 1 < w.length), a < b →
      IsChord H X par s(w[a], w[a + 1]) → IsChord H X par s(w[b], w[b + 1]) →
      s(w[a], w[a + 1]) = s(w[b], w[b + 1]) := by
    intro a b ha hb hab hca hcb
    by_contra hne
    have hadj := (isNBW_iff.1 hnb).2.1
    have haT : w[a] ∈ T := (hadj a ha).2.1
    apply hT w[a] haT
    unfold crowdSet
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨s(w[a], w[a + 1]), mem_chords_iff.2 hca,
      ⟨s(w[b], w[b + 1]), mem_chords_iff.2 hcb, Ne.symm hne, ?_⟩, Sym2.mem_mk_left _ _⟩
    obtain ⟨p, hp⟩ := walk_of_list (H := H) (fun k hk => (hadj k hk).1)
      (b - (a + 1)) (a + 1) (by omega)
    have hidx : a + 1 + (b - (a + 1)) = b := by omega
    refine ⟨w[a + 1], Sym2.mem_mk_right _ _, w[b], Sym2.mem_mk_left _ _,
      p.copy rfl (by simp [hidx]), ?_⟩
    simp only [Walk.length_copy, hp]
    omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact haux hi hj hlt hci hcj
  · rfl
  · exact (haux hj hi hgt hcj hci).symm

/-- A middle walk of length `t ≥ 1` starts and ends with a chord step. -/
private def IsMidNBW (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (T : Finset V) (t : ℕ) (w : List V) : Prop :=
  1 ≤ t ∧ w.length = t + 1 ∧ IsNBW (SCClkRows.restr H T) w ∧
    (∃ h1 : 1 < w.length, IsChord H X par s(w[0], w[1])) ∧
    (∃ ht : t < w.length, IsChord H X par s(w[t - 1]'(by omega), w[t]'ht))

/-- First chord index `r ≥ 1` of a middle walk of length `t ≥ 2`, with its forest segment. -/
private lemma mid_first_next_chord {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} {L : ℕ}
    (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L)
    {t : ℕ} (ht2 : 2 ≤ t) (htL : t ≤ L) {w : List V} (hw : IsMidNBW H X par T t w) :
    ∃ r : ℕ, ∃ _hr2 : 2 ≤ r, ∃ hrt : r < t,
      w[r]'(by have := hw.2.1; omega) = w[0]'(by have := hw.2.1; omega) ∧
      IsChord H X par s(w[r]'(by have := hw.2.1; omega), w[r + 1]'(by have := hw.2.1; omega)) ∧
      IsForestNBW H X par T ((w.drop 1).take r) ∧
      IsMidNBW H X par T (t - r) (w.drop r) := by
  classical
  have ⟨_, hlen, hnb, ⟨_, hc0⟩, ⟨_, hclast⟩⟩ := hw
  let S := (Ico 1 t).filter (fun j =>
    ∃ hj : j + 1 < w.length, IsChord H X par s(w[j], w[j + 1]))
  have hSne : S.Nonempty := ⟨t - 1, mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩,
    ⟨by omega, by simpa [show t - 1 + 1 = t by omega] using hclast⟩⟩⟩
  let r := S.min' hSne
  have hrS : r ∈ S := min'_mem S hSne
  have hr_ge1 : 1 ≤ r := (mem_Ico.1 (mem_filter.1 hrS).1).1
  have hr_lt : r < t := (mem_Ico.1 (mem_filter.1 hrS).1).2
  have hcr : IsChord H X par s(w[r]'(by omega), w[r + 1]'(by omega)) := (mem_filter.1 hrS).2.2
  have hcheq : s(w[0]'(by omega), w[1]'(by omega)) =
      s(w[r]'(by omega), w[r + 1]'(by omega)) :=
    nbw_chords_eq (fun v hv => (hT v hv).2) hnb (by omega) (by omega) (by omega) hc0 hcr
  have hne01 : w[0]'(by omega) ≠ w[1]'(by omega) :=
    ((isNBW_iff.1 hnb).2.1 0 (by omega)).ne
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    have hcheq1 : s(w[0]'(by omega), w[1]'(by omega)) = s(w[1]'(by omega), w[2]'(by omega)) := by
      simpa only [hr1] using hcheq
    rcases Sym2.eq_iff.1 hcheq1 with ⟨h01, _⟩ | ⟨h02, _⟩
    · exact hne01 h01
    · exact (isNBW_iff.1 hnb).2.2 0 (by omega) h02
  have hu_nb : IsNBW (SCClkRows.restr H T) ((w.drop 1).take r) := by
    have hd := isNBW_drop hnb (show 1 < w.length by omega)
    have htake := isNBW_take hd (k := r - 1) (by simp [hlen]; omega)
    have hr1 : r - 1 + 1 = r := by omega
    rwa [hr1] at htake
  have hu_len : ((w.drop 1).take r).length = r := by simp [hlen]; omega
  have hu_for : IsForestNBW H X par T ((w.drop 1).take r) := by
    refine ⟨hu_nb, fun i hi => ?_⟩
    rw [hu_len] at hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop]
    intro hci
    have hci' : IsChord H X par s(w[1 + i]'(by omega), w[(1 + i) + 1]'(by omega)) := by
      simpa only [show 1 + (i + 1) = (1 + i) + 1 by omega] using hci
    have hmem : 1 + i ∈ S :=
      mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, ⟨by omega, hci'⟩⟩
    have := min'_le S (1 + i) hmem
    omega
  have hwr_eq : w[r]'(by omega) = w[0]'(by omega) := by
    rcases Sym2.eq_iff.1 hcheq with ⟨h0r, _⟩ | ⟨_, h1r⟩
    · exact h0r.symm
    · exfalso
      have htriv : IsForestNBW H X par T [w[1]'(by omega)] :=
        ⟨by simp [IsNBW], fun i hi => by simp at hi⟩
      have hhd : ((w.drop 1).take r).head? = [w[1]'(by omega)].head? := by
        rw [List.head?_cons, head?_eq_some_getElem (by omega)]
        simp
      have hlt' : ((w.drop 1).take r).getLast? = [w[1]'(by omega)].getLast? := by
        rw [List.getLast?_singleton, getLast?_eq_some_getElem (by omega)]
        simp only [hu_len, List.getElem_take, List.getElem_drop]
        have hidx : 1 + (r - 1) = r := by omega
        simp [hidx, h1r]
      have heq := forest_nbw_unique hpar (fun v hv => (hT v hv).1) hu_for htriv hhd hlt'
      have hlen_eq := congrArg List.length heq
      rw [hu_len, List.length_singleton] at hlen_eq
      omega
  have hdrop_mid : IsMidNBW H X par T (t - r) (w.drop r) := by
    refine ⟨by omega, by simp [hlen]; omega, isNBW_drop hnb (by omega), ?_, ?_⟩
    · refine ⟨by simp [hlen]; omega, ?_⟩
      simp only [List.getElem_drop, Nat.add_zero]
      exact hcr
    · refine ⟨by simp [hlen]; omega, ?_⟩
      simp only [List.getElem_drop]
      have h1 : r + (t - r - 1) = t - 1 := by omega
      have h2 : r + (t - r) = t := by omega
      simpa [h1, h2] using hclast
  exact ⟨r, hr_ge2, hr_lt, hwr_eq, hcr, hu_for, hdrop_mid⟩

/-- A middle walk of length `t ≤ L` ends at the unique chord neighbor of its start vertex. -/
private lemma mid_end_eq {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} {L : ℕ}
    (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) :
    ∀ (t : ℕ), t ≤ L → ∀ {w : List V} (hw : IsMidNBW H X par T t w),
      w[t]'(by have := hw.2.1; omega) = w[1]'(by have := hw.1; have := hw.2.1; omega) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htL w hw
    have ⟨ht1, hlen, hnb, ⟨_, hc0⟩, _⟩ := hw
    by_cases ht1' : t = 1
    · subst ht1'; rfl
    · have ht2 : 2 ≤ t := by omega
      obtain ⟨r, hr2, hrt, hwr, hcr, _, hdrop⟩ := mid_first_next_chord hpar hT ht2 htL hw
      have hih := ih (t - r) (by omega) (by omega) hdrop
      simp only [List.getElem_drop] at hih
      have hidx : r + (t - r) = t := by omega
      simp only [hidx] at hih
      have hw0T : w[0]'(by omega) ∈ T := ((isNBW_iff.1 hnb).2.1 0 (by omega)).2.1
      have hcr' : IsChord H X par s(w[0]'(by omega), w[r + 1]'(by omega)) := by
        simpa [hwr] using hcr
      have h1eq : w[r + 1]'(by omega) = w[1]'(by omega) :=
        chord_unique (fun v hv => (hT v hv).2) hw0T hcr' hc0
      exact hih.trans h1eq

/-- A middle walk of length `t ≤ L` is uniquely determined by its start vertex and length. -/
private lemma mid_unique {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} {L : ℕ}
    (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L) :
    ∀ (t : ℕ), t ≤ L → ∀ {w₁ w₂ : List V}
      (hw₁ : IsMidNBW H X par T t w₁) (hw₂ : IsMidNBW H X par T t w₂),
      w₁[0]'(by have := hw₁.2.1; omega) = w₂[0]'(by have := hw₂.2.1; omega) → w₁ = w₂ := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htL w₁ w₂ hw₁ hw₂ h0
    have ⟨ht1, hlen₁, hnb₁, ⟨_, hc0₁⟩, _⟩ := hw₁
    have ⟨_, hlen₂, hnb₂, ⟨_, hc0₂⟩, _⟩ := hw₂
    have hw0T : w₁[0]'(by omega) ∈ T := ((isNBW_iff.1 hnb₁).2.1 0 (by omega)).2.1
    have h1eq : w₁[1]'(by omega) = w₂[1]'(by omega) :=
      chord_unique (fun v hv => (hT v hv).2) hw0T hc0₁ (by simpa [← h0] using hc0₂)
    by_cases ht1' : t = 1
    · subst ht1'
      refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact h0
      · exact h1eq
    · have ht2 : 2 ≤ t := by omega
      obtain ⟨r₁, hr₁2, hr₁t, hwr₁, _, hu₁, hdrop₁⟩ := mid_first_next_chord hpar hT ht2 htL hw₁
      obtain ⟨r₂, hr₂2, hr₂t, hwr₂, _, hu₂, hdrop₂⟩ := mid_first_next_chord hpar hT ht2 htL hw₂
      have hu₁_len : ((w₁.drop 1).take r₁).length = r₁ := by simp [hlen₁]; omega
      have hu₂_len : ((w₂.drop 1).take r₂).length = r₂ := by simp [hlen₂]; omega
      have huhd : ((w₁.drop 1).take r₁).head? = ((w₂.drop 1).take r₂).head? := by
        have e1 : ((w₁.drop 1).take r₁).head? = some (w₁[1]'(by omega)) :=
          (head?_eq_some_getElem (by omega)).2 (by simp)
        have e2 : ((w₂.drop 1).take r₂).head? = some (w₂[1]'(by omega)) :=
          (head?_eq_some_getElem (by omega)).2 (by simp)
        rw [e1, e2, h1eq]
      have hult : ((w₁.drop 1).take r₁).getLast? = ((w₂.drop 1).take r₂).getLast? := by
        have e1 : ((w₁.drop 1).take r₁).getLast? = some (w₁[0]'(by omega)) := by
          rw [getLast?_eq_some_getElem (by omega)]
          simp only [hu₁_len, List.getElem_take, List.getElem_drop]
          simpa only [show 1 + (r₁ - 1) = r₁ by omega] using hwr₁
        have e2 : ((w₂.drop 1).take r₂).getLast? = some (w₂[0]'(by omega)) := by
          rw [getLast?_eq_some_getElem (by omega)]
          simp only [hu₂_len, List.getElem_take, List.getElem_drop]
          simpa only [show 1 + (r₂ - 1) = r₂ by omega] using hwr₂
        rw [e1, e2, h0]
      have hueq := forest_nbw_unique hpar (fun v hv => (hT v hv).1) hu₁ hu₂ huhd hult
      have hreq : r₁ = r₂ := by
        have := congrArg List.length hueq
        rw [hu₁_len, hu₂_len] at this
        exact this
      subst hreq
      have hdrop_eq := ih (t - r₁) (by omega) (by omega) hdrop₁ hdrop₂
        (by simp [hwr₁, hwr₂, h0])
      refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
      by_cases hi0 : i = 0
      · subst hi0; exact h0
      · by_cases hir : i < r₁
        · have := congrArg (fun l => l[i - 1]?) hueq
          have hi1 : i - 1 < ((w₁.drop 1).take r₁).length := by omega
          have hi2 : i - 1 < ((w₂.drop 1).take r₁).length := by omega
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.some.injEq] at this
          simp only [List.getElem_take, List.getElem_drop] at this
          have hidx : 1 + (i - 1) = i := by omega
          simpa [hidx] using this
        · have := congrArg (fun l => l[i - r₁]?) hdrop_eq
          have hi1 : i - r₁ < (w₁.drop r₁).length := by simp [hlen₁]; omega
          have hi2 : i - r₁ < (w₂.drop r₁).length := by simp [hlen₂]; omega
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.some.injEq] at this
          simp only [List.getElem_drop] at this
          have hidx : r₁ + (i - r₁) = i := by omega
          simpa [hidx] using this

open Classical in
/-- Weighted chord adjacency matrix `d^{-t} · 1_{s(a, b) is a chord in T}`. -/
private def chordOp (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (T : Finset V) (d t : ℕ) (a b : V) : ℝ :=
  if a ∈ T ∧ b ∈ T ∧ IsChord H X par s(a, b) then ((d : ℝ)⁻¹) ^ t else 0

private lemma chordOp_nonneg (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (T : Finset V) (d t : ℕ) (a b : V) : 0 ≤ chordOp H X par T d t a b := by
  unfold chordOp; split_ifs <;> positivity

private lemma chordOp_row_sum_le {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {T : Finset V} {L : ℕ} (hT : ∀ v ∈ T, v ∉ crowdSet H X par L)
    (d t : ℕ) (a : V) : ∑ b, chordOp H X par T d t a b ≤ ((d : ℝ)⁻¹) ^ t := by
  classical
  unfold chordOp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun b => a ∈ T ∧ b ∈ T ∧ IsChord H X par s(a, b))).card ≤ 1 := by
    refine Finset.card_le_one.2 fun b₁ hb₁ b₂ hb₂ => ?_
    simp only [mem_filter, mem_univ, true_and] at hb₁ hb₂
    exact chord_unique hT hb₁.1 hb₁.2.2 hb₂.2.2
  calc ((univ.filter (fun b => a ∈ T ∧ b ∈ T ∧ IsChord H X par s(a, b))).card : ℝ) *
        ((d : ℝ)⁻¹) ^ t
      ≤ 1 * ((d : ℝ)⁻¹) ^ t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((d : ℝ)⁻¹) ^ t := one_mul _

private lemma chordOp_symm (H : SimpleGraph V) (X : Finset V) (par : V → Option V)
    (T : Finset V) (d t : ℕ) (a b : V) :
    chordOp H X par T d t a b = chordOp H X par T d t b a := by
  classical
  unfold chordOp
  have hiff : (a ∈ T ∧ b ∈ T ∧ IsChord H X par s(a, b)) ↔
      (b ∈ T ∧ a ∈ T ∧ IsChord H X par s(b, a)) := by
    rw [Sym2.eq_swap]; tauto
  simp only [hiff]

private lemma chordOp_opBound {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    {T : Finset V} {L : ℕ} (hT : ∀ v ∈ T, v ∉ crowdSet H X par L) (t : ℕ) :
    OpBound q (chordOp H X par T d t) ((((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ t) := by
  have hsch := opBound_schur_symm hq (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ t)
    (chordOp_nonneg H X par T d t)
    (chordOp_row_sum_le hT d t)
    (fun b => by simp_rw [chordOp_symm H X par T d t _ b]; exact chordOp_row_sum_le hT d t b)
  refine opBound_bound_mono hq (by positivity) ?_ hsch
  have hdi0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hα1 : min q⁻¹ (1 - q⁻¹) ≤ 1 := (min_le_left _ _).trans (inv_le_one_of_one_le₀ hq.le)
  have hbase : (d : ℝ)⁻¹ ≤ ((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹)) := by
    calc (d : ℝ)⁻¹ = ((d : ℝ)⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹)) :=
          Real.rpow_le_rpow_of_exponent_ge hdi0 hdi1 hα1
  exact pow_le_pow_left₀ hdi0.le hbase t

end chords

/-! ## Section 5: Block decomposition at length `M ≤ L` -/

section block

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma nbP_block_le {d : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V}
    {par : V → Option V} {T : Finset V} {L M : ℕ}
    (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L)
    (hM1 : 1 ≤ M) (hML : M ≤ L) (x y : V) :
    nbP (SCClkRows.restr H T) d M x y ≤
      forestP H X par T d M x y +
        ∑ s₁ ∈ range M, ∑ s₂ ∈ Ico s₁ M,
          ∑ a, ∑ b, forestP H X par T d s₁ x a *
            chordOp H X par T d (s₂ - s₁ + 1) a b *
            forestP H X par T d (M - 1 - s₂) b y := by
  classical
  let G := SCClkRows.restr H T
  let S := (SCGen.nbw G M).filter (fun w => w.head? = some x ∧ w.getLast? = some y)
  let S₀ := S.filter (fun w => ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1]))
  let S₁ := S.filter (fun w => ¬ ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1]))
  have hS0_eq : forestP H X par T d M x y = ((d : ℝ)⁻¹) ^ M * (S₀.card : ℝ) := by
    unfold forestP
    congr 1; norm_cast; congr 1; ext w; simp [S₀, S, G, and_assoc]
  have hpart : S.card = S₀.card + S₁.card := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro w h0 h1
      exact (mem_filter.1 h1).2 (mem_filter.1 h0).2
    have hunion : S₀ ∪ S₁ = S := by
      ext w
      simp only [S₀, S₁, mem_union, mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hnbP_eq : nbP G d M x y = forestP H X par T d M x y + ((d : ℝ)⁻¹) ^ M * (S₁.card : ℝ) := by
    rw [hS0_eq]; unfold nbP; rw [← mul_add, ← Nat.cast_add, ← hpart]
  rw [hnbP_eq]
  refine add_le_add le_rfl ?_
  let Sch : ℕ → ℕ → Finset (List V) := fun s₁ s₂ =>
    S.filter (fun w =>
      (∀ i (hi : i < s₁), ∀ hi' : i + 1 < w.length, ¬ IsChord H X par s(w[i], w[i + 1])) ∧
      (∃ h1 : s₁ + 1 < w.length, IsChord H X par s(w[s₁], w[s₁ + 1])) ∧
      (∃ h2 : s₂ + 1 < w.length, IsChord H X par s(w[s₂], w[s₂ + 1])) ∧
      (∀ i, s₂ < i → ∀ hi' : i + 1 < w.length, ¬ IsChord H X par s(w[i], w[i + 1])))
  have hS1_sub : S₁ ⊆ (range M).biUnion (fun s₁ => (Ico s₁ M).biUnion (fun s₂ => Sch s₁ s₂)) := by
    intro w hw
    simp only [S₁, mem_filter] at hw
    obtain ⟨hwS, hch⟩ := hw
    push Not at hch
    have hlen : w.length = M + 1 := (mem_nbw_iff.1 (mem_filter.1 hwS).1).1
    let C := (range M).filter (fun i =>
      ∃ hi : i + 1 < w.length, IsChord H X par s(w[i], w[i + 1]))
    have hCne : C.Nonempty := by
      obtain ⟨i, hi, hci⟩ := hch
      exact ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), ⟨hi, hci⟩⟩⟩
    let s₁ := C.min' hCne
    let s₂ := C.max' hCne
    have hs₁C : s₁ ∈ C := min'_mem C hCne
    have hs₂C : s₂ ∈ C := max'_mem C hCne
    have hs₁M : s₁ < M := mem_range.1 (mem_filter.1 hs₁C).1
    have hs₂M : s₂ < M := mem_range.1 (mem_filter.1 hs₂C).1
    have hs₁₂ : s₁ ≤ s₂ := le_max' C s₁ hs₁C
    simp only [mem_biUnion, mem_range, mem_Ico]
    refine ⟨s₁, hs₁M, s₂, ⟨hs₁₂, hs₂M⟩, mem_filter.2 ⟨hwS, ?_, (mem_filter.1 hs₁C).2,
      (mem_filter.1 hs₂C).2, ?_⟩⟩
    · intro i hi hi' hci
      have := min'_le C i (mem_filter.2 ⟨mem_range.2 (by omega), ⟨hi', hci⟩⟩)
      omega
    · intro i hi hi' hci
      have := le_max' C i (mem_filter.2 ⟨mem_range.2 (by omega), ⟨hi', hci⟩⟩)
      omega
  have hcardS1 : (S₁.card : ℝ) ≤ ∑ s₁ ∈ range M, ∑ s₂ ∈ Ico s₁ M, ((Sch s₁ s₂).card : ℝ) := by
    norm_cast
    refine (card_le_card hS1_sub).trans ?_
    refine card_biUnion_le.trans (sum_le_sum fun s₁ _ => card_biUnion_le)
  have hpiece : ∀ s₁ ∈ range M, ∀ s₂ ∈ Ico s₁ M,
      ((d : ℝ)⁻¹) ^ M * ((Sch s₁ s₂).card : ℝ) ≤
        ∑ a, ∑ b, forestP H X par T d s₁ x a *
          chordOp H X par T d (s₂ - s₁ + 1) a b *
          forestP H X par T d (M - 1 - s₂) b y := by
    intro s₁ hs₁ s₂ hs₂
    have hs₁M : s₁ < M := mem_range.1 hs₁
    have hs₁₂ : s₁ ≤ s₂ := (mem_Ico.1 hs₂).1
    have hs₂M : s₂ < M := (mem_Ico.1 hs₂).2
    have hpow : ((d : ℝ)⁻¹) ^ M =
        ((d : ℝ)⁻¹) ^ s₁ * ((d : ℝ)⁻¹) ^ (s₂ - s₁ + 1) * ((d : ℝ)⁻¹) ^ (M - 1 - s₂) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    let fkey : List V → V × V := fun w => (w.getD s₁ x, w.getD (s₂ + 1) y)
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Sch s₁ s₂) (t := (univ : Finset V) ×ˢ univ)
      (f := fkey) (fun _ _ => mem_univ _)
    rw [hfib, Nat.cast_sum, Finset.sum_product, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    set Fab := (Sch s₁ s₂).filter (fun w => fkey w = (a, b))
    rcases Fab.eq_empty_or_nonempty with hFe | ⟨w₀, hw₀⟩
    · rw [hFe]; simp only [card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (forestP_nonneg H X par T d s₁ x a)
        (chordOp_nonneg H X par T d (s₂ - s₁ + 1) a b))
        (forestP_nonneg H X par T d (M - 1 - s₂) b y)
    · have hlen_of : ∀ w ∈ Fab, w.length = M + 1 := fun w hw => by
        simp only [Fab, Sch, S, mem_filter, mem_nbw_iff] at hw
        exact hw.1.1.1.1
      have hmid_of : ∀ (w : List V) (hw : w ∈ Fab),
          w.length = M + 1 ∧ IsNBW G w ∧ w.head? = some x ∧ w.getLast? = some y ∧
          w[s₁]'(by have := hlen_of w hw; omega) = a ∧
          w[s₂ + 1]'(by have := hlen_of w hw; omega) = b ∧
          IsMidNBW H X par T (s₂ - s₁ + 1) ((w.drop s₁).take (s₂ - s₁ + 2)) := by
        intro w hw
        simp only [Fab, Sch, S, mem_filter, mem_nbw_iff] at hw
        obtain ⟨⟨⟨⟨hl, hnb⟩, hhd, hlt⟩, _, ⟨_, hc1⟩, ⟨_, hc2⟩, _⟩, hfk⟩ := hw
        simp only [fkey, Prod.mk.injEq] at hfk
        have hwa : w[s₁]'(by omega) = a := by
          simpa [List.getD_eq_getElem?_getD, show s₁ < w.length by omega] using hfk.1
        have hwb : w[s₂ + 1]'(by omega) = b := by
          simpa [List.getD_eq_getElem?_getD, show s₂ + 1 < w.length by omega] using hfk.2
        have hmid_nb : IsNBW G ((w.drop s₁).take (s₂ - s₁ + 2)) := by
          have hd := isNBW_drop hnb (show s₁ < w.length by omega)
          exact isNBW_take hd (k := s₂ - s₁ + 1) (by simp [hl]; omega)
        have hmid_len : ((w.drop s₁).take (s₂ - s₁ + 2)).length = (s₂ - s₁ + 1) + 1 := by
          simp [hl]; omega
        refine ⟨hl, hnb, hhd, hlt, hwa, hwb, by omega, hmid_len, hmid_nb, ?_, ?_⟩
        · refine ⟨by omega, ?_⟩
          simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
          exact hc1
        · refine ⟨by omega, ?_⟩
          simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel]
          simpa only [show s₁ + (s₂ - s₁) = s₂ by omega,
            show s₁ + (s₂ - s₁ + 1) = s₂ + 1 by omega] using hc2
      -- `a, b ∈ T` and `s(a, b)` is a chord (from `w₀` via `mid_end_eq`)
      have h0 := hmid_of w₀ hw₀
      have hend0 := mid_end_eq hpar hT (s₂ - s₁ + 1) (by omega) h0.2.2.2.2.2.2
      simp only [List.getElem_take, List.getElem_drop] at hend0
      have hidx_end : s₁ + (s₂ - s₁ + 1) = s₂ + 1 := by omega
      simp only [hidx_end] at hend0
      have hw0_1 : w₀[s₁ + 1]'(by omega) = b := hend0.symm.trans h0.2.2.2.2.2.1
      have hch_ab : a ∈ T ∧ b ∈ T ∧ IsChord H X par s(a, b) := by
        have hsc0 := (mem_filter.1 (mem_filter.1 hw₀).1).2
        have hc1 := hsc0.2.1.2
        have hadj := (isNBW_iff.1 h0.2.1).2.1 s₁ (by omega)
        rw [h0.2.2.2.2.1, hw0_1] at hc1 hadj
        exact ⟨hadj.2.1, hadj.2.2, hc1⟩
      -- Inject `Fab` into `F_for(s₁, x, a) ×ˢ F_for(M - 1 - s₂, b, y)`
      let F₁ := (SCGen.nbw G s₁).filter (fun w => w.head? = some x ∧ w.getLast? = some a ∧
        ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1]))
      let F₂ := (SCGen.nbw G (M - 1 - s₂)).filter (fun w =>
        w.head? = some b ∧ w.getLast? = some y ∧
        ∀ i (hi : i + 1 < w.length), ¬ IsChord H X par s(w[i], w[i + 1]))
      have hcard_ab : Fab.card ≤ F₁.card * F₂.card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn (fun w => (w.take (s₁ + 1), w.drop (s₂ + 1))) ?_ ?_
        · intro w hw
          have hm := hmid_of w hw
          have hsc := (mem_filter.1 (mem_filter.1 hw).1).2
          have hl : w.length = M + 1 := hm.1
          simp only [F₁, F₂, mem_coe, mem_product, mem_filter, mem_nbw_iff]
          refine ⟨⟨⟨by simp [hl]; omega, isNBW_take hm.2.1 (by omega)⟩, ?_, ?_, ?_⟩,
            ⟨⟨by simp [hl]; omega, isNBW_drop hm.2.1 (by omega)⟩, ?_, ?_, ?_⟩⟩
          · rw [head?_eq_some_getElem (by simp [hl])]
            rw [head?_eq_some_getElem (by omega)] at hm
            simpa using hm.2.2.1
          · rw [getLast?_eq_some_getElem (by simp [hl])]
            have hl1 : (w.take (s₁ + 1)).length = s₁ + 1 := by simp [hl]; omega
            simp only [hl1, Nat.add_sub_cancel, List.getElem_take]
            exact hm.2.2.2.2.1
          · intro i hi
            have hl1 : (w.take (s₁ + 1)).length = s₁ + 1 := by simp [hl]; omega
            rw [hl1] at hi
            simp only [List.getElem_take]
            exact hsc.1 i (by omega) (by omega)
          · rw [head?_eq_some_getElem (by simp [hl]; omega)]
            simp only [List.getElem_drop, Nat.add_zero]
            exact hm.2.2.2.2.2.1
          · rw [getLast?_eq_some_getElem (by simp [hl]; omega)]
            have hl2 : (w.drop (s₂ + 1)).length = (M - 1 - s₂) + 1 := by simp [hl]; omega
            simp only [hl2, Nat.add_sub_cancel, List.getElem_drop]
            have hidx : s₂ + 1 + (M - 1 - s₂) = M := by omega
            have hlt := (getLast?_eq_some_getElem (by omega)).1 hm.2.2.2.1
            simpa [hl, hidx] using hlt
          · intro i hi
            have hl2 : (w.drop (s₂ + 1)).length = (M - 1 - s₂) + 1 := by simp [hl]; omega
            rw [hl2] at hi
            simp only [List.getElem_drop]
            intro hci
            have hci' : IsChord H X par s(w[s₂ + 1 + i]'(by omega),
                w[(s₂ + 1 + i) + 1]'(by omega)) := by
              simpa only [show s₂ + 1 + (i + 1) = (s₂ + 1 + i) + 1 by omega] using hci
            exact hsc.2.2.2 (s₂ + 1 + i) (by omega) (by omega) hci'
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [Prod.mk.injEq] at heq
          have hm₁ := hmid_of w₁ hw₁
          have hm₂ := hmid_of w₂ hw₂
          have hmid_eq := mid_unique hpar hT (s₂ - s₁ + 1) (by omega)
            hm₁.2.2.2.2.2.2 hm₂.2.2.2.2.2.2 (by
              simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
              exact hm₁.2.2.2.2.1.trans hm₂.2.2.2.2.1.symm)
          refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
          by_cases h1 : i ≤ s₁
          · have := congrArg (fun l => l[i]?) heq.1
            have hlt1 : i < (w₁.take (s₁ + 1)).length := by simp [hm₁.1]; omega
            have hlt2 : i < (w₂.take (s₁ + 1)).length := by simp [hm₂.1]; omega
            rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.some.injEq] at this
            simpa using this
          · by_cases h2 : i ≤ s₂ + 1
            · have := congrArg (fun l => l[i - s₁]?) hmid_eq
              have hlt1 : i - s₁ < ((w₁.drop s₁).take (s₂ - s₁ + 2)).length := by
                simp [hm₁.1]; omega
              have hlt2 : i - s₁ < ((w₂.drop s₁).take (s₂ - s₁ + 2)).length := by
                simp [hm₂.1]; omega
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
                Option.some.injEq] at this
              simp only [List.getElem_take, List.getElem_drop] at this
              have hidx : s₁ + (i - s₁) = i := by omega
              simpa [hidx] using this
            · have := congrArg (fun l => l[i - (s₂ + 1)]?) heq.2
              have hlt1 : i - (s₂ + 1) < (w₁.drop (s₂ + 1)).length := by simp [hm₁.1]; omega
              have hlt2 : i - (s₂ + 1) < (w₂.drop (s₂ + 1)).length := by simp [hm₂.1]; omega
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
                Option.some.injEq] at this
              simp only [List.getElem_drop] at this
              have hidx : s₂ + 1 + (i - (s₂ + 1)) = i := by omega
              simpa [hidx] using this
      calc ((d : ℝ)⁻¹) ^ M * (Fab.card : ℝ)
          ≤ ((d : ℝ)⁻¹) ^ M * ((F₁.card * F₂.card : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_ab) (by positivity)
        _ = forestP H X par T d s₁ x a * chordOp H X par T d (s₂ - s₁ + 1) a b *
            forestP H X par T d (M - 1 - s₂) b y := by
            unfold forestP chordOp
            rw [if_pos hch_ab, hpow]
            push_cast; ring
  calc ((d : ℝ)⁻¹) ^ M * (S₁.card : ℝ)
      ≤ ((d : ℝ)⁻¹) ^ M * ∑ s₁ ∈ range M, ∑ s₂ ∈ Ico s₁ M, ((Sch s₁ s₂).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcardS1 (by positivity)
    _ = ∑ s₁ ∈ range M, ∑ s₂ ∈ Ico s₁ M, ((d : ℝ)⁻¹) ^ M * ((Sch s₁ s₂).card : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_sum ..
    _ ≤ ∑ s₁ ∈ range M, ∑ s₂ ∈ Ico s₁ M,
          ∑ a, ∑ b, forestP H X par T d s₁ x a *
            chordOp H X par T d (s₂ - s₁ + 1) a b *
            forestP H X par T d (M - 1 - s₂) b y :=
        sum_le_sum fun s₁ hs₁ => sum_le_sum fun s₂ hs₂ => hpiece s₁ hs₁ s₂ hs₂

private def kPair (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (T : Finset V) (d M s₁ s₂ : ℕ) (x y : V) : ℝ :=
  ∑ a, ∑ b, forestP H X par T d s₁ x a *
    chordOp H X par T d (s₂ - s₁ + 1) a b *
    forestP H X par T d (M - 1 - s₂) b y

private lemma kPair_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (par : V → Option V) (T : Finset V) (d M s₁ s₂ : ℕ) (x y : V) :
    0 ≤ kPair H X par T d M s₁ s₂ x y :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (forestP_nonneg H X par T d s₁ x a)
      (chordOp_nonneg H X par T d (s₂ - s₁ + 1) a b))
      (forestP_nonneg H X par T d (M - 1 - s₂) b y)

private lemma kPair_opBound {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {T : Finset V} {L M s₁ s₂ : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L)
    (hs₁₂ : s₁ ≤ s₂) (hs₂M : s₂ < M) :
    OpBound q (kPair H X par T d M s₁ s₂)
      (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M) := by
  set ρ := ((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))
  have hρ0 : 0 ≤ ρ := by positivity
  have hTr : ∀ v ∈ T, Rooted H X v := fun v hv => (hT v hv).1
  have hTc : ∀ v ∈ T, v ∉ crowdSet H X par L := fun v hv => (hT v hv).2
  let Mid : V → V → ℝ := fun x b =>
    ∑ a, forestP H X par T d s₁ x a * chordOp H X par T d (s₂ - s₁ + 1) a b
  have hMid_nn : ∀ x b, 0 ≤ Mid x b := fun x b =>
    sum_nonneg fun a _ =>
      mul_nonneg (forestP_nonneg H X par T d s₁ x a)
        (chordOp_nonneg H X par T d (s₂ - s₁ + 1) a b)
  have hMid_op := opBound_comp hq (by positivity) (by positivity) hMid_nn
    (forestP_nonneg H X par T d s₁) (chordOp_nonneg H X par T d (s₂ - s₁ + 1))
    (fun _ _ => le_rfl)
    (forestP_opBound hq hd hdeg hpar hTr s₁)
    (chordOp_opBound hq hd hTc (s₂ - s₁ + 1))
  have hKeq : ∀ x y, kPair H X par T d M s₁ s₂ x y ≤
      ∑ b, Mid x b * forestP H X par T d (M - 1 - s₂) b y := by
    intro x y
    have : kPair H X par T d M s₁ s₂ x y =
        ∑ b, Mid x b * forestP H X par T d (M - 1 - s₂) b y := by
      unfold kPair
      dsimp only [Mid]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => (sum_mul ..).symm
    exact this.le
  have hcomp := opBound_comp hq (by positivity) (by positivity)
    (kPair_nonneg H X par T d M s₁ s₂) hMid_nn (forestP_nonneg H X par T d (M - 1 - s₂)) hKeq
    hMid_op (forestP_opBound hq hd hdeg hpar hTr (M - 1 - s₂))
  refine opBound_bound_mono hq (by positivity) ?_ hcomp
  have h1 : (s₁ : ℝ) + 1 ≤ M := by exact_mod_cast (show s₁ + 1 ≤ M by omega)
  have h2 : ((M - 1 - s₂ : ℕ) : ℝ) + 1 ≤ M := by
    exact_mod_cast (show M - 1 - s₂ + 1 ≤ M by omega)
  have hpow : ρ ^ s₁ * ρ ^ (s₂ - s₁ + 1) * ρ ^ (M - 1 - s₂) = ρ ^ M := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hprod : ((s₁ : ℝ) + 1) * (((M - 1 - s₂ : ℕ) : ℝ) + 1) ≤ (M : ℝ) * M :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  calc 4 * ((s₁ : ℝ) + 1) * ρ ^ s₁ * ρ ^ (s₂ - s₁ + 1) *
        (4 * (((M - 1 - s₂ : ℕ) : ℝ) + 1) * ρ ^ (M - 1 - s₂))
      = 16 * (((s₁ : ℝ) + 1) * (((M - 1 - s₂ : ℕ) : ℝ) + 1)) *
          (ρ ^ s₁ * ρ ^ (s₂ - s₁ + 1) * ρ ^ (M - 1 - s₂)) := by ring
    _ = 16 * (((s₁ : ℝ) + 1) * (((M - 1 - s₂ : ℕ) : ℝ) + 1)) * ρ ^ M := by rw [hpow]
    _ ≤ 16 * ((M : ℝ) * M) * ρ ^ M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) (pow_nonneg hρ0 M)
    _ = 16 * (M : ℝ) ^ 2 * ρ ^ M := by ring

private lemma nbP_block_opBound {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 2 ≤ d)
    {H : SimpleGraph V} [DecidableRel H.Adj] {X : Finset V} {par : V → Option V}
    {T : Finset V} {L M : ℕ}
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par)
    (hT : ∀ v ∈ T, Rooted H X v ∧ v ∉ crowdSet H X par L)
    (hM1 : 1 ≤ M) (hML : M ≤ L) :
    OpBound q (nbP (SCClkRows.restr H T) d M)
      (24 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M) := by
  have hρ0 : 0 ≤ ((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹)) := by positivity
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hTr : ∀ v ∈ T, Rooted H X v := fun v hv => (hT v hv).1
  have hfor := forestP_opBound hq hd hdeg hpar hTr M
  have hsum_op := opBound_sum hq (range M)
    (fun s₁ x y => ∑ s₂ ∈ Ico s₁ M, kPair H X par T d M s₁ s₂ x y)
    (fun s₁ => ∑ _s₂ ∈ Ico s₁ M,
      (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M))
    (fun _ _ => sum_nonneg fun _ _ => by positivity)
    (fun s₁ _ x y => sum_nonneg fun s₂ _ => kPair_nonneg H X par T d M s₁ s₂ x y)
    (fun s₁ _ => opBound_sum hq (Ico s₁ M) (kPair H X par T d M s₁)
      (fun _ => 16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M)
      (fun _ _ => by positivity)
      (fun s₂ _ => kPair_nonneg H X par T d M s₁ s₂)
      (fun s₂ hs₂ => kPair_opBound hq hd hdeg hpar hT (mem_Ico.1 hs₂).1 (mem_Ico.1 hs₂).2))
  have hB2_nn : 0 ≤ ∑ s₁ ∈ range M, ∑ _s₂ ∈ Ico s₁ M,
      (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hadd := opBound_add hq
    (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hρ0 M))
    hB2_nn
    (forestP_nonneg H X par T d M)
    (fun x y => sum_nonneg fun s₁ _ => sum_nonneg fun s₂ _ => kPair_nonneg H X par T d M s₁ s₂ x y)
    hfor hsum_op
  have hcard_sum : ∑ s₁ ∈ range M, ∑ _s₂ ∈ Ico s₁ M,
      (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M) ≤
      16 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M := by
    calc ∑ s₁ ∈ range M, ∑ _s₂ ∈ Ico s₁ M,
          (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M)
        ≤ ∑ _s₁ ∈ range M,
            ((M : ℝ) * (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M)) := by
          refine sum_le_sum fun s₁ _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hI : (Ico s₁ M).card ≤ M := by rw [Nat.card_Ico]; omega
          exact_mod_cast hI
      _ = (M : ℝ) * ((M : ℝ) * (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ = 16 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M := by ring
  have hpoly : 4 * ((M : ℝ) + 1) ≤ 8 * (M : ℝ) ^ 4 := by
    have hpow4 : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ 4 := pow_le_pow_right₀ hM0 (by norm_num)
    rw [pow_one] at hpow4
    linarith
  have htot : 4 * ((M : ℝ) + 1) * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M +
      ∑ s₁ ∈ range M, ∑ _s₂ ∈ Ico s₁ M,
        (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M) ≤
      24 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M := by
    calc 4 * ((M : ℝ) + 1) * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M +
          ∑ s₁ ∈ range M, ∑ _s₂ ∈ Ico s₁ M,
            (16 * (M : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M)
        ≤ 8 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M +
          16 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M :=
          add_le_add (mul_le_mul_of_nonneg_right hpoly (pow_nonneg hρ0 M)) hcard_sum
      _ = 24 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M := by ring
  have hB1_nn : 0 ≤ 4 * ((M : ℝ) + 1) * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M :=
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (pow_nonneg hρ0 M)
  have hadd' := opBound_bound_mono hq (add_nonneg hB1_nn hB2_nn) htot hadd
  exact opBound_mono hq (nbP_nonneg _ d M) (nbP_block_le hpar hT hM1 hML) hadd'

end block

/-! ## Section 6: Block iteration and proof of `S7Stmt` -/

private lemma exists_block_len {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ M : ℕ, 1 ≤ M ∧ 24 * (M : ℝ) ^ 4 * (((d : ℝ)⁻¹) ^ (min q⁻¹ (1 - q⁻¹))) ^ M ≤ 1 / 2 := by
  set α := min q⁻¹ (1 - q⁻¹)
  have hα : 0 < α := lt_min (inv_pos.2 (by linarith)) (sub_pos.2 (inv_lt_one_of_one_lt₀ hq))
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set β := α * Real.log (d : ℝ)
  have hβ : 0 < β := mul_pos hα hlogd
  have hρeq : ((d : ℝ)⁻¹) ^ α = Real.exp (-β) := by
    rw [Real.rpow_def_of_pos (inv_pos.2 (by linarith)), Real.log_inv]
    congr 1; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (150000 / β ^ 5)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    subst this; simp at hMpos
  refine ⟨M, hM1, ?_⟩
  rw [hρeq, ← Real.exp_nat_mul]
  have hexp : ((M : ℝ) * β) ^ 5 / 3125 ≤ Real.exp ((M : ℝ) * β) := by
    have hy : 0 ≤ (M : ℝ) * β / 5 := by positivity
    have h1 : (M : ℝ) * β / 5 ≤ Real.exp ((M : ℝ) * β / 5) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h5 := pow_le_pow_left₀ hy h1 5
    rw [← Real.exp_nat_mul] at h5
    have h5e : (5 : ℕ) * ((M : ℝ) * β / 5) = (M : ℝ) * β := by push_cast; ring
    rw [h5e] at h5
    calc ((M : ℝ) * β) ^ 5 / 3125 = ((M : ℝ) * β / 5) ^ 5 := by ring
      _ ≤ Real.exp ((M : ℝ) * β) := h5
  have hmul_eq : (M : ℝ) * (-β) = -((M : ℝ) * β) := by ring
  rw [hmul_eq, Real.exp_neg]
  have hinv : (Real.exp ((M : ℝ) * β))⁻¹ ≤ 3125 / ((M : ℝ) * β) ^ 5 := by
    have hpos : 0 < ((M : ℝ) * β) ^ 5 / 3125 := by positivity
    have := inv_anti₀ hpos hexp
    rwa [inv_div] at this
  have hMβ : 150000 ≤ (M : ℝ) * β ^ 5 := by
    have := (div_lt_iff₀ (by positivity : 0 < β ^ 5)).1 hM
    linarith
  calc 24 * (M : ℝ) ^ 4 * (Real.exp ((M : ℝ) * β))⁻¹
      ≤ 24 * (M : ℝ) ^ 4 * (3125 / ((M : ℝ) * β) ^ 5) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 75000 / ((M : ℝ) * β ^ 5) := by
        have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
        have hβne : β ≠ 0 := hβ.ne'
        field_simp; ring
    _ ≤ 75000 / 150000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hMβ
    _ = 1 / 2 := by norm_num

private lemma nbP_opBound_mul_block {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℝ} (hq : 1 < q) {d M : ℕ}
    (hblock : OpBound q (nbP G d M) (1 / 2)) :
    ∀ k : ℕ, OpBound q (nbP G d (k * M)) ((1 / 2) ^ k) := by
  intro k
  induction k with
  | zero => simpa using nbP_zero_opBound hq G d
  | succ k ih =>
    rw [Nat.succ_mul]
    have hcomp := opBound_comp hq (by positivity) (by norm_num)
      (nbP_nonneg G d (k * M + M)) (nbP_nonneg G d (k * M)) (nbP_nonneg G d M)
      (nbP_submul G d (k * M) M) ih hblock
    simpa [pow_succ] using hcomp

/-- **[S7]** (`SCSparseDefs.lean:432`, `SCSparseNodes.lean:49`; source `proof/sparse.md:78-82`). -/
theorem s7_nb_proof {d : ℕ} (hd : 2 ≤ d) : S7Stmt d := by
  intro q hq
  obtain ⟨M, hM1, hMle⟩ := exists_block_len hd hq
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨M, Real.log 2 / M, 4, div_pos hlog2 hMpos, by norm_num, ?_⟩
  intro L hLM V _ _ H _ X par hdeg hpar T hT l f hf
  let G := SCClkRows.restr H T
  have hdegG : ∀ v, G.degree v ≤ d + 1 := fun v =>
    (SimpleGraph.degree_le_of_le (SCClkRows.restr_le H T)).trans (hdeg v)
  have hblock : OpBound q (nbP G d M) (1 / 2) :=
    opBound_bound_mono hq (by positivity) hMle (nbP_block_opBound hq hd hdeg hpar hT hM1 hLM)
  have hk := nbP_opBound_mul_block hq hblock (l / M)
  have hr := nbP_opBound_le_two hq (by omega) hdegG (l % M)
  have hdiv : l / M * M + l % M = l := by
    rw [mul_comm]; exact Nat.div_add_mod l M
  have hl_op : OpBound q (nbP G d l) ((1 / 2 : ℝ) ^ (l / M) * 2) := by
    have hcomp := opBound_comp hq (by positivity) (by norm_num)
      (nbP_nonneg G d (l / M * M + l % M)) (nbP_nonneg G d (l / M * M)) (nbP_nonneg G d (l % M))
      (nbP_submul G d (l / M * M) (l % M)) hk hr
    rwa [hdiv] at hcomp
  have hbound : (1 / 2 : ℝ) ^ (l / M) * 2 ≤ 4 * Real.exp (-(Real.log 2 / M * l)) := by
    have hrem : l % M < M := Nat.mod_lt l (by omega)
    have hl_le : (l : ℝ) ≤ ((l / M : ℕ) + 1) * (M : ℝ) := by
      have : l ≤ (l / M + 1) * M := by rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast this
    have hexp_le : Real.log 2 / M * (l : ℝ) ≤ (((l / M : ℕ) : ℝ) + 1) * Real.log 2 := by
      calc Real.log 2 / M * (l : ℝ)
          ≤ Real.log 2 / M * ((((l / M : ℕ) : ℝ) + 1) * M) :=
            mul_le_mul_of_nonneg_left hl_le (by positivity)
        _ = (((l / M : ℕ) : ℝ) + 1) * Real.log 2 := by
            have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
            field_simp
    have hhalf : (1 / 2 : ℝ) ^ (l / M) * 2 =
        4 * Real.exp (-((((l / M : ℕ) : ℝ) + 1) * Real.log 2)) := by
      have h1 : Real.exp (-((((l / M : ℕ) : ℝ) + 1) * Real.log 2)) =
          (1 / 2 : ℝ) ^ (l / M + 1) := by
        rw [show -((((l / M : ℕ) : ℝ) + 1) * Real.log 2) =
            ((l / M + 1 : ℕ) : ℝ) * (-Real.log 2) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [h1, pow_succ]; ring
    rw [hhalf]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  exact opBound_bound_mono hq (by positivity) hbound hl_op f hf

namespace N

/-- **[S7]** under the round-1 node-file name (`PlanSigs.lean:25`). -/
theorem s7_nb {d : ℕ} (hd : 2 ≤ d) : S7Stmt d :=
  s7_nb_proof hd

end N

end SCSparse
end CritFPTAS
