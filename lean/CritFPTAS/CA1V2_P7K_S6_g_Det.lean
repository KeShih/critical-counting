import CritFPTAS.CA1V2_P7K_S6_g_I

/-!
# CA-1 v2, P7K, Step 6, piece 6g: the choice expansion is the (K10) sum

Abstract algebra for 6g6 `DetCube` (CA1V2_P7K_S6_g_I.lean). If the scalar options of every
incidence sum to `Y_k + Σ_q ρ_q B_k(q,q)` and its matrix options with output `q` and input `e` to
`2 ρ_q B_k(q,e)` (zero for `q = e`), then `choiceSum` is `SCCube.k10Sum univ Y B ρ`
(projection.md:153–169: one matrix row per incidence of `J`, distinct outputs, the receiver
permutation with its sign, the factor `2^{-|J|}` against `matrixW = 2`).

Proof: for fixed `J` and `π`, the admissible choices are the products of the scalar options off `J`
and, grouped by their injective output assignment `σ`, the matrix options with `(σ k, σ (π k))`
(`sum_adm`); the sum over `π` with its sign is the permutation expansion of
`det[ρ_{σ i} B°_i(σ i, σ j)]` (`Matrix.det_apply'`, `Matrix.det_transpose`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset

set_option maxHeartbeats 1200000

section Abstract
variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
  (n : ι → ℕ) (isMat : ∀ k, Fin (n k) → Bool) (out inp : ∀ k, Fin (n k) → Q)
  (f : ∀ k, Fin (n k) → ℂ)

open Classical in
/-- The admissible choices of a matrix row set and receiver permutation, grouped by their
injective output assignment. -/
theorem sum_adm (J : Finset ι) (π : Equiv.Perm J) :
    (∑ c : (∀ k, Fin (n k)), if Adm n isMat out inp J π c then ∏ k, f k (c k) else 0) =
      ∑ σ : J → Q, if Function.Injective σ then
        (∏ k ∈ univ \ J, scalSum n isMat f k) *
          ∏ k : J, matSum n isMat out inp f k.1 (σ k) (σ (π k))
      else 0 := by
  let S : (J → Q) → ∀ k, Finset (Fin (n k)) := fun σ k =>
    if h : k ∈ J then
      univ.filter (fun o => isMat k o = true ∧ out k o = σ ⟨k, h⟩ ∧ inp k o = σ (π ⟨k, h⟩))
    else univ.filter (fun o => isMat k o = false)
  have hprod : ∀ σ : J → Q,
      (∏ k ∈ univ \ J, scalSum n isMat f k) *
          ∏ k : J, matSum n isMat out inp f k.1 (σ k) (σ (π k)) =
        ∑ c ∈ Fintype.piFinset (S σ), ∏ k, f k (c k) := by
    intro σ
    rw [← Finset.prod_univ_sum, ← Finset.prod_mul_prod_compl J, Finset.compl_eq_univ_sdiff,
      mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort J]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [S, dif_pos k.2, matSum]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k ∉ J := (Finset.mem_sdiff.mp hk).2
      simp only [S, dif_neg hk', scalSum]
  have hc : ∀ c : (∀ k, Fin (n k)),
      (∑ σ : J → Q, if Function.Injective σ ∧ c ∈ Fintype.piFinset (S σ) then
          ∏ k, f k (c k) else 0) =
        if Adm n isMat out inp J π c then ∏ k, f k (c k) else 0 := by
    intro c
    let σ₀ : J → Q := fun k => out k.1 (c k.1)
    by_cases hA : Adm n isMat out inp J π c
    · obtain ⟨hJ, hinj, hio⟩ := hA
      rw [if_pos ⟨hJ, hinj, hio⟩, Finset.sum_eq_single σ₀]
      · rw [if_pos]
        refine ⟨fun a b hab => Subtype.ext (hinj a.1 a.2 b.1 b.2 hab), ?_⟩
        rw [Fintype.mem_piFinset]
        intro k
        by_cases hk : k ∈ J
        · simp only [S, dif_pos hk, mem_filter, mem_univ, true_and]
          exact ⟨(hJ k).mp hk, rfl, hio k hk⟩
        · simp only [S, dif_neg hk, mem_filter, mem_univ, true_and]
          have := (hJ k).not.mp hk
          simpa using this
      · intro σ _ hσ
        rw [if_neg]
        rintro ⟨_, hmem⟩
        apply hσ
        funext k
        have hk := Fintype.mem_piFinset.mp hmem k.1
        simp only [S, dif_pos k.2, mem_filter, mem_univ, true_and] at hk
        exact hk.2.1.symm
      · intro h
        exact absurd (mem_univ _) h
    · rw [if_neg hA]
      refine Finset.sum_eq_zero fun σ _ => if_neg ?_
      rintro ⟨hσi, hmem⟩
      apply hA
      have hm := Fintype.mem_piFinset.mp hmem
      have hJk : ∀ k (hk : k ∈ J), isMat k (c k) = true ∧ out k (c k) = σ ⟨k, hk⟩ ∧
          inp k (c k) = σ (π ⟨k, hk⟩) := by
        intro k hk
        have h := hm k
        simp only [S, dif_pos hk, mem_filter, mem_univ, true_and] at h
        exact h
      refine ⟨fun k => ⟨fun hk => (hJk k hk).1, fun hm' => ?_⟩, ?_, ?_⟩
      · by_contra hk
        have h := hm k
        simp only [S, dif_neg hk, mem_filter, mem_univ, true_and] at h
        rw [h] at hm'
        exact Bool.false_ne_true hm'
      · intro k₁ h₁ k₂ h₂ he
        rw [(hJk k₁ h₁).2.1, (hJk k₂ h₂).2.1] at he
        exact congrArg Subtype.val (hσi he)
      · intro k hk
        rw [(hJk k hk).2.2, (hJk (π ⟨k, hk⟩).1 (π ⟨k, hk⟩).2).2.1]
  calc (∑ c : (∀ k, Fin (n k)), if Adm n isMat out inp J π c then ∏ k, f k (c k) else 0)
      = ∑ c : (∀ k, Fin (n k)), ∑ σ : J → Q,
          if Function.Injective σ ∧ c ∈ Fintype.piFinset (S σ) then ∏ k, f k (c k) else 0 :=
        Finset.sum_congr rfl fun c _ => (hc c).symm
    _ = ∑ σ : J → Q, ∑ c : (∀ k, Fin (n k)),
          if Function.Injective σ ∧ c ∈ Fintype.piFinset (S σ) then ∏ k, f k (c k) else 0 :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ : Function.Injective σ
        · rw [if_pos hσ, hprod σ, ← Finset.sum_filter]
          congr 1
          ext c
          simp [hσ]
        · rw [if_neg hσ]
          exact Finset.sum_eq_zero fun c _ => if_neg fun h => hσ h.1

/-- The signed permutation sum of a matrix is its determinant. -/
theorem perm_sum_det {J : Type} [Fintype J] [DecidableEq J] (M : J → J → ℂ) :
    (∑ π : Equiv.Perm J, ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ k, M k (π k)) =
      (Matrix.of M).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Matrix.transpose_apply]

open Classical in
/-- **The choice expansion is the (K10) sum.** -/
theorem choiceSum_eq (Y : ι → ℂ) (B : ι → Q → Q → ℂ) (ρ : Q → ℂ)
    (ha : ∀ k, scalSum n isMat f k = Y k + ∑ q, ρ q * B k q q)
    (hb : ∀ k q e, matSum n isMat out inp f k q e = if q = e then 0 else 2 * ρ q * B k q e) :
    choiceSum n isMat out inp f = SCCube.k10Sum univ Y B ρ := by
  unfold choiceSum choiceSumP SCCube.k10Sum
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hcond : ∀ (π : Equiv.Perm J) (c : ∀ k, Fin (n k)),
      (Adm n isMat out inp J π c ∧ True ∧ ∀ k (hk : k ∈ J), ¬ False) ↔
        Adm n isMat out inp J π c := fun _ _ => by simp
  simp_rw [hcond, sum_adm n isMat out inp f J]
  have hscal : (∏ k ∈ univ \ J, scalSum n isMat f k) =
      ∏ k ∈ univ \ J, (Y k + ∑ q, ρ q * B k q q) :=
    Finset.prod_congr rfl fun k _ => ha k
  have hmat : ∀ (π : Equiv.Perm J) (σ : J → Q),
      (∏ k : J, matSum n isMat out inp f k.1 (σ k) (σ (π k))) =
        (2 : ℂ) ^ J.card * ∏ k : J, ρ (σ k) * (if σ k = σ (π k) then 0 else B k.1 (σ k) (σ (π k))) := by
    intro π σ
    have h1 : ∀ k : J, matSum n isMat out inp f k.1 (σ k) (σ (π k)) =
        2 * (ρ (σ k) * (if σ k = σ (π k) then 0 else B k.1 (σ k) (σ (π k)))) := by
      intro k
      rw [hb]
      split_ifs <;> ring
    rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe]
  have h2 : (2 : ℂ) ^ J.card ≠ 0 := pow_ne_zero _ two_ne_zero
  calc (∑ π : Equiv.Perm J, (((Equiv.Perm.sign π : ℤ) : ℂ) * ((2 : ℂ) ^ J.card)⁻¹) *
        ∑ σ : J → Q, if Function.Injective σ then
          (∏ k ∈ univ \ J, scalSum n isMat f k) *
            ∏ k : J, matSum n isMat out inp f k.1 (σ k) (σ (π k)) else 0)
      = ∑ π : Equiv.Perm J, ∑ σ : J → Q, if Function.Injective σ then
          (∏ k ∈ univ \ J, (Y k + ∑ q, ρ q * B k q q)) *
            (((Equiv.Perm.sign π : ℤ) : ℂ) *
              ∏ k : J, ρ (σ k) * (if σ k = σ (π k) then 0 else B k.1 (σ k) (σ (π k))))
          else 0 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs
        · rw [hscal, hmat]
          field_simp
        · rw [mul_zero]
    _ = ∑ σ : J → Q, ∑ π : Equiv.Perm J, if Function.Injective σ then
          (∏ k ∈ univ \ J, (Y k + ∑ q, ρ q * B k q q)) *
            (((Equiv.Perm.sign π : ℤ) : ℂ) *
              ∏ k : J, ρ (σ k) * (if σ k = σ (π k) then 0 else B k.1 (σ k) (σ (π k))))
          else 0 := Finset.sum_comm
    _ = (∏ i ∈ univ \ J, (Y i + ∑ q, ρ q * B i q q)) *
          ∑ σ ∈ SCCube.injOut J, SCCube.phasedDet B ρ J σ := by
        rw [Finset.mul_sum, SCCube.injOut, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs with hσ
        · rw [← Finset.mul_sum]
          congr 1
          unfold SCCube.phasedDet
          exact perm_sum_det (fun i j : J => ρ (σ i) * (if σ i = σ j then 0 else B i (σ i) (σ j)))
        · simp

end Abstract

end CritFPTAS.CA1V2J.P7K.S6.G
end
