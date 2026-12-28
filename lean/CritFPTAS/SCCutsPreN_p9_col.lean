import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCTransportFinal

/-!
# CUTS-PRE node [P9-COL] `p9_col`: proof (the frozen type `P9ColStmt`)

Source (cuts.md:93–95): "`sup_y Σ_{i∈R}Σ_{k≤C_1R}G_k(x_i,y)≤C_{C_1}` … The last assertion follows from
(Q3), the maximum principle and bounded multiplicity." Frozen statement `P9ColStmt`
(`SCCutsPreStmts.lean`, round-0 sha256 `0221dd06…`). No `may_assume` inputs.

## Proof

With `B = A ∖ H_{1/R}` (the retained roots):
`Σ_{i retained} Σ_{k ≤ C₁R} G_k(x_i,y) ≤ ((d+1)/d) Σ_i Σ_k N_k(x_i,y)` (`greenLen_le_nbMat`)
`≤ ((d+1)/d) C_B Σ_i R_{1/R}(x_i,y)` ((Q3), `q3` with `B = C₁`)
`≤ ((d+1)/d) C_B · mult · Σ_{x∈B} R_{1/R}(y,x)` (bounded multiplicity, `R ≥ 0`, symmetry)
`= ((d+1)/d) C_B · mult · (R_{1/R}1_B)(y) ≤ ((d+1)/d) C_B · mult · K` (maximum principle,
`maxPrinciple_ret`).

Reused: `SCTransport.greenLen_le_nbMat`, `SCTransport.q3`, `SCTransport.resolv_basic'`,
`SCTransport.maxPrinciple_ret`, `SCTransport.ind`; Mathlib `Finset.sum_fiberwise_of_maps_to`.

Sorry-free; axioms `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

/-- **[P9-COL]**. -/
theorem p9_col_proof {d : ℕ} (hd : 2 ≤ d) : P9ColStmt d := by
  intro K hK C₁ mult
  obtain ⟨CB, hCB, HQ3⟩ := SCTransport.q3 hd C₁
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set a : ℝ := ((d : ℝ) + 1) / d with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨a * CB * mult * K, by positivity, ?_⟩
  intro V _ _ G _ hdeg A ι _ _ x hA hmult R hR y
  have hs : (0 : ℝ) < 1 / (R : ℝ) := by
    have : (0 : ℝ) < R := by exact_mod_cast hR
    positivity
  obtain ⟨hR0, -, hRsym⟩ := SCTransport.resolv_basic' hd G hdeg hs
  set B : Finset V := A \ SCTransport.Hset G d K (1 / (R : ℝ)) A with hB
  set filt : Finset ι := univ.filter (fun i => x i ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A)
    with hfilt
  -- step 1: (Q3) and `G ≤ ((d+1)/d) N`
  have h1 : ∀ i, ∑ k ∈ range (C₁ * R + 1), Walks.greenLen G d k (x i) y ≤
      a * CB * SCTransport.resolv G d (1 / (R : ℝ)) (x i) y := by
    intro i
    calc ∑ k ∈ range (C₁ * R + 1), Walks.greenLen G d k (x i) y
        ≤ ∑ k ∈ range (C₁ * R + 1), a * SCTransport.nbMat G d k (x i) y :=
          Finset.sum_le_sum fun k _ => SCTransport.greenLen_le_nbMat hd G hdeg k (x i) y
      _ = a * ∑ k ∈ range (C₁ * R + 1), SCTransport.nbMat G d k (x i) y := by rw [Finset.mul_sum]
      _ ≤ a * (CB * SCTransport.resolv G d (1 / (R : ℝ)) (x i) y) :=
          mul_le_mul_of_nonneg_left (HQ3 V G hdeg R hR (x i) y) ha0
      _ = a * CB * SCTransport.resolv G d (1 / (R : ℝ)) (x i) y := by ring
  -- step 2: bounded multiplicity
  have h2 : ∑ i ∈ filt, SCTransport.resolv G d (1 / (R : ℝ)) (x i) y ≤
      (mult : ℝ) * ∑ b ∈ B, SCTransport.resolv G d (1 / (R : ℝ)) b y := by
    have hmaps : ∀ i ∈ filt, x i ∈ B := by
      intro i hi
      simp only [hfilt, mem_filter, mem_univ, true_and] at hi
      exact mem_sdiff.2 ⟨hA i, hi⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have e : ∑ i ∈ filt.filter (fun i => x i = b), SCTransport.resolv G d (1 / (R : ℝ)) (x i) y =
        ∑ i ∈ filt.filter (fun i => x i = b), SCTransport.resolv G d (1 / (R : ℝ)) b y :=
      Finset.sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    rw [e, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hR0 b y)
    have hsub : filt.filter (fun i => x i = b) ⊆ univ.filter (fun i => x i = b) :=
      fun i hi => mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2⟩
    exact_mod_cast (card_le_card hsub).trans (hmult b)
  -- step 3: the maximum principle
  have h3 : ∑ b ∈ B, SCTransport.resolv G d (1 / (R : ℝ)) b y ≤ K := by
    have hmax := SCTransport.maxPrinciple_ret hd G hdeg hs hK.le A B (subset_refl _) y
    have e : Matrix.mulVec (SCTransport.resolv G d (1 / (R : ℝ))) (SCTransport.ind B) y =
        ∑ b ∈ B, SCTransport.resolv G d (1 / (R : ℝ)) b y := by
      simp only [Matrix.mulVec, dotProduct, SCTransport.ind, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_mem, univ_inter]
      exact Finset.sum_congr rfl fun b _ => hRsym y b
    rw [← e]; exact hmax
  have hsum0 : 0 ≤ ∑ b ∈ B, SCTransport.resolv G d (1 / (R : ℝ)) b y :=
    Finset.sum_nonneg fun b _ => hR0 b y
  calc ∑ i ∈ filt, ∑ k ∈ range (C₁ * R + 1), Walks.greenLen G d k (x i) y
      ≤ ∑ i ∈ filt, a * CB * SCTransport.resolv G d (1 / (R : ℝ)) (x i) y :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = a * CB * ∑ i ∈ filt, SCTransport.resolv G d (1 / (R : ℝ)) (x i) y := by
        rw [Finset.mul_sum]
    _ ≤ a * CB * ((mult : ℝ) * ∑ b ∈ B, SCTransport.resolv G d (1 / (R : ℝ)) b y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ a * CB * ((mult : ℝ) * K) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
          (by positivity)
    _ = a * CB * mult * K := by ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p9_col_proof
