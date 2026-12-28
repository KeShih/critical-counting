import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCProbMaximal
import CritFPTAS.SCTransportN_nbMat_walk
import CritFPTAS.SCTransportN_q5_lp

/-!
# CUTS-PRE node [P10-UNRES] `p10_unres`: proof (cuts.md:103-105)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Matrix

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p10_unres_aux

/-- Nonnegativity of a product of entrywise nonnegative matrices. -/
private lemma mat_mul_nonneg {α : Type*} [Fintype α] {M N : Matrix α α ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j) (i j : α) : 0 ≤ (M * N) i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hM i k) (hN k j)

/-- Nonnegativity of powers of an entrywise nonnegative matrix. -/
private lemma mat_pow_nonneg {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (i j : α), 0 ≤ (M ^ k) i j
  | 0, i, j => by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by rw [pow_succ]; exact mat_mul_nonneg (mat_pow_nonneg hM k) hM i j

/-- Symmetry of the port-switching operator `C = Cd V d`. -/
private lemma Cd_transpose (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    (Walks.Cd V d)ᵀ = Walks.Cd V d := by
  simp [Walks.Cd, Walks.Cop, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]

/-- Meeting-point identity `C² = (1 - 1/d) C + (1/d) I` (cuts.md:105). -/
private lemma Cd_mul_Cd (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    Walks.Cd V d * Walks.Cd V d =
      (1 - 1 / (d : ℝ)) • Walks.Cd V d +
        (1 / (d : ℝ)) • (1 : Matrix (V × Fin (d + 1)) (V × Fin (d + 1)) ℝ) := by
  set U := Walks.portU V d
  set P := U * Uᵀ
  set b : ℝ := 1 / (d : ℝ)
  set ρ : ℝ := 1 + b
  have hPP : P * P = P := by
    simp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, Walks.portU_transpose_mul, Matrix.one_mul]
  have hCd : Walks.Cd V d = ρ • P - b • 1 := rfl
  rw [hCd]
  ext p q
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hPP, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, ρ]
  ring

/-- Associativity shift `(J C)^k J = J (C J)^k`. -/
private lemma pow_mul_J_shift {α : Type*} [Fintype α] [DecidableEq α]
    (J C : Matrix α α ℝ) : ∀ k : ℕ, (J * C) ^ k * J = J * (C * J) ^ k
  | 0 => by simp
  | k + 1 =>
    calc (J * C) ^ (k + 1) * J
        = ((J * C) ^ k * J) * (C * J) := by rw [pow_succ]; simp only [Matrix.mul_assoc]
      _ = (J * (C * J) ^ k) * (C * J) := by rw [pow_mul_J_shift J C k]
      _ = J * (C * J) ^ (k + 1) := by rw [pow_succ]; simp only [Matrix.mul_assoc]

/-- For `A = J C`, `A^{k+1} (Aᵀ)^{k+1} = (1 - 1/d) K_{2(k+1)} + (1/d) A^k (Aᵀ)^k` (cuts.md:105). -/
private lemma portA_pow_identity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (σ : Walks.SlotLabel G d) (k : ℕ) :
    (σ.Jm * Walks.Cd V d) ^ (k + 1) * ((σ.Jm * Walks.Cd V d)ᵀ) ^ (k + 1) =
      (1 - 1 / (d : ℝ)) • Walks.KK σ (2 * (k + 1)) +
        (1 / (d : ℝ)) • ((σ.Jm * Walks.Cd V d) ^ k * ((σ.Jm * Walks.Cd V d)ᵀ) ^ k) := by
  set A := σ.Jm * Walks.Cd V d with hA
  have hAT : Aᵀ = Walks.Cd V d * σ.Jm := by
    rw [hA, Matrix.transpose_mul, Cd_transpose, σ.Jm_transpose]
  have hKK : Walks.KK σ (2 * (k + 1)) = σ.Jm * (Walks.Cd V d * σ.Jm) ^ (2 * k + 1) := by
    unfold Walks.KK Walks.Kop
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  calc A ^ (k + 1) * Aᵀ ^ (k + 1)
      = (A ^ k * σ.Jm) * (Walks.Cd V d * Walks.Cd V d) * (σ.Jm * Aᵀ ^ k) := by
        rw [pow_succ, pow_succ', hAT]
        simp only [hA, Matrix.mul_assoc]
    _ = (A ^ k * σ.Jm) * ((1 - 1 / (d : ℝ)) • Walks.Cd V d + (1 / (d : ℝ)) • 1) *
          (σ.Jm * Aᵀ ^ k) := by rw [Cd_mul_Cd]
    _ = (1 - 1 / (d : ℝ)) • ((A ^ k * σ.Jm) * (Walks.Cd V d * σ.Jm) * Aᵀ ^ k) +
          (1 / (d : ℝ)) • (A ^ k * (σ.Jm * σ.Jm) * Aᵀ ^ k) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.mul_assoc]
    _ = (1 - 1 / (d : ℝ)) • Walks.KK σ (2 * (k + 1)) + (1 / (d : ℝ)) • (A ^ k * Aᵀ ^ k) := by
        congr 1
        · congr 1
          rw [hKK, hAT]
          calc (A ^ k * σ.Jm) * (Walks.Cd V d * σ.Jm) * (Walks.Cd V d * σ.Jm) ^ k
              = (σ.Jm * (Walks.Cd V d * σ.Jm) ^ k) * (Walks.Cd V d * σ.Jm) *
                  (Walks.Cd V d * σ.Jm) ^ k := by
                rw [hA, pow_mul_J_shift σ.Jm (Walks.Cd V d) k]
            _ = σ.Jm * ((Walks.Cd V d * σ.Jm) ^ k * (Walks.Cd V d * σ.Jm) *
                  (Walks.Cd V d * σ.Jm) ^ k) := by simp only [Matrix.mul_assoc]
            _ = σ.Jm * (Walks.Cd V d * σ.Jm) ^ (2 * k + 1) := by
                rw [← pow_succ, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]
        · rw [σ.Jm_mul_Jm, Matrix.mul_one]

/-- Port-average representation of `N_t g` for `t ≥ 1`. -/
private lemma nbMat_mulVec_eq_KK {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (σ : Walks.SlotLabel G d) {t : ℕ} (ht : t ≠ 0)
    (g : V → ℝ) (x : V) :
    (SCTransport.nbMat G d t *ᵥ g) x =
      (1 / ((d : ℝ) + 1)) *
        ∑ i : Fin (d + 1), (Walks.KK σ t *ᵥ (fun q => g q.1)) (x, i) := by
  have hwalk : ∀ y, SCTransport.nbMat G d t x y = Walks.walkP σ t y x := fun y => by
    rw [SCTransport.nb_nbMat_symm G d t x y]
    exact SCTransport.nbMat_walk_proof hd hdeg σ t y x
  have hfilt : ∀ (z : V) (F : V × Fin (d + 1) → ℝ),
      ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = z), F p =
        ∑ i : Fin (d + 1), F (z, i) := by
    intro z F
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  simp only [Matrix.mulVec, dotProduct, hwalk, Walks.walkP, if_neg ht]
  calc ∑ y : V, ((1 / ((d : ℝ) + 1)) *
          ∑ q ∈ Finset.univ.filter (fun q : V × Fin (d + 1) => q.1 = y),
            ∑ p ∈ Finset.univ.filter (fun p : V × Fin (d + 1) => p.1 = x),
              Walks.KK σ t p q) * g y
      = (1 / ((d : ℝ) + 1)) * ∑ y : V,
          (∑ j : Fin (d + 1), ∑ i : Fin (d + 1), Walks.KK σ t (x, i) (y, j)) * g y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hfilt y, mul_assoc]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j _ => hfilt x _
    _ = (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1),
          ∑ y : V, ∑ j : Fin (d + 1), Walks.KK σ t (x, i) (y, j) * g y := by
        congr 1
        have h1 : ∀ y : V,
            (∑ j : Fin (d + 1), ∑ i : Fin (d + 1), Walks.KK σ t (x, i) (y, j)) * g y =
              ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), Walks.KK σ t (x, i) (y, j) * g y := by
          intro y
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
    _ = (1 / ((d : ℝ) + 1)) *
          ∑ i : Fin (d + 1), ∑ q : V × Fin (d + 1), Walks.KK σ t (x, i) q * g q.1 := by
        congr 1
        refine Finset.sum_congr rfl fun i _ =>
          (Fintype.sum_prod_type (fun q : V × Fin (d + 1) => Walks.KK σ t (x, i) q * g q.1)).symm

/-- Entrywise nonnegativity of `nbMat`. -/
private lemma nbMat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (σ : Walks.SlotLabel G d) (t : ℕ) (x y : V) :
    0 ≤ SCTransport.nbMat G d t x y := by
  rw [SCTransport.nbMat_walk_proof hd hdeg σ t x y]
  unfold Walks.walkP
  split_ifs
  · norm_num
  · norm_num
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Walks.KK_nonneg σ (by omega) t _ _)

/-- Prepending a uniform step dominates odd averages: `N_{2k+1} ≤ ((d+1)/d) P₀ N_{2k}` (cuts.md:105). -/
private lemma nbMat_odd_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (σ : Walks.SlotLabel G d) (k : ℕ) (x y : V) :
    SCTransport.nbMat G d (2 * k + 1) x y ≤
      (((d : ℝ) + 1) / d) * (SCGen.holdP0 G d * SCTransport.nbMat G d (2 * k)) x y := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  cases k with
  | zero =>
    simp only [Nat.mul_zero, zero_add, SCTransport.nbMat.eq_1, SCTransport.nbMat.eq_2,
      Matrix.mul_one]
    have h0 := SCTransport.holdP0_nonneg G hdeg x y
    have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by rw [one_le_div hdpos]; linarith
    nlinarith
  | succ m =>
    have h0 := nbMat_nonneg hd hdeg σ (2 * m + 1) x y
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have heq2 : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    rw [heq, SCTransport.nbMat.eq_3, heq2]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    calc (d : ℝ)⁻¹ * (((d : ℝ) + 1) *
            (SCGen.holdP0 G d * SCTransport.nbMat G d (2 * (m + 1))) x y -
            SCTransport.nbMat G d (2 * m + 1) x y)
        ≤ (d : ℝ)⁻¹ * (((d : ℝ) + 1) *
            (SCGen.holdP0 G d * SCTransport.nbMat G d (2 * (m + 1))) x y) := by nlinarith
      _ = (((d : ℝ) + 1) / d) *
            (SCGen.holdP0 G d * SCTransport.nbMat G d (2 * (m + 1))) x y := by ring

/-- `A = J C` is doubly stochastic on ports `V × Fin (d + 1)`. -/
private lemma portA_doubly_stoch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (σ : Walks.SlotLabel G d) :
    (∀ p q, 0 ≤ (σ.Jm * Walks.Cd V d) p q) ∧
    (∀ p, ∑ q, (σ.Jm * Walks.Cd V d) p q = 1) ∧
    (∀ q, ∑ p, (σ.Jm * Walks.Cd V d) p q = 1) := by
  have hJ0 : ∀ p q, 0 ≤ σ.Jm p q := Walks.Jm_nonneg_entries σ
  have hC0 : ∀ p q, 0 ≤ Walks.Cd V d p q := Walks.Cd_nonneg_entries (by omega)
  have hJrow : ∀ p, ∑ q, σ.Jm p q = 1 := fun p => by
    have := σ.Jm_mulVec (fun _ => (1 : ℝ)) p
    simpa [Matrix.mulVec, dotProduct] using this
  have hJcol : ∀ q, ∑ p, σ.Jm p q = 1 := fun q => by
    have hJsym : ∀ p, σ.Jm p q = σ.Jm q p := fun p => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun σ.Jm_transpose q) p
    rw [Finset.sum_congr rfl fun p _ => hJsym p]
    exact hJrow q
  have hCrow : ∀ p, ∑ q, Walks.Cd V d p q = 1 := fun p => by
    have h := Walks.Cd_mulVec_eq (V := V) (by omega : 1 ≤ d) (fun _ => (1 : ℝ)) p
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsum : (∑ p' ∈ Finset.univ.erase p.2, (1 : ℝ)) / (d : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp [hd0]
    rw [hsum] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have hCcol : ∀ q, ∑ p, Walks.Cd V d p q = 1 := fun q => by
    have hCsym : ∀ p, Walks.Cd V d p q = Walks.Cd V d q p := fun p => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (Cd_transpose V d) q) p
    rw [Finset.sum_congr rfl fun p _ => hCsym p]
    exact hCrow q
  refine ⟨mat_mul_nonneg hJ0 hC0, fun p => ?_, fun q => ?_⟩
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hCrow, mul_one, hJrow]
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hJcol, one_mul, hCcol]

end p10_unres_aux

open p10_unres_aux in
/-- **[P10-UNRES]** (cuts.md:103-105). -/
theorem p10_unres_proof {d : ℕ} (hd : 2 ≤ d) : P10UnresStmt d := by
  intro s hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set α : ℝ := 1 - 1 / (d : ℝ) with hα_def
  have hα_pos : 0 < α := by
    rw [hα_def, sub_pos, div_lt_one hdpos]; linarith
  have hα_le : α ≤ 1 := by
    rw [hα_def]; linarith [div_nonneg (zero_le_one' ℝ) hdpos.le]
  set β : ℝ := ((d : ℝ) + 1) / d with hβ_def
  have hβ_nonneg : 0 ≤ β := by positivity
  set Cconst : ℝ := (1 + β ^ s) * ((α⁻¹) ^ s * (s / (s - 1)) ^ s) with hCconst
  have hC0 : 0 ≤ Cconst := by
    have hs1 : 0 < s - 1 := by linarith
    have h1 : 0 ≤ β ^ s := Real.rpow_nonneg hβ_nonneg s
    have h2 : 0 ≤ (α⁻¹) ^ s := Real.rpow_nonneg (inv_nonneg.2 hα_pos.le) s
    have h3 : 0 ≤ (s / (s - 1)) ^ s := Real.rpow_nonneg (div_nonneg (by linarith) hs1.le) s
    positivity
  refine ⟨Cconst, hC0, ?_⟩
  intro V _ _ G _ hdeg f J
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨σ⟩ := Walks.exists_slotLabel G d hdeg
  set g : V → ℝ := fun y => |f y| with hg_def
  have hg0 : ∀ y, 0 ≤ g y := fun y => abs_nonneg (f y)
  set h : V × Fin (d + 1) → ℝ := fun q => g q.1 with hh_def
  have hh0 : ∀ q, 0 ≤ h q := fun q => hg0 q.1
  set A := σ.Jm * Walks.Cd V d with hA_def
  obtain ⟨hA0, hArow, hAcol⟩ := portA_doubly_stoch hd σ
  have hAT0 : ∀ p q, 0 ≤ Aᵀ p q := fun p q => hA0 q p
  -- Step 1: maximal inequality on the port chain
  have hmax := SCProb.maximal A hA0 hArow hAcol hs h hh0 J
  set H : V × Fin (d + 1) → ℝ := fun q =>
    (range (J + 1)).sup' nonempty_range_add_one (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) q) with hH_def
  have h0mem : (0 : ℕ) ∈ range (J + 1) := mem_range.2 (Nat.succ_pos J)
  have hH0 : ∀ q, 0 ≤ H q := fun q => by
    refine le_trans (hh0 q) ?_
    have := Finset.le_sup' (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) q) h0mem
    simpa using this
  -- Step 2: even averages dominated by port-averaged `H`
  set Meven : V → ℝ := fun x =>
    (range (J + 1)).sup' nonempty_range_add_one
      (fun k => (SCTransport.nbMat G d (2 * k) *ᵥ g) x) with hMeven_def
  have hMeven0 : ∀ x, 0 ≤ Meven x := fun x => by
    refine le_trans (hg0 x) ?_
    have := Finset.le_sup' (fun k => (SCTransport.nbMat G d (2 * k) *ᵥ g) x) h0mem
    simpa [SCTransport.nbMat.eq_1] using this
  have hMeven_le : ∀ x, Meven x ≤
      α⁻¹ * ((1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), H (x, i)) := by
    intro x
    refine (Finset.sup'_le_iff _ _).2 fun k hk => ?_
    rw [le_inv_mul_iff₀ hα_pos]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, SCTransport.nbMat.eq_1, Matrix.one_mulVec]
      have h1 : α * g x ≤ g x := mul_le_of_le_one_left (hg0 x) hα_le
      have h2 : g x = (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), ((A ^ 0 * Aᵀ ^ 0) *ᵥ h) (x, i) := by
        simp only [pow_zero, Matrix.mul_one, Matrix.one_mulVec, hh_def, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      refine h1.trans (h2.le.trans ?_)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      exact Finset.le_sup' (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) (x, i)) h0mem
    | succ m =>
      rw [nbMat_mulVec_eq_KK hd hdeg σ (by omega : 2 * (m + 1) ≠ 0) g x]
      have hmul : α * ((1 / ((d : ℝ) + 1)) *
          ∑ i : Fin (d + 1), (Walks.KK σ (2 * (m + 1)) *ᵥ h) (x, i)) =
          (1 / ((d : ℝ) + 1)) *
            ∑ i : Fin (d + 1), α * (Walks.KK σ (2 * (m + 1)) *ᵥ h) (x, i) := by
        rw [mul_left_comm, Finset.mul_sum]
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      have hstep : α * (Walks.KK σ (2 * (m + 1)) *ᵥ h) (x, i) ≤
          ((A ^ (m + 1) * Aᵀ ^ (m + 1)) *ᵥ h) (x, i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hh0 q)
        have hid := congrFun (congrFun (portA_pow_identity σ m) (x, i)) q
        simp only [← hA_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hid
        have hrem : 0 ≤ (1 / (d : ℝ)) * (A ^ m * Aᵀ ^ m) (x, i) q :=
          mul_nonneg (by positivity)
            (mat_mul_nonneg (mat_pow_nonneg hA0 m) (mat_pow_nonneg hAT0 m) (x, i) q)
        linarith
      exact hstep.trans (Finset.le_sup' (fun k => ((A ^ k * Aᵀ ^ k) *ᵥ h) (x, i)) hk)
  -- Step 3: `ℓ^s` bound for `Meven` by Jensen on the `d + 1` ports + `SCProb.maximal`
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hMeven_sum : ∑ x, Meven x ^ s ≤
      ((α⁻¹) ^ s * (s / (s - 1)) ^ s) * ∑ x, g x ^ s := by
    have hpt : ∀ x, Meven x ^ s ≤
        (α⁻¹) ^ s * ((1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), H (x, i) ^ s) := by
      intro x
      have havg0 : 0 ≤ (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), H (x, i) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hH0 (x, i))
      have h1 : Meven x ^ s ≤
          (α⁻¹ * ((1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), H (x, i))) ^ s :=
        Real.rpow_le_rpow (hMeven0 x) (hMeven_le x) (by linarith)
      rw [Real.mul_rpow (inv_nonneg.2 hα_pos.le) havg0] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (inv_nonneg.2 hα_pos.le) s))
      have hw : ∑ _i : Fin (d + 1), (1 / ((d : ℝ) + 1)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      have hj := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin (d + 1)))
        (fun _ => 1 / ((d : ℝ) + 1)) (fun i => H (x, i)) (fun _ _ => by positivity) hw
        (fun i _ => hH0 (x, i)) hs.le
      simpa [Finset.mul_sum] using hj
    have hh_sum : ∑ q : V × Fin (d + 1), h q ^ s = ((d : ℝ) + 1) * ∑ x : V, g x ^ s := by
      rw [Fintype.sum_prod_type]
      simp only [hh_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast; rfl
    calc ∑ x, Meven x ^ s
        ≤ ∑ x, (α⁻¹) ^ s * ((1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1), H (x, i) ^ s) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (α⁻¹) ^ s * (1 / ((d : ℝ) + 1)) * ∑ q : V × Fin (d + 1), H q ^ s := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (α⁻¹) ^ s * (1 / ((d : ℝ) + 1)) *
            ((s / (s - 1)) ^ s * ∑ q : V × Fin (d + 1), h q ^ s) := by
          refine mul_le_mul_of_nonneg_left hmax ?_
          exact mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 hα_pos.le) s) (by positivity)
      _ = ((α⁻¹) ^ s * (s / (s - 1)) ^ s) * ∑ x, g x ^ s := by
          rw [hh_sum]; field_simp
  -- Step 4: combine even and odd indices
  set Mall : V → ℝ := fun x =>
    (range (J + 1)).sup' nonempty_range_add_one (fun j => (SCTransport.nbMat G d j *ᵥ g) x)
  have hMall0 : ∀ x, 0 ≤ Mall x := fun x => by
    refine le_trans (hg0 x) ?_
    have := Finset.le_sup' (fun j => (SCTransport.nbMat G d j *ᵥ g) x) h0mem
    simpa [SCTransport.nbMat.eq_1] using this
  have hPMeven0 : ∀ x, 0 ≤ (SCGen.holdP0 G d *ᵥ Meven) x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (SCTransport.holdP0_nonneg G hdeg x y) (hMeven0 y)
  have hMall_le : ∀ x, Mall x ≤ max (Meven x) (β * (SCGen.holdP0 G d *ᵥ Meven) x) := by
    intro x
    refine (Finset.sup'_le_iff _ _).2 fun j hj => ?_
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (mem_range.1 hj)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · have hk : k ∈ range (J + 1) := mem_range.2 (by omega)
      exact (Finset.le_sup' (fun k => (SCTransport.nbMat G d (2 * k) *ᵥ g) x) hk).trans
        (le_max_left _ _)
    · have hk : k ∈ range (J + 1) := mem_range.2 (by omega)
      have hodd : (SCTransport.nbMat G d (2 * k + 1) *ᵥ g) x ≤
          β * (SCGen.holdP0 G d *ᵥ Meven) x := by
        calc (SCTransport.nbMat G d (2 * k + 1) *ᵥ g) x
            = ∑ y, SCTransport.nbMat G d (2 * k + 1) x y * g y := rfl
          _ ≤ ∑ y, (β * (SCGen.holdP0 G d * SCTransport.nbMat G d (2 * k)) x y) * g y :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right (nbMat_odd_le hd hdeg σ k x y) (hg0 y)
          _ = β * ((SCGen.holdP0 G d * SCTransport.nbMat G d (2 * k)) *ᵥ g) x := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          _ = β * (SCGen.holdP0 G d *ᵥ (SCTransport.nbMat G d (2 * k) *ᵥ g)) x := by
              rw [Matrix.mulVec_mulVec]
          _ ≤ β * (SCGen.holdP0 G d *ᵥ Meven) x := by
              refine mul_le_mul_of_nonneg_left ?_ hβ_nonneg
              refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
                (SCTransport.holdP0_nonneg G hdeg x y)
              exact Finset.le_sup' (fun k => (SCTransport.nbMat G d (2 * k) *ᵥ g) y) hk
      exact hodd.trans (le_max_right _ _)
  have hP0_lp : ∑ x, ((SCGen.holdP0 G d *ᵥ Meven) x) ^ s ≤ ∑ x, Meven x ^ s :=
    SCTransport.Q5LAux.holdP0_mulVec_rpow_sum_le G hdeg Meven hMeven0 hs.le
  calc ∑ x, Mall x ^ s
      ≤ ∑ x, (max (Meven x) (β * (SCGen.holdP0 G d *ᵥ Meven) x)) ^ s :=
        Finset.sum_le_sum fun x _ => Real.rpow_le_rpow (hMall0 x) (hMall_le x) (by linarith)
    _ ≤ ∑ x, (Meven x ^ s + (β * (SCGen.holdP0 G d *ᵥ Meven) x) ^ s) :=
        Finset.sum_le_sum fun x _ => SCTransport.Q5LAux.max_rpow_le_add (hMeven0 x)
          (mul_nonneg hβ_nonneg (hPMeven0 x))
    _ = ∑ x, Meven x ^ s + β ^ s * ∑ x, ((SCGen.holdP0 G d *ᵥ Meven) x) ^ s := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Real.mul_rpow hβ_nonneg (hPMeven0 x)
    _ ≤ ∑ x, Meven x ^ s + β ^ s * ∑ x, Meven x ^ s := by
        have hβs : 0 ≤ β ^ s := Real.rpow_nonneg hβ_nonneg s
        gcongr
    _ = (1 + β ^ s) * ∑ x, Meven x ^ s := by ring
    _ ≤ (1 + β ^ s) * (((α⁻¹) ^ s * (s / (s - 1)) ^ s) * ∑ x, g x ^ s) := by
        have h1 : 0 ≤ 1 + β ^ s := add_nonneg zero_le_one (Real.rpow_nonneg hβ_nonneg s)
        exact mul_le_mul_of_nonneg_left hMeven_sum h1
    _ = Cconst * ∑ x, |f x| ^ s := by rw [hCconst, hg_def]; ring

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p10_unres_proof
