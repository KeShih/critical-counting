import CritFPTAS.SCSparseDefsNodes

/-!
# SPARSE-CORE node [S10] `s10_id` (PROVED)

`S10Stmt` (frozen, `SCSparseDefs.lean`): for occupancies `p_0, …, p_m ∈ (0,1)`,
`V(p_0) ∏_{h<m} p_{h+1}/(1−p_h) = √(V(p_0)V(p_m)) ∏_{h<m} k(p_h,p_{h+1})` (sparse.md:150).

Proof: both sides are positive, so it suffices to compare squares; the squared identity
`V(p_m) ∏ p_hp_{h+1}/((1−p_h)(1−p_{h+1})) = V(p_0) ∏ (p_{h+1}/(1−p_h))²` is proved by induction on `m`
(the step is `V(p_{m+1}) q_m / V(p_m) = (p_{m+1}/(1−p_m))²`). Pattern: SC-ARMS [A6] (i).
-/

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SCArms

/-- The squared form of (S10), by induction. -/
theorem s10_sq (m : ℕ) (p : ℕ → ℝ) (hp : ∀ k ≤ m, 0 < p k ∧ p k < 1) :
    ∀ n ≤ m, varB (p n) * ∏ h ∈ range n, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) =
      varB (p 0) * ∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    obtain ⟨h0, h1⟩ := hp n (by omega)
    obtain ⟨h0', h1'⟩ := hp (n + 1) hn
    have hVn : varB (p n) ≠ 0 := by
      unfold varB; exact (mul_pos h0 (by linarith)).ne'
    have hne : (1 : ℝ) - p n ≠ 0 := by linarith
    have hne' : (1 : ℝ) - p (n + 1) ≠ 0 := by linarith
    rw [prod_range_succ, prod_range_succ]
    have hstep : varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))) =
        varB (p n) * (p (n + 1) / (1 - p n)) ^ 2 := by
      unfold varB
      field_simp
    calc varB (p (n + 1)) * ((∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) *
          (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1)))))
        = (varB (p (n + 1)) * (p n * p (n + 1) / ((1 - p n) * (1 - p (n + 1))))) *
            (∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by ring
      _ = (p (n + 1) / (1 - p n)) ^ 2 *
            (varB (p n) * ∏ h ∈ range n, p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) := by
          rw [hstep]; ring
      _ = varB (p 0) * ((∏ h ∈ range n, (p (h + 1) / (1 - p h)) ^ 2) *
            (p (n + 1) / (1 - p n)) ^ 2) := by rw [ih]; ring

/-- **[S10]** (sparse.md:150). -/
theorem s10_id_proof : S10Stmt := by
  intro m p hp
  have hpos : ∀ k ≤ m, 0 < p k ∧ 0 < 1 - p k := fun k hk => ⟨(hp k hk).1, by linarith [(hp k hk).2]⟩
  have hV : ∀ k ≤ m, 0 < varB (p k) := fun k hk => by
    unfold varB; exact mul_pos (hpos k hk).1 (hpos k hk).2
  have hL : 0 ≤ varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) := by
    refine mul_nonneg (hV 0 (Nat.zero_le _)).le (prod_nonneg fun h hh => ?_)
    have hh' := mem_range.1 hh
    exact div_nonneg (hpos (h + 1) (by omega)).1.le (hpos h (by omega)).2.le
  have hR : 0 ≤ Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hq : ∀ h ∈ range m, 0 ≤ p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))) := by
    intro h hh
    have hh' := mem_range.1 hh
    exact div_nonneg (mul_nonneg (hpos h (by omega)).1.le (hpos (h + 1) (by omega)).1.le)
      (mul_nonneg (hpos h (by omega)).2.le (hpos (h + 1) (by omega)).2.le)
  have hsqR : (Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1))) ^ 2 =
      varB (p 0) * (varB (p m) *
        ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1))))) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hV 0 (Nat.zero_le _)).le (hV m le_rfl).le), ← prod_pow]
    rw [show ∏ h ∈ range m, kFac (p h) (p (h + 1)) ^ 2 =
        ∏ h ∈ range m, (p h * p (h + 1) / ((1 - p h) * (1 - p (h + 1)))) from
      prod_congr rfl fun h hh => by rw [kFac, Real.sq_sqrt (hq h hh)]]
    ring
  have hsqL : (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h))) ^ 2 =
      varB (p 0) * (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h)) ^ 2) := by
    rw [mul_pow, prod_pow]; ring
  have heq : (varB (p 0) * ∏ h ∈ range m, (p (h + 1) / (1 - p h))) ^ 2 =
      (Real.sqrt (varB (p 0) * varB (p m)) * ∏ h ∈ range m, kFac (p h) (p (h + 1))) ^ 2 := by
    rw [hsqL, hsqR, s10_sq m p hp m le_rfl]
  exact (sq_eq_sq₀ hL hR).1 heq

end SCSparse
end CritFPTAS
