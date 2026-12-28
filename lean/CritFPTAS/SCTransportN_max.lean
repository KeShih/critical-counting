import CritFPTAS.SCTransportN_res

/-!
# SC-TRANSPORT-A node [MAX] `max_principle`: proof

Statement verbatim the frozen node `SCTransport.max_principle` (here `max_principle_proof`).
Source: transport.md §1 (proof of (Q2)): "`R_u 1_{{x∈A: t_x≤u}} ≤ K` everywhere by continuity on the
sources and the maximum principle elsewhere." Uses only [RES] (`SCTransportN_res`, sorry-free).

Proof: `φ = R_s 1_B` solves `(1+s)φ − P₀φ = 1_B`. At a maximum point `x*` outside `B`,
`(1+s)φ(x*) = P₀φ(x*) ≤ φ(x*)` (P₀ stochastic, nonnegative), so `φ(x*) ≤ 0 ≤ K`.
-/

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

/-- **[MAX]** (proof of the frozen node `max_principle`). -/
theorem max_principle_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) (B : Finset V) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ x ∈ B, (resolv G d s *ᵥ ind B) x ≤ K) :
    ∀ x, (resolv G d s *ᵥ ind B) x ≤ K := by
  obtain ⟨-, -, -, -, -, hMS, -⟩ := resolv_basic_proof hd G hdeg hs
  set P := SCGen.holdP0 G d
  set φ : V → ℝ := resolv G d s *ᵥ ind B with hφ
  intro x
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image univ φ ⟨x, mem_univ x⟩
  refine (hx0 x (mem_univ x)).trans ?_
  by_cases hxB : x0 ∈ B
  · exact hB x0 hxB
  · -- the equation at `x0`
    have heq : ((1 + s) • (1 : Matrix V V ℝ) - P) *ᵥ φ = ind B := by
      rw [hφ, Matrix.mulVec_mulVec, hMS, Matrix.one_mulVec]
    have h0 := congrFun heq x0
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h0
    have hind : ind B x0 = 0 := by unfold ind; rw [if_neg hxB]
    rw [hind] at h0
    have hPφ : (P *ᵥ φ) x0 ≤ φ x0 := by
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ y, P x0 y * φ y ≤ ∑ y, P x0 y * φ x0 :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hx0 y (mem_univ y)) (holdP0_nonneg G hdeg x0 y)
        _ = φ x0 := by rw [← Finset.sum_mul, holdP0_rowsum G x0, one_mul]
    have : s * φ x0 ≤ 0 := by linarith
    have : φ x0 ≤ 0 := by
      by_contra h
      have h' : 0 < φ x0 := lt_of_not_ge h
      have := mul_pos hs h'
      linarith
    linarith

end SCTransport
end CritFPTAS
