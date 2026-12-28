import CritFPTAS.SCTransportN_res

/-!
# SC-TRANSPORT-A node [Q5E] `q5_energy`: proof

Statement verbatim the frozen node `SCTransport.q5_energy` (here `q5_energy_proof`). Source:
transport.md §3: "Indeed `P₀Mf ≥ Mf` where `Mf > f`, so `⟨Mf − f, L Mf⟩ ≤ 0`, yielding the energy
bound." Uses the `P₀` facts of `SCTransportN_res` (sorry-free).

Proof: `m = Mf ≥ f`, and `m(x) ≤ max(f(x), (P₀m)(x))` (every `P₀^{k+1} f ≤ P₀ m`), so
`B := ⟨f, Lm⟩ ≥ ⟨m, Lm⟩ = 𝓔(m)`; then `0 ≤ 𝓔(m − f) = 𝓔(m) − 2B + 𝓔(f) ≤ 𝓔(f) − 𝓔(m)`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

/-- **[Q5E]** (proof of the frozen node `q5_energy`). -/
theorem q5_energy_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) : SCGen.energyP0 G d (maxFn G d f) ≤ SCGen.energyP0 G d f := by
  set P := SCGen.holdP0 G d with hP
  set L : Matrix V V ℝ := 1 - P with hL
  have hLT : Lᵀ = L := by rw [hL, Matrix.transpose_sub, Matrix.transpose_one, hP, holdP0_transpose]
  have hE : ∀ a : V → ℝ, SCGen.energyP0 G d a = a ⬝ᵥ (L *ᵥ a) := fun a => rfl
  have hEn : ∀ a : V → ℝ, 0 ≤ SCGen.energyP0 G d a := fun a => by
    rw [SCGen.energyP0_eq]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (sq_nonneg _) (by positivity)
  -- boundedness of the powers: `(P^k f)(x) ≤ max f`
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, ∀ y, f y ≤ Mx := ⟨∑ y, |f y|, fun y =>
    (le_abs_self (f y)).trans (Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (mem_univ y))⟩
  have hpow_le : ∀ k x, ((P ^ k) *ᵥ f) x ≤ Mx := by
    intro k x
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ y, (P ^ k) x y * f y ≤ ∑ y, (P ^ k) x y * Mx :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hMx y)
            (holdP0_pow_nonneg G hdeg k x y)
      _ = Mx := by rw [← Finset.sum_mul, holdP0_pow_rowsum G k x, one_mul]
  have hbdd : ∀ x, BddAbove (Set.range fun k : ℕ => ((P ^ k) *ᵥ f) x) := fun x =>
    ⟨Mx, by rintro _ ⟨k, rfl⟩; exact hpow_le k x⟩
  set m := maxFn G d f with hm
  have hm_ge : ∀ x, f x ≤ m x := by
    intro x
    have h0 := le_ciSup (hbdd x) 0
    have e : ((P ^ 0) *ᵥ f) x = f x := by simp
    rw [e] at h0
    exact h0
  have hPmono : ∀ a b : V → ℝ, (∀ y, a y ≤ b y) → ∀ x, (P *ᵥ a) x ≤ (P *ᵥ b) x := by
    intro a b hab x
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hab y) (holdP0_nonneg G hdeg x y)
  -- `m(x) ≤ max(f(x), (P m)(x))`
  have hm_le : ∀ x, m x ≤ max (f x) ((P *ᵥ m) x) := by
    intro x
    refine ciSup_le fun k => ?_
    cases k with
    | zero => simp
    | succ k =>
      have h1 : ((P ^ (k + 1)) *ᵥ f) x = (P *ᵥ ((P ^ k) *ᵥ f)) x := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [h1]
      refine le_trans ?_ (le_max_right _ _)
      exact hPmono _ _ (fun y => le_ciSup (hbdd y) k) x
  -- `⟨m − f, L m⟩ ≤ 0`
  have hkey : (m - f) ⬝ᵥ (L *ᵥ m) ≤ 0 := by
    simp only [dotProduct]
    refine Finset.sum_nonpos fun x _ => ?_
    have hLm : (L *ᵥ m) x = m x - (P *ᵥ m) x := by
      rw [hL, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [hLm, Pi.sub_apply]
    rcases (hm_ge x).eq_or_lt with h | h
    · rw [← h, sub_self, zero_mul]
    · have : m x ≤ (P *ᵥ m) x := by
        have := hm_le x
        rcases le_max_iff.1 this with h' | h'
        · linarith
        · exact h'
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  -- symmetry of the form
  have hsym : ∀ a b : V → ℝ, a ⬝ᵥ (L *ᵥ b) = b ⬝ᵥ (L *ᵥ a) := by
    intro a b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLT, dotProduct_comm]
  have hexp := hEn (m - f)
  rw [hE (m - f), Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub] at hexp
  rw [sub_dotProduct] at hkey
  rw [hE m, hE f]
  have := hsym m f
  linarith

end SCTransport
end CritFPTAS
