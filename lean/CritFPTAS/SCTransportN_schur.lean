import CritFPTAS.SCTransportN_res

/-!
# SC-TRANSPORT-A node [SCHUR] `schur_energy`: proof

Statement verbatim the frozen node `SCTransport.schur_energy` (here `schur_energy_proof`). Source:
transport.md §1: "The remaining density `W_u` satisfies `R_u W_u ≤ CK` … Thus Schur's inequality
applied to `W_u^{1/2} R_u W_u^{1/2}` gives `Σ W_u g² ≤ CK(𝓔(g) + u‖g‖²)`." Uses only [RES].

Proof (no square roots): with `M = (1+u)I − P₀ = R_u^{-1}` (symmetric, `gᵀMg = 𝓔(g) + u‖g‖² ≥ 0`),
`φ = Wg` and `ψ = R_u φ`: `ψᵀMg = gᵀMψ = Σ W g² =: X` and `ψᵀMψ = φᵀR_uφ ≤ K'X` by the Schur
test (`ab ≤ (a²+b²)/2` and symmetry of `R_u`). Then `0 ≤ (tψ − g)ᵀM(tψ − g)` at `t = 1/K'`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

/-- **[SCHUR]** (proof of the frozen node `schur_energy`). -/
theorem schur_energy_proof {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {u K' : ℝ}
    (hu : 0 < u) (W : V → ℝ) (hW : ∀ x, 0 ≤ W x) (hRW : ∀ x, (resolv G d u *ᵥ W) x ≤ K')
    (g : V → ℝ) :
    ∑ x, W x * g x ^ 2 ≤ K' * (SCGen.energyP0 G d g + u * ∑ x, g x ^ 2) := by
  obtain ⟨-, hR0, -, hRsym, -, hMR, -⟩ := resolv_basic_proof hd G hdeg hu
  set P := SCGen.holdP0 G d with hP
  set R := resolv G d u with hRdef
  set M : Matrix V V ℝ := (1 + u) • (1 : Matrix V V ℝ) - P with hM
  have hMT : Mᵀ = M := by
    rw [hM, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hP,
      holdP0_transpose]
  have hEn : ∀ a : V → ℝ, 0 ≤ SCGen.energyP0 G d a := fun a => by
    rw [SCGen.energyP0_eq]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (sq_nonneg _) (by positivity)
  have hQ : ∀ a : V → ℝ, a ⬝ᵥ (M *ᵥ a) = SCGen.energyP0 G d a + u * ∑ x, a x ^ 2 := by
    intro a
    have hM' : M = (1 - P) + u • (1 : Matrix V V ℝ) := by
      rw [hM, add_smul, one_smul]; abel
    rw [hM', Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    unfold SCGen.energyP0
    congr 2
    simp only [dotProduct, sq]
  have hQ0 : ∀ a : V → ℝ, 0 ≤ a ⬝ᵥ (M *ᵥ a) := fun a => by
    rw [hQ]; have := hEn a; positivity
  set X := ∑ x, W x * g x ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (sq_nonneg _)
  set φ : V → ℝ := fun x => W x * g x with hφ
  set ψ : V → ℝ := R *ᵥ φ with hψ
  have hMψ : M *ᵥ ψ = φ := by rw [hψ, Matrix.mulVec_mulVec, hMR, Matrix.one_mulVec]
  have hgφ : g ⬝ᵥ φ = X := by
    simp only [dotProduct, hφ, hX]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hψMg : ψ ⬝ᵥ (M *ᵥ g) = X := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMT, hMψ, dotProduct_comm, hgφ]
  have hgMψ : g ⬝ᵥ (M *ᵥ ψ) = X := by rw [hMψ, hgφ]
  -- the Schur test: `φᵀ R φ ≤ K' X`
  have hRWnn : ∀ x, 0 ≤ (R *ᵥ W) x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hR0 x y) (hW y)
  have hSchur : ψ ⬝ᵥ (M *ᵥ ψ) ≤ K' * X := by
    rw [hMψ, dotProduct_comm, hψ]
    have h1 : φ ⬝ᵥ (R *ᵥ φ) = ∑ x, ∑ y, R x y * (W x * g x) * (W y * g y) := by
      simp only [dotProduct, Matrix.mulVec, hφ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∀ x y, R x y * (W x * g x) * (W y * g y) ≤
        R x y * W x * W y * (g x ^ 2 / 2) + R x y * W x * W y * (g y ^ 2 / 2) := by
      intro x y
      have hRWW : 0 ≤ R x y * W x * W y := mul_nonneg (mul_nonneg (hR0 x y) (hW x)) (hW y)
      have : g x * g y ≤ g x ^ 2 / 2 + g y ^ 2 / 2 := by nlinarith [sq_nonneg (g x - g y)]
      calc R x y * (W x * g x) * (W y * g y) = R x y * W x * W y * (g x * g y) := by ring
        _ ≤ R x y * W x * W y * (g x ^ 2 / 2 + g y ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left this hRWW
        _ = _ := by ring
    have h3 : ∑ x, ∑ y, (R x y * W x * W y * (g x ^ 2 / 2) + R x y * W x * W y * (g y ^ 2 / 2)) =
        ∑ x, W x * g x ^ 2 * (R *ᵥ W) x := by
      rw [show (∑ x, ∑ y, (R x y * W x * W y * (g x ^ 2 / 2) + R x y * W x * W y * (g y ^ 2 / 2)))
          = (∑ x, ∑ y, R x y * W x * W y * (g x ^ 2 / 2)) +
            (∑ x, ∑ y, R x y * W x * W y * (g y ^ 2 / 2)) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun x y => R x y * W x * W y * (g y ^ 2 / 2))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hRsym y x]; ring
    have h4 : ∑ x, W x * g x ^ 2 * (R *ᵥ W) x ≤ ∑ x, W x * g x ^ 2 * K' :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hRW x) (mul_nonneg (hW x) (sq_nonneg _))
    rw [h1]
    calc ∑ x, ∑ y, R x y * (W x * g x) * (W y * g y)
        ≤ ∑ x, ∑ y, (R x y * W x * W y * (g x ^ 2 / 2) + R x y * W x * W y * (g y ^ 2 / 2)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h2 x y
      _ = ∑ x, W x * g x ^ 2 * (R *ᵥ W) x := h3
      _ ≤ ∑ x, W x * g x ^ 2 * K' := h4
      _ = K' * X := by rw [hX, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  -- the quadratic expansion `0 ≤ (tψ − g)ᵀ M (tψ − g)`
  have hexp : ∀ t : ℝ, 0 ≤ t ^ 2 * (ψ ⬝ᵥ (M *ᵥ ψ)) - 2 * t * X + g ⬝ᵥ (M *ᵥ g) := by
    intro t
    have h := hQ0 (t • ψ - g)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hψMg, hgMψ] at h
    simp only [smul_eq_mul] at h
    nlinarith
  rw [← hQ g]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : X = 0 := by rw [hX]; exact Finset.sum_of_isEmpty _
    rw [this]
    have : g ⬝ᵥ (M *ᵥ g) = 0 := by simp [dotProduct]
    rw [this, mul_zero]
  · obtain ⟨x0⟩ := hV
    have hK0 : 0 ≤ K' := (hRWnn x0).trans (hRW x0)
    rcases hK0.eq_or_lt with hK | hK
    · -- `K' = 0`: then `X = 0`
      rw [← hK] at hSchur ⊢
      have hψ0 : ψ ⬝ᵥ (M *ᵥ ψ) ≤ 0 := by linarith
      have hgg := hQ0 g
      by_contra hcon
      have hXpos : 0 < X := by
        rcases hX0.eq_or_lt with h | h
        · rw [← h] at hcon; simp at hcon
        · exact h
      have := hexp ((g ⬝ᵥ (M *ᵥ g) + 1) / X)
      have e : 2 * ((g ⬝ᵥ (M *ᵥ g) + 1) / X) * X = 2 * (g ⬝ᵥ (M *ᵥ g) + 1) := by
        field_simp
      nlinarith [sq_nonneg ((g ⬝ᵥ (M *ᵥ g) + 1) / X), hQ0 ψ]
    · have h := hexp (1 / K')
      have hψle : (1 / K') ^ 2 * (ψ ⬝ᵥ (M *ᵥ ψ)) ≤ (1 / K') ^ 2 * (K' * X) :=
        mul_le_mul_of_nonneg_left hSchur (by positivity)
      have e1 : (1 / K') ^ 2 * (K' * X) = X / K' := by field_simp
      have e2 : 2 * (1 / K') * X = 2 * (X / K') := by ring
      rw [e1] at hψle
      rw [e2] at h
      have hle : X / K' ≤ g ⬝ᵥ (M *ᵥ g) := by linarith
      rwa [div_le_iff₀ hK, mul_comm] at hle

end SCTransport
end CritFPTAS
