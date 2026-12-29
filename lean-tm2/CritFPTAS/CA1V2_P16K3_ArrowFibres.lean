import CritFPTAS.CA1V2_P16K3_ArrowSeries

/-! # Transferring weights to one-block witnesses

Several actual records may have the same dummy forecast. Their prices
are added before invoking the free profile bound.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.ETilt LinkSum
open P12.altCodex
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => plan hd Q ε h
local notation "s₀" => D0.small hd ε
local notation "ν₀" => D0.tube hd ε h
local notation "A₀" => SCAn.A20.a20C (PhiConst2.ε0 (D0.layout hd ε))
local notation "g₀" => D0.gap d (D0.small hd ε)

def inflation (K : ℝ) (k l G : ℕ) :=
  (K * replayUnit d) ^ k *
    Real.exp (2 * s₀ * ((G + (D0.span d s₀ + 2 * g₀ + 4) * k + l + (g₀ + 1) + 1 : ℕ) : ℝ))

def fibrePrice (K F : ℝ) (k l G : ℕ) :=
  A₀ * (ν₀ * (3 * replayUnit d)) ^ k * thetaW d ^ l *
    Real.exp (2 * s₀ * ((G + (D0.span d s₀ + 2 * g₀ + 4) * k + l + (g₀ + 1) + 1 : ℕ) : ℝ)) *
    F * (2 * (K ^ k * Real.exp (-4 * s₀ * G)))

theorem inflation_pos {K : ℝ} (hK : 0 < K) (k l G : ℕ) :
    0 < inflation hd ε K k l G :=
  mul_pos (pow_pos (mul_pos hK (replayUnit_pos d)) _) (Real.exp_pos _)

theorem fibrePrice_le {K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G) :
    fibrePrice hd ε h K F k l G ≤
      routePrice hd Q ε h 1 (Real.exp (-4 * s₀)) (2 * A₀ * F) k l G z *
        inflation hd ε K k l G := by
  have hg : ∑ i, z.2.2.2.1 i = G := by
    simp only [P12.profiles,mem_sigma] at hz
    obtain ⟨_,_,_,_,hm⟩ := hz
    split at hm
    · rename_i he
      exact he.2.2
    · exact (notMem_empty _ hm).elim
  have hprod : ∏ i, (1 : ℝ) * Real.exp (-4 * s₀) ^ (z.2.2.2.1 i) =
      Real.exp (-4 * s₀ * G) := by
    simp only [one_mul,prod_pow_eq_pow_sum,hg]
    rw [← Real.exp_nat_mul,mul_comm]
  let n := 2 * (k - (z.1 + 1)) + 1
  let D := G + (D0.span d s₀ + 2 * (L₀).block.g + 4) * k + l + ((L₀).block.g + 1)
  let E := Real.exp (s₀ / 2 * (D : ℝ) + ν₀ * ((2*k+l+D : ℕ) : ℝ))
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr
    (add_nonneg (mul_nonneg (half_pos (D0.small_pos hd h)).le (Nat.cast_nonneg _))
      (mul_nonneg (D0.tube_pos hd ε h).le (Nat.cast_nonneg _)))
  have ha := a20_pos hd ε h
  have hν := D0.tube_pos hd ε h
  have ht := thetaW_pos hd
  have hr := replayUnit_pos d
  refine le_trans (le_mul_of_one_le_right (show 0 ≤ fibrePrice hd ε h K F k l G by
    unfold fibrePrice; positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (stagePrice_one d) (n := n)) he)) ?_
  unfold routePrice P12.altCodex.scale
  dsimp only
  rw [hprod]
  apply le_of_eq
  unfold fibrePrice inflation
  dsimp only [n,E,D]
  simp only [mul_pow]
  ring

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
