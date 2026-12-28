import CritFPTAS.RD4LDefs

/-!
# Proof of node `z12_hj` (`RD4LN_z12_hj`, sorry-free)

Source: `shortening.md:147`; `SCPhi2Vals.lean:363`.
-/

namespace CritFPTAS.RD4L

open Finset CritFPTAS.SC.Phi

/-- F1 (`shortening.md:147`): `|J_a| ≤ e^{C ℓ_a}` from `ReadCodeOK` and `GraphBallCardIface`. -/
theorem z12_hj_proof (d A R0 ρ0 : ℕ) (hball : GraphBallCardIface d) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u, G.degree u ≤ d + 2)
    (X : Hid3.HidIdx3 V d) (K : PhiConst2) (hX : ReadCodeOK X G A R0 ρ0)
    (hC : Ccode d A R0 ρ0 ≤ K.CZ12) : Vals2.HJ2 K X.toV2 := by
  intro a
  rcases hX with ⟨hℓ1, hdist, hρ, _⟩
  have hℓ : 1 ≤ X.ℓZ a.1 := hℓ1 a.1 a.2
  refine ⟨hℓ, ?_⟩
  set ℓ := X.ℓZ a.1
  let B : Finset V := univ.filter (fun u : V => G.edist (X.rdIss a.1) u ≤ (R0 * ℓ : ℕ))
  have hmaps : ((X.JZ a.1 : Finset ℕ) : Set ℕ).MapsTo X.emIss B := by
    intro j hj
    exact mem_filter.2 ⟨mem_univ _, hdist a.1 a.2 j hj⟩
  have hcard_nat : (X.JZ a.1).card ≤ B.card * ρ0 := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc
      ∑ z ∈ B, ((X.JZ a.1).filter fun j => X.emIss j = z).card
          ≤ ∑ _z ∈ B, ρ0 := sum_le_sum fun z _ => hρ a.1 a.2 z
      _ = B.card * ρ0 := by simp
  have hball_a : (B.card : ℝ) ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ (R0 * ℓ + 1) :=
    hball V G hdeg (X.rdIss a.1) (R0 * ℓ)
  have hcard_real : ((X.JZ a.1).card : ℝ) ≤ ((ρ0 : ℝ) + 1) * ((d : ℝ) + 2) ^ (R0 * ℓ + 1) := by
    have h1 : ((X.JZ a.1).card : ℝ) ≤ (B.card : ℝ) * (ρ0 : ℝ) := by
      exact_mod_cast hcard_nat
    have h2 : (B.card : ℝ) * (ρ0 : ℝ) ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ (R0 * ℓ + 1) * (ρ0 : ℝ) :=
      mul_le_mul_of_nonneg_right hball_a (Nat.cast_nonneg ρ0)
    have h3 : (((d + 1) + 1 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
    have h4 : (ρ0 : ℝ) ≤ (ρ0 : ℝ) + 1 := by linarith
    calc
      ((X.JZ a.1).card : ℝ) ≤ (((d + 1) + 1 : ℕ) : ℝ) ^ (R0 * ℓ + 1) * (ρ0 : ℝ) := h1.trans h2
      _ = (ρ0 : ℝ) * ((d : ℝ) + 2) ^ (R0 * ℓ + 1) := by rw [h3, mul_comm]
      _ ≤ ((ρ0 : ℝ) + 1) * ((d : ℝ) + 2) ^ (R0 * ℓ + 1) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
  have hlogA : 0 ≤ Real.log ((A : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) A])
  have hlogρ : 0 ≤ Real.log ((ρ0 : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ0])
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hℓ_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hexp_eq :
      ((ρ0 : ℝ) + 1) * ((d : ℝ) + 2) ^ (R0 * ℓ + 1) =
        Real.exp (Real.log ((ρ0 : ℝ) + 1) + ((R0 * ℓ + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2)) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hexp_le :
      Real.log ((ρ0 : ℝ) + 1) + ((R0 * ℓ + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) ≤
        K.CZ12 * (ℓ : ℝ) := by
    have hstep :
        Real.log ((ρ0 : ℝ) + 1) + ((R0 * ℓ + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) ≤
          Ccode d A R0 ρ0 * (ℓ : ℝ) := by
      unfold Ccode
      have h1 : 0 ≤ Real.log ((A : ℝ) + 1) * (ℓ : ℝ) := mul_nonneg hlogA (by linarith)
      have h2 : Real.log ((ρ0 : ℝ) + 1) ≤ Real.log ((ρ0 : ℝ) + 1) * (ℓ : ℝ) := by
        nlinarith
      have h3 : ((R0 * ℓ + 1 : ℕ) : ℝ) * Real.log ((d : ℝ) + 2) ≤
          ((R0 : ℝ) + 1) * Real.log ((d : ℝ) + 2) * (ℓ : ℝ) := by
        push_cast
        nlinarith
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right hC (by linarith))
  exact hcard_real.trans (by rw [hexp_eq]; exact Real.exp_le_exp.2 hexp_le)

end CritFPTAS.RD4L
