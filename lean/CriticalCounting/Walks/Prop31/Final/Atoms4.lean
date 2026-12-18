import CriticalCounting.Walks.Prop31.Final.Atoms3
import CriticalCounting.Walks.Prop31.Final.ThirdBd
import CriticalCounting.Walks.Prop31.Final.JMul

/-!
# Walks Prop 3.1, lane L18 (Final): polynomial bounds of the factors of (eq:one), part 4

The bounds `B₁` of `𝒮M²` (eq:M, B4.2.2), `B₂` of `𝒮H^{2/r}` (B4.2.16) and the main part of the
third term (B4.3.4, B4.3.6) are polynomial in `L` (`S = c_S L^{K_S}`, unit input).

## Main statements
`calK_PB`, `B1_le`, `B2_le`, `third_main_le`.
-/

noncomputable section

open Real Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.HardCore.Walk
  CriticalCounting.Walks.Prop31.Predict

variable {d : ℕ} {L : ℝ}

lemma calK_PB (hL : 1 ≤ L) : PB (calK (bf d L)) L ((64 * exp 5 * cbf d ^ 2) ^ 2) 8 := by
  have h := bf_sq_PB (d := d) hL
  unfold PB at h ⊢
  unfold calK
  have h1 : 64 * exp 5 * bf d L ^ 2 ≤ 64 * exp 5 * cbf d ^ 2 * L ^ 4 := by
    have : (0 : ℝ) ≤ 64 * exp 5 := by positivity
    nlinarith
  have h0 : 0 ≤ 64 * exp 5 * bf d L ^ 2 := by positivity
  calc (64 * exp 5 * bf d L ^ 2) ^ 2 ≤ (64 * exp 5 * cbf d ^ 2 * L ^ 4) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = _ := by ring

/-- **`B₁ = (d+1)P_J(S + δ_J Σℓ)`** with `P_J = calK(b) C₈ L^{K₈}`: `≤ 2(d+1)(64e⁵c_b²)² C₈ L^{8+K₈} S`
when `δ_J Σℓ ≤ S`. -/
lemma B1_le {V : Type} [Fintype V] {m : ℕ} {ℓ : Fin m → ℕ} (hL : 1 ≤ L) {C₈ S δJ : ℝ} {K₈ : ℕ}
    (hC₈ : 0 ≤ C₈) (hS : 0 ≤ S) (hδ0 : 0 ≤ δJ) (hδ : δJ * ∑ j, (ℓ j : ℝ) ≤ S) :
    B1 (d := d) (ℓ := ℓ) (calK (bf d L) * C₈ * L ^ K₈ * 1) δJ S ≤
      2 * (d + 1) * (64 * exp 5 * cbf d ^ 2) ^ 2 * C₈ * L ^ (8 + K₈) * S := by
  have h := calK_PB (d := d) hL
  unfold PB at h
  unfold B1
  have hK := calK_nonneg (bf d L)
  have hLK : 0 ≤ L ^ K₈ := pow_nonneg (by linarith) _
  have h1 : calK (bf d L) * C₈ * L ^ K₈ * 1 ≤ (64 * exp 5 * cbf d ^ 2) ^ 2 * C₈ * L ^ (8 + K₈) := by
    rw [mul_one, pow_add]
    calc calK (bf d L) * C₈ * L ^ K₈ ≤ (64 * exp 5 * cbf d ^ 2) ^ 2 * L ^ 8 * C₈ * L ^ K₈ := by
          gcongr
      _ = _ := by ring
  have h2 : S + δJ * ∑ j, (ℓ j : ℝ) ≤ 2 * S := by linarith
  have h3 : 0 ≤ S + δJ * ∑ j, (ℓ j : ℝ) :=
    add_nonneg hS (mul_nonneg hδ0 (sum_nonneg fun j _ => Nat.cast_nonneg _))
  have h0 : 0 ≤ calK (bf d L) * C₈ * L ^ K₈ * 1 := by positivity
  calc ((d : ℝ) + 1) * (calK (bf d L) * C₈ * L ^ K₈ * 1) * (S + δJ * ∑ j, (ℓ j : ℝ))
      ≤ ((d : ℝ) + 1) * ((64 * exp 5 * cbf d ^ 2) ^ 2 * C₈ * L ^ (8 + K₈)) * (2 * S) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h3
          (by positivity)
    _ = _ := by ring

/-- **`B₂`**: `≤ 16 greenPowConst e⁴ L³ S`. -/
lemma B2_le {V : Type} [Fintype V] (hL : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L) {S : ℝ}
    (hS : 0 ≤ S) :
    B2 (V := V) (d := d) (exp 4) S ≤ 16 * greenPowConst d * exp 4 * L ^ 3 * S := by
  unfold B2
  have hL2 := Geom.two_le_L hL
  have hell := Geom.ell_le_L hL
  have hlog := log2_le (n := Fintype.card V) (L := L) (by linarith)
  have hg := (greenPowConst_pos d).le
  have h1 : (((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ)) ≤ 4 * L := by push_cast; linarith
  have h1' : 0 ≤ (((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ)) := Nat.cast_nonneg _
  have h2 : (((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ)) ^ 2 ≤ 16 * L ^ 2 := by nlinarith
  have hel0 := (Geom.ell_pos (Fintype.card V)).le
  calc greenPowConst d * exp 4 * (((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ)) ^ 2 *
        Geom.ell (Fintype.card V) * S
      ≤ greenPowConst d * exp 4 * (16 * L ^ 2) * L * S := by gcongr
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.Final
