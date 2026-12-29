import CritFPTAS.BinMatBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The bound `m ≤ 2s`

`intersection.md` §1. With `K_z = W + Vᵀ diag(z) V` and `Σ_z 2^{b(K_z)} ≤ 2^{|β|} 2^s`: if `V[S, L₁]`
and `V[S, L₂]` are nonsingular (`|S| = |L₁| = |L₂| = m`, `L₁ ∩ L₂ = ∅`), then flipping `z` on `S`
changes `K_z[L₁, L₂]` by `V[S, L₁]ᵀ V[S, L₂]`, of rank `m`; so `b(K_z) + b(K_{z'}) ≥ m` for the
flipped `z'`, hence (AM–GM) `2^{b(K_z)} + 2^{b(K_{z'})} ≥ 2 · 2^{m/2}`, and summing,
`2^{m/2} ≤ 2^s`.
-/

namespace CritFPTAS.BinMat

open Matrix Finset

variable {β ρ : Type*} [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ]

/-- AM–GM: `m ≤ a + b` gives `2 · 2^{m/2} ≤ 2^a + 2^b`. -/
private lemma two_mul_rpow_half_le (m a b : ℕ) (h : m ≤ a + b) :
    2 * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  set x : ℝ := (2 : ℝ) ^ ((a : ℝ) / 2) with hx
  set y : ℝ := (2 : ℝ) ^ ((b : ℝ) / 2) with hy
  have hxx : x * x = (2 : ℝ) ^ a := by
    rw [hx, ← Real.rpow_add h2, ← Real.rpow_natCast]; congr 1; ring
  have hyy : y * y = (2 : ℝ) ^ b := by
    rw [hy, ← Real.rpow_add h2, ← Real.rpow_natCast]; congr 1; ring
  have hxy : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ x * y := by
    rw [hx, hy, ← Real.rpow_add h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (m : ℝ) ≤ a + b := by exact_mod_cast h
    linarith
  nlinarith [sq_nonneg (x - y)]

omit [Fintype ρ] [DecidableEq ρ] in
/-- Flipping `z` on `S` changes `K_z[L₁, L₂]` by `V[S, L₁]ᵀ V[S, L₂]`, which has rank `|S|`. -/
private lemma card_le_rank_flip (V : Matrix β ρ (ZMod 2)) (S : Finset β) (L1 L2 : Finset ρ)
    (h1 : S.card = L1.card) (h2 : S.card = L2.card)
    (hi1 : LinearIndependent (ZMod 2) (fun i : S => fun j : L1 => V i j))
    (hi2 : LinearIndependent (ZMod 2) (fun i : S => fun j : L2 => V i j)) :
    S.card ≤ ((Vᵀ * diagonal (fun i => if i ∈ S then (1 : ZMod 2) else 0) * V).submatrix
      (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ)).rank := by
  have c1 : Fintype.card S = Fintype.card L1 := by simp [h1]
  have c2 : Fintype.card S = Fintype.card L2 := by simp [h2]
  let e1 : S ≃ L1 := Fintype.equivOfCardEq c1
  let e2 : S ≃ L2 := Fintype.equivOfCardEq c2
  let Q1 : Matrix S S (ZMod 2) := fun i j => V i (e1 j)
  let Q2 : Matrix S S (ZMod 2) := fun i j => V i (e2 j)
  have hQ1 : IsUnit Q1 := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hi1.map' (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e1).toLinearMap
      (LinearEquiv.ker _)
  have hQ2 : IsUnit Q2 := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hi2.map' (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e2).toLinearMap
      (LinearEquiv.ker _)
  have hU : IsUnit (Q1ᵀ * Q2) := ((Matrix.isUnit_transpose _).mpr hQ1).mul hQ2
  have hEq : ((Vᵀ * diagonal (fun i => if i ∈ S then (1 : ZMod 2) else 0) * V).submatrix
      (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ)).submatrix e1 e2 = Q1ᵀ * Q2 := by
    ext a b
    rw [submatrix_apply, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [show ∑ j, Q1ᵀ a j * Q2 j b = ∑ j : S, V j (e1 a) * V j (e2 b) from rfl]
    simp only [Matrix.mul_diagonal, transpose_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort S]
  rw [← Matrix.rank_submatrix _ e1 e2, hEq, Matrix.rank_of_isUnit _ hU]
  simp

theorem card_le_two_mul_of_sum_le (W : Matrix ρ ρ (ZMod 2)) (V : Matrix β ρ (ZMod 2)) (s : ℝ)
    (hsum : ∑ z : β → ZMod 2, (2 : ℝ) ^ bc (W + Vᵀ * diagonal z * V) ≤
      2 ^ Fintype.card β * (2 : ℝ) ^ s)
    (S : Finset β) (L1 L2 : Finset ρ) (hd : Disjoint L1 L2) (h1 : S.card = L1.card)
    (h2 : S.card = L2.card)
    (hi1 : LinearIndependent (ZMod 2) (fun i : S => fun j : L1 => V i j))
    (hi2 : LinearIndependent (ZMod 2) (fun i : S => fun j : L2 => V i j)) :
    (S.card : ℝ) ≤ 2 * s := by
  set e : β → ZMod 2 := fun i => if i ∈ S then 1 else 0 with he
  set K : (β → ZMod 2) → Matrix ρ ρ (ZMod 2) := fun z => W + Vᵀ * diagonal z * V with hK
  set f : (β → ZMod 2) → ℝ := fun z => (2 : ℝ) ^ bc (K z) with hf
  -- the pair bound
  have hpair : ∀ z, S.card ≤ bc (K z) + bc (K (z + e)) := by
    intro z
    have hdiff : (K (z + e)).submatrix (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ) -
        (K z).submatrix (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ) =
        (Vᵀ * diagonal e * V).submatrix (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ) := by
      change (K (z + e) - K z).submatrix (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ) = _
      congr 1
      simp only [hK]
      rw [show diagonal (z + e) = diagonal z + diagonal e from (diagonal_add z e).symm,
        Matrix.mul_add, Matrix.add_mul]
      abel
    have hr := card_le_rank_flip V S L1 L2 h1 h2 hi1 hi2
    rw [← he, ← hdiff] at hr
    have := rank_sub_le ((K (z + e)).submatrix (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ))
      ((K z).submatrix (Subtype.val : L1 → ρ) (Subtype.val : L2 → ρ))
    have hb1 := rank_cut_le_bc (K z) L1 L2 hd
    have hb2 := rank_cut_le_bc (K (z + e)) L1 L2 hd
    omega
  have hpt : ∀ z, 2 * (2 : ℝ) ^ ((S.card : ℝ) / 2) ≤ f z + f (z + e) := fun z =>
    two_mul_rpow_half_le _ _ _ (hpair z)
  have hflip : ∑ z, f (z + e) = ∑ z, f z := Equiv.sum_comp (Equiv.addRight e) f
  have hcard : (Fintype.card (β → ZMod 2) : ℝ) = 2 ^ Fintype.card β := by
    rw [Fintype.card_fun, ZMod.card]; push_cast; rfl
  have hlow : (2 : ℝ) ^ Fintype.card β * (2 * (2 : ℝ) ^ ((S.card : ℝ) / 2)) ≤ 2 * ∑ z, f z := by
    calc (2 : ℝ) ^ Fintype.card β * (2 * (2 : ℝ) ^ ((S.card : ℝ) / 2))
        = ∑ _z : β → ZMod 2, 2 * (2 : ℝ) ^ ((S.card : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ ≤ ∑ z, (f z + f (z + e)) := Finset.sum_le_sum fun z _ => hpt z
      _ = 2 * ∑ z, f z := by rw [Finset.sum_add_distrib, hflip]; ring
  have hsum' : ∑ z, f z ≤ 2 ^ Fintype.card β * (2 : ℝ) ^ s := hsum
  have hpos : (0 : ℝ) < 2 ^ Fintype.card β := by positivity
  have hle : (2 : ℝ) ^ ((S.card : ℝ) / 2) ≤ (2 : ℝ) ^ s := by
    nlinarith
  rw [Real.rpow_le_rpow_left_iff (by norm_num)] at hle
  linarith

end CritFPTAS.BinMat
