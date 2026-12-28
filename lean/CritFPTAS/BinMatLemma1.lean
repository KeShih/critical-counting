import CritFPTAS.BinMatDiag
import CritFPTAS.BinMatApprox
import CritFPTAS.BinMatVprime
import CritFPTAS.BinMatPair
import CritFPTAS.BinMatDecomp
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma 1 of `intersection.md` (`lem:blocks`), for any finite index type

For symmetric `M` over `𝔽₂`, `D = M + I`, `a = dim ker D`, `s = log₂ N(M) − a`:
`2^a ≤ N(M)` and some block-ones `J` has `rank (D − J) ≤ 90 s`.

Assembly (`intersection.md` §1): `D = U C Uᵀ` (`gram_decomp`); `N(M) = Σ_z ν(K_z)`,
`K_z = C⁻¹ + Vᵀ diag z V` (`Npm_eq_card`, `card_eq_sum_nu`); `ν(K_z) ≥ 2^{b(K_z)}`
(`pow_bc_le_nu`), so `Σ_z 2^{b(K_z)} ≤ 2^a 2^s`; `V'` with `rank (V − V') ≤ 3m`
(`exists_Vprime`) and `m ≤ 2s` (`card_le_two_mul_of_sum_le`); some `z` has `b(K_z) ≤ s`, and
the Gram matrix of `V'` is diagonal, so `b(C⁻¹) ≤ s + 2·3m ≤ 13 s`; `rank (C − I) ≤
rank (C⁻¹ − I) ≤ 6 b(C⁻¹) ≤ 78 s` (`rank_sub_one_le`); finally `J = U' U'ᵀ` with `U' = [I; V']`.
-/

namespace CritFPTAS.BinMat

open Matrix Finset CritFPTAS.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lemma1_gen (M : Matrix ι ι (ZMod 2)) (hM : M.IsSymm) :
    2 ^ nullity (M + 1) ≤ Npm M ∧
      ∃ J : Matrix ι ι (ZMod 2),
        (∃ blk : ι → Option ι, ∀ i j, J i j = if (blk i).isSome ∧ blk i = blk j then 1 else 0) ∧
        ((M + 1 - J).rank : ℝ) ≤ 90 * (Real.logb 2 (Npm M) - nullity (M + 1)) := by
  classical
  set D : Matrix ι ι (ZMod 2) := M + 1 with hDdef
  have h11 : (1 : Matrix ι ι (ZMod 2)) + 1 = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> decide
  have hDs : D.IsSymm := by
    show (M + 1)ᵀ = M + 1
    rw [Matrix.transpose_add, Matrix.transpose_one, hM.eq]
  have hMD : M = D + 1 := by rw [hDdef, add_assoc, h11, add_zero]
  obtain ⟨R, C, U, hRcard, hCdet, hCsymm, hU, hDeq⟩ := gram_decomp D hDs
  set V : Matrix {i // i ∉ R} R (ZMod 2) := U.submatrix (Subtype.val : {i // i ∉ R} → ι) id
    with hVdef
  set W : Matrix R R (ZMod 2) := C⁻¹ with hWdef
  set K : ({i // i ∉ R} → ZMod 2) → Matrix R R (ZMod 2) := fun z => W + Vᵀ * diagonal z * V
    with hKdef
  -- `N(M) = Σ_z ν(K_z)`
  have hN : Npm M = ∑ z, nu (K z) := by
    rw [hMD, Npm_eq_card]
    rw [hDeq]
    exact card_eq_sum_nu C U hCdet hU
  -- `a = |B|`
  have ha : nullity D = Fintype.card {i // i ∉ R} := by
    have h1 := rank_add_nullity D
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hRcard]
    omega
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.2 hCdet
  have hWs : W.IsSymm := by
    show C⁻¹ᵀ = C⁻¹
    rw [Matrix.transpose_nonsing_inv, hCsymm.eq]
  have hKs : ∀ z, (K z).IsSymm := by
    intro z
    show (W + Vᵀ * diagonal z * V)ᵀ = W + Vᵀ * diagonal z * V
    rw [Matrix.transpose_add, hWs.eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hpow : ∀ z, 2 ^ bc (K z) ≤ nu (K z) := fun z => pow_bc_le_nu (K z) (hKs z)
  have hcardz : Fintype.card ({i // i ∉ R} → ZMod 2) = 2 ^ Fintype.card {i // i ∉ R} := by
    rw [Fintype.card_fun, ZMod.card]
  -- part (a)
  have hA : 2 ^ nullity D ≤ Npm M := by
    rw [ha, ← hcardz, hN, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun z _ => le_trans (Nat.one_le_two_pow) (hpow z))
  refine ⟨hA, ?_⟩
  -- the surplus
  set a : ℕ := Fintype.card {i // i ∉ R} with hadef
  set s : ℝ := Real.logb 2 (Npm M) - nullity D with hsdef
  have hNpos : (0 : ℝ) < Npm M := by
    have : 0 < Npm M := lt_of_lt_of_le (Nat.two_pow_pos _) hA
    exact_mod_cast this
  have h2s : (2 : ℝ) ^ (a : ℕ) * (2 : ℝ) ^ s = Npm M := by
    rw [hsdef, ha, Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_logb (by norm_num)
      (by norm_num) hNpos, Real.rpow_natCast]
    field_simp
  have hsum : ∑ z : {i // i ∉ R} → ZMod 2, (2 : ℝ) ^ bc (K z) ≤
      2 ^ Fintype.card {i // i ∉ R} * (2 : ℝ) ^ s := by
    rw [← hadef, h2s, hN, Nat.cast_sum]
    exact Finset.sum_le_sum (fun z _ => by exact_mod_cast hpow z)
  -- `V'` and `m ≤ 2 s`
  obtain ⟨S, L1, L2, V', hd, h1, h2, hi1, hi2, hV', hVrank⟩ := exists_Vprime V
  have hm : (S.card : ℝ) ≤ 2 * s :=
    card_le_two_mul_of_sum_le W V s hsum S L1 L2 hd h1 h2 hi1 hi2
  -- some `z` with `b(K_z) ≤ s`
  obtain ⟨z0, -, hz0⟩ : ∃ z ∈ (univ : Finset ({i // i ∉ R} → ZMod 2)),
      (2 : ℝ) ^ bc (K z) ≤ (2 : ℝ) ^ s := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [Finset.sum_const, Finset.card_univ, hcardz, nsmul_eq_mul]
    push_cast
    exact hsum
  have hbz : (bc (K z0) : ℝ) ≤ s := by
    rw [← Real.rpow_natCast] at hz0
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 hz0
  -- `b(C⁻¹) ≤ 13 s`
  obtain ⟨δ, hδ⟩ := gram_unit_diag V' hV' z0
  have hbW : (bc W : ℝ) ≤ 13 * s := by
    have e1 : W + diagonal δ = K z0 + (V'ᵀ * diagonal z0 * V' - Vᵀ * diagonal z0 * V) := by
      rw [← hδ]; show _ = (W + Vᵀ * diagonal z0 * V) + _; abel
    have hb1 : bc W ≤ bc (K z0) + 2 * (V - V').rank := by
      rw [← bc_add_diagonal W δ, e1]
      refine le_trans (bc_add_le _ _) (Nat.add_le_add_left ?_ _)
      rw [rank_sub_comm]
      exact rank_gram_sub_le V V' (diagonal z0)
    have hb2 : (bc W : ℝ) ≤ bc (K z0) + 2 * (V - V').rank := by exact_mod_cast hb1
    have hb3 : ((V - V').rank : ℝ) ≤ 3 * S.card := by exact_mod_cast hVrank
    linarith
  -- `rank (C − I) ≤ 78 s`
  have hWdet : W.det ≠ 0 := by
    rw [hWdef, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hCdet
  have hC1 : ((C - 1).rank : ℝ) ≤ 78 * s := by
    have e : C - 1 = C * (1 - W) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hWdef, Matrix.mul_nonsing_inv _ hCunit]
    have r1 : (C - 1).rank ≤ (W - 1).rank := by
      rw [e, ← rank_sub_comm 1 W]
      exact Matrix.rank_mul_le_right _ _
    have r2 := rank_sub_one_le W hWdet
    have r3 : ((C - 1).rank : ℝ) ≤ 6 * bc W := by exact_mod_cast le_trans r1 r2
    linarith
  -- the block matrix `J = U' U'ᵀ`
  set U' : Matrix ι R (ZMod 2) := fun i =>
    if h : i ∈ R then Pi.single ⟨i, h⟩ 1 else V' ⟨i, h⟩ with hU'def
  have hU'form : ∀ i, U' i = 0 ∨ ∃ o, U' i = Pi.single o 1 := by
    intro i
    by_cases h : i ∈ R
    · right; exact ⟨⟨i, h⟩, by simp [hU'def, h]⟩
    · have := hV' ⟨i, h⟩
      simpa [hU'def, h] using this
  set J : Matrix ι ι (ZMod 2) := U' * U'ᵀ with hJdef
  have hJ : ∃ blk : ι → Option ι,
      ∀ i j, J i j = if (blk i).isSome ∧ blk i = blk j then 1 else 0 := by
    refine ⟨fun i => if h : ∃ o, U' i = Pi.single o 1 then some (h.choose : ι) else none, ?_⟩
    intro i j
    beta_reduce
    have key : ∀ (o o' : R), (∑ t : R, (Pi.single o (1 : ZMod 2) : R → ZMod 2) t *
        (Pi.single o' (1 : ZMod 2) : R → ZMod 2) t) = if o = o' then 1 else 0 := by
      intro o o'
      rw [Finset.sum_eq_single o]
      · by_cases hoo : o = o'
        · subst hoo; simp
        · simp [hoo]
      · intro t _ ht; simp [Pi.single_apply, ht]
      · simp
    have hJij : J i j = ∑ t : R, U' i t * U' j t := by
      simp [hJdef, Matrix.mul_apply]
    rcases hU'form i with hi | ⟨o, ho⟩
    · have hne : ¬ ∃ o, U' i = Pi.single o 1 := by
        rintro ⟨o, ho⟩
        have := congrFun ho o
        rw [hi] at this
        simp at this
      rw [hJij, dif_neg hne, hi]
      simp
    · have hex : ∃ o, U' i = Pi.single o 1 := ⟨o, ho⟩
      have hch : hex.choose = o := by
        have h3 := hex.choose_spec.symm.trans ho
        by_contra hne
        have h4 := congrFun h3 o
        rw [Pi.single_apply, Pi.single_apply, if_neg (Ne.symm hne), if_pos rfl] at h4
        exact zero_ne_one h4
      rcases hU'form j with hj | ⟨o', ho'⟩
      · have hne : ¬ ∃ o, U' j = Pi.single o 1 := by
          rintro ⟨o, ho⟩
          have := congrFun ho o
          rw [hj] at this
          simp at this
        rw [hJij, dif_pos hex, dif_neg hne, hj]
        simp
      · have hex' : ∃ o, U' j = Pi.single o 1 := ⟨o', ho'⟩
        have hch' : hex'.choose = o' := by
          have h3 := hex'.choose_spec.symm.trans ho'
          by_contra hne
          have h4 := congrFun h3 o'
          rw [Pi.single_apply, Pi.single_apply, if_neg (Ne.symm hne), if_pos rfl] at h4
          exact zero_ne_one h4
        rw [hJij, dif_pos hex, dif_pos hex', hch, hch', ho, ho', key]
        by_cases hoo : o = o'
        · subst hoo; simp
        · rw [if_neg hoo, if_neg]
          rintro ⟨-, h5⟩
          exact hoo (Subtype.ext (Option.some_injective _ h5))
  refine ⟨J, hJ, ?_⟩
  -- `rank (D − J) ≤ 90 s`
  have hUU : (U - U').rank ≤ (V - V').rank := by
    set P : Matrix ι {i // i ∉ R} (ZMod 2) := fun i b => if i = b.1 then 1 else 0 with hPdef
    have e : U - U' = P * (V - V') := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases h : i ∈ R
      · have h0 : ∀ b : {i // i ∉ R}, P i b = 0 := by
          intro b; rw [hPdef]; simp only
          rw [if_neg]; rintro rfl; exact b.2 h
        have hUi : U' i = Pi.single ⟨i, h⟩ 1 := by rw [hU'def]; simp [h]
        simp only [h0, zero_mul, Finset.sum_const_zero, Matrix.sub_apply, hUi]
        have hUij := hU ⟨i, h⟩ j
        simp only at hUij
        rw [hUij, Pi.single_apply]
        by_cases hij : (⟨i, h⟩ : R) = j
        · subst hij; simp
        · rw [if_neg hij, if_neg (fun h' => hij h'.symm)]; simp
      · have hUi : U' i = V' ⟨i, h⟩ := by rw [hU'def]; simp [h]
        rw [Finset.sum_eq_single ⟨i, h⟩]
        · simp [hPdef, hUi, hVdef]
        · intro b _ hb
          rw [hPdef]; simp only
          rw [if_neg (fun h' => hb (Subtype.ext h'.symm)), zero_mul]
        · simp
    rw [e]
    exact Matrix.rank_mul_le_right _ _
  have eDJ : M + 1 - J = U * (C - 1) * Uᵀ + ((U - U') * Uᵀ + U' * (U - U')ᵀ) := by
    rw [← hDdef, hDeq, hJdef, Matrix.transpose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  have r1 : (U * (C - 1) * Uᵀ).rank ≤ (C - 1).rank :=
    le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have r2 : ((U - U') * Uᵀ).rank ≤ (V - V').rank :=
    le_trans (Matrix.rank_mul_le_left _ _) hUU
  have r3 : (U' * (U - U')ᵀ).rank ≤ (V - V').rank := by
    refine le_trans (Matrix.rank_mul_le_right _ _) ?_
    rw [Matrix.rank_transpose]; exact hUU
  have hrank : (M + 1 - J).rank ≤ (C - 1).rank + 2 * (V - V').rank := by
    rw [eDJ]
    refine le_trans (rank_add_le _ _) ?_
    have := rank_add_le ((U - U') * Uᵀ) (U' * (U - U')ᵀ)
    omega
  have hr : ((M + 1 - J).rank : ℝ) ≤ (C - 1).rank + 2 * (V - V').rank := by
    exact_mod_cast hrank
  have hb3 : ((V - V').rank : ℝ) ≤ 3 * S.card := by exact_mod_cast hVrank
  show ((M + 1 - J).rank : ℝ) ≤ 90 * s
  linarith

end CritFPTAS.BinMat
