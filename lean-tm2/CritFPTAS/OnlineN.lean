import CritFPTAS.OnlineRank
import CritFPTAS.BinMatDiag
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Growth of `N(M)` along the online revelation

`Nlead D j = #{S ⊆ [j] : det (D + I)[S, S] = 1}` (so `Nlead D k = N(D + I)`), and `zc D j` counts
the nonsingular `S ⊆ [j]` for which `S ∪ {j}` is nonsingular as well. Every nonsingular `S` extends
for exactly one value of the diagonal entry `(j, j)` (the determinant of `(D + I)[S ∪ j]` is affine
in that entry with slope `det (D + I)[S] = 1`, `det_add_diagonal_single`), so the fractions
`z = zc/Nlead` for the two values sum to `1` (`zc_add`), and `Nlead D (j+1) ≥ Nlead D j (1 + z)`.
With `log₂(1 + z) ≥ z` this gives `Σ_{j ∈ O} z_j ≤ log₂ N(D + I)` (`sum_z_le_logb`).
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

variable {k : ℕ}

/-- `#{S ⊆ [j] : det (D + I)[S, S] = 1}`. -/
noncomputable def Nlead (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : ℕ :=
  ((lead k j).powerset.filter (fun S : Finset (Fin k) =>
    ((D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det = 1)).card

/-- The nonsingular `S ⊆ [j]` with `S ∪ {j}` nonsingular. -/
noncomputable def zc (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k) : ℕ :=
  ((lead k j).powerset.filter (fun S : Finset (Fin k) =>
    ((D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det = 1 ∧
    ((D + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
      (Subtype.val : ↥(insert j S) → Fin k)).det = 1)).card

theorem Nlead_zero (D : Matrix (Fin k) (Fin k) (ZMod 2)) : Nlead D 0 = 1 := by
  unfold Nlead
  have h0 : lead k 0 = ∅ := by ext i; simp [lead]
  rw [h0, Finset.powerset_empty, Finset.filter_singleton, if_pos]
  · rfl
  · simp

theorem Nlead_full (D : Matrix (Fin k) (Fin k) (ZMod 2)) : Nlead D k = Npm (D + 1) := by
  unfold Nlead Npm
  have h : lead k k = univ := by ext i; simp [lead]
  rw [h, Finset.powerset_univ]

theorem one_le_Nlead (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : 1 ≤ Nlead D j := by
  unfold Nlead
  apply Finset.card_pos.2
  refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩⟩
  simp

theorem zc_le (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k) : zc D j ≤ Nlead D j := by
  unfold zc Nlead
  apply Finset.card_le_card
  intro S hS
  simp only [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.1⟩

theorem Nlead_le_succ (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) :
    Nlead D j ≤ Nlead D (j + 1) := by
  unfold Nlead
  apply Finset.card_le_card
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans (lead_mono (Nat.le_succ j)), hS.2⟩

theorem Nlead_add_zc_le (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k) :
    Nlead D j + zc D j ≤ Nlead D (j + 1) := by
  classical
  set F1 := (lead k j).powerset.filter (fun S : Finset (Fin k) =>
    ((D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det = 1)
  set G := (lead k j).powerset.filter (fun S : Finset (Fin k) =>
    ((D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det = 1 ∧
    ((D + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
      (Subtype.val : ↥(insert j S) → Fin k)).det = 1)
  set F2 := G.image (insert j)
  have hjS : ∀ S ∈ (lead k j).powerset, j ∉ S := by
    intro S hS hj
    have := mem_lead (Finset.mem_powerset.1 hS hj)
    exact lt_irrefl _ this
  have hinj : Set.InjOn (insert j) (G : Set (Finset (Fin k))) := by
    intro S hS T hT hST
    have hS' : j ∉ S := hjS S (Finset.mem_filter.1 hS).1
    have hT' : j ∉ T := hjS T (Finset.mem_filter.1 hT).1
    rw [← Finset.erase_insert hS', ← Finset.erase_insert hT']
    rw [hST]
  have hF2 : F2.card = zc D j := by
    rw [Finset.card_image_of_injOn hinj]; rfl
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS2
    exact hjS _ (Finset.mem_filter.1 hS1).1 (Finset.mem_insert_self j T)
  have hsub : F1 ∪ F2 ⊆ (lead k (j.val + 1)).powerset.filter (fun S : Finset (Fin k) =>
      ((D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det = 1) := by
    intro S hS
    rcases Finset.mem_union.1 hS with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        ((Finset.mem_powerset.1 h1).trans (lead_mono (Nat.le_succ _))), h2⟩
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, -, h3⟩ := Finset.mem_filter.1 hT
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, h3⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mem_lead_iff]; omega
      · exact lead_mono (Nat.le_succ _) (Finset.mem_powerset.1 h1 hi)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hF2] at this
  exact this

theorem Nlead_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ} (h : AgreeOn j D D') :
    Nlead D j = Nlead D' j := by
  unfold Nlead
  congr 1
  apply Finset.filter_congr
  intro S hS
  have : (D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) =
      (D' + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) := by
    ext a b
    simp only [submatrix_apply, Matrix.add_apply]
    rw [h a b (mem_lead (Finset.mem_powerset.1 hS a.2)) (mem_lead (Finset.mem_powerset.1 hS b.2))]
  rw [this]

theorem zc_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {j : Fin k}
    (h : AgreeOn (j.val + 1) D D') : zc D j = zc D' j := by
  unfold zc
  congr 1
  apply Finset.filter_congr
  intro S hS
  have hS' := Finset.mem_powerset.1 hS
  have e1 : (D + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) =
      (D' + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) := by
    ext a b
    simp only [submatrix_apply, Matrix.add_apply]
    rw [h a b (Nat.lt_succ_of_lt (mem_lead (hS' a.2))) (Nat.lt_succ_of_lt (mem_lead (hS' b.2)))]
  have hins : ∀ x ∈ insert j S, x.val < j.val + 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · exact Nat.lt_succ_of_lt (mem_lead (hS' hx))
  have e2 : (D + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
      (Subtype.val : ↥(insert j S) → Fin k) =
      (D' + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
        (Subtype.val : ↥(insert j S) → Fin k) := by
    ext a b
    simp only [submatrix_apply, Matrix.add_apply]
    rw [h a b (hins a a.2) (hins b b.2)]
  rw [e1, e2]

/-- The two values of the diagonal entry `(j, j)` split the nonsingular `S ⊆ [j]`. -/
theorem zc_add (X0 X1 : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k)
    (hag : ∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → X0 a b = X1 a b) (h0 : X0 j j = 0) (h1 : X1 j j = 1) :
    zc X0 j + zc X1 j = Nlead X0 j := by
  classical
  have hag1 : ∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → (X0 + 1) a b = (X1 + 1) a b := by
    intro a b hab
    simp only [Matrix.add_apply]
    rw [hag a b hab]
  have hjj : (X1 + 1) j j = (X0 + 1) j j + 1 := by
    rw [Matrix.add_apply, Matrix.add_apply, h0, h1, Matrix.one_apply_eq]; decide
  have hjS : ∀ S ∈ (lead k j).powerset, j ∉ S := by
    intro S hS hj
    exact lt_irrefl _ (mem_lead (Finset.mem_powerset.1 hS hj))
  have hS01 : ∀ S ∈ (lead k j).powerset,
      (X1 + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) =
        (X0 + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) := by
    intro S hS
    ext a b
    have ha : (a : Fin k) ≠ j := fun h => hjS S hS (h ▸ a.2)
    exact (hag1 a b (Or.inl ha)).symm
  set G := (lead k j).powerset.filter (fun S : Finset (Fin k) =>
    ((X0 + 1).submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det = 1) with hG
  have hz0 : zc X0 j = (G.filter (fun S : Finset (Fin k) =>
      ((X0 + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
        (Subtype.val : ↥(insert j S) → Fin k)).det = 1)).card := by
    unfold zc; rw [hG, Finset.filter_filter]
  have hz1 : zc X1 j = (G.filter (fun S : Finset (Fin k) =>
      ¬ ((X0 + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
        (Subtype.val : ↥(insert j S) → Fin k)).det = 1)).card := by
    unfold zc; rw [hG, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro S hS
    rw [hS01 S hS, det_insert_flip (X0 + 1) (X1 + 1) j hag1 hjj S (hjS S hS)]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      rw [ha] at hb
      intro hc; rw [hc] at hb; exact absurd hb (by decide)
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      rw [ha]
      rcases zmod2_cases ((X0 + 1).submatrix (Subtype.val : ↥(insert j S) → Fin k)
        (Subtype.val : ↥(insert j S) → Fin k)).det with hc | hc
      · rw [hc]; decide
      · exact absurd hc hb
  rw [hz0, hz1, Finset.card_filter_add_card_filter_not]
  rfl

/-- `Σ_{j ∈ O} z_j ≤ log₂ N(D + I)` with `z_j = zc D j / Nlead D j`. -/
theorem sum_z_le_logb (D : Matrix (Fin k) (Fin k) (ZMod 2)) (O : Finset (Fin k)) :
    ∑ j ∈ O, (zc D j : ℝ) / Nlead D j ≤ Real.logb 2 (Npm (D + 1)) := by
  classical
  have hN : ∀ j : ℕ, (0 : ℝ) < Nlead D j := fun j => by
    have := one_le_Nlead D j; exact_mod_cast this
  have hterm : ∀ j : Fin k, (if j ∈ O then (zc D j : ℝ) / Nlead D j else 0) ≤
      Real.logb 2 (Nlead D (j.val + 1)) - Real.logb 2 (Nlead D j.val) := by
    intro j
    have hmono : (Nlead D j.val : ℝ) ≤ Nlead D (j.val + 1) := by
      exact_mod_cast Nlead_le_succ D j.val
    have hlog : Real.logb 2 (Nlead D j.val) ≤ Real.logb 2 (Nlead D (j.val + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (hN _) hmono
    split_ifs with hj
    · have hNj := hN j.val
      have hz0 : 0 ≤ (zc D j : ℝ) / Nlead D j.val := div_nonneg (Nat.cast_nonneg _) hNj.le
      have hz1 : (zc D j : ℝ) / Nlead D j.val ≤ 1 := by
        rw [div_le_one hNj]; exact_mod_cast zc_le D j
      have hadd : (Nlead D j.val : ℝ) + zc D j ≤ (Nlead D (j.val + 1) : ℝ) := by
        exact_mod_cast Nlead_add_zc_le D j
      have hbern : (2 : ℝ) ^ ((zc D j : ℝ) / Nlead D j.val) ≤ 1 + (zc D j : ℝ) / Nlead D j.val := by
        have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hz0 hz1
        norm_num at this ⊢; linarith
      have key : Real.logb 2 (Nlead D j.val) + (zc D j : ℝ) / Nlead D j.val ≤
          Real.logb 2 (Nlead D (j.val + 1)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (hN _), Real.rpow_add (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hNj]
        calc (Nlead D j.val : ℝ) * 2 ^ ((zc D j : ℝ) / Nlead D j.val)
            ≤ (Nlead D j.val : ℝ) * (1 + (zc D j : ℝ) / Nlead D j.val) :=
              mul_le_mul_of_nonneg_left hbern hNj.le
          _ = (Nlead D j.val : ℝ) + zc D j := by
              rw [mul_add, mul_one, mul_div_cancel₀ _ hNj.ne']
          _ ≤ _ := hadd
      linarith
    · linarith
  calc ∑ j ∈ O, (zc D j : ℝ) / Nlead D j
      = ∑ j : Fin k, (if j ∈ O then (zc D j : ℝ) / Nlead D j else 0) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ j : Fin k, (Real.logb 2 (Nlead D (j.val + 1)) - Real.logb 2 (Nlead D j.val)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = Real.logb 2 (Nlead D k) - Real.logb 2 (Nlead D 0) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun i => Real.logb 2 (Nlead D (i + 1)) - Real.logb 2 (Nlead D i)) k]
        exact Finset.sum_range_sub (fun i => Real.logb 2 (Nlead D i)) k
    _ = Real.logb 2 (Npm (D + 1)) := by
        rw [Nlead_full, Nlead_zero]; simp

end CritFPTAS.Online
