import CritFPTAS.SCSparseDefsPlan

/-!
# SPARSE-CORE node [RESTORE] `restore`

Proves `RestoreStmt` (`SCSparseDefsNodes.lean:76`; `proof/sparse.md` §6, `chain.md` (R1)).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset

section

variable {V : Type} [DecidableEq V]

/-- Corner value `F(y_i ← s, y_j ← t)` (`SCSparseN_bilin.lean:24`). -/
private def restore_corner (F : (V → ℂ) → ℂ) (i j : V) (y : V → ℂ) (s t : ℂ) : ℂ :=
  F (Function.update (Function.update y i s) j t)

/-- Bilinear expansion of `F ∂_{ij}F − ∂_iF ∂_jF` (`proof/sparse.md` §6, `SCSparseN_bilin.lean:27`). -/
private lemma restore_bilin_expand (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) :
    F y * d2Part F i j y - dPart F i y * dPart F j y =
      restore_corner F i j y 0 0 * restore_corner F i j y 1 1 -
        restore_corner F i j y 1 0 * restore_corner F i j y 0 1 := by
  have aff := hF.2
  have hc : ∀ (z : V → ℂ) (s t : ℂ),
      Function.update (Function.update z j t) i s = Function.update (Function.update z i s) j t :=
    fun z s t => Function.update_comm hij.symm t s z
  have hFj : ∀ s : ℂ, F (Function.update y i s) =
      restore_corner F i j y s 0 +
        y j * (restore_corner F i j y s 1 - restore_corner F i j y s 0) := by
    intro s
    have h := aff j hj (Function.update y i s)
    rw [Function.update_of_ne hij.symm] at h
    rw [h]; rfl
  have hFi : ∀ t : ℂ, F (Function.update y j t) =
      restore_corner F i j y 0 t +
        y i * (restore_corner F i j y 1 t - restore_corner F i j y 0 t) := by
    intro t
    have h := aff i hi (Function.update y j t)
    rw [Function.update_of_ne hij] at h
    rw [h]
    unfold dPart restore_corner
    rw [hc y 0 t, hc y 1 t]
  have hF0 : F y = F (Function.update y i 0) +
      y i * (F (Function.update y i 1) - F (Function.update y i 0)) := aff i hi y
  have hdi : dPart F i y = F (Function.update y i 1) - F (Function.update y i 0) := rfl
  have hdj : dPart F j y = F (Function.update y j 1) - F (Function.update y j 0) := rfl
  have hd2 : d2Part F i j y =
      (restore_corner F i j y 1 1 - restore_corner F i j y 1 0) -
        (restore_corner F i j y 0 1 - restore_corner F i j y 0 0) := rfl
  rw [hF0, hdi, hdj, hd2, hFj 0, hFj 1, hFi 0, hFi 1]
  ring

/-- `F ∂_{ij}F − ∂_iF ∂_jF` is independent of `y_i, y_j` (`proof/sparse.md` §6). -/
private lemma restore_bilin (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) {y y' : V → ℂ}
    (hyy' : ∀ v, v ≠ i → v ≠ j → y' v = y v) :
    F y * d2Part F i j y - dPart F i y * dPart F j y =
      F y' * d2Part F i j y' - dPart F i y' * dPart F j y' := by
  rw [restore_bilin_expand Y' F hF hi hj hij y, restore_bilin_expand Y' F hF hi hj hij y']
  have hcor : ∀ s t : ℂ, restore_corner F i j y s t = restore_corner F i j y' s t := by
    intro s t
    unfold restore_corner
    congr 1
    funext v
    by_cases hvj : v = j
    · subst hvj; simp
    · by_cases hvi : v = i
      · subst hvi; simp [Function.update_of_ne hvj]
      · simp [Function.update_of_ne hvj, Function.update_of_ne hvi, hyy' v hvi hvj]
  rw [hcor 0 0, hcor 1 1, hcor 1 0, hcor 0 1]

/-- Affine increment in one coordinate `i ∈ Y'`. -/
private lemma restore_F_update (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i : V} (hi : i ∈ Y') (y : V → ℂ) (a : ℂ) :
    F (Function.update y i a) - F y = (a - y i) * dPart F i y := by
  have h1 := hF.2 i hi y
  have h2 := hF.2 i hi (Function.update y i a)
  simp only [Function.update_self, Function.update_idem, dPart] at h1 h2 ⊢
  linear_combination h2 - h1

/-- `dPart F i` does not depend on coordinate `i`. -/
private lemma restore_dPart_update_self (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) (a : ℂ) :
    dPart F i (Function.update y i a) = dPart F i y := by
  simp only [dPart, Function.update_idem]

/-- Changing coordinate `i` scales `gradLog F i` by `F(y)/F(y_i ← a)`. -/
private lemma restore_gradLog_update_self (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) (a : ℂ)
    (hFy : F y ≠ 0) :
    gradLog F i (Function.update y i a) = gradLog F i y * (F y / F (Function.update y i a)) := by
  simp only [gradLog, restore_dPart_update_self]
  rw [div_mul_div_cancel₀ hFy]

/-- Affine increment of `dPart F i` in another coordinate `j ≠ i`. -/
private lemma restore_dPart_update_ne (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) (a : ℂ) :
    dPart F i (Function.update y j a) - dPart F i y = (a - y j) * d2Part F i j y := by
  have h1 := restore_F_update Y' F hF hj (Function.update y i 1) a
  have h0 := restore_F_update Y' F hF hj (Function.update y i 0) a
  rw [Function.update_of_ne hij.symm] at h1 h0
  have hc1 : Function.update (Function.update y j a) i 1 =
      Function.update (Function.update y i 1) j a := Function.update_comm hij.symm a 1 y
  have hc0 : Function.update (Function.update y j a) i 0 =
      Function.update (Function.update y i 0) j a := Function.update_comm hij.symm a 0 y
  rw [dPart, dPart, d2Part, hc1, hc0]
  linear_combination h1 - h0

/-- Exact one-coordinate difference of `gradLog F i` along `j ≠ i`. -/
private lemma restore_gradLog_update_ne (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) (a : ℂ)
    (hFy : F y ≠ 0) (hFya : F (Function.update y j a) ≠ 0) :
    gradLog F i (Function.update y j a) - gradLog F i y =
      (a - y j) * hessLog F i j y * (F y / F (Function.update y j a)) := by
  have hF_eq := restore_F_update Y' F hF hj y a
  have hd_eq := restore_dPart_update_ne Y' F hF hj hij y a
  unfold gradLog hessLog
  rw [if_neg hij]
  field_simp [hFy, hFya]
  linear_combination F y * hd_eq - dPart F i y * hF_eq

/-- `gradLog F i` depends only on coordinates in `Y'`. -/
private lemma restore_gradLog_congr (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    (i : V) {y y' : V → ℂ} (hyy' : ∀ v ∈ Y', y v = y' v) :
    gradLog F i y = gradLog F i y' := by
  have hupd : ∀ c : ℂ, F (Function.update y i c) = F (Function.update y' i c) := fun c =>
    hF.1 _ _ fun v hv => by
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [Function.update_of_ne hvi, hyy' v hv]
  simp only [gradLog, dPart, hF.1 y y' hyy', hupd 1, hupd 0]

/-- Off-diagonal `hessLog` scaling when restoring `y_i, y_j` (`proof/sparse.md` §6). -/
private lemma restore_hessLog_bilin (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) {y y₀ : V → ℂ}
    (hyy0 : ∀ v, v ≠ i → v ≠ j → y₀ v = y v) (hFy : F y ≠ 0) (hFy0 : F y₀ ≠ 0) :
    hessLog F i j y = hessLog F i j y₀ * (F y₀ / F y) ^ 2 := by
  simp only [hessLog, if_neg hij]
  rw [restore_bilin Y' F hF hi hj hij hyy0]
  field_simp [hFy, hFy0]

/-- Real labels in `[0,1]` lie in the `τ`-tube domain. -/
private lemma restore_cl_inDom {Y' : Finset V} {u : V → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) : InDom τ Y' (cl u) := by
  intro i hi
  exact ⟨u i, (hu i hi).1, (hu i hi).2, by simp [cl, hτ.le]⟩

/-- Points in the `τ`-tube are within `1 + τ` of any real label in `[0,1]`. -/
private lemma restore_norm_sub_cl {τ a : ℝ} {z : ℂ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz : z ∈ InterpLog.tube τ) : ‖z - (a : ℂ)‖ ≤ 1 + τ := by
  obtain ⟨x, hx0, hx1, hzx⟩ := hz
  have hxa : ‖(x : ℂ) - (a : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖z - (a : ℂ)‖ = ‖(z - (x : ℂ)) + ((x : ℂ) - (a : ℂ))‖ := by ring_nf
    _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (a : ℂ)‖ := norm_add_le _ _
    _ ≤ τ + 1 := add_le_add hzx hxa
    _ = 1 + τ := add_comm τ 1

/-- Swapping the order of off-diagonal summation on `Y'`. -/
private lemma restore_sum_erase_swap (Y' : Finset V) (f : V → V → ℝ) :
    ∑ i ∈ Y', ∑ j ∈ Y'.erase i, f i j = ∑ j ∈ Y', ∑ i ∈ Y'.erase j, f i j := by
  have h1 : ∀ i ∈ Y', ∑ j ∈ Y'.erase i, f i j = ∑ j ∈ Y', if i = j then 0 else f i j := by
    intro i hi
    rw [← Finset.add_sum_erase _ _ hi, if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.ne_of_mem_erase hj).symm).symm
  have h2 : ∀ j ∈ Y', ∑ i ∈ Y'.erase j, f i j = ∑ i ∈ Y', if i = j then 0 else f i j := by
    intro j hj
    rw [← Finset.add_sum_erase _ _ hj, if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun i hi => (if_neg (Finset.ne_of_mem_erase hi)).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun j hj => (h2 j hj).symm]

/-- Each of seven nonnegative summands is bounded by their sum. -/
private lemma restore_le_sum7 {a1 a2 a3 a4 a5 a6 a7 : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4)
    (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) :
    let S := a1 + a2 + a3 + a4 + a5 + a6 + a7
    a1 ≤ S ∧ a2 ≤ S ∧ a3 ≤ S ∧ a4 ≤ S ∧ a5 ≤ S ∧ a6 ≤ S ∧ a7 ≤ S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **[RESTORE]** (`SCSparseDefsNodes.lean:76`, `proof/sparse.md` §6, `chain.md` (R1)). -/
theorem restore_proof : RestoreStmt := by
  intro τ C₀ hτ hC₀
  let α : ℝ := (C₀ ^ 2 + 1) * (1 + τ) * (1 + C₀)
  let Smax : ℝ := C₀ * (C₀ + (1 + τ) * C₀ ^ 2)
  let β : ℝ := 1 + 2 * α * Smax
  let Cs : ℝ := 2 * C₀ ^ 2 + 4 * (1 + τ) ^ 2 * C₀ ^ 5 * (1 + C₀)
  let Cb' : ℝ := 2 * C₀ * (1 + C₀)
  let C1 : ℝ := Smax ^ 2 + β * C₀
  let C2 : ℝ := (1 + α) * Cs + C₀ + α * Cb'
  let C3 : ℝ := β * C₀ + Smax
  let C4 : ℝ := β ^ 2 * Cb' + Cs
  let C5 : ℝ := β
  let C6 : ℝ := C₀ + (1 + τ) * C₀ ^ 2
  let C7 : ℝ := 2 * β ^ 2 * (1 + C₀)
  let C : ℝ := C1 + C2 + C3 + C4 + C5 + C6 + C7
  have h1τ : 0 ≤ 1 + τ := by linarith only [hτ]
  have hα0 : 0 ≤ α := by positivity
  have hSmax0 : 0 ≤ Smax := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  have hCb'0 : 0 ≤ Cb' := by positivity
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  have hC4 : 0 ≤ C4 := by positivity
  have hC5 : 0 ≤ C5 := hβ0
  have hC6 : 0 ≤ C6 := by positivity
  have hC7 : 0 ≤ C7 := by positivity
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨hC1_le, hC2_le, hC3_le, hC4_le, hC5_le, hC6_le, hC7_le⟩ :=
    restore_le_sum7 hC1 hC2 hC3 hC4 hC5 hC6 hC7
  refine ⟨C, hC0, ?_⟩
  intro V _ Y' F u N K E' Bω hF hFu hu hne hRatio hGrad
    hK0 hKsym hNK hNii hE'0 hE'sym hHess0 hRow0 hB0 hSumE' hSumK2
  let μ : V → ℝ := fun i => ‖gradLog F i (cl u)‖
  let b' : V → ℝ := fun i => ∑ j ∈ Y'.erase i, (K i j + E' i j)
  let s : V → ℝ := fun i => C₀ * (μ i + (1 + τ) * C₀ * b' i)
  let E : V → V → ℝ := fun i j =>
    if i = j then s i ^ 2 else E' i j + α * (s i + s j) * (K i j + E' i j)
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => norm_nonneg _
  have hb'0 : ∀ i, 0 ≤ b' i := fun i =>
    Finset.sum_nonneg fun j _ => add_nonneg (hK0 i j) (hE'0 i j)
  have hs0 : ∀ i, 0 ≤ s i := fun i =>
    mul_nonneg hC₀ (add_nonneg (hμ0 i) (mul_nonneg (mul_nonneg h1τ hC₀) (hb'0 i)))
  have hE0 : ∀ i j, 0 ≤ E i j := by
    intro i j
    dsimp only [E]
    split_ifs
    · exact sq_nonneg _
    · exact add_nonneg (hE'0 i j)
        (mul_nonneg (mul_nonneg hα0 (add_nonneg (hs0 i) (hs0 j)))
          (add_nonneg (hK0 i j) (hE'0 i j)))
  have hclu : InDom τ Y' (cl u) := restore_cl_inDom hτ hu
  have hDiv : ∀ y y' : V → ℂ, InDom τ Y' y → InDom τ Y' y' → ∀ i ∈ Y',
      (∀ v ∈ Y', v ≠ i → y' v = y v) → ‖F y' / F y‖ ≤ C₀ := by
    intro y y' hy hy' i hi hagree
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hne y hy))]
    exact hRatio y y' hy hy' i hi hagree
  have hUpdDom : ∀ {y : V → ℂ}, InDom τ Y' y → ∀ i ∈ Y',
      InDom τ Y' (Function.update y i (cl u i)) := by
    intro y hy i _ v hv
    by_cases hvi : v = i
    · subst hvi; simpa using hclu v hv
    · simpa [Function.update_of_ne hvi] using hy v hv
  -- Step 1: Uniform gradient bound `‖gradLog F i y‖ ≤ s i`.
  have hGrad_le_s : ∀ y, InDom τ Y' y → ∀ i ∈ Y', ‖gradLog F i y‖ ≤ s i := by
    intro y hy i hi
    let mix : Finset V → V → ℂ := fun S v => if v ∈ S then y v else cl u v
    have hmix_dom : ∀ S : Finset V, InDom τ Y' (mix S) := by
      intro S v hv
      dsimp only [mix]
      split_ifs
      · exact hy v hv
      · exact hclu v hv
    have htele : ∀ S : Finset V, S ⊆ Y'.erase i →
        ‖gradLog F i (mix S) - gradLog F i (cl u)‖ ≤
          (1 + τ) * C₀ * ∑ j ∈ S, (K i j + E' i j) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        have hmix0 : mix ∅ = cl u := funext fun v => by simp [mix]
        rw [hmix0, sub_self, norm_zero, Finset.sum_empty, mul_zero]
      | @insert j S hjS ih =>
        intro hsub
        have hj_er : j ∈ Y'.erase i := hsub (Finset.mem_insert_self j S)
        have hS_er : S ⊆ Y'.erase i := Finset.Subset.trans (Finset.subset_insert j S) hsub
        have hjY : j ∈ Y' := Finset.mem_of_mem_erase hj_er
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj_er).symm
        have hiS : i ∉ S := fun h => (Finset.notMem_erase i Y') (hS_er h)
        have hupd : mix (insert j S) = Function.update (mix S) j (y j) := by
          funext v
          by_cases hvj : v = j
          · subst hvj; simp [mix]
          · simp [mix, hvj]
        have hmix_i : mix S i = cl u i := by simp [mix, hiS]
        have hmix_j : mix S j = cl u j := by simp [mix, hjS]
        have hstep_eq : gradLog F i (mix (insert j S)) - gradLog F i (mix S) =
            (y j - mix S j) * hessLog F i j (mix S) *
              (F (mix S) / F (mix (insert j S))) := by
          rw [hupd]
          exact restore_gradLog_update_ne Y' F hF hjY hij (mix S) (y j)
            (hne _ (hmix_dom S)) (hne _ (hupd ▸ hmix_dom (insert j S)))
        have hdiff_y : ‖y j - mix S j‖ ≤ 1 + τ := by
          rw [hmix_j]
          exact restore_norm_sub_cl (hu j hjY).1 (hu j hjY).2 (hy j hjY)
        have hhess : ‖hessLog F i j (mix S)‖ ≤ K i j + E' i j := by
          have h1 := hHess0 i hi j hjY hij (mix S) (hmix_dom S) hmix_i hmix_j
          have h2 : ‖(N i j : ℂ)‖ ≤ K i j := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hNK i j
          calc ‖hessLog F i j (mix S)‖
              = ‖(hessLog F i j (mix S) - (N i j : ℂ)) + (N i j : ℂ)‖ := by ring_nf
            _ ≤ ‖hessLog F i j (mix S) - (N i j : ℂ)‖ + ‖(N i j : ℂ)‖ := norm_add_le _ _
            _ ≤ E' i j + K i j := add_le_add h1 h2
            _ = K i j + E' i j := add_comm _ _
        have hrat : ‖F (mix S) / F (mix (insert j S))‖ ≤ C₀ :=
          hDiv (mix (insert j S)) (mix S) (hmix_dom _) (hmix_dom _) j hjY fun v _ hvj => by
            rw [hupd, Function.update_of_ne hvj]
        have hstep : ‖gradLog F i (mix (insert j S)) - gradLog F i (mix S)‖ ≤
            (1 + τ) * C₀ * (K i j + E' i j) := by
          rw [hstep_eq, norm_mul, norm_mul]
          calc ‖y j - mix S j‖ * ‖hessLog F i j (mix S)‖ *
                ‖F (mix S) / F (mix (insert j S))‖
              ≤ (1 + τ) * (K i j + E' i j) * C₀ :=
                mul_le_mul (mul_le_mul hdiff_y hhess (norm_nonneg _) h1τ)
                  hrat (norm_nonneg _) (mul_nonneg h1τ (add_nonneg (hK0 i j) (hE'0 i j)))
            _ = (1 + τ) * C₀ * (K i j + E' i j) := by ring
        calc ‖gradLog F i (mix (insert j S)) - gradLog F i (cl u)‖
            = ‖(gradLog F i (mix (insert j S)) - gradLog F i (mix S)) +
                (gradLog F i (mix S) - gradLog F i (cl u))‖ := by ring_nf
          _ ≤ ‖gradLog F i (mix (insert j S)) - gradLog F i (mix S)‖ +
                ‖gradLog F i (mix S) - gradLog F i (cl u)‖ := norm_add_le _ _
          _ ≤ (1 + τ) * C₀ * (K i j + E' i j) +
                (1 + τ) * C₀ * ∑ k ∈ S, (K i k + E' i k) := add_le_add hstep (ih hS_er)
          _ = (1 + τ) * C₀ * ∑ k ∈ insert j S, (K i k + E' i k) := by
                rw [Finset.sum_insert hjS]; ring
    let y₁ : V → ℂ := Function.update y i (cl u i)
    have hy₁_dom : InDom τ Y' y₁ := hUpdDom hy i hi
    have hcongr : gradLog F i (mix (Y'.erase i)) = gradLog F i y₁ :=
      restore_gradLog_congr Y' F hF i fun v hv => by
        by_cases hvi : v = i
        · subst hvi; simp [mix, y₁]
        · simp [mix, y₁, Finset.mem_erase.2 ⟨hvi, hv⟩, Function.update_of_ne hvi]
    have hy₁_grad : ‖gradLog F i y₁‖ ≤ μ i + (1 + τ) * C₀ * b' i := by
      have h1 := htele (Y'.erase i) (Finset.Subset.refl _)
      rw [hcongr] at h1
      calc ‖gradLog F i y₁‖
          = ‖(gradLog F i y₁ - gradLog F i (cl u)) + gradLog F i (cl u)‖ := by ring_nf
        _ ≤ ‖gradLog F i y₁ - gradLog F i (cl u)‖ + ‖gradLog F i (cl u)‖ := norm_add_le _ _
        _ ≤ (1 + τ) * C₀ * b' i + μ i := add_le_add h1 le_rfl
        _ = μ i + (1 + τ) * C₀ * b' i := add_comm _ _
    have hrestore_i : gradLog F i y = gradLog F i y₁ * (F y₁ / F y) := by
      have hy_upd : Function.update y₁ i (y i) = y := by
        funext v
        by_cases hvi : v = i
        · subst hvi; simp [y₁]
        · simp [y₁, Function.update_of_ne hvi]
      have h := restore_gradLog_update_self F i y₁ (y i) (hne y₁ hy₁_dom)
      rwa [hy_upd] at h
    have hrat_i : ‖F y₁ / F y‖ ≤ C₀ :=
      hDiv y y₁ hy hy₁_dom i hi fun v _ hvi => Function.update_of_ne hvi _ _
    rw [hrestore_i, norm_mul]
    calc ‖gradLog F i y₁‖ * ‖F y₁ / F y‖
        ≤ (μ i + (1 + τ) * C₀ * b' i) * C₀ :=
          mul_le_mul hy₁_grad hrat_i (norm_nonneg _)
            (add_nonneg (hμ0 i) (mul_nonneg (mul_nonneg h1τ hC₀) (hb'0 i)))
      _ = s i := by dsimp only [s]; ring
  -- Step 2: Uniform bound `s i ≤ Smax` for `i ∈ Y'`.
  have hs_le_max : ∀ i ∈ Y', s i ≤ Smax := by
    intro i hi
    have hμi : μ i ≤ C₀ := hGrad (cl u) hclu i hi
    have hb'i : b' i ≤ C₀ := hRow0 i hi
    dsimp only [s, Smax]
    refine mul_le_mul_of_nonneg_left (add_le_add hμi ?_) hC₀
    calc (1 + τ) * C₀ * b' i ≤ (1 + τ) * C₀ * C₀ :=
          mul_le_mul_of_nonneg_left hb'i (mul_nonneg h1τ hC₀)
      _ = (1 + τ) * C₀ ^ 2 := by ring
  -- Step 3: Restoring `y_i, y_j` in `hessLog F i j y`.
  have hHess_le_E : ∀ y, InDom τ Y' y → ∀ i ∈ Y', ∀ j ∈ Y',
      ‖hessLog F i j y - (N i j : ℂ)‖ ≤ E i j := by
    intro y hy i hi j hj
    by_cases hij : i = j
    · subst hij
      dsimp only [E]
      rw [if_pos rfl, hNii i, Complex.ofReal_zero, sub_zero]
      unfold hessLog
      rw [if_pos rfl, norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGrad_le_s y hy i hi) 2
    · dsimp only [E]
      rw [if_neg hij]
      let y₁ : V → ℂ := Function.update y i (cl u i)
      let y₀ : V → ℂ := Function.update y₁ j (cl u j)
      have hy₁_dom : InDom τ Y' y₁ := hUpdDom hy i hi
      have hy₀_dom : InDom τ Y' y₀ := hUpdDom hy₁_dom j hj
      have hy₀_i : y₀ i = cl u i := by simp [y₀, y₁, Function.update_of_ne hij]
      have hy₀_j : y₀ j = cl u j := by simp [y₀]
      have hFy : F y ≠ 0 := hne y hy
      have hFy₁ : F y₁ ≠ 0 := hne y₁ hy₁_dom
      have hFy₀ : F y₀ ≠ 0 := hne y₀ hy₀_dom
      have hbilin : hessLog F i j y = hessLog F i j y₀ * (F y₀ / F y) ^ 2 :=
        restore_hessLog_bilin Y' F hF hi hj hij
          (fun v hvi hvj => by simp [y₀, y₁, Function.update_of_ne hvj, Function.update_of_ne hvi])
          hFy hFy₀
      have hd1 : F y₁ - F y = (cl u i - y i) * dPart F i y :=
        restore_F_update Y' F hF hi y (cl u i)
      have hd0 : F y₀ - F y₁ = (cl u j - y j) * dPart F j y₁ := by
        have h := restore_F_update Y' F hF hj y₁ (cl u j)
        rwa [show y₁ j = y j from Function.update_of_ne (Ne.symm hij) _ _] at h
      have hsub1 : F y₀ / F y - 1 =
          (cl u i - y i) * gradLog F i y +
            (cl u j - y j) * gradLog F j y₁ * (F y₁ / F y) := by
        unfold gradLog
        rw [mul_assoc, div_mul_div_cancel₀ hFy₁]
        field_simp [hFy]
        linear_combination hd1 + hd0
      have hdi : ‖cl u i - y i‖ ≤ 1 + τ := by
        rw [norm_sub_rev]; exact restore_norm_sub_cl (hu i hi).1 (hu i hi).2 (hy i hi)
      have hdj : ‖cl u j - y j‖ ≤ 1 + τ := by
        rw [norm_sub_rev]; exact restore_norm_sub_cl (hu j hj).1 (hu j hj).2 (hy j hj)
      have hrat1 : ‖F y₁ / F y‖ ≤ C₀ :=
        hDiv y y₁ hy hy₁_dom i hi fun v _ hvi => Function.update_of_ne hvi _ _
      have hrat0 : ‖F y₀ / F y₁‖ ≤ C₀ :=
        hDiv y₁ y₀ hy₁_dom hy₀_dom j hj fun v _ hvj => Function.update_of_ne hvj _ _
      have hnorm_sub1 : ‖F y₀ / F y - 1‖ ≤ (1 + τ) * (1 + C₀) * (s i + s j) := by
        rw [hsub1]
        have ht1 : ‖(cl u i - y i) * gradLog F i y‖ ≤ (1 + τ) * s i := by
          rw [norm_mul]
          exact mul_le_mul hdi (hGrad_le_s y hy i hi) (norm_nonneg _) h1τ
        have ht2 : ‖(cl u j - y j) * gradLog F j y₁ * (F y₁ / F y)‖ ≤
            (1 + τ) * s j * C₀ := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul
            (mul_le_mul hdj (hGrad_le_s y₁ hy₁_dom j hj) (norm_nonneg _) h1τ)
            hrat1 (norm_nonneg _) (mul_nonneg h1τ (hs0 j))
        have h12 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
        have hextra : 0 ≤ (1 + τ) * (C₀ * s i + s j) :=
          mul_nonneg h1τ (add_nonneg (mul_nonneg hC₀ (hs0 i)) (hs0 j))
        have hid : (1 + τ) * (1 + C₀) * (s i + s j) =
            ((1 + τ) * s i + (1 + τ) * s j * C₀) + (1 + τ) * (C₀ * s i + s j) := by ring
        linarith only [h12, hextra, hid]
      have hnorm_add1 : ‖F y₀ / F y + 1‖ ≤ C₀ ^ 2 + 1 := by
        have hfac : F y₀ / F y = (F y₀ / F y₁) * (F y₁ / F y) := by
          field_simp [hFy, hFy₁]
        have hq : ‖F y₀ / F y‖ ≤ C₀ ^ 2 := by
          rw [hfac, norm_mul, sq]
          exact mul_le_mul hrat0 hrat1 (norm_nonneg _) hC₀
        calc ‖F y₀ / F y + 1‖ ≤ ‖F y₀ / F y‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ C₀ ^ 2 + 1 := by simpa using hq
      have hsq_sub : ‖(F y₀ / F y) ^ 2 - 1‖ ≤ α * (s i + s j) := by
        have hfact : (F y₀ / F y) ^ 2 - 1 = (F y₀ / F y + 1) * (F y₀ / F y - 1) := by ring
        rw [hfact, norm_mul]
        calc ‖F y₀ / F y + 1‖ * ‖F y₀ / F y - 1‖
            ≤ (C₀ ^ 2 + 1) * ((1 + τ) * (1 + C₀) * (s i + s j)) :=
              mul_le_mul hnorm_add1 hnorm_sub1 (norm_nonneg _) (add_nonneg (sq_nonneg C₀) zero_le_one)
          _ = α * (s i + s j) := by dsimp only [α]; ring
      have hh0_err : ‖hessLog F i j y₀ - (N i j : ℂ)‖ ≤ E' i j :=
        hHess0 i hi j hj hij y₀ hy₀_dom hy₀_i hy₀_j
      have hh0_norm : ‖hessLog F i j y₀‖ ≤ K i j + E' i j := by
        have hN : ‖(N i j : ℂ)‖ ≤ K i j := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hNK i j
        calc ‖hessLog F i j y₀‖
            = ‖(hessLog F i j y₀ - (N i j : ℂ)) + (N i j : ℂ)‖ := by ring_nf
          _ ≤ ‖hessLog F i j y₀ - (N i j : ℂ)‖ + ‖(N i j : ℂ)‖ := norm_add_le _ _
          _ ≤ E' i j + K i j := add_le_add hh0_err hN
          _ = K i j + E' i j := add_comm _ _
      have hdecomp : hessLog F i j y - (N i j : ℂ) =
          (hessLog F i j y₀ - (N i j : ℂ)) +
            hessLog F i j y₀ * ((F y₀ / F y) ^ 2 - 1) := by
        rw [hbilin]; ring
      rw [hdecomp]
      calc ‖(hessLog F i j y₀ - (N i j : ℂ)) +
              hessLog F i j y₀ * ((F y₀ / F y) ^ 2 - 1)‖
          ≤ ‖hessLog F i j y₀ - (N i j : ℂ)‖ +
              ‖hessLog F i j y₀ * ((F y₀ / F y) ^ 2 - 1)‖ := norm_add_le _ _
        _ = ‖hessLog F i j y₀ - (N i j : ℂ)‖ +
              ‖hessLog F i j y₀‖ * ‖(F y₀ / F y) ^ 2 - 1‖ := by rw [norm_mul]
        _ ≤ E' i j + (K i j + E' i j) * (α * (s i + s j)) :=
            add_le_add hh0_err
              (mul_le_mul hh0_norm hsq_sub (norm_nonneg _) (add_nonneg (hK0 i j) (hE'0 i j)))
        _ = E' i j + α * (s i + s j) * (K i j + E' i j) := by ring
  -- Step 4: Pointwise off-diagonal domination `b_i ≤ β * b'_i`.
  have hb_le : ∀ i ∈ Y', ∑ j ∈ Y'.erase i, (K i j + E i j) ≤ β * b' i := by
    intro i hi
    calc ∑ j ∈ Y'.erase i, (K i j + E i j)
        ≤ ∑ j ∈ Y'.erase i, β * (K i j + E' i j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hjY : j ∈ Y' := Finset.mem_of_mem_erase hj
          dsimp only [E]
          rw [if_neg hij]
          have hsi := hs_le_max i hi
          have hsj := hs_le_max j hjY
          have hKE : 0 ≤ K i j + E' i j := add_nonneg (hK0 i j) (hE'0 i j)
          have hcoeff : 1 + α * (s i + s j) ≤ β := by
            have h1 : α * (s i + s j) ≤ α * (2 * Smax) :=
              mul_le_mul_of_nonneg_left (by linarith only [hsi, hsj]) hα0
            dsimp only [β]; linarith only [h1]
          calc K i j + (E' i j + α * (s i + s j) * (K i j + E' i j))
              = (1 + α * (s i + s j)) * (K i j + E' i j) := by ring
            _ ≤ β * (K i j + E' i j) := mul_le_mul_of_nonneg_right hcoeff hKE
      _ = β * b' i := by rw [← Finset.mul_sum]
  -- Step 5: Square-sum helper for `b'` given a row bound `M` and `K`-square bound `Mk`.
  have hb'_sq_sum : ∀ M Mk : ℝ, 0 ≤ M → (∀ i ∈ Y', b' i ≤ M) →
      (∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2 ≤ Mk * Bω) →
      ∑ i ∈ Y', b' i ^ 2 ≤ 2 * (Mk + M * C₀) * Bω := by
    intro M Mk hM hrowM hKsqM
    have hsplit : ∀ i ∈ Y', b' i ^ 2 ≤
        2 * (∑ j ∈ Y'.erase i, K i j) ^ 2 + 2 * (M * ∑ j ∈ Y'.erase i, E' i j) := by
      intro i hi
      let ki := ∑ j ∈ Y'.erase i, K i j
      let ei := ∑ j ∈ Y'.erase i, E' i j
      have hb_eq : b' i = ki + ei := by dsimp only [b', ki, ei]; exact Finset.sum_add_distrib
      have he0 : 0 ≤ ei := Finset.sum_nonneg fun j _ => hE'0 i j
      have hk0 : 0 ≤ ki := Finset.sum_nonneg fun j _ => hK0 i j
      have heM : ei ≤ M := by linarith only [hrowM i hi, hb_eq, hk0]
      have he_sq : ei ^ 2 ≤ M * ei := by
        rw [sq]; exact mul_le_mul_of_nonneg_right heM he0
      have h2 : (ki + ei) ^ 2 ≤ 2 * ki ^ 2 + 2 * ei ^ 2 := by
        nlinarith only [sq_nonneg (ki - ei)]
      rw [hb_eq]
      linarith only [h2, he_sq]
    calc ∑ i ∈ Y', b' i ^ 2
        ≤ ∑ i ∈ Y', (2 * (∑ j ∈ Y'.erase i, K i j) ^ 2 +
            2 * (M * ∑ j ∈ Y'.erase i, E' i j)) := Finset.sum_le_sum hsplit
      _ = 2 * (∑ i ∈ Y', (∑ j ∈ Y'.erase i, K i j) ^ 2) +
            2 * M * ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ 2 * (Mk * Bω) + 2 * M * (C₀ * Bω) :=
          add_le_add (mul_le_mul_of_nonneg_left hKsqM (by norm_num))
            (mul_le_mul_of_nonneg_left hSumE' (mul_nonneg (by norm_num) hM))
      _ = 2 * (Mk + M * C₀) * Bω := by ring
  have hsum_b'2 : ∑ i ∈ Y', b' i ^ 2 ≤ Cb' * Bω := by
    have h := hb'_sq_sum C₀ C₀ hC₀ hRow0 hSumK2
    convert h using 1
    dsimp only [Cb']; ring
  -- Step 6: `∑ s_i^2 ≤ Cs * A`.
  let A : ℝ := Bω + ∑ i ∈ Y', μ i ^ 2
  have hsumμ0 : 0 ≤ ∑ i ∈ Y', μ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 ≤ A := add_nonneg hB0 hsumμ0
  have hBA : Bω ≤ A := le_add_of_nonneg_right hsumμ0
  have hμA : ∑ i ∈ Y', μ i ^ 2 ≤ A := le_add_of_nonneg_left hB0
  have hsum_s2 : ∑ i ∈ Y', s i ^ 2 ≤ Cs * A := by
    have hpt : ∀ i ∈ Y', s i ^ 2 ≤
        2 * C₀ ^ 2 * μ i ^ 2 + 2 * (1 + τ) ^ 2 * C₀ ^ 4 * b' i ^ 2 := by
      intro i _
      have h2 : (μ i + (1 + τ) * C₀ * b' i) ^ 2 ≤
          2 * μ i ^ 2 + 2 * ((1 + τ) * C₀ * b' i) ^ 2 := by
        nlinarith only [sq_nonneg (μ i - (1 + τ) * C₀ * b' i)]
      calc s i ^ 2 = C₀ ^ 2 * (μ i + (1 + τ) * C₀ * b' i) ^ 2 := by dsimp only [s]; ring
        _ ≤ C₀ ^ 2 * (2 * μ i ^ 2 + 2 * ((1 + τ) * C₀ * b' i) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg C₀)
        _ = 2 * C₀ ^ 2 * μ i ^ 2 + 2 * (1 + τ) ^ 2 * C₀ ^ 4 * b' i ^ 2 := by ring
    calc ∑ i ∈ Y', s i ^ 2
        ≤ ∑ i ∈ Y', (2 * C₀ ^ 2 * μ i ^ 2 + 2 * (1 + τ) ^ 2 * C₀ ^ 4 * b' i ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * C₀ ^ 2 * (∑ i ∈ Y', μ i ^ 2) +
            2 * (1 + τ) ^ 2 * C₀ ^ 4 * ∑ i ∈ Y', b' i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * C₀ ^ 2 * A + 2 * (1 + τ) ^ 2 * C₀ ^ 4 * (Cb' * A) :=
          add_le_add (mul_le_mul_of_nonneg_left hμA (mul_nonneg (by norm_num) (sq_nonneg C₀)))
            (mul_le_mul_of_nonneg_left (hsum_b'2.trans (mul_le_mul_of_nonneg_left hBA hCb'0))
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (1 + τ))) (pow_nonneg hC₀ 4)))
      _ = Cs * A := by dsimp only [Cs, Cb']; ring
  -- Assemble `S4Shape` and the separated bound.
  refine ⟨E, s, ⟨hE0, ?_, ?_, ?_, hHess_le_E, hGrad_le_s, ?_, ?_⟩, ?_⟩
  · -- `E i j = E j i`
    intro i j
    dsimp only [E]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij), hE'sym i j, hKsym i j, add_comm (s i) (s j)]
  · -- `∀ i ∈ Y', ∑ j ∈ Y', E i j ≤ C`
    intro i hi
    have hsplit : ∑ j ∈ Y', E i j = E i i + ∑ j ∈ Y'.erase i, E i j :=
      (Finset.add_sum_erase Y' (E i) hi).symm
    have hdiag : E i i ≤ Smax ^ 2 := by
      dsimp only [E]; rw [if_pos rfl]
      exact pow_le_pow_left₀ (hs0 i) (hs_le_max i hi) 2
    have hoff : ∑ j ∈ Y'.erase i, E i j ≤ β * C₀ :=
      calc ∑ j ∈ Y'.erase i, E i j
          ≤ ∑ j ∈ Y'.erase i, (K i j + E i j) :=
            Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (hK0 i j)
        _ ≤ β * b' i := hb_le i hi
        _ ≤ β * C₀ := mul_le_mul_of_nonneg_left (hRow0 i hi) hβ0
    calc ∑ j ∈ Y', E i j = E i i + ∑ j ∈ Y'.erase i, E i j := hsplit
      _ ≤ Smax ^ 2 + β * C₀ := add_le_add hdiag hoff
      _ = C1 := rfl
      _ ≤ C := hC1_le
  · -- `∑ i ∈ Y', ∑ j ∈ Y', E i j ≤ C * A`
    have hdiag_split : ∑ i ∈ Y', ∑ j ∈ Y', E i j =
        (∑ i ∈ Y', s i ^ 2) + ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase Y' (E i) hi]
      dsimp only [E]; rw [if_pos rfl]
    have hoff_split : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E i j =
        (∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j) +
          α * ∑ i ∈ Y', ∑ j ∈ Y'.erase i, (s i + s j) * (K i j + E' i j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      dsimp only [E]; rw [if_neg hij]; ring
    have hcross : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, (s i + s j) * (K i j + E' i j) =
        2 * ∑ i ∈ Y', s i * b' i := by
      have h1 : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, (s i + s j) * (K i j + E' i j) =
          (∑ i ∈ Y', ∑ j ∈ Y'.erase i, s i * (K i j + E' i j)) +
            ∑ i ∈ Y', ∑ j ∈ Y'.erase i, s j * (K i j + E' i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have ha : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, s i * (K i j + E' i j) = ∑ i ∈ Y', s i * b' i :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      have hb : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, s j * (K i j + E' i j) = ∑ i ∈ Y', s i * b' i := by
        rw [restore_sum_erase_swap Y' (fun i j => s j * (K i j + E' i j))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hKsym i j, hE'sym i j]
      rw [h1, ha, hb]; ring
    have hamgm : 2 * ∑ i ∈ Y', s i * b' i ≤ (∑ i ∈ Y', s i ^ 2) + ∑ i ∈ Y', b' i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (s i - b' i)]
    have hE'A : ∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j ≤ C₀ * A :=
      hSumE'.trans (mul_le_mul_of_nonneg_left hBA hC₀)
    have hb'2A : ∑ i ∈ Y', b' i ^ 2 ≤ Cb' * A :=
      hsum_b'2.trans (mul_le_mul_of_nonneg_left hBA hCb'0)
    calc ∑ i ∈ Y', ∑ j ∈ Y', E i j
        = (∑ i ∈ Y', s i ^ 2) + (∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j) +
            α * (2 * ∑ i ∈ Y', s i * b' i) := by rw [hdiag_split, hoff_split, hcross]; ring
      _ ≤ (∑ i ∈ Y', s i ^ 2) + (∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j) +
            α * ((∑ i ∈ Y', s i ^ 2) + ∑ i ∈ Y', b' i ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hamgm hα0)
      _ = (1 + α) * (∑ i ∈ Y', s i ^ 2) + (∑ i ∈ Y', ∑ j ∈ Y'.erase i, E' i j) +
            α * (∑ i ∈ Y', b' i ^ 2) := by ring
      _ ≤ (1 + α) * (Cs * A) + C₀ * A + α * (Cb' * A) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hsum_s2 (add_nonneg zero_le_one hα0)) hE'A)
            (mul_le_mul_of_nonneg_left hb'2A hα0)
      _ = C2 * A := by dsimp only [C2]; ring
      _ ≤ C * A := mul_le_mul_of_nonneg_right hC2_le hA0
  · -- `∀ i ∈ Y', b_i + s_i ≤ C`
    intro i hi
    have hbi : ∑ j ∈ Y'.erase i, (K i j + E i j) ≤ β * C₀ :=
      (hb_le i hi).trans (mul_le_mul_of_nonneg_left (hRow0 i hi) hβ0)
    calc (∑ j ∈ Y'.erase i, (K i j + E i j)) + s i
        ≤ β * C₀ + Smax := add_le_add hbi (hs_le_max i hi)
      _ = C3 := rfl
      _ ≤ C := hC3_le
  · -- `∑ i ∈ Y', (b_i^2 + s_i^2) ≤ C * A`
    have hsum_b2 : ∑ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2 ≤ β ^ 2 * Cb' * A := by
      calc ∑ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2
          ≤ ∑ i ∈ Y', (β * b' i) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀
              (Finset.sum_nonneg fun j _ => add_nonneg (hK0 i j) (hE0 i j)) (hb_le i hi) 2
        _ = β ^ 2 * ∑ i ∈ Y', b' i ^ 2 := by
            simp_rw [mul_pow]; rw [← Finset.mul_sum]
        _ ≤ β ^ 2 * (Cb' * A) :=
            mul_le_mul_of_nonneg_left (hsum_b'2.trans (mul_le_mul_of_nonneg_left hBA hCb'0))
              (sq_nonneg β)
        _ = β ^ 2 * Cb' * A := by ring
    rw [Finset.sum_add_distrib]
    calc (∑ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2) + ∑ i ∈ Y', s i ^ 2
        ≤ β ^ 2 * Cb' * A + Cs * A := add_le_add hsum_b2 hsum_s2
      _ = C4 * A := by dsimp only [C4]; ring
      _ ≤ C * A := mul_le_mul_of_nonneg_right hC4_le hA0
  · -- Separated `ε`-bounds (`chain.md` (R1))
    intro ε hε hrowε hKsqε
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      calc ∑ j ∈ Y'.erase i, (K i j + E i j)
          ≤ β * b' i := hb_le i hi
        _ ≤ β * ε := mul_le_mul_of_nonneg_left (hrowε i hi) hβ0
        _ ≤ C * ε := mul_le_mul_of_nonneg_right hC5_le hε
    · intro i hi
      have hb'i : b' i ≤ ε := hrowε i hi
      have hs_eq : s i = C₀ * μ i + (1 + τ) * C₀ ^ 2 * b' i := by dsimp only [s]; ring
      have hstep : C₀ * μ i + (1 + τ) * C₀ ^ 2 * b' i ≤
          C₀ * μ i + (1 + τ) * C₀ ^ 2 * ε :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb'i (mul_nonneg h1τ (sq_nonneg C₀)))
      have hextra : 0 ≤ (1 + τ) * C₀ ^ 2 * μ i + C₀ * ε :=
        add_nonneg (mul_nonneg (mul_nonneg h1τ (sq_nonneg C₀)) (hμ0 i)) (mul_nonneg hC₀ hε)
      have hid : C6 * (μ i + ε) =
          (C₀ * μ i + (1 + τ) * C₀ ^ 2 * ε) + ((1 + τ) * C₀ ^ 2 * μ i + C₀ * ε) := by
        dsimp only [C6]; ring
      have h1 : s i ≤ C6 * (μ i + ε) := by linarith only [hs_eq, hstep, hextra, hid]
      exact h1.trans (mul_le_mul_of_nonneg_right hC6_le (add_nonneg (hμ0 i) hε))
    · have hsum_b'2_ε : ∑ i ∈ Y', b' i ^ 2 ≤ 2 * (1 + C₀) * ε * Bω := by
        have h := hb'_sq_sum ε ε hε hrowε hKsqε
        convert h using 1; ring
      calc ∑ i ∈ Y', (∑ j ∈ Y'.erase i, (K i j + E i j)) ^ 2
          ≤ ∑ i ∈ Y', (β * b' i) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀
              (Finset.sum_nonneg fun j _ => add_nonneg (hK0 i j) (hE0 i j)) (hb_le i hi) 2
        _ = β ^ 2 * ∑ i ∈ Y', b' i ^ 2 := by
            simp_rw [mul_pow]; rw [← Finset.mul_sum]
        _ ≤ β ^ 2 * (2 * (1 + C₀) * ε * Bω) :=
            mul_le_mul_of_nonneg_left hsum_b'2_ε (sq_nonneg β)
        _ ≤ β ^ 2 * (2 * (1 + C₀) * ε * A) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hBA (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one hC₀)) hε))
              (sq_nonneg β)
        _ = C7 * ε * A := by dsimp only [C7]; ring
        _ ≤ C * ε * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC7_le hε) hA0

end

namespace N

/-- **[RESTORE]** `N.restore` (`SCSparseDefsNodes.lean:76`, `PlanSigs.lean:73`). -/
theorem restore (_H_ma_deriv : MADerivStmt) : RestoreStmt :=
  restore_proof

end N

end SCSparse
end CritFPTAS
