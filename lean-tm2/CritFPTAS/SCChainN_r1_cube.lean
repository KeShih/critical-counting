import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `r1_cube` (`proof/chain.md:15–41`), fully proved

`(R1)`: uniform cube smallness and Hessian/gradient variation of `log F_ω` on `[0,1]^Y` from `CoreAt`
(`S4Shape`, ratio bound, `ChordFar (m+2)` tails) via the exact multiaffine shift
`hessLog F i j y = (F y₀ / F y)² hessLog F i j y₀` and a coordinate-by-coordinate telescoping of
`gradLog`. Multiaffine calculus is adapted from `SCSparseN_restore.lean`, `Fw` facts from
`SCSparseN_fw_aff.lean` / `SCSparseEmitN_fw_real_pos.lean` (not importable: `*Nodes` dependencies).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset SCSparse SCArms SCClock

section gen

variable {V : Type*} [DecidableEq V]

/-- Corner value `F(y_i ← s, y_j ← t)` (`SCSparseN_restore.lean:24`). -/
private def r1c_corner (F : (V → ℂ) → ℂ) (i j : V) (y : V → ℂ) (s t : ℂ) : ℂ :=
  F (Function.update (Function.update y i s) j t)

/-- Bilinear expansion of `F ∂_{ij}F − ∂_iF ∂_jF` (`SCSparseN_restore.lean:28`). -/
private lemma r1c_bilin_expand (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) :
    F y * d2Part F i j y - dPart F i y * dPart F j y =
      r1c_corner F i j y 0 0 * r1c_corner F i j y 1 1 -
        r1c_corner F i j y 1 0 * r1c_corner F i j y 0 1 := by
  have aff := hF.2
  have hc : ∀ (z : V → ℂ) (s t : ℂ),
      Function.update (Function.update z j t) i s = Function.update (Function.update z i s) j t :=
    fun z s t => Function.update_comm hij.symm t s z
  have hFj : ∀ s : ℂ, F (Function.update y i s) =
      r1c_corner F i j y s 0 +
        y j * (r1c_corner F i j y s 1 - r1c_corner F i j y s 0) := by
    intro s
    have h := aff j hj (Function.update y i s)
    rw [Function.update_of_ne hij.symm] at h
    rw [h]; rfl
  have hFi : ∀ t : ℂ, F (Function.update y j t) =
      r1c_corner F i j y 0 t +
        y i * (r1c_corner F i j y 1 t - r1c_corner F i j y 0 t) := by
    intro t
    have h := aff i hi (Function.update y j t)
    rw [Function.update_of_ne hij] at h
    rw [h]
    unfold dPart r1c_corner
    rw [hc y 0 t, hc y 1 t]
  have hF0 : F y = F (Function.update y i 0) +
      y i * (F (Function.update y i 1) - F (Function.update y i 0)) := aff i hi y
  have hdi : dPart F i y = F (Function.update y i 1) - F (Function.update y i 0) := rfl
  have hdj : dPart F j y = F (Function.update y j 1) - F (Function.update y j 0) := rfl
  have hd2 : d2Part F i j y =
      (r1c_corner F i j y 1 1 - r1c_corner F i j y 1 0) -
        (r1c_corner F i j y 0 1 - r1c_corner F i j y 0 0) := rfl
  rw [hF0, hdi, hdj, hd2, hFj 0, hFj 1, hFi 0, hFi 1]
  ring

/-- `F ∂_{ij}F − ∂_iF ∂_jF` is independent of `y_i, y_j` (`SCSparseN_restore.lean:64`). -/
private lemma r1c_bilin (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) {y y' : V → ℂ}
    (hyy' : ∀ v, v ≠ i → v ≠ j → y' v = y v) :
    F y * d2Part F i j y - dPart F i y * dPart F j y =
      F y' * d2Part F i j y' - dPart F i y' * dPart F j y' := by
  rw [r1c_bilin_expand Y' F hF hi hj hij y, r1c_bilin_expand Y' F hF hi hj hij y']
  have hcor : ∀ s t : ℂ, r1c_corner F i j y s t = r1c_corner F i j y' s t := by
    intro s t
    unfold r1c_corner
    congr 1
    funext v
    by_cases hvj : v = j
    · subst hvj; simp
    · by_cases hvi : v = i
      · subst hvi; simp [Function.update_of_ne hvj]
      · simp [Function.update_of_ne hvj, Function.update_of_ne hvi, hyy' v hvi hvj]
  rw [hcor 0 0, hcor 1 1, hcor 1 0, hcor 0 1]

/-- Affine increment in one coordinate `i ∈ Y'` (`SCSparseN_restore.lean:83`). -/
private lemma r1c_F_update (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i : V} (hi : i ∈ Y') (y : V → ℂ) (a : ℂ) :
    F (Function.update y i a) - F y = (a - y i) * dPart F i y := by
  have h1 := hF.2 i hi y
  have h2 := hF.2 i hi (Function.update y i a)
  simp only [Function.update_self, Function.update_idem, dPart] at h1 h2 ⊢
  linear_combination h2 - h1

/-- `dPart F i` does not depend on coordinate `i` (`SCSparseN_restore.lean:92`). -/
private lemma r1c_dPart_update_self (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) (a : ℂ) :
    dPart F i (Function.update y i a) = dPart F i y := by
  simp only [dPart, Function.update_idem]

/-- Changing coordinate `i` scales `gradLog F i` (`SCSparseN_restore.lean:97`). -/
private lemma r1c_gradLog_update_self (F : (V → ℂ) → ℂ) (i : V) (y : V → ℂ) (a : ℂ)
    (hFy : F y ≠ 0) :
    gradLog F i (Function.update y i a) = gradLog F i y * (F y / F (Function.update y i a)) := by
  simp only [gradLog, r1c_dPart_update_self]
  rw [div_mul_div_cancel₀ hFy]

/-- Affine increment of `dPart F i` in another coordinate (`SCSparseN_restore.lean:104`). -/
private lemma r1c_dPart_update_ne (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) (a : ℂ) :
    dPart F i (Function.update y j a) - dPart F i y = (a - y j) * d2Part F i j y := by
  have h1 := r1c_F_update Y' F hF hj (Function.update y i 1) a
  have h0 := r1c_F_update Y' F hF hj (Function.update y i 0) a
  rw [Function.update_of_ne hij.symm] at h1 h0
  have hc1 : Function.update (Function.update y j a) i 1 =
      Function.update (Function.update y i 1) j a := Function.update_comm hij.symm a 1 y
  have hc0 : Function.update (Function.update y j a) i 0 =
      Function.update (Function.update y i 0) j a := Function.update_comm hij.symm a 0 y
  rw [dPart, dPart, d2Part, hc1, hc0]
  linear_combination h1 - h0

/-- Exact one-coordinate difference of `gradLog F i` along `j ≠ i` (`SCSparseN_restore.lean:118`). -/
private lemma r1c_gradLog_update_ne (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hj : j ∈ Y') (hij : i ≠ j) (y : V → ℂ) (a : ℂ)
    (hFy : F y ≠ 0) (hFya : F (Function.update y j a) ≠ 0) :
    gradLog F i (Function.update y j a) - gradLog F i y =
      (a - y j) * hessLog F i j y * (F y / F (Function.update y j a)) := by
  have hF_eq := r1c_F_update Y' F hF hj y a
  have hd_eq := r1c_dPart_update_ne Y' F hF hj hij y a
  unfold gradLog hessLog
  rw [if_neg hij]
  field_simp [hFy, hFya]
  linear_combination F y * hd_eq - dPart F i y * hF_eq

/-- `gradLog F i` depends only on coordinates in `Y'` (`SCSparseN_restore.lean:131`). -/
private lemma r1c_gradLog_congr (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    (i : V) {y y' : V → ℂ} (hyy' : ∀ v ∈ Y', y v = y' v) :
    gradLog F i y = gradLog F i y' := by
  have hupd : ∀ c : ℂ, F (Function.update y i c) = F (Function.update y' i c) := fun c =>
    hF.1 _ _ fun v hv => by
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [Function.update_of_ne hvi, hyy' v hv]
  simp only [gradLog, dPart, hF.1 y y' hyy', hupd 1, hupd 0]

/-- Off-diagonal `hessLog` scaling when restoring `y_i, y_j` (`SCSparseN_restore.lean:142`). -/
private lemma r1c_hessLog_bilin (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i j : V} (hi : i ∈ Y') (hj : j ∈ Y') (hij : i ≠ j) {y y₀ : V → ℂ}
    (hyy0 : ∀ v, v ≠ i → v ≠ j → y₀ v = y v) (hFy : F y ≠ 0) (hFy0 : F y₀ ≠ 0) :
    hessLog F i j y = hessLog F i j y₀ * (F y₀ / F y) ^ 2 := by
  simp only [hessLog, if_neg hij]
  rw [r1c_bilin Y' F hF hi hj hij hyy0]
  field_simp [hFy, hFy0]

/-- Real labels in `[0,1]` lie in the `τ`-tube domain (`SCSparseN_restore.lean:151`). -/
private lemma r1c_cl_inDom {Y' : Finset V} {u : V → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i ≤ 1) : InDom τ Y' (cl u) := by
  intro i hi
  exact ⟨u i, (hu i hi).1, (hu i hi).2, by simp [cl, hτ.le]⟩

/-- Swapping the order of off-diagonal summation on `Y'` (`SCSparseN_restore.lean:169`). -/
private lemma r1c_sum_erase_swap (Y' : Finset V) (f : V → V → ℝ) :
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

private lemma r1c_d2Part_symm (F : (V → ℂ) → ℂ) {i j : V} (hij : i ≠ j) (y : V → ℂ) :
    d2Part F i j y = d2Part F j i y := by
  unfold d2Part dPart
  rw [Function.update_comm hij 1 1 y, Function.update_comm hij 1 0 y,
      Function.update_comm hij 0 1 y, Function.update_comm hij 0 0 y]
  ring

private lemma r1c_hessLog_symm (F : (V → ℂ) → ℂ) (i j : V) (y : V → ℂ) :
    hessLog F i j y = hessLog F j i y := by
  unfold hessLog
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), r1c_d2Part_symm F hij y, mul_comm (dPart F i y)]


private lemma r1c_cl_update (z : V → ℝ) (i : V) (r : ℝ) :
    cl (Function.update z i r) = Function.update (cl z) i (r : ℂ) := by
  funext v
  by_cases hv : v = i
  · subst hv; simp [cl]
  · simp [cl, Function.update_of_ne hv]

private lemma r1c_ratio_step (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i : V} (hi : i ∈ Y') (z : V → ℂ) (a : ℂ) (hz : F z ≠ 0) :
    F (Function.update z i a) / F z - 1 = (a - z i) * gradLog F i z := by
  have h := r1c_F_update Y' F hF hi z a
  unfold gradLog
  field_simp
  linear_combination h

/-- Complex-number estimate for the two-coordinate ratio `ρ = ρ₁ρ₂`. -/
private lemma r1c_rho_bound (ρ1 ρ2 : ℂ) (C si sj : ℝ) (hC : 0 ≤ C) (hsi : 0 ≤ si) (hsj : 0 ≤ sj)
    (h1 : ‖ρ1‖ ≤ C) (h2 : ‖ρ2‖ ≤ C) (h1' : ‖ρ1 - 1‖ ≤ si) (h2' : ‖ρ2 - 1‖ ≤ sj) :
    ‖(ρ1 * ρ2) ^ 2‖ ≤ (1 + C) ^ 4 ∧ ‖(ρ1 * ρ2) ^ 2 - 1‖ ≤ (1 + C) ^ 4 * (si + sj) := by
  have hρ : ‖ρ1 * ρ2‖ ≤ C * C := by
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) hC
  have hρ1 : ‖ρ1 * ρ2 - 1‖ ≤ (1 + C) * (si + sj) := by
    have : ρ1 * ρ2 - 1 = ρ1 * (ρ2 - 1) + (ρ1 - 1) := by ring
    rw [this]
    calc ‖ρ1 * (ρ2 - 1) + (ρ1 - 1)‖ ≤ ‖ρ1 * (ρ2 - 1)‖ + ‖ρ1 - 1‖ := norm_add_le _ _
      _ ≤ C * sj + si := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul h1 h2' (norm_nonneg _) hC) h1'
      _ ≤ (1 + C) * (si + sj) := by nlinarith [mul_nonneg hC hsi, mul_nonneg hC hsj]
  have hC1 : 1 ≤ 1 + C := by linarith
  constructor
  · rw [norm_pow]
    calc ‖ρ1 * ρ2‖ ^ 2 ≤ (C * C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ 2
      _ ≤ (1 + C) ^ 4 := by
        have : C * C ≤ (1 + C) ^ 2 := by nlinarith
        calc (C * C) ^ 2 ≤ ((1 + C) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = (1 + C) ^ 4 := by ring
  · have hfac : (ρ1 * ρ2) ^ 2 - 1 = (ρ1 * ρ2 - 1) * (ρ1 * ρ2 + 1) := by ring
    rw [hfac, norm_mul]
    have hp : ‖ρ1 * ρ2 + 1‖ ≤ C * C + 1 := by
      calc ‖ρ1 * ρ2 + 1‖ ≤ ‖ρ1 * ρ2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ C * C + 1 := by rw [norm_one]; linarith
    calc ‖ρ1 * ρ2 - 1‖ * ‖ρ1 * ρ2 + 1‖ ≤ ((1 + C) * (si + sj)) * (C * C + 1) :=
          mul_le_mul hρ1 hp (norm_nonneg _) (by positivity)
      _ ≤ (1 + C) ^ 4 * (si + sj) := by
        have hs : 0 ≤ si + sj := by linarith
        have : (1 + C) * (C * C + 1) ≤ (1 + C) ^ 4 := by nlinarith [sq_nonneg C, pow_nonneg hC 3]
        calc ((1 + C) * (si + sj)) * (C * C + 1) = ((1 + C) * (C * C + 1)) * (si + sj) := by ring
          _ ≤ (1 + C) ^ 4 * (si + sj) := mul_le_mul_of_nonneg_right this hs


/-- Hypotheses of the abstract cube-variation estimate (`proof/chain.md:15–41`). -/
private structure R1Data {V : Type*} [DecidableEq V] (Y : Finset V) (F : (V → ℂ) → ℂ)
    (u : V → ℝ) (τ C : ℝ) (s : V → ℝ) (Ev : V → V → ℝ) : Prop where
  hτ : 0 < τ
  hC : 0 ≤ C
  hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1
  hMA : IsMultiAffine Y F
  hne : ∀ y, InDom τ Y y → F y ≠ 0
  hrat : ∀ y y' : V → ℂ, InDom τ Y y → InDom τ Y y' → ∀ i ∈ Y,
    (∀ v ∈ Y, v ≠ i → y' v = y v) → ‖F y'‖ ≤ C * ‖F y‖
  hs : ∀ y, InDom τ Y y → ∀ i ∈ Y, ‖gradLog F i y‖ ≤ s i
  hEv0 : ∀ i j, 0 ≤ Ev i j
  hEv : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → ∀ y, InDom τ Y y → y i = cl u i → y j = cl u j →
    ‖hessLog F i j y - hessLog F i j (cl u)‖ ≤ Ev i j

private lemma r1c_cube_update {Y : Finset V} {y : V → ℝ} (hy : ∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1)
    (i : V) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) :
    ∀ v ∈ Y, 0 ≤ Function.update y i r v ∧ Function.update y i r v ≤ 1 := by
  intro v hv
  by_cases hvi : v = i
  · subst hvi; simpa using hr
  · simpa [Function.update_of_ne hvi] using hy v hv

private lemma r1c_s_nonneg {Y : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {τ C : ℝ}
    {s : V → ℝ} {Ev : V → V → ℝ} (D : R1Data Y F u τ C s Ev) {i : V} (hi : i ∈ Y) : 0 ≤ s i :=
  (norm_nonneg _).trans (D.hs _ (r1c_cl_inDom D.hτ D.hu) i hi)

private lemma r1c_ratio_norm {a b : ℂ} {C : ℝ} (hb : b ≠ 0) (h : ‖a‖ ≤ C * ‖b‖) :
    ‖a / b‖ ≤ C := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hb)]; exact h

private lemma r1c_off_var {Y : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {τ C : ℝ}
    {s : V → ℝ} {Ev : V → V → ℝ} (D : R1Data Y F u τ C s Ev)
    {y : V → ℝ} (hy : ∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1)
    {i j : V} (hi : i ∈ Y) (hj : j ∈ Y) (hij : i ≠ j) :
    ‖hessLog F i j (cl y) - hessLog F i j (cl u)‖ ≤
      (1 + C) ^ 4 * (Ev i j + (s i + s j) * ‖hessLog F i j (cl u)‖) := by
  have hui := D.hu i hi
  have huj := D.hu j hj
  have hy1 := r1c_cube_update hy i hui
  have hy2 := r1c_cube_update hy1 j huj
  set y1 := Function.update y i (u i) with hy1def
  set y2 := Function.update y1 j (u j) with hy2def
  have hz := r1c_cl_inDom D.hτ hy
  have hz1 := r1c_cl_inDom D.hτ hy1
  have hz2 := r1c_cl_inDom D.hτ hy2
  have e1 : cl y1 = Function.update (cl y) i (u i : ℂ) := r1c_cl_update y i (u i)
  have e2 : cl y2 = Function.update (cl y1) j (u j : ℂ) := r1c_cl_update y1 j (u j)
  have hFz := D.hne _ hz
  have hFz1 := D.hne _ hz1
  have hFz2 := D.hne _ hz2
  have hsi : 0 ≤ s i := (norm_nonneg _).trans (D.hs _ hz i hi)
  have hsj : 0 ≤ s j := (norm_nonneg _).trans (D.hs _ hz j hj)
  have hnu : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → ‖(a : ℂ) - (b : ℂ)‖ ≤ 1 := by
    intro a b ha0 ha1 hb0 hb1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- first step
  have hρ1' : ‖F (cl y1) / F (cl y) - 1‖ ≤ s i := by
    rw [e1, r1c_ratio_step Y F D.hMA hi _ _ hFz, norm_mul]
    have := hnu (u i) (y i) hui.1 hui.2 (hy i hi).1 (hy i hi).2
    calc ‖(u i : ℂ) - cl y i‖ * ‖gradLog F i (cl y)‖ ≤ 1 * s i :=
          mul_le_mul (by simpa [cl] using this) (D.hs _ hz i hi) (norm_nonneg _) zero_le_one
      _ = s i := one_mul _
  have hρ2' : ‖F (cl y2) / F (cl y1) - 1‖ ≤ s j := by
    rw [e2, r1c_ratio_step Y F D.hMA hj _ _ hFz1, norm_mul]
    have hy1j : y1 j = y j := Function.update_of_ne hij.symm _ _
    have := hnu (u j) (y1 j) huj.1 huj.2 (hy1 j hj).1 (hy1 j hj).2
    calc ‖(u j : ℂ) - cl y1 j‖ * ‖gradLog F j (cl y1)‖ ≤ 1 * s j :=
          mul_le_mul (by simpa [cl] using this) (D.hs _ hz1 j hj) (norm_nonneg _) zero_le_one
      _ = s j := one_mul _
  have hρ1 : ‖F (cl y1) / F (cl y)‖ ≤ C := by
    refine r1c_ratio_norm hFz (D.hrat _ _ hz hz1 i hi ?_)
    intro v hv hvi
    simp [cl, hy1def, Function.update_of_ne hvi]
  have hρ2 : ‖F (cl y2) / F (cl y1)‖ ≤ C := by
    refine r1c_ratio_norm hFz1 (D.hrat _ _ hz1 hz2 j hj ?_)
    intro v hv hvj
    simp [cl, hy2def, Function.update_of_ne hvj]
  obtain ⟨hb1, hb2⟩ := r1c_rho_bound _ _ C (s i) (s j) D.hC hsi hsj hρ1 hρ2 hρ1' hρ2'
  have hρeq : F (cl y1) / F (cl y) * (F (cl y2) / F (cl y1)) = F (cl y2) / F (cl y) := by
    field_simp
  rw [hρeq] at hb1 hb2
  have hH : hessLog F i j (cl y) = hessLog F i j (cl y2) * (F (cl y2) / F (cl y)) ^ 2 := by
    refine r1c_hessLog_bilin Y F D.hMA hi hj hij ?_ hFz hFz2
    intro v hvi hvj
    simp [cl, hy2def, hy1def, Function.update_of_ne hvi, Function.update_of_ne hvj]
  have hEv := D.hEv i hi j hj hij (cl y2) hz2
    (by simp [cl, hy2def, hy1def, Function.update_of_ne hij])
    (by simp [cl, hy2def])
  set ρ2 := (F (cl y2) / F (cl y)) ^ 2 with hρdef
  have hdecomp : hessLog F i j (cl y) - hessLog F i j (cl u) =
      (hessLog F i j (cl y2) - hessLog F i j (cl u)) * ρ2 + (ρ2 - 1) * hessLog F i j (cl u) := by
    rw [hH]; ring
  rw [hdecomp]
  calc ‖(hessLog F i j (cl y2) - hessLog F i j (cl u)) * ρ2 + (ρ2 - 1) * hessLog F i j (cl u)‖
      ≤ ‖(hessLog F i j (cl y2) - hessLog F i j (cl u)) * ρ2‖ +
          ‖(ρ2 - 1) * hessLog F i j (cl u)‖ := norm_add_le _ _
    _ ≤ Ev i j * (1 + C) ^ 4 + (1 + C) ^ 4 * (s i + s j) * ‖hessLog F i j (cl u)‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul hEv hb1 (norm_nonneg _) (D.hEv0 i j))
          (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
    _ = _ := by ring


private lemma r1c_gradLog_step_self (Y' : Finset V) (F : (V → ℂ) → ℂ) (hF : IsMultiAffine Y' F)
    {i : V} (hi : i ∈ Y') (z : V → ℂ) (a : ℂ) (hz : F z ≠ 0) (hza : F (Function.update z i a) ≠ 0) :
    gradLog F i (Function.update z i a) - gradLog F i z =
      -((a - z i) * gradLog F i z ^ 2 * (F z / F (Function.update z i a))) := by
  have h := r1c_F_update Y' F hF hi z a
  unfold gradLog
  rw [r1c_dPart_update_self]
  field_simp
  linear_combination (-(dPart F i z)) * h

/-- Gradient variation along a coordinate path from `u` to `y` (telescoping over `S ⊆ Y`). -/
private lemma r1c_grad_var {Y : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {τ C : ℝ}
    {s : V → ℝ} {Ev : V → V → ℝ} (D : R1Data Y F u τ C s Ev)
    {y : V → ℝ} (hy : ∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) {i : V} (hi : i ∈ Y) :
    ∀ S : Finset V, S ⊆ Y →
      ‖gradLog F i (cl (fun v => if v ∈ S then y v else u v)) - gradLog F i (cl u)‖ ≤
        ∑ j ∈ S, (if j = i then C * s i ^ 2 else
          C * (‖hessLog F i j (cl u)‖ +
            (1 + C) ^ 4 * (Ev i j + (s i + s j) * ‖hessLog F i j (cl u)‖))) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert j S hjS ih =>
    intro hSY
    have hjY : j ∈ Y := hSY (mem_insert_self _ _)
    have hSY' : S ⊆ Y := (subset_insert _ _).trans hSY
    set yS : V → ℝ := fun v => if v ∈ S then y v else u v with hyS
    have hcubeS : ∀ v ∈ Y, 0 ≤ yS v ∧ yS v ≤ 1 := by
      intro v hv
      by_cases hvS : v ∈ S
      · simpa [hyS, hvS] using hy v hv
      · simpa [hyS, hvS] using D.hu v hv
    have hyS' : (fun v => if v ∈ insert j S then y v else u v) = Function.update yS j (y j) := by
      funext v
      by_cases hv : v = j
      · subst hv; simp [hyS]
      · simp [hyS, hv]
    rw [hyS', sum_insert hjS]
    have hcubeS' := r1c_cube_update hcubeS j (hy j hjY)
    have hz := r1c_cl_inDom D.hτ hcubeS
    have hz' := r1c_cl_inDom D.hτ hcubeS'
    have e : cl (Function.update yS j (y j)) = Function.update (cl yS) j (y j : ℂ) :=
      r1c_cl_update yS j (y j)
    have hFz := D.hne _ hz
    have hFz' := D.hne _ hz'
    have hySj : yS j = u j := by simp [hyS, hjS]
    have hdiff : ‖(y j : ℂ) - cl yS j‖ ≤ 1 := by
      have : cl yS j = (u j : ℂ) := by simp [cl, hySj]
      rw [this, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := D.hu j hjY
      have := hy j hjY
      constructor <;> linarith
    have hratio : ‖F (cl yS) / F (cl (Function.update yS j (y j)))‖ ≤ C := by
      refine r1c_ratio_norm hFz' (D.hrat _ _ hz' hz j hjY ?_)
      intro v hv hvj
      rw [e]; simp [Function.update_of_ne hvj]
    have hstep : ‖gradLog F i (cl (Function.update yS j (y j))) - gradLog F i (cl yS)‖ ≤
        (if j = i then C * s i ^ 2 else
          C * (‖hessLog F i j (cl u)‖ +
            (1 + C) ^ 4 * (Ev i j + (s i + s j) * ‖hessLog F i j (cl u)‖))) := by
      have hFz'e : F (Function.update (cl yS) j (y j : ℂ)) ≠ 0 := by rw [← e]; exact hFz'
      have hratio' : ‖F (cl yS) / F (Function.update (cl yS) j (y j : ℂ))‖ ≤ C := by
        rw [← e]; exact hratio
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, e, r1c_gradLog_step_self Y F D.hMA hjY _ _ hFz hFz'e,
          norm_neg, norm_mul, norm_mul, norm_pow]
        calc _ ≤ 1 * s j ^ 2 * C :=
              mul_le_mul (mul_le_mul hdiff (pow_le_pow_left₀ (norm_nonneg _)
                (D.hs _ hz j hjY) 2) (by positivity) zero_le_one) hratio' (norm_nonneg _)
                (by positivity)
          _ = C * s j ^ 2 := by ring
      · rw [if_neg hji, e, r1c_gradLog_update_ne Y F D.hMA hjY (Ne.symm hji) _ _ hFz hFz'e,
          norm_mul, norm_mul]
        have hHz := r1c_off_var D hcubeS hi hjY (Ne.symm hji)
        have hHz' : ‖hessLog F i j (cl yS)‖ ≤ ‖hessLog F i j (cl u)‖ +
            (1 + C) ^ 4 * (Ev i j + (s i + s j) * ‖hessLog F i j (cl u)‖) := by
          have := norm_sub_norm_le (hessLog F i j (cl yS)) (hessLog F i j (cl u))
          linarith
        calc _ ≤ 1 * (‖hessLog F i j (cl u)‖ +
                (1 + C) ^ 4 * (Ev i j + (s i + s j) * ‖hessLog F i j (cl u)‖)) * C :=
              mul_le_mul (mul_le_mul hdiff hHz' (norm_nonneg _) zero_le_one) hratio'
                (norm_nonneg _)
                (mul_nonneg zero_le_one (add_nonneg (norm_nonneg _) (mul_nonneg
                  (pow_nonneg (by linarith [D.hC]) 4) (add_nonneg (D.hEv0 i j)
                    (mul_nonneg (add_nonneg (r1c_s_nonneg D hi) (r1c_s_nonneg D hjY))
                      (norm_nonneg _))))))
          _ = _ := by ring
    calc _ ≤ ‖gradLog F i (cl (Function.update yS j (y j))) - gradLog F i (cl yS)‖ +
          ‖gradLog F i (cl yS) - gradLog F i (cl u)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have := ih hSY'
        linarith


/-- Cauchy–Schwarz in the form used for the cross terms. -/
private lemma r1c_cs (Y : Finset V) (f g : V → ℝ) {p q A : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hf : ∑ i ∈ Y, f i ^ 2 ≤ p * A) (hg : ∑ i ∈ Y, g i ^ 2 ≤ q * A) :
    ∑ i ∈ Y, f i * g i ≤ Real.sqrt (p * q) * A := by
  calc ∑ i ∈ Y, f i * g i ≤ Real.sqrt (∑ i ∈ Y, f i ^ 2) * Real.sqrt (∑ i ∈ Y, g i ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (p * A) * Real.sqrt (q * A) :=
        mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (p * q) * A := by
        rw [← Real.sqrt_mul (mul_nonneg hp hA)]
        have : p * A * (q * A) = (p * q) * A ^ 2 := by ring
        rw [this, Real.sqrt_mul (mul_nonneg hp hq), Real.sqrt_sq hA]

/-- The bound `Msum` on the off-diagonal part of the Hessian variation. -/
private def r1cMsum (C a : ℝ) : ℝ := (1 + C) ^ 4 * (a + 2 * Real.sqrt (C * a))

/-- The bound `G` on the squared gradient variation. -/
private def r1cG (C a σ : ℝ) : ℝ :=
  3 * C ^ 2 * (σ ^ 2 * C + a + (1 + C) ^ 4 * a * (1 + 2 * σ) * r1cMsum C a)


private lemma r1c_variation {Y : Finset V} {F : (V → ℂ) → ℂ} {u : V → ℝ} {τ C : ℝ}
    {s : V → ℝ} {Ev : V → V → ℝ} (D : R1Data Y F u τ C s Ev) {a σ A : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hσ0 : 0 ≤ σ) (hσ : ∀ i ∈ Y, s i ≤ σ)
    (hR : ∀ i ∈ Y, ∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖ ≤ a)
    (hEvrow : ∀ i ∈ Y, ∑ j ∈ Y.erase i, Ev i j ≤ a)
    (hEvsum : ∑ i ∈ Y, ∑ j ∈ Y.erase i, Ev i j ≤ a * A)
    (hs2 : ∑ i ∈ Y, s i ^ 2 ≤ C * A)
    (hR2 : ∑ i ∈ Y, (∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖) ^ 2 ≤ a * A) :
    ∃ (M : V → V → ℝ) (gM : V → ℝ), (∀ i j, 0 ≤ M i j) ∧
      (∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y, ∀ j ∈ Y,
        ‖hessLog F i j (cl y) - hessLog F i j (cl u)‖ ≤ M i j) ∧
      ∑ i ∈ Y, ∑ j ∈ Y, M i j ≤ (r1cMsum C a + 2 * Real.sqrt (C * r1cG C a σ)) * A ∧
      (∀ i, 0 ≤ gM i) ∧
      (∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y,
        ‖gradLog F i (cl y) - gradLog F i (cl u)‖ ≤ gM i) ∧
      ∑ i ∈ Y, gM i ^ 2 ≤ r1cG C a σ * A := by
  classical
  have hC := D.hC
  have hK1 : (0 : ℝ) ≤ (1 + C) ^ 4 := by positivity
  obtain ⟨Hu, hHu⟩ : ∃ Hu : V → V → ℝ, ∀ i j, Hu i j = ‖hessLog F i j (cl u)‖ :=
    ⟨_, fun _ _ => rfl⟩
  have hHu0 : ∀ i j, 0 ≤ Hu i j := fun i j => by rw [hHu]; exact norm_nonneg _
  have hsn : ∀ i ∈ Y, 0 ≤ s i := fun i hi => r1c_s_nonneg D hi
  obtain ⟨Mo, hMo⟩ : ∃ Mo : V → V → ℝ, ∀ i j,
      Mo i j = (1 + C) ^ 4 * (Ev i j + (s i + s j) * Hu i j) := ⟨_, fun _ _ => rfl⟩
  have hMo0 : ∀ i ∈ Y, ∀ j ∈ Y, 0 ≤ Mo i j := fun i hi j hj => by
    rw [hMo]
    exact mul_nonneg hK1 (add_nonneg (D.hEv0 i j)
      (mul_nonneg (add_nonneg (hsn i hi) (hsn j hj)) (hHu0 i j)))
  obtain ⟨R, hRdef⟩ : ∃ R : V → ℝ, ∀ i, R i = ∑ j ∈ Y.erase i, Hu i j := ⟨_, fun _ => rfl⟩
  obtain ⟨rowM, hrowM⟩ : ∃ rowM : V → ℝ, ∀ i, rowM i = ∑ j ∈ Y.erase i, Mo i j :=
    ⟨_, fun _ => rfl⟩
  have hR0 : ∀ i, 0 ≤ R i := fun i => by rw [hRdef]; exact sum_nonneg fun j _ => hHu0 i j
  have hrowM0 : ∀ i ∈ Y, 0 ≤ rowM i := fun i hi => by
    rw [hrowM]; exact sum_nonneg fun j hj => hMo0 i hi j (mem_of_mem_erase hj)
  have hRa : ∀ i ∈ Y, R i ≤ a := fun i hi => by
    rw [hRdef]; simpa only [hHu] using hR i hi
  have hR2' : ∑ i ∈ Y, R i ^ 2 ≤ a * A := by
    simpa only [hRdef, hHu] using hR2
  -- row bound
  have hrowM_le : ∀ i ∈ Y, rowM i ≤ (1 + C) ^ 4 * a * (1 + 2 * σ) := by
    intro i hi
    have h1 : ∀ j ∈ Y.erase i, Mo i j ≤ (1 + C) ^ 4 * (Ev i j + 2 * σ * Hu i j) := by
      intro j hj
      have hj' := mem_of_mem_erase hj
      have : (s i + s j) * Hu i j ≤ 2 * σ * Hu i j :=
        mul_le_mul_of_nonneg_right (by linarith [hσ i hi, hσ j hj']) (hHu0 i j)
      rw [hMo]; exact mul_le_mul_of_nonneg_left (by linarith) hK1
    calc rowM i ≤ ∑ j ∈ Y.erase i, (1 + C) ^ 4 * (Ev i j + 2 * σ * Hu i j) := by
          rw [hrowM]; exact sum_le_sum h1
      _ = (1 + C) ^ 4 * (∑ j ∈ Y.erase i, Ev i j + 2 * σ * R i) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, hRdef]
      _ ≤ (1 + C) ^ 4 * a * (1 + 2 * σ) := by
          have h2 : 2 * σ * R i ≤ 2 * σ * a :=
            mul_le_mul_of_nonneg_left (hRa i hi) (by linarith)
          have h3 := hEvrow i hi
          have h4 : ∑ j ∈ Y.erase i, Ev i j + 2 * σ * R i ≤ a * (1 + 2 * σ) := by linarith
          calc (1 + C) ^ 4 * (∑ j ∈ Y.erase i, Ev i j + 2 * σ * R i)
              ≤ (1 + C) ^ 4 * (a * (1 + 2 * σ)) := mul_le_mul_of_nonneg_left h4 hK1
            _ = _ := by ring
  -- total of the rows
  have hsumrow : ∑ i ∈ Y, rowM i ≤ r1cMsum C a * A := by
    have hexp : ∀ i j, Mo i j = (1 + C) ^ 4 * Ev i j + (1 + C) ^ 4 * (s i * Hu i j) +
        (1 + C) ^ 4 * (s j * Hu i j) := by
      intro i j; rw [hMo]; ring
    have e1 : ∀ i, rowM i = (1 + C) ^ 4 * ∑ j ∈ Y.erase i, Ev i j + (1 + C) ^ 4 * (s i * R i) +
        (1 + C) ^ 4 * ∑ j ∈ Y.erase i, s j * Hu i j := by
      intro i
      rw [hrowM, hRdef]
      simp only [hexp, sum_add_distrib, ← mul_sum]
    have hswap : ∑ i ∈ Y, ∑ j ∈ Y.erase i, s j * Hu i j = ∑ j ∈ Y, s j * R j := by
      rw [r1c_sum_erase_swap Y (fun i j => s j * Hu i j)]
      refine sum_congr rfl fun j _ => ?_
      rw [hRdef, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hHu, hHu, r1c_hessLog_symm F i j (cl u)]
    have hSR : ∑ i ∈ Y, s i * R i ≤ Real.sqrt (C * a) * A := r1c_cs Y s R hA hC ha hs2 hR2'
    calc ∑ i ∈ Y, rowM i = (1 + C) ^ 4 * ∑ i ∈ Y, ∑ j ∈ Y.erase i, Ev i j +
          (1 + C) ^ 4 * ∑ i ∈ Y, s i * R i +
          (1 + C) ^ 4 * ∑ i ∈ Y, ∑ j ∈ Y.erase i, s j * Hu i j := by
          simp only [e1, sum_add_distrib, ← mul_sum]
      _ ≤ r1cMsum C a * A := by
          rw [hswap]
          unfold r1cMsum
          nlinarith [mul_le_mul_of_nonneg_left hEvsum hK1, mul_le_mul_of_nonneg_left hSR hK1]
  -- gradient variation bound
  obtain ⟨gM, hgM⟩ : ∃ gM : V → ℝ, ∀ i, gM i =
      if i ∈ Y then C * (s i ^ 2 + R i + rowM i) else 0 := ⟨_, fun _ => rfl⟩
  have hgM0 : ∀ i, 0 ≤ gM i := by
    intro i; rw [hgM]; split_ifs with hi
    · exact mul_nonneg hC (add_nonneg (add_nonneg (sq_nonneg _) (hR0 i)) (hrowM0 i hi))
    · exact le_rfl
  have hgrad : ∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y,
      ‖gradLog F i (cl y) - gradLog F i (cl u)‖ ≤ gM i := by
    intro y hy i hi
    have h := r1c_grad_var D hy hi Y subset_rfl
    have hcongr : gradLog F i (cl (fun v => if v ∈ Y then y v else u v)) = gradLog F i (cl y) :=
      r1c_gradLog_congr Y F D.hMA i fun v hv => by simp [cl, hv]
    rw [hcongr] at h
    refine h.trans (le_of_eq ?_)
    rw [← Finset.add_sum_erase Y _ hi, if_pos rfl, hgM, if_pos hi]
    have : ∀ j ∈ Y.erase i, (if j = i then C * s i ^ 2 else
        C * (‖hessLog F i j (cl u)‖ +
          (1 + C) ^ 4 * (Ev i j + (s i + s j) * ‖hessLog F i j (cl u)‖))) =
        C * (Hu i j + Mo i j) := by
      intro j hj
      rw [if_neg (ne_of_mem_erase hj), hMo, hHu]
    rw [sum_congr rfl this, ← mul_sum, sum_add_distrib, ← hRdef, ← hrowM]
    ring
  -- the Hessian variation bound
  obtain ⟨M, hM⟩ : ∃ M : V → V → ℝ, ∀ i j, M i j =
      if i ∈ Y ∧ j ∈ Y then (if i = j then 2 * s i * gM i else Mo i j) else 0 := ⟨_, fun _ _ => rfl⟩
  have hM0 : ∀ i j, 0 ≤ M i j := by
    intro i j; rw [hM]; split_ifs with h1 h2
    · exact mul_nonneg (mul_nonneg zero_le_two (hsn i h1.1)) (hgM0 i)
    · exact hMo0 i h1.1 j h1.2
    · exact le_rfl
  have hcubeM : ∀ y : V → ℝ, (∀ v ∈ Y, 0 ≤ y v ∧ y v ≤ 1) → ∀ i ∈ Y, ∀ j ∈ Y,
      ‖hessLog F i j (cl y) - hessLog F i j (cl u)‖ ≤ M i j := by
    intro y hy i hi j hj
    rw [hM, if_pos ⟨hi, hj⟩]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hy' := D.hs _ (r1c_cl_inDom D.hτ hy) i hi
      have hu' := D.hs _ (r1c_cl_inDom D.hτ D.hu) i hi
      have hg := hgrad y hy i hi
      have e : hessLog F i i (cl y) - hessLog F i i (cl u) =
          -((gradLog F i (cl y) - gradLog F i (cl u)) * (gradLog F i (cl y) + gradLog F i (cl u))) := by
        unfold hessLog; rw [if_pos rfl, if_pos rfl]; ring
      rw [e, norm_neg, norm_mul]
      calc ‖gradLog F i (cl y) - gradLog F i (cl u)‖ * ‖gradLog F i (cl y) + gradLog F i (cl u)‖
          ≤ gM i * (s i + s i) :=
            mul_le_mul hg ((norm_add_le _ _).trans (add_le_add hy' hu')) (norm_nonneg _) (hgM0 i)
        _ = 2 * s i * gM i := by ring
    · rw [if_neg hij, hMo, hHu]
      exact r1c_off_var D hy hi hj hij
  -- sum of squares of gM
  have hgM2 : ∑ i ∈ Y, gM i ^ 2 ≤ r1cG C a σ * A := by
    have hμ0 : 0 ≤ (1 + C) ^ 4 * a * (1 + 2 * σ) := by positivity
    have hpt : ∀ i ∈ Y, gM i ^ 2 ≤ 3 * C ^ 2 * (σ ^ 2 * s i ^ 2 + R i ^ 2 +
        (1 + C) ^ 4 * a * (1 + 2 * σ) * rowM i) := by
      intro i hi
      rw [hgM, if_pos hi]
      have hs4 : (s i ^ 2) ^ 2 ≤ σ ^ 2 * s i ^ 2 := by
        have : s i ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (hsn i hi) (hσ i hi) 2
        nlinarith [sq_nonneg (s i)]
      have hz : rowM i ^ 2 ≤ (1 + C) ^ 4 * a * (1 + 2 * σ) * rowM i := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hrowM_le i hi) (hrowM0 i hi)
      have h3 : (s i ^ 2 + R i + rowM i) ^ 2 ≤ 3 * ((s i ^ 2) ^ 2 + R i ^ 2 + rowM i ^ 2) := by
        nlinarith [sq_nonneg (s i ^ 2 - R i), sq_nonneg (s i ^ 2 - rowM i),
          sq_nonneg (R i - rowM i)]
      calc (C * (s i ^ 2 + R i + rowM i)) ^ 2 = C ^ 2 * (s i ^ 2 + R i + rowM i) ^ 2 := by ring
        _ ≤ C ^ 2 * (3 * ((s i ^ 2) ^ 2 + R i ^ 2 + rowM i ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
        _ ≤ C ^ 2 * (3 * (σ ^ 2 * s i ^ 2 + R i ^ 2 +
              (1 + C) ^ 4 * a * (1 + 2 * σ) * rowM i)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C)
        _ = _ := by ring
    calc ∑ i ∈ Y, gM i ^ 2 ≤ ∑ i ∈ Y, 3 * C ^ 2 * (σ ^ 2 * s i ^ 2 + R i ^ 2 +
          (1 + C) ^ 4 * a * (1 + 2 * σ) * rowM i) := sum_le_sum hpt
      _ = 3 * C ^ 2 * (σ ^ 2 * ∑ i ∈ Y, s i ^ 2 + ∑ i ∈ Y, R i ^ 2 +
          (1 + C) ^ 4 * a * (1 + 2 * σ) * ∑ i ∈ Y, rowM i) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ r1cG C a σ * A := by
          unfold r1cG
          have h1 := mul_le_mul_of_nonneg_left hs2 (sq_nonneg σ)
          have h2 := mul_le_mul_of_nonneg_left hsumrow hμ0
          have h3 : 0 ≤ 3 * C ^ 2 := by positivity
          calc 3 * C ^ 2 * (σ ^ 2 * ∑ i ∈ Y, s i ^ 2 + ∑ i ∈ Y, R i ^ 2 +
                (1 + C) ^ 4 * a * (1 + 2 * σ) * ∑ i ∈ Y, rowM i)
              ≤ 3 * C ^ 2 * (σ ^ 2 * (C * A) + a * A +
                (1 + C) ^ 4 * a * (1 + 2 * σ) * (r1cMsum C a * A)) :=
                mul_le_mul_of_nonneg_left (by linarith) h3
            _ = _ := by ring
  -- the total of M
  have hMsum : ∑ i ∈ Y, ∑ j ∈ Y, M i j ≤ (r1cMsum C a + 2 * Real.sqrt (C * r1cG C a σ)) * A := by
    have hrowsplit : ∀ i ∈ Y, ∑ j ∈ Y, M i j = 2 * s i * gM i + rowM i := by
      intro i hi
      rw [← Finset.add_sum_erase Y _ hi, hM, if_pos ⟨hi, hi⟩, if_pos rfl, hrowM]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [hM, if_pos ⟨hi, mem_of_mem_erase hj⟩, if_neg (ne_of_mem_erase hj).symm]
    have hGnn : 0 ≤ r1cG C a σ := by
      unfold r1cG r1cMsum
      have : 0 ≤ Real.sqrt (C * a) := Real.sqrt_nonneg _
      positivity
    have hdiag : ∑ i ∈ Y, s i * gM i ≤ Real.sqrt (C * r1cG C a σ) * A :=
      r1c_cs Y s gM hA hC hGnn hs2 hgM2
    calc ∑ i ∈ Y, ∑ j ∈ Y, M i j = ∑ i ∈ Y, (2 * (s i * gM i) + rowM i) := by
          refine sum_congr rfl fun i hi => ?_
          rw [hrowsplit i hi]; ring
      _ = 2 * ∑ i ∈ Y, s i * gM i + ∑ i ∈ Y, rowM i := by
          rw [sum_add_distrib, ← mul_sum]
      _ ≤ _ := by nlinarith
  exact ⟨M, gM, hM0, hcubeM, hMsum, hgM0, hgrad, hgM2⟩

end gen

/-! ## The labelled function `F_ω` -/

section fw

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (X : Finset V) (d : ℕ) (u : V → ℝ) (Y' D ω : Finset V)

/-- `fNum` along `i ∈ Y'` is affine (`SCSparseN_fw_aff.lean:26`). -/
private lemma r1c_fNum_update (y : V → ℂ) {i : V} (hi : i ∈ Y') :
    ∃ A B : ℂ, ∀ z : ℂ, fNum H X d u Y' D ω (Function.update y i z) = A + z * B := by
  set J := jSet H (extAct d X u) D ω
  let c : Finset V → ℂ := fun I => ((∏ v ∈ I, extAct d X u v : ℝ) : ℂ)
  let R : Finset V → ℂ := fun I =>
    ∏ k ∈ Y'.erase i, ellC d (y k) (decide (k ∈ I)) / ellC d (u k : ℂ) (decide (k ∈ I))
  let e : Finset V → ℂ := fun I => ellC d (u i : ℂ) (decide (i ∈ I))
  let x : Finset V → ℂ := fun I => (xSpin d (decide (i ∈ I)) : ℂ)
  refine ⟨∑ I ∈ indepSets H J, c I * (1 / e I) * R I, ∑ I ∈ indepSets H J, c I * (x I / e I) * R I,
    fun z => ?_⟩
  unfold fNum
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_prod_erase Y' _ hi]
  have hrest : ∏ k ∈ Y'.erase i, ellC d (Function.update y i z k) (decide (k ∈ I)) /
      ellC d (u k : ℂ) (decide (k ∈ I)) = R I :=
    prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  show c I * (ellC d z (decide (i ∈ I)) / e I * R I) =
    c I * (1 / e I) * R I + z * (c I * (x I / e I) * R I)
  unfold ellC
  rw [add_div]
  ring

/-- `F_ω` is multiaffine (`SCSparseN_fw_aff.lean:51`). -/
private lemma r1c_fw_multiaffine : IsMultiAffine Y' (Fw H X d u Y' D ω) := by
  refine ⟨fun y y' hyy' => ?_, fun i hi y => ?_⟩
  · unfold Fw fNum
    congr 1
    refine sum_congr rfl fun I _ => ?_
    congr 1
    exact prod_congr rfl fun k hk => by rw [hyy' k hk]
  · obtain ⟨A, B, hAB⟩ := r1c_fNum_update H X d u Y' D ω y hi
    have hy : y = Function.update y i (y i) := (Function.update_eq_self i y).symm
    unfold dPart Fw
    conv_lhs => rw [hy]
    rw [hAB (y i), hAB 0, hAB 1]
    ring

/-- `fNum` is real positive on the cube (`SCSparseEmitN_fw_real_pos.lean:45`). -/
private lemma r1c_fNum_cl_real_pos {d : ℕ} (hd : 2 ≤ d) (hact : ∀ v, 0 ≤ extAct d X u v)
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) (x : V → ℝ) (hx : ∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ fNum H X d u Y' D ω (cl x) = (r : ℂ) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let ellR : ℝ → Bool → ℝ := fun y b => 1 + y * xSpin d b
  have hell_eq : ∀ (y : ℝ) (b : Bool), ellC d (y : ℂ) b = ((ellR y b : ℝ) : ℂ) := by
    intro y b; simp [ellC, ellR]
  have hell_u_pos : ∀ i ∈ Y', ∀ b : Bool, 0 < ellR (u i) b := by
    intro i hi b
    unfold ellR xSpin
    cases b
    · have : 0 ≤ u i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hu i hi).1 (by positivity)
      simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [(hu i hi).2]
  have hell_x_nn : ∀ i ∈ Y', ∀ b : Bool, 0 ≤ ellR (x i) b := by
    intro i hi b
    unfold ellR xSpin
    cases b
    · have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
      simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [(hx i hi).2]
  have hell_x_false_pos : ∀ i ∈ Y', 0 < ellR (x i) false := by
    intro i hi
    unfold ellR xSpin
    have : 0 ≤ x i * (1 / ((d : ℝ) - 1)) := mul_nonneg (hx i hi).1 (by positivity)
    simp only [Bool.false_eq_true, if_false]; linarith
  set J := jSet H (extAct d X u) D ω
  set r : ℝ := ∑ I ∈ indepSets H J, (∏ v ∈ I, extAct d X u v) *
      ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) with hr_def
  refine ⟨r, ?_, ?_⟩
  · have h0 : (∅ : Finset V) ∈ indepSets H J :=
      SCClock.mem_indepSets.2 ⟨empty_subset _, fun v hv => absurd hv (notMem_empty v)⟩
    have hterm_pos : 0 < (∏ v ∈ (∅ : Finset V), extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ (∅ : Finset V))) /
          ellR (u i) (decide (i ∈ (∅ : Finset V))) := by
      rw [prod_empty, one_mul]
      refine Finset.prod_pos fun i hi => ?_
      simp only [notMem_empty, decide_false]
      exact div_pos (hell_x_false_pos i hi) (hell_u_pos i hi false)
    have hterm_nn : ∀ I ∈ indepSets H J, 0 ≤ (∏ v ∈ I, extAct d X u v) *
        ∏ i ∈ Y', ellR (x i) (decide (i ∈ I)) / ellR (u i) (decide (i ∈ I)) := fun I _ =>
      mul_nonneg (prod_nonneg fun v _ => hact v)
        (prod_nonneg fun i hi => div_nonneg (hell_x_nn i hi _) (hell_u_pos i hi _).le)
    exact lt_of_lt_of_le hterm_pos (single_le_sum hterm_nn h0)
  · unfold fNum
    rw [hr_def]
    push_cast
    refine sum_congr rfl fun I _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [cl, hell_eq]

/-- `F_ω` is multiaffine, `F_ω(u) = 1`, and real positive on `[0,1]^{Y'}`. -/
private lemma r1c_fw_facts {d : ℕ} (hd : 2 ≤ d) (hact : ∀ v, 0 ≤ extAct d X u v)
    (hu : ∀ i ∈ Y', 0 ≤ u i ∧ u i < 1) :
    IsMultiAffine Y' (Fw H X d u Y' D ω) ∧ Fw H X d u Y' D ω (cl u) = 1 ∧
      ∀ x : V → ℝ, (∀ i ∈ Y', 0 ≤ x i ∧ x i ≤ 1) →
        (Fw H X d u Y' D ω (cl x)).im = 0 ∧ 0 < (Fw H X d u Y' D ω (cl x)).re := by
  obtain ⟨ru, hru, hfu⟩ := r1c_fNum_cl_real_pos H X u Y' D ω hd hact hu u
    (fun i hi => ⟨(hu i hi).1, (hu i hi).2.le⟩)
  refine ⟨r1c_fw_multiaffine H X d u Y' D ω, ?_, fun x hx => ?_⟩
  · unfold Fw
    rw [hfu]
    exact div_self (by exact_mod_cast hru.ne')
  · obtain ⟨rx, hrx, hfx⟩ := r1c_fNum_cl_real_pos H X u Y' D ω hd hact hu x hx
    unfold Fw
    rw [hfx, hfu, ← Complex.ofReal_div]
    exact ⟨by simp, by simpa using div_pos hrx hru⟩

/-- `|N_ij| ≤ K_ij` at `m = 0` (`SCSparseN_core_det.lean:138`). -/
private lemma r1c_abs_NMat_le_KMat (par : V → Option V) (i j : V) :
    |SCForest.NMat H X d par i j| ≤ SCSparse.KMat H X d par 0 i j := by
  classical
  unfold SCForest.NMat SCSparse.KMat
  split_ifs with hij
  · simp
  · have hc : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
      refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
      · positivity
      · rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine sum_congr ?_ fun xy _ => ?_
    · ext xy
      simp only [mem_filter, mem_univ, true_and, Nat.zero_le, and_true]
    · rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]

end fw

/-! ## Assembly -/

/-- The smallness profile `η₁` of `(R1)` as a function of `a = C e^{-κ(m+2)}`, `b = Cμ/√(m+1)`. -/
private def r1cΨ (C a b : ℝ) : ℝ :=
  b + a + (2 * a + 2 * b ^ 2) + (r1cMsum C a + 2 * Real.sqrt (C * r1cG C a (C * b + a))) +
    r1cG C a (C * b + a)

private lemma r1cMsum_nonneg {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) : 0 ≤ r1cMsum C a := by
  unfold r1cMsum
  exact mul_nonneg (by positivity) (add_nonneg ha (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))

private lemma r1cG_nonneg {C a σ : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hσ : 0 ≤ σ) :
    0 ≤ r1cG C a σ := by
  unfold r1cG
  have := r1cMsum_nonneg hC ha
  positivity

private lemma r1cΨ_nonneg {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ r1cΨ C a b := by
  unfold r1cΨ
  have h1 := r1cMsum_nonneg hC ha
  have h2 := r1cG_nonneg hC ha (add_nonneg (mul_nonneg hC hb) ha)
  positivity

private lemma r1cΨ_tendsto {C κ Cμ : ℝ} (hκ : 0 < κ) :
    Filter.Tendsto (fun m : ℕ => r1cΨ C (C * Real.exp (-(κ * ((m + 2 : ℕ) : ℝ))))
      (Cμ / Real.sqrt ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
  have hcont : Continuous (fun p : ℝ × ℝ => r1cΨ C p.1 p.2) := by
    simp only [r1cΨ, r1cG, r1cMsum]
    fun_prop
  have h0 : r1cΨ C 0 0 = 0 := by simp [r1cΨ, r1cMsum, r1cG]
  have hnat : Filter.Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
  have ha : Filter.Tendsto (fun m : ℕ => C * Real.exp (-(κ * ((m + 2 : ℕ) : ℝ))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => κ * ((m + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hκ hnat
    have h2 := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h1)
    simpa using h2.const_mul C
  have hb : Filter.Tendsto (fun m : ℕ => Cμ / Real.sqrt ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)
  have h := (hcont.tendsto (0, 0)).comp (ha.prodMk_nhds hb)
  have e : r1cΨ C (0, 0).1 (0, 0).2 = 0 := h0
  rw [e] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **Node 5** (`proof/chain.md:15–41`): `(R1)` uniform cube smallness and Hessian/gradient
variation on `[0, 1]^Y`. -/
theorem r1_cube_proof {d : ℕ} (hd : 2 ≤ d) : R1CubeStmt d := by
  classical
  intro Ccore κ Cμ hC hκ hCμ
  refine ⟨fun m => r1cΨ Ccore (Ccore * Real.exp (-(κ * ((m + 2 : ℕ) : ℝ))))
      (Cμ / Real.sqrt ((m : ℝ) + 1)), fun m => ?_, fun ε hε => ?_, ?_⟩
  · exact r1cΨ_nonneg hC (mul_nonneg hC (Real.exp_pos _).le)
      (div_nonneg hCμ (Real.sqrt_nonneg _))
  · have := (tendsto_order.1 (r1cΨ_tendsto (C := Ccore) (Cμ := Cμ) hκ)).2 ε hε
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 this
    exact ⟨m₀, fun m hm => (hm₀ m hm).le⟩
  intro V _ _ H _ X par u Y D ω τ Bω m hYX hCF hFD hu hact hτ hB hCore hmu
  dsimp only
  set a : ℝ := Ccore * Real.exp (-(κ * ((m + 2 : ℕ) : ℝ))) with ha_def
  set b : ℝ := Cμ / Real.sqrt ((m : ℝ) + 1) with hb_def
  have ha0 : 0 ≤ a := mul_nonneg hC (Real.exp_pos _).le
  have hb0 : 0 ≤ b := div_nonneg hCμ (Real.sqrt_nonneg _)
  have hu01 : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1 := by
    intro i hi
    rw [hu i hi]
    have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · unfold AH.p0; positivity
    · unfold AH.p0
      rw [div_lt_one hd0]
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
  obtain ⟨hMA, hF1, hpos⟩ := r1c_fw_facts H X u Y D ω hd hact hu01
  set F := Fw H X d u Y D ω with hF
  obtain ⟨h1, h2, -, ⟨E, s, hS4, hrow⟩, -, -, h7⟩ := hCore
  obtain ⟨hE0, -, -, -, hHessE, hgs, -, hKEsq⟩ := hS4
  obtain ⟨hrowKE, hsle, hrowsq⟩ := hrow (m + 2) hCF
  obtain ⟨Ev, hEv0, hEv, hEvsum, hEvrow⟩ := h7 (m + 2) hCF
  set A : ℝ := Bω + ∑ i ∈ Y, ‖gradLog F i (cl u)‖ ^ 2 with hAdef
  have hsumg : 0 ≤ ∑ i ∈ Y, ‖gradLog F i (cl u)‖ ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 ≤ A := add_nonneg hB hsumg
  have hBA : Bω ≤ A := by linarith
  have hcu : InDom τ Y (cl u) :=
    r1c_cl_inDom hτ fun i hi => ⟨(hu01 i hi).1, (hu01 i hi).2.le⟩
  have hgu : ∀ i ∈ Y, ‖gradLog F i (cl u)‖ ≤ b := hmu
  have hσ : ∀ i ∈ Y, s i ≤ Ccore * b + a := by
    intro i hi
    calc s i ≤ Ccore * (‖gradLog F i (cl u)‖ + Real.exp (-(κ * ((m + 2 : ℕ) : ℝ)))) := hsle i hi
      _ ≤ Ccore * (b + Real.exp (-(κ * ((m + 2 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hgu i hi]) hC
      _ = Ccore * b + a := by rw [ha_def]; ring
  -- Hessian row sums at `u`
  have hHle : ∀ i ∈ Y, ∀ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖ ≤
      SCSparse.KMat H X d par 0 i j + E i j := by
    intro i hi j hj
    have h := hHessE (cl u) hcu i hi j (mem_of_mem_erase hj)
    have hN : ‖((SCForest.NMat H X d par i j : ℝ) : ℂ)‖ ≤ SCSparse.KMat H X d par 0 i j := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact r1c_abs_NMat_le_KMat H X d par i j
    calc ‖hessLog F i j (cl u)‖
        = ‖(hessLog F i j (cl u) - (SCForest.NMat H X d par i j : ℂ)) +
            (SCForest.NMat H X d par i j : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖hessLog F i j (cl u) - (SCForest.NMat H X d par i j : ℂ)‖ +
            ‖((SCForest.NMat H X d par i j : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hRle : ∀ i ∈ Y, ∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖ ≤ a := fun i hi =>
    (sum_le_sum (hHle i hi)).trans (by rw [ha_def]; exact hrowKE i hi)
  have hR0 : ∀ i, 0 ≤ ∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖ := fun i =>
    sum_nonneg fun j _ => norm_nonneg _
  have hR2 : ∑ i ∈ Y, (∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖) ^ 2 ≤ a * A := by
    calc ∑ i ∈ Y, (∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖) ^ 2
        ≤ ∑ i ∈ Y, (∑ j ∈ Y.erase i, (SCSparse.KMat H X d par 0 i j + E i j)) ^ 2 :=
          sum_le_sum fun i hi => pow_le_pow_left₀ (hR0 i) ((sum_le_sum (hHle i hi))) 2
      _ ≤ a * A := by rw [ha_def]; exact hrowsq
  have hs2 : ∑ i ∈ Y, s i ^ 2 ≤ Ccore * A := by
    have := hKEsq
    rw [sum_add_distrib] at this
    have h0 : 0 ≤ ∑ i ∈ Y, (∑ j ∈ Y.erase i, (SCSparse.KMat H X d par 0 i j + E i j)) ^ 2 :=
      sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hEvsum' : ∑ i ∈ Y, ∑ j ∈ Y.erase i, Ev i j ≤ a * A :=
    hEvsum.trans (by rw [ha_def]; exact mul_le_mul_of_nonneg_left hBA (mul_nonneg hC (Real.exp_pos _).le))
  have hEvrow' : ∀ i ∈ Y, ∑ j ∈ Y.erase i, Ev i j ≤ a := fun i hi => by
    rw [ha_def]; exact hEvrow i hi
  have D : R1Data Y F u τ Ccore s Ev :=
    { hτ := hτ, hC := hC, hu := fun i hi => ⟨(hu01 i hi).1, (hu01 i hi).2.le⟩, hMA := hMA,
      hne := h1, hrat := h2, hs := hgs, hEv0 := hEv0, hEv := hEv }
  obtain ⟨M, gM, hM0, hMcube, hMsum, hgM0, hgcube, hgMsum⟩ :=
    r1c_variation D hA0 ha0 (add_nonneg (mul_nonneg hC hb0) ha0) hσ hRle hEvrow' hEvsum' hs2 hR2
  -- bounds by `η₁ m`
  have hT1 := r1cMsum_nonneg hC ha0
  have hT2 := r1cG_nonneg hC ha0 (add_nonneg (mul_nonneg hC hb0) ha0)
  have hη : ∀ x : ℝ, x ≤ r1cΨ Ccore a b → x ≤ r1cΨ Ccore a b := fun x hx => hx
  have hsq := Real.sqrt_nonneg (Ccore * r1cG Ccore a (Ccore * b + a))
  have hηge : b ≤ r1cΨ Ccore a b ∧ a ≤ r1cΨ Ccore a b ∧ 2 * a + 2 * b ^ 2 ≤ r1cΨ Ccore a b ∧
      r1cMsum Ccore a + 2 * Real.sqrt (Ccore * r1cG Ccore a (Ccore * b + a)) ≤ r1cΨ Ccore a b ∧
      r1cG Ccore a (Ccore * b + a) ≤ r1cΨ Ccore a b := by
    unfold r1cΨ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg b]
  obtain ⟨hη1, hη2, hη3, hη4, hη5⟩ := hηge
  refine ⟨hMA, hF1, hpos, fun i hi j hj => r1c_hessLog_symm F i j (cl u), fun i hi =>
    (hgu i hi).trans hη1, fun i hi => (hRle i hi).trans hη2, ?_, ⟨M, hM0, hMcube,
    hMsum.trans (mul_le_mul_of_nonneg_right hη4 hA0)⟩, ⟨gM, hgM0, hgcube,
    hgMsum.trans (mul_le_mul_of_nonneg_right hη5 hA0)⟩⟩
  -- squared row sums including the diagonal
  have hpt : ∀ i ∈ Y, (∑ j ∈ Y, ‖hessLog F i j (cl u)‖) ^ 2 ≤
      2 * b ^ 2 * ‖gradLog F i (cl u)‖ ^ 2 +
        2 * (∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖) ^ 2 := by
    intro i hi
    rw [← Finset.add_sum_erase Y _ hi]
    have hd1 : ‖hessLog F i i (cl u)‖ = ‖gradLog F i (cl u)‖ ^ 2 := by
      unfold hessLog; rw [if_pos rfl, norm_neg, norm_pow]
    rw [hd1]
    have hg0 := norm_nonneg (gradLog F i (cl u))
    have hg2 : ‖gradLog F i (cl u)‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hg0 (hgu i hi) 2
    have hg4 : (‖gradLog F i (cl u)‖ ^ 2) ^ 2 ≤ b ^ 2 * ‖gradLog F i (cl u)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖gradLog F i (cl u)‖]
    nlinarith [sq_nonneg (‖gradLog F i (cl u)‖ ^ 2 - ∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖)]
  calc ∑ i ∈ Y, (∑ j ∈ Y, ‖hessLog F i j (cl u)‖) ^ 2
      ≤ ∑ i ∈ Y, (2 * b ^ 2 * ‖gradLog F i (cl u)‖ ^ 2 +
          2 * (∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖) ^ 2) := sum_le_sum hpt
    _ = 2 * b ^ 2 * ∑ i ∈ Y, ‖gradLog F i (cl u)‖ ^ 2 +
          2 * ∑ i ∈ Y, (∑ j ∈ Y.erase i, ‖hessLog F i j (cl u)‖) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (2 * a + 2 * b ^ 2) * A := by
        have h1 : ∑ i ∈ Y, ‖gradLog F i (cl u)‖ ^ 2 ≤ A := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * b ^ 2)]
    _ ≤ r1cΨ Ccore a b * A := mul_le_mul_of_nonneg_right hη3 hA0

end N
end SCChain
end CritFPTAS
