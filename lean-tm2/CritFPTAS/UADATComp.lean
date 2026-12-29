import CritFPTAS.UADATLocal
import CritFPTAS.Main

/-!
# UA-DA-T, part 8: the companion `DAz` (algorithm.md §3)

Source (verbatim), `proof/algorithm.md` §3: "There is a second unknown `DAz`. To approximate it at
a terminal history with a live child, use a permutation with a live slot first. At that child (A1)
gives `DAz = q(DA)_1/b_1`. Select the first available such permutation by a fixed order. Each raw
extension has probability `1/(d!d)`, so the loss in norm under this operation is bounded. With no
live child use `DAz = DA/(1+λ)`."

* `exactV_eq_child` — (A1) at the first position: if `ext w (π, 0)` is live then
  `DAz(w) = q · DA(ext w (π, 0)) / b(w, (π, 0))` (`Aw` of the child is `Aw(w) z(w)/q`, the product
  over earlier positions being empty).
* `exactV_eq_noChild` — with no live child every `z_j = 1`, so (A1) gives
  `1/z = 1 + (dq)^{-1} q^{-d} = 1 + λ` (`lamc_eq`) and `DAz = DA/(1+λ)`.
* `companion_err` **(COMP)** — if `vv` is built from `a` by these two rules, then
  `‖vv - DAz‖²_t ≤ (q Cb)² (d! d) ‖a - DA‖²_{t+1} + ‖a - DA‖²_t` (the child map `w ↦ ext w (π w, 0)`
  is injective and `μ_t(w) = d! d · μ_{t+1}(ext w ℓ)`; `1/b ≤ Cb`; `1/(1+λ) ≤ 1`).
-/

namespace CritFPTAS

open Finset

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- **(A1) at the first position**: `DAz(w) = q · DA(ext w (π, 0)) / b(w, (π, 0))` when the child is
live. -/
theorem exactV_eq_child (hd : 2 ≤ d) (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) {t : ℕ}
    (w : Word d t) (π : Equiv.Perm (Fin d)) :
    T.exactV b t w = qd d * T.exactA b (t + 1) (ext w (π, pos0 hd)) / b t w (π, pos0 hd) := by
  have hq := (qd_pos hd).ne'
  have hbn := (hb t w (π, pos0 hd)).ne'
  have hfilter : Finset.univ.filter (fun j : Fin d => j < (π, pos0 hd).2) = ∅ := by
    ext j
    simp [pos0, Fin.lt_def]
  have hA : T.Aw (t + 1) (ext w (π, pos0 hd)) = T.Aw t w * (T.z w / qd d) := by
    simp only [Aw, ext, Fin.tail_cons, Fin.cons_zero]
    rw [hfilter, Finset.prod_empty, mul_one]
  have hD : Dw b (t + 1) (ext w (π, pos0 hd)) = Dw b t w * b t w (π, pos0 hd) := by
    simp only [Dw, ext, Fin.tail_cons, Fin.cons_zero]
  simp only [exactV, exactA, hA, hD]
  field_simp

/-- **No live child**: `DAz = DA/(1+λ)` (all `z_j = 1` in (A1), `lamc_eq`). -/
theorem exactV_eq_noChild (hd : 2 ≤ d) (b : Factor d) {t : ℕ} (w : Word d t) (hw : T.live w)
    (hnc : ∀ ℓ, ¬ T.live (ext w ℓ)) :
    T.exactV b t w = T.exactA b t w / (1 + lamc d) := by
  have hq := qd_pos hd
  have hrec := T.recurrence w hw 1
  simp only [hnc, if_false] at hrec
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow] at hrec
  have hz0 := (T.z_pos w hw).ne'
  have hl : 1 + lamc d = 1 / T.z w := by
    rw [hrec, lamc_eq hd]
    have hd0 : (d : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    field_simp
    ring
  have hl0 : 1 + lamc d ≠ 0 := by linarith [lamc_pos hd]
  simp only [exactV, exactA]
  rw [hl]
  field_simp

open Classical in
/-- **COMP** (algorithm.md §3, "Each raw extension has probability `1/(d!d)`, so the loss in norm
under this operation is bounded"): if on live histories of length `t` the companion prediction is
`q a(ext w (π w, 0)) / b(w, (π w, 0))` when some child is live (and then `ext w (π w, 0)` is live)
and `a(w)/(1+λ)` otherwise, then
`‖vv - DAz‖²_t ≤ (q Cb)² (d! d) ‖a - DA‖²_{t+1} + ‖a - DA‖²_t`. -/
theorem companion_err (hd : 2 ≤ d) (b : Factor d) {Cb : ℝ} (hCb : 0 < Cb)
    (hb : ∀ t w ℓ, Cb⁻¹ ≤ b t w ℓ) (t : ℕ) (π : Word d t → Equiv.Perm (Fin d))
    (hπ : ∀ w : Word d t, T.live w → (∃ ℓ, T.live (ext w ℓ)) → T.live (ext w (π w, pos0 hd)))
    (a vv : Fn d)
    (hv : ∀ w : Word d t, T.live w → vv t w =
      if ∃ ℓ, T.live (ext w ℓ) then qd d * a (t + 1) (ext w (π w, pos0 hd)) / b t w (π w, pos0 hd)
      else a t w / (1 + lamc d)) :
    T.levelNormSq (vv - T.exactV b) t ≤
      (qd d * Cb) ^ 2 * ((d.factorial * d : ℕ) : ℝ) * T.levelNormSq (a - T.exactA b) (t + 1) +
        T.levelNormSq (a - T.exactA b) t := by
  have hq := qd_pos hd
  have hl : 0 < 1 + lamc d := by linarith [lamc_pos hd]
  have hbpos : ∀ t w ℓ, 0 < b t w ℓ := fun t w ℓ => lt_of_lt_of_le (inv_pos.2 hCb) (hb t w ℓ)
  set M : ℝ := ((d.factorial * d : ℕ) : ℝ) with hMdef
  have hM : 0 < M := by
    rw [hMdef]
    have : 0 < d.factorial * d := Nat.mul_pos (Nat.factorial_pos d) (by omega)
    exact_mod_cast this
  have hmass : mass d t = M * mass d (t + 1) := by
    unfold mass
    rw [pow_succ, ← hMdef]
    field_simp
  have hm1 : 0 ≤ mass d (t + 1) := by unfold mass; positivity
  set E : Fn d := a - T.exactA b with hE
  -- the child map
  set φ : Word d t → Word d (t + 1) := fun w => ext w (π w, pos0 hd) with hφ
  have hφinj : Function.Injective φ := by
    intro w₁ w₂ h
    have := congrArg Fin.tail h
    simpa [hφ, ext] using this
  -- pointwise bound
  have hpt : ∀ w : Word d t, (if T.live w then mass d t * ((vv - T.exactV b) t w) ^ 2 else 0) ≤
      (qd d * Cb) ^ 2 * M * (if T.live w ∧ (∃ ℓ, T.live (ext w ℓ)) then
          mass d (t + 1) * (E (t + 1) (φ w)) ^ 2 else 0) +
        (if T.live w then mass d t * (E t w) ^ 2 else 0) := by
    intro w
    by_cases hw : T.live w
    · rw [if_pos hw, if_pos hw]
      have hmt : 0 ≤ mass d t := by unfold mass; positivity
      by_cases hlc : ∃ ℓ, T.live (ext w ℓ)
      · rw [if_pos ⟨hw, hlc⟩]
        have hb0 := hbpos t w (π w, pos0 hd)
        have hval : (vv - T.exactV b) t w = qd d / b t w (π w, pos0 hd) * E (t + 1) (φ w) := by
          simp only [Pi.sub_apply, hv w hw, if_pos hlc, T.exactV_eq_child hd b hbpos w (π w), hE, hφ]
          field_simp
        rw [hval, hmass]
        have hqb : (qd d / b t w (π w, pos0 hd)) ^ 2 ≤ (qd d * Cb) ^ 2 := by
          have h1 : (b t w (π w, pos0 hd))⁻¹ ≤ Cb := by
            have := inv_anti₀ (inv_pos.2 hCb) (hb t w (π w, pos0 hd))
            rwa [inv_inv] at this
          have h2 : qd d / b t w (π w, pos0 hd) ≤ qd d * Cb := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left h1 hq.le
          exact pow_le_pow_left₀ (by positivity) h2 2
        have hE2 : 0 ≤ E (t + 1) (φ w) ^ 2 := sq_nonneg _
        have hE2' : 0 ≤ mass d t * E t w ^ 2 := mul_nonneg hmt (sq_nonneg _)
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left hqb (mul_nonneg (mul_nonneg hM.le hm1) hE2)
        nlinarith
      · rw [if_neg (fun h => hlc h.2)]
        have hval : (vv - T.exactV b) t w = E t w / (1 + lamc d) := by
          have hnc : ∀ ℓ, ¬ T.live (ext w ℓ) := fun ℓ h => hlc ⟨ℓ, h⟩
          simp only [Pi.sub_apply, hv w hw, if_neg hlc, T.exactV_eq_noChild hd b w hw hnc, hE]
          field_simp
        rw [hval, div_pow]
        have h1 : 1 ≤ (1 + lamc d) ^ 2 := one_le_pow₀ (by linarith [lamc_pos hd])
        have h2 : E t w ^ 2 / (1 + lamc d) ^ 2 ≤ E t w ^ 2 :=
          div_le_self (sq_nonneg _) h1
        have := mul_le_mul_of_nonneg_left h2 hmt
        linarith
    · rw [if_neg hw, if_neg hw, if_neg (fun h => hw h.1)]
      simp
  -- summing
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Word d t))) => hpt w
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  -- the child sum is at most the next level norm
  have hchild : ∑ w : Word d t, (if T.live w ∧ (∃ ℓ, T.live (ext w ℓ)) then
      mass d (t + 1) * (E (t + 1) (φ w)) ^ 2 else 0) ≤ T.levelNormSq E (t + 1) := by
    unfold levelNormSq
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w' => mass d (t + 1) * (E (t + 1) w') ^ 2)
      (fun x _ y _ h => hφinj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg hm1 (sq_nonneg _))
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hw'
    obtain ⟨hlw, hlc⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hπ w hlw hlc⟩
  have hK : 0 ≤ (qd d * Cb) ^ 2 * M := by positivity
  have := mul_le_mul_of_nonneg_left hchild hK
  unfold levelNormSq at this ⊢
  linarith

end DeletionTree

end CritFPTAS
