import CritFPTAS.LOPercLemmas

/-!
# loperc node A17a `zvec_yvec_gram` (the Gram identities of the explicit block coordinates)

Frozen statement: `LOPercNodes.lean:286` (`CritFPTAS.LOPerc.zvec_yvec_gram`, v1 sub-node of A15,
A17); design report `formalization/reports/LOPERC-design.md` §4, §12.  `may_assume`: none.

Source: learner.md Lemma 9, "Build the realization of Lemma 4 *explicitly*. Layer-`j` images are
the columns of `F_j`, in block `ℝ^{N_j}`. Aggregates are `Z_{j+1} := F_j V_j^T`. Extended aggregates
are `Ẑ_j := Z_j ⊕ √ε̃ I_r`"; report §9 R1: "one lemma `sum_wdt` (sum over `W` = sum over block, then
`inl`/`inr` offsets), proved once".

## Proof

`ZYG.sum_wdt`: a sum over the width `W = (t+1)(N + (r+1))` is a sum over blocks of the `inl`
(image) and `inr` (noise/start) offsets (`Fintype.sum_equiv finProdFinEquiv`,
`Fintype.sum_prod_type`, `Fintype.sum_equiv finSumFinEquiv`, `Fintype.sum_sum_type`).  The
coordinate lemmas `ZYG.zvec_inl`, `ZYG.zvec_inr`, `ZYG.yvec_inl`, `ZYG.yvec_inr`, `ZYG.uvec_idx`
evaluate the vectors at decoded indices (`Equiv.symm_apply_apply`).  The noise offsets are summed
by `Fin.sum_univ_castSucc` (`ZYG.noise_sum`: noise offset `q < r` never equals the start offset
`r`).  Identities (iv) and (v) are pointwise: decode `α` by the surjectivity of the two
equivalences; `zcoord` at block `0` is `0` (`Fin.cases_zero`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix

variable {V : Type} [DecidableEq V] {d : ℕ}

namespace ZYG

/-- **Sum over the width** (report §9 R1): block by block, the image offsets `inl k` then the
noise/start offsets `inr q`. -/
theorem sum_wdt (o : ObjRepT V d) (t : ℕ) {M : Type*} [AddCommMonoid M]
    (g : Fin (wdt o t) → M) :
    ∑ α, g α = ∑ b : Fin (t + 1),
      ((∑ k : Fin (nH o), g (finProdFinEquiv (b, finSumFinEquiv (Sum.inl k)))) +
        ∑ q : Fin (o.r + 1), g (finProdFinEquiv (b, finSumFinEquiv (Sum.inr q)))) := by
  rw [← Fintype.sum_equiv finProdFinEquiv (fun p => g (finProdFinEquiv p)) g (fun _ => rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Fintype.sum_equiv finSumFinEquiv (fun x => g (finProdFinEquiv (b, finSumFinEquiv x))) _
    (fun _ => rfl), Fintype.sum_sum_type]

theorem zvec_inl (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r)
    (b : Fin (t + 1)) (k : Fin (nH o)) :
    zvec o t s F j q (finProdFinEquiv (b, finSumFinEquiv (Sum.inl k))) =
      if b = j then zcoord o t F j k q else 0 := by
  simp only [zvec, Equiv.symm_apply_apply]

theorem zvec_inr (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (j : Fin (t + 1)) (q : Fin o.r)
    (b : Fin (t + 1)) (x : Fin (o.r + 1)) :
    zvec o t s F j q (finProdFinEquiv (b, finSumFinEquiv (Sum.inr x))) =
      if b = j then
        (if (x : ℕ) = q then s else if (x : ℕ) = o.r then (if (j : ℕ) = 0 then o.f q else 0) else 0)
      else 0 := by
  simp only [zvec, Equiv.symm_apply_apply]

theorem succ_iff {t : ℕ} (b : Fin (t + 1)) (j : Fin t) : ((b : ℕ) = j + 1) ↔ b = j.succ := by
  rw [Fin.ext_iff, Fin.val_succ]

theorem yvec_inl (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (a : Fin (nH o)) (b : Fin (t + 1)) (k : Fin (nH o)) :
    yvec o t F j a (finProdFinEquiv (b, finSumFinEquiv (Sum.inl k))) =
      if b = j.succ then F j k a else 0 := by
  simp only [yvec, Equiv.symm_apply_apply, succ_iff]

theorem yvec_inr (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (a : Fin (nH o)) (b : Fin (t + 1)) (x : Fin (o.r + 1)) :
    yvec o t F j a (finProdFinEquiv (b, finSumFinEquiv (Sum.inr x))) = 0 := by
  simp only [yvec, Equiv.symm_apply_apply, ite_self]

theorem uvec_idx (o : ObjRepT V d) (t : ℕ) (b : Fin (t + 1)) (x : Fin (nH o) ⊕ Fin (o.r + 1)) :
    uvec o t (finProdFinEquiv (b, finSumFinEquiv x)) =
      if b = 0 ∧ x = Sum.inr (Fin.last o.r) then 1 else 0 := by
  unfold uvec uIdx
  congr 1
  apply propext
  rw [Fin.val_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Equiv.apply_eq_iff_eq]

theorem zcoord_zero (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (k : Fin (nH o)) (q : Fin o.r) : zcoord o t F 0 k q = 0 := by
  simp only [zcoord, Fin.cases_zero]

theorem zcoord_succ (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (k : Fin (nH o)) (q : Fin o.r) :
    zcoord o t F j.succ k q = ∑ a, F j k a * vmat o j q a := by
  simp only [zcoord, Fin.cases_succ]

/-- **The noise offsets**: offset `x < r` carries the noise of row `x`, offset `r` the start
coordinate; a noise offset `q < r` never equals the start offset `r`. -/
theorem noise_sum (r : ℕ) (q q' : Fin r) (s s' c c' : ℚ) :
    ∑ x : Fin (r + 1), (if (x : ℕ) = q then s else if (x : ℕ) = r then c else 0) *
        (if (x : ℕ) = q' then s' else if (x : ℕ) = r then c' else 0) =
      (if q = q' then s * s' else 0) + c * c' := by
  rw [Fin.sum_univ_castSucc]
  have hlt : ∀ i : Fin r, (i : ℕ) ≠ r := fun i => i.isLt.ne
  have hq : r ≠ (q : ℕ) := (hlt q).symm
  have hq' : r ≠ (q' : ℕ) := (hlt q').symm
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_inj, hlt, hq, hq', if_false, if_true,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, mul_ite, mul_zero]
  by_cases h : q = q' <;> simp [h, eq_comm]

end ZYG

open ZYG

/-- **A17a. The Gram identities of the explicit block coordinates** (frozen statement
`LOPercNodes.lean:286`, `CritFPTAS.LOPerc.zvec_yvec_gram`). -/
theorem zvec_yvec_gram_proof (o : ObjRepT V d) (t : ℕ) (s : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :
    (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
      ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
        if j = j' then
          (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
            (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
        else 0) ∧
    (∀ (j j' : Fin t) (a b : Fin (nH o)),
      ∑ α, yvec o t F j a α * yvec o t F j' b α =
        if j = j' then ∑ k, F j k a * F j k b else 0) ∧
    (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
      ∑ α, yvec o t F j a α * zvec o t s F j' q α =
        if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
    (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
    (∀ (j : Fin t) (p : Fin o.r),
      zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (i) the Gram matrix of the extended aggregates
    intro j j' q q'
    rw [sum_wdt]
    simp only [zvec_inl, zvec_inr]
    by_cases hj : j = j'
    · subst hj
      rw [if_pos rfl, Finset.sum_eq_single j]
      · simp only [if_true]
        rw [noise_sum]
        by_cases h0 : (j : ℕ) = 0
        · simp only [h0, if_true, add_assoc]
        · simp only [h0, if_false, mul_zero, add_zero]
      · intro b _ hb
        simp only [hb, if_false, mul_zero, Finset.sum_const_zero, add_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      by_cases hb : b = j
      · subst hb
        simp only [hj, if_false, mul_zero, Finset.sum_const_zero, add_zero]
      · simp only [hb, if_false, zero_mul, Finset.sum_const_zero, add_zero]
  · -- (ii) the Gram matrix of the images
    intro j j' a b
    rw [sum_wdt]
    simp only [yvec_inl, yvec_inr, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hj : j = j'
    · subst hj
      rw [if_pos rfl, Finset.sum_eq_single j.succ]
      · simp only [if_true]
      · intro b' _ hb
        simp only [hb, if_false, mul_zero, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero (fun b' _ => ?_)
      by_cases hb : b' = j.succ
      · subst hb
        have : j.succ ≠ j'.succ := fun h => hj (Fin.succ_injective _ h)
        simp only [this, if_false, mul_zero, Finset.sum_const_zero]
      · simp only [hb, if_false, zero_mul, Finset.sum_const_zero]
  · -- (iii) images against aggregates
    intro j a j' q
    rw [sum_wdt]
    simp only [yvec_inl, yvec_inr, zvec_inl, zero_mul, Finset.sum_const_zero, add_zero]
    have hiff : ((j : ℕ) + 1 = j') ↔ j.succ = j' := by
      rw [Fin.ext_iff, Fin.val_succ]
    by_cases hj : j.succ = j'
    · subst hj
      rw [if_pos (hiff.mpr rfl), Finset.sum_eq_single j.succ]
      · simp only [if_true]
      · intro b' _ hb
        simp only [hb, if_false, zero_mul, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg (fun h => hj (hiff.mp h))]
      refine Finset.sum_eq_zero (fun b' _ => ?_)
      by_cases hb : b' = j.succ
      · subst hb
        simp only [hj, if_false, mul_zero, Finset.sum_const_zero]
      · simp only [hb, if_false, zero_mul, Finset.sum_const_zero]
  · -- (iv) `Z_0(q) = f_q u`
    intro q
    funext α
    obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective α
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective y
    rw [uvec_idx]
    cases x with
    | inl k =>
      rw [zvec_inl, zcoord_zero]
      simp
    | inr x =>
      rw [zvec_inr]
      by_cases hb : b = 0
      · subst hb
        by_cases hx : x = Fin.last o.r
        · subst hx
          have hq : (o.r : ℕ) ≠ q := (q.isLt.ne).symm
          simp [hq]
        · have hx' : (x : ℕ) ≠ o.r := fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
          simp [hx, hx']
      · simp [hb]
  · -- (v) `Z_{j+1}(p) = Σ_a V_j[p,a] Y_{j,a}`
    intro j p
    funext α
    obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective α
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective y
    cases x with
    | inl k =>
      rw [zvec_inl]
      simp only [yvec_inl]
      by_cases hb : b = j.succ
      · simp only [hb, if_true, zcoord_succ]
        exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
      · simp only [hb, if_false, mul_zero, Finset.sum_const_zero]
    | inr x =>
      rw [zvec_inr]
      simp only [yvec_inr, mul_zero, Finset.sum_const_zero, Fin.val_succ,
        Nat.add_one_ne_zero, if_false, ite_self]

end CritFPTAS.LOPerc.N
