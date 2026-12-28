import CritFPTAS.ScaleL2Defs

/-!
# Lemma 2 (round 6): the averaging over ordered pairs and the limiting constant (L2-ALG)

Source: `proof/scale.md` §4 lines 126–141.

* `l2_sym`: `Σ_σ F(σ p, σ p')` does not depend on the pair of distinct positions `(p, p')`;
* `l2_count`: `#{i < j} = d(d-1)/2`;
* `l2_alg`: if `2|g| ≤ K₁ (1/d) Σ_k c_k (1/d!) Σ_σ A(σ,k)` with `A(σ,k) ≤ K_p C(σ k, σ(k+1)) + E(σ,k)`
  and `c · E_ℓ[Σ_{b later} C(a,b) + d Σ_{b earlier} C(a,b)] ≤ H`, then `K₁K_p ≤ 3ρc` gives
  `2|g| ≤ ρH + K₁ (1/d) Σ_k c_k (1/d!) Σ_σ E(σ,k)`: the clean values `C ≥ 0` enter both sides
  through the single quantity `Q = Σ_σ C(σ 0, σ 1)`, with weights `(d²-1)/6` and `(d²-1)/2`;
* `l2_const`: `(√(1-q)/q) √p_e = r/(d-1) ≤ (1-qr)(1+√3)` and `1 - qr > 0`.
-/

namespace CritFPTAS

open Finset DeletionTree

/-- Sums over permutations of a function of the images of two distinct positions do not depend on
the positions. -/
theorem l2_sym {d : ℕ} (hd : 2 ≤ d) (F : Fin d → Fin d → ℝ) (p p' : Fin d) (hpp : p ≠ p') :
    ∑ σ : Equiv.Perm (Fin d), F (σ p) (σ p') =
      ∑ σ : Equiv.Perm (Fin d), F (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) := by
  set o : Fin d := ⟨0, by omega⟩ with ho
  set e : Fin d := ⟨1, by omega⟩ with he
  have hoe : o ≠ e := by simp [ho, he, Fin.ext_iff]
  set p'' := Equiv.swap o p p' with hp''
  have hp''o : p'' ≠ o := by
    intro h
    apply hpp
    have h2 : Equiv.swap o p p'' = Equiv.swap o p o := by rw [h]
    rw [hp'', Equiv.swap_apply_self, Equiv.swap_apply_left] at h2
    exact h2.symm
  set τ := Equiv.swap o p * Equiv.swap e p'' with hτ
  have hτo : τ o = p := by
    rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hoe hp''o.symm,
      Equiv.swap_apply_left]
  have hτe : τ e = p' := by
    rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hp'', Equiv.swap_apply_self]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, hτo, hτe]

/-- `#{(i,j) : i < j} = d(d-1)/2`. -/
theorem l2_count (d : ℕ) :
    ∑ i : Fin d, ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have h1 : ∀ i j : Fin d, (if i < j then (1 : ℝ) else 0) + (if j < i then 1 else 0) +
      (if i = j then 1 else 0) = 1 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ i : Fin d, ∑ j : Fin d, ((if i < j then (1 : ℝ) else 0) + (if j < i then 1 else 0) +
      (if i = j then 1 else 0)) = (d : ℝ) * d := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h3 : ∑ i : Fin d, ∑ j : Fin d, (if j < i then (1 : ℝ) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) := Finset.sum_comm
  have h4 : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) = d := by
    simp [Finset.sum_ite_eq]
  simp only [Finset.sum_add_distrib] at h2
  rw [h3, h4] at h2
  linarith

/-- **L2-ALG.** The combination of the row bound, the clean comparison and the absorption bound. -/
theorem l2_alg {d : ℕ} (hd : 2 ≤ d) (Cv : Fin d → Fin d → ℝ) (hCv : ∀ a b, 0 ≤ Cv a b)
    (A E : Equiv.Perm (Fin d) → ℕ → ℝ) (G H K₁ Kp ρ c : ℝ)
    (hG : G ≤ K₁ * ((1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ, A σ k)))
    (hA : ∀ σ k (h : k + 1 < d), A σ k ≤ Kp * Cv (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩) + E σ k)
    (hH : c * avgL (fun ℓ : Letter d => ∑ b : Fin d, (if b = ℓ.1 ℓ.2 then 0 else
      if ℓ.2 < ℓ.1.symm b then Cv (ℓ.1 ℓ.2) b else (d : ℝ) * Cv (ℓ.1 ℓ.2) b)) ≤ H)
    (hK : K₁ * Kp ≤ 3 * ρ * c) (hK₁ : 0 ≤ K₁) (hρ : 0 ≤ ρ) :
    G ≤ ρ * H + K₁ * ((1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ, E σ k)) := by
  classical
  have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  set Q : ℝ := ∑ σ : Equiv.Perm (Fin d), Cv (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩) with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun σ _ => hCv _ _
  set Y : ℝ := ((d : ℝ) - 1) * ((d : ℝ) + 1) * Q / d.factorial with hY
  have hY0 : 0 ≤ Y := by
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    positivity
  set SE : ℝ := (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ, E σ k) with hSE
  have hck : ∀ k ∈ range (d - 1), 0 ≤ ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) := by
    intro k hk
    have hk' : k + 1 < d := by rw [Finset.mem_range] at hk; omega
    have : (k : ℝ) + 1 < d := by exact_mod_cast hk'
    exact mul_nonneg (by positivity) (by linarith)
  -- the `g` side
  have hside : (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
      ((1 / (d.factorial : ℝ)) * ∑ σ, A σ k) ≤ Kp * Y / 6 + SE := by
    have hk : ∀ k ∈ range (d - 1), ∑ σ, A σ k ≤ Kp * Q + ∑ σ, E σ k := by
      intro k hk
      have hk' : k + 1 < d := by rw [Finset.mem_range] at hk; omega
      have hsym := l2_sym hd Cv ⟨k, by omega⟩ ⟨k + 1, hk'⟩ (by simp [Fin.ext_iff])
      calc ∑ σ, A σ k ≤ ∑ σ : Equiv.Perm (Fin d), (Kp * Cv (σ ⟨k, by omega⟩) (σ ⟨k + 1, hk'⟩) + E σ k) :=
            Finset.sum_le_sum fun σ _ => hA σ k hk'
        _ = Kp * Q + ∑ σ, E σ k := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsym]
    have hcsum := sibling_coeff_sum d
    calc (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
          ((1 / (d.factorial : ℝ)) * ∑ σ, A σ k)
        ≤ (1 / (d : ℝ)) * ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
          ((1 / (d.factorial : ℝ)) * (Kp * Q + ∑ σ, E σ k)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk' => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk k hk') (by positivity))
            (hck k hk')
      _ = (1 / (d : ℝ)) * ((1 / (d.factorial : ℝ) * (Kp * Q)) *
            ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) +
            ∑ k ∈ range (d - 1), ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
              ((1 / (d.factorial : ℝ)) * ∑ σ, E σ k)) := by
          congr 1
          rw [Finset.sum_congr rfl fun (k : ℕ) _ => (show ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) *
              ((1 / (d.factorial : ℝ)) * (Kp * Q + ∑ σ, E σ k)) =
              (1 / (d.factorial : ℝ) * (Kp * Q)) * (((k : ℝ) + 1) * ((d : ℝ) - 1 - k)) +
                ((k : ℝ) + 1) * ((d : ℝ) - 1 - k) * ((1 / (d.factorial : ℝ)) * ∑ σ, E σ k) by ring),
            Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = Kp * Y / 6 + SE := by
          rw [mul_add, hcsum, hSE]
          congr 1
          rw [hY]
          field_simp
          try ring
  -- the `H` side
  have hav : avgL (fun ℓ : Letter d => ∑ b : Fin d, (if b = ℓ.1 ℓ.2 then 0 else
      if ℓ.2 < ℓ.1.symm b then Cv (ℓ.1 ℓ.2) b else (d : ℝ) * Cv (ℓ.1 ℓ.2) b)) = Y / 2 := by
    rw [am_avgL_eq]
    have e1 : ∀ (π : Equiv.Perm (Fin d)) (i : Fin d), (∑ b : Fin d, (if b = π i then 0 else
        if i < π.symm b then Cv (π i) b else (d : ℝ) * Cv (π i) b)) =
        ∑ j : Fin d, (if j = i then 0 else if i < j then Cv (π i) (π j) else (d : ℝ) * Cv (π i) (π j)) := by
      intro π i
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [π.injective.eq_iff, Equiv.symm_apply_apply]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ i : Fin d, ∑ π : Equiv.Perm (Fin d), ∑ j : Fin d, (if j = i then 0 else
        if i < j then Cv (π i) (π j) else (d : ℝ) * Cv (π i) (π j)) =
        ∑ j : Fin d, ((if i < j then (1 : ℝ) else 0) + (d : ℝ) * (if j < i then 1 else 0)) * Q := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hs := l2_sym hd Cv i j (Ne.symm hji)
        rcases lt_or_gt_of_ne (Ne.symm hji) with h | h
        · simp only [hji, if_false, h, if_true, not_lt.2 h.le]
          rw [hs]; ring
        · simp only [hji, if_false, not_lt.2 h.le, h, if_true]
          rw [← Finset.mul_sum, hs]; ring
    simp only [e2]
    have e3 : ∑ i : Fin d, ∑ j : Fin d, ((if i < j then (1 : ℝ) else 0) + (d : ℝ) * (if j < i then 1 else 0)) * Q
        = (1 + d) * ((d : ℝ) * ((d : ℝ) - 1) / 2) * Q := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h3 : ∑ i : Fin d, ∑ j : Fin d, (if j < i then (1 : ℝ) else 0) =
          ∑ i : Fin d, ∑ j : Fin d, (if i < j then (1 : ℝ) else 0) := Finset.sum_comm
      rw [h3, l2_count d]
      ring
    rw [e3, hY]
    push_cast
    field_simp
    ring
  rw [hav] at hH
  -- combine
  have h1 : G ≤ K₁ * (Kp * Y / 6 + SE) := le_trans hG (mul_le_mul_of_nonneg_left hside hK₁)
  have h2 : K₁ * Kp * Y ≤ 3 * ρ * c * Y := mul_le_mul_of_nonneg_right hK hY0
  have h3 : ρ * (c * (Y / 2)) ≤ ρ * H := mul_le_mul_of_nonneg_left hH hρ
  nlinarith

/-- The limiting constant: `(√(1-q)/q)·√p_e = r/(d-1) ≤ (1 - qr)(1+√3)`, and `1 - qr > 0`. -/
theorem l2_const {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (1 - qd d) / qd d * Real.sqrt (l2pe d) ≤ (1 - qd d * l2r d) * (1 + Real.sqrt 3) ∧
      0 < 1 - qd d * l2r d := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < (d : ℝ) ^ 2 - d + 1 := by nlinarith
  set s := Real.sqrt ((d : ℝ) ^ 2 - d + 1) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = (d : ℝ) ^ 2 - d + 1 := Real.sq_sqrt hpos.le
  have hsd : (d : ℝ) - 1 < s := by nlinarith
  have hkey := lemma2_ratio_le hd
  rw [← hs] at hkey
  have hkey' : s + d - 1 ≤ ((d : ℝ) - 1) * (1 + Real.sqrt 3) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hkey
    nlinarith
  have hq : qd d = ((d : ℝ) - 1) / d := rfl
  have hr : l2r d = (d : ℝ) / s := rfl
  have h1qr : 1 - qd d * l2r d = (s - (d - 1)) / s := by
    rw [hq, hr]; field_simp
  have hsq : Real.sqrt (1 - qd d) * Real.sqrt (l2pe d) = 1 / s := by
    rw [← Real.sqrt_mul (by rw [hq]; rw [sub_nonneg, div_le_one hdp]; linarith)]
    have : (1 - qd d) * l2pe d = (1 / s) ^ 2 := by
      rw [hq, l2pe, div_pow, hs2]; field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hL : Real.sqrt (1 - qd d) / qd d * Real.sqrt (l2pe d) = (d : ℝ) / (s * ((d : ℝ) - 1)) := by
    rw [div_mul_eq_mul_div, hsq, hq]
    field_simp
  constructor
  · rw [hL, h1qr, div_le_iff₀ (by positivity)]
    have h4 : (s - (d - 1)) * (s + d - 1) = d := by nlinarith
    have h5 : (s - (d - 1)) * (s + d - 1) ≤ (s - (d - 1)) * (((d : ℝ) - 1) * (1 + Real.sqrt 3)) :=
      mul_le_mul_of_nonneg_left hkey' (by linarith)
    have h6 : (s - (d - 1)) / s * (1 + Real.sqrt 3) * (s * ((d : ℝ) - 1)) =
        (s - (d - 1)) * (((d : ℝ) - 1) * (1 + Real.sqrt 3)) := by
      field_simp
    rw [h6]
    linarith
  · rw [h1qr]; exact div_pos (by linarith) hs0

end CritFPTAS
