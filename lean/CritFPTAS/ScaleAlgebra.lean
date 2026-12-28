import CritFPTAS.Residuals

/-!
# Deterministic algebra behind the moment theorem (`proof/scale.md` §§1, 4)

* `Aw_mul_Avee`: the primal and adjoint path weights multiply to `∏_moves d(1-z)`
  (`proof/scale.md` §1: `S_i + T_i = log(dp)` with `p = 1 - z`). In particular their product is
  `1` along any path of exactly critical vacancies `z = q`.
* `W_eq_Avee_div_Dw`: the adjoint weight used in the stability lemma is `A^∨ / D`.
* The constants of Lemma 2 of `proof/scale.md`: the endpoint occupancy `p_e = d/(d²-d+1)`, the
  identity `r/(3(d-1)(1-qr)) = (√(d²-d+1)+d-1)/(3(d-1))` with `r = √(d p_e)`, and the bound
  `≤ (1+√3)/3 < 1`. (V1 found this constant sharp in an extremal configuration.)
-/

namespace CritFPTAS

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

/-- The adjoint weight `A^∨` along a history (without the damping). -/
noncomputable def Avee : Fn d
  | 0, _ => 1
  | t + 1, w => Avee t (Fin.tail w) * T.Bw (Fin.tail w) (w 0).1 (w 0).2

/-- `∏_moves d (1 - z)` along a history. -/
noncomputable def prodDP : Fn d
  | 0, _ => 1
  | t + 1, w => prodDP t (Fin.tail w) * ((d : ℝ) * (1 - T.z (Fin.tail w)))

/-- **`A · A^∨ = ∏ d(1 - z)`** on live histories. -/
theorem Aw_mul_Avee (hd : 2 ≤ d) : ∀ (t : ℕ) (w : Word d t), T.live w →
    T.Aw t w * T.Avee t w = T.prodDP t w := by
  intro t
  induction t with
  | zero => intro w _; simp [Aw, Avee, prodDP]
  | succ t ih =>
    intro w hw
    have hext : ext (Fin.tail w) (w 0) = w := Fin.cons_self_tail w
    have hwt : T.live (Fin.tail w) :=
      T.live_of_ext (Fin.tail w) (w 0) (by rw [hext]; exact hw)
    have hq := (qd_pos hd).ne'
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hdne : (d : ℝ) ≠ 0 := by positivity
    have hz := (T.z_pos _ hwt).ne'
    have key : 1 / T.z (Fin.tail w) = 1 + 1 / ((d : ℝ) * qd d) *
        ∏ j : Fin d, T.zc (Fin.tail w) (w 0).1 j / qd d :=
      T.recurrence _ hwt _
    have hsplit : (∏ j ∈ Finset.univ.filter (fun j => j < (w 0).2),
        T.zc (Fin.tail w) (w 0).1 j / qd d) * T.Bw (Fin.tail w) (w 0).1 (w 0).2 =
        ∏ j : Fin d, T.zc (Fin.tail w) (w 0).1 j / qd d := by
      unfold Bw
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j < (w 0).2)]
      congr 1
      apply Finset.prod_congr
      · ext j
        simp [not_lt]
      · intros
        rfl
    have ih' := ih (Fin.tail w) hwt
    simp only [Aw, Avee, prodDP]
    rw [← ih']
    set P := ∏ j : Fin d, T.zc (Fin.tail w) (w 0).1 j / qd d with hP
    set z := T.z (Fin.tail w)
    have key2 : z / qd d * P = (d : ℝ) * (1 - z) := by
      field_simp at key
      field_simp
      linear_combination -key
    calc T.Aw t (Fin.tail w) * (z / qd d) *
          (∏ j ∈ Finset.univ.filter (fun j => j < (w 0).2), T.zc (Fin.tail w) (w 0).1 j / qd d) *
          (T.Avee t (Fin.tail w) * T.Bw (Fin.tail w) (w 0).1 (w 0).2)
        = T.Aw t (Fin.tail w) * T.Avee t (Fin.tail w) * (z / qd d) *
          ((∏ j ∈ Finset.univ.filter (fun j => j < (w 0).2), T.zc (Fin.tail w) (w 0).1 j / qd d) *
            T.Bw (Fin.tail w) (w 0).1 (w 0).2) := by ring
      _ = _ := by rw [hsplit, mul_assoc, key2]

/-- The adjoint weight of the stability lemma is `A^∨ / D`. -/
theorem W_eq_Avee_div_Dw (b : Factor d) (hb : ∀ t w ℓ, 0 < b t w ℓ) :
    ∀ (t : ℕ) (w : Word d t), T.W b t w = T.Avee t w / Dw b t w := by
  have _ := hb  -- positivity of `b` is not needed: the identity holds in any field
  intro t
  induction t with
  | zero => intro w; simp [W, Avee, Dw]
  | succ t ih =>
    intro w
    simp only [W, Avee, Dw]
    rw [ih (Fin.tail w)]
    ring

end DeletionTree

/-- Endpoint occupancy in Lemma 2: `λ_c q^{d-1} / (1 + λ_c q^{d-1}) = d/(d²-d+1)`. -/
theorem pe_eq {d : ℕ} (hd : 2 ≤ d) :
    lamc d * qd d ^ (d - 1) / (1 + lamc d * qd d ^ (d - 1)) = (d : ℝ) / ((d : ℝ) ^ 2 - d + 1) := by
  have hpow := lamc_mul_qd_pow hd
  have hq := (qd_pos hd).ne'
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at hpow
  push_cast at hpow ⊢
  simp only [add_sub_cancel_right] at hpow
  have hqv : qd (m + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    unfold qd; push_cast; ring
  have hx : lamc (m + 1) * qd (m + 1) ^ m = ((m : ℝ) + 1) / (m : ℝ) ^ 2 := by
    have h1 : lamc (m + 1) * qd (m + 1) ^ m = 1 / (m : ℝ) / qd (m + 1) := by
      rw [← hpow]; field_simp
    rw [h1, hqv]
    field_simp
  rw [hx]
  have hden : ((m : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) + 1 ≠ 0 := by nlinarith
  have hden2 : 1 + ((m : ℝ) + 1) / (m : ℝ) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden2 hden]
  field_simp
  ring

/-- Algebraic core of `lemma2_ratio_eq`, for any `s > 0` with `s² = d²-d+1`. -/
private theorem scale_ratio_aux (d s : ℝ) (hd : 2 ≤ d) (hs : 0 < s)
    (hs2 : s ^ 2 = d ^ 2 - d + 1) :
    d / s / (3 * (d - 1) * (1 - (d - 1) / d * (d / s))) = (s + d - 1) / (3 * (d - 1)) := by
  have hsd : d - 1 < s := by nlinarith
  have hdne : d ≠ 0 := by positivity
  have hd1 : 0 < d - 1 := by linarith
  have hsne : s ≠ 0 := hs.ne'
  have hgap : 0 < s - d + 1 := by linarith
  have h1qr : 1 - (d - 1) / d * (d / s) = (s - d + 1) / s := by
    field_simp
    ring
  rw [h1qr, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination -hs2

/-- The limiting ratio of Lemma 2: with `r = d/√(d²-d+1)` (so `r² = d p_e`),
`r / (3(d-1)(1 - q r)) = (√(d²-d+1) + d - 1)/(3(d-1))`. -/
theorem lemma2_ratio_eq {d : ℕ} (hd : 2 ≤ d) :
    let r := (d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 - d + 1)
    r / (3 * ((d : ℝ) - 1) * (1 - qd d * r)) =
      (Real.sqrt ((d : ℝ) ^ 2 - d + 1) + d - 1) / (3 * ((d : ℝ) - 1)) := by
  intro r
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnn : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d + 1 := by nlinarith
  have hpos : (0 : ℝ) < (d : ℝ) ^ 2 - d + 1 := by nlinarith
  unfold qd
  exact scale_ratio_aux (d : ℝ) _ hd2 (Real.sqrt_pos.mpr hpos) (Real.sq_sqrt hnn)

/-- `r² = d p_e` for `r = d/√(d²-d+1)`. -/
theorem lemma2_r_sq {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) / Real.sqrt ((d : ℝ) ^ 2 - d + 1)) ^ 2 = d * ((d : ℝ) / ((d : ℝ) ^ 2 - d + 1)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnn : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d + 1 := by nlinarith
  rw [div_pow, Real.sq_sqrt hnn]
  ring

/-- The Lemma 2 ratio is at most `(1+√3)/3` (equality at `d = 2`). -/
theorem lemma2_ratio_le {d : ℕ} (hd : 2 ≤ d) :
    (Real.sqrt ((d : ℝ) ^ 2 - d + 1) + d - 1) / (3 * ((d : ℝ) - 1)) ≤ (1 + Real.sqrt 3) / 3 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsle : Real.sqrt ((d : ℝ) ^ 2 - d + 1) ≤ Real.sqrt 3 * ((d : ℝ) - 1) := by
    calc Real.sqrt ((d : ℝ) ^ 2 - d + 1) ≤ Real.sqrt (3 * ((d : ℝ) - 1) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = Real.sqrt 3 * ((d : ℝ) - 1) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd1.le]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `(1+√3)/3 < 1`: the strict margin of Lemma 2. -/
theorem lemma2_margin : (1 + Real.sqrt 3) / 3 < 1 := by
  have h : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

end CritFPTAS
