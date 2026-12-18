import CriticalCounting.Walks.Prop31.Final.TinyErr

/-!
# Walks Prop 3.1, lane L18 (Final): the total error term of (eq:one) is at most `2`

Blueprint B4.4 / B4.2.14 ("terms `δ` summed over lengths, indices and word types cost `e^{O(L)}δ`").
Per word type the error is `≤ c_E L^{k_E} e^{2L} e^{-L²}` (`perj_le`); summed over the outer prefix
tree (`≤ n+1`) and the `m ≤ 2(n+2)` word types, and with the crude term on the non-retained outer
prefixes, the total is `≤ 2` for `L` above an explicit threshold (`err_total_le`).
-/

noncomputable section

open Real Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d : ℕ} {L : ℝ}

lemma half_pow_kf_le (hL : 1 ≤ L) : (1 / 2 : ℝ) ^ kf L ≤ exp (-(5 * L ^ 2)) := by
  refine (half_pow_le _).trans (exp_le_exp.2 ?_)
  have : 10 * L ^ 2 ≤ (kf L : ℝ) := by unfold kf; exact Nat.le_ceil _
  linarith

/-- The constant of `perj_le`. -/
def cE (d : ℕ) (cN P D Cβ MB cRv : ℝ) : ℝ :=
  6 * cN ^ 2 * cRv * (((d : ℝ) * P) ^ 2 * 2 + 18 * (2 * (1 + 2 * |kappa d| + d) * D) ^ 2 * 121) +
    4 * ((2 * (Cβ * MB + 1) + 1) ^ 2 * 3 + 2 * (2 * (2 + 2 * MB) + 2) + 1)

set_option maxHeartbeats 1000000 in
/-- **One word type.** -/
lemma perj_le (hL : 1 ≤ L) {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hn : log ((n : ℝ) + 2) ≤ L) (hne : (n : ℝ) + 2 ≤ exp L)
    {N1 cN Pc P Cc D Cβ CM MB Ccr cRv : ℝ} {kN : ℕ}
    (hN0 : 0 ≤ N1) (hN : N1 ≤ cN * L ^ kN) (hP0 : 0 ≤ Pc) (hP : Pc ≤ P * L ^ 6)
    (hC0 : 0 ≤ Cc) (hC : Cc ≤ D * L ^ 4) (hCβ : 1 ≤ Cβ) (hCM : 1 ≤ CM) (hMB : CM ≤ MB * L ^ 4)
    (hCcr0 : 0 ≤ Ccr) (hCcr : Ccr ≤ 4 * exp (2 * L ^ 2)) (hcRv : 0 ≤ cRv) :
    6 * N1 * N1 * cRv * errW (d := d) Pc Cc (ηf L) (kf L) ℓ +
        errT Ccr (exp (2 * L ^ 2)) Cβ CM (ηf L) ((1 / 2 : ℝ) ^ kf L) (kf L) (kf L) ℓ ≤
      cE d cN P D Cβ MB cRv * L ^ (2 * kN + 12) * exp (2 * L) * exp (-(L ^ 2)) := by
  have hL0 : 0 ≤ L := by linarith
  have hη : ηf L = exp (-(L ^ 2)) := rfl
  have hE := exp_pos (-(L ^ 2))
  have he1 : 1 ≤ exp L := one_le_exp hL0
  have hnR : (n : ℝ) ≤ exp L := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcN : 0 ≤ cN := by
    by_contra h; push Not at h
    have : cN * L ^ kN < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hPp : 0 ≤ P := by
    by_contra h; push Not at h
    have : P * L ^ 6 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hDp : 0 ≤ D := by
    by_contra h; push Not at h
    have : D * L ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hMBp : 0 ≤ MB := by
    by_contra h; push Not at h
    have : MB * L ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hk := kf_le hL
  have hk0 : (0 : ℝ) ≤ kf L := Nat.cast_nonneg _
  have e2L : exp L * exp L = exp (2 * L) := by rw [← exp_add]; ring_nf
  -- `errW`
  have hW := errW_le_fac (d := d) (L := L) hℓn (Pc := Pc) (C := Cc) (kf L)
  set A0 := 2 * (1 + 2 * |kappa d| + (d : ℝ))
  have hA0 : 0 ≤ A0 := by positivity
  have hX : cXi d Cc = A0 * Cc := by unfold cXi; ring
  have hW' : ((d : ℝ) * Pc) ^ 2 * (2 * (n : ℝ) ^ 2) + 18 * cXi d Cc ^ 2 * (kf L : ℝ) ^ 2 ≤
      (((d : ℝ) * P) ^ 2 * 2 + 18 * (A0 * D) ^ 2 * 121) * L ^ 12 * exp (2 * L) := by
    rw [hX]
    have h1 : ((d : ℝ) * Pc) ^ 2 ≤ ((d : ℝ) * P) ^ 2 * L ^ 12 := by
      have : (d : ℝ) * Pc ≤ (d : ℝ) * P * L ^ 6 := by
        have := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
      calc ((d : ℝ) * Pc) ^ 2 ≤ ((d : ℝ) * P * L ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = _ := by ring
    have h2 : (n : ℝ) ^ 2 ≤ exp (2 * L) := by
      rw [← e2L, sq]; exact mul_le_mul hnR hnR hn0 (by positivity)
    have h3 : (A0 * Cc) ^ 2 * (kf L : ℝ) ^ 2 ≤ (A0 * D) ^ 2 * 121 * L ^ 12 := by
      have a1 : (A0 * Cc) ^ 2 ≤ (A0 * D) ^ 2 * L ^ 8 := by
        have : A0 * Cc ≤ A0 * D * L ^ 4 := by
          have := mul_le_mul_of_nonneg_left hC hA0; linarith
        calc (A0 * Cc) ^ 2 ≤ (A0 * D * L ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = _ := by ring
      have a2 : (kf L : ℝ) ^ 2 ≤ 121 * L ^ 4 := by
        calc (kf L : ℝ) ^ 2 ≤ (11 * L ^ 2) ^ 2 := pow_le_pow_left₀ hk0 hk 2
          _ = 121 * L ^ 4 := by ring
      calc (A0 * Cc) ^ 2 * (kf L : ℝ) ^ 2 ≤ ((A0 * D) ^ 2 * L ^ 8) * (121 * L ^ 4) :=
            mul_le_mul a1 a2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have he2 : 1 ≤ exp (2 * L) := one_le_exp (by linarith)
    have hL12 : 0 ≤ L ^ 12 := by positivity
    calc ((d : ℝ) * Pc) ^ 2 * (2 * (n : ℝ) ^ 2) + 18 * (A0 * Cc) ^ 2 * (kf L : ℝ) ^ 2
        ≤ ((d : ℝ) * P) ^ 2 * L ^ 12 * (2 * exp (2 * L)) +
            18 * ((A0 * D) ^ 2 * 121 * L ^ 12) * exp (2 * L) := by
          have t1 := mul_le_mul h1 (show 2 * (n : ℝ) ^ 2 ≤ 2 * exp (2 * L) by linarith)
            (by positivity) (by positivity)
          have t2 : 18 * (A0 * Cc) ^ 2 * (kf L : ℝ) ^ 2 ≤ 18 * ((A0 * D) ^ 2 * 121 * L ^ 12) * 1 := by
            calc 18 * (A0 * Cc) ^ 2 * (kf L : ℝ) ^ 2 = 18 * ((A0 * Cc) ^ 2 * (kf L : ℝ) ^ 2) := by
                  ring
              _ ≤ 18 * ((A0 * D) ^ 2 * 121 * L ^ 12) := by gcongr
              _ = _ := by ring
          have t3 : 18 * ((A0 * D) ^ 2 * 121 * L ^ 12) * 1 ≤
              18 * ((A0 * D) ^ 2 * 121 * L ^ 12) * exp (2 * L) :=
            mul_le_mul_of_nonneg_left he2 (by positivity)
          linarith
      _ = _ := by ring
  have hN2 : N1 * N1 ≤ cN ^ 2 * L ^ (2 * kN) := by
    have := mul_le_mul hN hN hN0 (by positivity)
    calc N1 * N1 ≤ cN * L ^ kN * (cN * L ^ kN) := this
      _ = _ := by rw [pow_mul]; ring
  have hWt : 6 * N1 * N1 * cRv * errW (d := d) Pc Cc (ηf L) (kf L) ℓ ≤
      6 * cN ^ 2 * cRv * (((d : ℝ) * P) ^ 2 * 2 + 18 * (A0 * D) ^ 2 * 121) *
        L ^ (2 * kN + 12) * exp (2 * L) * exp (-(L ^ 2)) := by
    have hW2 : errW (d := d) Pc Cc (ηf L) (kf L) ℓ ≤
        (((d : ℝ) * P) ^ 2 * 2 + 18 * (A0 * D) ^ 2 * 121) * L ^ 12 * exp (2 * L) *
          exp (-(L ^ 2)) := hW.trans (mul_le_mul_of_nonneg_right hW' hE.le)
    have hW0 : 0 ≤ errW (d := d) Pc Cc (ηf L) (kf L) ℓ := by
      unfold errW; have := (exp_pos (-(L ^ 2))).le; rw [← hη] at this; positivity
    calc 6 * N1 * N1 * cRv * errW (d := d) Pc Cc (ηf L) (kf L) ℓ
        = 6 * (N1 * N1) * cRv * errW (d := d) Pc Cc (ηf L) (kf L) ℓ := by ring
      _ ≤ 6 * (cN ^ 2 * L ^ (2 * kN)) * cRv *
          ((((d : ℝ) * P) ^ 2 * 2 + 18 * (A0 * D) ^ 2 * 121) * L ^ 12 * exp (2 * L) *
            exp (-(L ^ 2))) := by
          gcongr
      _ = _ := by rw [pow_add]; ring
  -- `errT`
  have hT := errT_le_fac hL hℓ1 hℓn hn hCcr0 (exp_pos (2 * L ^ 2)).le hCβ hCM (kf L)
  have hh := half_pow_kf_le hL
  have hfac : Ccr * exp (2 * L ^ 2) * (1 / 2 : ℝ) ^ kf L ≤ 4 * exp (-(L ^ 2)) := by
    have : exp (2 * L ^ 2) * exp (2 * L ^ 2) * exp (-(5 * L ^ 2)) = exp (-(L ^ 2)) := by
      rw [← exp_add, ← exp_add]; ring_nf
    calc Ccr * exp (2 * L ^ 2) * (1 / 2 : ℝ) ^ kf L
        ≤ (4 * exp (2 * L ^ 2)) * exp (2 * L ^ 2) * exp (-(5 * L ^ 2)) := by gcongr
      _ = 4 * exp (-(L ^ 2)) := by rw [mul_assoc 4, mul_assoc 4, this]
  have hbr : (n : ℝ) * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1) +
      2 * n * (2 * (L + 2 * CM + L ^ 2) + 2) + 1 ≤
      ((2 * (Cβ * MB + 1) + 1) ^ 2 * 3 + 2 * (2 * (2 + 2 * MB) + 2) + 1) * L ^ 9 * exp L := by
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
    have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
    have hL1' : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
    have b1 : 2 * (Cβ * CM + L ^ 2) + 1 ≤ (2 * (Cβ * MB + 1) + 1) * L ^ 4 := by
      have : Cβ * CM ≤ Cβ * MB * L ^ 4 := by
        have := mul_le_mul_of_nonneg_left hMB (by linarith : (0 : ℝ) ≤ Cβ); linarith
      linarith
    have b1' : (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 ≤ (2 * (Cβ * MB + 1) + 1) ^ 2 * L ^ 8 := by
      calc (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 ≤ ((2 * (Cβ * MB + 1) + 1) * L ^ 4) ^ 2 :=
            pow_le_pow_left₀ (by
              have h0 : 0 ≤ Cβ * CM := mul_nonneg (by linarith) (by linarith)
              have := sq_nonneg L; linarith) b1 2
        _ = _ := by ring
    have b2 : 2 * L + 1 ≤ 3 * L := by linarith
    have b3 : 2 * (L + 2 * CM + L ^ 2) + 2 ≤ (2 * (2 + 2 * MB) + 2) * L ^ 4 := by linarith
    have hL9 : L ^ 8 * L = L ^ 9 := by ring
    have hL49 : L ^ 4 ≤ L ^ 9 := pow_le_pow_right₀ hL (by norm_num)
    have hL19 : 1 ≤ L ^ 9 := one_le_pow₀ hL
    have p1 : (n : ℝ) * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1) ≤
        (2 * (Cβ * MB + 1) + 1) ^ 2 * 3 * L ^ 9 * exp L := by
      calc (n : ℝ) * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1)
          ≤ exp L * ((2 * (Cβ * MB + 1) + 1) ^ 2 * L ^ 8) * (3 * L) := by gcongr
        _ = _ := by rw [← hL9]; ring
    have p2 : 2 * (n : ℝ) * (2 * (L + 2 * CM + L ^ 2) + 2) ≤
        2 * (2 * (2 + 2 * MB) + 2) * L ^ 9 * exp L := by
      calc 2 * (n : ℝ) * (2 * (L + 2 * CM + L ^ 2) + 2)
          ≤ 2 * exp L * ((2 * (2 + 2 * MB) + 2) * L ^ 4) := by gcongr
        _ ≤ 2 * exp L * ((2 * (2 + 2 * MB) + 2) * L ^ 9) := by gcongr
        _ = _ := by ring
    have p3 : (1 : ℝ) ≤ L ^ 9 * exp L := one_le_mul_of_one_le_of_one_le hL19 he1
    linarith
  have hTt : errT Ccr (exp (2 * L ^ 2)) Cβ CM (ηf L) ((1 / 2 : ℝ) ^ kf L) (kf L) (kf L) ℓ ≤
      4 * ((2 * (Cβ * MB + 1) + 1) ^ 2 * 3 + 2 * (2 * (2 + 2 * MB) + 2) + 1) *
        L ^ (2 * kN + 12) * exp (2 * L) * exp (-(L ^ 2)) := by
    refine hT.trans ?_
    have hbr0 : 0 ≤ (n : ℝ) * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1) +
        2 * n * (2 * (L + 2 * CM + L ^ 2) + 2) + 1 := by positivity
    have hL9k : L ^ 9 ≤ L ^ (2 * kN + 12) := pow_le_pow_right₀ hL (by omega)
    have heL : exp L ≤ exp (2 * L) := exp_le_exp.2 (by linarith)
    calc Ccr * exp (2 * L ^ 2) * (1 / 2 : ℝ) ^ kf L *
          ((n : ℝ) * (2 * (Cβ * CM + L ^ 2) + 1) ^ 2 * (2 * L + 1) +
            2 * n * (2 * (L + 2 * CM + L ^ 2) + 2) + 1)
        ≤ 4 * exp (-(L ^ 2)) * (((2 * (Cβ * MB + 1) + 1) ^ 2 * 3 + 2 * (2 * (2 + 2 * MB) + 2) + 1) *
            L ^ 9 * exp L) := mul_le_mul hfac hbr hbr0 (by positivity)
      _ ≤ 4 * exp (-(L ^ 2)) * (((2 * (Cβ * MB + 1) + 1) ^ 2 * 3 + 2 * (2 * (2 + 2 * MB) + 2) + 1) *
            L ^ (2 * kN + 12) * exp (2 * L)) := by gcongr
      _ = _ := by ring
  unfold cE
  linarith [hWt, hTt]

/-- **The total error term.** -/
lemma err_total_le {ι : Type*} (T : Finset ι) (w : ι → ℝ) (hw : ∀ p ∈ T, 0 ≤ w p) {n m : ℕ}
    (hT : ∑ p ∈ T, w p ≤ (n : ℝ) + 1) (f : Fin m → ℝ) {cE0 : ℝ} {K : ℕ} (hcE : 0 ≤ cE0)
    (hf : ∀ j, f j ≤ cE0 * L ^ K * exp (2 * L) * exp (-(L ^ 2)))
    (hm : m ≤ 2 * (n + 2)) (hne : (n : ℝ) + 2 ≤ exp L)
    (hthr : 2 + 4 + 2 * cE0 * (K.factorial : ℝ) ≤ L) (h13 : 13 ≤ L) {Ccr : ℝ} (hCcr0 : 0 ≤ Ccr)
    (hCcr : Ccr ≤ 4 * exp (2 * L ^ 2)) :
    ∑ p ∈ T, w p * ∑ j, f j + Ccr * m * ((n : ℝ) * exp (-(L ^ 4))) ≤ 2 := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  set E := cE0 * L ^ K * exp (2 * L) * exp (-(L ^ 2))
  have hE0 : 0 ≤ E := by positivity
  have hmR : (m : ℝ) ≤ 2 * ((n : ℝ) + 2) := by exact_mod_cast hm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsum : ∑ j, f j ≤ m * E := by
    calc ∑ j, f j ≤ ∑ _j : Fin m, E := sum_le_sum fun j _ => hf j
      _ = m * E := by simp
  have h1 : ∑ p ∈ T, w p * ∑ j, f j ≤ ((n : ℝ) + 1) * (m * E) := by
    calc ∑ p ∈ T, w p * ∑ j, f j ≤ ∑ p ∈ T, w p * (m * E) :=
          sum_le_sum fun p hp => mul_le_mul_of_nonneg_left hsum (hw p hp)
      _ = (∑ p ∈ T, w p) * (m * E) := by rw [sum_mul]
      _ ≤ ((n : ℝ) + 1) * (m * E) := mul_le_mul_of_nonneg_right hT (by positivity)
  have h2 : ((n : ℝ) + 1) * (m * E) ≤ 1 := by
    have e1 : ((n : ℝ) + 1) * m ≤ 2 * exp (2 * L) := by
      have : ((n : ℝ) + 1) * m ≤ ((n : ℝ) + 2) * (2 * ((n : ℝ) + 2)) :=
        mul_le_mul (by linarith) hmR (Nat.cast_nonneg _) (by linarith)
      have h22 : ((n : ℝ) + 2) * ((n : ℝ) + 2) ≤ exp L * exp L :=
        mul_le_mul hne hne (by linarith) (exp_pos _).le
      rw [← exp_add] at h22
      have : exp (L + L) = exp (2 * L) := by ring_nf
      nlinarith
    have ht := tiny_sq (c := 2 * cE0) (b := 4) (by positivity) (by norm_num) K
      (L := L) (by linarith)
    have e2 : exp (2 * L) * exp (2 * L) = exp (4 * L) := by rw [← exp_add]; ring_nf
    calc ((n : ℝ) + 1) * (m * E) = (((n : ℝ) + 1) * m) * E := by ring
      _ ≤ (2 * exp (2 * L)) * E := mul_le_mul_of_nonneg_right e1 hE0
      _ = 2 * cE0 * L ^ K * exp (4 * L) * exp (-(L ^ 2)) := by
          simp only [E]; rw [← e2]; ring
      _ ≤ 1 := ht
  have h3 : Ccr * m * ((n : ℝ) * exp (-(L ^ 4))) ≤ 1 := by
    have hnm : (m : ℝ) * n ≤ 2 * exp (2 * L) := by
      have : (m : ℝ) * n ≤ (2 * ((n : ℝ) + 2)) * ((n : ℝ) + 2) :=
        mul_le_mul hmR (by linarith) hn0 (by positivity)
      have h22 : ((n : ℝ) + 2) * ((n : ℝ) + 2) ≤ exp L * exp L :=
        mul_le_mul hne hne (by linarith) (exp_pos _).le
      rw [← exp_add] at h22
      have : exp (L + L) = exp (2 * L) := by ring_nf
      nlinarith
    have ht := exp_tiny (C := 8) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
      (L := L) (by linarith)
    have e3 : exp (2 * L ^ 2) * exp (2 * L) = exp (2 * L + 2 * L ^ 2) := by
      rw [← exp_add]; ring_nf
    have e4 : exp (2 * L + 2 * L ^ 2) * exp (-(L ^ 4)) ≤ 1 / 8 := by
      have h8 : 8 * exp (2 * L + 2 * L ^ 2) ≤ exp (L ^ 4) := by simpa using ht
      have : exp (L ^ 4) * exp (-(L ^ 4)) = 1 := by rw [← exp_add]; simp
      have hp := (exp_pos (-(L ^ 4))).le
      nlinarith
    calc Ccr * m * ((n : ℝ) * exp (-(L ^ 4))) = Ccr * ((m : ℝ) * n) * exp (-(L ^ 4)) := by ring
      _ ≤ (4 * exp (2 * L ^ 2)) * (2 * exp (2 * L)) * exp (-(L ^ 4)) := by gcongr
      _ = 8 * (exp (2 * L + 2 * L ^ 2) * exp (-(L ^ 4))) := by rw [← e3]; ring
      _ ≤ 8 * (1 / 8) := by gcongr
      _ = 1 := by norm_num
  linarith

end CriticalCounting.Walks.Prop31.Final
