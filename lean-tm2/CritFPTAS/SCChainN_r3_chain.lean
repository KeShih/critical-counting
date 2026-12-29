import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `r3_chain` (`proof/chain.md:49–69`), proved sorry-free

Graph-free `(R3)`: pointwise `(R2)` expansion, then Hölder with the tilt bound (`TiltedChainMixStmt`)
on the linear part and bounded-difference moments (`StatChainBdStmt`) on the centered quadratic part;
the lower bound follows by Cauchy–Schwarz. Covariances come from `StatChainCovStmt`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

section stat

variable {d t : ℕ}

/-- `statExp` is additive. -/
private lemma sE_add (f g : (Fin t → Bool) → ℝ) :
    statExp d t (fun I => f I + g I) = statExp d t f + statExp d t g := by
  unfold statExp; simp [mul_add, Finset.sum_add_distrib]

/-- `statExp` is subtractive. -/
private lemma sE_sub (f g : (Fin t → Bool) → ℝ) :
    statExp d t (fun I => f I - g I) = statExp d t f - statExp d t g := by
  unfold statExp; simp [mul_sub, Finset.sum_sub_distrib]

/-- `statExp` commutes with scalar multiplication. -/
private lemma sE_mul_left (c : ℝ) (f : (Fin t → Bool) → ℝ) :
    statExp d t (fun I => c * f I) = c * statExp d t f := by
  unfold statExp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring

/-- `statExp` of a constant (uses `AH.statLaw_sum`). -/
private lemma sE_const (hd : 2 ≤ d) (c : ℝ) : statExp d t (fun _ => c) = c := by
  unfold statExp; rw [← Finset.sum_mul, statLaw_sum hd]; simp

/-- `statExp` is monotone (uses `AH.statLaw_nonneg`). -/
private lemma sE_mono (hd : 2 ≤ d) {f g : (Fin t → Bool) → ℝ} (h : ∀ I, f I ≤ g I) :
    statExp d t f ≤ statExp d t g :=
  Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h I) (statLaw_nonneg hd t I)

/-- `statExp` commutes with finite sums. -/
private lemma sE_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin t → Bool) → ℝ) :
    statExp d t (fun I => ∑ i ∈ s, f i I) = ∑ i ∈ s, statExp d t (f i) := by
  unfold statExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- `statExp` of a positive function is positive. -/
private lemma sE_pos (hd : 2 ≤ d) (f : (Fin t → Bool) → ℝ) (hf : ∀ I, 0 < f I) :
    0 < statExp d t f := by
  unfold statExp
  have hex : ∃ I : Fin t → Bool, 0 < statLaw d t I := by
    by_contra hall
    push Not at hall
    have hle : ∑ I : Fin t → Bool, statLaw d t I ≤ 0 := sum_nonpos fun I _ => hall I
    have := statLaw_sum hd t
    linarith
  obtain ⟨I₀, hI₀⟩ := hex
  exact sum_pos' (fun I _ => mul_nonneg (statLaw_nonneg hd t I) (hf I).le)
    ⟨I₀, mem_univ I₀, mul_pos hI₀ (hf I₀)⟩

/-- Hölder for `statExp` on exponentials. -/
private lemma holder_exp (hd : 2 ≤ d) {a b : ℝ} (ha : 1 < a) (hab : a⁻¹ + b⁻¹ = 1)
    (X Y : (Fin t → Bool) → ℝ) :
    statExp d t (fun I => Real.exp (X I + Y I)) ≤
      statExp d t (fun I => Real.exp (a * X I)) ^ a⁻¹ *
        statExp d t (fun I => Real.exp (b * Y I)) ^ b⁻¹ := by
  have hpq : a.HolderConjugate b := Real.holderConjugate_iff.mpr ⟨ha, hab⟩
  have hb : 0 < b := hpq.symm.pos
  have ha0 : 0 < a := hpq.pos
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset (Fin t → Bool)))
    (f := fun I => statLaw d t I ^ a⁻¹ * Real.exp (X I))
    (g := fun I => statLaw d t I ^ b⁻¹ * Real.exp (Y I)) hpq
    (fun I _ => mul_nonneg (Real.rpow_nonneg (statLaw_nonneg hd t I) _) (Real.exp_pos _).le)
    (fun I _ => mul_nonneg (Real.rpow_nonneg (statLaw_nonneg hd t I) _) (Real.exp_pos _).le)
  have e1 : ∀ I, (statLaw d t I ^ a⁻¹ * Real.exp (X I)) * (statLaw d t I ^ b⁻¹ * Real.exp (Y I))
      = statLaw d t I * Real.exp (X I + Y I) := by
    intro I
    have : statLaw d t I ^ a⁻¹ * statLaw d t I ^ b⁻¹ = statLaw d t I := by
      rw [← Real.rpow_add' (statLaw_nonneg hd t I) (by rw [hab]; norm_num), hab, Real.rpow_one]
    rw [Real.exp_add]
    calc _ = (statLaw d t I ^ a⁻¹ * statLaw d t I ^ b⁻¹) * (Real.exp (X I) * Real.exp (Y I)) := by
          ring
      _ = _ := by rw [this]
  have e2 : ∀ I, (statLaw d t I ^ a⁻¹ * Real.exp (X I)) ^ a
      = statLaw d t I * Real.exp (a * X I) := by
    intro I
    rw [Real.mul_rpow (Real.rpow_nonneg (statLaw_nonneg hd t I) _) (Real.exp_pos _).le,
      Real.rpow_inv_rpow (statLaw_nonneg hd t I) ha0.ne', ← Real.exp_mul, mul_comm (X I) a]
  have e3 : ∀ I, (statLaw d t I ^ b⁻¹ * Real.exp (Y I)) ^ b
      = statLaw d t I * Real.exp (b * Y I) := by
    intro I
    rw [Real.mul_rpow (Real.rpow_nonneg (statLaw_nonneg hd t I) _) (Real.exp_pos _).le,
      Real.rpow_inv_rpow (statLaw_nonneg hd t I) hb.ne', ← Real.exp_mul, mul_comm (Y I) b]
  simp only [e1, e2, e3, one_div] at H
  exact H

/-- Log form of Hölder. -/
private lemma holder_log (hd : 2 ≤ d) {a b : ℝ} (ha : 1 < a) (hab : a⁻¹ + b⁻¹ = 1)
    (X Y : (Fin t → Bool) → ℝ) :
    Real.log (statExp d t (fun I => Real.exp (X I + Y I))) ≤
      a⁻¹ * Real.log (statExp d t (fun I => Real.exp (a * X I))) +
        b⁻¹ * Real.log (statExp d t (fun I => Real.exp (b * Y I))) := by
  have p1 := sE_pos hd (t := t) (fun I => Real.exp (X I + Y I)) fun I => Real.exp_pos _
  have p2 := sE_pos hd (t := t) (fun I => Real.exp (a * X I)) fun I => Real.exp_pos _
  have p3 := sE_pos hd (t := t) (fun I => Real.exp (b * Y I)) fun I => Real.exp_pos _
  calc _ ≤ Real.log (statExp d t (fun I => Real.exp (a * X I)) ^ a⁻¹ *
        statExp d t (fun I => Real.exp (b * Y I)) ^ b⁻¹) :=
        Real.log_le_log p1 (holder_exp hd ha hab X Y)
    _ = _ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos p2 _).ne' (Real.rpow_pos_of_pos p3 _).ne',
          Real.log_rpow p2, Real.log_rpow p3]

end stat


section lin

variable {d t : ℕ}

/-- `b2r` takes values in `[0, 1]`. -/
private lemma b2r_mem (a : Bool) : 0 ≤ b2r a ∧ b2r a ≤ 1 := by
  cases a <;> simp [b2r]

/-- `boolSeq` takes values in `[0, 1]`. -/
private lemma boolSeq_mem (I : Fin t → Bool) (m : ℕ) : 0 ≤ boolSeq I m ∧ boolSeq I m ≤ 1 := by
  unfold boolSeq; split_ifs <;> simp

/-- Pointwise effect of `Function.update` on `boolSeq`. -/
private lemma boolSeq_update (I : Fin t → Bool) (k : Fin t) (a : Bool) (m : ℕ) :
    boolSeq (Function.update I k a) m = if m = k.val then b2r a else boolSeq I m := by
  unfold boolSeq b2r
  by_cases hm : m < t
  · by_cases hk : m = k.val
    · have : (⟨m, hm⟩ : Fin t) = k := Fin.ext hk
      simp [hk]
    · have : (⟨m, hm⟩ : Fin t) ≠ k := fun e => hk (congrArg Fin.val e)
      simp [hm, hk, this]
  · have : m ≠ k.val := fun e => hm (e ▸ k.isLt)
    simp [hm, this]

/-- The linear field `∑_k h_k (I_k - p₀)`. -/
private def linL (d : ℕ) (h : Fin t → ℝ) (I : Fin t → Bool) : ℝ :=
  ∑ k : Fin t, h k * (boolSeq I k.val - p0 d)

/-- Change of the linear field under a one-bit update. -/
private lemma linL_update (h : Fin t → ℝ) (I : Fin t → Bool) (k : Fin t) (a : Bool) :
    linL d h (Function.update I k a) - linL d h I = h k * (b2r a - boolSeq I k.val) := by
  unfold linL
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [boolSeq_update]; simp; ring
  · intro k' _ hk'
    have : k'.val ≠ k.val := fun e => hk' (Fin.ext e)
    rw [boolSeq_update]; simp [this]
  · simp

/-- Scaling of the linear field. -/
private lemma linL_smul (a : ℝ) (h : Fin t → ℝ) (I : Fin t → Bool) :
    linL d (fun k => a * h k) I = a * linL d h I := by
  unfold linL; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

/-- The linear field is centered (from `StatChainCovStmt`). -/
private lemma sE_linL (hd : 2 ≤ d) (hcov : StatChainCovStmt d) (h : Fin t → ℝ) :
    statExp d t (linL d h) = 0 := by
  unfold linL
  rw [sE_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [sE_mul_left, sE_sub, sE_const hd, (hcov t k k).1]; ring

/-- Exponential moment of the linear field (from `StatChainBdStmt`). -/
private lemma linL_mgf (hd : 2 ≤ d) (hcov : StatChainCovStmt d) (hbd : StatChainBdStmt d)
    (h : Fin t → ℝ) (s : ℝ) :
    Real.log (statExp d t (fun I => Real.exp (s * linL d h I))) ≤
      s ^ 2 / (2 * qd d ^ 2) * ∑ k : Fin t, h k ^ 2 := by
  have H := hbd t (linL d h) (fun k => |h k|) (fun k => abs_nonneg _) (by
    intro I k a
    rw [linL_update, abs_mul]
    have h1 := b2r_mem a
    have h2 := boolSeq_mem I k.val
    have : |b2r a - boolSeq I k.val| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |h k| * |b2r a - boolSeq I k.val| ≤ |h k| * 1 := by gcongr
      _ = |h k| := mul_one _) s
  rw [sE_linL hd hcov] at H
  simpa [sub_zero, sq_abs] using H

/-- Tilt bound as a plain predicate. -/
private def TiltBound (d : ℕ) (C₁ : ℝ) : Prop :=
  ∀ (t : ℕ) (h : Fin t → ℝ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ 1 → (∀ k, |h k| ≤ ξ) →
    |Real.log (statExp d t (fun I => Real.exp (linL d h I))) -
      (1 / 2 : ℝ) * statExp d t (fun I => linL d h I ^ 2)| ≤ C₁ * ξ * ∑ k : Fin t, h k ^ 2

/-- Second moment of the linear field from the tilt bound and the exponential moment. -/
private lemma linL_sq_le (hd : 2 ≤ d) (hcov : StatChainCovStmt d) (hbd : StatChainBdStmt d)
    {C₁ : ℝ} (ht : TiltBound d C₁) (h : Fin t → ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ∀ k, |h k| ≤ ζ) :
    statExp d t (fun I => linL d h I ^ 2) ≤ (1 / qd d ^ 2 + 2 * C₁) * ∑ k : Fin t, h k ^ 2 := by
  set s : ℝ := 1 / (1 + ζ) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s * ζ ≤ 1 := by
    rw [hs, one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  have hh : ∀ k, |s * h k| ≤ 1 := fun k => by
    rw [abs_mul, abs_of_pos hs0]
    calc s * |h k| ≤ s * ζ := by gcongr; exact hζ k
      _ ≤ 1 := hs1
  have H1 := ht t (fun k => s * h k) 1 zero_le_one le_rfl hh
  have H2 := linL_mgf hd hcov hbd (fun k => s * h k) 1
  have hsq : ∀ I, linL d (fun k => s * h k) I ^ 2 = s ^ 2 * linL d h I ^ 2 := fun I => by
    rw [linL_smul]; ring
  have hS : ∑ k : Fin t, (s * h k) ^ 2 = s ^ 2 * ∑ k : Fin t, h k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hsq, sE_mul_left, hS, one_mul, one_pow] at H1 H2
  have hq := qd_pos hd
  have hS0 : 0 ≤ ∑ k : Fin t, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have key : s ^ 2 * statExp d t (fun I => linL d h I ^ 2) ≤
      s ^ 2 * ((1 / qd d ^ 2 + 2 * C₁) * ∑ k : Fin t, h k ^ 2) := by
    have := (abs_le.1 H1).1
    have e : 1 / (2 * qd d ^ 2) * (s ^ 2 * ∑ k : Fin t, h k ^ 2) =
        s ^ 2 * (1 / qd d ^ 2 / 2 * ∑ k : Fin t, h k ^ 2) := by field_simp
    nlinarith [e]
  exact le_of_mul_le_mul_left key (by positivity)

end lin


section bound

variable {d t : ℕ}

/-- Second moments are nonnegative. -/
private lemma sE_sq_nonneg (hd : 2 ≤ d) (L : (Fin t → Bool) → ℝ) :
    0 ≤ statExp d t (fun I => L I ^ 2) := by
  have := sE_mono hd (t := t) (f := fun _ => (0 : ℝ)) (g := fun I => L I ^ 2)
    (fun I => sq_nonneg _)
  rwa [sE_const hd] at this

/-- One-sided upper bound on the tilted exponential moment (Hölder + tilt + bounded differences). -/
private lemma upper_bd (hd : 2 ≤ d) (hbd : StatChainBdStmt d)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (ht : TiltBound d C₁) (h : Fin t → ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ∀ k, |h k| ≤ ζ) (f : (Fin t → Bool) → ℝ) (c : Fin t → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hf : ∀ I k a, |f (Function.update I k a) - f I| ≤ c k) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαζ : (1 + α) * ζ ≤ 1) :
    Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) ≤
      (1 / 2) * statExp d t (fun I => linL d h I ^ 2) +
        (α / 2) * statExp d t (fun I => linL d h I ^ 2) +
        4 * C₁ * ζ * ∑ k : Fin t, h k ^ 2 + 1 / (α * qd d ^ 2) * ∑ k : Fin t, c k ^ 2 := by
  have hq := qd_pos hd
  set a : ℝ := 1 + α with ha_def
  set b : ℝ := (1 + α) / α with hb_def
  have ha1 : 1 < a := by rw [ha_def]; linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by positivity
  have hab : a⁻¹ + b⁻¹ = 1 := by
    rw [ha_def, hb_def]; field_simp
  have H := holder_log hd ha1 hab (linL d h) (fun I => f I - statExp d t f)
  -- tilt term
  have hξ0 : 0 ≤ a * ζ := by positivity
  have hξ1 : a * ζ ≤ 1 := by rw [ha_def]; exact hαζ
  have T1 := ht t (fun k => a * h k) (a * ζ) hξ0 hξ1 (fun k => by
    rw [abs_mul, abs_of_pos ha0]; gcongr; exact hζ k)
  have hsq : ∀ I, (a * linL d h I) ^ 2 = a ^ 2 * linL d h I ^ 2 := fun I => by ring
  have hS : ∑ k : Fin t, (a * h k) ^ 2 = a ^ 2 * ∑ k : Fin t, h k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [linL_smul, hsq, sE_mul_left, hS] at T1
  have T1' := (abs_le.1 T1).2
  have T2 := hbd t f c hc hf b
  set E2 := statExp d t (fun I => linL d h I ^ 2) with hE2
  set S := ∑ k : Fin t, h k ^ 2 with hSdef
  set T := ∑ k : Fin t, c k ^ 2 with hTdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hE20 : 0 ≤ E2 := sE_sq_nonneg hd _
  have m1 := mul_le_mul_of_nonneg_left (show Real.log (statExp d t
      (fun I => Real.exp (a * linL d h I))) ≤ (1 / 2) * (a ^ 2 * E2) + C₁ * (a * ζ) * (a ^ 2 * S)
      by linarith) (inv_nonneg.2 ha0.le)
  have m2 := mul_le_mul_of_nonneg_left T2 (inv_nonneg.2 hb0.le)
  have eq1 : a⁻¹ * ((1 / 2) * (a ^ 2 * E2) + C₁ * (a * ζ) * (a ^ 2 * S)) =
      (1 / 2) * a * E2 + C₁ * a ^ 2 * ζ * S := by field_simp
  have eq2 : b⁻¹ * (b ^ 2 / (2 * qd d ^ 2) * T) = b / (2 * qd d ^ 2) * T := by
    field_simp
  have hA : C₁ * a ^ 2 * ζ * S ≤ 4 * C₁ * ζ * S := by
    have : a ^ 2 ≤ 4 := by nlinarith
    have h0 : 0 ≤ C₁ * ζ * S := by positivity
    nlinarith
  have hB : b / (2 * qd d ^ 2) * T ≤ 1 / (α * qd d ^ 2) * T := by
    apply mul_le_mul_of_nonneg_right _ hT0
    rw [hb_def, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (qd d), mul_pos hα0 (pow_pos hq 2)]
  have hexp : (1 / 2) * a * E2 = (1 / 2) * E2 + (α / 2) * E2 := by rw [ha_def]; ring
  rw [eq1] at m1
  rw [eq2] at m2
  linarith


/-- Cauchy–Schwarz for exponential moments: `2 log E e^L ≤ log E e^{L+G} + log E e^{L-G}`. -/
private lemma cs_log (hd : 2 ≤ d) (L G : (Fin t → Bool) → ℝ) :
    2 * Real.log (statExp d t (fun I => Real.exp (L I))) ≤
      Real.log (statExp d t (fun I => Real.exp (L I + G I))) +
        Real.log (statExp d t (fun I => Real.exp (L I - G I))) := by
  have H := holder_log hd (a := 2) (b := 2) (by norm_num) (by norm_num)
    (fun I => (L I + G I) / 2) (fun I => (L I - G I) / 2)
  have e0 : ∀ I, (L I + G I) / 2 + (L I - G I) / 2 = L I := fun I => by ring
  have e1 : ∀ I, 2 * ((L I + G I) / 2) = L I + G I := fun I => by ring
  have e2 : ∀ I, 2 * ((L I - G I) / 2) = L I - G I := fun I => by ring
  simp only [e0, e1, e2] at H
  linarith

/-- A centered exponential has nonnegative log-moment. -/
private lemma sE_exp_ge_one (hd : 2 ≤ d) (X : (Fin t → Bool) → ℝ) (hX : statExp d t X = 0) :
    0 ≤ Real.log (statExp d t (fun I => Real.exp (X I))) := by
  apply Real.log_nonneg
  have := sE_mono hd (t := t) (f := fun I => X I + 1) (g := fun I => Real.exp (X I))
    (fun I => by linarith [Real.add_one_le_exp (X I)])
  rwa [sE_add, hX, sE_const hd, zero_add] at this

/-- Crude two-sided bound without any smallness of the field. -/
private lemma crude_bd (hd : 2 ≤ d) (hcov : StatChainCovStmt d) (hbd : StatChainBdStmt d)
    (h : Fin t → ℝ) (f : (Fin t → Bool) → ℝ) (c : Fin t → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hf : ∀ I k a, |f (Function.update I k a) - f I| ≤ c k) :
    |Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) -
        (1 / 2) * statExp d t (fun I => linL d h I ^ 2)| ≤
      (∑ k : Fin t, h k ^ 2 + ∑ k : Fin t, c k ^ 2) / qd d ^ 2 +
        (1 / 2) * statExp d t (fun I => linL d h I ^ 2) := by
  have hq := qd_pos hd
  have hE20 := sE_sq_nonneg hd (t := t) (linL d h)
  have hEg : statExp d t (fun I => linL d h I + (f I - statExp d t f)) = 0 := by
    rw [sE_add, sE_linL hd hcov, sE_sub, sE_const hd]; ring
  have lo := sE_exp_ge_one hd _ hEg
  have H := holder_log hd (a := 2) (b := 2) (by norm_num) (by norm_num) (linL d h)
    (fun I => f I - statExp d t f)
  have m1 := linL_mgf hd hcov hbd h 2
  have m2 := hbd t f c hc hf 2
  have hS0 : 0 ≤ ∑ k : Fin t, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT0 : 0 ≤ ∑ k : Fin t, c k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have e : ∀ x y : ℝ, (2 : ℝ) ^ 2 / (2 * qd d ^ 2) * x = 2 * (x / qd d ^ 2) := fun x y => by
    field_simp
  rw [abs_le]
  have u : Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) ≤
      (∑ k : Fin t, h k ^ 2 + ∑ k : Fin t, c k ^ 2) / qd d ^ 2 := by
    have := e (∑ k : Fin t, h k ^ 2) 0
    have := e (∑ k : Fin t, c k ^ 2) 0
    rw [add_div]
    norm_num at H ⊢
    nlinarith [e (∑ k : Fin t, h k ^ 2) 0, e (∑ k : Fin t, c k ^ 2) 0]
  have hSq : 0 ≤ (∑ k : Fin t, h k ^ 2 + ∑ k : Fin t, c k ^ 2) / qd d ^ 2 := by positivity
  constructor <;> linarith

/-- Two-sided bound for small fields. -/
private lemma two_sided (hd : 2 ≤ d) (hbd : StatChainBdStmt d)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (ht : TiltBound d C₁) (h : Fin t → ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ∀ k, |h k| ≤ ζ) (f : (Fin t → Bool) → ℝ) (c : Fin t → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hf : ∀ I k a, |f (Function.update I k a) - f I| ≤ c k) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαζ : (1 + α) * ζ ≤ 1) :
    |Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) -
        (1 / 2) * statExp d t (fun I => linL d h I ^ 2)| ≤
      (α / 2) * statExp d t (fun I => linL d h I ^ 2) + 6 * C₁ * ζ * ∑ k : Fin t, h k ^ 2 +
        1 / (α * qd d ^ 2) * ∑ k : Fin t, c k ^ 2 := by
  have hq := qd_pos hd
  have hE20 := sE_sq_nonneg hd (t := t) (linL d h)
  have hS0 : 0 ≤ ∑ k : Fin t, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT0 : 0 ≤ ∑ k : Fin t, c k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hX : 0 ≤ C₁ * ζ * ∑ k : Fin t, h k ^ 2 := by positivity
  have hY : 0 ≤ 1 / (α * qd d ^ 2) * ∑ k : Fin t, c k ^ 2 := by positivity
  have up := upper_bd hd hbd hC₁ ht h hζ0 hζ f c hc hf hα0 hα1 hαζ
  have hζ1 : ζ ≤ 1 := by nlinarith
  -- lower bound
  have up2 := upper_bd hd hbd hC₁ ht h hζ0 hζ (fun I => -f I) c hc
    (fun I k a => by
      rw [show -f (Function.update I k a) - -f I = -(f (Function.update I k a) - f I) by ring,
        abs_neg]
      exact hf I k a) hα0 hα1 hαζ
  have hneg : statExp d t (fun I => -f I) = -statExp d t f := by
    have := sE_mul_left (d := d) (t := t) (-1) f
    simpa using this
  have e2 : ∀ I, linL d h I + (-f I - statExp d t (fun I => -f I)) =
      linL d h I - (f I - statExp d t f) := fun I => by rw [hneg]; ring
  simp only [e2] at up2
  have cs := cs_log hd (linL d h) (fun I => f I - statExp d t f)
  have T := (abs_le.1 (ht t h ζ hζ0 hζ1 hζ)).1
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end bound

section graph

variable {V : Type*} [DecidableEq V] {d t : ℕ}

/-- Summation over fibres of `kFun` on `Y`. -/
private lemma fiber_sum (Y : Finset V) (kFun : V → ℕ) (hk : ∀ i ∈ Y, kFun i < t) (g : V → ℝ) :
    ∑ k : Fin t, ∑ i ∈ Y.filter (fun i => kFun i = k.val), g i = ∑ i ∈ Y, g i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (⟨kFun i, hk i hi⟩ : Fin t)]
  · simp
  · intro k _ hne
    have : kFun i ≠ k.val := fun e => hne (Fin.ext e.symm)
    simp [this]
  · simp

/-- Bounded change of a quadratic form when the coordinates in `G` change. -/
private lemma quad_diff (Y G : Finset V) (hG : G ⊆ Y) (Hr Hn : V → V → ℝ) (z z' : V → ℝ)
    (hHn : ∀ i ∈ Y, ∀ j ∈ Y, |Hr i j| ≤ Hn i j) (hsym : ∀ i ∈ Y, ∀ j ∈ Y, Hn i j = Hn j i)
    (hz : ∀ i ∈ Y, |z i| ≤ 1) (hz' : ∀ i ∈ Y, |z' i| ≤ 1)
    (hsame : ∀ i ∈ Y, i ∉ G → z' i = z i) :
    |(1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * z' i * z' j -
        (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * z i * z j| ≤
      2 * ∑ i ∈ G, ∑ j ∈ Y, Hn i j := by
  classical
  set ind : V → ℝ := fun i => if i ∈ G then 1 else 0 with hind
  have hind0 : ∀ i, 0 ≤ ind i := fun i => by simp only [hind]; split_ifs <;> norm_num
  have hHn0 : ∀ i ∈ Y, ∀ j ∈ Y, 0 ≤ Hn i j := fun i hi j hj => (abs_nonneg _).trans (hHn i hi j hj)
  have term : ∀ i ∈ Y, ∀ j ∈ Y,
      |Hr i j * z' i * z' j - Hr i j * z i * z j| ≤ Hn i j * (2 * (ind i + ind j)) := by
    intro i hi j hj
    by_cases hiG : i ∈ G
    · have e1 : ind i = 1 := by simp [hind, hiG]
      have h1 := hz i hi; have h2 := hz j hj; have h3 := hz' i hi; have h4 := hz' j hj
      have hw : |z' i * z' j - z i * z j| ≤ 2 := by
        have a1 : |z' i * z' j| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ h3 (abs_nonneg _) h4
        have a2 : |z i * z j| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
        calc _ ≤ |z' i * z' j| + |z i * z j| := abs_sub _ _
          _ ≤ 2 := by linarith
      calc |Hr i j * z' i * z' j - Hr i j * z i * z j|
          = |Hr i j| * |z' i * z' j - z i * z j| := by rw [← abs_mul]; congr 1; ring
        _ ≤ Hn i j * 2 := mul_le_mul (hHn i hi j hj) hw (abs_nonneg _) (hHn0 i hi j hj)
        _ ≤ Hn i j * (2 * (ind i + ind j)) := by
          apply mul_le_mul_of_nonneg_left _ (hHn0 i hi j hj)
          have := hind0 j; rw [e1]; linarith
    · by_cases hjG : j ∈ G
      · have e1 : ind j = 1 := by simp [hind, hjG]
        have h1 := hz i hi; have h2 := hz j hj; have h3 := hz' i hi; have h4 := hz' j hj
        have hw : |z' i * z' j - z i * z j| ≤ 2 := by
          have a1 : |z' i * z' j| ≤ 1 := by
            rw [abs_mul]; exact mul_le_one₀ h3 (abs_nonneg _) h4
          have a2 : |z i * z j| ≤ 1 := by
            rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
          calc _ ≤ |z' i * z' j| + |z i * z j| := abs_sub _ _
            _ ≤ 2 := by linarith
        calc |Hr i j * z' i * z' j - Hr i j * z i * z j|
            = |Hr i j| * |z' i * z' j - z i * z j| := by rw [← abs_mul]; congr 1; ring
          _ ≤ Hn i j * 2 := mul_le_mul (hHn i hi j hj) hw (abs_nonneg _) (hHn0 i hi j hj)
          _ ≤ Hn i j * (2 * (ind i + ind j)) := by
            apply mul_le_mul_of_nonneg_left _ (hHn0 i hi j hj)
            have := hind0 i; rw [e1]; linarith
      · rw [hsame i hi hiG, hsame j hj hjG, sub_self, abs_zero]
        have := hind0 i; have := hind0 j
        exact mul_nonneg (hHn0 i hi j hj) (by linarith)
  have hsum : ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * (ind i + ind j) = 2 * ∑ i ∈ G, ∑ j ∈ Y, Hn i j := by
    have s1 : ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * ind i = ∑ i ∈ G, ∑ j ∈ Y, Hn i j := by
      have : ∀ i, ∑ j ∈ Y, Hn i j * ind i = if i ∈ G then ∑ j ∈ Y, Hn i j else 0 := by
        intro i; rw [← Finset.sum_mul]; simp only [hind]; split_ifs <;> simp
      simp_rw [this]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hG]
    have s2 : ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * ind j = ∑ i ∈ G, ∑ j ∈ Y, Hn i j := by
      rw [Finset.sum_comm]
      rw [← s1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i hi => hsym i hi j hj
    calc _ = ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * ind i + ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * ind j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [s1, s2]; ring
  have hdiff : (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * z' i * z' j -
      (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * z i * z j =
      (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, (Hr i j * z' i * z' j - Hr i j * z i * z j) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |∑ i ∈ Y, ∑ j ∈ Y, (Hr i j * z' i * z' j - Hr i j * z i * z j)| ≤
      ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * (2 * (ind i + ind j)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact term i hi j hj
  have h2 : ∑ i ∈ Y, ∑ j ∈ Y, Hn i j * (2 * (ind i + ind j)) =
      2 * (2 * ∑ i ∈ G, ∑ j ∈ Y, Hn i j) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

end graph

section core

variable {d t : ℕ}

/-- Constant for the small-field regime. -/
private def KsC (d : ℕ) (C₁ : ℝ) : ℝ :=
  (1 / qd d ^ 2 + 2 * C₁) * d / 2 + 6 * C₁ * (d : ℝ) ^ 2 + 4 * d / qd d ^ 2

/-- Constant for the large-field regime. -/
private def KbC (d : ℕ) (C₁ : ℝ) : ℝ :=
  5 * d / qd d ^ 2 + (1 / qd d ^ 2 + 2 * C₁) * d / 2

/-- Final `R3` constant. -/
private def Kc (d : ℕ) (C₁ : ℝ) : ℝ := KsC d C₁ + 2 * d * KbC d C₁

/-- Small-field two-sided bound with free Hölder parameter `α`. -/
private lemma small_bd (hd : 2 ≤ d) (hcov : StatChainCovStmt d) (hbd : StatChainBdStmt d)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (ht : TiltBound d C₁) (h : Fin t → ℝ)
    (f : (Fin t → Bool) → ℝ) (c : Fin t → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hf : ∀ I k a, |f (Function.update I k a) - f I| ≤ c k) {A ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξs : 2 * d * ξ ≤ 1) (hh : ∀ k, |h k| ≤ d * ξ) (hS : ∑ k : Fin t, h k ^ 2 ≤ d * A)
    (hT : ∑ k : Fin t, c k ^ 2 ≤ 4 * d * ξ * A) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    |Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) -
        (1 / 2) * statExp d t (fun I => linL d h I ^ 2)| ≤
      (α / 2) * ((1 / qd d ^ 2 + 2 * C₁) * (d * A)) + 6 * C₁ * (d * ξ) * (d * A) +
        1 / (α * qd d ^ 2) * (4 * d * ξ * A) := by
  have hq := qd_pos hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hζ0 : 0 ≤ (d : ℝ) * ξ := mul_nonneg hd0 hξ0
  have hαζ : (1 + α) * (d * ξ) ≤ 1 := by nlinarith
  have two := two_sided hd hbd hC₁ ht h hζ0 hh f c hc hf hα0 hα1 hαζ
  have e2 := linL_sq_le hd hcov hbd ht h hζ0 hh
  have hC₂ : 0 ≤ 1 / qd d ^ 2 + 2 * C₁ := by positivity
  have hS0 : 0 ≤ ∑ k : Fin t, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hE2 : statExp d t (fun I => linL d h I ^ 2) ≤ (1 / qd d ^ 2 + 2 * C₁) * (d * A) :=
    e2.trans (mul_le_mul_of_nonneg_left hS hC₂)
  refine two.trans ?_
  have a1 : (α / 2) * statExp d t (fun I => linL d h I ^ 2) ≤
      (α / 2) * ((1 / qd d ^ 2 + 2 * C₁) * (d * A)) :=
    mul_le_mul_of_nonneg_left hE2 (by positivity)
  have a2 : 6 * C₁ * (d * ξ) * ∑ k : Fin t, h k ^ 2 ≤ 6 * C₁ * (d * ξ) * (d * A) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have a3 : 1 / (α * qd d ^ 2) * ∑ k : Fin t, c k ^ 2 ≤ 1 / (α * qd d ^ 2) * (4 * d * ξ * A) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

/-- Two-sided bound `K (ξ + √ξ) A` for the chain log-moment. -/
private lemma core_bd (hd : 2 ≤ d) (hcov : StatChainCovStmt d) (hbd : StatChainBdStmt d)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (ht : TiltBound d C₁) (h : Fin t → ℝ)
    (f : (Fin t → Bool) → ℝ) (c : Fin t → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hf : ∀ I k a, |f (Function.update I k a) - f I| ≤ c k) {A ξ : ℝ} (hA : 0 ≤ A) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1) (hh : ∀ k, |h k| ≤ d * ξ) (hS : ∑ k : Fin t, h k ^ 2 ≤ d * A)
    (hT : ∑ k : Fin t, c k ^ 2 ≤ 4 * d * ξ * A) :
    |Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) -
        (1 / 2) * statExp d t (fun I => linL d h I ^ 2)| ≤ Kc d C₁ * (ξ + Real.sqrt ξ) * A := by
  have hq := qd_pos hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hζ0 : 0 ≤ (d : ℝ) * ξ := mul_nonneg hd0 hξ0
  have hC₂ : 0 ≤ 1 / qd d ^ 2 + 2 * C₁ := by positivity
  have hKs : 0 ≤ KsC d C₁ := by unfold KsC; positivity
  have hKb : 0 ≤ KbC d C₁ := by unfold KbC; positivity
  have hS0 : 0 ≤ ∑ k : Fin t, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hE2 : statExp d t (fun I => linL d h I ^ 2) ≤ (1 / qd d ^ 2 + 2 * C₁) * (d * A) :=
    (linL_sq_le hd hcov hbd ht h hζ0 hh).trans (mul_le_mul_of_nonneg_left hS hC₂)
  have hsq0 : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
  by_cases hbig : 1 < 2 * d * ξ
  · have cr := crude_bd hd hcov hbd h f c hc hf
    have hT0 : 0 ≤ ∑ k : Fin t, c k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hE20 := sE_sq_nonneg hd (t := t) (linL d h)
    have b1 : (∑ k : Fin t, h k ^ 2 + ∑ k : Fin t, c k ^ 2) / qd d ^ 2 ≤ (5 * d * A) / qd d ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (4 * d * ξ * A) ≤ 4 * d * A := by nlinarith [mul_nonneg hd0 hA]
      linarith
    have b2 : (5 * d * A) / qd d ^ 2 + (1 / 2) * ((1 / qd d ^ 2 + 2 * C₁) * (d * A)) =
        KbC d C₁ * A := by unfold KbC; field_simp
    have b3 : |Real.log (statExp d t (fun I => Real.exp (linL d h I + (f I - statExp d t f)))) -
        (1 / 2) * statExp d t (fun I => linL d h I ^ 2)| ≤ KbC d C₁ * A := by
      refine cr.trans ?_
      rw [← b2]; linarith
    have b4 : KbC d C₁ * A ≤ KbC d C₁ * (2 * d * ξ) * A := by
      nlinarith [mul_nonneg (mul_nonneg hKb hA) (sub_nonneg.2 hbig.le)]
    have b5 : KbC d C₁ * (2 * d * ξ) * A ≤ Kc d C₁ * (ξ + Real.sqrt ξ) * A := by
      unfold Kc
      have : KbC d C₁ * (2 * d * ξ) ≤ (KsC d C₁ + 2 * d * KbC d C₁) * (ξ + Real.sqrt ξ) := by
        nlinarith [mul_nonneg hKs (add_nonneg hξ0 hsq0), mul_nonneg (mul_nonneg hd0 hKb) hsq0]
      exact mul_le_mul_of_nonneg_right this hA
    linarith
  · push Not at hbig
    have hbase : Kc d C₁ * (ξ + Real.sqrt ξ) * A = KsC d C₁ * (ξ + Real.sqrt ξ) * A +
        2 * d * KbC d C₁ * (ξ + Real.sqrt ξ) * A := by unfold Kc; ring
    have hnn : 0 ≤ 2 * d * KbC d C₁ * (ξ + Real.sqrt ξ) * A := by positivity
    rcases hξ0.eq_or_lt with h0 | hpos
    · subst h0
      simp only [Real.sqrt_zero, add_zero, mul_zero, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set X : ℝ := (1 / qd d ^ 2 + 2 * C₁) * (d * A) with hX
      have hX0 : 0 ≤ X := by positivity
      set α : ℝ := min 1 (ε / (X / 2 + 1)) with hα
      have hα0 : 0 < α := lt_min one_pos (by positivity)
      have hα1 : α ≤ 1 := min_le_left _ _
      have hα2 : α ≤ ε / (X / 2 + 1) := min_le_right _ _
      have sb := small_bd hd hcov hbd hC₁ ht h f c hc hf le_rfl (by simp) hh hS hT
        hα0 hα1
      have hαX : α * (X / 2 + 1) ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at hα2; exact hα2
      simp only [mul_zero, zero_mul] at sb
      nlinarith
    · obtain ⟨α, hα0, hξα⟩ : ∃ α : ℝ, 0 < α ∧ ξ = α * α :=
        ⟨Real.sqrt ξ, Real.sqrt_pos.2 hpos, (Real.mul_self_sqrt hξ0).symm⟩
      subst hξα
      rw [Real.sqrt_mul_self hα0.le] at *
      have hα1 : α ≤ 1 := by nlinarith
      have sb := small_bd hd hcov hbd hC₁ ht h f c hc hf hξ0 hbig hh hS hT hα0 hα1
      have e : 1 / (α * qd d ^ 2) * (4 * d * (α * α) * A) = 4 * d * α * A / qd d ^ 2 := by
        field_simp
      rw [e] at sb
      refine sb.trans ?_
      unfold Kc KsC KbC
      have h1 : 0 ≤ A * α := by positivity
      have h2 : 0 ≤ A * (α * α) := by positivity
      have key : (α / 2) * ((1 / qd d ^ 2 + 2 * C₁) * (d * A)) + 6 * C₁ * (d * (α * α)) * (d * A) +
          4 * d * α * A / qd d ^ 2 =
          ((1 / qd d ^ 2 + 2 * C₁) * d / 2 + 4 * d / qd d ^ 2) * (A * α) +
            6 * C₁ * (d : ℝ) ^ 2 * (A * (α * α)) := by
        field_simp; ring
      rw [key]
      have hu : 0 ≤ ((1 / qd d ^ 2 + 2 * C₁) * d / 2 + 4 * d / qd d ^ 2) := by positivity
      have hv : 0 ≤ (1 / qd d ^ 2 + 2 * C₁) * d / 2 + 4 * d / qd d ^ 2 :=hu
      have hw : 0 ≤ 6 * C₁ * (d : ℝ) ^ 2 := by positivity
      have hz : 0 ≤ 2 * d * (5 * d / qd d ^ 2 + (1 / qd d ^ 2 + 2 * C₁) * d / 2) * (α * α + α) * A := by
        positivity
      nlinarith [mul_nonneg hu (mul_nonneg h2 le_rfl), mul_nonneg hw h1, mul_nonneg hu h2]

end core

section graph2

variable {V : Type*} [DecidableEq V] {d t : ℕ}

/-- Modulated label deviation `c_{k(i)} (I_{k(i)} - p₀)`. -/
private def zf (d : ℕ) (kFun : V → ℕ) (cFun : ℕ → ℝ) {t : ℕ} (I : Fin t → Bool) (i : V) : ℝ :=
  cFun (kFun i) * (boolSeq I (kFun i) - p0 d)

/-- Quadratic part of the expansion along the chain. -/
private def Qf (d : ℕ) (Y : Finset V) (kFun : V → ℕ) (cFun : ℕ → ℝ) (Hr : V → V → ℝ) {t : ℕ}
    (I : Fin t → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * zf d kFun cFun I i * zf d kFun cFun I j

/-- Linear part of the expansion along the chain. -/
private def Lf (d : ℕ) (Y : Finset V) (kFun : V → ℕ) (cFun : ℕ → ℝ) (μ : V → ℝ) {t : ℕ}
    (I : Fin t → Bool) : ℝ :=
  ∑ i ∈ Y, μ i * zf d kFun cFun I i

/-- The modulated label deviation lies in `[-1, 1]`. -/
private lemma zf_abs (hd : 2 ≤ d) (kFun : V → ℕ) (cFun : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ cFun k ∧ cFun k ≤ 1) (I : Fin t → Bool) (i : V) :
    |zf d kFun cFun I i| ≤ 1 := by
  unfold zf
  have h1 := boolSeq_mem I (kFun i)
  have h2 := p0_pos d
  have h3 := p0_lt_one (d := d) (by omega)
  have : |boolSeq I (kFun i) - p0 d| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg (hc _).1]
  calc cFun (kFun i) * |boolSeq I (kFun i) - p0 d| ≤ 1 * 1 :=
        mul_le_mul (hc _).2 this (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Labels off the updated bit are unchanged. -/
private lemma zf_update_ne (kFun : V → ℕ) (cFun : ℕ → ℝ) (I : Fin t → Bool) (k : Fin t) (a : Bool)
    (i : V) (h : kFun i ≠ k.val) :
    zf d kFun cFun (Function.update I k a) i = zf d kFun cFun I i := by
  unfold zf; rw [boolSeq_update, if_neg h]

/-- Bounded differences of the centered quadratic form. -/
private lemma Qf_bd (hd : 2 ≤ d) (Y : Finset V) (kFun : V → ℕ) (cFun : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ cFun k ∧ cFun k ≤ 1) (Hr Hn : V → V → ℝ)
    (hHn : ∀ i ∈ Y, ∀ j ∈ Y, |Hr i j| ≤ Hn i j) (hsym : ∀ i ∈ Y, ∀ j ∈ Y, Hn i j = Hn j i)
    (I : Fin t → Bool) (k : Fin t) (a : Bool) :
    |Qf d Y kFun cFun Hr (Function.update I k a) - Qf d Y kFun cFun Hr I| ≤
      2 * ∑ i ∈ Y.filter (fun i => kFun i = k.val), ∑ j ∈ Y, Hn i j := by
  unfold Qf
  exact quad_diff Y (Y.filter (fun i => kFun i = k.val)) (Finset.filter_subset _ _) Hr Hn
    (fun i => zf d kFun cFun I i) (fun i => zf d kFun cFun (Function.update I k a) i) hHn hsym
    (fun i _ => zf_abs hd kFun cFun hc I i) (fun i _ => zf_abs hd kFun cFun hc _ i)
    (fun i hi hni => zf_update_ne kFun cFun I k a i (by simpa [Finset.mem_filter, hi] using hni))

/-- The label-indexed linear part equals `linL` with fibre fields. -/
private lemma Lf_eq (Y : Finset V) (kFun : V → ℕ) (hk : ∀ i ∈ Y, kFun i < t) (cFun : ℕ → ℝ)
    (μ : V → ℝ) (h : Fin t → ℝ)
    (hh : ∀ k : Fin t, h k = cFun k.val * ∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i)
    (I : Fin t → Bool) : Lf d Y kFun cFun μ I = linL d h I := by
  unfold Lf linL
  rw [← fiber_sum Y kFun hk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hh k]
  calc ∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i * zf d kFun cFun I i
      = ∑ i ∈ Y.filter (fun i => kFun i = k.val),
          (cFun k.val * μ i) * (boolSeq I k.val - p0 d) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := (Finset.mem_filter.1 hi).2
        unfold zf; rw [this]; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Covariance of two modulated label deviations (from `StatChainCovStmt`). -/
private lemma sE_zz (hcov : StatChainCovStmt d) (Y : Finset V) (kFun : V → ℕ)
    (hk : ∀ i ∈ Y, kFun i < t) (cFun : ℕ → ℝ) {i j : V} (hi : i ∈ Y) (hj : j ∈ Y) :
    statExp d t (fun I => zf d kFun cFun I i * zf d kFun cFun I j) =
      cFun (kFun i) * cFun (kFun j) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) := by
  have H := (hcov t ⟨kFun i, hk i hi⟩ ⟨kFun j, hk j hj⟩).2
  have e : ∀ I : Fin t → Bool, zf d kFun cFun I i * zf d kFun cFun I j =
      (cFun (kFun i) * cFun (kFun j)) *
        ((boolSeq I (kFun i) - p0 d) * (boolSeq I (kFun j) - p0 d)) := fun I => by
    unfold zf; ring
  simp only [e]
  rw [sE_mul_left]
  exact congrArg _ H

/-- Second moment of the label-indexed linear part. -/
private lemma sE_Lf_sq (hcov : StatChainCovStmt d) (Y : Finset V) (kFun : V → ℕ)
    (hk : ∀ i ∈ Y, kFun i < t) (cFun : ℕ → ℝ) (μ : V → ℝ) :
    statExp d t (fun I => Lf d Y kFun cFun μ I ^ 2) =
      ∑ i ∈ Y, ∑ j ∈ Y, μ i * μ j * (cFun (kFun i) * cFun (kFun j) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))) := by
  have e : ∀ I : Fin t → Bool, Lf d Y kFun cFun μ I ^ 2 =
      ∑ i ∈ Y, ∑ j ∈ Y, μ i * μ j * (zf d kFun cFun I i * zf d kFun cFun I j) := fun I => by
    unfold Lf; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [sE_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sE_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sE_mul_left, sE_zz hcov Y kFun hk cFun hi hj]

/-- Mean of the label-indexed quadratic part. -/
private lemma sE_Qf (hcov : StatChainCovStmt d) (Y : Finset V) (kFun : V → ℕ)
    (hk : ∀ i ∈ Y, kFun i < t) (cFun : ℕ → ℝ) (Hr : V → V → ℝ) :
    statExp d t (fun I => Qf d Y kFun cFun Hr I) =
      (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * (cFun (kFun i) * cFun (kFun j) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))) := by
  have e : ∀ I : Fin t → Bool, Qf d Y kFun cFun Hr I =
      (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * (zf d kFun cFun I i * zf d kFun cFun I j) :=
    fun I => by
    unfold Qf; congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [sE_mul_left, sE_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sE_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sE_mul_left, sE_zz hcov Y kFun hk cFun hi hj]

/-- Assembling `½ E L² + E Q` into the off-diagonal covariance sum. -/
private lemma combine (Y : Finset V) (kFun : V → ℕ) (cFun : ℕ → ℝ) (μ : V → ℝ)
    (Hr : V → V → ℝ) (hdiag : ∀ i ∈ Y, Hr i i + μ i * μ i = 0) :
    (1 / 2 : ℝ) * (∑ i ∈ Y, ∑ j ∈ Y, μ i * μ j * (cFun (kFun i) * cFun (kFun j) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)))) +
      (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, Hr i j * (cFun (kFun i) * cFun (kFun j) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))) =
    (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i, (Hr i j + μ i * μ j) * cFun (kFun i) * cFun (kFun j) *
      (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Y _ hi]
  have : μ i * μ i * (cFun (kFun i) * cFun (kFun i) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun i))) +
      Hr i i * (cFun (kFun i) * cFun (kFun i) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun i))) = 0 := by
    have := hdiag i hi
    calc _ = (Hr i i + μ i * μ i) * (cFun (kFun i) * cFun (kFun i) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun i))) := by ring
      _ = 0 := by rw [this, zero_mul]
  rw [this, zero_add]
  refine Finset.sum_congr rfl fun j _ => by ring

end graph2

section main

/-- The constant `Kc` is nonnegative. -/
private lemma Kc_nonneg {d : ℕ} (hd : 2 ≤ d) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) : 0 ≤ Kc d C₁ := by
  have hq := qd_pos hd
  unfold Kc KsC KbC; positivity

/-- Real updates commute with the complexification `SCSparse.cl`. -/
private lemma cl_update' {V : Type*} [DecidableEq V] (z : V → ℝ) (i : V) (r : ℝ) :
    Function.update (SCSparse.cl z) i (r : ℂ) = SCSparse.cl (Function.update z i r) := by
  funext v
  by_cases h : v = i
  · subst h; simp [SCSparse.cl]
  · simp [SCSparse.cl, Function.update_of_ne h]

/-- `dPart` is real on the real cube. -/
private lemma dPart_im_zero' {V : Type*} [DecidableEq V] {Y : Finset V} {F : (V → ℂ) → ℂ}
    (hpos : ∀ z : V → ℝ, (∀ i ∈ Y, 0 ≤ z i ∧ z i ≤ 1) →
      (F (SCSparse.cl z)).im = 0 ∧ 0 < (F (SCSparse.cl z)).re)
    {z : V → ℝ} (hz : ∀ v ∈ Y, 0 ≤ z v ∧ z v ≤ 1) (i : V) :
    (SCSparse.dPart F i (SCSparse.cl z)).im = 0 := by
  unfold SCSparse.dPart
  have h1 : Function.update (SCSparse.cl z) i 1 = SCSparse.cl (Function.update z i 1) := by
    simpa using cl_update' z i 1
  have h0 : Function.update (SCSparse.cl z) i 0 = SCSparse.cl (Function.update z i 0) := by
    simpa using cl_update' z i 0
  rw [h1, h0, Complex.sub_im]
  have hz1 : ∀ v ∈ Y, 0 ≤ Function.update z i 1 v ∧ Function.update z i 1 v ≤ 1 := fun v hv => by
    by_cases h : v = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hz v hv
  have hz0 : ∀ v ∈ Y, 0 ≤ Function.update z i 0 v ∧ Function.update z i 0 v ≤ 1 := fun v hv => by
    by_cases h : v = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hz v hv
  rw [(hpos _ hz1).1, (hpos _ hz0).1, sub_self]

/-- Node 10 (`proof/chain.md:49–69`): `(R3)` graph-free stationary-chain log expectation. -/
theorem r3_chain_proof {d : ℕ} (hd : 2 ≤ d) (H_r2 : R2QuadStmt) (H_cov : StatChainCovStmt d)
    (H_bd : StatChainBdStmt d) (H_tilt : TiltedChainMixStmt d) : R3ChainStmt d := by
  obtain ⟨C₁, hC₁, ht⟩ := H_tilt
  have ht' : TiltBound d C₁ := ht
  refine ⟨Kc d C₁, Kc_nonneg hd hC₁, ?_⟩
  intro V _ _ Y t kFun F u M A δ ξ hk hcard hu hMA hF1 hpos hA hδ hξ0 hξ1 hM0 hMb hMsum hgξ hgA
    hHrow hsymm cFun hc
  have hq := qd_pos hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 := p0_pos d
  have hp1 := p0_lt_one (d := d) (by omega)
  obtain ⟨μ, hμ⟩ : ∃ μ : V → ℝ, ∀ i, μ i = (SCSparse.gradLog F i (SCSparse.cl u)).re :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Hr, hHr⟩ : ∃ Hr : V → V → ℝ, ∀ i j, Hr i j = (SCSparse.hessLog F i j (SCSparse.cl u)).re :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Hn, hHn⟩ : ∃ Hn : V → V → ℝ, ∀ i j, Hn i j = ‖SCSparse.hessLog F i j (SCSparse.cl u)‖ :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hμ, ← hHr]
  have hu01 : ∀ i ∈ Y, 0 ≤ u i ∧ u i ≤ 1 := fun i hi => by
    rw [hu i hi]; exact ⟨hp0.le, hp1.le⟩
  have hgim : ∀ i : V, (SCSparse.gradLog F i (SCSparse.cl u)).im = 0 := by
    intro i
    unfold SCSparse.gradLog; rw [hF1, div_one]
    exact dPart_im_zero' hpos hu01 i
  have hdiag : ∀ i ∈ Y, Hr i i + μ i * μ i = 0 := by
    intro i _
    rw [hHr, hμ]
    have : SCSparse.hessLog F i i (SCSparse.cl u) = -(SCSparse.gradLog F i (SCSparse.cl u)) ^ 2 := by
      simp [SCSparse.hessLog]
    rw [this, Complex.neg_re, sq, Complex.mul_re, hgim i]; ring
  have hμabs : ∀ i ∈ Y, |μ i| ≤ ξ := fun i hi => by
    rw [hμ]; exact (Complex.abs_re_le_norm _).trans (hgξ i hi)
  have hμsq : ∀ i ∈ Y, μ i ^ 2 ≤ ‖SCSparse.gradLog F i (SCSparse.cl u)‖ ^ 2 := fun i hi => by
    rw [hμ, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hHrn : ∀ i ∈ Y, ∀ j ∈ Y, |Hr i j| ≤ Hn i j := fun i _ j _ => by
    rw [hHr, hHn]; exact Complex.abs_re_le_norm _
  have hHs : ∀ i ∈ Y, ∀ j ∈ Y, Hn i j = Hn j i := fun i hi j hj => by
    rw [hHn, hHn, hsymm i hi j hj]
  have hHn0 : ∀ i j, 0 ≤ Hn i j := fun i j => by rw [hHn]; exact norm_nonneg _
  obtain ⟨h, hh_def⟩ : ∃ h : Fin t → ℝ, ∀ k : Fin t,
      h k = cFun k.val * ∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : Fin t → ℝ, ∀ k : Fin t,
      c k = 2 * ∑ i ∈ Y.filter (fun i => kFun i = k.val), ∑ j ∈ Y, Hn i j := ⟨_, fun _ => rfl⟩
  have hh_bd : ∀ k, |h k| ≤ d * ξ := by
    intro k
    rw [hh_def, abs_mul, abs_of_nonneg (hc k.val).1]
    have h1 : |∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i| ≤ d * ξ := by
      calc _ ≤ ∑ i ∈ Y.filter (fun i => kFun i = k.val), |μ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (Y.filter (fun i => kFun i = k.val)).card • ξ :=
          Finset.sum_le_card_nsmul _ _ _ (fun i hi => hμabs i (Finset.mem_filter.1 hi).1)
        _ = ((Y.filter (fun i => kFun i = k.val)).card : ℝ) * ξ := nsmul_eq_mul _ _
        _ ≤ d * ξ := by
          gcongr; exact_mod_cast hcard k.val
    calc cFun k.val * |∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i| ≤ 1 * (d * ξ) :=
          mul_le_mul (hc _).2 h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hS : ∑ k : Fin t, h k ^ 2 ≤ d * A := by
    have step : ∀ k : Fin t, h k ^ 2 ≤
        d * ∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i ^ 2 := by
      intro k
      rw [hh_def, mul_pow]
      have h1 : cFun k.val ^ 2 ≤ 1 := by nlinarith [(hc k.val).1, (hc k.val).2]
      have h2 := sq_sum_le_card_mul_sum_sq (s := Y.filter (fun i => kFun i = k.val)) (f := μ)
      have h3 : ((Y.filter (fun i => kFun i = k.val)).card : ℝ) ≤ d := by
        exact_mod_cast hcard k.val
      have h4 : 0 ≤ ∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc cFun k.val ^ 2 * (∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i) ^ 2
          ≤ 1 * (∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h2.trans (mul_le_mul_of_nonneg_right h3 h4)
    calc ∑ k : Fin t, h k ^ 2
        ≤ ∑ k : Fin t, (d : ℝ) * ∑ i ∈ Y.filter (fun i => kFun i = k.val), μ i ^ 2 :=
          Finset.sum_le_sum fun k _ => step k
      _ = d * ∑ i ∈ Y, μ i ^ 2 := by
          rw [← Finset.mul_sum, fiber_sum Y kFun hk (fun i => μ i ^ 2)]
      _ ≤ d * A := by
          apply mul_le_mul_of_nonneg_left _ hd0
          exact (Finset.sum_le_sum hμsq).trans hgA
  have hT : ∑ k : Fin t, c k ^ 2 ≤ 4 * d * ξ * A := by
    have step : ∀ k : Fin t, c k ^ 2 ≤ 4 * d *
        ∑ i ∈ Y.filter (fun i => kFun i = k.val), (∑ j ∈ Y, Hn i j) ^ 2 := by
      intro k
      rw [hc_def, mul_pow]
      have h2 := sq_sum_le_card_mul_sum_sq (s := Y.filter (fun i => kFun i = k.val))
        (f := fun i => ∑ j ∈ Y, Hn i j)
      have h3 : ((Y.filter (fun i => kFun i = k.val)).card : ℝ) ≤ d := by
        exact_mod_cast hcard k.val
      have h4 : 0 ≤ ∑ i ∈ Y.filter (fun i => kFun i = k.val), (∑ j ∈ Y, Hn i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := h2.trans (mul_le_mul_of_nonneg_right h3 h4)
      nlinarith
    have hrow : ∑ i ∈ Y, (∑ j ∈ Y, Hn i j) ^ 2 ≤ ξ * A := by
      simpa only [hHn] using hHrow
    calc ∑ k : Fin t, c k ^ 2
        ≤ ∑ k : Fin t, 4 * (d : ℝ) *
            ∑ i ∈ Y.filter (fun i => kFun i = k.val), (∑ j ∈ Y, Hn i j) ^ 2 :=
          Finset.sum_le_sum fun k _ => step k
      _ = 4 * d * ∑ i ∈ Y, (∑ j ∈ Y, Hn i j) ^ 2 := by
          rw [← Finset.mul_sum, fiber_sum Y kFun hk (fun i => (∑ j ∈ Y, Hn i j) ^ 2)]
      _ ≤ 4 * d * (ξ * A) := mul_le_mul_of_nonneg_left hrow (by positivity)
      _ = _ := by ring
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    rw [hc_def]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hHn0 i j)
  have hQbd : ∀ (I : Fin t → Bool) (k : Fin t) (a : Bool),
      |Qf d Y kFun cFun Hr (Function.update I k a) - Qf d Y kFun cFun Hr I| ≤ c k :=
    fun I k a => by rw [hc_def]; exact Qf_bd hd Y kFun cFun hc Hr Hn hHrn hHs I k a
  have core := core_bd hd H_cov H_bd hC₁ ht' h (fun I => Qf d Y kFun cFun Hr I) c hc0 hQbd hA hξ0
    hξ1 hh_bd hS hT
  beta_reduce at core
  -- pointwise expansion
  have hcube : ∀ (I : Fin t → Bool), ∀ i ∈ Y,
      0 ≤ chainY d u Y kFun cFun I i ∧ chainY d u Y kFun cFun I i ≤ 1 := by
    intro I i hi
    simp only [chainY, if_pos hi]
    have h1 := boolSeq_mem I (kFun i)
    have h2 := hc (kFun i)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h2.2) hp0.le, mul_nonneg h2.1 h1.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 h2.2) (sub_nonneg.2 hp1.le),
        mul_nonneg h2.1 (sub_nonneg.2 h1.2)]
  have hptw : ∀ I : Fin t → Bool,
      |Real.log (F (SCSparse.cl (chainY d u Y kFun cFun I))).re -
        (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)| ≤ (1 / 2 : ℝ) * (δ * A) := by
    intro I
    have r2 := H_r2 V Y F u M (δ * A) hMA hu01 hF1 hpos hM0 hMb hMsum _ (hcube I)
    have e1 : ∑ i ∈ Y, (SCSparse.gradLog F i (SCSparse.cl u)).re *
        (chainY d u Y kFun cFun I i - u i) = Lf d Y kFun cFun μ I := by
      unfold Lf; refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hμ]; simp only [chainY, if_pos hi, zf, hu i hi]; ring
    have e2 : (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y, (SCSparse.hessLog F i j (SCSparse.cl u)).re *
        (chainY d u Y kFun cFun I i - u i) * (chainY d u Y kFun cFun I j - u j) =
        Qf d Y kFun cFun Hr I := by
      unfold Qf; congr 1
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [← hHr]; simp only [chainY, if_pos hi, if_pos hj, zf, hu i hi, hu j hj]; ring
    rw [e1, e2] at r2; exact r2
  have hLf : ∀ I, Lf d Y kFun cFun μ I = linL d h I := Lf_eq Y kFun hk cFun μ h hh_def
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 : ℝ) * (δ * A) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε] at hptw
  have hGpos : ∀ I : Fin t → Bool, 0 < (F (SCSparse.cl (chainY d u Y kFun cFun I))).re :=
    fun I => (hpos _ (hcube I)).2
  have upG : ∀ I : Fin t → Bool, (F (SCSparse.cl (chainY d u Y kFun cFun I))).re ≤
      Real.exp ε * Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I) := by
    intro I
    have := (abs_le.1 (hptw I)).2
    calc _ = Real.exp (Real.log (F (SCSparse.cl (chainY d u Y kFun cFun I))).re) :=
          (Real.exp_log (hGpos I)).symm
      _ ≤ Real.exp (ε + (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_add _ _
  have loG : ∀ I : Fin t → Bool, Real.exp (-ε) *
      Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I) ≤
      (F (SCSparse.cl (chainY d u Y kFun cFun I))).re := by
    intro I
    have := (abs_le.1 (hptw I)).1
    calc _ = Real.exp (-ε + (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log (F (SCSparse.cl (chainY d u Y kFun cFun I))).re) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := Real.exp_log (hGpos I)
  have hXpos := sE_pos hd (t := t) _ hGpos
  have hZpos : 0 < statExp d t (fun I => Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)) :=
    sE_pos hd _ fun I => Real.exp_pos _
  have hXup : statExp d t (fun I => (F (SCSparse.cl (chainY d u Y kFun cFun I))).re) ≤
      Real.exp ε * statExp d t (fun I =>
        Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)) := by
    have := sE_mono hd (t := t) upG
    rwa [sE_mul_left] at this
  have hXlo : Real.exp (-ε) * statExp d t (fun I =>
        Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)) ≤
      statExp d t (fun I => (F (SCSparse.cl (chainY d u Y kFun cFun I))).re) := by
    have := sE_mono hd (t := t) loG
    rwa [sE_mul_left] at this
  have hlogX_up : Real.log (statExp d t (fun I => (F (SCSparse.cl (chainY d u Y kFun cFun I))).re))
      ≤ ε + Real.log (statExp d t (fun I =>
        Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I))) := by
    have := Real.log_le_log hXpos hXup
    rwa [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at this
  have hlogX_lo : -ε + Real.log (statExp d t (fun I =>
        Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I))) ≤
      Real.log (statExp d t (fun I => (F (SCSparse.cl (chainY d u Y kFun cFun I))).re)) := by
    have := Real.log_le_log (mul_pos (Real.exp_pos _) hZpos) hXlo
    rwa [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at this
  obtain ⟨EQ, hEQ⟩ : ∃ v : ℝ, statExp d t (fun I => Qf d Y kFun cFun Hr I) = v := ⟨_, rfl⟩
  rw [hEQ] at core
  have hZ'pos : 0 < statExp d t (fun I =>
      Real.exp (linL d h I + (Qf d Y kFun cFun Hr I - EQ))) :=
    sE_pos hd _ fun I => Real.exp_pos _
  have hZeq : statExp d t (fun I => Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I)) =
      Real.exp EQ * statExp d t (fun I =>
        Real.exp (linL d h I + (Qf d Y kFun cFun Hr I - EQ))) := by
    rw [← sE_mul_left]; congr 1; funext I
    rw [← Real.exp_add, hLf I]; congr 1; ring
  have hlogZ : Real.log (statExp d t (fun I =>
      Real.exp (Lf d Y kFun cFun μ I + Qf d Y kFun cFun Hr I))) = EQ + Real.log (statExp d t
        (fun I => Real.exp (linL d h I + (Qf d Y kFun cFun Hr I - EQ)))) := by
    rw [hZeq, Real.log_mul (Real.exp_pos _).ne' hZ'pos.ne', Real.log_exp]
  have hE2 : statExp d t (fun I => linL d h I ^ 2) = ∑ i ∈ Y, ∑ j ∈ Y, μ i * μ j *
      (cFun (kFun i) * cFun (kFun j) *
        (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j))) := by
    have := sE_Lf_sq H_cov Y kFun hk cFun μ
    simp only [hLf] at this
    exact this
  have hEQ' := sE_Qf H_cov Y kFun hk cFun Hr
  rw [hEQ] at hEQ'
  have hid : (1 / 2 : ℝ) * statExp d t (fun I => linL d h I ^ 2) + EQ =
      (1 / 2 : ℝ) * ∑ i ∈ Y, ∑ j ∈ Y.erase i, (Hr i j + μ i * μ j) * cFun (kFun i) *
        cFun (kFun j) * (p0 d * (1 - p0 d) * (-(pd d)) ^ idxDist (kFun i) (kFun j)) := by
    rw [hE2, hEQ']; exact combine Y kFun cFun μ Hr hdiag
  rw [← hid]
  have hring : (δ + Kc d C₁ * (ξ + Real.sqrt ξ)) * A = δ * A + Kc d C₁ * (ξ + Real.sqrt ξ) * A := by
    ring
  have hεδ : ε ≤ δ * A := by rw [hε]; nlinarith [mul_nonneg hδ hA]
  rw [hring]
  have c1 := abs_le.1 core
  rw [abs_le]
  constructor <;> linarith [c1.1, c1.2]

end main

end N
end SCChain
end CritFPTAS
