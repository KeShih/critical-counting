import CritFPTAS.MSADefs

/-!
# MS-A node N1 `eta_inj` (proof)

Frozen statement: `MSANodes.lean` (N1). For `d ≥ 2`, `Kb ≥ 1`: `M ≥ 1`, so for `ε ∈ (0,1]`
`η = ε/(2M) ∈ (0, 1/2]`, no `min` of `δ`, `s` saturates, and
`etaLT = η²/2 · (η/κ)^Cg / (48(n+1))`, `etaCT = (η²/2)² (η/κ)^{4Cg} / ((n+1)⁴ ·const)` with
`κ = 2(2n+2)(Cf(n+1)+1)`: monomials in `η` with positive coefficients, hence injective.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA

theorem M_ge_one {d : ℕ} (hd : 2 ≤ d) (c : AlgConsts) (hKb : 1 ≤ c.Kb) (n : ℕ) :
    1 ≤ c.M d n := by
  have hd1 : (1 : ℚ) ≤ (d : ℚ) - 1 := by
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have hdpos : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  have hdd : (0 : ℚ) < d := by linarith
  -- lamcQ d ≥ 1/(d-1)
  have hpow : ((d : ℚ) - 1) ^ d ≤ (d : ℚ) ^ d :=
    pow_le_pow_left₀ hdpos.le (by linarith) d
  have hlam : 1 / ((d : ℚ) - 1) ≤ lamcQ d := by
    unfold lamcQ
    rw [pow_succ, div_le_div_iff₀ hdpos (by positivity)]
    nlinarith [pow_pos hdpos d]
  -- (qdQ d)⁻¹ ^ d ≥ 1
  have hq : 1 ≤ (qdQ d)⁻¹ ^ d := by
    apply one_le_pow₀
    unfold qdQ
    rw [inv_div, le_div_iff₀ hdpos]
    linarith
  have hn1 : (1 : ℚ) ≤ (n : ℚ) + 1 := by
    have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith
  have hKbq : (1 : ℚ) ≤ c.Kb := by exact_mod_cast hKb
  have hd2 : (3 : ℚ) ≤ (d : ℚ) + 1 := by
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  unfold AlgConsts.M
  have hlam0 : 0 < lamcQ d := lt_of_lt_of_le (by positivity) hlam
  have hA : 1 ≤ lamcQ d * ((d : ℚ) + 1) * ((d : ℚ) + 1) := by
    have h1 : 1 / ((d : ℚ) - 1) * (((d : ℚ) + 1) * ((d : ℚ) + 1)) ≤
        lamcQ d * (((d : ℚ) + 1) * ((d : ℚ) + 1)) :=
      mul_le_mul_of_nonneg_right hlam (by positivity)
    have h2 : 1 ≤ 1 / ((d : ℚ) - 1) * (((d : ℚ) + 1) * ((d : ℚ) + 1)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hdpos]
      nlinarith
    calc (1 : ℚ) ≤ lamcQ d * (((d : ℚ) + 1) * ((d : ℚ) + 1)) := h2.trans h1
      _ = lamcQ d * ((d : ℚ) + 1) * ((d : ℚ) + 1) := by ring
  have hB : 1 ≤ (qdQ d)⁻¹ ^ d * (c.Kb : ℚ) * (((n : ℚ) + 1) * ((n : ℚ) + 1)) := by
    have := mul_le_mul hq hKbq zero_le_one (by positivity)
    have h3 : (1 : ℚ) ≤ ((n : ℚ) + 1) * ((n : ℚ) + 1) := by nlinarith
    calc (1 : ℚ) = 1 * 1 * 1 := by ring
      _ ≤ (qdQ d)⁻¹ ^ d * (c.Kb : ℚ) * (((n : ℚ) + 1) * ((n : ℚ) + 1)) := by
        apply mul_le_mul _ h3 zero_le_one (by positivity)
        simpa using this
  calc (1 : ℚ) = 1 * 1 := by ring
    _ ≤ (lamcQ d * ((d : ℚ) + 1) * ((d : ℚ) + 1)) *
        ((qdQ d)⁻¹ ^ d * (c.Kb : ℚ) * (((n : ℚ) + 1) * ((n : ℚ) + 1))) :=
      mul_le_mul hA hB zero_le_one (by positivity)
    _ = lamcQ d * (d + 1) * (n + 1) * ((qdQ d)⁻¹ ^ d * (d + 1) * c.Kb * (n + 1)) := by ring

/-- The unsaturated closed forms. -/
theorem eta_forms {d : ℕ} (hd : 2 ≤ d) (c : AlgConsts) (hKb : 1 ≤ c.Kb) (n : ℕ) {ε : ℚ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    c.delta d n ε = c.eta d n ε ^ 2 / 2 ∧
      c.s d n ε = c.eta d n ε / (2 * (c.Cf * (n + 1) + 1)) ∧ 0 < c.eta d n ε := by
  have hM := M_ge_one hd c hKb n
  have hM0 : 0 < c.M d n := lt_of_lt_of_le one_pos hM
  have he0 : 0 < c.eta d n ε := by unfold AlgConsts.eta; positivity
  have he1 : c.eta d n ε ≤ 1 / 2 := by
    unfold AlgConsts.eta
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hA : (1 : ℚ) ≤ 2 * (c.Cf * (n + 1) + 1) := by
    have : (0 : ℚ) ≤ c.Cf * (n + 1) := by positivity
    linarith
  refine ⟨?_, ?_, he0⟩
  · unfold AlgConsts.delta
    apply min_eq_right
    nlinarith
  · unfold AlgConsts.s
    apply min_eq_right
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem eta_inj {d : ℕ} (hd : 2 ≤ d) (c : AlgConsts) (hKop : 1 ≤ c.Kop) (hKb : 1 ≤ c.Kb)
    (n : ℕ) {ε₁ ε₂ : ℚ} (h₁ : 0 < ε₁) (h₁' : ε₁ ≤ 1) (h₂ : 0 < ε₂) (h₂' : ε₂ ≤ 1) :
    (c.etaLT d n ε₁ = c.etaLT d n ε₂ → ε₁ = ε₂) ∧
      (c.etaCT d n ε₁ = c.etaCT d n ε₂ → ε₁ = ε₂) := by
  obtain ⟨hd1, hs1, he1⟩ := eta_forms hd c hKb n h₁ h₁'
  obtain ⟨hd2, hs2, he2⟩ := eta_forms hd c hKb n h₂ h₂'
  have hM0 : 0 < c.M d n := lt_of_lt_of_le one_pos (M_ge_one hd c hKb n)
  set A : ℚ := 2 * (c.Cf * (n + 1) + 1) with hAdef
  have hA0 : 0 < A := by positivity
  set κ : ℚ := (2 * n + 2) * A with hκdef
  have hκ0 : 0 < κ := by positivity
  have hn0 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hKop0 : (0 : ℚ) < c.Kop := by exact_mod_cast hKop
  -- `R = (κ/η)^Cg`
  have hR : ∀ {ε : ℚ}, c.s d n ε = c.eta d n ε / A → 0 < c.eta d n ε →
      c.R d n ε = (κ / c.eta d n ε) ^ c.Cg := by
    intro ε hs he
    unfold AlgConsts.R
    rw [hs, hκdef]
    congr 1
    field_simp
  -- the accuracy is a strictly monotone function of `η` (as a monomial)
  have heta : ∀ {ε ε' : ℚ}, c.eta d n ε = c.eta d n ε' → ε = ε' := by
    intro ε ε' h
    unfold AlgConsts.eta at h
    field_simp at h
    linarith
  have mono_inj : ∀ (k : ℕ) {x y : ℚ}, 0 < x → 0 < y → x ^ k = y ^ k → 0 < k → x = y := by
    intro k x y hx hy h hk
    exact (pow_left_inj₀ hx.le hy.le (Nat.pos_iff_ne_zero.mp hk)).1 h
  have hLT : ∀ {ε : ℚ}, c.delta d n ε = c.eta d n ε ^ 2 / 2 → c.s d n ε = c.eta d n ε / A →
      0 < c.eta d n ε →
      c.etaLT d n ε = c.eta d n ε ^ (c.Cg + 2) / (96 * κ ^ c.Cg * ((n : ℚ) + 1)) := by
    intro ε hδ hs he
    have he' : c.eta d n ε ≠ 0 := he.ne'
    unfold AlgConsts.etaLT
    rw [hδ, hR hs he, div_pow]
    field_simp
    ring
  have hCT : ∀ {ε : ℚ}, c.delta d n ε = c.eta d n ε ^ 2 / 2 → c.s d n ε = c.eta d n ε / A →
      0 < c.eta d n ε →
      c.etaCT d n ε = c.eta d n ε ^ (4 * c.Cg + 4) /
        (27648 * (c.Kop : ℚ) ^ 6 * ((n : ℚ) + 1) ^ 4 * κ ^ (4 * c.Cg)) := by
    intro ε hδ hs he
    have he' : c.eta d n ε ≠ 0 := he.ne'
    unfold AlgConsts.etaCT AlgConsts.xi AlgConsts.gamma AlgConsts.B
    rw [hδ, hR hs he, div_pow]
    field_simp
    ring
  have hden1 : (0 : ℚ) < 96 * κ ^ c.Cg * ((n : ℚ) + 1) := by positivity
  have hden2 : (0 : ℚ) < 27648 * (c.Kop : ℚ) ^ 6 * ((n : ℚ) + 1) ^ 4 * κ ^ (4 * c.Cg) := by
    positivity
  constructor
  · intro h
    apply heta
    rw [hLT hd1 hs1 he1, hLT hd2 hs2 he2] at h
    have h' := (div_left_inj' hden1.ne').1 h
    exact mono_inj _ he1 he2 h' (by omega)
  · intro h
    apply heta
    rw [hCT hd1 hs1 he1, hCT hd2 hs2 he2] at h
    have h' := (div_left_inj' hden2.ne').1 h
    exact mono_inj _ he1 he2 h' (by omega)

end CritFPTAS.MSA.N
