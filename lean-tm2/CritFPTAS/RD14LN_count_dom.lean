import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `count_dom` (W-D §3.4 steps 2–3; `packets.md:20`). -/
theorem count_dom_proof : CountDomStmt := by
  intro c₀ cX M Ch Cg C18 hc₀ hcX hCg hC18
  let K : ℕ := max Ch 1
  have hK_ge1 : 1 ≤ K := le_max_right Ch 1
  have hCh_le : Ch ≤ K := le_max_left Ch 1
  let u : ℝ := min (Real.exp (-(C18 + 1))) (min (cX / (c₀ * (1 + 2 * Cg))) (Real.exp (-Cg) / 2))
  have hden : 0 < c₀ * (1 + 2 * Cg) := mul_pos hc₀ (by linarith)
  have hu_pos : 0 < u :=
    lt_min (Real.exp_pos _) (lt_min (div_pos hcX hden) (by positivity))
  have hu_C18 : u ≤ Real.exp (-(C18 + 1)) := min_le_left _ _
  have hu_cX : u ≤ cX / (c₀ * (1 + 2 * Cg)) := (min_le_right _ _).trans (min_le_left _ _)
  have hu_Cg : u ≤ Real.exp (-Cg) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hu_le_one : u ≤ 1 := by
    have hexp : Real.exp (-Cg) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have huc_all : c₀ * u + 2 * c₀ * u * Cg ≤ cX := by
    have h := (le_div_iff₀ hden).mp hu_cX
    linarith [show c₀ * u + 2 * c₀ * u * Cg = u * (c₀ * (1 + 2 * Cg)) by ring]
  have huc0 : c₀ * u ≤ cX := by
    have h1 : 0 ≤ 2 * c₀ * u * Cg := by positivity
    linarith
  have hucg : 2 * c₀ * u * Cg ≤ cX := by
    have h1 : 0 ≤ c₀ * u := by positivity
    linarith
  have hu_expCg : u * Real.exp Cg ≤ 1 / 2 := by
    calc u * Real.exp Cg
        ≤ (Real.exp (-Cg) / 2) * Real.exp Cg :=
          mul_le_mul_of_nonneg_right hu_Cg (Real.exp_pos _).le
      _ = Real.exp (-Cg + Cg) / 2 := by rw [div_mul_eq_mul_div, ← Real.exp_add]
      _ = 1 / 2 := by simp
  refine ⟨⌈2 * (M : ℝ) / u ^ (2 * K)⌉₊ + 1, ?_⟩
  intro B hB Qlen I NG NS Z hZ hNG0 hNS0 hNG_le hI
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have h1 : 1 ≤ B := le_trans (Nat.le_add_left 1 _) hB
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h1)
  let y : ℝ := (B : ℝ)⁻¹ * (M : ℝ)
  have hy0 : 0 ≤ y := by positivity
  have hy_le : y ≤ u ^ (2 * K) * (1 / 2) := by
    have hceil : 2 * (M : ℝ) / u ^ (2 * K) ≤ (B : ℝ) := by
      calc 2 * (M : ℝ) / u ^ (2 * K)
          ≤ (⌈2 * (M : ℝ) / u ^ (2 * K)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈2 * (M : ℝ) / u ^ (2 * K)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        _ ≤ (B : ℝ) := by exact_mod_cast hB
    have hmul : 2 * (M : ℝ) ≤ (B : ℝ) * u ^ (2 * K) :=
      (div_le_iff₀ (pow_pos hu_pos (2 * K))).mp hceil
    have hdiv : (M : ℝ) / (B : ℝ) ≤ u ^ (2 * K) / 2 := by
      rw [div_le_div_iff₀ hBpos (by norm_num : (0 : ℝ) < 2)]
      linarith [show (M : ℝ) * 2 = 2 * (M : ℝ) by ring,
                show u ^ (2 * K) * (B : ℝ) = (B : ℝ) * u ^ (2 * K) by ring]
    calc y = (M : ℝ) / (B : ℝ) := by simp [y, div_eq_inv_mul]
      _ ≤ u ^ (2 * K) / 2 := hdiv
      _ = u ^ (2 * K) * (1 / 2) := by ring
  let a : ℕ → ℝ := fun r => NG r + NS r
  have ha0 : ∀ r, 0 ≤ a r := fun r => add_nonneg (hNG0 r) (hNS0 r)
  have hstep1 : ∑ q ∈ Icc 1 Qlen, ((B : ℝ)⁻¹) ^ q * I q ≤
      ∑ q ∈ Icc 1 Qlen, y ^ q * ∑ r ∈ range (Ch * q + 1), a r := by
    refine Finset.sum_le_sum fun q hq => ?_
    calc ((B : ℝ)⁻¹) ^ q * I q
        ≤ ((B : ℝ)⁻¹) ^ q * ((M : ℝ) ^ q * ∑ r ∈ range (Ch * q + 1), a r) :=
          mul_le_mul_of_nonneg_left (hI q hq) (by positivity)
      _ = y ^ q * ∑ r ∈ range (Ch * q + 1), a r := by
          rw [← mul_assoc, ← mul_pow]
  have hswap :
      ∑ q ∈ Icc 1 Qlen, y ^ q * ∑ r ∈ range (Ch * q + 1), a r =
      ∑ r ∈ range (Ch * Qlen + 1),
        a r * ∑ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q), y ^ q := by
    calc ∑ q ∈ Icc 1 Qlen, y ^ q * ∑ r ∈ range (Ch * q + 1), a r
        = ∑ q ∈ Icc 1 Qlen, ∑ r ∈ range (Ch * q + 1), y ^ q * a r := by
          simp_rw [Finset.mul_sum]
      _ = ∑ q ∈ Icc 1 Qlen, ∑ r ∈ range (Ch * Qlen + 1),
            if r ≤ Ch * q then y ^ q * a r else 0 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r
          simp only [mem_filter, mem_range, mem_Icc] at hq ⊢
          have hle : Ch * q ≤ Ch * Qlen := Nat.mul_le_mul_left Ch hq.2
          omega
      _ = ∑ r ∈ range (Ch * Qlen + 1), ∑ q ∈ Icc 1 Qlen,
            if r ≤ Ch * q then y ^ q * a r else 0 := Finset.sum_comm
      _ = ∑ r ∈ range (Ch * Qlen + 1),
            a r * ∑ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q), y ^ q := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hgeom_Icc : ∑ q ∈ Icc 1 Qlen, (1 / 2 : ℝ) ^ q ≤ 1 := by
    have hset : range (Qlen + 1) = insert 0 (Icc 1 Qlen) := by
      ext k
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Icc 1 Qlen := by simp
    have hsum : ∑ q ∈ range (Qlen + 1), (1 / 2 : ℝ) ^ q =
        1 + ∑ q ∈ Icc 1 Qlen, (1 / 2 : ℝ) ^ q := by
      rw [hset, Finset.sum_insert h0, pow_zero]
    linarith [sum_geometric_two_le (Qlen + 1)]
  have hinner : ∀ r, ∑ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q), y ^ q ≤ u ^ (r + 1) := by
    intro r
    have hterm : ∀ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q),
        y ^ q ≤ u ^ (r + 1) * (1 / 2 : ℝ) ^ q := by
      intro q hq
      simp only [mem_filter, mem_Icc] at hq
      have hexp : r + 1 ≤ 2 * K * q := by
        have h1 : r ≤ K * q := le_trans hq.2 (Nat.mul_le_mul_right q hCh_le)
        have h2 : 1 ≤ K * q := Nat.mul_le_mul hK_ge1 hq.1.1
        calc r + 1 ≤ K * q + K * q := Nat.add_le_add h1 h2
          _ = 2 * K * q := by ring
      calc y ^ q
          ≤ (u ^ (2 * K) * (1 / 2 : ℝ)) ^ q := pow_le_pow_left₀ hy0 hy_le q
        _ = u ^ (2 * K * q) * (1 / 2 : ℝ) ^ q := by rw [mul_pow, ← pow_mul]
        _ ≤ u ^ (r + 1) * (1 / 2 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hu_pos.le hu_le_one hexp) (by positivity)
    calc ∑ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q), y ^ q
        ≤ ∑ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q), u ^ (r + 1) * (1 / 2 : ℝ) ^ q :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ q ∈ Icc 1 Qlen, u ^ (r + 1) * (1 / 2 : ℝ) ^ q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
      _ = u ^ (r + 1) * ∑ q ∈ Icc 1 Qlen, (1 / 2 : ℝ) ^ q := by rw [Finset.mul_sum]
      _ ≤ u ^ (r + 1) * 1 := mul_le_mul_of_nonneg_left hgeom_Icc (by positivity)
      _ = u ^ (r + 1) := mul_one _
  have hS : ∑ r ∈ range (Ch * Qlen + 1), c₀ * u ^ (r + 1) * NS r ≤
      cX * ∑ r ∈ range (Ch * Qlen + 1), Real.exp (-((C18 + 1) * (r : ℝ))) * NS r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hexp : (Real.exp (-(C18 + 1))) ^ r = Real.exp (-((C18 + 1) * (r : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hpow : u ^ r ≤ Real.exp (-((C18 + 1) * (r : ℝ))) := by
      rw [← hexp]
      exact pow_le_pow_left₀ hu_pos.le hu_C18 r
    have hcoef : c₀ * u ^ (r + 1) ≤ cX * Real.exp (-((C18 + 1) * (r : ℝ))) := by
      calc c₀ * u ^ (r + 1)
          = (c₀ * u) * u ^ r := by rw [pow_succ']; ring
        _ ≤ cX * Real.exp (-((C18 + 1) * (r : ℝ))) :=
            mul_le_mul huc0 hpow (pow_nonneg hu_pos.le r) hcX.le
    calc c₀ * u ^ (r + 1) * NS r
        ≤ (cX * Real.exp (-((C18 + 1) * (r : ℝ)))) * NS r :=
          mul_le_mul_of_nonneg_right hcoef (hNS0 r)
      _ = cX * (Real.exp (-((C18 + 1) * (r : ℝ))) * NS r) := by ring
  have hG : ∑ r ∈ range (Ch * Qlen + 1), c₀ * u ^ (r + 1) * NG r ≤ cX * Z := by
    have hterm : ∀ r ∈ range (Ch * Qlen + 1),
        c₀ * u ^ (r + 1) * NG r ≤ (c₀ * u * Cg * Z) * (1 / 2 : ℝ) ^ r := by
      intro r _
      have hexp : Real.exp (Cg * (r : ℝ)) = (Real.exp Cg) ^ r := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hpow : (u * Real.exp Cg) ^ r ≤ (1 / 2 : ℝ) ^ r :=
        pow_le_pow_left₀ (mul_nonneg hu_pos.le (Real.exp_pos _).le) hu_expCg r
      calc c₀ * u ^ (r + 1) * NG r
          ≤ c₀ * u ^ (r + 1) * (Cg * Real.exp (Cg * (r : ℝ)) * Z) :=
            mul_le_mul_of_nonneg_left (hNG_le r) (by positivity)
        _ = (c₀ * u * Cg * Z) * (u * Real.exp Cg) ^ r := by
            rw [hexp, pow_succ', mul_pow]
            ring
        _ ≤ (c₀ * u * Cg * Z) * (1 / 2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    calc ∑ r ∈ range (Ch * Qlen + 1), c₀ * u ^ (r + 1) * NG r
        ≤ ∑ r ∈ range (Ch * Qlen + 1), (c₀ * u * Cg * Z) * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum hterm
      _ = (c₀ * u * Cg * Z) * ∑ r ∈ range (Ch * Qlen + 1), (1 / 2 : ℝ) ^ r := by
          rw [Finset.mul_sum]
      _ ≤ (c₀ * u * Cg * Z) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le (Ch * Qlen + 1)) (by positivity)
      _ = (2 * c₀ * u * Cg) * Z := by ring
      _ ≤ cX * Z := mul_le_mul_of_nonneg_right hucg hZ
  calc c₀ * ∑ q ∈ Icc 1 Qlen, ((B : ℝ)⁻¹) ^ q * I q
      ≤ c₀ * ∑ q ∈ Icc 1 Qlen, y ^ q * ∑ r ∈ range (Ch * q + 1), a r :=
        mul_le_mul_of_nonneg_left hstep1 hc₀.le
    _ = c₀ * ∑ r ∈ range (Ch * Qlen + 1),
          a r * ∑ q ∈ (Icc 1 Qlen).filter (fun q => r ≤ Ch * q), y ^ q := by rw [hswap]
    _ ≤ c₀ * ∑ r ∈ range (Ch * Qlen + 1), a r * u ^ (r + 1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hinner r) (ha0 r)) hc₀.le
    _ = ∑ r ∈ range (Ch * Qlen + 1), c₀ * u ^ (r + 1) * NG r +
        ∑ r ∈ range (Ch * Qlen + 1), c₀ * u ^ (r + 1) * NS r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by dsimp only [a]; ring
    _ ≤ cX * Z + cX * ∑ r ∈ range (Ch * Qlen + 1), Real.exp (-((C18 + 1) * (r : ℝ))) * NS r :=
        add_le_add hG hS
    _ = cX * (∑ r ∈ range (Ch * Qlen + 1), Real.exp (-((C18 + 1) * (r : ℝ))) * NS r + Z) := by
        ring

end CritFPTAS.RD14L.N
