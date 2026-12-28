import CritFPTAS.klakitDefsLA

/-!
# klakit node `ldlWit_grid` (WIT, v1 sub-node of the Bareiss node `ldlInv_bits`)

Frozen statement: `KLANodes.lean:78` (`CritFPTAS.KLA.ldlWit_grid`, v1); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (node 4).  `may_assume`: none.

Source: "**Main new risk:** the Bareiss bit bounds of the elimination witness",
COMPUTABLE-SIMPLIFIED §3 Step 2.

## Statement (verbatim from the skeleton)

If every level entry of `ldlQ` on `S` has `sizeQ ≤ σ` (`LDLLev σ n S`) and `ldlQ n S = .neg x`,
all entries of `x` lie on one grid `1/D` (old `Walks.Cost.OnGrid`), with `D` and the magnitudes at
most `2^{(n+σ+2)^C}`.  Proved with `C = 3`.

## Proof

Induction on `n` along the case split of `ldlQ` (as in `ldlQ_witness_aux`), with the explicit
bound `E n σ = (n+σ+2)^3` for both the grid `D` and the magnitude:

* `S 0 0 < 0`: `x = e₀`, grid `1`, magnitude `1`.
* `S 0 0 = 0`, `a = S 0 (j+1) ≠ 0`: `x = zeroWit S j = (z, e_j)` with
  `z = (0 − c/(a+a)) − a`, `c = S(j+1)(j+1)`.  Since `c/(a+a) = c·a⁻¹/2` and `a⁻¹` lies on the grid
  `|num a|` with magnitude `den a` (`ldlWit_grid_inv`), `z` lies on the grid
  `D₀ = den c·|num a|·2·den a < 2^{3σ+1}` with `|z| ≤ 2^σ·den a + 2^σ ≤ 2^{2σ+1}`.
* `S 0 0 = 0`, zero leading row (skip): `x = (0, x')`, same grid as `x'`.
* `p = S 0 0 > 0` (pivot lift): `x = (x₀, x')` with `x₀ = (0 − Σ_l S0(l+1)·x'_l)·p⁻¹`.  The row
  lies on the grid `Dr = ∏_l den S0(l+1) ≤ 2^{σn}`, the products on `Dr·D'` with magnitude
  `2^σ·2^E`, the sum (as a list sum, `Fin.sum_univ_def`) on `Dr·D'` with magnitude `n·2^σ·2^E`, and
  `x₀` on `Dr·D'·|num p|` with magnitude `n·2^σ·2^E·den p ≤ 2^{n+2σ+E}`; `x'` moves to the new
  grid by `OnGrid.of_dvd`.  The exponent recursion closes because
  `σn + E + σ ≤ E(n+1)` and `n + 2σ + E ≤ E(n+1)` for `E = (n+σ+2)^3`.

No Cramer argument is needed: the grid grows by a factor `≤ 2^{σ(n+1)}` per pivot level, so the
exponent stays polynomial.

Reused (exact names): `CriticalCounting.Walks.Cost.OnGrid` and `OnGrid.mono`, `OnGrid.of_dvd`,
`OnGrid.zero`, `OnGrid.natCast`, `OnGrid.sub`, `OnGrid.mul`, `OnGrid.div_nat`, `OnGrid.list_sum`
(`Walks/Cost/HCBase.lean`); `onGrid_of_den_dvd`, `natAbs_num_lt_two_pow`, `size_den_le`
(`Walks/Cost/HCLevelBase.lean`); `find_some_row`, `ldlQ`, `zeroWit`, `LDLLev` (`klakitDefsLA`,
`KLADefs`); Mathlib `Nat.size_le`, `Finset.prod_le_pow_card`, `Finset.dvd_prod_of_mem`,
`Finset.prod_pos`, `Fin.sum_univ_def`, `Rat.mul_den_eq_num`, `Int.natAbs_eq`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)
open CriticalCounting.Walks.Cost (OnGrid onGrid_of_den_dvd natAbs_num_lt_two_pow size_den_le)

/-! ## Helpers (prefixed `ldlWit_grid_`) -/

/-- A rational of size `≤ σ` has denominator `< 2^σ`. -/
theorem ldlWit_grid_den_lt {q : ℚ} {σ : ℕ} (h : sizeQ q ≤ σ) : q.den < 2 ^ σ :=
  Nat.size_le.1 (size_den_le h)

/-- A rational of size `≤ σ` lies on the grid of its denominator with magnitude `2^σ`. -/
theorem ldlWit_grid_entry {q : ℚ} {σ : ℕ} (h : sizeQ q ≤ σ) : OnGrid q.den (2 ^ σ) q :=
  (onGrid_of_den_dvd (dvd_refl _)).mono (natAbs_num_lt_two_pow h).le

/-- The inverse of a nonzero rational lies on the grid `|num q|` with magnitude `den q`. -/
theorem ldlWit_grid_inv {q : ℚ} (hq : q ≠ 0) : OnGrid q.num.natAbs q.den q⁻¹ := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hden : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hA : (1 : ℚ) ≤ (q.num.natAbs : ℚ) := by exact_mod_cast Int.natAbs_pos.2 hnum
  have key : |q⁻¹| * (q.num.natAbs : ℚ) = q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, hden, ← abs_mul, ← mul_assoc, inv_mul_cancel₀ hq, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hb : |q⁻¹| ≤ q.den := (le_mul_of_one_le_right (abs_nonneg _) hA).trans key.le
  have eabs : ((q.num.natAbs : ℕ) : ℚ) = |(q.num : ℚ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rcases lt_or_gt_of_ne hnum with hlt | hgt
  · refine ⟨-(q.den : ℤ), ?_, hb⟩
    have hlt' : (q.num : ℚ) < 0 := by exact_mod_cast hlt
    rw [eabs, abs_of_neg hlt', hden, mul_neg, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    push_cast; rfl
  · refine ⟨q.den, ?_, hb⟩
    have hgt' : (0 : ℚ) < q.num := by exact_mod_cast hgt
    rw [eabs, abs_of_pos hgt', hden, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    push_cast; rfl

/-- `1` on any grid with magnitude `≥ 1`. -/
theorem ldlWit_grid_one {D B : ℕ} (h : 1 ≤ B) : OnGrid D B (1 : ℚ) := by
  simpa using (OnGrid.natCast (D := D) (n := 1) h)

/-- Exponent arithmetic of the pivot lift (grid). -/
theorem ldlWit_grid_arith1 (n σ : ℕ) :
    σ * n + (n + σ + 2) ^ 3 + σ ≤ (n + 1 + σ + 2) ^ 3 := by
  have e : n + 1 + σ + 2 = (n + σ + 2) + 1 := by omega
  rw [e]
  have h1 : σ * n ≤ (n + σ + 2) * (n + σ + 2) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Exponent arithmetic of the pivot lift (magnitude). -/
theorem ldlWit_grid_arith2 (n σ : ℕ) :
    n + σ + (n + σ + 2) ^ 3 + σ ≤ (n + 1 + σ + 2) ^ 3 := by
  have e : n + 1 + σ + 2 = (n + σ + 2) + 1 := by omega
  rw [e]
  nlinarith

/-- Exponent arithmetic of the zero-pivot witness. -/
theorem ldlWit_grid_arith3 (n σ : ℕ) : σ + σ + 1 + σ ≤ (n + 1 + σ + 2) ^ 3 := by
  have h2 : (n + 1 + σ + 2) * 3 * 1 ≤ (n + 1 + σ + 2) ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
  linarith

/-- **Explicit-bound form** of `ldlWit_grid`: grid and magnitude `≤ 2^{(n+σ+2)^3}`. -/
theorem ldlWit_grid_aux : ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ),
    LDLLev σ n S → ldlQ n S = .neg x →
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((n + σ + 2) ^ 3) ∧
      ∀ i, OnGrid D (2 ^ ((n + σ + 2) ^ 3)) (x i)
  | 0, _, S, x, _, h => by rw [ldlQ] at h; cases h
  | n + 1, σ, S, x, hL, h => by
    obtain ⟨hE, hZ, hP⟩ := hL
    have hmono : (n + σ + 2) ^ 3 ≤ (n + 1 + σ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hmono2 : 2 ^ ((n + σ + 2) ^ 3) ≤ 2 ^ ((n + 1 + σ + 2) ^ 3) :=
      Nat.pow_le_pow_right two_pos hmono
    have h1B : 1 ≤ 2 ^ ((n + 1 + σ + 2) ^ 3) := Nat.one_le_two_pow
    by_cases hneg : S 0 0 < 0
    · -- negative pivot: `e₀`
      rw [ldlQ, if_pos hneg] at h
      cases h
      refine ⟨1, one_pos, h1B, fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact ldlWit_grid_one h1B
      · simp only [Fin.cons_succ]; exact OnGrid.zero.mono (Nat.zero_le _)
    by_cases hz : S 0 0 = 0
    · rw [ldlQ, if_neg hneg, if_pos hz] at h
      cases hf : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
      | some j =>
        -- zero pivot, nonzero row: `zeroWit`
        rw [hf] at h
        cases h
        have ha : S 0 j.succ ≠ 0 := find_some_row hf
        have hsa := hE 0 j.succ
        have hsc := hE j.succ j.succ
        have hu : OnGrid ((S j.succ j.succ).den * (S 0 j.succ).num.natAbs * 2)
            (2 ^ σ * (S 0 j.succ).den) (S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) := by
          have e : S j.succ j.succ / (S 0 j.succ + S 0 j.succ)
              = S j.succ j.succ * (S 0 j.succ)⁻¹ / ((2 : ℕ) : ℚ) := by
            push_cast; field_simp; ring
          rw [e]
          exact ((ldlWit_grid_entry hsc).mul (ldlWit_grid_inv ha)).div_nat two_pos
        have hz0 : OnGrid ((S j.succ j.succ).den * (S 0 j.succ).num.natAbs * 2 * (S 0 j.succ).den)
            (0 + 2 ^ σ * (S 0 j.succ).den + 2 ^ σ)
            ((0 - S j.succ j.succ / (S 0 j.succ + S 0 j.succ)) - S 0 j.succ) :=
          (OnGrid.zero.sub (hu.of_dvd ⟨(S 0 j.succ).den, rfl⟩)).sub
            ((ldlWit_grid_entry hsa).of_dvd ⟨(S j.succ j.succ).den * (S 0 j.succ).num.natAbs * 2,
              by ring⟩)
        have hcd := ldlWit_grid_den_lt hsc
        have had := ldlWit_grid_den_lt hsa
        have han := natAbs_num_lt_two_pow hsa
        have hpos : 0 < (S 0 j.succ).num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 ha)
        have h3 := ldlWit_grid_arith3 n σ
        refine ⟨(S j.succ j.succ).den * (S 0 j.succ).num.natAbs * 2 * (S 0 j.succ).den,
          by positivity, ?_, fun i => ?_⟩
        · calc (S j.succ j.succ).den * (S 0 j.succ).num.natAbs * 2 * (S 0 j.succ).den
              ≤ 2 ^ σ * 2 ^ σ * 2 * 2 ^ σ :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcd.le han.le) le_rfl) had.le
            _ = 2 ^ (σ + σ + 1 + σ) := by rw [pow_add, pow_add, pow_add, pow_one]
            _ ≤ 2 ^ ((n + 1 + σ + 2) ^ 3) := Nat.pow_le_pow_right two_pos h3
        · refine Fin.cases ?_ (fun i => ?_) i
          · simp only [zeroWit, Fin.cons_zero]
            refine hz0.mono ?_
            have h2 : 2 ^ σ * (S 0 j.succ).den ≤ 2 ^ σ * 2 ^ σ := Nat.mul_le_mul_left _ had.le
            have h2' : 2 ^ σ ≤ 2 ^ σ * 2 ^ σ := Nat.le_mul_of_pos_right _ (by positivity)
            calc 0 + 2 ^ σ * (S 0 j.succ).den + 2 ^ σ ≤ 2 ^ σ * 2 ^ σ + 2 ^ σ * 2 ^ σ := by
                  omega
              _ = 2 ^ (σ + σ + 1) := by rw [pow_add, pow_add, pow_one]; ring
              _ ≤ 2 ^ ((n + 1 + σ + 2) ^ 3) := Nat.pow_le_pow_right two_pos (by omega)
          · simp only [zeroWit, Fin.cons_succ]
            split_ifs
            · exact ldlWit_grid_one h1B
            · exact OnGrid.zero.mono (Nat.zero_le _)
      | none =>
        -- zero pivot, zero row: skip
        rw [hf] at h
        cases hr : ldlQ n (S.submatrix Fin.succ Fin.succ) with
        | psd L D => rw [hr] at h; cases h
        | neg x' =>
          rw [hr] at h
          cases h
          obtain ⟨D, hD0, hDle, hx'⟩ := ldlWit_grid_aux n σ _ x' (hZ hz) hr
          refine ⟨D, hD0, hDle.trans hmono2, fun i => ?_⟩
          refine Fin.cases ?_ (fun i => ?_) i
          · simp only [Fin.cons_zero]; exact OnGrid.zero.mono (Nat.zero_le _)
          · simp only [Fin.cons_succ]; exact (hx' i).mono hmono2
    · -- positive pivot: lift
      have hp : 0 < S 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
      rw [ldlQ, if_neg hneg, if_neg hz] at h
      cases hr : ldlQ n (schur S) with
      | psd L D => rw [hr] at h; cases h
      | neg x' =>
        rw [hr] at h
        cases h
        obtain ⟨D', hD'0, hD'le, hx'⟩ := ldlWit_grid_aux n σ (schur S) x' (hP hp) hr
        have hDr0 : 0 < ∏ l : Fin n, (S 0 l.succ).den :=
          Finset.prod_pos (fun l _ => (S 0 l.succ).den_pos)
        have hDrle : ∏ l : Fin n, (S 0 l.succ).den ≤ 2 ^ (σ * n) := by
          calc ∏ l : Fin n, (S 0 l.succ).den
              ≤ (2 ^ σ) ^ (Finset.univ : Finset (Fin n)).card :=
                Finset.prod_le_pow_card _ _ _ (fun l _ => (ldlWit_grid_den_lt (hE 0 l.succ)).le)
            _ = 2 ^ (σ * n) := by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]
        have hpn0 : 0 < (S 0 0).num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hp.ne')
        have hpnle : (S 0 0).num.natAbs < 2 ^ σ := natAbs_num_lt_two_pow (hE 0 0)
        have hpdle : (S 0 0).den < 2 ^ σ := ldlWit_grid_den_lt (hE 0 0)
        have hterm : ∀ l : Fin n, OnGrid ((∏ l : Fin n, (S 0 l.succ).den) * D')
            (2 ^ σ * 2 ^ ((n + σ + 2) ^ 3)) (S 0 l.succ * x' l) := fun l =>
          ((ldlWit_grid_entry (hE 0 l.succ)).of_dvd
            (Finset.dvd_prod_of_mem (fun l : Fin n => (S 0 l.succ).den) (Finset.mem_univ l))).mul
            (hx' l)
        have hsum : OnGrid ((∏ l : Fin n, (S 0 l.succ).den) * D')
            (n * (2 ^ σ * 2 ^ ((n + σ + 2) ^ 3))) (∑ l, S 0 l.succ * x' l) := by
          rw [Fin.sum_univ_def]
          have := OnGrid.list_sum (l := (List.finRange n).map (fun l => S 0 l.succ * x' l))
            (D := (∏ l : Fin n, (S 0 l.succ).den) * D') (B := 2 ^ σ * 2 ^ ((n + σ + 2) ^ 3))
            (by
              intro y hy
              obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
              exact hterm l)
          simpa using this
        have hx0 : OnGrid ((∏ l : Fin n, (S 0 l.succ).den) * D' * (S 0 0).num.natAbs)
            ((n * (2 ^ σ * 2 ^ ((n + σ + 2) ^ 3))) * (S 0 0).den)
            ((0 - ∑ l, S 0 l.succ * x' l) / S 0 0) := by
          rw [div_eq_mul_inv]
          have := (OnGrid.zero.sub hsum).mul (ldlWit_grid_inv hp.ne')
          rwa [zero_add] at this
        have a1 := ldlWit_grid_arith1 n σ
        have a2 := ldlWit_grid_arith2 n σ
        refine ⟨(∏ l : Fin n, (S 0 l.succ).den) * D' * (S 0 0).num.natAbs, by positivity, ?_,
          fun i => ?_⟩
        · calc (∏ l : Fin n, (S 0 l.succ).den) * D' * (S 0 0).num.natAbs
              ≤ 2 ^ (σ * n) * 2 ^ ((n + σ + 2) ^ 3) * 2 ^ σ :=
                Nat.mul_le_mul (Nat.mul_le_mul hDrle hD'le) hpnle.le
            _ = 2 ^ (σ * n + (n + σ + 2) ^ 3 + σ) := by rw [pow_add, pow_add]
            _ ≤ 2 ^ ((n + 1 + σ + 2) ^ 3) := Nat.pow_le_pow_right two_pos a1
        · refine Fin.cases ?_ (fun i => ?_) i
          · simp only [Fin.cons_zero]
            refine hx0.mono ?_
            calc n * (2 ^ σ * 2 ^ ((n + σ + 2) ^ 3)) * (S 0 0).den
                ≤ 2 ^ n * (2 ^ σ * 2 ^ ((n + σ + 2) ^ 3)) * 2 ^ σ :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le) hpdle.le
              _ = 2 ^ (n + σ + (n + σ + 2) ^ 3 + σ) := by rw [pow_add, pow_add, pow_add]; ring
              _ ≤ 2 ^ ((n + 1 + σ + 2) ^ 3) := Nat.pow_le_pow_right two_pos a2
          · simp only [Fin.cons_succ]
            exact ((hx' i).of_dvd ⟨(∏ l : Fin n, (S 0 l.succ).den) * (S 0 0).num.natAbs,
              by ring⟩).mono hmono2

/-- **[PROVED] (v1, sub-node WIT of `ldlInv_bits`) The witness on one grid** (source: "**Main new
risk:** the Bareiss bit bounds of the elimination witness", COMPUTABLE-SIMPLIFIED §3 Step 2): if
every level entry has `sizeQ ≤ σ`, all entries of the negative direction returned by `ldlQ` lie on
one grid `1/D`, with `D` and the magnitudes at most `2^{(n+σ+2)^C}`.  Proof: `C = 3`,
`ldlWit_grid_aux`. -/
theorem ldlWit_grid :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ), LDLLev σ n S →
      ldlQ n S = .neg x →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((n + σ + 2) ^ C) ∧
        ∀ i, CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((n + σ + 2) ^ C)) (x i) :=
  ⟨3, ldlWit_grid_aux⟩

/-- Alias of `N.ldlWit_grid` under the name requested by the round-1 task text (same type,
verbatim frozen statement). -/
theorem ldlWit_grid_proof :
    ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ), LDLLev σ n S →
      ldlQ n S = .neg x →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((n + σ + 2) ^ C) ∧
        ∀ i, CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((n + σ + 2) ^ C)) (x i) :=
  ldlWit_grid

end CritFPTAS.KLA.N
