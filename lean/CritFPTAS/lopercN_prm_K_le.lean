import CritFPTAS.LOPercLemmas

/-!
# loperc node S1K `prm_K_le` (the relaxation budget `K` is polynomial as a number)

Frozen statement: `LOPercNodes.lean:389` (`CritFPTAS.LOPerc.prm_K_le`, v1 sub-node of M2d; skeleton
sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`); design report
`formalization/reports/LOPERC-design.md` §4, §12.2, §13.  `may_assume`: none.

Source: learner.md §5.3 *Cost*: "each with `⌈4R²/ρ²⌉ = poly(c, t, r, m, 1/η₀)` iterations".

## Proof

Write `n = ⌈η₀⁻¹⌉₊` (so `η = 1/n`, `n ≥ 1` for `η₀ > 0`), `c = c(o) ≥ 1` (`one_le_cO`),
`T = t + 1`, `M = m + 1`, `Rr = r + 1`, `θ = 1 + 1/T ∈ [0, 2]`.  In `mkPrm`,
`ρ = λε/(2(1+θ²))` with `λ = η²/(64·18c⁴)`, `ε = σ²`, `σ = η/(24cTRr)`, so

  `1/ρ = 2(1+θ²)·64·18·c⁴·(24cTRr)²·n⁴`  and  `4R²/ρ² = 4R²·(1/ρ)²`  (`pkl_rat_eq`, `field_simp`),

with `R = 20·T·M·Rr·c²`.  Since `2(1+θ²) ≤ 10` (`pkl_rat_le`, `gcongr`), `4R²/ρ²` is at most the
cast of the natural number `4·(20TMRrc²)²·(10·64·18·c⁴(24cTRr)²n⁴)² = K₀·c¹⁶T⁶M²Rr⁶n⁸` with
`K₀ = 70448201072640000 < 2⁵⁷`.  For `X = c + m + r + t + n + 2 ≥ 2` every base is `≤ X`, so this is
`≤ 2⁵⁷·X³⁸ ≤ X⁹⁵ ≤ X¹⁰⁰` (`pkl_nat_bound`).  Then `K = ⌈4R²/ρ²⌉₊ ≤ X¹⁰⁰` by `Nat.ceil_le`
(`pkl_mkPrm_K_le`, a statement about `mkPrm` for all `cn ≥ 1`, `m`, `r`, `N`, `t`, `η₀` with
`⌈η₀⁻¹⌉₊ ≥ 1`).  Finally `m = |o.ent| ≤ size o`, `r ≤ size o` (`unfold ObjRepT.size; omega`), so
`X ≤ size o + t + c(o) + ⌈η₀⁻¹⌉₊ + 2`; the constant is `C = 100`.

Reused: `CritFPTAS.LOPerc.one_le_cO` (`LOPercLemmas`); Mathlib `Nat.ceil_le`, `Nat.ceil_pos`,
`inv_pos`, `Nat.cast_le`, `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`, `Nat.mul_le_mul`,
`pow_add`, `div_le_one`, tactics `field_simp`, `gcongr`, `positivity`, `push_cast`, `ring`, `omega`.
The `size` facts `LOT.r_le_size`, `LOT.length_le_size` (`LinOracleT.lean`) are outside the
`LOPercLemmas` import closure; replaced by `unfold ObjRepT.size; omega` (as in node S0).

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open CritFPTAS.LOPerc

/-! ## Arithmetic of the bound -/

/-- The numeric constant `4·20²·(10·64·18)²·24⁴` is below `2⁵⁷ ≤ X⁵⁷`. -/
theorem pkl_const_le (X : ℕ) (hX2 : 2 ≤ X) : 70448201072640000 ≤ X ^ 57 := by
  have h : (70448201072640000 : ℕ) ≤ 2 ^ 57 := by norm_num
  exact h.trans (Nat.pow_le_pow_left hX2 57)

/-- **The natural-number bound**: `4(20TMRc²)²(10·64·18·c⁴(24cTR)²n⁴)² ≤ X¹⁰⁰` when every base is
`≤ X` and `X ≥ 2`. -/
theorem pkl_nat_bound (cn m r t n X : ℕ) (hX2 : 2 ≤ X) (h1 : cn ≤ X) (h2 : t + 1 ≤ X)
    (h3 : m + 1 ≤ X) (h4 : r + 1 ≤ X) (h5 : n ≤ X) :
    4 * (20 * (t + 1) * (m + 1) * (r + 1) * (cn * cn)) ^ 2 *
        (10 * 64 * 18 * cn ^ 4 * (24 * cn * (t + 1) * (r + 1)) ^ 2 * n ^ 4) ^ 2 ≤ X ^ 100 := by
  have hX1 : 1 ≤ X := by omega
  have e1 : 4 * (20 * (t + 1) * (m + 1) * (r + 1) * (cn * cn)) ^ 2 *
        (10 * 64 * 18 * cn ^ 4 * (24 * cn * (t + 1) * (r + 1)) ^ 2 * n ^ 4) ^ 2
      = 70448201072640000 * (cn ^ 16 * (t + 1) ^ 6 * (m + 1) ^ 2 * (r + 1) ^ 6 * n ^ 8) := by
    ring
  have e2 : cn ^ 16 * (t + 1) ^ 6 * (m + 1) ^ 2 * (r + 1) ^ 6 * n ^ 8 ≤
      X ^ 16 * X ^ 6 * X ^ 2 * X ^ 6 * X ^ 8 := by gcongr
  have e3 : X ^ 16 * X ^ 6 * X ^ 2 * X ^ 6 * X ^ 8 = X ^ 38 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have e4 := pkl_const_le X hX2
  rw [e1]
  calc 70448201072640000 * (cn ^ 16 * (t + 1) ^ 6 * (m + 1) ^ 2 * (r + 1) ^ 6 * n ^ 8)
      ≤ X ^ 57 * X ^ 38 := Nat.mul_le_mul e4 (e2.trans e3.le)
    _ = X ^ 95 := by rw [← pow_add]
    _ ≤ X ^ 100 := Nat.pow_le_pow_right hX1 (by norm_num)

/-- **The exact value of `4R²/ρ²`** in the unfolded form of `mkPrm` (with `η = 1/n`, `T = t+1`,
`M = m+1`, `Rr = r+1`): `4R²·(2(1+θ²)·64·18·c⁴·(24cTRr)²·n⁴)²`. -/
theorem pkl_rat_eq (c n T Rr Mm θ : ℚ) (hc : 0 < c) (hn : 0 < n) (hT : 0 < T) (hR : 0 < Rr)
    (hθ : 0 ≤ θ) :
    4 * (20 * T * Mm * Rr * (c * c) * (20 * T * Mm * Rr * (c * c))) /
      (1 / n * (1 / n) / (64 * (18 * (c * c * (c * c)))) *
        (1 / n / (24 * c * T * Rr) * (1 / n / (24 * c * T * Rr))) / (2 * (1 + θ * θ)) *
       (1 / n * (1 / n) / (64 * (18 * (c * c * (c * c)))) *
        (1 / n / (24 * c * T * Rr) * (1 / n / (24 * c * T * Rr))) / (2 * (1 + θ * θ)))) =
      4 * (20 * T * Mm * Rr * (c * c)) ^ 2 *
        (2 * (1 + θ * θ) * 64 * 18 * c ^ 4 * (24 * c * T * Rr) ^ 2 * n ^ 4) ^ 2 := by
  have hD : (0:ℚ) < 2 * (1 + θ * θ) := by positivity
  field_simp

/-- **`2(1+θ²) ≤ 10`** for `0 ≤ θ ≤ 2`, inside the bound. -/
theorem pkl_rat_le (c n T Rr Mm θ : ℚ) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) :
    4 * (20 * T * Mm * Rr * (c * c)) ^ 2 *
        (2 * (1 + θ * θ) * 64 * 18 * c ^ 4 * (24 * c * T * Rr) ^ 2 * n ^ 4) ^ 2 ≤
      4 * (20 * T * Mm * Rr * (c * c)) ^ 2 *
        (10 * 64 * 18 * c ^ 4 * (24 * c * T * Rr) ^ 2 * n ^ 4) ^ 2 := by
  have h10 : 2 * (1 + θ * θ) ≤ 10 := by nlinarith
  have h0 : 0 ≤ 2 * (1 + θ * θ) := by positivity
  gcongr

/-! ## The budget of `mkPrm` -/

/-- **`K` of `mkPrm` is polynomial**: for `cn ≥ 1` and `⌈η₀⁻¹⌉₊ ≥ 1`,
`K = ⌈4R²/ρ²⌉₊ ≤ (cn + m + r + t + ⌈η₀⁻¹⌉₊ + 2)¹⁰⁰`. -/
theorem pkl_mkPrm_K_le (cn m r N t : ℕ) (η₀ : ℚ) (hc : 1 ≤ cn) (hn : 1 ≤ ⌈η₀⁻¹⌉₊) :
    (mkPrm cn m r N t η₀).K ≤ (cn + m + r + t + ⌈η₀⁻¹⌉₊ + 2) ^ 100 := by
  unfold mkPrm
  dsimp only
  generalize ⌈η₀⁻¹⌉₊ = n at hn ⊢
  refine Nat.ceil_le.2 ?_
  have hcq : (0:ℚ) < cn := by exact_mod_cast hc
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have ht : (0:ℚ) < (t:ℚ) + 1 := by positivity
  have hr : (0:ℚ) < (r:ℚ) + 1 := by positivity
  have hθ0 : (0:ℚ) ≤ 1 + 1 / ((t:ℚ) + 1) := by positivity
  have hθ2 : 1 + 1 / ((t:ℚ) + 1) ≤ 2 := by
    have : 1 / ((t:ℚ) + 1) ≤ 1 := by
      rw [div_le_one ht]; have : (0:ℚ) ≤ t := Nat.cast_nonneg t; linarith
    linarith
  rw [pkl_rat_eq (cn:ℚ) (n:ℚ) ((t:ℚ) + 1) ((r:ℚ) + 1) ((m:ℚ) + 1) (1 + 1 / ((t:ℚ) + 1))
    hcq hnq ht hr hθ0]
  refine (pkl_rat_le (cn:ℚ) (n:ℚ) ((t:ℚ) + 1) ((r:ℚ) + 1) ((m:ℚ) + 1) (1 + 1 / ((t:ℚ) + 1))
    hθ0 hθ2).trans ?_
  have hnat := pkl_nat_bound cn m r t n (cn + m + r + t + n + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hcast : ((4 * (20 * (t + 1) * (m + 1) * (r + 1) * (cn * cn)) ^ 2 *
        (10 * 64 * 18 * cn ^ 4 * (24 * cn * (t + 1) * (r + 1)) ^ 2 * n ^ 4) ^ 2 : ℕ) : ℚ) =
      4 * (20 * ((t:ℚ) + 1) * ((m:ℚ) + 1) * ((r:ℚ) + 1) * ((cn:ℚ) * cn)) ^ 2 *
        (10 * 64 * 18 * (cn:ℚ) ^ 4 * (24 * cn * ((t:ℚ) + 1) * ((r:ℚ) + 1)) ^ 2 * (n:ℚ) ^ 4) ^ 2 := by
    push_cast
    ring
  rw [← hcast]
  exact Nat.cast_le.2 hnat

/-! ## The node -/

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] S1K. The relaxation budget is polynomial** (frozen statement
`CritFPTAS.LOPerc.prm_K_le`, `LOPercNodes.lean:389`, verbatim; learner.md §5.3 *Cost*: "each with
`⌈4R²/ρ²⌉ = poly(c, t, r, m, 1/η₀)` iterations"): with `η = 1/⌈η₀⁻¹⌉₊`,
`K ≤ (size o + t + c(o) + ⌈η₀⁻¹⌉₊ + 2)^C` as a number, with `C = 100`. -/
theorem prm_K_le_proof :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (prmOf o t η₀).K ≤ (o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  refine ⟨100, fun V _ o t η₀ hη => ?_⟩
  have hn : 1 ≤ ⌈η₀⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hη)
  have hK := pkl_mkPrm_K_le (cO o) o.ent.length o.r (nH o) t η₀ (one_le_cO o) hn
  have hsz : o.r + o.ent.length ≤ o.size := by
    unfold ObjRepT.size
    omega
  unfold prmOf
  refine hK.trans (Nat.pow_le_pow_left ?_ 100)
  omega

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem prm_K_le :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (prmOf o t η₀).K ≤ (o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2) ^ C :=
  prm_K_le_proof

end Node

end CritFPTAS.LOPerc.N
