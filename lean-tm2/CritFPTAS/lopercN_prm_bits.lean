import CritFPTAS.LOPercLemmas

/-!
# loperc node S1 `prm_bits` (parameter sizes)

Frozen statement: `LOPercNodes.lean:330` (`CritFPTAS.LOPerc.prm_bits`, node S1; skeleton v1 sha256
`d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal to the frozen copy in
`frozen/loperc/`); design report `formalization/reports/LOPERC-design.md`
§4, §12, §13.  `may_assume`: none.

Source: COMPUTABLE-SIMPLIFIED §1.2, "`log c(o) ≤ size o`, so the size clause holds": every rational
parameter of `prmOf o t η₀` has bit size, and `Ng`, `K`, `Hb` have bit length, polynomial in
`size o + t + ⌈1/η₀⌉`.

## Proof

* **Size combinators** (`prmb_mul`, `prmb_div`, `prmb_add`, `prmb_ceil`): the old-project bounds
  `sizeQ (a·b) ≤ sizeQ a + sizeQ b`, `sizeQ (a/b) ≤ sizeQ a + sizeQ b`,
  `sizeQ (a+b) ≤ 2(sizeQ a + sizeQ b) + 1`, `size ⌈x⌉₊ ≤ sizeQ x + 1`, phrased monotonically so
  that the bound of a fixed rational expression is built by unification.
* **`mkPrm` is linear in its input sizes** (`prmb_mkPrm`): every field of `mkPrm cn m r N t η₀` is a
  fixed rational expression in `η = 1/⌈η₀⁻¹⌉₊`, `c = cn`, `t`, `r`, `m`, `N` and the numerals
  `1, 2, 4, 9, 16, 18, 20, 24, 64, 512`; so each size is a fixed linear form in
  `Y = sizeQ η + sizeQ cn + sizeQ t + sizeQ r + sizeQ m + sizeQ N`, here `≤ 1000·Y` (`omega`).
* **The endpoint scale** (`prmb_cO`): `cO o = ⌈maxQ 1 (maxQ (sqrtHi ‖f‖² 1) (sqrtHi ‖e‖² 1))⌉₊`;
  `‖f‖² = Σ_p f_p f_p` is a sum of `r ≤ size o` rationals of size `≤ 2 size o`, so its size is
  `≤ sumSz (size o) (2 size o)` (old `sizeQ_list_sum_le`, clearing denominators);
  `sizeQ (sqrtHi x 1) ≤ 2 sizeQ x + 51` (old `sizeQ_lowerSqrt_le`); `maxQ` keeps one argument.
  Hence `size (cO o) ≤ 16 (size o)² + O(size o)` (this is "`log c(o) ≤ poly(size o)`").
* **Assembly**: with `X = size o + t + ⌈η₀⁻¹⌉₊ + 2 ≥ 2`, `sizeQ η ≤ ⌈η₀⁻¹⌉₊ + 3`, `sizeQ t ≤ t + 1`,
  `r, m ≤ size o`, `size (m·r) ≤ size m + size r`, so `Y ≤ 70 X²` and
  `1000·Y ≤ 70000 X² ≤ 2^17 X² ≤ X^19 ≤ X^20`.  `C = 20`.

Reused (exact names): `CriticalCounting.Ising.Cost.{sizeQ_mul_le, sizeQ_div_le, sizeQ_add_le,
sizeQ_natCast, sizeQ_one, sizeQ_pos, size_ceil_le, size_le_self, size_mul_le, size_add_le,
size_one}`, `CriticalCounting.Walks.Cost.{sizeQ_list_sum_le, sumSz, sizeQ_lowerSqrt_le}`,
`CritFPTAS.LOT.{sizeQ_f_le, sizeQ_e_le}` (root `LinOracleTBasic`); Mathlib `List.sum_ofFn`,
`List.mem_ofFn`, `Nat.pow_le_pow_left`, `Nat.mul_le_mul`.

No hypothesis beyond the frozen statement; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open CritFPTAS.KLA
open CriticalCounting.Ising.Cost

/-! ## 1. Size combinators -/

theorem prmb_mul {a b : ℚ} {A B : ℕ} (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B) :
    sizeQ (a * b) ≤ A + B :=
  (sizeQ_mul_le a b).trans (Nat.add_le_add ha hb)

theorem prmb_div {a b : ℚ} {A B : ℕ} (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B) :
    sizeQ (a / b) ≤ A + B :=
  (sizeQ_div_le a b).trans (Nat.add_le_add ha hb)

theorem prmb_add {a b : ℚ} {A B : ℕ} (ha : sizeQ a ≤ A) (hb : sizeQ b ≤ B) :
    sizeQ (a + b) ≤ 2 * (A + B) + 1 :=
  (sizeQ_add_le a b).trans (by omega)

theorem prmb_ceil {x : ℚ} {A : ℕ} (h : sizeQ x ≤ A) : Nat.size ⌈x⌉₊ ≤ A + 1 :=
  (size_ceil_le x).trans (by omega)

theorem prmb_maxQ (a b : ℚ) : sizeQ (maxQ a b) ≤ sizeQ a + sizeQ b := by
  unfold maxQ; split_ifs <;> omega

theorem prmb_sqrtHi (x : ℚ) : sizeQ (sqrtHi x 1) ≤ 2 * sizeQ x + 51 := by
  have h1 := sizeQ_add_le (CriticalCounting.Walks.HardCore.Arith.lowerSqrt x 1) 1
  have h2 := CriticalCounting.Walks.Cost.sizeQ_lowerSqrt_le x 1
  simp only [sizeQ_one] at h1 h2
  unfold sqrtHi
  omega

/-- A sum of `r ≤ S` squares of rationals of size `≤ S`. -/
theorem prmb_sumsq {r S : ℕ} (g : Fin r → ℚ) (hr : r ≤ S) (hg : ∀ p, sizeQ (g p) ≤ S) :
    sizeQ (∑ p, g p * g p) ≤ CriticalCounting.Walks.Cost.sumSz S (2 * S) := by
  rw [← List.sum_ofFn]
  refine CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (fun x hx => ?_) (by simpa using hr)
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx
  have := sizeQ_mul_le (g p) (g p)
  have := hg p
  omega

/-! ## 2. The parameters are linear in the input sizes -/

/-- **Every field of `mkPrm` has size `≤ 1000·Y`**, `Y` the sum of the sizes of `η`, `c`, `t`, `r`,
`m`, `N`. -/
theorem prmb_mkPrm (cn m r N t : ℕ) (η₀ : ℚ) (P : LPrm) (hP : P = mkPrm cn m r N t η₀) (Y : ℕ)
    (hY : sizeQ P.η + sizeQ (cn : ℚ) + sizeQ (t : ℚ) + sizeQ (r : ℚ) + sizeQ (m : ℚ) +
      sizeQ (N : ℚ) ≤ Y) :
    (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
        sizeQ q ≤ 1000 * Y) ∧
      Nat.size P.Ng ≤ 1000 * Y ∧ Nat.size P.K ≤ 1000 * Y ∧ Nat.size P.Hb ≤ 1000 * Y := by
  subst hP
  -- the numerals
  have s1 : sizeQ (1 : ℚ) ≤ 2 := by decide
  have s2 : sizeQ (2 : ℚ) ≤ 3 := by decide
  have s4 : sizeQ (4 : ℚ) ≤ 4 := by decide
  have s9 : sizeQ (9 : ℚ) ≤ 5 := by decide
  have s16 : sizeQ (16 : ℚ) ≤ 6 := by decide
  have s18 : sizeQ (18 : ℚ) ≤ 6 := by decide
  have s20 : sizeQ (20 : ℚ) ≤ 6 := by decide
  have s24 : sizeQ (24 : ℚ) ≤ 6 := by decide
  have s64 : sizeQ (64 : ℚ) ≤ 8 := by decide
  have s512 : sizeQ (512 : ℚ) ≤ 11 := by decide
  -- the inputs (atoms)
  have hE : sizeQ (mkPrm cn m r N t η₀).η ≤ sizeQ (mkPrm cn m r N t η₀).η := le_rfl
  have hC : sizeQ (mkPrm cn m r N t η₀).c ≤ sizeQ (cn : ℚ) := le_rfl
  have hT : sizeQ (t : ℚ) ≤ sizeQ (t : ℚ) := le_rfl
  have hr : sizeQ (r : ℚ) ≤ sizeQ (r : ℚ) := le_rfl
  have hm : sizeQ (m : ℚ) ≤ sizeQ (m : ℚ) := le_rfl
  have hN : sizeQ (N : ℚ) ≤ sizeQ (N : ℚ) := le_rfl
  have p1 := sizeQ_pos (mkPrm cn m r N t η₀).η
  have p2 := sizeQ_pos (cn : ℚ)
  have p3 := sizeQ_pos (t : ℚ)
  have p4 := sizeQ_pos (r : ℚ)
  have p5 := sizeQ_pos (m : ℚ)
  have p6 := sizeQ_pos (N : ℚ)
  -- the fields, in the order of `mkPrm`
  have hθ : sizeQ (mkPrm cn m r N t η₀).θ ≤ _ :=
    prmb_add s1 (prmb_div s1 (prmb_add hT s1))
  have hσ : sizeQ (mkPrm cn m r N t η₀).σ ≤ _ :=
    prmb_div hE (prmb_mul (prmb_mul (prmb_mul s24 hC) (prmb_add hT s1)) (prmb_add hr s1))
  have hε : sizeQ (mkPrm cn m r N t η₀).ε ≤ _ := prmb_mul hσ hσ
  have hB : sizeQ (mkPrm cn m r N t η₀).B ≤ _ :=
    prmb_mul s18 (prmb_mul (prmb_mul hC hC) (prmb_mul hC hC))
  have hlam : sizeQ (mkPrm cn m r N t η₀).lam ≤ _ :=
    prmb_div (prmb_mul hE hE) (prmb_mul s64 hB)
  have hρ : sizeQ (mkPrm cn m r N t η₀).ρ ≤ _ :=
    prmb_div (prmb_mul hlam hε) (prmb_mul s2 (prmb_add s1 (prmb_mul hθ hθ)))
  have hR : sizeQ (mkPrm cn m r N t η₀).R ≤ _ :=
    prmb_mul (prmb_mul (prmb_mul (prmb_mul s20 (prmb_add hT s1)) (prmb_add hm s1))
      (prmb_add hr s1)) (prmb_mul hC hC)
  have hζ : sizeQ (mkPrm cn m r N t η₀).ζ ≤ _ :=
    prmb_div (prmb_mul hρ hρ) (prmb_mul s16 hR)
  have hNg : Nat.size (mkPrm cn m r N t η₀).Ng ≤ _ :=
    prmb_ceil (prmb_div (prmb_add (prmb_mul (prmb_mul hT hN) hN) s1) hζ)
  have hK : Nat.size (mkPrm cn m r N t η₀).K ≤ _ :=
    prmb_ceil (prmb_div (prmb_mul s4 (prmb_mul hR hR)) (prmb_mul hρ hρ))
  have hδb : sizeQ (mkPrm cn m r N t η₀).δb ≤ _ := prmb_div (prmb_mul hE hE) s64
  have hHb0 : Nat.size ⌈(mkPrm cn m r N t η₀).B / (mkPrm cn m r N t η₀).δb⌉₊ ≤ _ :=
    prmb_ceil (prmb_div hB hδb)
  have hHb : Nat.size (mkPrm cn m r N t η₀).Hb ≤
      Nat.size ⌈(mkPrm cn m r N t η₀).B / (mkPrm cn m r N t η₀).δb⌉₊ + 1 + 1 := by
    have h := size_add_le ⌈(mkPrm cn m r N t η₀).B / (mkPrm cn m r N t η₀).δb⌉₊ 1
    rw [size_one] at h
    exact h
  have hτ : sizeQ (mkPrm cn m r N t η₀).τ ≤ _ :=
    prmb_div (prmb_mul (prmb_div (prmb_mul hlam hε) s2) (prmb_mul hE hE))
      (prmb_mul (prmb_mul s512 hB) (prmb_add (prmb_mul s9 (prmb_add (prmb_mul hC hC) s1)) s1))
  have hτa : sizeQ (mkPrm cn m r N t η₀).τa ≤ _ := prmb_div hE s16
  refine ⟨fun q hq => ?_, by omega, by omega, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-! ## 3. The endpoint scale -/

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **`log c(o)` is polynomial in `size o`**: `size (cO o) ≤ 4·sumSz S (2S) + 106`, `S = size o`. -/
theorem prmb_cO (o : ObjRepT V d) :
    Nat.size (cO o) ≤ 4 * CriticalCounting.Walks.Cost.sumSz o.size (2 * o.size) + 106 := by
  have hr : o.r ≤ o.size := by unfold ObjRepT.size; omega
  have hf := prmb_sumsq o.f hr (CritFPTAS.LOT.sizeQ_f_le o)
  have he := prmb_sumsq o.e hr (CritFPTAS.LOT.sizeQ_e_le o)
  have h1 := prmb_sqrtHi (∑ p, o.f p * o.f p)
  have h2 := prmb_sqrtHi (∑ p, o.e p * o.e p)
  have h3 := prmb_maxQ (sqrtHi (∑ p, o.f p * o.f p) 1) (sqrtHi (∑ p, o.e p * o.e p) 1)
  have h4 := prmb_maxQ 1 (maxQ (sqrtHi (∑ p, o.f p * o.f p) 1) (sqrtHi (∑ p, o.e p * o.e p) 1))
  have h5 := size_ceil_le
    (maxQ 1 (maxQ (sqrtHi (∑ p, o.f p * o.f p) 1) (sqrtHi (∑ p, o.e p * o.e p) 1)))
  simp only [sizeQ_one] at h4
  unfold cO
  omega

/-- **The input size is quadratic**: `Y ≤ 70 X²` with `X = size o + t + ⌈η₀⁻¹⌉₊ + 2`. -/
theorem prmb_Y (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) (X : ℕ)
    (hX : o.size + t + ⌈η₀⁻¹⌉₊ + 2 = X) :
    sizeQ (prmOf o t η₀).η + sizeQ ((cO o : ℕ) : ℚ) + sizeQ ((t : ℕ) : ℚ) +
      sizeQ ((o.r : ℕ) : ℚ) + sizeQ ((o.ent.length : ℕ) : ℚ) + sizeQ ((nH o : ℕ) : ℚ) ≤
      70 * (X * X) := by
  have hEη : sizeQ (prmOf o t η₀).η ≤ ⌈η₀⁻¹⌉₊ + 3 := by
    show sizeQ (1 / ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ)) ≤ _
    have h1 := sizeQ_div_le 1 ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ)
    rw [sizeQ_one, sizeQ_natCast] at h1
    have h2 := size_le_self ⌈η₀⁻¹⌉₊
    omega
  have hr : o.r ≤ o.size := by unfold ObjRepT.size; omega
  have hm : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega
  have hc := prmb_cO o
  have hcq : sizeQ ((cO o : ℕ) : ℚ) = Nat.size (cO o) + 1 := sizeQ_natCast _
  have htq : sizeQ ((t : ℕ) : ℚ) ≤ t + 1 := by
    rw [sizeQ_natCast]; have := size_le_self t; omega
  have hrq : sizeQ ((o.r : ℕ) : ℚ) ≤ o.size + 1 := by
    rw [sizeQ_natCast]; have := size_le_self o.r; omega
  have hmq : sizeQ ((o.ent.length : ℕ) : ℚ) ≤ o.size + 1 := by
    rw [sizeQ_natCast]; have := size_le_self o.ent.length; omega
  have hNq : sizeQ ((nH o : ℕ) : ℚ) ≤ 2 * o.size + 1 := by
    rw [sizeQ_natCast]
    have h1 := size_mul_le o.ent.length o.r
    have h2 := size_le_self o.ent.length
    have h3 := size_le_self o.r
    show Nat.size (o.ent.length * o.r) + 1 ≤ _
    omega
  have hX2 : 2 ≤ X := by omega
  have hSX : o.size * o.size ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have hXX : 2 * X ≤ X * X := Nat.mul_le_mul_right _ hX2
  have hsz : Nat.size o.size ≤ o.size := size_le_self o.size
  have hsum : CriticalCounting.Walks.Cost.sumSz o.size (2 * o.size) ≤
      4 * (X * X) + 3 * o.size + 4 := by
    unfold CriticalCounting.Walks.Cost.sumSz
    have : o.size * (2 * o.size) = 2 * (o.size * o.size) := by ring
    omega
  omega

/-- `1000 · 70 X² ≤ X^20` for `X ≥ 2`. -/
theorem prmb_pow (X : ℕ) (hX2 : 2 ≤ X) : 1000 * (70 * (X * X)) ≤ X ^ 20 := by
  have h17 : 2 ^ 17 ≤ X ^ 17 := Nat.pow_le_pow_left hX2 17
  have e : X ^ 20 = X ^ 17 * (X * X) * X := by ring
  have hX1 : X ^ 17 * (X * X) ≤ X ^ 17 * (X * X) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 ^ 17 * (X * X) ≤ X ^ 17 * (X * X) := Nat.mul_le_mul_right _ h17
  have h3 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [e]
  rw [h3] at h2
  omega

end Obj

/-! ## 4. The node -/

section Nodes

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] S1. Parameter sizes** (COMPUTABLE-SIMPLIFIED §1.2: "`log c(o) ≤ size o`, so the size
clause holds"): every rational parameter has bit size, and `Ng`, `K`, `Hb` have bit length,
polynomial in `size o + t + ⌈1/η₀⌉`. -/
theorem prm_bits_proof :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (∀ q ∈ [(prmOf o t η₀).η, (prmOf o t η₀).c, (prmOf o t η₀).θ, (prmOf o t η₀).σ,
          (prmOf o t η₀).ε, (prmOf o t η₀).B, (prmOf o t η₀).lam, (prmOf o t η₀).ρ,
          (prmOf o t η₀).R, (prmOf o t η₀).ζ, (prmOf o t η₀).δb, (prmOf o t η₀).τ,
          (prmOf o t η₀).τa], sizeQ q ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C) ∧
        Nat.size (prmOf o t η₀).Ng ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
        Nat.size (prmOf o t η₀).K ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
        Nat.size (prmOf o t η₀).Hb ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  refine ⟨20, fun V _ o t η₀ hη => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, o.size + t + ⌈η₀⁻¹⌉₊ + 2 = X := ⟨_, rfl⟩
  rw [hX]
  obtain ⟨h1, h2, h3, h4⟩ := prmb_mkPrm (cO o) o.ent.length o.r (nH o) t η₀ (prmOf o t η₀) rfl
    (70 * (X * X)) (prmb_Y o t η₀ X hX)
  have hpow := prmb_pow X (by omega)
  exact ⟨fun q hq => (h1 q hq).trans hpow, h2.trans hpow, h3.trans hpow, h4.trans hpow⟩

end Nodes

end CritFPTAS.LOPerc.N
