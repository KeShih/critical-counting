import CritFPTAS.LOPercLemmas

/-!
# loperc node S4 `lmoPerc_size` (the size clause of `LinOracleSpecCCP` for every objective)

Frozen statement: `LOPercNodes.lean:372` (`CritFPTAS.LOPerc.lmoPerc_size`, v1; frozen copy
`frozen/loperc/LOPercNodes.lean`, sha256
`d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`); design report
`formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: S0 `size_merge_le`, S1 `prm_bits`,
S2 `hfPt_bits`, S3 `outRepAt_bits`, taken below as explicit hypotheses `H_<node>` whose types are
verbatim the frozen statements (at the same `d`).  The K-LA interface hypotheses `hK_*` are those of
the frozen statement itself, verbatim.

Source: COMPUTABLE-SIMPLIFIED §1.2: "of size `≤ (size o + t + ⌈1/η⌉ + 2)^C`"; the S4 docstring plan
"S0 (merge), S1 and S2 at the merged objective, S3, then `(single 1 c).size = 3 + c.size` and
composition of the polynomials (`KLA.pow_compose_le` pattern)".

## Proof

Write `X = size o + t + ⌈η₀⁻¹⌉₊ + 2 ≥ 2`, `o' = merge o`, `P = prmOf o' t η₀`,
`Y = size o' + t + ⌈η₀⁻¹⌉₊ + 2`.  By S0, `size o' ≤ (size o + 2)^C₀ ≤ X^C₀`, so
`Y ≤ X^C₀ + X ≤ X^(C₀+2)`.  By S1 and S2 at `o'`, every parameter and every entry of `H_f` has bit size
`≤ s := Y^C₁ + Y^C₂ ≤ X^E₂`.  By S3 with this `s`, the product has size
`≤ (size o' + t + s + 2)^C₃ ≤ (X^E₁ + X^E₂)^C₃ ≤ X^(E₃ C₃)`, and the single-term mixture adds `3`
(`len = 1`, `sizeQ 1 = 2`).  The only arithmetic is `X^a + X^b ≤ X^(a+b+1)` for `X ≥ 2`
(`pow_add_pow_le`, the absorption step of `KLA.pow_compose_le`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-- **[PROVED]** Absorbing a sum of two powers: `X^a + X^b ≤ X^(a+b+1)` for `X ≥ 2`. -/
theorem lmoPercSize_pow_add_pow_le (X a b : ℕ) (hX : 2 ≤ X) : X ^ a + X ^ b ≤ X ^ (a + b + 1) := by
  have h1 : X ^ a ≤ X ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : X ^ b ≤ X ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : X ^ (a + b) * 2 ≤ X ^ (a + b) * X := Nat.mul_le_mul_left _ hX
  rw [pow_succ]
  omega

/-- **[PROVED]** The size of a single-term mixture with coefficient `1` (statement and proof copied
from `CritFPTAS.I5.size_single_one`, `IntegT5Nodes.lean:822`, same proof as `LinOracleT.lean:225`).
Not imported: `IntegT5Nodes` is in the integration layer (it imports `IntegT5Sub`, `IntegT5Real`,
`IntegT4CITR`, `AHHidden`), downstream of the procedures; importing it into LO-PERC would add that
whole layer as a dependency of `lmoPerc`. -/
theorem lmoPercSize_size_single_one {V : Type} [DecidableEq V] {d : ℕ} (c : CPRepT V d) :
    (MixRepT.single 1 c).size = 3 + c.size := by
  show 1 + ∑ _i : Fin 1, (sizeQ (1 : ℚ) + c.size) = 3 + c.size
  simp only [Finset.univ_unique, Finset.sum_singleton, sizeQ_one]
  omega

section

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED from S0–S3] S4. The size clause of `LinOracleSpecCCP` for every objective**
(COMPUTABLE-SIMPLIFIED §1.2: "of size `≤ (size o + t + ⌈1/η⌉ + 2)^C`"; status "admissibility, gauge
and size for all objectives [SKETCH]").  The conclusion and the `hK_*` hypotheses are verbatim the
frozen statement `LOPercNodes.lean:372`; `H_size_merge_le`, `H_prm_bits`, `H_hfPt_bits`,
`H_outRepAt_bits` are verbatim the frozen statements S0–S3 (`LOPercNodes.lean:322, 330, 344, 353`). -/
theorem lmoPerc_size_proof
    (H_size_merge_le : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d),
      (LOT.ObjMerge.merge o).size ≤ (o.size + 2) ^ C)
    (H_prm_bits : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (∀ q ∈ [(prmOf o t η₀).η, (prmOf o t η₀).c, (prmOf o t η₀).θ, (prmOf o t η₀).σ,
          (prmOf o t η₀).ε, (prmOf o t η₀).B, (prmOf o t η₀).lam, (prmOf o t η₀).ρ,
          (prmOf o t η₀).R, (prmOf o t η₀).ζ, (prmOf o t η₀).δb, (prmOf o t η₀).τ,
          (prmOf o t η₀).τa], sizeQ q ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C) ∧
        Nat.size (prmOf o t η₀).Ng ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
        Nat.size (prmOf o t η₀).K ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
        Nat.size (prmOf o t η₀).Hb ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (H_hfPt_bits : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      ∀ j a b, sizeQ (hfPt o t (prmOf o t η₀) j a b) ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (H_outRepAt_bits :
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) →
      (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C) →
      (hK_contrCertOfLDL_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
        (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
        (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C) →
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
        (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
          sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
        (outRepAt o t P Hf).size ≤ (o.size + t + s + 2) ^ C)
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C)
    (hK_contrCertOfLDL_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (lmoPerc V o t η₀).size ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C0, h0⟩ := H_size_merge_le
  obtain ⟨C1, h1⟩ := H_prm_bits
  obtain ⟨C2, h2⟩ := H_hfPt_bits
  obtain ⟨C3, h3⟩ := H_outRepAt_bits hK_ldlQ_bits hK_invQ_bits hK_contrCertOfLDL_bits
  -- `E₁ = C₀ + 2`, `E₂ = E₁C₁ + E₁C₂ + 1`, `E₃ = E₁ + E₂ + 1`, `C = 2 + E₃C₃ + 1`.
  refine ⟨2 + ((C0 + 1 + 1) + ((C0 + 1 + 1) * C1 + (C0 + 1 + 1) * C2 + 1) + 1) * C3 + 1,
    fun V _ _ o t η₀ hη => ?_⟩
  set X := o.size + t + ⌈η₀⁻¹⌉₊ + 2 with hXdef
  have hX : 2 ≤ X := by omega
  set o' := LOT.ObjMerge.merge o with ho'
  set P := prmOf o' t η₀ with hP
  set Y := o'.size + t + ⌈η₀⁻¹⌉₊ + 2 with hYdef
  -- S0: the merged objective
  have hm : o'.size ≤ X ^ C0 := (h0 V o).trans (Nat.pow_le_pow_left (by omega) _)
  have hY : Y ≤ X ^ (C0 + 1 + 1) := by
    have : Y ≤ X ^ C0 + X ^ 1 := by rw [pow_one]; omega
    exact this.trans (lmoPercSize_pow_add_pow_le X C0 1 hX)
  -- S1, S2 at the merged objective: the common bit bound `s`
  set s := Y ^ C1 + Y ^ C2 with hs
  have hsX : s ≤ X ^ ((C0 + 1 + 1) * C1 + (C0 + 1 + 1) * C2 + 1) := by
    have a1 : Y ^ C1 ≤ X ^ ((C0 + 1 + 1) * C1) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hY _
    have a2 : Y ^ C2 ≤ X ^ ((C0 + 1 + 1) * C2) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hY _
    exact (Nat.add_le_add a1 a2).trans (lmoPercSize_pow_add_pow_le X _ _ hX)
  obtain ⟨hq, -, -, -⟩ := h1 V o' t η₀ hη
  have hHf := h2 V o' t η₀ hη
  -- S3 with the bound `s`
  have hout := h3 V o' t P (hfPt o' t P) s
    (fun q hq' => (hq q hq').trans (Nat.le_add_right _ _))
    (fun j a b => (hHf j a b).trans (Nat.le_add_left _ _))
  have hZ : o'.size + t + s + 2 ≤
      X ^ ((C0 + 1 + 1) + ((C0 + 1 + 1) * C1 + (C0 + 1 + 1) * C2 + 1) + 1) := by
    have : o'.size + t + s + 2 ≤
        X ^ (C0 + 1 + 1) + X ^ ((C0 + 1 + 1) * C1 + (C0 + 1 + 1) * C2 + 1) := by omega
    exact this.trans (lmoPercSize_pow_add_pow_le X _ _ hX)
  have hO : (outRepAt o' t P (hfPt o' t P)).size ≤
      X ^ (((C0 + 1 + 1) + ((C0 + 1 + 1) * C1 + (C0 + 1 + 1) * C2 + 1) + 1) * C3) := by
    rw [pow_mul]; exact hout.trans (Nat.pow_le_pow_left hZ _)
  -- the single-term mixture
  have hsz : (lmoPerc V o t η₀).size = 3 + (outRepAt o' t P (hfPt o' t P)).size :=
    lmoPercSize_size_single_one _
  have h3X : 3 ≤ X ^ 2 :=
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ X ^ 2 := Nat.pow_le_pow_left hX 2
  rw [hsz]
  exact (Nat.add_le_add h3X hO).trans (lmoPercSize_pow_add_pow_le X _ _ hX)

end

end CritFPTAS.LOPerc.N
