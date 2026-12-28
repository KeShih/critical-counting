import CritFPTAS.LOPercLemmas

/-!
# loperc node S3 `outRepAt_bits` (bits of the extracted product)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.outRepAt_bits`, v1, line 353, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4, §12–§13.
`may_assume`: S3a `extract_bits` — **used**, as the explicit hypothesis `H_extract_bits` whose type is
the frozen S3a statement verbatim (universally quantified over its two explicit `hK_*` arguments, at
the same `d`).  The three `hK_*` binders of the frozen S3 statement are kept verbatim; `hK_ldlQ_bits`
and `hK_invQ_bits` are only passed on to S3a, `hK_contrCertOfLDL_bits` bounds the certificates.

Source: learner.md Lemma 9, "Everything is rational: LDLᵀ, `Ĝ^{-1}` by T1, and only the brackets of
T4"; review: "there is no bit compounding across layers, since each `Ẑ_j` is built from `F_{j−1}`
and `V_{j−1}` only"; Lemma 10 "[SKETCH bits]".

## Proof

Put `X = size o + t + s + 2`, `W = wdt o t = (t+1)(N + r + 1)`, and let `C₁` (S3a) and `C₂`
(`contrCertOfLDL_bits`) be the given exponents.  With `E = (C₁+5)(C₂+1)` and `Y = X^E`:

* `W ≤ X³` (`orb_wdt_le`: `t+1 ≤ X`, `m·r + r + 1 ≤ (m+1)(r+1) ≤ X²`), so `W ≤ Y`; also
  `m, r, size o, s ≤ X ≤ Y`, and every key of `o` has `TKey.size ≤ size o` (`orb_key_size_le`).
* Every entry of `mEnt` and of `w = wvec` has `sizeQ ≤ X^{C₁} ≤ Y` (S3a).
* `CPRepT.size = W + len + Σ CEntry.size + Σ_α (sizeQ u_α + sizeQ v_α)` (`orb_cprep_size_le`).
* An entry is `certEnt κ_i (mEnt … i)`: either `(A, L, D)` from `contrCertOfLDL` with
  `sizeQ L, D ≤ (W + X^{C₁} + 2)^{C₂} ≤ X^{(C₁+5)C₂} ≤ Y`, or the fallback `(0, 1, 1)` with sizes
  `≤ 2 ≤ Y` (`orb_certEnt_size_le`); so `CEntry.size ≤ Y + W·W·2Y + W·Y` (`orb_centry_size_le`).
* `u ∈ {0,1}` (`sizeQ ≤ 2`); `v_α = w_α / sqrtHi(Σ w², τa)` with `sqrtHi x τ = sqrtLo x τ + τ`:
  `sizeQ_div_le`, `sizeQ_add_le` once, `sizeQ_sqrtLo_le`, and `Σ w²` by clearing denominators
  (`Walks.Cost.sizeQ_list_sum_le`, never iterated `sizeQ_add_le`), `sizeQ τa ≤ s`.
* Monotonicity (`gcongr`) replaces `W, m, s` by `Y`; the resulting polynomial is `≤ 128·Y⁴`
  (`orb_poly_le`, coefficientwise after `Y = k + 2`), and `128·Y⁴ ≤ X^{4E+7}`.

So `C = 4(C₁+5)(C₂+1) + 7`.

Reuse (exact names): `CriticalCounting.Ising.Cost.{sizeQ_mul_le, sizeQ_div_le, sizeQ_add_le,
sizeQ_zero, sizeQ_one}`, `CriticalCounting.Walks.Cost.{sizeQ_list_sum_le, sumSz}` (clearing
denominators), `CritFPTAS.KLA.sizeQ_sqrtLo_le`; the proof patterns of `LOT.size_repOfKeys_le`
(`LinOracleTRep.lean`) and `LOT.size_restrictL_le` (`LinOracleTKeys.lean`, `List.sum_le_card_nsmul`),
`IntegT4Contract.sizeQ_foldE_le` (`Fin.sum_univ_def` + `sizeQ_list_sum_le`), `certEnt_cert`
(`LOPercLemmas`, case split of `certEnt`), `outRepAt_admissible` (unfolding of the output fields).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Ising.Cost

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. Generic size bounds -/

/-- Size of a product from a bound on every entry and on every endpoint coordinate. -/
theorem orb_cprep_size_le (c : CPRepT V d) {Z U : ℕ} (hent : ∀ e ∈ c.ent, e.size ≤ Z)
    (huv : ∀ i, sizeQ (c.u i) + sizeQ (c.v i) ≤ U) :
    c.size ≤ c.r + c.ent.length + c.ent.length * Z + c.r * U := by
  have h1 : (c.ent.map CEntry.size).sum ≤ c.ent.length * Z := by
    have := List.sum_le_card_nsmul (c.ent.map CEntry.size) Z (by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hent e he)
    simpa using this
  have h2 : ∑ i, (sizeQ (c.u i) + sizeQ (c.v i)) ≤ c.r * U := by
    calc ∑ i, (sizeQ (c.u i) + sizeQ (c.v i)) ≤ ∑ _i : Fin c.r, U :=
          Finset.sum_le_sum fun i _ => huv i
      _ = c.r * U := by simp
  unfold CPRepT.size
  omega

/-- Size of an entry from bounds on its key and on every stored rational. -/
theorem orb_centry_size_le {r : ℕ} (e : CEntry V d r) {K Y : ℕ} (hk : e.key.size ≤ K)
    (hA : ∀ i j, sizeQ (e.A i j) ≤ Y) (hL : ∀ i j, sizeQ (e.L i j) ≤ Y)
    (hD : ∀ i, sizeQ (e.D i) ≤ Y) : e.size ≤ K + r * (r * (2 * Y)) + r * Y := by
  have h1 : ∑ i : Fin r, ∑ j : Fin r, (sizeQ (e.A i j) + sizeQ (e.L i j)) ≤ r * (r * (2 * Y)) := by
    calc ∑ i : Fin r, ∑ j : Fin r, (sizeQ (e.A i j) + sizeQ (e.L i j))
        ≤ ∑ _i : Fin r, ∑ _j : Fin r, 2 * Y := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by have := hA i j; have := hL i j; omega
      _ = r * (r * (2 * Y)) := by simp
  have h2 : ∑ i : Fin r, sizeQ (e.D i) ≤ r * Y := by
    calc ∑ i : Fin r, sizeQ (e.D i) ≤ ∑ _i : Fin r, Y := Finset.sum_le_sum fun i _ => hD i
      _ = r * Y := by simp
  unfold CEntry.size
  omega

/-- **Size of a certified entry**: the certificate branch (bounds supplied by `hLD`) or the
fallback `(0, 1, 1)` (sizes `≤ 2`). -/
theorem orb_certEnt_size_le {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) {K Y : ℕ}
    (hk : κ.size ≤ K) (hY : 2 ≤ Y) (hA : ∀ i j, sizeQ (A i j) ≤ Y)
    (hLD : ∀ (L : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ), contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ Y) ∧ ∀ i, sizeQ (D i) ≤ Y) :
    (certEnt κ A).size ≤ K + r * (r * (2 * Y)) + r * Y := by
  unfold certEnt
  cases h : contrCertOfLDL A with
  | none =>
    refine orb_centry_size_le (⟨κ, 0, 1, fun _ => 1⟩ : CEntry V d r) hk (fun i j => ?_)
      (fun i j => ?_) (fun i => ?_)
    · show sizeQ ((0 : Matrix (Fin r) (Fin r) ℚ) i j) ≤ Y
      rw [Matrix.zero_apply, sizeQ_zero]; omega
    · show sizeQ ((1 : Matrix (Fin r) (Fin r) ℚ) i j) ≤ Y
      rw [Matrix.one_apply]
      split_ifs
      · rw [sizeQ_one]; exact hY
      · rw [sizeQ_zero]; omega
    · show sizeQ (1 : ℚ) ≤ Y
      rw [sizeQ_one]; exact hY
  | some LD =>
    obtain ⟨L, D⟩ := LD
    obtain ⟨hL, hD⟩ := hLD L D h
    exact orb_centry_size_le (⟨κ, A, L, D⟩ : CEntry V d r) hk hA hL hD

/-- Every key of `o` has size at most `size o`. -/
theorem orb_key_size_le (o : ObjRepT V d) (i : Fin o.ent.length) :
    (o.ent.get i).1.size ≤ o.size := by
  have h : (o.ent.get i).1.size + ∑ a, ∑ b, sizeQ ((o.ent.get i).2 a b) ≤
      (o.ent.map fun e => e.1.size + ∑ a, ∑ b, sizeQ (e.2 a b)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem o.ent i))
  unfold ObjRepT.size
  omega

theorem orb_len_le_size (o : ObjRepT V d) : o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

theorem orb_r_le_size (o : ObjRepT V d) : o.r ≤ o.size := by
  unfold ObjRepT.size; omega

/-- **The output width is cubic**: `W = (t+1)(m·r + r + 1) ≤ X³` once `size o + t + 1 ≤ X`. -/
theorem orb_wdt_le (o : ObjRepT V d) (t X : ℕ) (hX : o.size + t + 1 ≤ X) : wdt o t ≤ X ^ 3 := by
  have hr := orb_r_le_size o
  have hm := orb_len_le_size o
  have h1 : t + 1 ≤ X := by omega
  have h2 : nH o + (o.r + 1) ≤ X * X := by
    have h3 : (o.ent.length + 1) * (o.r + 1) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    show o.ent.length * o.r + (o.r + 1) ≤ X * X
    have h4 : (o.ent.length + 1) * (o.r + 1) = o.ent.length * o.r + (o.r + 1) + o.ent.length := by
      ring
    omega
  show (t + 1) * (nH o + (o.r + 1)) ≤ X ^ 3
  calc (t + 1) * (nH o + (o.r + 1)) ≤ X * (X * X) := Nat.mul_le_mul h1 h2
    _ = X ^ 3 := by ring

/-- **The sum of squares by clearing denominators** (`sizeQ_list_sum_le`). -/
theorem orb_sumsq_size_le {W : ℕ} (w : Fin W → ℚ) {B : ℕ} (hw : ∀ α, sizeQ (w α) ≤ B) :
    sizeQ (∑ α, w α * w α) ≤ 2 * (W * (2 * B)) + 2 * B + W + 4 := by
  rw [Fin.sum_univ_def]
  refine (CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (S := 2 * B) (Nb := W) ?_ ?_).trans ?_
  · intro z hz
    obtain ⟨α, -, rfl⟩ := List.mem_map.1 hz
    have := sizeQ_mul_le (w α) (w α)
    have := hw α
    omega
  · rw [List.length_map, List.length_finRange]
  · unfold CriticalCounting.Walks.Cost.sumSz
    have : Nat.size W ≤ W := Nat.size_le.2 Nat.lt_two_pow_self
    omega

/-- Size of the upper square-root bracket `sqrtHi x τ = sqrtLo x τ + τ`. -/
theorem orb_sqrtHi_size_le (x τ : ℚ) :
    sizeQ (sqrtHi x τ) ≤ 2 * (sizeQ x + 4 * sizeQ τ + 17) + 1 := by
  have h1 := sizeQ_add_le (sqrtLo x τ) τ
  have h2 := sizeQ_sqrtLo_le x τ
  show sizeQ (sqrtLo x τ + τ) ≤ _
  omega

/-- The final polynomial, coefficientwise after `Y = k + 2`. -/
theorem orb_poly_le (Y : ℕ) (hY : 2 ≤ Y) :
    Y + Y + Y * (Y + Y * (Y * (2 * Y)) + Y * Y) +
        Y * (2 + (Y + (2 * ((2 * (Y * (2 * Y)) + 2 * Y + Y + 4) + 4 * Y + 17) + 1))) ≤
      128 * Y ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, Y = k + 2 := ⟨Y - 2, by omega⟩
  ring_nf
  omega

/-! ## 2. The node -/

/-- **[PROVED] S3 `outRepAt_bits`** from S3a `extract_bits` (explicit hypothesis, the frozen S3a
statement verbatim, universally quantified over its explicit `hK_*` arguments).  The other binders
and the conclusion are the frozen S3 statement verbatim (learner.md Lemma 9: "Everything is
rational: LDLᵀ, `Ĝ^{-1}` by T1, and only the brackets of T4"; review: "there is no bit compounding
across layers, since each `Ẑ_j` is built from `F_{j−1}` and `V_{j−1}` only"; Lemma 10 "[SKETCH
bits]").  `C = 4(C₁+5)(C₂+1) + 7` with `C₁` from S3a and `C₂` from `contrCertOfLDL_bits`. -/
theorem outRepAt_bits_proof
    (H_extract_bits : ∀
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
      (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C),
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
        (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
          sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
        (∀ j k a, sizeQ (facs o t P Hf j k a) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q α, sizeQ (zvec o t P.σ (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q α, sizeQ (zvec o t 0 (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q q', sizeQ (ghat o t P.σ (facs o t P Hf) j q q') ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q β, sizeQ (pmat o t P.σ (facs o t P Hf) j q β) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ i α β, sizeQ (mEnt o t P.σ (facs o t P Hf) i α β) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ α, sizeQ (wvec o t (facs o t P Hf) α) ≤ (o.size + t + s + 2) ^ C))
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C)
    (hK_contrCertOfLDL_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
      (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
        sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
      (outRepAt o t P Hf).size ≤ (o.size + t + s + 2) ^ C := by
  obtain ⟨C₁, h₁⟩ := H_extract_bits hK_ldlQ_bits hK_invQ_bits
  obtain ⟨C₂, h₂⟩ := hK_contrCertOfLDL_bits
  refine ⟨4 * ((C₁ + 5) * (C₂ + 1)) + 7, fun V _ o t P Hf s hP hH => ?_⟩
  obtain ⟨-, -, -, -, -, hM, hw⟩ := h₁ V o t P Hf s hP hH
  set X := o.size + t + s + 2 with hXdef
  set E := (C₁ + 5) * (C₂ + 1) with hE
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hE1 : 1 ≤ E := by rw [hE]; nlinarith
  have hE3 : C₁ + 5 ≤ E := by rw [hE]; nlinarith
  have hEC2 : (C₁ + 5) * C₂ ≤ E := by rw [hE]; nlinarith
  set Y := X ^ E with hYdef
  have hXY : X ≤ Y := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ E := Nat.pow_le_pow_right hX1 hE1
  have hY2 : 2 ≤ Y := le_trans hX2 hXY
  have hW3 : wdt o t ≤ X ^ 3 := orb_wdt_le o t X (by omega)
  have hWY : wdt o t ≤ Y := hW3.trans (Nat.pow_le_pow_right hX1 (by omega))
  have hBY : X ^ C₁ ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hoY : o.size ≤ Y := le_trans (by omega) hXY
  have hmY : o.ent.length ≤ Y := (orb_len_le_size o).trans hoY
  have hsY : s ≤ Y := le_trans (by omega) hXY
  -- the certificate bound
  have hsum : wdt o t + X ^ C₁ + 2 ≤ X ^ (C₁ + 5) := by
    have a1 : X ^ 3 ≤ X ^ (C₁ + 3) := Nat.pow_le_pow_right hX1 (by omega)
    have a2 : X ^ C₁ ≤ X ^ (C₁ + 3) := Nat.pow_le_pow_right hX1 (by omega)
    have a3 : X ≤ X ^ (C₁ + 3) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (C₁ + 3) := Nat.pow_le_pow_right hX1 (by omega)
    have a4 : X ^ (C₁ + 5) = X ^ (C₁ + 3) * (X * X) := by ring
    have a5 : X ^ (C₁ + 3) * 4 ≤ X ^ (C₁ + 3) * (X * X) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hX2 hX2)
    rw [a4]
    omega
  have hLDY : (wdt o t + X ^ C₁ + 2) ^ C₂ ≤ Y := by
    calc (wdt o t + X ^ C₁ + 2) ^ C₂ ≤ (X ^ (C₁ + 5)) ^ C₂ := Nat.pow_le_pow_left hsum _
      _ = X ^ ((C₁ + 5) * C₂) := (pow_mul _ _ _).symm
      _ ≤ X ^ E := Nat.pow_le_pow_right hX1 hEC2
  -- entries
  have hent : ∀ e ∈ (outRepAt o t P Hf).ent,
      e.size ≤ Y + wdt o t * (wdt o t * (2 * Y)) + wdt o t * Y := by
    intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    refine orb_certEnt_size_le _ _ ((orb_key_size_le o i).trans hoY) hY2
      (fun α β => (hM i α β).trans hBY) ?_
    intro L D hLD
    obtain ⟨hL, hD⟩ := h₂ (wdt o t) (X ^ C₁) (mEnt o t P.σ (facs o t P Hf) i) L D (hM i) hLD
    exact ⟨fun α β => (hL α β).trans hLDY, fun α => (hD α).trans hLDY⟩
  -- endpoints
  have huv : ∀ α, sizeQ ((outRepAt o t P Hf).u α) + sizeQ ((outRepAt o t P Hf).v α) ≤
      2 + (Y + (2 * ((2 * (wdt o t * (2 * Y)) + 2 * Y + wdt o t + 4) + 4 * s + 17) + 1)) := by
    intro α
    have hu : sizeQ (uvec o t α) ≤ 2 := by
      unfold uvec
      split_ifs
      · rw [sizeQ_one]
      · rw [sizeQ_zero]; omega
    have hv : sizeQ (wvec o t (facs o t P Hf) α /
        sqrtHi (∑ β, wvec o t (facs o t P Hf) β * wvec o t (facs o t P Hf) β) P.τa) ≤
        Y + (2 * ((2 * (wdt o t * (2 * Y)) + 2 * Y + wdt o t + 4) + 4 * s + 17) + 1) := by
      refine (sizeQ_div_le _ _).trans ?_
      have h1 := (hw α).trans hBY
      have h2 := orb_sqrtHi_size_le
        (∑ β, wvec o t (facs o t P Hf) β * wvec o t (facs o t P Hf) β) P.τa
      have h3 := orb_sumsq_size_le (wvec o t (facs o t P Hf)) (fun β => (hw β).trans hBY)
      have h4 : sizeQ P.τa ≤ s := hP _ (by simp)
      omega
    exact Nat.add_le_add hu hv
  -- assembly
  refine (orb_cprep_size_le (outRepAt o t P Hf) hent huv).trans ?_
  have hlen : (outRepAt o t P Hf).ent.length = o.ent.length := by
    simp [outRepAt]
  have hr : (outRepAt o t P Hf).r = wdt o t := rfl
  rw [hlen, hr]
  calc _ ≤ Y + Y + Y * (Y + Y * (Y * (2 * Y)) + Y * Y) +
        Y * (2 + (Y + (2 * ((2 * (Y * (2 * Y)) + 2 * Y + Y + 4) + 4 * Y + 17) + 1))) := by
        gcongr
    _ ≤ 128 * Y ^ 4 := orb_poly_le Y hY2
    _ ≤ X ^ (4 * E + 7) := by
        have h128 : 128 ≤ X ^ 7 := by
          calc (128 : ℕ) = 2 ^ 7 := by norm_num
            _ ≤ X ^ 7 := Nat.pow_le_pow_left hX2 7
        have hY4 : Y ^ 4 = X ^ (4 * E) := by rw [hYdef, ← pow_mul, mul_comm]
        rw [hY4, pow_add, mul_comm 128]
        exact Nat.mul_le_mul_left _ h128

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`),
with the `may_assume` node S3a `extract_bits` as its first explicit hypothesis. -/
theorem outRepAt_bits
    (H_extract_bits : ∀
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
      (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C),
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
        (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
          sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
        (∀ j k a, sizeQ (facs o t P Hf j k a) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q α, sizeQ (zvec o t P.σ (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q α, sizeQ (zvec o t 0 (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q q', sizeQ (ghat o t P.σ (facs o t P Hf) j q q') ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ j q β, sizeQ (pmat o t P.σ (facs o t P Hf) j q β) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ i α β, sizeQ (mEnt o t P.σ (facs o t P Hf) i α β) ≤ (o.size + t + s + 2) ^ C) ∧
        (∀ α, sizeQ (wvec o t (facs o t P Hf) α) ≤ (o.size + t + s + 2) ^ C))
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C)
    (hK_contrCertOfLDL_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
      (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
        sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
      (outRepAt o t P Hf).size ≤ (o.size + t + s + 2) ^ C :=
  outRepAt_bits_proof H_extract_bits hK_ldlQ_bits hK_invQ_bits hK_contrCertOfLDL_bits

end Node

end CritFPTAS.LOPerc.N
