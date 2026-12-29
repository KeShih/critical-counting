import CritFPTAS.LOPercLemmas

/-!
# loperc node S3a `extract_bits` (bits of the extraction intermediates)

Frozen statement: `LOPercNodes.lean:425` (`CritFPTAS.LOPerc.extract_bits`, v1, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4, §12–§13.
`may_assume`: none.  The two `hK_*` binders of the frozen statement (the K-LA interface hypotheses
`ldlQ_bits`, `invQ_bits`, verbatim from the frozen K-LA v1) are kept verbatim.

Source: learner.md Lemma 9, "Everything is rational: LDLᵀ, `Ĝ^{-1}` by T1, and only the brackets of
T4"; review: "there is no bit compounding across layers, since each `Ẑ_j` is built from `F_{j−1}`
and `V_{j−1}` only".

## Proof

Let `C₁`, `C₂` be the exponents of `hK_ldlQ_bits`, `hK_invQ_bits`, and put
`Z = size o + t + s + 2`.  Then `Z` bounds `size o`, `t`, `s`, `r`, `m = |ent|` and every parameter
and every entry of `Hf`, and `N = m·r ≤ Z²`, `W = wdt o t = (t+1)(N + r + 1) ≤ (Z+1)(Z² + Z + 1)`.
The chain, each stage an explicit expression in `Z` (`exB_bHo … exB_bAll`):

* `hoPt` entries `(1−λ)Hf + λ·hsPt`: a fixed number of operations (`sizeQ_sub_le`, `sizeQ_mul_le`,
  `sizeQ_add_le`, `sizeQ_div_le`), `exB_bHo`; `symQ` entries, `exB_bSym`.
* `ldlQ (nH o) (symQ H°_j)`: every `L`, `D` entry `≤ (N + bSym + 2)^{C₁} ≤ (Z² + bSym + 2)^{C₁}`
  (`hK_ldlQ_bits`).
* `facs = sqrtLoRel (D k) τ · L a k` (or `0`): `sqrtLoRel x τ = sqrtLo x (τ/2·x/(x+1))` by `rfl`,
  `sizeQ_sqrtLo_le`, a fixed number of operations, `exB_bF`.
* `zcoord` (a sum over `N ≤ Z²` of `F·V`, `V` = core entries `≤ size o`) by clearing denominators
  (`Walks.Cost.sizeQ_list_sum_le` via `List.sum_ofFn`, never iterated `sizeQ_add_le`); `zvec` with
  noise `σ` or `0` (entries `zcoord`, `σ`, `f_q`, `0`), `exB_bZv`.
* `ghat` (a sum over `W` of products of two `zvec` entries), `exB_bG`; `invQ o.r (ghat …)` entries
  `≤ (r + bG + 2)^{C₂}` (`hK_invQ_bits`), `exB_bI`.
* `pmat` (a sum over `r` of `invQ · zvec`), `exB_bPm`; `mEnt` (a sum over `r` of `yvec · pmat`,
  `yvec` entries are `F` entries or `0`; `0` outside the layers), `exB_bM`; `wvec` (a sum over `r`
  of `e_p · zvec 0`), `exB_bWv`.
* The one-variable polynomial closure `exB_P1` (copied from the private `P1` of
  `klakitN_valQM_time_le.lean`) gives `exB_bAll C₁ C₂ Z ≤ (Z+2)^K`, and `Z + 2 ≤ Z²` (`Z ≥ 2`), so
  `C = 2K`.

Valid for every parameter record `P` with the listed field sizes `≤ s` (only `λ`, `ε`, `σ`, `τ`
are used) and every `Hf` with entry sizes `≤ s`.

Reuse (exact names): `CriticalCounting.Ising.Cost.{sizeQ_mul_le, sizeQ_div_le, sizeQ_add_le,
sizeQ_sub_le, sizeQ_zero, sizeQ_one, size_le_self}`, `CriticalCounting.Walks.Cost.{sizeQ_list_sum_le,
sumSz}` (clearing denominators), `CritFPTAS.KLA.sizeQ_sqrtLo_le`,
`CritFPTAS.LOT.{sizeQ_f_le, sizeQ_e_le, sizeQ_core_le}`; the proof patterns of
`klakitN_valQM_time_le.lean` (`P1` closure, `sizeQ_finsum_le`, `sizeQ_coreQ_le`, `valQM_r_le_size`,
`valQM_length_le_size`; all private there, re-proved here under the prefix `exB_`) and of
`lopercN_prm_bits.prmb_sumsq` (`List.sum_ofFn` + `sizeQ_list_sum_le`).

Helpers carry the prefix `exB_` (no clash with other node files in `CritFPTAS.LOPerc.N`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost

/-! ## 1. A one-variable polynomial-bound closure (pattern of `klakitN_valQM_time_le.P1`) -/

/-- `f Z` is at most a fixed power of `Z + 2`. -/
def exB_P1 (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ Z, f Z ≤ (Z + 2) ^ K

theorem exB_P1.const (c : ℕ) : exB_P1 (fun _ => c) :=
  ⟨c, fun _ => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

theorem exB_P1.var : exB_P1 (fun Z => Z) :=
  ⟨1, fun Z => by show Z ≤ _; rw [pow_one]; omega⟩

theorem exB_P1.add {f g : ℕ → ℕ} (hf : exB_P1 f) (hg : exB_P1 g) :
    exB_P1 (fun Z => f Z + g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun Z => ?_⟩
  show f Z + g Z ≤ _
  have hX : 1 ≤ Z + 2 := by omega
  have h1 : (Z + 2) ^ a ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (Z + 2) ^ b ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (Z + 2) ^ (a + b) * 2 ≤ (Z + 2) ^ (a + b) * (Z + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha Z
  have := hb Z
  omega

theorem exB_P1.mul {f g : ℕ → ℕ} (hf : exB_P1 f) (hg : exB_P1 g) :
    exB_P1 (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun Z => by rw [pow_add]; exact Nat.mul_le_mul (ha Z) (hb Z)⟩

theorem exB_P1.pow {f : ℕ → ℕ} (hf : exB_P1 f) (k : ℕ) : exB_P1 (fun Z => f Z ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun Z => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha Z) k⟩

theorem exB_P1.size {f : ℕ → ℕ} (hf : exB_P1 f) : exB_P1 (fun Z => Nat.size (f Z)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun Z => (size_le_self _).trans (ha Z)⟩

/-! ## 2. The explicit bounds, as functions of the common bound `Z` -/

open CriticalCounting.Walks.Cost (sumSz)

/-- Entries of `H° = (1−λ)Hf + λH^s`. -/
def exB_bHo (Z : ℕ) : ℕ := 2 * ((2 * (2 + Z) + 1 + Z) + (Z + (Z + 3))) + 1
/-- Entries of `symQ H°`. -/
def exB_bSym (Z : ℕ) : ℕ := 2 * (exB_bHo Z + exB_bHo Z) + 1 + 3
/-- Entries of the `ldlQ` factors (`hK_ldlQ_bits`, `N ≤ Z²`). -/
def exB_bL (C₁ Z : ℕ) : ℕ := (Z * Z + exB_bSym Z + 2) ^ C₁
/-- Entries of the factors `F = diag(s) Lᵀ`. -/
def exB_bF (C₁ Z : ℕ) : ℕ :=
  (exB_bL C₁ Z + 3 * ((Z + 3 + exB_bL C₁ Z) + (2 * (exB_bL C₁ Z + 2) + 1)) + 17) + exB_bL C₁ Z
/-- Entries of `zvec` (with noise `σ` or `0`). -/
def exB_bZv (C₁ Z : ℕ) : ℕ := sumSz (Z * Z) (exB_bF C₁ Z + Z) + Z + 1
/-- The width `W`. -/
def exB_bW (Z : ℕ) : ℕ := (Z + 1) * (Z * Z + (Z + 1))
/-- Entries of `ghat`. -/
def exB_bG (C₁ Z : ℕ) : ℕ := sumSz (exB_bW Z) (exB_bZv C₁ Z + exB_bZv C₁ Z)
/-- Entries of `invQ (ghat …)` (`hK_invQ_bits`, `r ≤ Z`). -/
def exB_bI (C₁ C₂ Z : ℕ) : ℕ := (Z + exB_bG C₁ Z + 2) ^ C₂
/-- Entries of `pmat`. -/
def exB_bPm (C₁ C₂ Z : ℕ) : ℕ := sumSz Z (exB_bI C₁ C₂ Z + exB_bZv C₁ Z)
/-- Entries of `mEnt`. -/
def exB_bM (C₁ C₂ Z : ℕ) : ℕ := sumSz Z ((exB_bF C₁ Z + 1) + exB_bPm C₁ C₂ Z)
/-- Entries of `wvec`. -/
def exB_bWv (C₁ Z : ℕ) : ℕ := sumSz Z (Z + exB_bZv C₁ Z)
/-- All of them. -/
def exB_bAll (C₁ C₂ Z : ℕ) : ℕ :=
  exB_bF C₁ Z + exB_bZv C₁ Z + exB_bG C₁ Z + exB_bPm C₁ C₂ Z + exB_bM C₁ C₂ Z + exB_bWv C₁ Z

theorem exB_P1_bAll (C₁ C₂ : ℕ) : exB_P1 (exB_bAll C₁ C₂) := by
  unfold exB_bAll exB_bWv exB_bM exB_bPm exB_bI exB_bG exB_bW exB_bZv exB_bF exB_bL exB_bSym
    exB_bHo sumSz
  repeat' (first
    | with_reducible exact exB_P1.var
    | with_reducible apply exB_P1.add
    | with_reducible apply exB_P1.mul
    | with_reducible apply exB_P1.pow
    | with_reducible apply exB_P1.size
    | with_reducible apply exB_P1.const)

/-! ## 3. Generic size facts -/

section Gen

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **Clearing denominators** for a `Finset` sum over `Fin n` (`List.sum_ofFn` and the old
`sizeQ_list_sum_le`). -/
theorem exB_finsum {n Nb S : ℕ} (g : Fin n → ℚ) (hg : ∀ i, sizeQ (g i) ≤ S) (hn : n ≤ Nb) :
    sizeQ (∑ i, g i) ≤ sumSz Nb S := by
  rw [← List.sum_ofFn]
  refine CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (fun x hx => ?_) (by simpa using hn)
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hx
  exact hg p

theorem exB_r_le (o : ObjRepT V d) : o.r ≤ o.size := by unfold ObjRepT.size; omega

theorem exB_len_le (o : ObjRepT V d) : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega

theorem exB_nH_le (o : ObjRepT V d) : nH o ≤ o.size * o.size :=
  Nat.mul_le_mul (exB_len_le o) (exB_r_le o)

/-- Entries of the stacked cores. -/
theorem exB_vmat_le (o : ObjRepT V d) (j : ℕ) (p : Fin o.r) (a : Fin (nH o)) :
    sizeQ (vmat o j p a) ≤ o.size + 1 := by
  show sizeQ (if (o.ent.get a.divNat).1.1 = j then (o.ent.get a.divNat).2 p a.modNat else 0) ≤ _
  split_ifs
  · have := LOT.sizeQ_core_le o a.divNat p a.modNat; omega
  · rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega

theorem exB_two : sizeQ (2 : ℚ) = 3 := by decide

end Gen

/-! ## 4. The stages -/

section Stages

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Entries of the start point `H^s`. -/
theorem exB_hsPt_le (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (j : Fin t) (a b : Fin (nH o)) :
    sizeQ (hsPt o t ε j a b) ≤ sizeQ ε + 3 := by
  show sizeQ (if (a : ℕ) = b then ε / 2 else 0) ≤ _
  split_ifs
  · have := sizeQ_div_le ε 2; rw [exB_two] at this; omega
  · rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega

/-- Entries of the mixed point `H°`. -/
theorem exB_hoPt_le (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {Z : ℕ}
    (hlam : sizeQ P.lam ≤ Z) (hε : sizeQ P.ε ≤ Z) (hH : ∀ j a b, sizeQ (Hf j a b) ≤ Z)
    (j : Fin t) (a b : Fin (nH o)) : sizeQ (hoPt o t P Hf j a b) ≤ exB_bHo Z := by
  show sizeQ ((1 - P.lam) * Hf j a b + P.lam * hsPt o t P.ε j a b) ≤ _
  have h1 := sizeQ_sub_le 1 P.lam
  have h2 := sizeQ_mul_le (1 - P.lam) (Hf j a b)
  have h3 := exB_hsPt_le o t P.ε j a b
  have h4 := sizeQ_mul_le P.lam (hsPt o t P.ε j a b)
  have h5 := sizeQ_add_le ((1 - P.lam) * Hf j a b) (P.lam * hsPt o t P.ε j a b)
  have := hH j a b
  rw [sizeQ_one] at h1
  unfold exB_bHo
  omega

/-- Entries of the symmetrization. -/
theorem exB_symQ_le {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) {B : ℕ} (h : ∀ i j, sizeQ (S i j) ≤ B)
    (i j : Fin n) : sizeQ (symQ S i j) ≤ 2 * (B + B) + 1 + 3 := by
  show sizeQ ((S i j + S j i) / 2) ≤ _
  have h1 := sizeQ_div_le (S i j + S j i) 2
  have h2 := sizeQ_add_le (S i j) (S j i)
  have := h i j
  have := h j i
  rw [exB_two] at h1
  omega

/-- **Entries of a factor** `facQ τ H` from the `ldlQ` bound (`hK_ldlQ_bits` at exponent `C₁`),
the bracket `sqrtLoRel x τ = sqrtLo x (τ/2·x/(x+1))` and `sizeQ_sqrtLo_le`. -/
theorem exB_facQ_le (C₁ : ℕ)
    (hC₁ : ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C₁))
    {n : ℕ} (τ : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) {Bs Bτ BL : ℕ}
    (hs : ∀ i j, sizeQ (symQ H i j) ≤ Bs) (hτ : sizeQ τ ≤ Bτ) (hBL : (n + Bs + 2) ^ C₁ ≤ BL)
    (k a : Fin n) :
    sizeQ (facQ τ H k a) ≤ (BL + 3 * ((Bτ + 3 + BL) + (2 * (BL + 2) + 1)) + 17) + BL := by
  have hall := hC₁ n Bs (symQ H) hs
  rcases hres : ldlQ n (symQ H) with ⟨L, D⟩ | x
  · rw [hres] at hall
    obtain ⟨hL, hD⟩ := hall
    have e : facQ τ H k a = sqrtLo (D k) (τ / 2 * D k / (D k + 1)) * L a k := by
      simp only [facQ, hres]; rfl
    rw [e]
    have h1 := sizeQ_mul_le (sqrtLo (D k) (τ / 2 * D k / (D k + 1))) (L a k)
    have h2 := sizeQ_sqrtLo_le (D k) (τ / 2 * D k / (D k + 1))
    have h3 := sizeQ_div_le (τ / 2 * D k) (D k + 1)
    have h4 := sizeQ_mul_le (τ / 2) (D k)
    have h5 := sizeQ_div_le τ 2
    have h6 := sizeQ_add_le (D k) 1
    have h8 : sizeQ (D k) ≤ (n + Bs + 2) ^ C₁ := hD k
    have h9 : sizeQ (L a k) ≤ (n + Bs + 2) ^ C₁ := hL a k
    rw [exB_two] at h5
    rw [sizeQ_one] at h6
    omega
  · have e : facQ τ H k a = 0 := by simp only [facQ, hres]; rfl
    rw [e, CriticalCounting.Ising.Cost.sizeQ_zero]
    omega

/-- **Entries of the factors of all layers** (the first conjunct). -/
theorem exB_facs_le (C₁ : ℕ)
    (hC₁ : ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C₁))
    (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) {Z : ℕ} (ho : o.size ≤ Z)
    (hlam : sizeQ P.lam ≤ Z) (hε : sizeQ P.ε ≤ Z) (hτ : sizeQ P.τ ≤ Z)
    (hH : ∀ j a b, sizeQ (Hf j a b) ≤ Z) (j : Fin t) (k a : Fin (nH o)) :
    sizeQ (facs o t P Hf j k a) ≤ exB_bF C₁ Z := by
  have hN : nH o ≤ Z * Z := (exB_nH_le o).trans (Nat.mul_le_mul ho ho)
  have hBL : (nH o + exB_bSym Z + 2) ^ C₁ ≤ exB_bL C₁ Z :=
    Nat.pow_le_pow_left (by omega) C₁
  exact exB_facQ_le C₁ hC₁ P.τ (hoPt o t P Hf j)
    (fun i i' => exB_symQ_le _ (exB_hoPt_le o t P Hf hlam hε hH j) i i') hτ hBL k a

/-- Entries of the aggregate coordinates (a sum over `N` by clearing denominators). -/
theorem exB_zcoord_le (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    {Z B : ℕ} (hZ : o.size + 1 ≤ Z) (hF : ∀ j k a, sizeQ (F j k a) ≤ B)
    (j : Fin (t + 1)) (k : Fin (nH o)) (q : Fin o.r) :
    sizeQ (zcoord o t F j k q) ≤ sumSz (Z * Z) (B + Z) := by
  cases j using Fin.cases with
  | zero =>
    have e : zcoord o t F 0 k q = 0 := rfl
    rw [e, CriticalCounting.Ising.Cost.sizeQ_zero]
    unfold sumSz; omega
  | succ j' =>
    have e : zcoord o t F j'.succ k q = ∑ a, F j' k a * vmat o j' q a := rfl
    rw [e]
    refine exB_finsum _ (fun a => ?_) ((exB_nH_le o).trans (Nat.mul_le_mul (by omega) (by omega)))
    exact (sizeQ_mul_le _ _).trans
      (Nat.add_le_add (hF j' k a) ((exB_vmat_le o j' q a).trans hZ))

/-- **Entries of the extended aggregates** `zvec` (noise `s'`). -/
theorem exB_zvec_le (o : ObjRepT V d) (t : ℕ) (s' : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) {Z B : ℕ} (hZ : o.size + 1 ≤ Z)
    (hs : sizeQ s' ≤ Z) (hF : ∀ j k a, sizeQ (F j k a) ≤ B)
    (j : Fin (t + 1)) (q : Fin o.r) (α : Fin (wdt o t)) :
    sizeQ (zvec o t s' F j q α) ≤ sumSz (Z * Z) (B + Z) + Z + 1 := by
  have hf := LOT.sizeQ_f_le o q
  have h0 : sizeQ (0 : ℚ) ≤ sumSz (Z * Z) (B + Z) + Z + 1 := by
    rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
  unfold zvec
  split_ifs <;> (try split) <;> (try split_ifs) <;>
    first
    | exact h0
    | omega
    | exact (exB_zcoord_le o t F hZ hF _ _ _).trans (by omega)

/-- The width. -/
theorem exB_wdt_le (o : ObjRepT V d) (t : ℕ) {Z : ℕ} (ho : o.size ≤ Z) (ht : t ≤ Z) :
    wdt o t ≤ exB_bW Z := by
  have hN : nH o ≤ Z * Z := (exB_nH_le o).trans (Nat.mul_le_mul ho ho)
  have hr := exB_r_le o
  show (t + 1) * (nH o + (o.r + 1)) ≤ (Z + 1) * (Z * Z + (Z + 1))
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Entries of the Gram matrices `Ĝ_j` (a sum over `W`). -/
theorem exB_ghat_le (o : ObjRepT V d) (t : ℕ) (σ : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) {W Bz : ℕ} (hW : wdt o t ≤ W)
    (hz : ∀ j q α, sizeQ (zvec o t σ F j q α) ≤ Bz) (j : Fin (t + 1)) (q q' : Fin o.r) :
    sizeQ (ghat o t σ F j q q') ≤ sumSz W (Bz + Bz) := by
  show sizeQ (∑ α, zvec o t σ F j q α * zvec o t σ F j q' α) ≤ _
  exact exB_finsum _ (fun α => (sizeQ_mul_le _ _).trans (Nat.add_le_add (hz j q α) (hz j q' α))) hW

/-- Entries of `P_j = Ĝ_j⁻¹ Ẑ_jᵀ` (a sum over `r`). -/
theorem exB_pmat_le (o : ObjRepT V d) (t : ℕ) (σ : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) {Z Bz Bi : ℕ} (hr : o.r ≤ Z)
    (hz : ∀ j q α, sizeQ (zvec o t σ F j q α) ≤ Bz)
    (hI : ∀ j q q', sizeQ (invQ o.r (ghat o t σ F j) q q') ≤ Bi)
    (j : Fin (t + 1)) (q : Fin o.r) (β : Fin (wdt o t)) :
    sizeQ (pmat o t σ F j q β) ≤ sumSz Z (Bi + Bz) := by
  show sizeQ (∑ q', invQ o.r (ghat o t σ F j) q q' * zvec o t σ F j q' β) ≤ _
  exact exB_finsum _
    (fun q' => (sizeQ_mul_le _ _).trans (Nat.add_le_add (hI j q q') (hz j q' β))) hr

/-- Entries of the images `Y_{j,a}` (`F` entries or `0`). -/
theorem exB_yvec_le (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    {B : ℕ} (hF : ∀ j k a, sizeQ (F j k a) ≤ B) (j : Fin t) (a : Fin (nH o))
    (α : Fin (wdt o t)) : sizeQ (yvec o t F j a α) ≤ B + 1 := by
  unfold yvec
  split_ifs
  · split
    · rename_i k _
      have := hF j k a
      omega
    · rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega
  · rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega

/-- Entries of the extracted operators (a sum over `r`; `0` outside the layers). -/
theorem exB_mEnt_le (o : ObjRepT V d) (t : ℕ) (σ : ℚ)
    (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ) {Z B Bp : ℕ} (hr : o.r ≤ Z)
    (hF : ∀ j k a, sizeQ (F j k a) ≤ B) (hP : ∀ j q β, sizeQ (pmat o t σ F j q β) ≤ Bp)
    (i : Fin o.ent.length) (α β : Fin (wdt o t)) :
    sizeQ (mEnt o t σ F i α β) ≤ sumSz Z ((B + 1) + Bp) := by
  by_cases h : (o.ent.get i).1.1 < t
  · have e : mEnt o t σ F i α β = ∑ q, yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α *
        pmat o t σ F (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩) q β := by
      have key : mEnt o t σ F i = (fun α β => ∑ q, yvec o t F ⟨(o.ent.get i).1.1, h⟩
          (finProdFinEquiv (i, q)) α * pmat o t σ F (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩) q β :
            Matrix (Fin (wdt o t)) (Fin (wdt o t)) ℚ) := dif_pos h
      rw [key]
    rw [e]
    exact exB_finsum _ (fun q => (sizeQ_mul_le _ _).trans
      (Nat.add_le_add (exB_yvec_le o t F hF _ _ α) (hP _ q β))) hr
  · have e : mEnt o t σ F i α β = 0 := by
      have key : mEnt o t σ F i = 0 := dif_neg h
      rw [key]; rfl
    rw [e, CriticalCounting.Ising.Cost.sizeQ_zero]
    unfold sumSz; omega

/-- Entries of the readout direction `w` (a sum over `r`). -/
theorem exB_wvec_le (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    {Z Bz : ℕ} (hZ : o.size + 1 ≤ Z) (hz : ∀ j q α, sizeQ (zvec o t 0 F j q α) ≤ Bz)
    (α : Fin (wdt o t)) : sizeQ (wvec o t F α) ≤ sumSz Z (Z + Bz) := by
  have hr := exB_r_le o
  show sizeQ (∑ p, o.e p * zvec o t 0 F (Fin.last t) p α) ≤ _
  exact exB_finsum _ (fun p => (sizeQ_mul_le _ _).trans
    (Nat.add_le_add ((LOT.sizeQ_e_le o p).trans (by omega)) (hz _ p α))) (by omega)

end Stages

/-! ## 5. The node -/

section Node

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **S3a. Bits of the extraction intermediates** (learner.md Lemma 9: "Everything is rational:
LDLᵀ, `Ĝ^{-1}` by T1, and only the brackets of T4"; review: "there is no bit compounding across
layers, since each `Ẑ_j` is built from `F_{j−1}` and `V_{j−1}` only").  (Statement verbatim from
`LOPercNodes.lean:425`, `CritFPTAS.LOPerc.extract_bits`; no `may_assume`.) -/
theorem extract_bits_proof
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
      (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
        sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
      (∀ j k a, sizeQ (facs o t P Hf j k a) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q α, sizeQ (zvec o t P.σ (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q α, sizeQ (zvec o t 0 (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q q', sizeQ (ghat o t P.σ (facs o t P Hf) j q q') ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q β, sizeQ (pmat o t P.σ (facs o t P Hf) j q β) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ i α β, sizeQ (mEnt o t P.σ (facs o t P Hf) i α β) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ α, sizeQ (wvec o t (facs o t P Hf) α) ≤ (o.size + t + s + 2) ^ C) := by
  obtain ⟨C₁, hC₁⟩ := hK_ldlQ_bits
  obtain ⟨C₂, hC₂⟩ := hK_invQ_bits
  obtain ⟨K, hK⟩ := exB_P1_bAll C₁ C₂
  refine ⟨2 * K, ?_⟩
  intro V _ o t P Hf s hP hH
  generalize hZdef : o.size + t + s + 2 = Z
  have hZ2 : 2 ≤ Z := by omega
  have hZo : o.size + 1 ≤ Z := by omega
  have hbound : exB_bAll C₁ C₂ Z ≤ Z ^ (2 * K) := by
    have h22 : Z + 2 ≤ Z * Z := by nlinarith
    calc exB_bAll C₁ C₂ Z ≤ (Z + 2) ^ K := hK Z
      _ ≤ (Z * Z) ^ K := Nat.pow_le_pow_left h22 K
      _ = Z ^ (2 * K) := by rw [pow_mul, sq]
  have hsZ : s ≤ Z := by omega
  have hlam : sizeQ P.lam ≤ Z := (hP _ (by simp)).trans hsZ
  have hε : sizeQ P.ε ≤ Z := (hP _ (by simp)).trans hsZ
  have hσ : sizeQ P.σ ≤ Z := (hP _ (by simp)).trans hsZ
  have hτ : sizeQ P.τ ≤ Z := (hP _ (by simp)).trans hsZ
  have hHZ : ∀ j a b, sizeQ (Hf j a b) ≤ Z := fun j a b => (hH j a b).trans hsZ
  have hr : o.r ≤ Z := by have := exB_r_le o; omega
  set F := facs o t P Hf with hFdef
  -- the factors
  have hF : ∀ j k a, sizeQ (F j k a) ≤ exB_bF C₁ Z :=
    fun j k a => exB_facs_le C₁ hC₁ o t P Hf (by omega) hlam hε hτ hHZ j k a
  -- the aggregates
  have hzσ : ∀ j q α, sizeQ (zvec o t P.σ F j q α) ≤ exB_bZv C₁ Z :=
    fun j q α => exB_zvec_le o t P.σ F hZo hσ hF j q α
  have hz0 : ∀ j q α, sizeQ (zvec o t 0 F j q α) ≤ exB_bZv C₁ Z :=
    fun j q α => exB_zvec_le o t 0 F hZo (by rw [CriticalCounting.Ising.Cost.sizeQ_zero]; omega)
      hF j q α
  -- the Gram matrices and their inverses
  have hG : ∀ j q q', sizeQ (ghat o t P.σ F j q q') ≤ exB_bG C₁ Z :=
    fun j q q' => exB_ghat_le o t P.σ F (exB_wdt_le o t (by omega) (by omega)) hzσ j q q'
  have hI : ∀ j q q', sizeQ (invQ o.r (ghat o t P.σ F j) q q') ≤ exB_bI C₁ C₂ Z := by
    intro j q q'
    exact (hC₂ o.r (exB_bG C₁ Z) (ghat o t P.σ F j) (hG j) q q').trans
      (Nat.pow_le_pow_left (by omega) C₂)
  -- `pmat`, `mEnt`, `wvec`
  have hPm : ∀ j q β, sizeQ (pmat o t P.σ F j q β) ≤ exB_bPm C₁ C₂ Z :=
    fun j q β => exB_pmat_le o t P.σ F hr hzσ hI j q β
  have hM : ∀ i α β, sizeQ (mEnt o t P.σ F i α β) ≤ exB_bM C₁ C₂ Z :=
    fun i α β => exB_mEnt_le o t P.σ F hr hF hPm i α β
  have hW : ∀ α, sizeQ (wvec o t F α) ≤ exB_bWv C₁ Z := fun α => exB_wvec_le o t F hZo hz0 α
  have hA : ∀ {x : ℕ}, x ≤ exB_bAll C₁ C₂ Z → x ≤ Z ^ (2 * K) := fun h => h.trans hbound
  refine ⟨fun j k a => hA ((hF j k a).trans ?_), fun j q α => hA ((hzσ j q α).trans ?_),
    fun j q α => hA ((hz0 j q α).trans ?_), fun j q q' => hA ((hG j q q').trans ?_),
    fun j q β => hA ((hPm j q β).trans ?_), fun i α β => hA ((hM i α β).trans ?_),
    fun α => hA ((hW α).trans ?_)⟩ <;>
  · unfold exB_bAll; omega

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem extract_bits
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
      (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
        sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
      (∀ j k a, sizeQ (facs o t P Hf j k a) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q α, sizeQ (zvec o t P.σ (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q α, sizeQ (zvec o t 0 (facs o t P Hf) j q α) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q q', sizeQ (ghat o t P.σ (facs o t P Hf) j q q') ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ j q β, sizeQ (pmat o t P.σ (facs o t P Hf) j q β) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ i α β, sizeQ (mEnt o t P.σ (facs o t P Hf) i α β) ≤ (o.size + t + s + 2) ^ C) ∧
      (∀ α, sizeQ (wvec o t (facs o t P Hf) α) ≤ (o.size + t + s + 2) ^ C) :=
  extract_bits_proof hK_ldlQ_bits hK_invQ_bits

end Node

end CritFPTAS.LOPerc.N
