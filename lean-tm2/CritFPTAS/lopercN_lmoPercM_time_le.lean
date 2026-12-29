import CritFPTAS.LOPercLemmas

/-!
# loperc node M2 `lmoPercM_time_le` (time of the TimeM mirror of the oracle)

Frozen statement: `LOPercNodes.lean:462` (`CritFPTAS.LOPerc.lmoPercM_time_le`, v1; frozen copy
`frozen/loperc/LOPercNodes.lean`, sha256
`d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`); design report
`formalization/reports/LOPERC-design.md` §3–§4, §12–§13.  `may_assume`: M2a `mergeM_time_le`,
M2b `prmOfM_time_le`, M2d `hfPtM_time_le`, M2e `outRepAtM_time_le`, S0 `size_merge_le`,
S1 `prm_bits`, S2 `hfPt_bits`, M1a `mergeM_val`, M1b `prmOfM_val`, M1c `hsPtM_val`,
M1g `hfPtM_val`, taken below as explicit hypotheses `H_<node>` whose types are verbatim the frozen
statements: M2a, M2b, M2d, M2e, S0, S1, S2 at the same `d` (S4 convention; their own `hK_*` binders
as arrows); M1a, M1b, M1c, M1g with their section variables `{V} [DecidableEq V] {d}` quantified, so
that each type is alpha-equal to the frozen constant's type (M1 convention; the conclusion
quantifies over `V`, so they are needed at every `V`).  The K-LA interface hypotheses `hK_*` are
those of the frozen statement itself, verbatim; only `hK_contrCertOfLDL_bits` is not used by this
composition (M2b, M2d, M2e together take the other seven).

Source: COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_time_le : time ≤ (size o + t + c(o) + ⌈1/η₀⌉ +
2)^C`", amended (v1, statement review P2) by `sizeQ η₀` and by the declared key price `ce + 1`.

## Proof

`lmoPercM ce V o t η₀` is the bind chain `mergeM`, `prmOfM`, `vsM`, `hsPtM`, `hfPtM`, `outRepAtM`,
`pure`, so its time is the sum of the six times (`TimeM.time_bind`), at the intermediate values
`o' = merge o` (M1a), `P = prmOf o' t η₀` (M1b), `Vs = fun j => vmat o' j` (`vsM_val`, proved in
`LOPercLemmas`), `Hs = hsPt o' t P.ε` (M1c), `Hf = hfPt o' t P` (M1g).  Put
`X = size o + t + c(o) + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2 ≥ 2`.
* `mergeM`: M2a, `≤ (ce+1)(size o + 2)^{C₀} ≤ (ce+1) X^{C₀}`.
* S0: `size o' ≤ (size o + 2)^{Cs} ≤ X^{Cs}`, so `size o' + X ≤ X^A`, `A = Cs + 2`.
* `prmOfM` at `o'`: M2b, `≤ (size o' + X)^{Cb} ≤ X^{A·Cb}`.
* `vsM` at `o'` (inline): three `tabM` (`t`, `r`, `nH = |ent|·r ≤ size²`) of `coreEntryM` (`readF`,
  `eqN` on the key time `≤ size o'`, `readM`), a polynomial `lmoT_bVs` in `Z = size o' + t`.
* `hsPtM` at `o'` (inline): `divQ ε 2` (`(sizeQ ε + 4)²`) and three `tabM` of `eqN` on two indices
  `< nH`, a polynomial `lmoT_bHs` in `Z = size o' + t + sizeQ P.ε`, with `sizeQ P.ε ≤ X^{A·C₁}` by S1.
* `hfPtM` at `o'`: M2d with `c(o') = c(o)` (`merge` keeps `r`, `f`, `e`; `rfl`), `≤ X^{A·Cd}`.
* `outRepAtM` at `o'`: M2e with the common bit bound `s = Y^{C₁} + Y^{C₂}` of the parameters (S1)
  and of `H_f` (S2), `Y = size o' + t + ⌈η₀⁻¹⌉₊ + 2 ≤ X^A`.
Every term is at most `X^S` (`S` the sum of the exponents) and the first at most `(ce+1)X^S`, so the
total is `≤ 6(ce+1)X^S ≤ (ce+1)X^{S+3}`.

Reused (exact names): `CritFPTAS.LOPerc.vsM_val` (LOPercLemmas), `CriticalCounting.Walks.Solve.tabM_time_le`,
`CriticalCounting.Ising.Cost.size_le_self`, `CriticalCounting.Ising.Cost.eqN_time`,
`CriticalCounting.Ising.Cost.TimeM.time_bind`; copied and renamed (the originals are `private` in
`klakitN_valQM_time_le.lean`): the one-variable polynomial closure `P1` (`lmoT_P1*`), `tabM_le`
(`lmoT_tabM_le`), `valQM_keyTime_le` (`lmoT_keyTime_le`), `coreEntryM_time_bnd`
(`lmoT_coreEntryM_time`); `lmoPercSize_pow_add_pow_le` of the S4 node file (`lmoT_pow_add_pow_le`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-! ## 1. A one-variable polynomial closure (copied from `klakitN_valQM_time_le`, `P1`) -/

/-- `f Z` is at most a fixed power of `Z + 2`. -/
def lmoT_P1 (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ Z, f Z ≤ (Z + 2) ^ K

theorem lmoT_P1.const (c : ℕ) : lmoT_P1 (fun _ => c) :=
  ⟨c, fun _ => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

theorem lmoT_P1.var : lmoT_P1 (fun Z => Z) :=
  ⟨1, fun Z => by show Z ≤ _; rw [pow_one]; omega⟩

theorem lmoT_P1.add {f g : ℕ → ℕ} (hf : lmoT_P1 f) (hg : lmoT_P1 g) :
    lmoT_P1 (fun Z => f Z + g Z) := by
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

theorem lmoT_P1.mul {f g : ℕ → ℕ} (hf : lmoT_P1 f) (hg : lmoT_P1 g) :
    lmoT_P1 (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun Z => by rw [pow_add]; exact Nat.mul_le_mul (ha Z) (hb Z)⟩

theorem lmoT_P1.pow {f : ℕ → ℕ} (hf : lmoT_P1 f) (k : ℕ) : lmoT_P1 (fun Z => f Z ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun Z => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha Z) k⟩

/-- Absorbing a sum of two powers: `X^a + X^b ≤ X^(a+b+1)` for `X ≥ 2` (as
`lmoPercSize_pow_add_pow_le` of the S4 node file). -/
theorem lmoT_pow_add_pow_le (X a b : ℕ) (hX : 2 ≤ X) : X ^ a + X ^ b ≤ X ^ (a + b + 1) := by
  have h1 : X ^ a ≤ X ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : X ^ b ≤ X ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : X ^ (a + b) * 2 ≤ X ^ (a + b) * X := Nat.mul_le_mul_left _ hX
  rw [pow_succ]
  omega

/-! ## 2. The explicit bounds of the two inline mirrors -/

/-- One `coreEntryM`: `readF`, `eqN` on the key time, `readM`. -/
def lmoT_bCE (Z : ℕ) : ℕ := (Z + 1) + (Z + Z + 1) + (Z + Z + 2)

/-- `vsM`: three `tabM` (`t ≤ Z`, `r ≤ Z`, `nH ≤ Z·Z`) of `coreEntryM`. -/
def lmoT_bVs (Z : ℕ) : ℕ :=
  Z * (Z * ((Z * Z) * lmoT_bCE Z + Z * Z + 1) + Z + 1) + Z + 1

/-- `hsPtM`: `divQ ε 2` and three `tabM` (`t ≤ Z`, `nH ≤ Z·Z` twice) of `eqN` on two indices. -/
def lmoT_bHs (Z : ℕ) : ℕ :=
  (Z + 3 + 1) ^ 2 + (Z * ((Z * Z) * ((Z * Z) * (Z * Z + Z * Z + 1) + Z * Z + 1) + Z * Z + 1) + Z + 1)

theorem lmoT_P1_bVs : lmoT_P1 lmoT_bVs := by
  unfold lmoT_bVs lmoT_bCE
  repeat' (first
    | with_reducible exact lmoT_P1.var
    | with_reducible apply lmoT_P1.add
    | with_reducible apply lmoT_P1.mul
    | with_reducible apply lmoT_P1.pow
    | with_reducible apply lmoT_P1.const)

theorem lmoT_P1_bHs : lmoT_P1 lmoT_bHs := by
  unfold lmoT_bHs
  repeat' (first
    | with_reducible exact lmoT_P1.var
    | with_reducible apply lmoT_P1.add
    | with_reducible apply lmoT_P1.mul
    | with_reducible apply lmoT_P1.pow
    | with_reducible apply lmoT_P1.const)

/-! ## 3. Generic pieces -/

/-- `tabM` with the length bounded by `N` (as the private `tabM_le` of `klakitN_valQM_time_le`). -/
theorem lmoT_tabM_le {α : Type} {n N c : ℕ} (f : Fin n → TimeM α) (dflt : α) (hn : n ≤ N)
    (h : ∀ i, (f i).time ≤ c) :
    (CriticalCounting.Walks.Solve.tabM n f dflt).time ≤ N * c + N + 1 :=
  (CriticalCounting.Walks.Solve.tabM_time_le n f dflt c h).trans
    (by have := Nat.mul_le_mul_right c hn; omega)

theorem lmoT_r_le_size {V : Type} {d : ℕ} (o : ObjRepT V d) : o.r ≤ o.size := by
  unfold ObjRepT.size; omega

theorem lmoT_length_le_size {V : Type} {d : ℕ} (o : ObjRepT V d) : o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

theorem lmoT_nH_le {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) {Z : ℕ}
    (ho : o.size ≤ Z) : nH o ≤ Z * Z := by
  show o.ent.length * o.r ≤ Z * Z
  exact Nat.mul_le_mul ((lmoT_length_le_size o).trans ho) ((lmoT_r_le_size o).trans ho)

/-- The time of an entry's key is at most the objective size (as the private `valQM_keyTime_le`). -/
theorem lmoT_keyTime_le {V : Type} {d : ℕ} (o : ObjRepT V d) (i : Fin o.ent.length) :
    (o.ent.get i).1.1 ≤ o.size := by
  have h3 : (o.ent.get i).1.size + ∑ p', ∑ q', sizeQ ((o.ent.get i).2 p' q') ≤
      (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  have h4 : (o.ent.get i).1.1 ≤ (o.ent.get i).1.size := by unfold TKey.size; omega
  unfold ObjRepT.size; omega

/-- Time of one core entry (as the private `coreEntryM_time_bnd`). -/
theorem lmoT_coreEntryM_time {V : Type} {d : ℕ} (o : ObjRepT V d) (j : ℕ)
    (i : Fin o.ent.length) (p q : Fin o.r) {Z : ℕ} (ho : o.size ≤ Z) (hj : j ≤ Z) :
    (coreEntryM o j i p q).time ≤ lmoT_bCE Z := by
  have h1 : sizeN (o.ent.get i).1.1 ≤ o.size := (size_le_self _).trans (lmoT_keyTime_le o i)
  have h2 : sizeN j ≤ j := size_le_self _
  have hm := lmoT_length_le_size o
  have hr := lmoT_r_le_size o
  have hi := i.isLt
  have hp := p.isLt
  have hq := q.isLt
  have hif : ∀ b : Bool,
      (if b = true then CriticalCounting.Walks.Solve.readM (o.ent.get i).2 p q
        else (pure 0 : TimeM ℚ)).time ≤ p.val + q.val + 2 := by
    intro b; cases b <;> simp
  unfold coreEntryM lmoT_bCE
  rw [TimeM.time_bind, TimeM.time_bind]
  have h5 := hif (eqN ((readF o.ent.get i).val.1.1) j).val
  simp only [readF, TimeM.time_charge, TimeM.val_charge, eqN_time] at h5 ⊢
  omega

/-! ## 4. The two inline mirrors -/

/-- **Time of the stored stacked cores** `vsM` (three `tabM` of `coreEntryM`). -/
theorem lmoT_vsM_time {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) {Z : ℕ}
    (ho : o.size ≤ Z) (ht : t ≤ Z) : (vsM o t).time ≤ lmoT_bVs Z := by
  unfold vsM lmoT_bVs
  refine lmoT_tabM_le _ _ ht (fun j => ?_)
  unfold vmatM
  refine lmoT_tabM_le _ _ ((lmoT_r_le_size o).trans ho) (fun p => ?_)
  refine lmoT_tabM_le _ _ (lmoT_nH_le o ho) (fun a => ?_)
  exact lmoT_coreEntryM_time o j _ p _ ho (j.isLt.le.trans ht)

/-- `sizeQ 2 = 3`. -/
theorem lmoT_sizeQ_two : sizeQ (2 : ℚ) = 3 := by decide

/-- **Time of the strict point** `hsPtM` (`divQ ε 2`, three `tabM` of `eqN` on two indices). -/
theorem lmoT_hsPtM_time {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε : ℚ)
    {Z : ℕ} (ho : o.size ≤ Z) (ht : t ≤ Z) (hε : sizeQ ε ≤ Z) :
    (hsPtM o t ε).time ≤ lmoT_bHs Z := by
  have hN := lmoT_nH_le o ho
  unfold hsPtM lmoT_bHs
  rw [TimeM.time_bind]
  refine Nat.add_le_add ?_ ?_
  · simp only [divQ, TimeM.time_charge, lmoT_sizeQ_two]
    exact Nat.pow_le_pow_left (by omega) 2
  · refine lmoT_tabM_le _ _ ht (fun _ => ?_)
    refine lmoT_tabM_le _ _ hN (fun a => ?_)
    refine lmoT_tabM_le _ _ hN (fun b => ?_)
    have ha : sizeN a.val ≤ Z * Z := (size_le_self _).trans (a.isLt.le.trans hN)
    have hb : sizeN b.val ≤ Z * Z := (size_le_self _).trans (b.isLt.le.trans hN)
    have hif : ∀ c : Bool, (if c = true then (pure (ε / 2) : TimeM ℚ) else pure 0).time = 0 := by
      intro c; cases c <;> rfl
    rw [TimeM.time_bind]
    simp only [divQ, TimeM.val_charge, eqN_time, hif]
    omega

/-! ## 5. The time of the oracle mirror -/

section

variable {d : ℕ}

/-- **[PROVED from M2a, M2b, M2d, M2e, S0, S1, S2, M1a, M1b, M1c, M1g] (v1, statement review P2)
M2. Time of the mirror** (COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPercM_time_le : time ≤ (size o + t
+ c(o) + ⌈1/η₀⌉ + 2)^C`", amended (v1) by `sizeQ η₀` and the declared key price `ce + 1`).  The
conclusion and the `hK_*` hypotheses are verbatim the frozen statement `LOPercNodes.lean:462`; the
`H_<node>` hypotheses are verbatim the frozen statements M2a (`:562`), M2b (`:571`), M2d (`:629`),
M2e (`:647`), S0 (`:322`), S1 (`:330`), S2 (`:344`), M1a (`:491`), M1b (`:497`), M1c (`:503`),
M1g (`:534`) (M2a–S2 at the same `d`, their own `hK_*` binders as arrows; M1a–M1g with their
section variables `{V} [DecidableEq V] {d}` quantified, i.e. exactly the frozen constants' types,
as in the M1 node file). -/
theorem lmoPercM_time_le_proof
    (H_mergeM_time_le : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (ce : ℕ),
      (mergeM ce o).time ≤ (ce + 1) * (o.size + 2) ^ C)
    (H_prmOfM_time_le :
      (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
        (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C) →
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
        (prmOfM o t η₀).time ≤ (o.size + t + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (H_hfPtM_time_le :
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) →
      (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQM n S).time ≤ (n + s + 2) ^ C) →
      (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
        (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C) →
      (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C) →
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
        (hfPtM o t (prmOf o t η₀) (fun j => vmat o j) (hsPt o t (prmOf o t η₀).ε)).time ≤
          (o.size + t + cO o + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (H_outRepAtM_time_le :
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)) →
      (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQM n S).time ≤ (n + s + 2) ^ C) →
      (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C) →
      (hK_invQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        (invQM n A).time ≤ (n + s + 2) ^ C) →
      (hK_contrCertOfLDLM_time_le : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        (contrCertOfLDLM A).time ≤ (r + s + 2) ^ C) →
      (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
        (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C) →
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t)
        (s : ℕ), (∀ q ∈ [P.η, P.c, P.θ, P.σ, P.ε, P.B, P.lam, P.ρ, P.R, P.ζ, P.δb, P.τ, P.τa],
          sizeQ q ≤ s) → (∀ j a b, sizeQ (Hf j a b) ≤ s) →
        (outRepAtM o t P (fun j => vmat o j) (hsPt o t P.ε) Hf).time ≤ (o.size + t + s + 2) ^ C)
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
    (H_mergeM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (ce : ℕ) (o : ObjRepT V d),
      (mergeM ce o).val = LOT.ObjMerge.merge o)
    (H_prmOfM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ),
      (cOM o).val = cO o ∧ (∀ cn m r N : ℕ, (mkPrmM cn m r N t η₀).val = mkPrm cn m r N t η₀) ∧
        (prmOfM o t η₀).val = prmOf o t η₀)
    (H_hsPtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε : ℚ),
      (hsPtM o t ε).val = hsPt o t ε)
    (H_hfPtM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (P : LPrm),
      (CriticalCounting.Walks.Cost.bisectM (bisTestM o t P (fun j => vmat o j) (hsPt o t P.ε))
          P.nb 0 P.Hb).val = bisIdx o t P ∧
        (hfPtM o t P (fun j => vmat o j) (hsPt o t P.ε)).val = hfPt o t P)
    (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
    (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      (ldlQM n S).time ≤ (n + s + 2) ^ C)
    (hK_invQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (invQ n A i j) ≤ (n + s + 2) ^ C)
    (hK_invQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (invQM n A).time ≤ (n + s + 2) ^ C)
    (hK_contrCertOfLDL_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C)
    (hK_contrCertOfLDLM_time_le : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      (contrCertOfLDLM A).time ≤ (r + s + 2) ^ C)
    (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
      (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C)
    (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ)
      (ce : ℕ), 0 < η₀ →
      (lmoPercM ce V o t η₀).time ≤
        (ce + 1) * (o.size + t + cO o + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C0, h0⟩ := H_mergeM_time_le
  obtain ⟨Cb, hb⟩ := H_prmOfM_time_le hK_sqrtM_time_le
  obtain ⟨Cd, hd⟩ := H_hfPtM_time_le hK_ldlQ_bits hK_ldlQM_time_le hK_sqrtM_time_le
    hK_shrinkRoundM_time_le
  obtain ⟨Ce, he⟩ := H_outRepAtM_time_le hK_ldlQ_bits hK_ldlQM_time_le hK_invQ_bits
    hK_invQM_time_le hK_contrCertOfLDLM_time_le hK_sqrtM_time_le
  obtain ⟨Cs, hs⟩ := H_size_merge_le
  obtain ⟨C1, h1⟩ := H_prm_bits
  obtain ⟨C2, h2⟩ := H_hfPt_bits
  obtain ⟨KV, hKV⟩ := lmoT_P1_bVs
  obtain ⟨KH, hKH⟩ := lmoT_P1_bHs
  -- exponents: `A` (merged size), `B` (common bit bound `s`), `S` (all six terms)
  obtain ⟨A, hA⟩ : ∃ A, A = Cs + 1 + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = A * C1 + A * C2 + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = C0 + A * Cb + A * KV + (A + A * C1 + 1) * KH + A * Cd +
      (A + B + 1) * Ce := ⟨_, rfl⟩
  refine ⟨S + 3, fun V _ _ o t η₀ ce hη => ?_⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = o.size + t + cO o + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2 := ⟨_, rfl⟩
  have hX : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  rw [← hXdef]
  obtain ⟨o', ho'⟩ : ∃ o', o' = LOT.ObjMerge.merge o := ⟨_, rfl⟩
  have hcO : cO o' = cO o := by rw [ho']; rfl
  -- S0: the merged objective
  have hm : o'.size ≤ X ^ Cs := by
    rw [ho']; exact (hs V o).trans (Nat.pow_le_pow_left (by omega) _)
  have hmA : o'.size + X ≤ X ^ A := by
    have : o'.size + X ≤ X ^ Cs + X ^ 1 := by rw [pow_one]; omega
    exact hA ▸ this.trans (lmoT_pow_add_pow_le X Cs 1 hX)
  -- S1, S2 at the merged objective
  have hY : o'.size + t + ⌈η₀⁻¹⌉₊ + 2 ≤ X ^ A := by omega
  have hpow : ∀ (Y E k : ℕ), Y ≤ X ^ E → Y ^ k ≤ X ^ (E * k) := fun Y E k h => by
    rw [pow_mul]; exact Nat.pow_le_pow_left h k
  obtain ⟨hq, -, -, -⟩ := h1 V o' t η₀ hη
  have hq' : ∀ q ∈ [(prmOf o' t η₀).η, (prmOf o' t η₀).c, (prmOf o' t η₀).θ, (prmOf o' t η₀).σ,
      (prmOf o' t η₀).ε, (prmOf o' t η₀).B, (prmOf o' t η₀).lam, (prmOf o' t η₀).ρ,
      (prmOf o' t η₀).R, (prmOf o' t η₀).ζ, (prmOf o' t η₀).δb, (prmOf o' t η₀).τ,
      (prmOf o' t η₀).τa], sizeQ q ≤ X ^ (A * C1) :=
    fun q hq0 => (hq q hq0).trans (hpow _ _ _ hY)
  have hεb : sizeQ (prmOf o' t η₀).ε ≤ X ^ (A * C1) := hq' _ (by simp)
  have hHf : ∀ j a b, sizeQ (hfPt o' t (prmOf o' t η₀) j a b) ≤ X ^ (A * C2) :=
    fun j a b => (h2 V o' t η₀ hη j a b).trans (hpow _ _ _ hY)
  -- the common bit bound `s` of M2e
  have hsB : X ^ (A * C1) + X ^ (A * C2) ≤ X ^ B := hB ▸ lmoT_pow_add_pow_le X _ _ hX
  -- the time decomposition
  have hT : (lmoPercM ce V o t η₀).time = (mergeM ce o).time +
      ((prmOfM o' t η₀).time + ((vsM o' t).time + ((hsPtM o' t (prmOf o' t η₀).ε).time +
        ((hfPtM o' t (prmOf o' t η₀) (fun j => vmat o' j) (hsPt o' t (prmOf o' t η₀).ε)).time +
          ((outRepAtM o' t (prmOf o' t η₀) (fun j => vmat o' j) (hsPt o' t (prmOf o' t η₀).ε)
            (hfPt o' t (prmOf o' t η₀))).time + 0))))) := by
    have hmv : (mergeM ce o).val = o' := (H_mergeM_val ce o).trans ho'.symm
    simp only [lmoPercM, TimeM.time_bind, TimeM.time_pure]
    rw [hmv, (H_prmOfM_val o' t η₀).2.2, vsM_val, H_hsPtM_val, (H_hfPtM_val o' t _).2]
  -- the six terms
  have tm : (mergeM ce o).time ≤ (ce + 1) * X ^ S := by
    refine (h0 V o ce).trans (Nat.mul_le_mul_left _ ?_)
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hX1 (by omega))
  have tp : (prmOfM o' t η₀).time ≤ X ^ S := by
    refine (hb V o' t η₀ hη).trans ?_
    have : o'.size + t + sizeQ η₀ + ⌈η₀⁻¹⌉₊ + 2 ≤ X ^ A := by omega
    exact (hpow _ _ _ this).trans (Nat.pow_le_pow_right hX1 (by omega))
  have tv : (vsM o' t).time ≤ X ^ S := by
    refine (lmoT_vsM_time o' t (Z := o'.size + t) (by omega) (by omega)).trans ?_
    refine (hKV _).trans ?_
    have : o'.size + t + 2 ≤ X ^ A := by omega
    exact (hpow _ _ _ this).trans (Nat.pow_le_pow_right hX1 (by omega))
  have th : (hsPtM o' t (prmOf o' t η₀).ε).time ≤ X ^ S := by
    refine (lmoT_hsPtM_time o' t _ (Z := o'.size + t + sizeQ (prmOf o' t η₀).ε) (by omega)
      (by omega) (by omega)).trans ?_
    refine (hKH _).trans ?_
    have : o'.size + t + sizeQ (prmOf o' t η₀).ε + 2 ≤ X ^ (A + A * C1 + 1) := by
      have : o'.size + t + sizeQ (prmOf o' t η₀).ε + 2 ≤ X ^ A + X ^ (A * C1) := by omega
      exact this.trans (lmoT_pow_add_pow_le X _ _ hX)
    exact (hpow _ _ _ this).trans (Nat.pow_le_pow_right hX1 (by omega))
  have tf : (hfPtM o' t (prmOf o' t η₀) (fun j => vmat o' j)
      (hsPt o' t (prmOf o' t η₀).ε)).time ≤ X ^ S := by
    refine (hd V o' t η₀ hη).trans ?_
    have : o'.size + t + cO o' + ⌈η₀⁻¹⌉₊ + 2 ≤ X ^ A := by rw [hcO]; omega
    exact (hpow _ _ _ this).trans (Nat.pow_le_pow_right hX1 (by omega))
  have tO : (outRepAtM o' t (prmOf o' t η₀) (fun j => vmat o' j) (hsPt o' t (prmOf o' t η₀).ε)
      (hfPt o' t (prmOf o' t η₀))).time ≤ X ^ S := by
    refine (he V o' t (prmOf o' t η₀) (hfPt o' t (prmOf o' t η₀)) (X ^ (A * C1) + X ^ (A * C2))
      (fun q hq0 => (hq' q hq0).trans (Nat.le_add_right _ _))
      (fun j a b => (hHf j a b).trans (Nat.le_add_left _ _))).trans ?_
    have : o'.size + t + (X ^ (A * C1) + X ^ (A * C2)) + 2 ≤ X ^ (A + B + 1) := by
      have : o'.size + t + (X ^ (A * C1) + X ^ (A * C2)) + 2 ≤ X ^ A + X ^ B := by omega
      exact this.trans (lmoT_pow_add_pow_le X _ _ hX)
    exact (hpow _ _ _ this).trans (Nat.pow_le_pow_right hX1 (by omega))
  -- the sum
  have hW : X ^ S ≤ (ce + 1) * X ^ S := Nat.le_mul_of_pos_left _ (by omega)
  have h8 : 6 ≤ X ^ 3 := (show 6 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_left hX 3)
  have hfin : (ce + 1) * X ^ S * 6 ≤ (ce + 1) * X ^ (S + 3) := by
    rw [pow_add, ← mul_assoc]; exact Nat.mul_le_mul_left _ h8
  rw [hT]
  omega

end

end CritFPTAS.LOPerc.N
