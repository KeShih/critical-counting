import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM node CA-E2 `compQ_endpoint`

Frozen statement: `ContactAsmNodes.lean:161` (`CritFPTAS.ContactAsm.compQ_endpoint`); proposition
`ContactAsmDefsNodes.lean:164` (`P_compQ_endpoint`); design report
`formalization/reports/CONTACTASM-design.md` §4, §11. `may_assume`: CA-E1 `foldE_sq_le`
(`ContactAsmNodes.lean:116`), CA-C1 `layerCCP_kronObj` (`ContactAsmNodes.lean:115`) — the corrected
list of the round-1 statement review (§13 "CA-E2 may-assume list"): the `h = hU + 1` case needs
`(kronObj τ o).LayerCCP τ.h`, which is exactly CA-C1, so CA-E2 is proved here as the implication
`P_foldE_sq_le → P_layerCCP_kronObj → P_compQ_endpoint` rather than the bare statement.

Source: COMPUTABLE-SIMPLIFIED.md:607; learner.md §5.1 after Lemma 2, "the contact objective
`o_t(x)` is `(c_t, θ_t)`-contractive with `c_t ≤ √#terms + θ_t Σ|σ_i| ≤ poly(size x, ρ)`".

## Proof

Per the design report §11 ("CA-E2: per term `Σf² ≤ 1` (citN `EndpointLE 1`, `Σ uK² ≤ 1`), `Σe² ≤
4σ²` (CA-E1 with `θ ≤ 2`); `bsum` sums; `Σσ² ≤ (Σ|σ|)²`"):

* `kronObj_endpt_sq_le` / `kronObj_f_sq_le` / `kronObj_e_sq_le`: the endpoints of `kronObj τ o`
  factor through `finProdFinEquiv`, `Σ(kronObj τ o).f² ≤ (Σ o.f²)·(Σ τ.uK²)` (and the `e`/`vK`
  analogue), via `Finset.sum_mul_sum`.
* `contractQ_endpointLE`: combines this with `τ.Contr`'s `Σ uK² ≤ 1`, `Σ vK² ≤ 1`, citN's
  `EndpointLE 1` (giving `Σ f² ≤ 1`, `Σ e² ≤ 1` for the uncontracted object), and — only in the
  `τ.h = τ.hU + 1` branch — CA-E1 `foldE_sq_le` applied to `kronObj τ o` at level `τ.h`, which
  needs `(kronObj τ o).LayerCCP τ.h`, supplied by CA-C1 `layerCCP_kronObj` from `τ.Contr`'s
  `∀ κ, IsContrQ (τ.A κ)` and the citN hypothesis `(citN ...).LayerCCP τE.τ.h`. The fold factor
  `θ = 1 + 1/(h+1) ≤ 2`, so `contractQ τ o` has the constant bound `EndpointLE 2` in both branches.
* `jtermQ_endpointLE`: `jtermQ` is `contractQ` scaled by `σ` on the `e`-coordinate only
  (`ObjRepT.smulQ`, `IntegT4Base.lean:51`, leaves `f` untouched), giving the per-term bound
  `EndpointLE (2 + 2|σ|)` (so that both `Σf² ≤ 4 ≤ (2+2|σ|)²` and `Σe² = σ²·Σ(contractQ).e² ≤
  4σ² ≤ (2+2|σ|)²` hold uniformly).
* `endpointLE_zero`, `endpointLE_bsum`: `EndpointLE` of `ObjRepT.zero` and of a block sum (additive
  in the bound, via `Fin.append`/`Fin.sum_univ_add`), mirroring the `LayerCCP` bridges
  `layerCCP_zero`/`Hb` of `ContactAsmDefsNodes.lean` but for `EndpointLE` (which these do not
  provide, so they are built here in full).
* `objSumL_map_endpointLE`: by induction on the term list, `objSumL (terms.map jtermQ)` has
  `EndpointLE (2·len + 2·sigTot)` (mirrors `objSumL_ccp`, `ContactAsmDefsNodes.lean:325`).
* `poly_bound_aux`: pure `ℕ` arithmetic, `2·len + 2·(ρC₁+C₁) ≤ X^(C₁+4)` from `len ≤ Y^C₁`,
  `Y ≤ X`, `ρ+2 ≤ X` — fixed `C₁` lets `G := C₁ + 4` absorb both the linear term `2(ρC₁+C₁)`
  (`X^(C₁+2) ≥ X·2^(C₁+1) ≥ 2·C₁·X ≥ 2(ρC₁+C₁)` since `C₁ ≤ 2^C₁`, `2X ≤ X²`) and the `Y^C₁`
  term, then squares the sum to match `EndpointLE`'s squared form.
* `compQ_endpoint_proof`: assembles these at `η' = η/(sigTot+1)` (as in `compQ_acc_of`,
  `compQ_ccp_of`), with `G := C₁ + 4`.

## Reuse (exact names) and negative searches

Reused (all transitively imported via `ContactAsmDefsNodes`): `ObjRepT.EndpointLE`
(`SpecV3Endpoint.lean:60`), `ObjRepT.LayerCCP` (`SpecV3Defs.lean:113`), `ObjRepT.zero`
(`AlgTSpec.lean:286`), `ObjRepT.bsum` (`IntegT4Sum.lean:56`), `ObjRepT.smulQ`
(`IntegT4Base.lean:51`), `ObjRepT.foldE`/`foldLast` (`IntegT4Contract.lean:59,63`), `I4.kronObj`
(`IntegT4Contract.lean:208`), `JTerm.Contr` (`IntegT4Base.lean:161`), `contractQ`, `jtermQ`,
`objSumL`, `compQ`, `termsE`, `sigTot` (`ContactAsmDefs.lean`), `sigTot_nonneg`
(`ContactAsmDefsNodes.lean:354`), `P_foldE_sq_le`, `P_layerCCP_kronObj`, `P_compQ_endpoint`
(`ContactAsmDefsNodes.lean`). Mathlib: `Fin.append_left`, `Fin.append_right`, `Fin.sum_univ_add`
(`@[to_additive]` of `Fin.prod_univ_add`, `Algebra/BigOperators/Fin.lean:159`), `finProdFinEquiv`
(`Logic/Equiv/Fin/Basic.lean:334`), `Equiv.sum_comp`, `Fintype.sum_prod_type`,
`Finset.sum_mul_sum`, `Nat.lt_two_pow_self`, `Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`,
`Nat.mul_le_mul_left`, `Nat.mul_le_mul_right`. Negative search (empty before this file, `grep -rn`
under `lean/CritFPTAS`): `endpointLE_bsum`, `endpointLE_zero`, `kronObj_endpt_sq_le`,
`kronObj_f_sq_le`, `kronObj_e_sq_le`, `contractQ_endpointLE`, `jtermQ_endpointLE`,
`objSumL_map_endpointLE`, `poly_bound_aux` — no existing `EndpointLE` bridge lemmas for
`bsum`/`zero`/`kronObj`/`smulQ`/`objSumL` anywhere in the tree (only the `LayerCCP` analogues
exist, in `ContactAsmDefsNodes.lean`, which is a definitions module and was not edited).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm

open Finset
open CritFPTAS.I4 CritFPTAS.KEnum

variable {d : ℕ}

/-! ## `EndpointLE` of `ObjRepT.zero` and `ObjRepT.bsum` -/

section EndpointHelpers

variable {V : Type} [DecidableEq V]

theorem endpointLE_zero : (ObjRepT.zero : ObjRepT V d).EndpointLE 0 := by
  refine ⟨?_, ?_⟩
  · show ∑ p : Fin 0, ((Fin.elim0 p : ℚ) : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2
    simp
  · show ∑ p : Fin 0, ((Fin.elim0 p : ℚ) : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2
    simp

theorem bsum_f_eq (a b : ObjRepT V d) : (ObjRepT.bsum a b).f = Fin.append a.f b.f := rfl

theorem bsum_e_eq (a b : ObjRepT V d) : (ObjRepT.bsum a b).e = Fin.append a.e b.e := rfl

/-- **`EndpointLE` is additive under `bsum`** (mirrors `ObjRepT.agg_bsum`, `IntegT4Sum.lean:60`,
splitting the `Fin r` sum via `Fin.sum_univ_add`/`Fin.append_left`/`Fin.append_right`). -/
theorem endpointLE_bsum (a b : ObjRepT V d) (Ba Bb : ℝ) (ha0 : 0 ≤ Ba) (hb0 : 0 ≤ Bb)
    (ha : a.EndpointLE Ba) (hb : b.EndpointLE Bb) :
    (ObjRepT.bsum a b).EndpointLE (Ba + Bb) := by
  obtain ⟨haf, hae⟩ := ha
  obtain ⟨hbf, hbe⟩ := hb
  refine ⟨?_, ?_⟩
  · show ∑ p : Fin (a.r + b.r), ((Fin.append a.f b.f p : ℚ) : ℝ) ^ 2 ≤ (Ba + Bb) ^ 2
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    nlinarith
  · show ∑ p : Fin (a.r + b.r), ((Fin.append a.e b.e p : ℚ) : ℝ) ^ 2 ≤ (Ba + Bb) ^ 2
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    nlinarith

end EndpointHelpers

/-! ## `EndpointLE` of `kronObj` -/

section Kron

variable {V : Type} [DecidableEq V]

/-- **The squared endpoint of a Kronecker product factors**, `finProdFinEquiv`-reindexing the
sum over `Fin (o.r * τ.r)` into a double sum and applying `Finset.sum_mul_sum`
(COMPUTABLE-SIMPLIFIED.md §6 "the index matching of `finProdFinEquiv`"). -/
theorem kronObj_endpt_sq_le (τ : JTerm V d) (o : ObjRepT V d) (g : Fin o.r → ℚ) (w : Fin τ.r → ℚ)
    (Bo Bw : ℝ) (hg : ∑ p, ((g p : ℚ) : ℝ) ^ 2 ≤ Bo ^ 2)
    (hw : ∑ i, ((w i : ℚ) : ℝ) ^ 2 ≤ Bw ^ 2) :
    ∑ x : Fin (o.r * τ.r), (((g (finProdFinEquiv.symm x).1 * w (finProdFinEquiv.symm x).2 : ℚ)
      : ℝ)) ^ 2 ≤ (Bo * Bw) ^ 2 := by
  have e1 : ∑ x : Fin (o.r * τ.r),
      (((g (finProdFinEquiv.symm x).1 * w (finProdFinEquiv.symm x).2 : ℚ) : ℝ)) ^ 2 =
      ∑ pq : Fin o.r × Fin τ.r, (((g pq.1 * w pq.2 : ℚ) : ℝ)) ^ 2 := by
    rw [← finProdFinEquiv.sum_comp (fun x =>
      (((g (finProdFinEquiv.symm x).1 * w (finProdFinEquiv.symm x).2 : ℚ) : ℝ)) ^ 2)]
    refine Finset.sum_congr rfl fun pq _ => ?_
    simp
  rw [e1, Fintype.sum_prod_type]
  have e2 : ∑ p : Fin o.r, ∑ q : Fin τ.r, (((g p * w q : ℚ) : ℝ)) ^ 2 =
      (∑ p, ((g p : ℚ) : ℝ) ^ 2) * ∑ q, ((w q : ℚ) : ℝ) ^ 2 := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
  rw [e2]
  have hwnn : (0 : ℝ) ≤ ∑ q, ((w q : ℚ) : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ p, ((g p : ℚ) : ℝ) ^ 2) * ∑ q, ((w q : ℚ) : ℝ) ^ 2 ≤ Bo ^ 2 * Bw ^ 2 :=
        mul_le_mul hg hw hwnn (sq_nonneg Bo)
    _ = (Bo * Bw) ^ 2 := by ring

theorem kronObj_f_sq_le (τ : JTerm V d) (o : ObjRepT V d) (Bo Bu : ℝ)
    (hf : ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 ≤ Bo ^ 2) (hu : ∑ i, ((τ.uK i : ℚ) : ℝ) ^ 2 ≤ Bu ^ 2) :
    ∑ x, (((kronObj τ o).f x : ℚ) : ℝ) ^ 2 ≤ (Bo * Bu) ^ 2 :=
  kronObj_endpt_sq_le τ o o.f τ.uK Bo Bu hf hu

theorem kronObj_e_sq_le (τ : JTerm V d) (o : ObjRepT V d) (Bo Bv : ℝ)
    (he : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ Bo ^ 2) (hv : ∑ i, ((τ.vK i : ℚ) : ℝ) ^ 2 ≤ Bv ^ 2) :
    ∑ x, (((kronObj τ o).e x : ℚ) : ℝ) ^ 2 ≤ (Bo * Bv) ^ 2 :=
  kronObj_endpt_sq_le τ o o.e τ.vK Bo Bv he hv

end Kron

/-! ## `EndpointLE` of `contractQ` -/

section ContractQ

variable {V : Type} [DecidableEq V]

/-- **The per-term endpoint bound**: under `Contr`, CCP of `o` at `τ.h` and `EndpointLE 1` of
`o`, the contracted objective `contractQ τ o` (`ContactAsmDefs.lean:224`) has `EndpointLE 2`.
May assume CA-E1 `foldE_sq_le`, CA-C1 `layerCCP_kronObj` (`CONTACTASM-design.md` §4, §11,
§13 "CA-E2 may-assume list"). -/
theorem contractQ_endpointLE (HE1 : P_foldE_sq_le (d := d)) (HC1 : P_layerCCP_kronObj (d := d))
    (τ : JTerm V d) (hτ : τ.Contr) (o : ObjRepT V d) (ho : o.EndpointLE 1)
    (hccp : o.LayerCCP τ.h) : (contractQ τ o).EndpointLE 2 := by
  obtain ⟨hA, -, huK, hvK, hhUle, hhle⟩ := hτ
  obtain ⟨hof, hoe⟩ := ho
  have hofR : ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hof
  have hoeR : ∑ p, ((o.e p : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hoe
  have huKR : ∑ i, ((τ.uK i : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have : ∑ i, ((τ.uK i : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) := by exact_mod_cast huK
    simpa using this
  have hvKR : ∑ i, ((τ.vK i : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    have : ∑ i, ((τ.vK i : ℚ) : ℝ) ^ 2 ≤ (1 : ℝ) := by exact_mod_cast hvK
    simpa using this
  have hfK : ∑ x, (((kronObj τ o).f x : ℚ) : ℝ) ^ 2 ≤ (1 * 1 : ℝ) ^ 2 :=
    kronObj_f_sq_le τ o 1 1 hofR huKR
  have heK : ∑ x, (((kronObj τ o).e x : ℚ) : ℝ) ^ 2 ≤ (1 * 1 : ℝ) ^ 2 :=
    kronObj_e_sq_le τ o 1 1 hoeR hvKR
  unfold contractQ
  split_ifs with hfold
  · refine ⟨?_, ?_⟩
    · show ∑ x, (((kronObj τ o).f x : ℚ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2
      nlinarith
    · show ∑ y, (((kronObj τ o).foldE τ.hU y : ℚ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2
      have hj : τ.hU < τ.h := by omega
      have hkccp : (kronObj τ o).LayerCCP τ.h := HC1 τ hA o τ.h hccp
      have hfold1 := HE1 (kronObj τ o) τ.h τ.hU hj hkccp
      have hθ : (1 : ℝ) + 1 / ((τ.h : ℝ) + 1) ≤ 2 := by
        have hpos : (0 : ℝ) < (τ.h : ℝ) + 1 := by positivity
        have h2 : (1 : ℝ) / ((τ.h : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) τ.h]
        linarith
      have hθ0 : (0 : ℝ) ≤ 1 + 1 / ((τ.h : ℝ) + 1) := by positivity
      calc ∑ y, (((kronObj τ o).foldE τ.hU y : ℚ) : ℝ) ^ 2
          ≤ (1 + 1 / ((τ.h : ℝ) + 1)) ^ 2 * ∑ y, (((kronObj τ o).e y : ℚ) : ℝ) ^ 2 := hfold1
        _ ≤ 2 ^ 2 * (1 * 1 : ℝ) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hθ0 hθ 2) heK (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 2 := by ring
  · exact ⟨by nlinarith [hfK], by nlinarith [heK]⟩

end ContractQ

/-! ## `EndpointLE` of `jtermQ` -/

section JtermQ

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Endpoint bound of one term objective**, from CCP and `EndpointLE 1` of the CIT-N output at
its horizon. Mirrors `jtermQ_ccp` (`ContactAsmDefsNodes.lean:334`). May assume CA-E1, CA-C1
(via `contractQ_endpointLE`). -/
theorem jtermQ_endpointLE (HE1 : P_foldE_sq_le (d := d)) (HC1 : P_layerCCP_kronObj (d := d))
    (p : Prec) (P : DirectedProblem V d) (τE : JTermE V d) (η : ℚ) (hτ : τE.τ.Contr)
    (hc : (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η).LayerCCP τE.τ.h)
    (he : (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η).EndpointLE 1) :
    (jtermQ p P τE η).EndpointLE (2 + 2 * |(τE.τ.σ : ℝ)|) := by
  set o' := CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η with ho'
  obtain ⟨hcf, hce⟩ := contractQ_endpointLE HE1 HC1 τE.τ hτ o' he hc
  refine ⟨?_, ?_⟩
  · show ∑ x, (((contractQ τE.τ o').f x : ℚ) : ℝ) ^ 2 ≤ (2 + 2 * |(τE.τ.σ : ℝ)|) ^ 2
    nlinarith [abs_nonneg (τE.τ.σ : ℝ)]
  · show ∑ x, (((τE.τ.σ * (contractQ τE.τ o').e x : ℚ) : ℝ)) ^ 2 ≤
      (2 + 2 * |(τE.τ.σ : ℝ)|) ^ 2
    have heq : ∑ x, (((τE.τ.σ * (contractQ τE.τ o').e x : ℚ) : ℝ)) ^ 2 =
        (τE.τ.σ : ℝ) ^ 2 * ∑ x, (((contractQ τE.τ o').e x : ℚ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [heq]
    nlinarith [abs_nonneg (τE.τ.σ : ℝ), sq_abs (τE.τ.σ : ℝ)]

end JtermQ

/-! ## `EndpointLE` of `objSumL` -/

section ObjSum

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Endpoint bound of a block sum of term objectives**: sums the per-term bounds
`2 + 2|σ_i|` to `2·len + 2·sigTot`, by induction on the list (mirrors `objSumL_ccp`,
`ContactAsmDefsNodes.lean:325`). -/
theorem objSumL_map_endpointLE (p : Prec) (P : DirectedProblem V d) (η : ℚ) :
    ∀ ts : List (JTermE V d),
      (∀ τE ∈ ts, (jtermQ p P τE η).EndpointLE (2 + 2 * |(τE.τ.σ : ℝ)|)) →
      (objSumL (ts.map fun τE => jtermQ p P τE η)).EndpointLE
        (2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ))
  | [], _ => by
      have heq : (2 * (([] : List (JTermE V d)).length : ℝ) +
          2 * (sigTot ([] : List (JTermE V d)) : ℝ)) = 0 := by simp [sigTot]
      rw [List.map_nil, heq]
      simpa [objSumL] using (endpointLE_zero (V := V) (d := d))
  | τE :: ts, hb => by
      have h1 := hb τE List.mem_cons_self
      have h2 :=
        objSumL_map_endpointLE p P η ts fun τE' hτE' => hb τE' (List.mem_cons_of_mem _ hτE')
      have hnn1 : (0 : ℝ) ≤ 2 + 2 * |(τE.τ.σ : ℝ)| := by positivity
      have hnn2 : (0 : ℝ) ≤ 2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ) := by
        have hsr : (0 : ℝ) ≤ (sigTot ts : ℝ) := by exact_mod_cast sigTot_nonneg ts
        positivity
      have hstep := endpointLE_bsum (jtermQ p P τE η)
        (objSumL (ts.map fun τE => jtermQ p P τE η)) _ _ hnn1 hnn2 h1 h2
      have hc : objSumL ((τE :: ts).map fun τE => jtermQ p P τE η) =
          ObjRepT.bsum (jtermQ p P τE η) (objSumL (ts.map fun τE => jtermQ p P τE η)) := rfl
      rw [hc]
      have heq : 2 * (((τE :: ts).length : ℕ) : ℝ) + 2 * ((sigTot (τE :: ts) : ℚ) : ℝ) =
          (2 + 2 * |(τE.τ.σ : ℝ)|) + (2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ)) := by
        have hsig : sigTot (τE :: ts) = |τE.τ.σ| + sigTot ts := by
          unfold sigTot; simp [List.map_cons, List.sum_cons]
        rw [hsig, List.length_cons]
        push_cast [Rat.cast_abs]
        ring
      rw [heq]
      exact hstep

end ObjSum

/-! ## The polynomial bound -/

section PolyBound

/-- **The polynomial bound of the proof** (COMPUTABLE-SIMPLIFIED.md:607; §11 "`Σσ² ≤ (Σ|σ|)²`"):
for fixed `C₁`, `2·len + 2·(ρC₁+C₁) ≤ X ^ (C₁+4)` whenever `len ≤ Y^C₁`, `Y ≤ X` and `ρ+2 ≤ X`.
Pure `ℕ` arithmetic, `C₁` fixed before `X`. -/
theorem poly_bound_aux (X ρ C₁ len Y : ℕ) (hX2 : 2 ≤ X) (hρX : ρ + 2 ≤ X) (hYX : Y ≤ X)
    (hlen : len ≤ Y ^ C₁) : 2 * len + 2 * (ρ * C₁ + C₁) ≤ X ^ (C₁ + 4) := by
  have h1 : len ≤ X ^ C₁ := hlen.trans (Nat.pow_le_pow_left hYX C₁)
  have h1' : X ^ C₁ ≤ X ^ (C₁ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC1 : C₁ ≤ 2 ^ C₁ := (Nat.lt_two_pow_self (n := C₁)).le
  have h2pow : 2 * C₁ ≤ 2 ^ (C₁ + 1) := by
    have e : (2 : ℕ) ^ (C₁ + 1) = 2 * 2 ^ C₁ := by ring
    omega
  have hXsq : 2 * X ≤ X ^ 2 := by nlinarith
  have hXC1 : 2 ^ C₁ ≤ X ^ C₁ := Nat.pow_le_pow_left hX2 C₁
  have step : X * 2 ^ (C₁ + 1) ≤ X ^ (C₁ + 2) := by
    have e1 : X ^ (C₁ + 2) = X ^ 2 * X ^ C₁ := by ring
    have e2 : X * 2 ^ (C₁ + 1) = (2 * X) * 2 ^ C₁ := by ring
    rw [e1, e2]
    calc (2 * X) * 2 ^ C₁ ≤ X ^ 2 * 2 ^ C₁ := Nat.mul_le_mul_right _ hXsq
      _ ≤ X ^ 2 * X ^ C₁ := Nat.mul_le_mul_left _ hXC1
  have step2 : 2 * C₁ * X ≤ X * 2 ^ (C₁ + 1) := by
    calc 2 * C₁ * X = X * (2 * C₁) := by ring
      _ ≤ X * 2 ^ (C₁ + 1) := Nat.mul_le_mul_left _ h2pow
  have step3 : 2 * (ρ * C₁ + C₁) ≤ 2 * C₁ * X := by
    have hρ1 : ρ + 1 ≤ X := by omega
    calc 2 * (ρ * C₁ + C₁) = 2 * C₁ * (ρ + 1) := by ring
      _ ≤ 2 * C₁ * X := Nat.mul_le_mul_left _ hρ1
  have final2 : 2 * (ρ * C₁ + C₁) ≤ X ^ (C₁ + 2) := step3.trans (step2.trans step)
  have hlen2 : len ≤ X ^ (C₁ + 2) := h1.trans h1'
  have hsum : 2 * len + 2 * (ρ * C₁ + C₁) ≤ 2 * X ^ (C₁ + 2) + X ^ (C₁ + 2) := by omega
  have hX2sq : (3 : ℕ) ≤ X ^ 2 := by nlinarith
  have hdouble : 2 * X ^ (C₁ + 2) + X ^ (C₁ + 2) ≤ X ^ (C₁ + 4) := by
    have e3 : X ^ (C₁ + 4) = X ^ 2 * X ^ (C₁ + 2) := by ring
    have e4 : 2 * X ^ (C₁ + 2) + X ^ (C₁ + 2) = 3 * X ^ (C₁ + 2) := by ring
    rw [e3, e4]
    exact Nat.mul_le_mul_right _ hX2sq
  omega

end PolyBound

/-! ## CA-E2, assembled -/

section Main

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- **CA-E2 `compQ_endpoint`** (`ContactAsmNodes.lean:161`; COMPUTABLE-SIMPLIFIED.md:607;
learner.md:379 `c_t ≤ √#terms + θ_t Σ|σ_i|`): the endpoint bound of one component of `contactQE`,
proved as the implication from the corrected may-assume list CA-E1, CA-C1 (`CONTACTASM-design.md`
§13). -/
theorem compQ_endpoint_proof (HE1 : P_foldE_sq_le (d := d)) (HC1 : P_layerCCP_kronObj (d := d))
    (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt) (C₁ : ℕ) : ∃ G : ℕ,
  ∀ (p : Prec) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (sEs : (t : ℕ) → SuppEnum (tabs t)) (Lv : ℕ) (x : LPair V d Lv)
    (t : ℕ) (η : ℚ) (ρ : ℕ) (cmp : Bool) (K Ns mm B : ℕ), 0 < η →
    sigTot (termsE tab hd P tabs sEs x t cmp) ≤ (ρ : ℚ) * C₁ + C₁ →
    (termsE tab hd P tabs sEs x t cmp).length ≤ (Fintype.card V + x.1.size + x.2.size + 2) ^ C₁ →
    (∀ τE ∈ termsE tab hd P tabs sEs x t cmp, τE.τ.Contr ∧ τE.τ.hU = t ∧ ∀ η' : ℚ, 0 < η' →
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').LayerCCP τE.τ.h ∧
      (CITN.citN p V P τE.τ.tab τE.sE τE.τ.h η').EndpointLE 1) →
    (compQ tab hd p P tabs sEs x t η cmp).EndpointLE
      (((Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2) ^ G
        : ℕ) : ℝ) := by
  refine ⟨C₁ + 4, ?_⟩
  intro p V _ _ P tabs sEs Lv x t η ρ cmp K Ns mm B hη hsig hlen hτ
  set ts := termsE tab hd P tabs sEs x t cmp with hts
  have hS0 := sigTot_nonneg ts
  have hη' : 0 < η / (sigTot ts + 1) := div_pos hη (by linarith)
  have hbound : (objSumL (ts.map fun τE => jtermQ p P τE (η / (sigTot ts + 1)))).EndpointLE
      (2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ)) := by
    refine objSumL_map_endpointLE p P (η / (sigTot ts + 1)) ts fun τE hτE => ?_
    obtain ⟨hContr, -, hcit⟩ := hτ τE hτE
    obtain ⟨hCCP, hEnd⟩ := hcit _ hη'
    exact jtermQ_endpointLE HE1 HC1 p P τE _ hContr hCCP hEnd
  have hc : compQ tab hd p P tabs sEs x t η cmp =
      objSumL (ts.map fun τE => jtermQ p P τE (η / (sigTot ts + 1))) := rfl
  rw [hc]
  set X := Fintype.card V + tabW d K Ns mm B + x.1.size + x.2.size + ρ + Lv + t + ⌈η⁻¹⌉₊ + 2
    with hX
  set Y := Fintype.card V + x.1.size + x.2.size + 2 with hY
  have hX2 : 2 ≤ X := by omega
  have hρX : ρ + 2 ≤ X := by omega
  have hYX : Y ≤ X := by omega
  have harith : 2 * ts.length + 2 * (ρ * C₁ + C₁) ≤ X ^ (C₁ + 4) :=
    poly_bound_aux X ρ C₁ ts.length Y hX2 hρX hYX hlen
  have hfinal : 2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ) ≤ ((X ^ (C₁ + 4) : ℕ) : ℝ) := by
    have h1 : 2 * (ts.length : ℝ) + 2 * ((ρ : ℚ) * C₁ + C₁ : ℝ) ≤ ((X ^ (C₁ + 4) : ℕ) : ℝ) := by
      exact_mod_cast harith
    have h2 : (sigTot ts : ℝ) ≤ ((ρ : ℚ) * C₁ + C₁ : ℝ) := by exact_mod_cast hsig
    nlinarith
  have hnn1 : (0 : ℝ) ≤ 2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ) := by
    have hsr : (0 : ℝ) ≤ (sigTot ts : ℝ) := by exact_mod_cast hS0
    positivity
  have hnn2 : (0 : ℝ) ≤ ((X ^ (C₁ + 4) : ℕ) : ℝ) := by positivity
  have hfinalSq : (2 * (ts.length : ℝ) + 2 * (sigTot ts : ℝ)) ^ 2 ≤
      (((X ^ (C₁ + 4) : ℕ) : ℝ)) ^ 2 := by nlinarith [hfinal, hnn1, hnn2]
  obtain ⟨hbf, hbe⟩ := hbound
  exact ⟨hbf.trans hfinalSq, hbe.trans hfinalSq⟩

end Main

end CritFPTAS.ContactAsm
