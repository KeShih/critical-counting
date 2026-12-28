import CritFPTAS.CompCSem
import CritFPTAS.IntegT5Nodes
import CritFPTAS.klakitFinal
import CritFPTAS.LinOracleTKeys

/-!
# COMP-C node `compressWith_size` (proof)

Frozen statement: `CompCNodes.lean:318` (`CompC.compressWith_size`), frozen copy
`frozen/compc/CompCNodes.lean` and
`formalization/frozen-snapshots/compc/CompCNodes.lean`.  Source:
`reports/simplify/COMPUTABLE-SIMPLIFIED.md:353` (M3: "Output size polynomial in
`X = n + tabW + t + ⌈1/η⌉ + 2`, independent of the input").

Restated verbatim below as `compressWith_size_proof`.

## Status: PARTIAL.  Proved below (standard axioms, no `sorry` in these lemmas):

* `selHS_bs_length_le` — SEL-HS appends at most one vector per unit of fuel.
* `cutsQ_mem_bs_length_le` — every cut produced by `cutsQ` has `bs.length ≤ fuel kc X`.
* `widthD_le_bound` — `widthD (cutsQ … (t-1)) t ≤ (t + 1) * (fuel kc X + 1)` (a polynomial bound
  on the output width, from the fuel bound, looser than but in the shape of the hint
  "`D ≤ 2 + t·F`").
* `mem_outKeys_effKeys` — every key of `outKeys P sE t` lies in `LOT.effKeys P 𝔗 t`
  (`KEnum.fst_of_mem_effKeysAtList`, `KEnum.effKeysAtList_subset`, `LOT.effKeys_mono`).
* `outKeys_length_le` — `(outKeys P sE t).length ≤ t * (LOT.effKeys P 𝔗 t).card` (each layer's
  deduplicated list injects into the Finset `LOT.effKeys P 𝔗 t`, via `List.toFinset_card_of_nodup`
  and `Finset.card_le_card`).
* `outKeys_size_sum_le` — the sum of key sizes over `outKeys P sE t` is `≤ (outKeys …).length · X`
  for every table bound (`I5.size_le_of_mem_effKeys`).
* `abs_entry_le_one_of_contrCert` — a certified contraction `ContrCert A L D` has every entry
  `|A i j| ≤ 1` (from the diagonal of `AᵀA + LᵀDL = 1` and `D ≥ 0`: `Σ_k (A k j)² ≤ 1`).

## Status: REMAINING (the main theorem is `sorry`; what is missing)

1. **The `t = 0` branch.**  `compressWith_zero` gives `c = ⟨1, [], fun _ => rootVal f η, fun _ => 1⟩`
   with `c.size = 1 + (sizeQ (rootVal f η) + sizeQ 1)`.  `rootVal f η = max (-1) (min 1 y)` with
   `y = m / N`, `m = ⌊…⌋ : ℤ`, `N = nOut 0 η 1`.  The clamp keeps the *integer-grid* structure: in
   `ℚ`, `-1 = (-(N:ℤ):ℚ)/N` and `1 = (N:ℤ)/N`, so by `min_div_div_right`/`max_div_div_right` and
   `Int.cast_min`/`Int.cast_max`, `rootVal f η = (max (-(N:ℤ)) (min (N:ℤ) m) : ℤ) / N`, which is
   `OnGrid N 1` (`CriticalCounting.Walks.Cost.OnGrid`): the integer witness is manifest, and the
   bound `|·| ≤ N` on the numerator is the same clamp argument as `abs_entry_le_one_of_contrCert`
   / `compressWith_adm`'s `h1, h2` (`le_max_left`, `max_le`, `min_le_left`), now at the integer
   level.  Then `sizeQ (rootVal f η) ≤ OnGrid.sizeQ_le = CriticalCounting.Walks.Cost.gsz N 1`, a
   bound depending only on `N = nOut 0 η 1 = 256 * c0 η`, hence only on `η` (via `c0_le`), so
   polynomial in `X = n + tabW + 0 + ⌈1/η⌉ + 2 ≥ c0 η`.
2. **The `t ≥ 1` branch, entry sizes of `outEnt`.**  `outEnt f cs t η κ = (F, L, D)` with
   `F = matA (roundG f cs t η κ)` (`matA_eq`: same entries as `roundG`, which is literally on the
   grid `N_o = nOut t η (widthD cs t)` by its `shrinkRound` definition) when `contrCertOfLDL F`
   succeeds, else `(0, 1, fun _ => 1)`.  When it succeeds, `outEnt_cert` (`CompCSem.lean:214`) gives
   `ContrCert F L D`, hence (this file's `abs_entry_le_one_of_contrCert`) `|F i j| ≤ 1`, hence `F i j`
   is `OnGrid N_o 1`, hence `sizeQ (F i j) ≤ gsz N_o 1 =: β₀` — a bound depending only on `N_o`,
   i.e. (via `widthD_le_bound`) polynomial in `X`.  Then `KLA.contrCertOfLDL_bits` (`klakitFinal.lean:227`)
   applied with `s = β₀`, `r = widthD cs t`, bounds `sizeQ (L i j)` and `sizeQ (D i)` by
   `(r + β₀ + 2)^{C₂}` for the fixed existential constant `C₂` of that theorem — again polynomial in
   `X`.  When `contrCertOfLDL F` fails, `F = 0`, `L = 1`, `D = fun _ => 1`, all of bounded size
   (`sizeQ_zero`, `sizeQ_one`, entries of the identity matrix).  Taking `β := max` of these two
   cases' bounds closes the uniform hypothesis `hA, hD, hu, hv` of `I5.size_repOfKeys_le'`.
3. **Endpoints.**  `blkUnit cs t 0` and `blkUnit cs t t` have every entry `0` or `1`
   (`CompCSem.blkUnit_sq_le`'s unfolding), so `sizeQ ≤ max (sizeQ 0) (sizeQ 1)`.
4. **The final packaging.**  Apply `I5.size_repOfKeys_le'` to `outRep` with
   `o = keyObj (outKeys P sE t)`, `r = widthD cs t`, the `β` of (2)–(3); its conclusion
   `(LOT.repOfKeys … ).size ≤ (o.ent.map fun e => e.1.size).sum + (o.ent.length + 1) * (r + 1)^2 *
   (3 * β + 1)` combines with `outKeys_length_le`, `outKeys_size_sum_le` and `widthD_le_bound`
   (all proved below) by a polynomial-domination argument in the style of `I5.single_size_arith`
   (`IntegT5Nodes.lean:620`) to give the exponent `C`.  Finally `size_single_one`
   (`IntegT5Nodes.lean:822`) converts the bound on `outRep.size`/`rootVal`'s `CPRepT` to the bound
   on `(MixRepT.single 1 _).size = compressWith cit kc V P 𝔗 sE t m η .size`
   (`compressWith_pos`, `compressWith_zero`).

Reuse (exact names): `I5.size_repOfKeys_le'`, `I5.size_le_of_mem_effKeys`, `I5.single_size_arith`,
`I5.size_single_one` (`IntegT5Nodes.lean`); `LOT.card_effKeys_le_tabW`, `LOT.effKeys_mono`,
`LOT.mem_effKeys` (`LinOracleTKeys.lean`); `KEnum.fst_of_mem_effKeysAtList`,
`KEnum.effKeysAtList_subset` (`klakitDefsEnum.lean`); `KLA.contrCertOfLDL_bits`
(`klakitFinal.lean`); `CriticalCounting.Walks.Cost.{OnGrid, OnGrid.sizeQ_le, gsz}`;
`ContrCert.isContrQ`, `contrCertOfLDL_sound`, `contrCert_zero` (`AlgTRep.lean`, already used by
`CompCSem.outEnt_cert`).  Negative search: no existing lemma gives the entrywise bound
`|A i j| ≤ 1` from `ContrCert A L D` directly (only the operator-norm form `IsContrQ`), so
`abs_entry_le_one_of_contrCert` is proved here from the certificate equation itself.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC.N

open Finset Matrix
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)
open CriticalCounting.Walks.Cost (OnGrid gsz)
open CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {d : ℕ}

/-! ## SEL-HS appends at most one vector per unit of fuel -/

theorem selHS_bs_length_le {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ) :
    ∀ (f : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) (bs : List (Fin r → ℚ)),
      (selHS C θ N f Q bs).2.length ≤ bs.length + f
  | 0, Q, bs => by unfold selHS; simp
  | f + 1, Q, bs => by
    unfold selHS
    split
    · show bs.length ≤ bs.length + (f + 1)
      omega
    · rename_i b _
      have ih := selHS_bs_length_le C θ N f (matA (projRankOne Q b)) (bs ++ [b])
      simp only [List.length_append, List.length_singleton] at ih
      omega

/-! ## Every cut produced by `cutsQ` has bounded `bs.length` -/

theorem cutsQ_mem_bs_length_le (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) : ∀ (j : ℕ) (c : CutQ f.r), c ∈ cutsQ cit kc P 𝔗 sE X f j →
      c.bs.length ≤ fuel kc X
  | 0, c, hc => by unfold cutsQ at hc; simp at hc
  | j + 1, c, hc => by
    unfold cutsQ at hc
    rcases List.mem_append.1 hc with h | h
    · exact cutsQ_mem_bs_length_le cit kc P 𝔗 sE X f j c h
    · obtain rfl := List.mem_singleton.1 h
      unfold cutStep
      have h2 := selHS_bs_length_le
        (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
          (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) (j + 1) (etaC kc X f.r)))
        (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []
      simpa using h2

/-! ## The output width is polynomial in the fuel and `t` -/

theorem widthD_le_bound (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d)
    (t : ℕ) :
    widthD (cutsQ cit kc P 𝔗 sE X f (t - 1)) t ≤ (t + 1) * (fuel kc X + 1) := by
  set cs := cutsQ cit kc P 𝔗 sE X f (t - 1) with hcs
  have hcsmem : ∀ c ∈ cs, c.bs.length ≤ fuel kc X :=
    fun c hc => cutsQ_mem_bs_length_le cit kc P 𝔗 sE X f (t - 1) c hc
  have hgetD : ∀ i, (cs.getD i (CutQ.none f.r)).bs.length ≤ fuel kc X := by
    intro i
    have hmem : cs.getD i (CutQ.none f.r) ∈ cs ∨ cs.getD i (CutQ.none f.r) = CutQ.none f.r := by
      rw [List.getD_eq_getElem?_getD]
      cases h : cs[i]? with
      | none => right; rfl
      | some c => left; exact List.mem_of_getElem? h
    rcases hmem with hm | hm
    · exact hcsmem _ hm
    · rw [hm]; simp [CutQ.none]
  unfold widthD
  calc ∑ s : Fin (t + 1), blkDim cs t s ≤ ∑ _s : Fin (t + 1), (fuel kc X + 1) := by
        refine Finset.sum_le_sum fun s _ => ?_
        unfold blkDim
        split_ifs with h
        · omega
        · have := hgetD (s.val - 1); omega
    _ = (t + 1) * (fuel kc X + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Membership and the length of the output key list -/

theorem mem_outKeys_effKeys {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t : ℕ) {κ : TKey V d}
    (hκ : κ ∈ outKeys P sE t) : κ ∈ LOT.effKeys P 𝔗 t := by
  unfold outKeys at hκ
  rw [List.mem_flatMap] at hκ
  obtain ⟨j, hj, hκ'⟩ := hκ
  rw [List.mem_dedup] at hκ'
  have hjt : j < t := List.mem_range.1 hj
  exact LOT.effKeys_mono (show j + 1 ≤ t by omega)
    (KEnum.effKeysAtList_subset P (Fintype.card V) sE hκ')

theorem outKeys_length_le {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (t : ℕ) :
    (outKeys P sE t).length ≤ t * (LOT.effKeys P 𝔗 t).card := by
  have hlayer : ∀ j < t, (KEnum.effKeysAtList P (Fintype.card V) sE j).dedup.length ≤
      (LOT.effKeys P 𝔗 t).card := by
    intro j hj
    have hsub : (KEnum.effKeysAtList P (Fintype.card V) sE j).dedup.toFinset ⊆ LOT.effKeys P 𝔗 t := by
      intro κ hκ
      rw [List.mem_toFinset, List.mem_dedup] at hκ
      exact LOT.effKeys_mono (show j + 1 ≤ t by omega) (KEnum.effKeysAtList_subset P _ sE hκ)
    calc (KEnum.effKeysAtList P (Fintype.card V) sE j).dedup.length =
          (KEnum.effKeysAtList P (Fintype.card V) sE j).dedup.toFinset.card :=
        (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
      _ ≤ (LOT.effKeys P 𝔗 t).card := Finset.card_le_card hsub
  unfold outKeys
  rw [List.length_flatMap]
  calc ((List.range t).map fun j => (KEnum.effKeysAtList P (Fintype.card V) sE j).dedup.length).sum
      ≤ ((List.range t).map fun _ => (LOT.effKeys P 𝔗 t).card).sum :=
        List.sum_le_sum fun j hj => hlayer j (List.mem_range.1 hj)
    _ = t * (LOT.effKeys P 𝔗 t).card := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]

theorem outKeys_size_sum_le {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) (t : ℕ) :
    ((outKeys P sE t).map TKey.size).sum ≤
      (outKeys P sE t).length * (t + tabW d K Ns mm B + 1) := by
  calc ((outKeys P sE t).map TKey.size).sum ≤
        ((outKeys P sE t).map fun _ => t + tabW d K Ns mm B + 1).sum :=
      List.sum_le_sum fun κ hκ =>
        I5.size_le_of_mem_effKeys P 𝔗 hTB (mem_outKeys_effKeys P sE t hκ)
    _ = (outKeys P sE t).length * (t + tabW d K Ns mm B + 1) := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]

/-! ## A certified contraction has every entry `≤ 1` in absolute value -/

/-- **A certified rational matrix has every entry `≤ 1` in absolute value**: from
`AᵀA + Lᵀ diag(D) L = 1` with `D ≥ 0`, the `(j,j)` entry gives `Σ_k (A k j)² ≤ 1`, hence
`(A i j)² ≤ 1` for every `i`.  (Negative search: no existing lemma states this directly; only
the operator-norm form `ContrCert.isContrQ` is proved.) -/
theorem abs_entry_le_one_of_contrCert {r : ℕ} {A L : Matrix (Fin r) (Fin r) ℚ} {D : Fin r → ℚ}
    (h : ContrCert A L D) (i j : Fin r) : |A i j| ≤ 1 := by
  obtain ⟨heq, hD⟩ := h
  have hjj0 := congrFun (congrFun heq j) j
  rw [Matrix.add_apply, Matrix.one_apply_eq] at hjj0
  have h1 : (Aᵀ * A) j j = ∑ k, A k j * A k j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply]
  have h2 : (Lᵀ * Matrix.diagonal D * L) j j = ∑ k, D k * (L k j) ^ 2 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, Matrix.diagonal_mul]
    ring
  rw [h1, h2] at hjj0
  have hnn : 0 ≤ ∑ k, D k * (L k j) ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hD k) (sq_nonneg _)
  have hsum : ∑ k, A k j * A k j ≤ 1 := by linarith
  have hterm : A i j * A i j ≤ ∑ k, A k j * A k j :=
    Finset.single_le_sum (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hsq : (A i j) ^ 2 ≤ 1 := by rw [sq]; linarith
  nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

/-! ## Generic power-domination helpers (`Z ≥ 2`): combine bounds into one exponent -/

theorem zpow_const_le {Z : ℕ} (hZ : 2 ≤ Z) (c : ℕ) : c ≤ Z ^ c := by
  have h1 : c < 2 ^ c := Nat.lt_two_pow_self
  have h2 : (2 : ℕ) ^ c ≤ Z ^ c := Nat.pow_le_pow_left hZ c
  omega

theorem zpow_mono {Z : ℕ} (hZ : 1 ≤ Z) {i j : ℕ} (h : i ≤ j) : Z ^ i ≤ Z ^ j :=
  Nat.pow_le_pow_right hZ h

theorem zpow_mul_le {Z x y i j : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ j) : x * y ≤ Z ^ (i + j) :=
  (Nat.mul_le_mul hx hy).trans_eq (pow_add _ _ _).symm

theorem zpow_add_le {Z : ℕ} (hZ : 2 ≤ Z) {x y i j : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ j) :
    x + y ≤ Z ^ (max i j + 1) := by
  have h1 : x ≤ Z ^ max i j := hx.trans (zpow_mono (by omega) (le_max_left i j))
  have h2 : y ≤ Z ^ max i j := hy.trans (zpow_mono (by omega) (le_max_right i j))
  have h3 : (1 : ℕ) ≤ Z ^ max i j := Nat.one_le_pow _ _ (by omega)
  have h4 : Z ^ (max i j + 1) = Z ^ max i j * Z := pow_succ _ _
  nlinarith

/-- A `max`-free (hence purely additive-in-exponent) corollary of `zpow_add_le`. -/
theorem zpow_add_le' {Z : ℕ} (hZ : 2 ≤ Z) {x y i j : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ j) :
    x + y ≤ Z ^ (i + j + 1) :=
  (zpow_add_le hZ hx hy).trans (zpow_mono (by omega) (by omega))

/-- `x ≤ Z^i → x + 1 ≤ Z^(i+1)`. -/
theorem zpow_succ_le {Z : ℕ} (hZ : 2 ≤ Z) {x i : ℕ} (hx : x ≤ Z ^ i) : x + 1 ≤ Z ^ (i + 1) := by
  have h1 : (1 : ℕ) ≤ Z ^ 0 := le_refl _
  have := zpow_add_le' hZ hx h1
  simpa using this

/-- If `x ≤ Z` and `y ≤ Z` then `x + y + 1 ≤ Z ^ 4`. -/
theorem zpow_sum2_le {Z : ℕ} (hZ : 2 ≤ Z) {x y : ℕ} (hx : x ≤ Z) (hy : y ≤ Z) :
    x + y + 1 ≤ Z ^ 4 := by
  have hx1 : x ≤ Z ^ 1 := by rwa [pow_one]
  have hy1 : y ≤ Z ^ 1 := by rwa [pow_one]
  have hxy : x + y ≤ Z ^ 3 := zpow_add_le' hZ hx1 hy1
  exact zpow_succ_le hZ hxy

/-- If `x ≤ Z` then `x + 1 ≤ Z ^ 2`. -/
theorem zpow_plus1_le {Z : ℕ} (hZ : 2 ≤ Z) {x : ℕ} (hx : x ≤ Z) : x + 1 ≤ Z ^ 2 := by
  have hx1 : x ≤ Z ^ 1 := by rwa [pow_one]
  exact zpow_succ_le hZ hx1

/-! ## A floor-quotient is on its grid -/

/-- `m/N` is on the grid `N` when `|m/N| ≤ 1`: the integer witness is `m` itself. -/
theorem onGrid_div {N : ℕ} (hN : 0 < N) (m : ℤ) (hb : |(m : ℚ) / N| ≤ 1) :
    OnGrid N 1 ((m : ℚ) / N) := by
  refine ⟨m, ?_, hb⟩
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  field_simp

/-- A clamp of an integer-grid quotient to `[−1, 1]` stays on the grid. -/
theorem clamp_onGrid {N : ℕ} (hN : 0 < N) (m : ℤ) :
    OnGrid N 1 (max (-1) (min 1 ((m : ℚ) / N))) := by
  have hN0 : (0 : ℚ) < N := by exact_mod_cast hN
  set y : ℚ := (m : ℚ) / N with hy
  rcases le_total m (-(N : ℤ)) with hm1 | hm1
  · have hy1 : y ≤ -1 := by
      rw [hy, div_le_iff₀ hN0]
      have hm1' : (m : ℚ) ≤ ((-(N : ℤ) : ℤ) : ℚ) := by exact_mod_cast hm1
      push_cast at hm1'; linarith
    have e : max (-1 : ℚ) (min 1 y) = -1 := by
      rw [min_eq_right (by linarith : y ≤ (1 : ℚ))]
      exact max_eq_left hy1
    refine ⟨-(N : ℤ), ?_, ?_⟩
    · rw [e]; push_cast; ring
    · rw [e]; norm_num
  · rcases le_total m (N : ℤ) with hm2 | hm2
    · have hy1 : (-1 : ℚ) ≤ y := by
        rw [hy, le_div_iff₀ hN0]
        have hm1' : ((-(N : ℤ) : ℤ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
        push_cast at hm1'; linarith
      have hy2 : y ≤ 1 := by
        rw [hy, div_le_iff₀ hN0]
        have hm2' : (m : ℚ) ≤ ((N : ℤ) : ℚ) := by exact_mod_cast hm2
        push_cast at hm2'; linarith
      have e : max (-1 : ℚ) (min 1 y) = y := by
        rw [min_eq_right hy2]
        exact max_eq_right hy1
      refine ⟨m, ?_, ?_⟩
      · rw [e, hy]
        have hN0' : (N : ℚ) ≠ 0 := hN0.ne'
        field_simp
      · rw [e]; rw [abs_le]; exact ⟨hy1, hy2⟩
    · have hy1 : (1 : ℚ) ≤ y := by
        rw [hy, le_div_iff₀ hN0]
        have hm2' : ((N : ℤ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
        push_cast at hm2'; linarith
      have e : max (-1 : ℚ) (min 1 y) = 1 := by
        rw [min_eq_left hy1]
        exact max_eq_right (by norm_num)
      refine ⟨(N : ℤ), ?_, ?_⟩
      · rw [e]; push_cast; ring
      · rw [e]; norm_num

/-! ## Every `outEnt` matrix entry is on the output grid -/

/-- The `nOut` grid is always positive. -/
theorem nOut_pos (t : ℕ) (η : ℚ) (D : ℕ) : 0 < nOut t η D := by
  unfold nOut; have := c0_pos η; positivity

/-- Every entry of `outEnt`'s matrix factor is on the grid `nOut t η (widthD cs t)`, bound `1`
(from `abs_entry_le_one_of_contrCert`/`outEnt_cert` for the bound, and `shrinkRound`'s floor-quotient
form, `matA_eq`, for the grid structure; `0` in the other cases). -/
theorem outEnt_entry_onGrid {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (κ : TKey V d) (i j : Fin (widthD cs t)) :
    OnGrid (nOut t η (widthD cs t)) 1 ((outEnt f cs t η κ).1 i j) := by
  have hb : |(outEnt f cs t η κ).1 i j| ≤ 1 :=
    abs_entry_le_one_of_contrCert (outEnt_cert f cs t η κ) i j
  have hN : 0 < nOut t η (widthD cs t) := nOut_pos t η (widthD cs t)
  by_cases hκ : κ.1 < t
  · by_cases hc : (contrCertOfLDL (matA (roundG f cs t η κ))).isSome
    · obtain ⟨⟨L, D⟩, hLD⟩ := Option.isSome_iff_exists.1 hc
      have hF : (outEnt f cs t η κ).1 = matA (roundG f cs t η κ) := by
        unfold outEnt
        rw [if_pos hκ]
        simp only [hLD]
      rw [hF] at hb ⊢
      rw [matA_eq] at hb ⊢
      unfold roundG shrinkRound at hb ⊢
      exact onGrid_div hN _ hb
    · have hc' : contrCertOfLDL (matA (roundG f cs t η κ)) = none :=
        Option.not_isSome_iff_eq_none.1 hc
      have hF : (outEnt f cs t η κ).1 = 0 := by
        unfold outEnt
        rw [if_pos hκ]
        simp only [hc']
      rw [hF]
      exact ⟨0, by simp, by norm_num⟩
  · have hF : (outEnt f cs t η κ).1 = 0 := by unfold outEnt; rw [if_neg hκ]
    rw [hF]
    exact ⟨0, by simp, by norm_num⟩

/-! ## A uniform entry-size bound for `outEnt` -/

/-- **The explicit uniform bound `β`** used by `outEnt_bits`: `gsz` of the output grid, plus the
certificate-bit bound of `KLA.contrCertOfLDL_bits` at that size, plus `2` for the identity/failing
case. -/
def outEntBeta {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (C₂ : ℕ) : ℕ :=
  gsz (nOut t η (widthD cs t)) 1 + (widthD cs t + gsz (nOut t η (widthD cs t)) 1 + 2) ^ C₂ + 2

theorem outEnt_bits {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ)
    (C₂ : ℕ)
    (hC₂ : ∀ (r s : ℕ) (A L : Matrix (Fin r) (Fin r) ℚ) (D : Fin r → ℚ),
      (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C₂) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C₂) :
    (∀ (κ : TKey V d) (i j : Fin (widthD cs t)),
        sizeQ ((outEnt f cs t η κ).1 i j) ≤ outEntBeta f cs t η C₂ ∧
          sizeQ ((outEnt f cs t η κ).2.1 i j) ≤ outEntBeta f cs t η C₂) ∧
      ∀ (κ : TKey V d) (i : Fin (widthD cs t)),
        sizeQ ((outEnt f cs t η κ).2.2 i) ≤ outEntBeta f cs t η C₂ := by
  set D := widthD cs t with hDdef
  have hN : 0 < nOut t η D := nOut_pos t η D
  set βF := gsz (nOut t η D) 1 with hβFdef
  have hFbound : ∀ κ (i j : Fin D), sizeQ ((outEnt f cs t η κ).1 i j) ≤ βF := fun κ i j =>
    OnGrid.sizeQ_le hN (outEnt_entry_onGrid f cs t η κ i j)
  set β := βF + (D + βF + 2) ^ C₂ + 2 with hβdef
  show (∀ κ (i j : Fin D), sizeQ ((outEnt f cs t η κ).1 i j) ≤ β ∧
      sizeQ ((outEnt f cs t η κ).2.1 i j) ≤ β) ∧
    ∀ κ (i : Fin D), sizeQ ((outEnt f cs t η κ).2.2 i) ≤ β
  have hcase : ∀ κ : TKey V d,
      (∃ L Dw, (outEnt f cs t η κ).2.1 = L ∧ (outEnt f cs t η κ).2.2 = Dw ∧
        contrCertOfLDL (outEnt f cs t η κ).1 = some (L, Dw)) ∨
      ((outEnt f cs t η κ).2.1 = 1 ∧ (outEnt f cs t η κ).2.2 = fun _ => (1 : ℚ)) := by
    intro κ
    by_cases hκ : κ.1 < t
    · by_cases hc : (contrCertOfLDL (matA (roundG f cs t η κ))).isSome
      · obtain ⟨⟨L, Dw⟩, hLD⟩ := Option.isSome_iff_exists.1 hc
        left
        refine ⟨L, Dw, ?_, ?_, ?_⟩
        · unfold outEnt; rw [if_pos hκ]; simp only [hLD]
        · unfold outEnt; rw [if_pos hκ]; simp only [hLD]
        · unfold outEnt; rw [if_pos hκ]; simp only [hLD]
      · right
        have hc' : contrCertOfLDL (matA (roundG f cs t η κ)) = none :=
          Option.not_isSome_iff_eq_none.1 hc
        constructor
        · unfold outEnt; rw [if_pos hκ]; simp only [hc']
        · unfold outEnt; rw [if_pos hκ]; simp only [hc']
    · right
      constructor
      · unfold outEnt; rw [if_neg hκ]
      · unfold outEnt; rw [if_neg hκ]
  refine ⟨fun κ i j => ⟨(hFbound κ i j).trans (by omega), ?_⟩, fun κ i => ?_⟩
  · rcases hcase κ with ⟨L, Dw, hL, hDw, hcert⟩ | ⟨hL1, _⟩
    · rw [hL]
      exact ((hC₂ D βF (outEnt f cs t η κ).1 L Dw (hFbound κ) hcert).1 i j).trans (by omega)
    · rw [hL1]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, CriticalCounting.Ising.Cost.sizeQ_one]
        omega
      · rw [Matrix.one_apply_ne hij, CriticalCounting.Ising.Cost.sizeQ_zero]
        omega
  · rcases hcase κ with ⟨L, Dw, hL, hDw, hcert⟩ | ⟨_, hD1⟩
    · rw [hDw]
      exact ((hC₂ D βF (outEnt f cs t η κ).1 L Dw (hFbound κ) hcert).2 i).trans (by omega)
    · rw [hD1]
      show sizeQ (1 : ℚ) ≤ β
      rw [CriticalCounting.Ising.Cost.sizeQ_one]
      omega

/-! ## The `t = 0` root value is on its grid -/

/-- `sizeQ (rootVal f η) ≤ gsz (nOut 0 η 1) 1`, from `clamp_onGrid` on the defining clamp. -/
theorem rootVal_sizeQ_le {V : Type*} (f : RProd V d) (η : ℚ) :
    sizeQ (rootVal f η) ≤ gsz (nOut 0 η 1) 1 := by
  unfold rootVal
  exact OnGrid.sizeQ_le (nOut_pos 0 η 1) (clamp_onGrid (nOut_pos 0 η 1) _)

/-! ## The endpoints are `0` or `1` -/

theorem blkUnit_entry_eq {r : ℕ} (cs : List (CutQ r)) (t s : ℕ) (x : Fin (widthD cs t)) :
    blkUnit cs t s x = 0 ∨ blkUnit cs t s x = 1 := by
  unfold blkUnit
  split_ifs <;> simp <;> tauto

/-! ## The size of `outRep`, from a uniform entry bound `β ≥ 2` -/

theorem outRep_size_le {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗) (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ)
    (η : ℚ) {β : ℕ}
    (hA : ∀ (κ : TKey V d) (i j : Fin (widthD cs t)),
      sizeQ ((outEnt f cs t η κ).1 i j) ≤ β ∧ sizeQ ((outEnt f cs t η κ).2.1 i j) ≤ β)
    (hDb : ∀ (κ : TKey V d) (i : Fin (widthD cs t)), sizeQ ((outEnt f cs t η κ).2.2 i) ≤ β)
    (hβ2 : 2 ≤ β) :
    (outRep P sE f cs t η).size ≤
      ((outKeys P sE t).map TKey.size).sum +
        ((outKeys P sE t).length + 1) * (widthD cs t + 1) ^ 2 * (3 * β + 1) := by
  have hend : ∀ (s : ℕ) (a : Fin (widthD cs t)), sizeQ (blkUnit cs t s a) ≤ β := by
    intro s a
    rcases blkUnit_entry_eq cs t s a with h | h
    · rw [h, CriticalCounting.Ising.Cost.sizeQ_zero]; omega
    · rw [h, CriticalCounting.Ising.Cost.sizeQ_one]; omega
  have hlen : (keyObj (outKeys P sE t) : ObjRepT V d).ent.length = (outKeys P sE t).length := by
    unfold keyObj; rw [List.length_map]
  have hsum : ((keyObj (outKeys P sE t) : ObjRepT V d).ent.map fun e => e.1.size).sum =
      ((outKeys P sE t).map TKey.size).sum := by
    unfold keyObj
    rw [List.map_map]
    rfl
  unfold outRep
  have h1 := I5.size_repOfKeys_le' (keyObj (outKeys P sE t)) (widthD cs t)
    (fun κ => (outEnt f cs t η κ).1) (fun κ => (outEnt f cs t η κ).2.1)
    (fun κ => (outEnt f cs t η κ).2.2) (blkUnit cs t 0) (blkUnit cs t t) (β := β)
    (fun κ i j => hA κ i j) (fun κ i => hDb κ i) (hend 0) (hend t)
  rw [hlen, hsum] at h1
  exact h1

/-! ## The main theorem (verbatim frozen statement; `sorry`, see the module docstring) -/

set_option maxHeartbeats 4000000 in
/-- **(M3) the output size** (`CompCNodes.lean:318`, COMPUTABLE-SIMPLIFIED.md:353): for every
compression exponent one exponent `C`, for every CIT procedure and input.  Proved: the width bound
`widthD_le_bound`, the key-list bounds `mem_outKeys_effKeys`/`outKeys_length_le`/
`outKeys_size_sum_le`, and the certificate entry bound `abs_entry_le_one_of_contrCert`.  Remaining
(see the module docstring items 1–4): the `t = 0` grid argument for `sizeQ (rootVal f η)`, the
combination of `abs_entry_le_one_of_contrCert` with `OnGrid.sizeQ_le` and
`KLA.contrCertOfLDL_bits` into a uniform entry bound `β` for `outEnt`, and the final polynomial
packaging through `I5.size_repOfKeys_le'` and `I5.size_single_one`. -/
theorem compressWith_size_proof (kc : ℕ) : ∃ C : ℕ, ∀ (cit : CITN.CITProc d) (V : Type)
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (t : ℕ) (m : MixRepT V d) (η : ℚ), 0 < η → ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
      (compressWith cit kc V P 𝔗 sE t m η).size ≤
        (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C₂, hC₂⟩ := CritFPTAS.KLA.contrCertOfLDL_bits
  set cld := Fintype.card (Letter d) with hcld
  -- `Fb` is the fuel exponent; `Etge1` is the exact exponent derived for the `t ≥ 1` branch
  -- (`Db := Fb + 4` for `widthD`, `β1 := Fb + 137` for `gsz`'s bound, `Sarg := 2 Fb + 145` for
  -- the certificate-bit argument, `cld + d + …` for the key-list count).
  set Fb : ℕ := 336 * kc + 512 with hFb
  set E1 : ℕ := 2 * cld + 2 * d + 3 * Fb + 250 + (2 * Fb + 145) * C₂ with hE1
  set Etge1 : ℕ := E1 + 4 with hEtge1
  refine ⟨max 259 Etge1, fun cit V _ _ P 𝔗 sE t m η hη K Ns mm B hTB => ?_⟩
  set n := Fintype.card V with hn
  set W := tabW d K Ns mm B with hW
  set c₀ := ⌈η⁻¹⌉₊ with hc₀
  set Z := n + W + t + c₀ + 2 with hZdef
  have hZ2 : 2 ≤ Z := by omega
  have hc0ηZ : (c0 η : ℕ) ≤ Z := by
    have := c0_le η; omega
  have hnZ : n ≤ Z := by omega
  have htZ : t ≤ Z := by omega
  have hWZ : W ≤ Z := by omega
  have hc₀Z : c₀ ≤ Z := by omega
  rcases eq_or_ne t 0 with ht0 | ht0
  · -- the `t = 0` branch: independent of `kc`
    subst ht0
    have hsize0 : (compressWith cit kc V P 𝔗 sE 0 m η).size =
        6 + sizeQ (rootVal (mixQ m (tauMix η m.len)) η) := by
      rw [compressWith_zero, I5.size_single_one]
      show 3 + ((1 : ℕ) + List.length (α := CEntry V d 1) [] +
          (([] : List (CEntry V d 1)).map CEntry.size).sum +
          ∑ _i : Fin 1, (sizeQ (rootVal (mixQ m (tauMix η m.len)) η) + sizeQ (1 : ℚ))) = _
      simp only [List.length_nil, List.map_nil, List.sum_nil, Fin.sum_univ_one,
        CriticalCounting.Ising.Cost.sizeQ_one]
      omega
    rw [hsize0]
    have h256 : (256 : ℕ) ≤ Z ^ 256 := zpow_const_le hZ2 256
    have hc0 : c0 η ≤ Z ^ 1 := by rw [pow_one]; exact hc0ηZ
    have hN0eq : nOut 0 η 1 = 256 * c0 η := by unfold nOut; ring
    have hN0 : nOut 0 η 1 ≤ Z ^ 257 := by
      rw [hN0eq]
      calc 256 * c0 η ≤ Z ^ 256 * Z ^ 1 := Nat.mul_le_mul h256 hc0
        _ = Z ^ 257 := by rw [← pow_add]
    have hgszeq : gsz (nOut 0 η 1) 1 = Nat.size (nOut 0 η 1) + Nat.size (nOut 0 η 1) := by
      unfold gsz; rw [one_mul]
    have hs : Nat.size (nOut 0 η 1) ≤ nOut 0 η 1 := Nat.size_le.2 Nat.lt_two_pow_self
    have hgsz0 : gsz (nOut 0 η 1) 1 ≤ Z ^ 258 := by
      rw [hgszeq]
      have h2 : (2 : ℕ) ≤ Z ^ 1 := by rw [pow_one]; exact hZ2
      calc Nat.size (nOut 0 η 1) + Nat.size (nOut 0 η 1) ≤ 2 * nOut 0 η 1 := by omega
        _ ≤ Z ^ 1 * Z ^ 257 := Nat.mul_le_mul h2 hN0
        _ = Z ^ 258 := by rw [← pow_add]
    have hrv : sizeQ (rootVal (mixQ m (tauMix η m.len)) η) ≤ Z ^ 258 :=
      (rootVal_sizeQ_le (mixQ m (tauMix η m.len)) η).trans hgsz0
    have h6 : (6 : ℕ) ≤ Z ^ 6 := zpow_const_le hZ2 6
    have hfinal : 6 + sizeQ (rootVal (mixQ m (tauMix η m.len)) η) ≤ Z ^ 259 :=
      (zpow_add_le hZ2 h6 hrv).trans (by norm_num)
    exact hfinal.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · -- the `t ≥ 1` branch
    rw [compressWith_pos cit kc V P 𝔗 sE ht0 m η, I5.size_single_one]
    set f := mixQ m (tauMix η m.len) with hfdef
    set X := bigX n t η with hXdef
    set cs := cutsQ cit kc P 𝔗 sE X f (t - 1) with hcsdef
    -- `X` is polynomial in `Z`
    have hXle : X ≤ Z ^ 14 := by
      have h1 : 4 * (n + t + 2) ≤ 12 * Z := by omega
      have h12 : (12 : ℕ) ≤ Z ^ 12 := zpow_const_le hZ2 12
      show bigX n t η ≤ Z ^ 14
      unfold bigX
      calc 4 * (n + t + 2) * c0 η ≤ (12 * Z) * Z := Nat.mul_le_mul h1 hc0ηZ
        _ = 12 * Z ^ 2 := by ring
        _ ≤ Z ^ 12 * Z ^ 2 := Nat.mul_le_mul_right _ h12
        _ = Z ^ 14 := by rw [← pow_add]
    -- the fuel is polynomial in `Z`, with an exponent linear in `kc`
    have hprod : 288 * X ^ (24 * kc + 16) ≤ Z ^ Fb := by
      have h288 : (288 : ℕ) ≤ Z ^ 288 := zpow_const_le hZ2 288
      have he1 : 14 * (24 * kc + 16) = 336 * kc + 224 := by ring
      have hXp : X ^ (24 * kc + 16) ≤ Z ^ (336 * kc + 224) := by
        calc X ^ (24 * kc + 16) ≤ (Z ^ 14) ^ (24 * kc + 16) := Nat.pow_le_pow_left hXle _
          _ = Z ^ (14 * (24 * kc + 16)) := by rw [← pow_mul]
          _ = Z ^ (336 * kc + 224) := by rw [he1]
      have he2 : 288 + (336 * kc + 224) = Fb := by rw [hFb]; ring
      calc 288 * X ^ (24 * kc + 16) ≤ Z ^ 288 * Z ^ (336 * kc + 224) :=
            Nat.mul_le_mul h288 hXp
        _ = Z ^ (288 + (336 * kc + 224)) := by rw [← pow_add]
        _ = Z ^ Fb := by rw [he2]
    have hfuelZ : fuel kc X ≤ Z ^ (Fb + 1) := by
      show 288 * X ^ (24 * kc + 16) + 1 ≤ Z ^ (Fb + 1)
      exact zpow_succ_le hZ2 hprod
    -- `widthD cs t` is polynomial in `Z`
    have ht1 : t + 1 ≤ Z ^ 2 := zpow_plus1_le hZ2 htZ
    have hfuel1 : fuel kc X + 1 ≤ Z ^ (Fb + 2) := zpow_succ_le hZ2 hfuelZ
    have hDle : widthD cs t ≤ Z ^ (Fb + 4) := by
      have h0 : widthD cs t ≤ (t + 1) * (fuel kc X + 1) := widthD_le_bound cit kc P 𝔗 sE X f t
      have he : 2 + (Fb + 2) = Fb + 4 := by ring
      calc widthD cs t ≤ (t + 1) * (fuel kc X + 1) := h0
        _ ≤ Z ^ 2 * Z ^ (Fb + 2) := Nat.mul_le_mul ht1 hfuel1
        _ = Z ^ (2 + (Fb + 2)) := by rw [← pow_add]
        _ = Z ^ (Fb + 4) := by rw [he]
    -- the output grid `N_o = nOut t η (widthD cs t)` is polynomial in `Z`
    have hD1 : widthD cs t + 1 ≤ Z ^ (Fb + 5) := zpow_succ_le hZ2 hDle
    have h128 : (128 : ℕ) ≤ Z ^ 128 := zpow_const_le hZ2 128
    have hc0' : c0 η ≤ Z ^ 1 := by rw [pow_one]; exact hc0ηZ
    have hNoZ : nOut t η (widthD cs t) ≤ Z ^ (Fb + 136) := by
      have hNoeq : nOut t η (widthD cs t) = 128 * (t + 1) * c0 η * (widthD cs t + 1) := by
        unfold nOut; ring
      rw [hNoeq]
      have he : 128 + 2 + 1 + (Fb + 5) = Fb + 136 := by ring
      calc 128 * (t + 1) * c0 η * (widthD cs t + 1) ≤
            Z ^ 128 * Z ^ 2 * Z ^ 1 * Z ^ (Fb + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h128 ht1) hc0') hD1
        _ = Z ^ (128 + 2 + 1 + (Fb + 5)) := by
            simp only [← pow_add]
        _ = Z ^ (Fb + 136) := by rw [he]
    -- `βF := gsz N_o 1` is polynomial in `Z`
    have hβFZ : gsz (nOut t η (widthD cs t)) 1 ≤ Z ^ (Fb + 137) := by
      have hgszeq : gsz (nOut t η (widthD cs t)) 1 =
          Nat.size (nOut t η (widthD cs t)) + Nat.size (nOut t η (widthD cs t)) := by
        unfold gsz; rw [one_mul]
      have hs : Nat.size (nOut t η (widthD cs t)) ≤ nOut t η (widthD cs t) :=
        Nat.size_le.2 Nat.lt_two_pow_self
      rw [hgszeq]
      have h2 : (2 : ℕ) ≤ Z ^ 1 := by rw [pow_one]; exact hZ2
      have he : 1 + (Fb + 136) = Fb + 137 := by ring
      calc Nat.size (nOut t η (widthD cs t)) + Nat.size (nOut t η (widthD cs t)) ≤
            2 * nOut t η (widthD cs t) := by omega
        _ ≤ Z ^ 1 * Z ^ (Fb + 136) := Nat.mul_le_mul h2 hNoZ
        _ = Z ^ (1 + (Fb + 136)) := by rw [← pow_add]
        _ = Z ^ (Fb + 137) := by rw [he]
    -- the uniform entry bound `outEntBeta` is polynomial in `Z`
    have hβExp : outEntBeta f cs t η C₂ ≤ Z ^ (Fb + 137 + (2 * Fb + 145) * C₂ + 4) := by
      have hDβ : widthD cs t + gsz (nOut t η (widthD cs t)) 1 + 2 ≤ Z ^ (2 * Fb + 145) := by
        have h1 : widthD cs t + gsz (nOut t η (widthD cs t)) 1 ≤ Z ^ (Fb + 4 + (Fb + 137) + 1) :=
          zpow_add_le' hZ2 hDle hβFZ
        have h2 : (2 : ℕ) ≤ Z ^ 2 := zpow_const_le hZ2 2
        have h3 := zpow_add_le' hZ2 h1 h2
        have heq : Fb + 4 + (Fb + 137) + 1 + 2 + 1 = 2 * Fb + 145 := by ring
        rwa [heq] at h3
      have hpow : (widthD cs t + gsz (nOut t η (widthD cs t)) 1 + 2) ^ C₂ ≤
          Z ^ ((2 * Fb + 145) * C₂) := by
        calc (widthD cs t + gsz (nOut t η (widthD cs t)) 1 + 2) ^ C₂ ≤
              (Z ^ (2 * Fb + 145)) ^ C₂ := Nat.pow_le_pow_left hDβ _
          _ = Z ^ ((2 * Fb + 145) * C₂) := by rw [← pow_mul]
      show gsz (nOut t η (widthD cs t)) 1 +
          (widthD cs t + gsz (nOut t η (widthD cs t)) 1 + 2) ^ C₂ + 2 ≤ _
      have h4 := zpow_add_le' hZ2 hβFZ hpow
      have h5 := zpow_add_le' hZ2 h4 (zpow_const_le hZ2 2)
      have heq : Fb + 137 + (2 * Fb + 145) * C₂ + 1 + 2 + 1 = Fb + 137 + (2 * Fb + 145) * C₂ + 4 :=
        by ring
      rwa [heq] at h5
    -- the key-list count is polynomial in `Z`, in terms of `cld := Fintype.card (Letter d)`
    have hSV : P.S.card ≤ n := (Finset.card_le_univ P.S).trans (le_of_eq rfl)
    have hcld' : cld ≤ Z ^ cld := zpow_const_le hZ2 cld
    have hd2 : d + 2 ≤ Z ^ (d + 2) := zpow_const_le hZ2 (d + 2)
    have hW1 : W + 1 ≤ Z ^ 2 := zpow_plus1_le hZ2 hWZ
    have heffZ : (LOT.effKeys P 𝔗 t).card ≤ Z ^ (cld + d + 6) := by
      have h0 := LOT.card_effKeys_le_tabW P 𝔗 hTB t
      have he : 1 + (1 + (d + 2) + (cld + 2)) = cld + d + 6 := by ring
      calc (LOT.effKeys P 𝔗 t).card ≤
            t * ((P.S.card * (d + 2)) * (cld * (W + 1))) := h0
        _ ≤ t * ((n * (d + 2)) * (cld * (W + 1))) := by gcongr
        _ ≤ Z ^ 1 * ((Z ^ 1 * Z ^ (d + 2)) * (Z ^ cld * Z ^ 2)) :=
            Nat.mul_le_mul (by rw [pow_one]; exact htZ)
              (Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; exact hnZ) hd2)
                (Nat.mul_le_mul hcld' hW1))
        _ = Z ^ (1 + (1 + (d + 2) + (cld + 2))) := by
            simp only [← pow_add]
        _ = Z ^ (cld + d + 6) := by rw [he]
    have hLkZ : (outKeys P sE t).length ≤ Z ^ (cld + d + 7) := by
      have h0 : (outKeys P sE t).length ≤ t * (LOT.effKeys P 𝔗 t).card := outKeys_length_le P sE t
      have he : 1 + (cld + d + 6) = cld + d + 7 := by ring
      calc (outKeys P sE t).length ≤ t * (LOT.effKeys P 𝔗 t).card := h0
        _ ≤ Z ^ 1 * Z ^ (cld + d + 6) := Nat.mul_le_mul (by rw [pow_one]; exact htZ) heffZ
        _ = Z ^ (1 + (cld + d + 6)) := by rw [← pow_add]
        _ = Z ^ (cld + d + 7) := by rw [he]
    have htW1 : t + W + 1 ≤ Z ^ 4 := zpow_sum2_le hZ2 htZ hWZ
    have hSkZ : ((outKeys P sE t).map TKey.size).sum ≤ Z ^ (cld + d + 11) := by
      have h0 : ((outKeys P sE t).map TKey.size).sum ≤
          (outKeys P sE t).length * (t + W + 1) := outKeys_size_sum_le P sE hTB t
      have he : cld + d + 7 + 4 = cld + d + 11 := by ring
      calc ((outKeys P sE t).map TKey.size).sum ≤ (outKeys P sE t).length * (t + W + 1) := h0
        _ ≤ Z ^ (cld + d + 7) * Z ^ 4 := Nat.mul_le_mul hLkZ htW1
        _ = Z ^ (cld + d + 7 + 4) := by rw [← pow_add]
        _ = Z ^ (cld + d + 11) := by rw [he]
    -- assemble the size bound of `outRep`
    have hβ2 : 2 ≤ outEntBeta f cs t η C₂ := by unfold outEntBeta; omega
    obtain ⟨hA, hDb⟩ := outEnt_bits f cs t η C₂ hC₂
    have houtRep := outRep_size_le P sE f cs t η hA hDb hβ2
    have hLk1Z : (outKeys P sE t).length + 1 ≤ Z ^ (cld + d + 8) :=
      zpow_succ_le hZ2 hLkZ
    have hD1' : widthD cs t + 1 ≤ Z ^ (Fb + 5) := hD1
    have hD1sq : (widthD cs t + 1) ^ 2 ≤ Z ^ (2 * Fb + 10) := by
      have he : (Fb + 5) * 2 = 2 * Fb + 10 := by ring
      calc (widthD cs t + 1) ^ 2 ≤ (Z ^ (Fb + 5)) ^ 2 := Nat.pow_le_pow_left hD1' 2
        _ = Z ^ ((Fb + 5) * 2) := by rw [← pow_mul]
        _ = Z ^ (2 * Fb + 10) := by rw [he]
    have h3β1Z : 3 * outEntBeta f cs t η C₂ + 1 ≤
        Z ^ (Fb + 137 + (2 * Fb + 145) * C₂ + 8) := by
      have h3 : (3 : ℕ) ≤ Z ^ 3 := zpow_const_le hZ2 3
      have h0 : 3 * outEntBeta f cs t η C₂ ≤
          Z ^ 3 * Z ^ (Fb + 137 + (2 * Fb + 145) * C₂ + 4) := Nat.mul_le_mul h3 hβExp
      have h1 : 3 * outEntBeta f cs t η C₂ ≤
          Z ^ (3 + (Fb + 137 + (2 * Fb + 145) * C₂ + 4)) := by
        rw [pow_add]; exact h0
      have he : 3 + (Fb + 137 + (2 * Fb + 145) * C₂ + 4) = Fb + 137 + (2 * Fb + 145) * C₂ + 7 := by
        ring
      rw [he] at h1
      exact zpow_succ_le hZ2 h1
    have hprod2 : ((outKeys P sE t).length + 1) * (widthD cs t + 1) ^ 2 *
        (3 * outEntBeta f cs t η C₂ + 1) ≤
        Z ^ (cld + d + 8 + (2 * Fb + 10) + (Fb + 137 + (2 * Fb + 145) * C₂ + 8)) := by
      calc ((outKeys P sE t).length + 1) * (widthD cs t + 1) ^ 2 *
          (3 * outEntBeta f cs t η C₂ + 1) ≤
          Z ^ (cld + d + 8) * Z ^ (2 * Fb + 10) *
            Z ^ (Fb + 137 + (2 * Fb + 145) * C₂ + 8) :=
        Nat.mul_le_mul (Nat.mul_le_mul hLk1Z hD1sq) h3β1Z
        _ = Z ^ (cld + d + 8 + (2 * Fb + 10) + (Fb + 137 + (2 * Fb + 145) * C₂ + 8)) := by
            rw [← pow_add, ← pow_add]
    have houtRepZ : (outRep P sE f cs t η).size ≤ Z ^ E1 := by
      refine houtRep.trans ((zpow_add_le' hZ2 hSkZ hprod2).trans ?_)
      apply Nat.pow_le_pow_right (by omega)
      rw [hE1]
      omega
    have h3 : (3 : ℕ) ≤ Z ^ 3 := zpow_const_le hZ2 3
    have hfinalT : 3 + (outRep P sE f cs t η).size ≤ Z ^ Etge1 := by
      have h0 := zpow_add_le' hZ2 h3 houtRepZ
      refine h0.trans ?_
      apply Nat.pow_le_pow_right (by omega)
      rw [hEtge1]
      omega
    exact hfinalT.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end CritFPTAS.CompC.N
