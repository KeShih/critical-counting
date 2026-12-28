import CritFPTAS.citnDefsNodes

/-!
# citn node `citN_size` (Node CN-G6: the size of CIT-N)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:451`, theorem `CritFPTAS.CITN.citN_size` (v1);
its type is `P_citN_size` (`citnDefsNodes.lean:436`).  Proved here as `N.citN_size`, assuming no
other node (`may_assume` empty), and as `N.citN_size_proof` with the frozen type written out
verbatim.  No interface hypothesis is used (the statement has none).

Source (contact.md §5.9 "Size"): "Width `r ≤ 1 + N_D·M_c`. Entries `≤ h·|keysAt|`; `|keysAt| ≤
(n+1)n|L|·Ns^K q^{K mm}` (`I4.card_keysAt_le`). Dyadic core entries with `O(log(h r |keys|/η) +
log(1/δ))` bits. … The size is therefore `≤ (n + tabW + h + ⌈1/η⌉ + 2)^{C(κ)}`."

## Proof

`ObjRepT.size = r + |ent| + Σ_ent (key size + Σ_{i,j} sizeQ core) + Σ_i 2·sizeQ(e₀ i)`.
1. **Width** (`citN_size_width_le`): `hPool` keeps the indices of `finRange` that occur in
   `idx = herd M_c …` (`|idx| ≤ M_c`), so `≤ M_c` records per pool; `groupK` has `≤ |WSt V|` pools
   (`length_groupK_le_of_keys`); hence every cut, and `r = max(1, …)`, is `≤ |WSt V|·M_c`, with
   `|WSt V| = (n+1)n + 1`.
2. **Keys** (`citN_size_mem_keysAt`): a key of `citKs t` (deduplicated) lies in
   `LOT.effKeys (t+1)` with time `t`, hence in `I4.keysAt t`; so `|citKs t| ≤ (n+1)n|L|(tabW+1)`
   (`I4.card_keysAt_le`) and `κ.size ≤ t + tabW + 1` (`I4.size_le_of_mem_keysAt`).  Duplicates of
   `sE` do not matter (deduplication).
3. **Cores** (`citN_size_core_grid`): every entry is `rndC N x` or `0`, on the grid `1/N` with
   modulus `2`; `sizeQ ≤ gsz N 2 ≤ 3N`; `N = Nr nK r = 4·nK·r²·X + 1` (`ζ = 1/X`).
4. **Parameters** (`citN_size_Mcen_le`): `B ≤ 2^J`, `J+1 ≤ 2^J`, `2^J ≤ (2X)^{c₁}`
   (`J = c₁(log₂X+1)`, `c₁ = (kθ+1)(4kp+kθ+9)`), `1/δ² = X^{2(2kp+4)}`, so
   `M_c ≤ (8(h+1)(2X)^{5c₁}X^{2(2kp+4)})² + 1`.
5. **Assembly** (`citN_size_le_poly`, `citN_size_proof`): with `Y = n + tabW + h + ⌈1/η⌉ + 2 ≥ 2`,
   `X ≤ Y^{10}`, `M_c ≤ Y^{2a₀} + 1`, every atom is `≤ Z = Y^{E₁}` and the explicit polynomial is
   `≤ Z^{13}` (`citN_size_final_poly`); `C = 13·E₁`, `E₁ = 2a₀ + |Letter d| + 13`,
   `a₀ = 4 + 55c₁ + 20(2kp+4)`: `C` depends on `(d, kθ, kp)` only, as the statement allows
   (`∃ C` after `d`, `kθ`, `kp`, before `kc` and all inputs).

## Reuse

`CriticalCounting.Walks.herd_length_le` (Walks/Average);
`CriticalCounting.Walks.HardCore.Sample.length_groupK_le_of_keys` (SampleList);
`CritFPTAS.KEnum.fst_of_mem_effKeysAtList`, `KEnum.effKeysAtList_subset` (klakitDefsEnum);
`CritFPTAS.LOT.mem_effKeys` (LinOracleTKeys); `CritFPTAS.I4.keysAt`, `I4.card_keysAt_le`,
`I4.size_le_of_mem_keysAt` (IntegT4MPS, IntegT4CITR); `CriticalCounting.Walks.Cost.OnGrid.sizeQ_le`,
`OnGrid.zero`, `OnGrid.mono`, `gsz` (HCBase); Mathlib/core `Nat.size_le`, `Nat.lt_two_pow_self`,
`Nat.pow_log_le_self`, `Nat.ceil_le`, `Nat.ceil_natCast`, `List.toFinset_card_of_nodup`,
`List.toFinset_card_le`, `List.Nodup.filter`, `List.nodup_finRange`, `List.nodup_dedup`,
`List.length_flatMap`, `Fintype.card_congr`, `Fintype.card_option`, `Fintype.card_prod`,
`Array.getD_eq_getD_getElem?`, `Array.getElem?_ofFn`, `pow_le_pow_left₀`, `Int.le_floor`,
`Int.floor_le`, `div_inv_eq_mul`, `div_div_eq_mul_div`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)
open CriticalCounting.Ising.Cost (sizeQ)

/-! ## 1. Width: at most `|WSt V| · M_c` centres per cut -/

section Width

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- A filter of a duplicate-free list by membership in `idx` has at most `|idx|` elements. -/
theorem citN_size_filter_mem_le {α : Type*} [DecidableEq α] (l idx : List α) (hl : l.Nodup) :
    (l.filter fun i => decide (i ∈ idx)).length ≤ idx.length := by
  have hnd : (l.filter fun i => decide (i ∈ idx)).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le idx)
  intro x hx
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx ⊢
  exact hx.2

/-- A herded pool has at most `M_c` records. -/
theorem citN_size_hPool_le (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (l : List (HRec V d)) :
    (hPool Gr Mc l).length ≤ Mc := by
  cases l with
  | nil => simp [hPool]
  | cons c0 cs =>
    unfold hPool
    dsimp only
    rw [List.length_map]
    exact (citN_size_filter_mem_le _ _ (List.nodup_finRange _)).trans
      (CriticalCounting.Walks.herd_length_le _ _ _)

/-- A sum of a list of naturals bounded by `T` is at most `length · T`. -/
theorem citN_size_sum_le (l : List ℕ) (T : ℕ) (h : ∀ x ∈ l, x ≤ T) : l.sum ≤ l.length * T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    omega

/-- One cut of the centre herding has at most `|WSt V| · M_c` records (pools by state). -/
theorem citN_size_hStep_le [Fintype V] (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ)
    (recs : List (HRec V d)) :
    (hStep P θ B J s MA Mc j recs).length ≤ Fintype.card (WSt V) * Mc := by
  unfold hStep
  rw [List.length_flatMap]
  have hG := CriticalCounting.Walks.HardCore.Sample.length_groupK_le_of_keys
    (l := recs.flatMap (hExtend P)) (Finset.univ : Finset (WSt V)) (fun p _ => Finset.mem_univ _)
  refine (citN_size_sum_le _ Mc ?_).trans ?_
  · intro x hx
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact citN_size_hPool_le _ _ _
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ hG

/-- The centre herding keeps every record list below `M ≥ |WSt V| · M_c`. -/
theorem citN_size_hRun_le [Fintype V] (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc M : ℕ)
    (hM : Fintype.card (WSt V) * Mc ≤ M) :
    ∀ (r j : ℕ) (recs : List (HRec V d)), recs.length ≤ M →
      (hRun P θ B J s MA Mc j r recs).length ≤ M
  | 0, j, recs, h => by simpa [hRun] using h
  | r + 1, j, recs, _ => by
    rw [hRun]
    exact citN_size_hRun_le P θ B J s MA Mc M hM r (j + 1) _
      ((citN_size_hStep_le P θ B J s MA Mc j recs).trans hM)

theorem citN_size_card_WSt_pos [Fintype V] : 1 ≤ Fintype.card (WSt V) :=
  Fintype.card_pos_iff.2 ⟨WSt.dead⟩

theorem citN_size_card_WSt [Fintype V] :
    Fintype.card (WSt V) = (Fintype.card V + 1) * Fintype.card V + 1 := by
  rw [Fintype.card_congr (WSt.equivOpt V), Fintype.card_option, Fintype.card_prod,
    Fintype.card_option]

/-- The centres of a cut: at most `|WSt V| · M_c`. -/
theorem citN_size_centres_le [Fintype V] (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ)
    (hMc : 1 ≤ Mc) :
    (centres P θ B J MA Mc s).length ≤ Fintype.card (WSt V) * Mc := by
  unfold centres
  refine citN_size_hRun_le P θ B J s MA Mc _ le_rfl s 0 _ ?_
  simpa using Nat.mul_le_mul (citN_size_card_WSt_pos (V := V)) hMc

/-- Every cut read from `citCuts` has at most `|WSt V| · M_c` centres. -/
theorem citN_size_cutAt_le [Fintype V] (P : DirectedProblem V d) (q : Par) (hq : 1 ≤ q.Mc)
    (h j : ℕ) : (cutAt P (citCuts P q h) j).cs.length ≤ Fintype.card (WSt V) * q.Mc := by
  have h1 : 1 ≤ Fintype.card (WSt V) * q.Mc := by
    simpa using Nat.mul_le_mul (citN_size_card_WSt_pos (V := V)) hq
  unfold cutAt citCuts
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases hj : j < h
  · simp only [hj, dite_true, Option.getD_some]
    unfold cutD
    split_ifs
    · simpa [cut0] using h1
    · exact citN_size_centres_le P _ _ _ _ _ _ hq
  · simp only [hj, dite_false, Option.getD_none]
    simpa [cut0] using h1

/-- `foldr max 1` of a list bounded by `M ≥ 1` is `≤ M`. -/
theorem citN_size_foldr_max_le (l : List ℕ) (M : ℕ) (h1 : 1 ≤ M) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 1 ≤ M := by
  induction l with
  | nil => simpa using h1
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- **The width** `r ≤ |WSt V| · M_c`. -/
theorem citN_size_width_le [Fintype V] (P : DirectedProblem V d) (q : Par) (hq : 1 ≤ q.Mc)
    (h : ℕ) : widthOf P (citCuts P q h) h ≤ Fintype.card (WSt V) * q.Mc := by
  unfold widthOf
  refine citN_size_foldr_max_le _ _ ?_ ?_
  · simpa using Nat.mul_le_mul (citN_size_card_WSt_pos (V := V)) hq
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact citN_size_cutAt_le P q hq h j

end Width

/-! ## 2. Keys: the deduplicated keys of a layer are distinct keys of `I4.keysAt` -/

section Keys

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem citN_size_mem_keysAt (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    {t : ℕ} {κ : TKey V d} (hκ : κ ∈ citKs P sE t) : κ ∈ I4.keysAt P 𝔗 t := by
  have hκ' : κ ∈ effKeysAtList P (Fintype.card V) sE t := List.mem_dedup.1 hκ
  have h1 := fst_of_mem_effKeysAtList P _ sE hκ'
  have h2 := effKeysAtList_subset P _ sE hκ'
  rw [LOT.mem_effKeys] at h2
  obtain ⟨-, -, o, ho, hL⟩ := h2
  obtain ⟨j, p, c, ℓ, L⟩ := κ
  simp only at h1 hL ho
  subst h1 hL
  simp only [I4.keysAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨((p, c), ℓ), o, ho, rfl⟩

theorem citN_size_citKs_length_le (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) (t : ℕ) :
    (citKs P sE t).length ≤
      (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) * (tabW d K Ns mm B + 1) := by
  have hnd : (citKs P sE t).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card ?_).trans (I4.card_keysAt_le P 𝔗 hTB t)
  intro κ hκ
  exact citN_size_mem_keysAt P sE (List.mem_toFinset.1 hκ)

theorem citN_size_key_size_le (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B) {t : ℕ} {κ : TKey V d}
    (hκ : κ ∈ citKs P sE t) : κ.size ≤ t + tabW d K Ns mm B + 1 :=
  I4.size_le_of_mem_keysAt P 𝔗 hTB (citN_size_mem_keysAt P sE hκ)

end Keys

/-! ## 3. Core entries: `rndC N x` lies on the grid `1/N` with modulus `2` -/

section Cores

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem citN_size_rndC_grid (N : ℕ) (hN : 0 < N) (x : ℚ) : OnGrid N 2 (rndC N x) := by
  unfold rndC
  have hy1 : (-2 : ℚ) ≤ max (-2) (min 2 x) := le_max_left _ _
  have hy2 : max (-2) (min 2 x) ≤ (2 : ℚ) := max_le (by norm_num) (min_le_left _ _)
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  refine ⟨⌊max (-2) (min 2 x) * N⌋, ?_, ?_⟩
  · field_simp
  · rw [abs_div, abs_of_pos hNq, div_le_iff₀ hNq, abs_le]
    constructor
    · have h1 : ((-(2 * N : ℤ) : ℤ) : ℚ) ≤ (⌊max (-2) (min 2 x) * N⌋ : ℚ) := by
        exact_mod_cast Int.le_floor.2 (by push_cast; nlinarith)
      push_cast at h1
      push_cast
      linarith
    · have h1 := Int.floor_le (max (-2) (min 2 x) * (N : ℚ))
      push_cast
      nlinarith

theorem citN_size_gsz_le (N : ℕ) : CriticalCounting.Walks.Cost.gsz N 2 ≤ 3 * N := by
  unfold CriticalCounting.Walks.Cost.gsz
  have h1 : Nat.size (2 * N) ≤ 2 * N := Nat.size_le.2 Nat.lt_two_pow_self
  have h2 : Nat.size N ≤ N := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem citN_size_aget_mkArr {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (k : Fin n) :
    aget (mkArr f) i.val k.val = f i k := by
  simp [aget, mkArr]

/-- Every entry of a CIT-N core table lies on the grid `1/N`, `N = Nr nK r`, with modulus `2`. -/
theorem citN_size_core_grid (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (q : Par) (h : ℕ) (cu : Array (CutD V d)) (r t : ℕ) (κ : TKey V d) (i k : Fin r) :
    OnGrid (q.Nr ((citKs P sE t).length : ℚ) r) 2 (arrMat r (coreArr P 𝔗 sE q h cu r t κ) i k) := by
  have hN : 0 < q.Nr ((citKs P sE t).length : ℚ) r := Nat.succ_pos _
  have g0 : OnGrid (q.Nr ((citKs P sE t).length : ℚ) r) 2 0 :=
    CriticalCounting.Walks.Cost.OnGrid.zero.mono (Nat.zero_le _)
  unfold arrMat coreArr
  dsimp only
  split
  · rw [citN_size_aget_mkArr]
    split_ifs
    · exact citN_size_rndC_grid _ hN _
    · exact g0
    · exact g0
  · rw [citN_size_aget_mkArr]
    split_ifs
    · exact citN_size_rndC_grid _ hN _
    · exact g0
    · exact g0

/-- The rounding grid of CIT-N's parameters: `N = 4 nK r² X + 1` (`ζ = 1/X`). -/
theorem citN_size_Nr_le (p : Prec) (n h : ℕ) (η : ℚ) (nK r : ℕ) :
    (mkPar p n h η).Nr (nK : ℚ) r ≤ 4 * nK * r ^ 2 * Xb n h η + 1 := by
  unfold Par.Nr
  have e : (4 * (nK : ℚ) * (r : ℚ) ^ 2 / (mkPar p n h η).ζ) =
      ((4 * nK * r ^ 2 * Xb n h η : ℕ) : ℚ) := by
    show 4 * (nK : ℚ) * (r : ℚ) ^ 2 / (1 / (Xb n h η : ℚ)) = _
    rw [one_div, div_inv_eq_mul]
    push_cast
    ring
  rw [e, Nat.ceil_natCast]

end Cores

/-! ## 4. The size of a layered objective built by `mkObj` -/

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

theorem citN_size_e0_le (r : ℕ) (i : Fin r) : sizeQ (e0 r i) + sizeQ (e0 r i) ≤ 4 := by
  unfold e0
  split_ifs <;> simp [sizeQ, Nat.size_one, Nat.size_zero]

theorem citN_size_mkObj_le (r h : ℕ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (cK T : ℕ)
    (hks : ∀ t < h, (ks t).length ≤ cK)
    (hT : ∀ t < h, ∀ κ ∈ ks t, κ.size + ∑ i, ∑ j, sizeQ (core t κ i j) ≤ T) :
    (mkObj r h ks core).size ≤ 5 * r + h * cK + h * cK * T := by
  have hlen : ((List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ)).length ≤
      h * cK := by
    rw [List.length_flatMap]
    refine (citN_size_sum_le _ cK ?_).trans ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]
      exact hks t (List.mem_range.1 ht)
    · simp
  have hsum : (((List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ)).map
      fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum ≤ h * cK * T := by
    refine (citN_size_sum_le _ T ?_).trans ?_
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_flatMap] at he
      obtain ⟨t, ht, he⟩ := he
      obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 he
      exact hT t (List.mem_range.1 ht) κ hκ
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ hlen
  have hend : ∑ i : Fin r, (sizeQ (e0 r i) + sizeQ (e0 r i)) ≤ 4 * r := by
    calc ∑ i : Fin r, (sizeQ (e0 r i) + sizeQ (e0 r i)) ≤ ∑ _i : Fin r, 4 :=
          Finset.sum_le_sum fun i _ => citN_size_e0_le r i
      _ = 4 * r := by simp [mul_comm]
  show r + ((List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ)).length +
      (((List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ)).map
        fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum +
      ∑ i : Fin r, (sizeQ (e0 r i) + sizeQ (e0 r i)) ≤ _
  omega

end Obj

/-! ## 5. Parameters: `M_c` is polynomial in `X` -/

section Param

/-- `M_c ≤ (8(h+1)(2X)^{5c₁} X^{2(2kp+4)})² + 1`, `c₁ = (kθ+1)(4kp+kθ+9)`: from `B ≤ 2^J`,
`J + 1 ≤ 2^J`, `2^J = (2^{log₂X+1})^{c₁} ≤ (2X)^{c₁}` and `1/δ² = X^{2(2kp+4)}`. -/
theorem citN_size_Mcen_le (p : Prec) (X h : ℕ) (hX : 1 ≤ X) :
    Mcen p X h ≤ (8 * (h + 1) * (2 * X) ^ (((p.kθ + 1) * (4 * p.kp + p.kθ + 9)) * 5) *
      X ^ ((2 * p.kp + 4) * 2)) ^ 2 + 1 := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = (p.kθ + 1) * (4 * p.kp + p.kθ + 9) := ⟨_, rfl⟩
  rw [← hc1]
  have hJ : Jc p X = c1 * (Nat.log 2 X + 1) := by rw [hc1]; rfl
  have hθ0 : (0 : ℚ) ≤ thQ p := by unfold thQ; positivity
  have hθ1 : thQ p ≤ 1 := by
    unfold thQ
    rw [div_le_one (by positivity)]
    have : (0 : ℚ) ≤ p.kθ := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ Bc p X := by unfold Bc; positivity
  have hB : Bc p X ≤ 2 ^ Jc p X := by
    unfold Bc
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hJ1 : ((Jc p X : ℚ) + 1) ≤ 2 ^ Jc p X := by
    have : Jc p X + 1 ≤ 2 ^ Jc p X := Nat.lt_two_pow_self
    exact_mod_cast this
  have h2J : (2 : ℕ) ^ Jc p X ≤ (2 * X) ^ c1 := by
    rw [hJ, mul_comm, pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    omega
  have h2Jq : ((2 : ℚ) ^ Jc p X) ^ 5 ≤ ((2 * X : ℕ) : ℚ) ^ (c1 * 5) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast h2J
  have hXq : (0 : ℚ) < X := by exact_mod_cast hX
  have hdlt : dlt p X ^ 2 = 1 / (X : ℚ) ^ ((2 * p.kp + 4) * 2) := by
    unfold dlt
    rw [div_pow, one_pow, pow_mul]
  have hE0 : 0 ≤ 8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4 / dlt p X ^ 2 := by
    rw [hdlt]; positivity
  have hE : 8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4 / dlt p X ^ 2 ≤
      ((8 * (h + 1) * (2 * X) ^ (c1 * 5) * X ^ ((2 * p.kp + 4) * 2) : ℕ) : ℚ) := by
    rw [hdlt, div_div_eq_mul_div, div_one]
    have hB4 : Bc p X ^ 4 ≤ ((2 : ℚ) ^ Jc p X) ^ 4 := pow_le_pow_left₀ hB0 hB 4
    have hXe : (0 : ℚ) ≤ (X : ℚ) ^ ((2 * p.kp + 4) * 2) := by positivity
    have h8 : (0 : ℚ) ≤ 8 * ((h : ℚ) + 1) := by positivity
    calc 8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4 * (X : ℚ) ^ ((2 * p.kp + 4) * 2)
        ≤ 8 * ((h : ℚ) + 1) * (2 : ℚ) ^ Jc p X * ((2 : ℚ) ^ Jc p X) ^ 4 *
            (X : ℚ) ^ ((2 * p.kp + 4) * 2) := by
          apply mul_le_mul_of_nonneg_right _ hXe
          exact mul_le_mul (mul_le_mul_of_nonneg_left hJ1 h8) hB4 (pow_nonneg hB0 4)
            (by positivity)
      _ = 8 * ((h : ℚ) + 1) * ((2 : ℚ) ^ Jc p X) ^ 5 * (X : ℚ) ^ ((2 * p.kp + 4) * 2) := by
          ring
      _ ≤ 8 * ((h : ℚ) + 1) * ((2 * X : ℕ) : ℚ) ^ (c1 * 5) * (X : ℚ) ^ ((2 * p.kp + 4) * 2) := by
          gcongr
      _ = _ := by push_cast; ring
  unfold Mcen
  have hsq : (8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4 / dlt p X ^ 2) ^ 2 ≤
      (((8 * (h + 1) * (2 * X) ^ (c1 * 5) * X ^ ((2 * p.kp + 4) * 2)) ^ 2 : ℕ) : ℚ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hE0 hE 2
  exact Nat.add_le_add_right (Nat.ceil_le.2 hsq) 1

end Param

/-! ## 6. The size of CIT-N in terms of `(width, keys, X)` -/

section Poly

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **The size of CIT-N, explicitly.** For any upper bounds `R ≥ |WSt V|·M_c` (width),
`cK ≥ (n+1)n|Letter d|(tabW+1)` (keys per layer), `H ≥ h`, `W ≥ tabW`, `X ≥ Xb n h η`. -/
theorem citN_size_le_poly (p : Prec) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ) {K Ns mm B : ℕ} (hTB : TabBound 𝔗 K Ns mm B)
    (R cK H W X : ℕ)
    (hR : Fintype.card (WSt V) * (mkPar p (Fintype.card V) h η).Mc ≤ R)
    (hK : (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) *
      (tabW d K Ns mm B + 1) ≤ cK)
    (hH : h ≤ H) (hW : tabW d K Ns mm B ≤ W) (hX : Xb (Fintype.card V) h η ≤ X) :
    (citN p V P 𝔗 sE h η).size ≤
      5 * R + H * cK + H * cK * (H + W + 1 + R * (R * (3 * (4 * cK * R ^ 2 * X + 1)))) := by
  have hMc : 1 ≤ (mkPar p (Fintype.card V) h η).Mc := Nat.succ_le_succ (Nat.zero_le _)
  have hr := citN_size_width_le P (mkPar p (Fintype.card V) h η) hMc h
  show (citNP P 𝔗 sE (mkPar p (Fintype.card V) h η) h).size ≤ _
  unfold citNP
  dsimp only
  have hrR : widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h ≤ R := hr.trans hR
  set r := widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h with hrdef
  set S := 3 * (4 * cK * R ^ 2 * X + 1) with hS
  refine (citN_size_mkObj_le r h (citKs P sE) _ cK (H + W + 1 + R * (R * S)) ?_ ?_).trans ?_
  · intro t _
    exact (citN_size_citKs_length_le P sE hTB t).trans hK
  · intro t ht κ hκ
    have h1 := citN_size_key_size_le P sE hTB hκ
    have hlen : (citKs P sE t).length ≤ cK := (citN_size_citKs_length_le P sE hTB t).trans hK
    have hN : (mkPar p (Fintype.card V) h η).Nr ((citKs P sE t).length : ℚ) r ≤
        4 * cK * R ^ 2 * X + 1 := by
      refine (citN_size_Nr_le p (Fintype.card V) h η (citKs P sE t).length r).trans ?_
      gcongr
    have hent : ∀ i j : Fin r, sizeQ (arrMat r (coreArr P 𝔗 sE (mkPar p (Fintype.card V) h η) h
        (citCuts P (mkPar p (Fintype.card V) h η) h) r t κ) i j) ≤ S := by
      intro i j
      have hN0 : 0 < (mkPar p (Fintype.card V) h η).Nr ((citKs P sE t).length : ℚ) r :=
        Nat.succ_pos _
      refine ((citN_size_core_grid P 𝔗 sE _ h _ r t κ i j).sizeQ_le hN0).trans ?_
      refine (citN_size_gsz_le _).trans ?_
      rw [hS]
      omega
    have hsum : ∑ i : Fin r, ∑ j : Fin r, sizeQ (arrMat r (coreArr P 𝔗 sE
        (mkPar p (Fintype.card V) h η) h (citCuts P (mkPar p (Fintype.card V) h η) h) r t κ) i j) ≤
        r * (r * S) := by
      calc _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, S :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
        _ = r * (r * S) := by simp
    have hrr : r * (r * S) ≤ R * (R * S) := Nat.mul_le_mul hrR (Nat.mul_le_mul_right _ hrR)
    omega
  · have : 5 * r ≤ 5 * R := Nat.mul_le_mul_left _ hrR
    have h2 : h * cK ≤ H * cK := Nat.mul_le_mul_right _ hH
    have h3 : h * cK * (H + W + 1 + R * (R * S)) ≤ H * cK * (H + W + 1 + R * (R * S)) :=
      Nat.mul_le_mul_right _ h2
    omega

end Poly

/-! ## 7. The node -/

section Node

/-- `Z ≥ 2` ⇒ `5Z + Z² + Z²(2Z + 1 + Z²(3(4Z⁴ + 1))) ≤ Z¹³`. -/
theorem citN_size_final_poly (Z : ℕ) (hZ : 2 ≤ Z) :
    5 * Z + Z * Z + Z * Z * (Z + Z + 1 + Z * (Z * (3 * (4 * Z * Z ^ 2 * Z + 1)))) ≤ Z ^ 13 := by
  have hZ1 : 1 ≤ Z := by omega
  have p1 : Z ≤ Z ^ 8 := by
    simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 8 by norm_num)
  have p2 : Z ^ 2 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have p3 : Z ^ 3 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have p4 : Z ^ 4 ≤ Z ^ 8 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have h32 : 32 ≤ Z ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ Z ^ 5 := Nat.pow_le_pow_left hZ 5
  calc 5 * Z + Z * Z + Z * Z * (Z + Z + 1 + Z * (Z * (3 * (4 * Z * Z ^ 2 * Z + 1))))
      = 5 * Z + 2 * Z ^ 2 + 2 * Z ^ 3 + 3 * Z ^ 4 + 12 * Z ^ 8 := by ring
    _ ≤ 32 * Z ^ 8 := by omega
    _ ≤ Z ^ 5 * Z ^ 8 := Nat.mul_le_mul_right _ h32
    _ = Z ^ 13 := by ring

variable {d : ℕ}

set_option linter.unusedVariables false in
/-- **Node CN-G6 (size of CIT-N), the frozen statement written out verbatim.**  Source: §5.9
"Size. Width `r ≤ 1 + N_D·M_c`. Entries `≤ h·|keysAt|`; `|keysAt| ≤ (n+1)n|L|·Ns^K q^{K mm}`
(`I4.card_keysAt_le`). Dyadic core entries with `O(log(h r |keys|/η) + log(1/δ))` bits. … The size
is therefore `≤ (n + tabW + h + ⌈1/η⌉ + 2)^{C(κ)}`, which is `contact_integration`'s size clause."
The exponent `C = 13·(2a₀ + |Letter d| + 13)`, `a₀ = 4 + 55(kθ+1)(4kp+kθ+9) + 20(2kp+4)`, depends
on `(d, kθ, kp)` only.  (The hypothesis `hd` of the frozen statement is not needed.) -/
theorem citN_size_proof (hd : 2 ≤ d) (kθ kp : ℕ) : ∃ C : ℕ, ∀ (kc : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h : ℕ)
    (η : ℚ), 0 < η → ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
      (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).size ≤
        (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, c1 = (kθ + 1) * (4 * kp + kθ + 9) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℕ, a0 = 4 + 11 * (c1 * 5) + 10 * ((2 * kp + 4) * 2) := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℕ, E1 = 2 * a0 + Fintype.card (Letter d) + 13 := ⟨_, rfl⟩
  refine ⟨E1 * 13, ?_⟩
  intro kc V _ _ P 𝔗 sE h η _ K Ns mm B hTB
  -- the base `Y = n + tabW + h + ⌈1/η⌉ + 2 ≥ 2`
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2 := ⟨_, rfl⟩
  rw [← hY]
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hnY : Fintype.card V + 2 ≤ Y := by omega
  have hhY : h + 1 ≤ Y := by omega
  have hcY : ⌈η⁻¹⌉₊ + 1 ≤ Y := by omega
  have hWY : tabW d K Ns mm B + 1 ≤ Y := by omega
  -- `X ≤ Y^10`
  have hX1 : 1 ≤ Xb (Fintype.card V) h η := by
    show 1 ≤ 64 * (Fintype.card V + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1)
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hXY : Xb (Fintype.card V) h η ≤ Y ^ 10 := by
    have h64 : 64 ≤ Y ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ Y ^ 6 := Nat.pow_le_pow_left hY2 6
    calc Xb (Fintype.card V) h η = 64 * (Fintype.card V + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1) := rfl
      _ ≤ Y ^ 6 * Y ^ 2 * Y * Y := by gcongr
      _ = Y ^ 10 := by ring
  -- `M_c ≤ (Y^{a₀})² + 1`
  have hM0 : 8 * (h + 1) * (2 * Xb (Fintype.card V) h η) ^ (c1 * 5) *
      Xb (Fintype.card V) h η ^ ((2 * kp + 4) * 2) ≤ Y ^ a0 := by
    have h8 : 8 ≤ Y ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ Y ^ 3 := Nat.pow_le_pow_left hY2 3
    have h2X : 2 * Xb (Fintype.card V) h η ≤ Y ^ 11 := by
      calc 2 * Xb (Fintype.card V) h η ≤ Y * Y ^ 10 := Nat.mul_le_mul hY2 hXY
        _ = Y ^ 11 := by ring
    calc 8 * (h + 1) * (2 * Xb (Fintype.card V) h η) ^ (c1 * 5) *
          Xb (Fintype.card V) h η ^ ((2 * kp + 4) * 2)
        ≤ Y ^ 3 * Y * (Y ^ 11) ^ (c1 * 5) * (Y ^ 10) ^ ((2 * kp + 4) * 2) := by gcongr
      _ = Y ^ a0 := by rw [ha0]; ring
  have hMc : (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η).Mc ≤ (Y ^ a0) ^ 2 + 1 := by
    have := citN_size_Mcen_le ⟨kθ, kp, kc⟩ (Xb (Fintype.card V) h η) h hX1
    dsimp only at this
    rw [← hc1] at this
    exact this.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hM0 2) 1)
  -- the atoms are `≤ Z = Y^{E₁}`
  have hYE : ∀ a, a ≤ E1 → Y ^ a ≤ Y ^ E1 := fun a ha => Nat.pow_le_pow_right hY1 ha
  have hZ2 : 2 ≤ Y ^ E1 :=
    hY2.trans (by simpa using hYE 1 (by omega))
  have hYZ : Y ≤ Y ^ E1 := by simpa using hYE 1 (by omega)
  have hRZ : Fintype.card (WSt V) * (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η).Mc ≤ Y ^ E1 := by
    have hW1 : Fintype.card (WSt V) ≤ Y ^ 2 := by
      rw [citN_size_card_WSt]
      have e1 : (Fintype.card V + 1) * Fintype.card V + 1 ≤
          (Fintype.card V + 2) * (Fintype.card V + 2) := by nlinarith
      calc (Fintype.card V + 1) * Fintype.card V + 1 ≤
            (Fintype.card V + 2) * (Fintype.card V + 2) := e1
        _ ≤ Y * Y := Nat.mul_le_mul hnY hnY
        _ = Y ^ 2 := by ring
    have hA : 1 ≤ (Y ^ a0) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hY1)
    have hA2 : (Y ^ a0) ^ 2 + 1 ≤ Y * (Y ^ a0) ^ 2 := by
      have := Nat.mul_le_mul_right ((Y ^ a0) ^ 2) hY2
      omega
    calc Fintype.card (WSt V) * (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η).Mc
        ≤ Y ^ 2 * (Y * (Y ^ a0) ^ 2) := Nat.mul_le_mul hW1 (hMc.trans hA2)
      _ = Y ^ (2 * a0 + 3) := by ring
      _ ≤ Y ^ E1 := hYE _ (by omega)
  have hKZ : (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) *
      (tabW d K Ns mm B + 1) ≤ Y ^ E1 := by
    have hL : Fintype.card (Letter d) ≤ Y ^ Fintype.card (Letter d) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY2 _)
    calc (Fintype.card V + 1) * Fintype.card V * Fintype.card (Letter d) * (tabW d K Ns mm B + 1)
        ≤ Y * Y * Y ^ Fintype.card (Letter d) * Y := by gcongr <;> omega
      _ = Y ^ (Fintype.card (Letter d) + 3) := by ring
      _ ≤ Y ^ E1 := hYE _ (by omega)
  have hHZ : h ≤ Y ^ E1 := by omega
  have hWZ : tabW d K Ns mm B ≤ Y ^ E1 := by omega
  have hXZ : Xb (Fintype.card V) h η ≤ Y ^ E1 := hXY.trans (hYE _ (by omega))
  have key := citN_size_le_poly ⟨kθ, kp, kc⟩ P 𝔗 sE h η hTB (Y ^ E1) (Y ^ E1) (Y ^ E1) (Y ^ E1)
    (Y ^ E1) hRZ hKZ hHZ hWZ hXZ
  refine key.trans ((citN_size_final_poly (Y ^ E1) hZ2).trans ?_)
  rw [← pow_mul]

end Node

/-- **Node CN-G6 `citN_size`** in the node-file convention: `P_citN_size`. -/
theorem citN_size : P_citN_size := fun {_d} hd kθ kp => citN_size_proof hd kθ kp

end CritFPTAS.CITN.N
