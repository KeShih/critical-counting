import CritFPTAS.engaDefsEng

/-!
# enga node `stepM_time_le` (Node E-T-STEP: the time of one cut of the engine mirror)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.stepM_time_le` (v1);
its type is `P_stepM_time_le` (`engaDefsEng.lean`). Proved here as
`N.stepM_time_le : P_herdPoolM_time_le → P_engAM_vals → P_stepM_time_le` and, with the
conclusion written out verbatim, `N.stepM_time_le_proof`. The two assumed nodes are the ones the
plan allows (`reports/ENGA-design.md` §12.5): `herdPoolM_time_le` (E-T-HERD) and `engAM_vals`
(E-VALS), taken as explicit hypotheses (LOCAL_WORKFLOW §4c).

Source (EngANodes docstring of `stepM_time_le`): contact.md §5.9 "Engine A: at most `s` cuts ×
`|darts|·|Ξ|` states × `(M_A|L|(d+2))²` Gram entries per state × an `O(s·N_D·|L|)` dynamic
program"; "One cut on a record list whose masses lie on `1/Q` (nonnegative, total `≤ 1`), weights
on `1/W`, erased sets of length `≤ e`, for an instance with unary weights on `1/D` and erased sets
of length `≤ nE`."

## Proof

Write `B` for the base of the bound (`|recs| + M + r + L + |U| + e + nE + size Q + size W +
size D + cI + ceU + ceX + 2 ≥ 2`). `stepM` has three phases.

* **Extension** (`flatMapL` of `extendM` over the records). Per record, `L` letters; each letter
  costs at most `tLet`: `arr` (`≤ cI`), a membership test over `c.E` (`≤ e(ceX+1)+1`), `wt`
  (`≤ cI`; value on the grid `1/D` by `hwt`), a `mulQ` of sizes `≤ 2 size W`, `2 size D`
  (`OnGrid.sizeQ_le`), `isZeroQM` (two `ltQ`), `next`, `ers` (value of length `≤ nE` by
  `Honest.ers_val`), `appendM` (`≤ e + nE + 5`) and a `divQ` by `L`. The branches that stop early
  cost less. So `tLet ≤ 19 B²`, a record costs `≤ 19 B³ + B + 1`, and the phase `≤ 19 B⁴ + B² + B`
  plus the `flatMapL` steps.
* **Grouping** (`groupKL ceU` on the candidates). The candidates are the pure ones,
  `recs.flatMap (extend I j)`, by the `extendM` clause of E-VALS; at most `|recs|·L ≤ B²` of them
  (`extend` gives `≤ L` each). `groupKL_time_le` gives `≤ 3(B²+1)²B`.
* **Herding** (`flatMapL` of `herdPoolM` over the groups `= groupK cands`, by `groupKL_val`). Each
  pool lies on `(Q·L, W·D, e+nE)` (`OnGrid.div_nat`, `OnGrid.mul`, `mem_groupK`); its mass is
  `≤` the candidate mass (`sum_groupK`, all masses `≥ 0`) `≤ mass recs ≤ 1`; its length is
  `≤ |cands| ≤ B²`. E-T-HERD with `Q' = Q·L > 0`, `W' = W·D > 0`, `e' = e + nE` bounds a pool by
  `(B² + 2B)^C₀ ≤ B^(3C₀)` (`size (Q·L) ≤ size Q + L`, `size (W·D) ≤ size W + size D`). At most
  `B²` groups.

Every term is `≤ B^(3C₀+5)`, with total coefficient `38 ≤ 64 ≤ B⁶`; so `C = 3C₀ + 11`. The bound
does not depend on `j`.

## Reuse

Previous project: `flatMapL_time`, `flatMapL_val`, `anyL_time_le`, `mapL_time`, `groupKL_val`,
`groupKL_time_le`, `hc_sum_map_le_mul`, `OnGrid` (`.sizeQ_le`, `.div_nat`, `.mul`, `.mono`), `gsz`
(`Walks/Cost/HCBase.lean`); `time_bind`, `time_pure`, `time_charge`, `val_charge`, `ltQ_time`,
`sizeQ_zero`, `sizeQ_natCast`, `sizeQ_mul_le`, `size_mul_le`, `size_le_self`
(`Ising/Cost/TimeM.lean`); `groupK`, `sum_groupK`, `mem_groupK`, `length_mem_groupK_le`,
`keys_groupK` (`Walks/HardCore/SampleList.lean`). Main line: the `InstM.Honest` fields. The pure
candidate facts `st_mem_extend`, `st_length_extend_le`, `st_mass_extend_le`, `st_cand_grid`,
`st_sum_map_flatMap` are copies of the `private` lemmas `mem_extend`, `length_extend_le`,
`mass_extend_le`, `cand_grid`, `sum_map_flatMap'` of the node file `engaN_step_grid.lean` (written
in parallel, not imported: LOCAL_WORKFLOW §4c); the pool-mass argument (`hGle`) follows its
`step_grid_proof`. Mathlib/core: `List.flatMap_congr`, `List.length_flatMap`, `List.sum_le_sum`,
`List.single_le_sum`, `List.sum_nonneg`, `List.sum_le_card_nsmul`, `List.dedup_sublist`,
`Nat.pow_le_pow_left`, `Nat.pow_le_pow_right`, `pow_mul`, `pow_add`.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.HardCore.Sample (groupK sum_groupK mem_groupK length_mem_groupK_le
  keys_groupK)

section StepTime

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-! ### Costs of the small mirrors -/

omit [DecidableEq U] in
private theorem st_hitM_time_le (ceX : ℕ) (a : Option X) (E : List X) :
    (hitM ceX a E).time ≤ E.length * (ceX + 1) + 1 := by
  cases a with
  | none => simp [hitM]
  | some x => exact anyL_time_le (eqC ceX x) (fun _ => le_rfl) E

omit [DecidableEq U] [DecidableEq X] in
private theorem st_appendM_time (E E' : List X) :
    (appendM E E').time = E.length + E'.length + 5 := by
  simp [appendM, flatMapL_time, mapL_time]; omega

private theorem st_isZeroQM_time_le (w : ℚ) : (isZeroQM w).time ≤ 2 * (sizeQ w + 2) ^ 2 := by
  simp only [isZeroQM, time_bind, ltQ_time, time_pure, sizeQ_zero]
  nlinarith

private theorem st_gsz_one (D : ℕ) : gsz D 1 = 2 * Nat.size D := by
  simp [gsz]; omega

/-! ### The extension of one record -/

/-- The per-letter cost bound of `extendM` (`sQ sW sD sL` stand for the sizes of `Q W D L`). -/
private def tLet (cI e ceX nE sQ sW sD sL : ℕ) : ℕ :=
  4 * cI + (e * (ceX + 1) + 1) + (2 * sW + 2 * sD + 1) ^ 2 + 2 * (2 * sW + 2 * sD + 2) ^ 2 +
    (e + nE + 5) + (2 * sQ + sL + 2) ^ 2

omit [DecidableEq U] in
/-- **Time of the extension of one record** (`L` letters; each letter: `arr`, a membership test
over `c.E`, `wt`, a `mulQ` on the grids `W`, `D`, two comparisons, `next`, `ers`, an append and
a `divQ` by `L`). -/
private theorem st_extendM_time_le (I : Inst U X) (IM : InstM I) (cI : ℕ) (hIM : IM.Honest cI)
    (D nE Q W e : ℕ) (hD : 0 < D) (hQ : 0 < Q) (hW : 0 < W)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) (hers : ∀ u ℓ, (I.ers u ℓ).length ≤ nE)
    (j : ℕ) (c : Rec U X) (hc : OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) :
    (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).time ≤
      I.L * (tLet cI e IM.ceX nE (Nat.size Q) (Nat.size W) (Nat.size D) (Nat.size I.L) + 1) +
        1 := by
  unfold tLet
  set T := 4 * cI + (e * (IM.ceX + 1) + 1) + (2 * Nat.size W + 2 * Nat.size D + 1) ^ 2 +
        2 * (2 * Nat.size W + 2 * Nat.size D + 2) ^ 2 + (e + nE + 5) +
        (2 * Nat.size Q + Nat.size I.L + 2) ^ 2 with hT
  have hsw : sizeQ c.w ≤ 2 * Nat.size W := (OnGrid.sizeQ_le hW hc.2.2.1).trans (st_gsz_one W).le
  have hsm : sizeQ c.m ≤ 2 * Nat.size Q := (OnGrid.sizeQ_le hQ hc.1).trans (st_gsz_one Q).le
  have hsd : ∀ ℓ, sizeQ (I.wt j c.u ℓ) ≤ 2 * Nat.size D := fun ℓ =>
    (OnGrid.sizeQ_le hD (hwt j c.u ℓ)).trans (st_gsz_one D).le
  unfold extendM
  rw [flatMapL_time, List.length_finRange]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (hc_sum_map_le_mul _ _ (c := T) fun ℓ _ => ?_) _) _) ?_
  · have hA := hIM.arr_time c.u ℓ
    have hH : (hitM IM.ceX (IM.arrM c.u ℓ).val c.E).time ≤ e * (IM.ceX + 1) + 1 :=
      (st_hitM_time_le _ _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc.2.2.2) _)
    have hWt := hIM.wt_time j c.u ℓ
    have hMul : (mulQ c.w (IM.wtM j c.u ℓ).val).time ≤
        (2 * Nat.size W + 2 * Nat.size D + 1) ^ 2 := by
      simp only [mulQ, time_charge, hIM.wt_val]
      exact Nat.pow_le_pow_left (by have := hsd ℓ; omega) 2
    have hZ : (isZeroQM (mulQ c.w (IM.wtM j c.u ℓ).val).val).time ≤
        2 * (2 * Nat.size W + 2 * Nat.size D + 2) ^ 2 := by
      refine (st_isZeroQM_time_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
      simp only [mulQ, val_charge, hIM.wt_val]
      have := sizeQ_mul_le c.w (I.wt j c.u ℓ)
      have := hsd ℓ
      omega
    have hN := hIM.next_time c.u ℓ
    have hEr := hIM.ers_time c.u ℓ
    have hApp : (appendM c.E (IM.ersM c.u ℓ).val).time ≤ e + nE + 5 := by
      rw [st_appendM_time, hIM.ers_val]
      have := hers c.u ℓ
      have := hc.2.2.2
      omega
    have hDiv : (divQ c.m (I.L : ℚ)).time ≤ (2 * Nat.size Q + Nat.size I.L + 2) ^ 2 := by
      simp only [divQ, time_charge, sizeQ_natCast]
      exact Nat.pow_le_pow_left (by omega) 2
    simp only [time_bind]
    split
    · simp only [time_pure]; omega
    · simp only [time_bind]
      split
      · simp only [time_pure]; omega
      · simp only [time_bind, time_pure]; omega
  · rw [List.length_finRange, Nat.mul_succ]

/-! ### Facts on the pure candidates (copied from the `step_grid` node, where they are private) -/

/-- Copy of `Sample.sum_map_flatMap` (`SampleGram.lean`). -/
private theorem st_sum_map_flatMap {γ δ M : Type*} [AddCommMonoid M] (L : List γ)
    (F : γ → List δ) (h : δ → M) :
    ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

omit [DecidableEq U] in
private theorem st_mem_extend {I : Inst U X} {j : ℕ} {c : Rec U X} {p : U × Cand X}
    (hp : p ∈ extend I j c) :
    ∃ ℓ : Fin I.L, p = (I.next c.u ℓ, ⟨c.E ++ I.ers c.u ℓ, c.w * I.wt j c.u ℓ, c.m / I.L⟩) := by
  unfold extend at hp
  obtain ⟨ℓ, -, hℓ⟩ := List.mem_flatMap.1 hp
  split_ifs at hℓ with h1 h2
  · simp at hℓ
  · simp at hℓ
  · exact ⟨ℓ, by simpa using hℓ⟩

omit [DecidableEq U] in
private theorem st_length_extend_le (I : Inst U X) (j : ℕ) (c : Rec U X) :
    (extend I j c).length ≤ I.L := by
  unfold extend
  rw [List.length_flatMap]
  refine (hc_sum_map_le_mul _ _ (c := 1) ?_).trans (by simp)
  intro ℓ _
  split_ifs <;> simp

omit [DecidableEq U] in
private theorem st_mass_extend_le (I : Inst U X) (j : ℕ) (c : Rec U X) (hc : 0 ≤ c.m) :
    ((extend I j c).map fun p => p.2.m).sum ≤ c.m := by
  have h1 : ((extend I j c).map fun p => p.2.m).sum ≤
      ((extend I j c).map fun p => p.2.m).length • (c.m / I.L) := by
    refine List.sum_le_card_nsmul _ _ ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ℓ, rfl⟩ := st_mem_extend hp
    exact le_rfl
  rw [List.length_map, nsmul_eq_mul] at h1
  refine h1.trans ?_
  have hlen := st_length_extend_le I j c
  rcases Nat.eq_zero_or_pos I.L with h0 | hpos
  · have : (extend I j c).length = 0 := by omega
    rw [this]; simpa using hc
  · have hL : (0 : ℚ) < I.L := by exact_mod_cast hpos
    calc ((extend I j c).length : ℚ) * (c.m / I.L) ≤ (I.L : ℚ) * (c.m / I.L) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (div_nonneg hc hL.le)
      _ = c.m := by field_simp

omit [DecidableEq U] in
private theorem st_cand_grid (I : Inst U X) (D nE j Q W e : ℕ)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) (hers : ∀ u ℓ, (I.ers u ℓ).length ≤ nE)
    (c : Rec U X) (hc : OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e)
    (p : U × Cand X) (hp : p ∈ extend I j c) :
    OnGrid (Q * I.L) 1 p.2.m ∧ 0 ≤ p.2.m ∧ OnGrid (W * D) 1 p.2.w ∧ p.2.E.length ≤ e + nE := by
  obtain ⟨ℓ, rfl⟩ := st_mem_extend hp
  have hL : 0 < I.L := Fin.pos ℓ
  refine ⟨hc.1.div_nat hL, div_nonneg hc.2.1 (Nat.cast_nonneg _), ?_, ?_⟩
  · exact (hc.2.2.1.mul (hwt j c.u ℓ)).mono (by norm_num)
  · simp only [List.length_append]
    exact Nat.add_le_add hc.2.2.2 (hers c.u ℓ)

end StepTime

/-- **Node E-T-STEP**, the frozen statement verbatim (conclusion), from E-T-HERD and E-VALS. -/
theorem stepM_time_le_proof (H_herdPoolM_time_le : P_herdPoolM_time_le)
    (H_engAM_vals : P_engAM_vals) :
    ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (cI D nE : ℕ), IM.Honest cI → 0 < I.L → 0 < D →
    (∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) → (∀ u ℓ, (I.ers u ℓ).length ≤ nE) →
    ∀ (M j r : ℕ) (recs : List (Rec U X)) (Q W e : ℕ), 0 < Q → 0 < W →
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
      mass recs ≤ 1 →
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).time ≤
        (recs.length + M + r + I.L + Fintype.card U + e + nE + Nat.size Q + Nat.size W +
          Nat.size D + cI + IM.ceU + IM.ceX + 2) ^ C := by
  obtain ⟨C₀, hH⟩ := H_herdPoolM_time_le
  refine ⟨3 * C₀ + 11, ?_⟩
  intro U X _ _ _ I IM cI D nE hIM hL hD hwt hers M j r recs Q W e hQ hW hrec hmass
  set B := recs.length + M + r + I.L + Fintype.card U + e + nE + Nat.size Q + Nat.size W +
    Nat.size D + cI + IM.ceU + IM.ceX + 2 with hB
  clear_value B
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hsL : Nat.size I.L ≤ I.L := size_le_self _
  -- the candidates (values of the mirror, by E-VALS)
  have hextv := (H_engAM_vals I IM cI hIM).2.2.2.2.1 j
  set cands := recs.flatMap (extend I j) with hcands
  have hcv : (flatMapL (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j)
      recs).val = cands := by
    rw [flatMapL_val, hcands]
    exact List.flatMap_congr fun c _ => hextv c
  have hc : ∀ p ∈ cands, OnGrid (Q * I.L) 1 p.2.m ∧ 0 ≤ p.2.m ∧ OnGrid (W * D) 1 p.2.w ∧
      p.2.E.length ≤ e + nE := fun p hp => by
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    exact st_cand_grid I D nE j Q W e hwt hers c (hrec c hc) p hp
  have hcm : (cands.map fun p => p.2.m).sum ≤ mass recs := by
    rw [hcands, st_sum_map_flatMap]
    exact List.sum_le_sum fun c hc => st_mass_extend_le I j c (hrec c hc).2.1
  have hcl : cands.length ≤ recs.length * I.L := by
    rw [hcands, List.length_flatMap]
    exact hc_sum_map_le_mul _ _ fun c _ => st_length_extend_le I j c
  have hcl2 : cands.length ≤ B ^ 2 := by
    refine hcl.trans ?_
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  -- the pools
  set G := groupK cands with hG
  have hgv : (groupKL IM.ceU cands).val = G := groupKL_val _ _
  have hGc : ∀ g ∈ G, ∀ y ∈ g.2,
      OnGrid (Q * I.L) 1 y.m ∧ 0 ≤ y.m ∧ OnGrid (W * D) 1 y.w ∧ y.E.length ≤ e + nE :=
    fun g hg y hy => hc _ (mem_groupK hg y hy)
  have hGnn : ∀ g ∈ G, 0 ≤ (g.2.map Cand.m).sum := fun g hg =>
    List.sum_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (hGc g hg y hy).2.1
  have hGsum : (G.map fun g => (g.2.map Cand.m).sum).sum = (cands.map fun p => p.2.m).sum :=
    sum_groupK cands (fun _ y => y.m)
  have hGle : ∀ g ∈ G, (g.2.map Cand.m).sum ≤ 1 := fun g hg => by
    have h1 : (g.2.map Cand.m).sum ≤ (G.map fun g => (g.2.map Cand.m).sum).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
        exact hGnn g' hg') _ (List.mem_map_of_mem hg)
    rw [hGsum] at h1
    exact (h1.trans hcm).trans hmass
  have hGl : G.length ≤ cands.length := by
    have h := congrArg List.length (keys_groupK cands)
    rw [List.length_map] at h
    rw [← hG] at h
    rw [h]
    exact (List.dedup_sublist _).length_le.trans (by simp)
  -- one pool costs at most `B ^ (3 C₀)` (E-T-HERD on the grids `Q·L`, `W·D`, `e + nE`)
  have hpool : ∀ g ∈ G,
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r g.1 g.2).time ≤
        B ^ (3 * C₀) := fun g hg => by
    refine (hH U X I IM cI hIM hL M r g.1 g.2 (Q * I.L) (W * D) (e + nE) (Nat.mul_pos hQ hL)
      (Nat.mul_pos hW hD) (hGc g hg) (hGle g hg)).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have h1 : g.2.length ≤ B ^ 2 := (length_mem_groupK_le hg).trans hcl2
    have h2 : Nat.size (Q * I.L) ≤ Nat.size Q + I.L := (size_mul_le _ _).trans (by omega)
    have h3 : Nat.size (W * D) ≤ Nat.size W + Nat.size D := size_mul_le _ _
    have h4 : B ^ 2 + 2 * B ≤ B ^ 3 := by
      have : 2 * B ≤ B ^ 2 := by nlinarith
      have : B ^ 3 = B * B ^ 2 := by ring
      nlinarith
    omega
  -- one record costs at most `19 B³ + B + 1`
  have hTle : tLet cI e IM.ceX nE (Nat.size Q) (Nat.size W) (Nat.size D) (Nat.size I.L) ≤
      19 * B ^ 2 := by
    unfold tLet
    have h1 : e * (IM.ceX + 1) ≤ B ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * Nat.size W + 2 * Nat.size D + 1) ^ 2 ≤ 4 * B ^ 2 :=
      calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * B ^ 2 := by ring
    have h3 : (2 * Nat.size W + 2 * Nat.size D + 2) ^ 2 ≤ 4 * B ^ 2 :=
      calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * B ^ 2 := by ring
    have h4 : (2 * Nat.size Q + Nat.size I.L + 2) ^ 2 ≤ 4 * B ^ 2 :=
      calc _ ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * B ^ 2 := by ring
    have h5 : 4 * B ≤ 2 * B ^ 2 := by nlinarith
    omega
  have hrecT : ∀ c ∈ recs,
      (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).time ≤
        19 * B ^ 3 + B + 1 := fun c hc => by
    refine (st_extendM_time_le I IM cI hIM D nE Q W e hD hQ hW hwt hers j c (hrec c hc)).trans ?_
    have h1 : I.L * (tLet cI e IM.ceX nE (Nat.size Q) (Nat.size W) (Nat.size D) (Nat.size I.L) +
        1) ≤ B * (19 * B ^ 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e1 : B * (19 * B ^ 2 + 1) = 19 * B ^ 3 + B := by ring
    omega
  -- the three phases
  have hT1 : (recs.map fun c =>
      (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).time).sum ≤
        19 * B ^ 4 + B ^ 2 + B := by
    refine (hc_sum_map_le_mul _ _ hrecT).trans ?_
    have h1 : recs.length * (19 * B ^ 3 + B + 1) ≤ B * (19 * B ^ 3 + B + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have e1 : B * (19 * B ^ 3 + B + 1) = 19 * B ^ 4 + B ^ 2 + B := by ring
    omega
  have hT2 : (groupKL IM.ceU cands).time ≤ 3 * B ^ 5 + 6 * B ^ 3 + 3 * B := by
    refine (groupKL_time_le _ _).trans ?_
    have h1 : (cands.length + 1) ^ 2 ≤ (B ^ 2 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 3 * (cands.length + 1) ^ 2 * (IM.ceU + 2) ≤ 3 * (B ^ 2 + 1) ^ 2 * B :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
    have e1 : 3 * (B ^ 2 + 1) ^ 2 * B = 3 * B ^ 5 + 6 * B ^ 3 + 3 * B := by ring
    omega
  have hT3 : (G.map fun g =>
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r g.1 g.2).time).sum ≤
        B ^ (3 * C₀ + 2) := by
    refine (hc_sum_map_le_mul _ _ hpool).trans ?_
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hGl.trans hcl2)
  -- the time of the cut
  simp only [stepM, time_bind]
  rw [hcv, hgv, flatMapL_time, flatMapL_time]
  refine le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hT1 _) _)
    (Nat.add_le_add hT2 (Nat.add_le_add_right (Nat.add_le_add_right hT3 _) _))) ?_
  have hGB : G.length ≤ B ^ 2 := hGl.trans hcl2
  have hP : ∀ k ≤ 3 * C₀ + 5, B ^ k ≤ B ^ (3 * C₀ + 5) := fun k hk => Nat.pow_le_pow_right hB1 hk
  have p1 := hP 1 (by omega)
  have p2 := hP 2 (by omega)
  have p3 := hP 3 (by omega)
  have p4 := hP 4 (by omega)
  have p5 := hP 5 (by omega)
  have pK := hP (3 * C₀ + 2) (by omega)
  rw [pow_one] at p1
  have h64 : 64 ≤ B ^ 6 :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ B ^ 6 := Nat.pow_le_pow_left hB2 6
  have hsplit : B ^ (3 * C₀ + 11) = B ^ 6 * B ^ (3 * C₀ + 5) := by
    rw [← pow_add]; congr 1; omega
  have h64' : 64 * B ^ (3 * C₀ + 5) ≤ B ^ 6 * B ^ (3 * C₀ + 5) := Nat.mul_le_mul_right _ h64
  have hrl : recs.length ≤ B := by omega
  omega

/-- **Node E-T-STEP** in the planner's convention, from E-T-HERD and E-VALS. -/
theorem stepM_time_le (H_herdPoolM_time_le : P_herdPoolM_time_le)
    (H_engAM_vals : P_engAM_vals) : P_stepM_time_le :=
  stepM_time_le_proof H_herdPoolM_time_le H_engAM_vals

end CritFPTAS.EngA.N
