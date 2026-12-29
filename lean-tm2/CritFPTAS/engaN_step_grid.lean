import CritFPTAS.engaDefsEng

/-!
# enga node `step_grid` (Node E-GRID: the grid invariant of one cut)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.step_grid` (v1); its
type is `P_step_grid` (`engaDefsEng.lean`). Proved here as `N.step_grid_proof` (the frozen
statement verbatim) and `N.step_grid : P_step_grid`, with no assumed node.

Source (EngANodes docstring of `step_grid`): contact.md §5.3 "the avoidance dynamic program … has
rational values with denominator `|L|^{s−j}`"; ENGA-design §10 risk 2 "masses on `D(LM)^j`,
weights on `D^{j+1}`"; "One cut multiplies the mass grid by `L·M` (extension divides by `L`,
herding gives `count · m_u / M`), the weight grid by `D`, and adds at most `nE` to the erased
sets; the mass stays `≤ 1`, and at most `M` records survive per pool."

## Proof

* **Candidates** (`cand_grid`): a candidate of `extend I j c` has mass `c.m / L` (grid `Q·L`,
  `OnGrid.div_nat`; a candidate exists only if `0 < L`, since its letter lies in `Fin L`), weight
  `c.w · wt` (grid `W·D`, `OnGrid.mul`) and erased set `c.E ++ ers` (length `≤ e + nE`). The
  extension of `c` has at most `L` candidates, so its mass is `≤ L · (c.m / L) = c.m`.
* **Pools** (`herdPool_grid`): the pool total `m_t` lies on the grid `Q·L` (`OnGrid.list_sum`) and
  in `[0, 1]` (it is one group sum of `sum_groupK`, all group sums being nonnegative). A herded
  record has mass `count · m_t / M` with `count ≤ |idx| ≤ M` (`List.count_le_length`,
  `herd_length_le`): it lies on the grid `Q·L·M` with modulus `≤ m_t ≤ 1`. Its weight and erased
  set are those of a candidate. The pool mass is `(Σ_{i ∈ idx, distinct} count i) · m_t / M =
  |idx| · m_t / M ≤ m_t` (`List.sum_map_count_dedup_eq_length`, through the permutation between
  the kept indices and `idx.dedup`). If `M = 0` the record masses are `x / 0 = 0`.
* **Step**: the mass of `step` is the sum of the pool masses `≤ Σ m_t =` the candidate mass
  (`sum_groupK`) `≤ mass recs ≤ 1`. Length: each pool keeps `≤ M` records (the planner's argument
  of `engaN_step_length_le.lean`, copied since it is `private`), and there are `≤ |cands| ≤
  |recs| · L` groups (`keys_groupK`, `List.dedup_sublist`).

## Reuse

Previous project: `OnGrid`, `OnGrid.div_nat`, `OnGrid.mul`, `OnGrid.mono`, `OnGrid.list_sum`,
`hc_sum_map_le_mul` (`Walks/Cost/HCBase.lean`); `groupK`, `sum_groupK`, `mem_groupK`,
`keys_groupK` (`Walks/HardCore/SampleList.lean`); `herd_length_le` (`Walks/Average.lean`).
Mathlib/core: `List.sum_map_count_dedup_eq_length`, `List.perm_ext_iff_of_nodup`,
`List.Perm.sum_eq`, `List.Nodup.subperm`, `List.Subperm.length_le`, `List.count_le_length`,
`List.single_le_sum`, `List.sum_le_sum`, `List.sum_le_card_nsmul`, `List.sum_map_mul_right`,
`List.dedup_sublist`, `List.getD_eq_getElem?_getD`, `Fin.pos`.
`sum_map_flatMap'` below is a copy of `CriticalCounting.Walks.HardCore.Sample.sum_map_flatMap`
(`SampleGram.lean`), whose import closure (`SampleRun`) is not needed elsewhere here.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA
open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.HardCore.Sample (groupK sum_groupK mem_groupK keys_groupK)

section Grid

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- Copy of `Sample.sum_map_flatMap` (`SampleGram.lean`). -/
private theorem sum_map_flatMap' {γ δ M : Type*} [AddCommMonoid M] (L : List γ) (F : γ → List δ)
    (h : δ → M) : ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

omit [DecidableEq U] in
/-- The candidates of `extend`. -/
private theorem mem_extend {I : Inst U X} {j : ℕ} {c : Rec U X} {p : U × Cand X}
    (hp : p ∈ extend I j c) :
    ∃ ℓ : Fin I.L, p = (I.next c.u ℓ, ⟨c.E ++ I.ers c.u ℓ, c.w * I.wt j c.u ℓ, c.m / I.L⟩) := by
  unfold extend at hp
  obtain ⟨ℓ, -, hℓ⟩ := List.mem_flatMap.1 hp
  split_ifs at hℓ with h1 h2
  · simp at hℓ
  · simp at hℓ
  · exact ⟨ℓ, by simpa using hℓ⟩

omit [DecidableEq U] in
private theorem length_extend_le (I : Inst U X) (j : ℕ) (c : Rec U X) :
    (extend I j c).length ≤ I.L := by
  unfold extend
  rw [List.length_flatMap]
  refine (hc_sum_map_le_mul _ _ (c := 1) ?_).trans (by simp)
  intro ℓ _
  split_ifs <;> simp

omit [DecidableEq U] in
/-- The extension of a record carries at most its mass. -/
private theorem mass_extend_le (I : Inst U X) (j : ℕ) (c : Rec U X) (hc : 0 ≤ c.m) :
    ((extend I j c).map fun p => p.2.m).sum ≤ c.m := by
  have h1 : ((extend I j c).map fun p => p.2.m).sum ≤
      ((extend I j c).map fun p => p.2.m).length • (c.m / I.L) := by
    refine List.sum_le_card_nsmul _ _ ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ℓ, rfl⟩ := mem_extend hp
    exact le_rfl
  rw [List.length_map, nsmul_eq_mul] at h1
  refine h1.trans ?_
  have hlen := length_extend_le I j c
  rcases Nat.eq_zero_or_pos I.L with h0 | hpos
  · have : (extend I j c).length = 0 := by omega
    rw [this]; simpa using hc
  · have hL : (0 : ℚ) < I.L := by exact_mod_cast hpos
    calc ((extend I j c).length : ℚ) * (c.m / I.L) ≤ (I.L : ℚ) * (c.m / I.L) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (div_nonneg hc hL.le)
      _ = c.m := by field_simp

omit [DecidableEq U] in
/-- The grid invariant of one candidate. -/
private theorem cand_grid (I : Inst U X) (D nE j Q W e : ℕ)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) (hers : ∀ u ℓ, (I.ers u ℓ).length ≤ nE)
    (c : Rec U X) (hc : OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e)
    (p : U × Cand X) (hp : p ∈ extend I j c) :
    OnGrid (Q * I.L) 1 p.2.m ∧ 0 ≤ p.2.m ∧ OnGrid (W * D) 1 p.2.w ∧ p.2.E.length ≤ e + nE := by
  obtain ⟨ℓ, rfl⟩ := mem_extend hp
  have hL : 0 < I.L := Fin.pos ℓ
  refine ⟨hc.1.div_nat hL, div_nonneg hc.2.1 (Nat.cast_nonneg _), ?_, ?_⟩
  · exact (hc.2.2.1.mul (hwt j c.u ℓ)).mono (by norm_num)
  · simp only [List.length_append]
    exact Nat.add_le_add hc.2.2.2 (hers c.u ℓ)

/-- The sum of the counts over the kept indices of a pool is the length of the herded list. -/
private theorem sum_count_filter {N : ℕ} (idx : List (Fin N)) :
    (((List.finRange N).filter fun i => decide (i ∈ idx)).map fun i => idx.count i).sum =
      idx.length := by
  have hperm : ((List.finRange N).filter fun i => decide (i ∈ idx)).Perm idx.dedup := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.nodup_dedup _)).2 fun a => ?_
    simp [List.mem_filter, List.mem_dedup]
  rw [(hperm.map _).sum_eq]
  exact List.sum_map_count_dedup_eq_length idx

/-- **One pool.** Grids `A → A·M` for the masses; weights and erased sets are those of the
candidates; the pool keeps at most its candidate mass. -/
private theorem herdPool_grid (I : Inst U X) (M r : ℕ) (u : U) (cs : List (Cand X))
    (A B e' : ℕ) (hcs : ∀ c ∈ cs, OnGrid A 1 c.m ∧ 0 ≤ c.m ∧ OnGrid B 1 c.w ∧ c.E.length ≤ e')
    (hmt : (cs.map Cand.m).sum ≤ 1) :
    (∀ c ∈ herdPool I M r u cs, OnGrid (A * M) 1 c.m ∧ 0 ≤ c.m ∧ OnGrid B 1 c.w ∧
        c.E.length ≤ e') ∧
      mass (herdPool I M r u cs) ≤ (cs.map Cand.m).sum := by
  cases cs with
  | nil => simp [herdPool, mass]
  | cons c0 cs =>
    simp only [herdPool]
    set l := c0 :: cs with hl
    set mt : ℚ := (l.map Cand.m).sum with hmt_def
    set idx := CriticalCounting.Walks.herd M _ _ with hidx
    have hidxM : idx.length ≤ M := CriticalCounting.Walks.herd_length_le _ _ _
    have hmt0 : 0 ≤ mt := List.sum_nonneg fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact (hcs c hc).2.1
    obtain ⟨z, hz, -⟩ : OnGrid A ((l.map Cand.m).length * 1) mt :=
      OnGrid.list_sum fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact (hcs c hc).1
    have hget : ∀ i : Fin l.length, l.getD i.val c0 ∈ l := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      exact List.getElem_mem _
    -- the mass of a herded record
    have hrec_le : ∀ i : Fin l.length, (idx.count i : ℚ) * mt / M ≤ mt := fun i => by
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · rw [h0]; simpa using hmt0
      · have hM : (0 : ℚ) < M := by exact_mod_cast hpos
        rw [div_le_iff₀ hM]
        have hc : (idx.count i : ℚ) ≤ M := by
          exact_mod_cast (List.count_le_length).trans hidxM
        nlinarith
    have hrec_nn : ∀ i : Fin l.length, 0 ≤ (idx.count i : ℚ) * mt / M := fun i =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hmt0) (Nat.cast_nonneg _)
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨-, -, hw, hE⟩ := hcs _ (hget i)
      refine ⟨⟨idx.count i * z, ?_, ?_⟩, hrec_nn i, hw, hE⟩
      · rcases Nat.eq_zero_or_pos M with h0 | hpos
        · have hnil : idx = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [h0, hnil]
        · have hM : (M : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
          push_cast
          rw [← hz]
          field_simp
      · rw [abs_of_nonneg (hrec_nn i)]
        exact_mod_cast (hrec_le i).trans hmt
    · unfold mass
      rw [List.map_map]
      have e1 : (((List.finRange l.length).filter fun i => decide (i ∈ idx)).map
            (Rec.m ∘ fun i => (⟨u, (l.getD i.val c0).E, (l.getD i.val c0).w,
              (idx.count i : ℚ) * mt / M⟩ : Rec U X))).sum =
          ((((List.finRange l.length).filter fun i => decide (i ∈ idx)).map
            fun i => idx.count i).sum : ℚ) * (mt / M) := by
        rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        ring
      rw [e1, sum_count_filter]
      rcases Nat.eq_zero_or_pos M with h0 | hpos
      · rw [h0]; simpa using hmt0
      · have hM : (0 : ℚ) < M := by exact_mod_cast hpos
        have hl' : (idx.length : ℚ) ≤ M := by exact_mod_cast hidxM
        rw [mul_div_assoc', div_le_iff₀ hM]
        nlinarith

/-- A pool keeps at most `M` records (the planner's `step_length_le_pool`,
`engaN_step_length_le.lean`, copied since it is `private`). -/
private theorem herdPool_length_le (I : Inst U X) (M r : ℕ) (u : U) (cs : List (Cand X)) :
    (herdPool I M r u cs).length ≤ M := by
  cases cs with
  | nil => simp [herdPool]
  | cons c0 cs =>
    simp only [herdPool, List.length_map]
    set idx := CriticalCounting.Walks.herd M _ _
    have hsub : ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)) ⊆ idx := by
      intro i hi
      simpa using (List.mem_filter.1 hi).2
    have hnd : ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)).Nodup :=
      (List.nodup_finRange _).filter _
    exact ((hnd.subperm hsub).length_le).trans (CriticalCounting.Walks.herd_length_le _ _ _)

/-- **Node E-GRID**, the frozen statement verbatim. -/
theorem step_grid_proof (I : Inst U X) (D nE M j r Q W e : ℕ)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) (hers : ∀ u ℓ, (I.ers u ℓ).length ≤ nE)
    (recs : List (Rec U X))
    (hrec : ∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e)
    (hmass : mass recs ≤ 1) :
    (∀ c ∈ step I M j r recs, OnGrid (Q * I.L * M) 1 c.m ∧ 0 ≤ c.m ∧ OnGrid (W * D) 1 c.w ∧
        c.E.length ≤ e + nE) ∧
      mass (step I M j r recs) ≤ 1 ∧ (step I M j r recs).length ≤ recs.length * I.L * M := by
  set cands := recs.flatMap (extend I j) with hcands
  have hc : ∀ p ∈ cands, OnGrid (Q * I.L) 1 p.2.m ∧ 0 ≤ p.2.m ∧ OnGrid (W * D) 1 p.2.w ∧
      p.2.E.length ≤ e + nE := fun p hp => by
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    exact cand_grid I D nE j Q W e hwt hers c (hrec c hc) p hp
  have hcm : (cands.map fun p => p.2.m).sum ≤ mass recs := by
    rw [hcands, sum_map_flatMap']
    exact List.sum_le_sum fun c hc => mass_extend_le I j c (hrec c hc).2.1
  have hcl : cands.length ≤ recs.length * I.L := by
    rw [hcands, List.length_flatMap]
    exact hc_sum_map_le_mul _ _ fun c _ => length_extend_le I j c
  set G := groupK cands with hG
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
  have hpool := fun g (hg : g ∈ G) =>
    herdPool_grid I M r g.1 g.2 (Q * I.L) (W * D) (e + nE) (hGc g hg) (hGle g hg)
  unfold step
  rw [← hG]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨g, hg, hc⟩ := List.mem_flatMap.1 hc
    exact (hpool g hg).1 c hc
  · unfold mass
    rw [sum_map_flatMap']
    calc (G.map fun g => ((herdPool I M r g.1 g.2).map Rec.m).sum).sum
        ≤ (G.map fun g => (g.2.map Cand.m).sum).sum :=
          List.sum_le_sum fun g hg => (hpool g hg).2
      _ ≤ 1 := by rw [hGsum]; exact hcm.trans hmass
  · rw [List.length_flatMap]
    have hGl : G.length ≤ cands.length := by
      have h := congrArg List.length (keys_groupK cands)
      rw [List.length_map] at h
      rw [← hG] at h
      rw [h]
      exact (List.dedup_sublist _).length_le.trans (by simp)
    calc (G.map fun g => (herdPool I M r g.1 g.2).length).sum ≤ G.length * M :=
          hc_sum_map_le_mul _ _ fun g _ => herdPool_length_le I M r g.1 g.2
      _ ≤ recs.length * I.L * M := Nat.mul_le_mul_right _ (hGl.trans hcl)

/-- **Node E-GRID** in the planner's convention. -/
theorem step_grid : P_step_grid := by
  intro U X _ _ I D nE M j r Q W e hwt hers recs hrec hmass
  exact step_grid_proof I D nE M j r Q W e hwt hers recs hrec hmass

end Grid

end CritFPTAS.EngA.N
