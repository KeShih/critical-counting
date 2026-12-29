import CritFPTAS.citnDefsNodes

/-!
# citn node `centres_mass` (Node CN-H3: the herded centre masses, v1 sub-node)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.centres_mass` (v1); its
type is `P_centres_mass` (`citnDefsNodes.lean`).  Proved here as `N.centres_mass : P_centres_mass`
(the node-file convention, design report §12.6) and restated with the frozen statement verbatim as
`N.centres_mass_proof`.  Assumes no other node (`may_assume` empty).

Source (contact.md §5.2, Theorem 2, proof step 4): "Herding preserves the mass at each state, and
extension preserves the total mass. So `Σ_u m_u ≤ 1`."  Together with positivity of every herded
mass, so the centre masses `c_i` lie in `(0, 1]`.

## Proof

Induction over `hRun` from `[rootRec P]` (one record of mass `1`), with the invariant "every record
has positive mass", showing that one cut `hStep` does not increase the total mass:
* `hExtend P c` has at most one candidate per letter of `lettersQ d`, each of mass `c.m / nL d`
  (`nL d = (lettersQ d).length`, positive as soon as there is a candidate); so the candidates of
  `c` are positive and their total mass is `≤ nL d · c.m / nL d ≤ c.m`
  (`centres_mass_ext_mem`, `centres_mass_ext_sum_le`).
* `groupK` regroups the candidates by state without changing the total (`sum_groupK`), and every
  pool member is a candidate (`mem_groupK`).
* `hPool` on a nonempty pool with total mass `m_t` outputs, for each distinct index `i` of
  `idx = herd M_c w K` (of length `M_c`, `herd_length`), one record of mass `count_i · m_t / M_c`;
  `count_i ≥ 1` and `m_t > 0` give positivity, and `Σ_i count_i = |idx| = M_c` gives total mass
  exactly `m_t` (`centres_mass_pool_shape`, `centres_mass_pool_sum`, `centres_mass_pool_pos`).
The hypothesis `1 ≤ d` of the frozen statement is not needed (`nL d > 0` follows from the existence
of a candidate).

## Reuse

`CriticalCounting.Walks.HardCore.Sample.sum_groupK`, `.mem_groupK` (SampleList);
`CriticalCounting.Walks.herd_length` (Average); the regrouping-by-count argument of
`engaN_herdPool_error.lean` (`herdPool_error_sum_filter`, `herdPool_error_count`, both `private`
there, so re-proved here as `centres_mass_sum_filter`, `centres_mass_sum_count` with the same
proofs); Mathlib `Finset.sum_list_map_count`, `Fin.sum_univ_def`, `Finset.sum_subset`,
`List.sum_le_sum`, `List.sum_nonneg`, `Finset.sum_div`, `Finset.sum_mul`; core
`List.mem_flatMap`, `List.length_pos_of_mem`, `List.count_pos_iff`,
`List.count_eq_zero_of_not_mem`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Walks.HardCore.Sample (groupK)

/-! ### Generic list bookkeeping -/

/-- A sum over a filtered list equals the sum over the list when the dropped terms vanish (as
`herdPool_error_sum_filter`, engaN_herdPool_error.lean). -/
theorem centres_mass_sum_filter {α β : Type*} [AddCommMonoid β] (L : List α)
    (p : α → Bool) (h : α → β) (hz : ∀ a, p a = false → h a = 0) :
    ((L.filter p).map h).sum = (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hp : p a
    · simp [hp, ih, hz a hp]
    · simp [hp, ih]

/-- Regrouping a sum over a list of indices by multiplicities (as `herdPool_error_count`,
engaN_herdPool_error.lean). -/
theorem centres_mass_sum_count {n : ℕ} {β : Type*} [AddCommMonoid β]
    (idx : List (Fin n)) (f : Fin n → β) : (idx.map f).sum = ∑ i, idx.count i • f i := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.2 h)), zero_smul]

/-- The total of a function over a `flatMap` is the total of the per-element totals. -/
theorem centres_mass_sum_flatMap {α β : Type*} (L : List α) (g : α → List β) (h : β → ℚ) :
    ((L.flatMap g).map h).sum = (L.map fun a => ((g a).map h).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- A `flatMap` whose pieces have total `≤ b` has total `≤ |L| · b`. -/
theorem centres_mass_sum_flatMap_le {α β : Type*} (L : List α) (g : α → List β) (h : β → ℚ)
    (b : ℚ) (hb : ∀ a ∈ L, ((g a).map h).sum ≤ b) :
    ((L.flatMap g).map h).sum ≤ (L.length : ℚ) * b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
    have h1 := hb a (List.mem_cons_self ..)
    have h2 := ih fun a' ha' => hb a' (List.mem_cons_of_mem _ ha')
    push_cast
    linarith

/-! ### Extension -/

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A candidate of `hExtend P c` has mass `c.m / nL d`, and then `nL d > 0`. -/
theorem centres_mass_ext_mem (P : DirectedProblem V d) (c : HRec V d) (x : WSt V × HRec V d)
    (hx : x ∈ hExtend P c) : x.2.m = c.m / nL d ∧ 0 < nL d := by
  unfold hExtend at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨ℓ, hℓ, hx⟩ := hx
  refine ⟨?_, List.length_pos_of_mem hℓ⟩
  dsimp only at hx
  split_ifs at hx
  · simp at hx
  · simp at hx
  · rw [List.mem_singleton] at hx
    subst hx
    rfl

/-- The candidates of a record of nonnegative mass have total mass at most its mass. -/
theorem centres_mass_ext_sum_le (P : DirectedProblem V d) (c : HRec V d) (hc : 0 ≤ c.m) :
    ((hExtend P c).map fun x => x.2.m).sum ≤ c.m := by
  have hle : ((hExtend P c).map fun x => x.2.m).sum ≤
      ((lettersQ d).length : ℚ) * (c.m / nL d) := by
    unfold hExtend
    refine centres_mass_sum_flatMap_le _ _ _ _ fun ℓ _ => ?_
    have h0 : 0 ≤ c.m / (nL d : ℚ) := div_nonneg hc (Nat.cast_nonneg _)
    dsimp only
    split_ifs <;> simp [h0]
  refine hle.trans ?_
  change (nL d : ℚ) * (c.m / nL d) ≤ c.m
  by_cases h : (nL d : ℚ) = 0
  · rw [h, zero_mul]; exact hc
  · rw [mul_div_cancel₀ _ h]

/-! ### One pool -/

/-- The output of `hPool` on a nonempty pool, with the herded index list `idx` abstracted: one
record per distinct index, of mass `count · m_t / M_c`. -/
theorem centres_mass_pool_cons (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (c0 : HRec V d)
    (cs : List (HRec V d)) :
    ∃ idx : List (Fin (c0 :: cs).length), idx.length = Mc ∧
      hPool Gr Mc (c0 :: cs) =
        ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)).map fun i =>
          (⟨((c0 :: cs).getD i.val c0).u, ((c0 :: cs).getD i.val c0).E,
            ((c0 :: cs).getD i.val c0).D,
            (idx.count i : ℚ) * ((c0 :: cs).map HRec.m).sum / Mc⟩ : HRec V d) :=
  ⟨_, CriticalCounting.Walks.herd_length _ _ _ (by simp), rfl⟩

/-- The mass and positivity of the abstracted pool output. -/
theorem centres_mass_pool_shape {n : ℕ} (idx : List (Fin n)) (G : Fin n → HRec V d) (mt : ℚ)
    (Mc : ℕ) (hlen : idx.length = Mc) (hMc : 1 ≤ Mc) :
    (((((List.finRange n).filter fun i => decide (i ∈ idx)).map fun i =>
        (⟨(G i).u, (G i).E, (G i).D, (idx.count i : ℚ) * mt / Mc⟩ : HRec V d)).map
          HRec.m).sum = mt) ∧
    (0 < mt → ∀ c ∈ ((List.finRange n).filter fun i => decide (i ∈ idx)).map fun i =>
        (⟨(G i).u, (G i).E, (G i).D, (idx.count i : ℚ) * mt / Mc⟩ : HRec V d), 0 < c.m) := by
  have hMcQ : (Mc : ℚ) ≠ 0 := by exact_mod_cast (show Mc ≠ 0 by omega)
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    change (((List.finRange n).filter fun i => decide (i ∈ idx)).map
      fun i => (idx.count i : ℚ) * mt / Mc).sum = mt
    rw [centres_mass_sum_filter _ _ _ (fun i hi => by
      have : idx.count i = 0 := List.count_eq_zero_of_not_mem (by simpa using hi)
      simp [this]), ← Fin.sum_univ_def, ← Finset.sum_div, ← Finset.sum_mul]
    have hcnt : (∑ i, (idx.count i : ℚ)) = Mc := by
      have := centres_mass_sum_count idx (fun _ => (1 : ℚ))
      simp only [nsmul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
      rw [← this, hlen]
    rw [hcnt]
    field_simp
  · intro hmt c hc
    rw [List.mem_map] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    rw [List.mem_filter, decide_eq_true_eq] at hi
    have hcount : (0 : ℚ) < idx.count i := by exact_mod_cast List.count_pos_iff.2 hi.2
    have hMc0 : (0 : ℚ) < Mc := by exact_mod_cast (show 0 < Mc by omega)
    exact div_pos (mul_pos hcount hmt) hMc0

/-- `hPool` preserves the total mass of a pool. -/
theorem centres_mass_pool_sum (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (hMc : 1 ≤ Mc)
    (l : List (HRec V d)) : ((hPool Gr Mc l).map HRec.m).sum = (l.map HRec.m).sum := by
  rcases l with _ | ⟨c0, cs⟩
  · rfl
  · obtain ⟨idx, hlen, heq⟩ := centres_mass_pool_cons Gr Mc c0 cs
    rw [heq]
    exact (centres_mass_pool_shape idx (fun i => (c0 :: cs).getD i.val c0) _ Mc hlen hMc).1

/-- `hPool` on a pool of positive masses outputs positive masses. -/
theorem centres_mass_pool_pos (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (hMc : 1 ≤ Mc)
    (l : List (HRec V d)) (hl : ∀ c ∈ l, 0 < c.m) : ∀ c ∈ hPool Gr Mc l, 0 < c.m := by
  rcases l with _ | ⟨c0, cs⟩
  · intro c hc; simp [hPool] at hc
  · obtain ⟨idx, hlen, heq⟩ := centres_mass_pool_cons Gr Mc c0 cs
    rw [heq]
    refine (centres_mass_pool_shape idx (fun i => (c0 :: cs).getD i.val c0) _ Mc hlen hMc).2 ?_
    rw [List.map_cons, List.sum_cons]
    have h0 := hl c0 (List.mem_cons_self ..)
    have h1 : 0 ≤ (cs.map HRec.m).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact (hl c (List.mem_cons_of_mem _ hc)).le
    linarith

/-! ### One cut and the run -/

/-- One cut of the centre herding keeps the masses positive and does not increase the total. -/
theorem centres_mass_step (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ) (hMc : 1 ≤ Mc)
    (recs : List (HRec V d)) (hpos : ∀ c ∈ recs, 0 < c.m) :
    (∀ c ∈ hStep P θ B J s MA Mc j recs, 0 < c.m) ∧
      ((hStep P θ B J s MA Mc j recs).map HRec.m).sum ≤ (recs.map HRec.m).sum := by
  refine ⟨?_, ?_⟩
  · intro c hc
    unfold hStep at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨g, hg, hc⟩ := hc
    refine centres_mass_pool_pos _ Mc hMc g.2 (fun c' hc' => ?_) c hc
    have hmem := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg c' hc'
    rw [List.mem_flatMap] at hmem
    obtain ⟨r, hr, hx⟩ := hmem
    obtain ⟨hm, hL⟩ := centres_mass_ext_mem P r _ hx
    rw [show c'.m = r.m / nL d from hm]
    exact div_pos (hpos r hr) (by exact_mod_cast hL)
  · unfold hStep
    rw [centres_mass_sum_flatMap]
    have e1 : ((groupK (recs.flatMap (hExtend P))).map fun g =>
        ((hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2).map HRec.m).sum) =
        (groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map fun c => c.m).sum :=
      List.map_congr_left fun g _ => centres_mass_pool_sum _ Mc hMc g.2
    rw [e1, CriticalCounting.Walks.HardCore.Sample.sum_groupK (recs.flatMap (hExtend P))
      (fun _ c => c.m), centres_mass_sum_flatMap]
    exact List.sum_le_sum fun r hr => centres_mass_ext_sum_le P r (hpos r hr).le

/-- The centre herding from any cut keeps the masses positive and does not increase the total. -/
theorem centres_mass_run (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ) (hMc : 1 ≤ Mc) :
    ∀ (r j : ℕ) (recs : List (HRec V d)), (∀ c ∈ recs, 0 < c.m) →
      (∀ c ∈ hRun P θ B J s MA Mc j r recs, 0 < c.m) ∧
        ((hRun P θ B J s MA Mc j r recs).map HRec.m).sum ≤ (recs.map HRec.m).sum := by
  intro r
  induction r with
  | zero => intro j recs hpos; exact ⟨hpos, le_rfl⟩
  | succ r ih =>
    intro j recs hpos
    obtain ⟨h1, h2⟩ := centres_mass_step P θ B J s MA Mc j hMc recs hpos
    obtain ⟨h3, h4⟩ := ih (j + 1) _ h1
    exact ⟨h3, h4.trans h2⟩

/-! ### The node -/

/-- **Node CN-H3 `centres_mass`** (statement proposition `P_centres_mass`). -/
theorem centres_mass : P_centres_mass := by
  intro V _ _ d _hd P θ B J MA Mc s hMc
  have hroot : ∀ c ∈ [rootRec P], 0 < c.m := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    show (0 : ℚ) < 1
    exact one_pos
  obtain ⟨h1, h2⟩ := centres_mass_run P θ B J s MA Mc hMc s 0 [rootRec P] hroot
  refine ⟨h1, h2.trans ?_⟩
  show (1 : ℚ) + 0 ≤ 1
  simp

/-- **Node CN-H3 (the herded centre masses; v1 sub-node).**  Source (Theorem 2, proof step 4):
"Herding preserves the mass at each state, and extension preserves the total mass. So
`Σ_u m_u ≤ 1`."  The frozen statement (`CITNNodes.lean`, `CritFPTAS.CITN.centres_mass`),
verbatim. -/
theorem centres_mass_proof (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ)
    (hMc : 1 ≤ Mc) :
    (∀ c ∈ centres P θ B J MA Mc s, 0 < c.m) ∧
      ((centres P θ B J MA Mc s).map HRec.m).sum ≤ 1 :=
  centres_mass hd P θ B J MA Mc s hMc

end CritFPTAS.CITN.N
