import CritFPTAS.CITNMN_val
import CritFPTAS.CITNM_engCM_time

/-!
# Centre mass grids and list bounds for CN-M2

The pure centre records on level `j` have masses on `(CITN.nL d * Mc)^j`, at most `j*(d+1)` erased
vertices and at most `j` departures.  Reuses `CITN.N.centres_mass_ext_mem`,
`CITN.N.citN_size_hStep_le`, and `NV.hStepM_val`/`NV.hRunM_val`.  Searches in `CritFPTAS`,
`CriticalCounting`, and Mathlib found no centre-specific grid invariant.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.CG

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS CritFPTAS.EngA CritFPTAS.KEnum CritFPTAS.CITN CritFPTAS.CITNM
open CriticalCounting.Walks.HardCore.Sample (groupK)

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The shape of a live centre extension. -/
theorem hExtend_mem_shape (P : DirectedProblem V d) (c : HRec V d) (x : WSt V × HRec V d)
    (hx : x ∈ hExtend P c) :
    x.2.m = c.m / CITN.nL d ∧ 0 < CITN.nL d ∧ x.2.E.length ≤ c.E.length + (d + 1) ∧
      x.2.D.length ≤ c.D.length + 1 := by
  unfold hExtend at hx
  obtain ⟨ℓ, hℓ, hx⟩ := List.mem_flatMap.1 hx
  have hL : 0 < CITN.nL d := by
    change 0 < (lettersQ d).length
    exact List.length_pos_of_mem hℓ
  dsimp only at hx
  split_ifs at hx
  · simp at hx
  · simp at hx
  · rw [List.mem_singleton] at hx
    subst x
    refine ⟨rfl, hL, ?_, ?_⟩
    · simp only [List.length_append]
      exact Nat.add_le_add_left (N.engA_err_c_ers_le P wSpec 0 (c.u, 0, 0, 0) ℓ) _
    · cases c.u <;> simp [hType]

/-- The mass of a herded pool is on the next grid; record data are inherited from the pool. -/
theorem hPool_grid {A : ℕ} (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (cs : List (HRec V d))
    (hcs : ∀ c ∈ cs, OnGrid A 1 c.m ∧ 0 ≤ c.m ∧ c.E.length ≤ e ∧ c.D.length ≤ f)
    (hsum : (cs.map HRec.m).sum ≤ 1) :
    ∀ c ∈ hPool Gr Mc cs, OnGrid (A * Mc) 1 c.m ∧ 0 ≤ c.m ∧
      c.E.length ≤ e ∧ c.D.length ≤ f := by
  cases cs with
  | nil => simp [hPool]
  | cons c0 cs =>
    intro c hc
    simp only [hPool, List.mem_map] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    set mt : ℚ := ((c0 :: cs).map HRec.m).sum with hmt
    set idx := CriticalCounting.Walks.herd Mc _ _ with hidx
    have hget : (c0 :: cs).getD i.val c0 ∈ c0 :: cs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      exact List.getElem_mem _
    have hmi := hcs _ hget
    have hidxM : idx.length ≤ Mc := CriticalCounting.Walks.herd_length_le _ _ _
    have hmt0 : 0 ≤ mt := by
      rw [hmt]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact (hcs c hc).2.1
    obtain ⟨z, hz, -⟩ : OnGrid A ((c0 :: cs).length * 1) mt := by
      rw [hmt]
      simpa only [List.length_map] using OnGrid.list_sum (D := A) (B := 1) (l := (c0 :: cs).map HRec.m)
        (fun x hx => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          exact (hcs c hc).1)
    have hcnt : idx.count i ≤ Mc := (List.count_le_length).trans hidxM
    have hm0 : 0 ≤ (idx.count i : ℚ) * mt / Mc :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hmt0) (Nat.cast_nonneg _)
    have hm1 : (idx.count i : ℚ) * mt / Mc ≤ mt := by
      rcases Nat.eq_zero_or_pos Mc with h0 | hpos
      · rw [h0]
        simpa using hmt0
      · have hM : (0 : ℚ) < Mc := by exact_mod_cast hpos
        rw [div_le_iff₀ hM]
        have hc' : (idx.count i : ℚ) ≤ Mc := by exact_mod_cast hcnt
        nlinarith
    refine ⟨?_, hm0, hmi.2.2.1, hmi.2.2.2⟩
    rcases Nat.eq_zero_or_pos Mc with h0 | hpos
    · have hnil : idx = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [h0, hnil]
      exact OnGrid.zero.mono zero_le_one
    · refine ⟨idx.count i * z, ?_, ?_⟩
      · have hM : (Mc : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
        push_cast
        rw [← hz]
        field_simp
      · rw [abs_of_nonneg hm0]
        exact hm1.trans hsum

/-- One herding step advances the mass grid and the record-length bounds. -/
theorem hStep_grid {A : ℕ} (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ)
    (recs : List (HRec V d))
    (hrec : ∀ c ∈ recs, OnGrid A 1 c.m ∧ 0 ≤ c.m ∧ c.E.length ≤ e ∧ c.D.length ≤ f)
    (hmass : (recs.map HRec.m).sum ≤ 1) :
    ∀ c ∈ hStep P θ B J s MA Mc j recs,
      OnGrid (A * CITN.nL d * Mc) 1 c.m ∧ 0 ≤ c.m ∧ c.E.length ≤ e + (d + 1) ∧
        c.D.length ≤ f + 1 := by
  intro c hc
  unfold hStep at hc
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.1 hc
  have hgc : ∀ y ∈ g.2, OnGrid (A * CITN.nL d) 1 y.m ∧ 0 ≤ y.m ∧
      y.E.length ≤ e + (d + 1) ∧ y.D.length ≤ f + 1 := by
    intro y hy
    have hy' := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg y hy
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hy'
    obtain ⟨hm, hL, hE, hD⟩ := hExtend_mem_shape P r _ hx
    change y.m = r.m / CITN.nL d at hm
    change y.E.length ≤ r.E.length + (d + 1) at hE
    change y.D.length ≤ r.D.length + 1 at hD
    have hr' := hrec r hr
    refine ⟨?_, ?_, hE.trans (Nat.add_le_add_right hr'.2.2.1 _),
      hD.trans (Nat.add_le_add_right hr'.2.2.2 _)⟩
    · rw [hm]
      exact hr'.1.div_nat hL
    · rw [hm]
      exact div_nonneg hr'.2.1 (Nat.cast_nonneg _)
  have hsum : (g.2.map HRec.m).sum ≤ 1 := by
    have hnonneg : ∀ x ∈ (groupK (recs.flatMap (hExtend P))),
        0 ≤ (x.2.map HRec.m).sum := by
      intro g' hg'
      exact List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have hy' := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg' y hy
        obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hy'
        obtain ⟨hm, -⟩ := hExtend_mem_shape P r _ hx
        rw [hm]
        exact div_nonneg (hrec r hr).2.1 (Nat.cast_nonneg _)
    have hle : (g.2.map HRec.m).sum ≤
        ((groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map HRec.m).sum).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
        exact hnonneg g' hg') (g.2.map HRec.m).sum (List.mem_map_of_mem hg)
    have hgs : ((groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map HRec.m).sum).sum =
        ((recs.flatMap (hExtend P)).map fun p => p.2.m).sum :=
      CriticalCounting.Walks.HardCore.Sample.sum_groupK _
        (fun (_ : WSt V) (c : HRec V d) => c.m)
    rw [hgs] at hle
    refine hle.trans ?_
    have hcm : ((recs.flatMap (hExtend P)).map fun p => p.2.m).sum ≤
        (recs.map HRec.m).sum := by
      rw [CITN.N.centres_mass_sum_flatMap]
      exact List.sum_le_sum fun r hr => CITN.N.centres_mass_ext_sum_le P r (hrec r hr).2.1
    exact hcm.trans hmass
  have hm := hPool_grid (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2 hgc hsum c hc
  simpa [mul_assoc] using hm

/-- One herding step, with the pool-total mass bound made explicit. -/
theorem hStep_grid_of_mass {A : ℕ} (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ)
    (recs : List (HRec V d))
    (hrec : ∀ c ∈ recs, OnGrid A 1 c.m ∧ 0 ≤ c.m ∧ c.E.length ≤ e ∧ c.D.length ≤ f)
    (hmass : (recs.map HRec.m).sum ≤ 1) :
    ∀ c ∈ hStep P θ B J s MA Mc j recs,
      OnGrid (A * CITN.nL d * Mc) 1 c.m ∧ 0 ≤ c.m ∧ c.E.length ≤ e + (d + 1) ∧
        c.D.length ≤ f + 1 := by
  intro c hc
  unfold hStep at hc
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.1 hc
  have hgc : ∀ y ∈ g.2, OnGrid (A * CITN.nL d) 1 y.m ∧ 0 ≤ y.m ∧
      y.E.length ≤ e + (d + 1) ∧ y.D.length ≤ f + 1 := by
    intro y hy
    have hy' := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg y hy
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hy'
    obtain ⟨hm, hL, hE, hD⟩ := hExtend_mem_shape P r _ hx
    change y.m = r.m / CITN.nL d at hm
    change y.E.length ≤ r.E.length + (d + 1) at hE
    change y.D.length ≤ r.D.length + 1 at hD
    have hr' := hrec r hr
    refine ⟨?_, ?_, hE.trans (Nat.add_le_add_right hr'.2.2.1 _),
      hD.trans (Nat.add_le_add_right hr'.2.2.2 _)⟩
    · rw [hm]
      exact hr'.1.div_nat hL
    · rw [hm]
      exact div_nonneg hr'.2.1 (Nat.cast_nonneg _)
  have hsum : (g.2.map HRec.m).sum ≤ 1 := by
    have hnonneg : ∀ x ∈ (groupK (recs.flatMap (hExtend P))),
        0 ≤ (x.2.map HRec.m).sum := by
      intro g' hg'
      exact List.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have hy' := CriticalCounting.Walks.HardCore.Sample.mem_groupK hg' y hy
        obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hy'
        obtain ⟨hm, -⟩ := hExtend_mem_shape P r _ hx
        rw [hm]
        exact div_nonneg (hrec r hr).2.1 (Nat.cast_nonneg _)
    have hle : (g.2.map HRec.m).sum ≤
        ((groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map HRec.m).sum).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
        exact hnonneg g' hg') (g.2.map HRec.m).sum (List.mem_map_of_mem hg)
    have hgs : ((groupK (recs.flatMap (hExtend P))).map fun g => (g.2.map HRec.m).sum).sum =
        ((recs.flatMap (hExtend P)).map fun p => p.2.m).sum :=
      CriticalCounting.Walks.HardCore.Sample.sum_groupK _
        (fun (_ : WSt V) (c : HRec V d) => c.m)
    rw [hgs] at hle
    refine hle.trans ?_
    have hcm : ((recs.flatMap (hExtend P)).map fun p => p.2.m).sum ≤
        (recs.map HRec.m).sum := by
      rw [CITN.N.centres_mass_sum_flatMap]
      exact List.sum_le_sum fun r hr => CITN.N.centres_mass_ext_sum_le P r (hrec r hr).2.1
    exact hcm.trans hmass
  have hm := hPool_grid (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2 hgc hsum c hc
  simpa [mul_assoc] using hm

/-- The centre-run grid and record-data invariant. -/
theorem hRun_grid (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ) (hMc : 1 ≤ Mc) :
    ∀ (r j : ℕ) (recs : List (HRec V d)),
      (∀ c ∈ recs, OnGrid ((CITN.nL d * Mc) ^ j) 1 c.m ∧ 0 < c.m ∧
        c.E.length ≤ j * (d + 1) ∧ c.D.length ≤ j) →
      (recs.map HRec.m).sum ≤ 1 →
      ∀ c ∈ (hRunM P θ B J s MA Mc j r recs).val,
        OnGrid ((CITN.nL d * Mc) ^ (j + r)) 1 c.m ∧ 0 < c.m ∧
          c.E.length ≤ (j + r) * (d + 1) ∧ c.D.length ≤ j + r := by
  intro r
  induction r with
  | zero =>
    intro j recs hrec _ c hc
    simpa using hrec c hc
  | succ r ih =>
    intro j recs hrec hmass c hc
    rw [hRunM, val_bind] at hc
    have hpos : ∀ y ∈ (hStepM P θ B J s MA Mc j recs).val, 0 < y.m := by
      rw [NV.hStepM_val]
      exact (CITN.N.centres_mass_step P θ B J s MA Mc j hMc recs
        (fun x hx => (hrec x hx).2.1)).1
    have hsm : ((hStepM P θ B J s MA Mc j recs).val.map HRec.m).sum ≤ 1 := by
      rw [NV.hStepM_val]
      exact (CITN.N.centres_mass_step P θ B J s MA Mc j hMc recs
        (fun x hx => (hrec x hx).2.1)).2.trans hmass
    have hstep : ∀ y ∈ (hStepM P θ B J s MA Mc j recs).val,
        OnGrid ((CITN.nL d * Mc) ^ (j + 1)) 1 y.m ∧ 0 < y.m ∧
          y.E.length ≤ (j + 1) * (d + 1) ∧ y.D.length ≤ j + 1 := by
      intro y hy
      have hy' := hy
      rw [NV.hStepM_val] at hy'
      have hrecnn : ∀ x ∈ recs, OnGrid ((CITN.nL d * Mc) ^ j) 1 x.m ∧ 0 ≤ x.m ∧
          x.E.length ≤ j * (d + 1) ∧ x.D.length ≤ j :=
        fun x hx => ⟨(hrec x hx).1, (hrec x hx).2.1.le, (hrec x hx).2.2.1, (hrec x hx).2.2.2⟩
      have h := hStep_grid_of_mass (A := (CITN.nL d * Mc) ^ j) P θ B J s MA Mc j recs hrecnn hmass y hy'
      refine ⟨?_, hpos y hy, ?_, ?_⟩
      · simpa [pow_succ, mul_assoc] using h.1
      · simpa [Nat.add_mul] using h.2.2.1
      · exact h.2.2.2
    have hrec' := ih (j + 1) (hStepM P θ B J s MA Mc j recs).val hstep hsm c hc
    have he : j + 1 + r = j + (r + 1) := by omega
    simpa only [he] using hrec'

/-- Centre masses and record data at level `s`. -/
theorem centresM_grid (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ) (hMc : 1 ≤ Mc) :
    ∀ c ∈ (centresM P θ B J MA Mc s).val,
      OnGrid ((CITN.nL d * Mc) ^ s) 1 c.m ∧ 0 < c.m ∧
        c.E.length ≤ s * (d + 1) ∧ c.D.length ≤ s := by
  have hroot : ∀ c ∈ [rootRec P],
      OnGrid ((CITN.nL d * Mc) ^ 0) 1 c.m ∧ 0 < c.m ∧ c.E.length ≤ 0 * (d + 1) ∧ c.D.length ≤ 0 := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst c
    refine ⟨?_, one_pos, by simp [rootRec], by simp [rootRec]⟩
    change OnGrid ((CITN.nL d * Mc) ^ 0) 1 (1 : ℚ)
    exact OnGrid.natCast le_rfl
  have hm : (([rootRec P] : List (HRec V d)).map HRec.m).sum ≤ 1 := by simp [rootRec]
  simpa [centresM, rootRec] using hRun_grid P θ B J s MA Mc hMc s 0 [rootRec P] hroot hm

/-- The centre list has at most `|WSt V| * Mc` entries. -/
theorem centresM_length_le (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ) (hMc : 1 ≤ Mc) :
    (centresM P θ B J MA Mc s).val.length ≤ Fintype.card (WSt V) * Mc := by
  rw [NV.centresM_val]
  exact CITN.N.citN_size_centres_le P θ B J MA Mc s hMc

end CritFPTAS.CITNM.CG
