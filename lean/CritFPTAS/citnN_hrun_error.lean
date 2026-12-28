import CritFPTAS.citnDefsNodes

/-!
# citn node `hrun_error` (Node CN-H2: Theorem 2 for the centre herding `hRun`)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.hrun_error` (v1 sub-node
of CN-B2); its type is `P_hrun_error` (`citnDefsNodes.lean`; the skeleton checks
`example : P_hrun_error := @hrun_error`).  Proved here as
`N.hrun_error : P_herd_approx → P_hrun_error`, assuming the frozen node `herd_approx` (CN-H1), as
the plan allows (design report §12.5.3, `may_assume = [herd_approx]`).

Source (contact.md §5.2): "**Theorem 2 (per-state herding) [RIGOROUS].**
`|T̂ − T| ≤ s·γ·(β/√M + √(8ζ))`. *Proof.* 1. Put `V_j = Σ_{(p,m)∈𝓛_j} m⟨Φ_j(p),Λ_{j,u(p)}⟩`. …
3. Herding at `u` replaces `Σ_c m_cΦ_j(p_c) = m_u g_u` by `(m_u/M)ΣΦ_j(p_{c_i})`. By Lemma 1 and
Cauchy–Schwarz against `Λ_{j,u}`, this changes `V` by at most `m_u γ(β/√M + √(8ζ))`. 4. Herding
preserves the mass at each state, and extension preserves the total mass. So `Σ_u m_u ≤ 1`.
5. Sum over `j = 1..s`."  (Constant `16` of CN-H1 in place of `8`.)

## Proof

Potential `V_j(recs) = Σ_{c ∈ recs} m_c ⟪Ψ j u_c E_c D_c, Λ j u_c⟫`, mass `m(recs) = Σ m_c` (in `ℝ`).

1. **Extension preserves the potential** (`hrun_error_cons_eq`): every candidate of `hExtend P c`
   has mass `c.m / nL d` and key `x.1 = x.2.u` (`hrun_error_mem_hExtend`), so by `hcons`
   `m_c ⟪Ψ j c, Λ j u_c⟫ = Σ_{x ∈ hExtend P c} x.2.m ⟪Ψ (j+1) x.2, Λ (j+1) x.2.u⟫`; and the candidate
   mass is `≤ m_c` (`hrun_error_mass_hExtend`: at most one candidate per letter of `lettersQ d`).
2. **Split by pools** (`hrun_error_step`): `hStep = (groupK Lc).flatMap (hPool …)`; the extended
   potential regroups by pools (`sum_groupK`); every record of a pool has `u = key`, `Inv (j+1)` and
   `m ≥ 0` (`mem_groupK`).
3. **One pool** (`hrun_error_pool_core`): for the pool `l` with mass `m_t > 0`, weights
   `w_i = m_i/m_t`, vectors `f_i = Ψ (j+1) u E_i D_i` (`‖f_i‖ ≤ β`), table `Km` read through
   `Array.ofFn`/`getD` (`hrun_error_tab`; entries `hGram … u c_i c_k`, `ζ`-close to `⟪f_i, f_k⟫` by
   `hGr`): `herd_approx` bounds `Dv = M_c⁻¹ Σ_{k ∈ idx} f_k − Σ_i w_i f_i` by `β/√M_c + √(16ζ)`;
   the herded potential minus the pool potential is `m_t ⟪Dv, Λ (j+1) u⟫` (regrouping `idx` by
   counts, `hrun_error_count`; dropping the filter, `hrun_error_sum_filter`), bounded by
   `m_t ‖Dv‖ γ` (Cauchy–Schwarz). The herded mass is `(Σ_i count_i) m_t/M_c = m_t`
   (`herd_length`). If `m_t = 0`, all masses vanish and both sides are `0`.
4. **Triangle inequality over pools** (`hrun_error_abs_sum_le`), then **telescoping over the cuts**
   (`hrun_error_run`, by induction on the number of remaining cuts, with the invariant "every
   record satisfies `Inv j` and has `m ≥ 0`"): the error is `≤ r · m(recs) · γ(β/√M_c + √(16ζ))`;
   at the root `m = 1`, `r = s`.

Positivity `0 < m` and `Σ m ≤ 1` (the hint's invariants) are not needed: nonnegativity of the
masses and the factor `m(recs)` in the per-cut bound suffice (the root has mass `1`).

## Reuse

ENGINE-A (`engaN_herdPool_error.lean`, `engaN_step_error.lean`, `engaDefsEng.lean`): the proofs of
`EngA.N.herdPool_error_core`, `EngA.N.step_error`, `EngA.pot_runFrom_of` adapted (records `HRec`,
potential with `Ψ`, `Λ`, error `γ(β/√M + √(16ζ))` from `herd_approx` instead of `1/√M` from
`norm_herd_sub_le`); the private helpers `herdPool_error_tab`, `herdPool_error_sum_filter`,
`herdPool_error_count`, `step_error_sum_flatMap`, `step_error_abs_sum_le` restated (they are
`private`; the last one over `ℝ` with a multiplicative constant).
`CriticalCounting.Walks.HardCore.Sample.groupK`, `sum_groupK`, `mem_groupK` (SampleList.lean);
`CriticalCounting.Walks.herd_length` (Average.lean); Mathlib `Fin.sum_univ_fun_getElem`,
`Finset.sum_list_map_count`, `Finset.sum_subset`, `Fin.sum_univ_def`, `Rat.cast_list_sum`,
`List.sum_map_mul_left`, `List.sum_le_sum`, `List.mem_flatMap`, `List.length_flatMap`,
`List.map_congr_left`, `sum_inner`, `inner_sub_left`, `real_inner_smul_left`,
`abs_real_inner_le_norm`, `Finset.sum_eq_zero_iff_of_nonneg`, `Nat.cast_smul_eq_nsmul`,
`abs_sub_le`, `abs_add_le`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN CritFPTAS.EngA CritFPTAS.KEnum
open scoped RealInnerProductSpace
open CriticalCounting.Walks.HardCore.Sample (groupK sum_groupK mem_groupK)

/-! ### Generic list lemmas (restated from ENGINE-A's private helpers) -/

/-- The sum of `h` over a `flatMap` (restatement of ENGINE-A's `step_error_sum_flatMap`). -/
private theorem hrun_error_sum_flatMap {α β M : Type*} [AddCommMonoid M] (L : List α)
    (F : α → List β) (h : β → M) :
    ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

/-- The triangle inequality over a list with a multiplicative constant `K`. -/
private theorem hrun_error_abs_sum_le {α : Type*} (G : List α) (a b m : α → ℝ) (K : ℝ)
    (h : ∀ g ∈ G, |a g - b g| ≤ m g * K) :
    |(G.map a).sum - (G.map b).sum| ≤ (G.map m).sum * K := by
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h g List.mem_cons_self
    have h2 := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    calc |(a g + (G.map a).sum) - (b g + (G.map b).sum)|
        = |(a g - b g) + ((G.map a).sum - (G.map b).sum)| := by congr 1; ring
      _ ≤ |a g - b g| + |(G.map a).sum - (G.map b).sum| := abs_add_le _ _
      _ ≤ m g * K + (G.map m).sum * K := add_le_add h1 h2
      _ = (m g + (G.map m).sum) * K := by ring

/-- Reading an `Array.ofFn` table through `getD` (ENGINE-A's `herdPool_error_tab`). -/
private theorem hrun_error_tab {n : ℕ} (f : Fin n → Fin n → ℚ) (i k : Fin n) :
    ((Array.ofFn fun i : Fin n => Array.ofFn fun k : Fin n => f i k).getD i.val #[]).getD
      k.val 0 = f i k := by
  simp

/-- Dropping a filter whose rejected elements contribute zero (ENGINE-A's
`herdPool_error_sum_filter`). -/
private theorem hrun_error_sum_filter {α β : Type*} [AddCommMonoid β] (L : List α)
    (p : α → Bool) (h : α → β) (hz : ∀ a, p a = false → h a = 0) :
    ((L.filter p).map h).sum = (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hp : p a
    · simp [hp, ih, hz a hp]
    · simp [hp, ih]

/-- Regrouping a sum over a list of indices by multiplicities (ENGINE-A's
`herdPool_error_count`). -/
private theorem hrun_error_count {n : ℕ} {β : Type*} [AddCommMonoid β]
    (idx : List (Fin n)) (f : Fin n → β) : (idx.map f).sum = ∑ i, idx.count i • f i := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.2 h)), zero_smul]

section Herd

variable {V : Type} [DecidableEq V] {d : ℕ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The extension step `hExtend` -/

/-- A candidate of `hExtend P c` is keyed by its own state and has mass `c.m / nL d`. -/
private theorem hrun_error_mem_hExtend (P : DirectedProblem V d) (c : HRec V d)
    (x : WSt V × HRec V d) (hx : x ∈ hExtend P c) : x.1 = x.2.u ∧ x.2.m = c.m / nL d := by
  unfold hExtend at hx
  obtain ⟨ℓ, -, hℓ⟩ := List.mem_flatMap.1 hx
  dsimp only at hℓ
  split_ifs at hℓ with h1 h2
  · simp at hℓ
  · simp at hℓ
  · rw [List.mem_singleton] at hℓ
    subst hℓ
    exact ⟨rfl, rfl⟩

/-- At most one candidate per letter of `lettersQ d`. -/
private theorem hrun_error_length_hExtend (P : DirectedProblem V d) (c : HRec V d) :
    (hExtend P c).length ≤ nL d := by
  unfold hExtend nL
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 1 ?_).trans (by simp)
  intro k hk
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hk
  dsimp only
  split_ifs <;> simp

/-- Extension does not increase the mass. -/
private theorem hrun_error_mass_hExtend (P : DirectedProblem V d) (c : HRec V d) (hc : 0 ≤ c.m) :
    ((hExtend P c).map fun x => (x.2.m : ℝ)).sum ≤ (c.m : ℝ) := by
  have e : ((hExtend P c).map fun x => (x.2.m : ℝ)) =
      (hExtend P c).map fun _ => ((c.m : ℝ) / (nL d : ℝ)) := by
    refine List.map_congr_left fun x hx => ?_
    rw [(hrun_error_mem_hExtend P c x hx).2]
    push_cast
    rfl
  rw [e, List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hl : ((hExtend P c).length : ℝ) ≤ (nL d : ℝ) := by
    exact_mod_cast hrun_error_length_hExtend P c
  have hcR : (0 : ℝ) ≤ c.m := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos (nL d) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero, mul_zero]
    exact hcR
  · have hnR : (0 : ℝ) < (nL d : ℝ) := by exact_mod_cast hpos
    calc ((hExtend P c).length : ℝ) * ((c.m : ℝ) / (nL d : ℝ))
        ≤ (nL d : ℝ) * ((c.m : ℝ) / (nL d : ℝ)) :=
          mul_le_mul_of_nonneg_right hl (div_nonneg hcR hnR.le)
      _ = (c.m : ℝ) := by field_simp

/-- **Extension preserves the potential** (from the consistency identity `hcons`). -/
private theorem hrun_error_cons_eq (P : DirectedProblem V d) (c : HRec V d) (a : ℝ)
    (t : WSt V × HRec V d → ℝ) (h : a = ((hExtend P c).map t).sum / (nL d : ℝ)) :
    (c.m : ℝ) * a = ((hExtend P c).map fun x => (x.2.m : ℝ) * t x).sum := by
  have e : ((hExtend P c).map fun x => (x.2.m : ℝ) * t x) =
      (hExtend P c).map fun x => ((c.m : ℝ) / (nL d : ℝ)) * t x := by
    refine List.map_congr_left fun x hx => ?_
    rw [(hrun_error_mem_hExtend P c x hx).2]
    push_cast
    rfl
  rw [e, List.sum_map_mul_left, h]
  ring

/-! ### One pool (Theorem 2, proof step 3, with Lemma 1 = `herd_approx`) -/

/-- One pool, indexed by `g i = l[i]`, with the weights `wv` and the table `K` given by their
values. -/
private theorem hrun_error_pool_core (H_herd_approx : P_herd_approx.{0})
    (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (hMc : 1 ≤ Mc)
    (Ψ' : WSt V → List V → List (V × MoveType V d) → F) (Λ' : WSt V → F) (u : WSt V)
    (β γ ζ : ℝ) (l : List (HRec V d)) (hl : 0 < l.length)
    (hu : ∀ c ∈ l, c.u = u) (hm : ∀ c ∈ l, 0 ≤ c.m)
    (hΨ : ∀ c ∈ l, ‖Ψ' c.u c.E c.D‖ ≤ β) (hΛ : ‖Λ' u‖ ≤ γ)
    (hGr : ∀ c ∈ l, ∀ c' ∈ l, |(Gr c c' : ℝ) - ⟪Ψ' c.u c.E c.D, Ψ' c'.u c'.E c'.D⟫| ≤ ζ)
    (g : Fin l.length → HRec V d) (hg : ∀ i, g i = l[i.1])
    (wv : Fin l.length → ℚ) (hwv : ∀ i, wv i = (g i).m / (l.map HRec.m).sum)
    (K : Fin l.length → Fin l.length → ℚ) (hK : ∀ i k, K i k = Gr (g i) (g k)) :
    let idx := CriticalCounting.Walks.herd Mc wv K
    let recs : List (HRec V d) :=
      ((List.finRange l.length).filter fun i => decide (i ∈ idx)).map
        fun i => ⟨(g i).u, (g i).E, (g i).D, (idx.count i : ℚ) * (l.map HRec.m).sum / Mc⟩
    |(recs.map fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫).sum -
        (l.map fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫).sum| ≤
      (l.map fun c => (c.m : ℝ)).sum * (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) ∧
    (recs.map fun c => (c.m : ℝ)).sum = (l.map fun c => (c.m : ℝ)).sum ∧
    ∀ c' ∈ recs, (∃ c ∈ l, c'.u = c.u ∧ c'.E = c.E ∧ c'.D = c.D) ∧ 0 ≤ c'.m := by
  intro idx recs
  set mt : ℚ := (l.map HRec.m).sum with hmt
  have hmt0 : 0 ≤ mt := List.sum_nonneg fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact hm c hc
  have hgmem : ∀ i, g i ∈ l := fun i => by rw [hg]; exact List.getElem_mem _
  have hsumQ : ∀ f : HRec V d → ℚ, ∑ i, f (g i) = (l.map f).sum := fun f => by
    simp_rw [hg]; exact Fin.sum_univ_fun_getElem l f
  have hsumR : ∀ f : HRec V d → ℝ, ∑ i, f (g i) = (l.map f).sum := fun f => by
    simp_rw [hg]; exact Fin.sum_univ_fun_getElem l f
  have hmtR : ((mt : ℚ) : ℝ) = (l.map fun c => (c.m : ℝ)).sum := by
    rw [hmt, Rat.cast_list_sum, List.map_map]
    rfl
  have hMR : (0 : ℝ) < Mc := by exact_mod_cast hMc
  have hMne : (Mc : ℝ) ≠ 0 := hMR.ne'
  have hlen : idx.length = Mc := CriticalCounting.Walks.herd_length Mc wv K hl
  have hcnt : ∑ i, (idx.count i : ℝ) = Mc := by
    have := hrun_error_count idx (fun _ => (1 : ℝ))
    simp only [nsmul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
    rw [← this, hlen]
  -- every `m`-weighted sum over `recs` is a sum over `Fin l.length`
  have hrecs : ∀ G : HRec V d → ℝ, (∀ c : HRec V d, c.m = 0 → G c = 0) →
      (recs.map G).sum = ∑ i, G ⟨(g i).u, (g i).E, (g i).D, (idx.count i : ℚ) * mt / Mc⟩ := by
    intro G hG
    simp only [recs, List.map_map]
    rw [hrun_error_sum_filter, Fin.sum_univ_def]
    · rfl
    · intro i hi
      apply hG
      have : idx.count i = 0 := List.count_eq_zero_of_not_mem (by simpa using hi)
      simp [this]
  -- the mass of the pool is preserved
  have hmass : (recs.map fun c => (c.m : ℝ)).sum = (l.map fun c => (c.m : ℝ)).sum := by
    rw [hrecs (fun c => (c.m : ℝ)) (fun c hc => by simp [hc]), ← hmtR]
    push_cast
    rw [← Finset.sum_div, ← Finset.sum_mul, hcnt]
    field_simp
  -- the records keep the triples of the pool and have nonnegative masses
  have hrb : ∀ c' ∈ recs, (∃ c ∈ l, c'.u = c.u ∧ c'.E = c.E ∧ c'.D = c.D) ∧ 0 ≤ c'.m := by
    intro c' hc'
    simp only [recs, List.mem_map] at hc'
    obtain ⟨i, -, rfl⟩ := hc'
    exact ⟨⟨g i, hgmem i, rfl, rfl, rfl⟩,
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hmt0) (Nat.cast_nonneg _)⟩
  refine ⟨?_, hmass, hrb⟩
  -- the herded potential and the pool potential as sums over `Fin l.length`
  have hpot : (recs.map fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫).sum =
      ∑ i, (idx.count i : ℝ) * (mt : ℝ) / Mc * ⟪Ψ' (g i).u (g i).E (g i).D, Λ' u⟫ := by
    rw [hrecs _ (fun c hc => by simp [hc])]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [hu (g i) (hgmem i)]
    push_cast
    ring
  have htgt : (l.map fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫).sum =
      ∑ i, ((g i).m : ℝ) * ⟪Ψ' (g i).u (g i).E (g i).D, Λ' u⟫ := by
    rw [← hsumR (fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu (g i) (hgmem i)]
  rw [hpot, htgt, ← hmtR]
  rcases hmt0.lt_or_eq with hpos | hzero
  · -- `m_t > 0`: Lemma 1 (`herd_approx`) and Cauchy–Schwarz
    have hw0 : ∀ i, 0 ≤ wv i := fun i => by
      rw [hwv]; exact div_nonneg (hm _ (hgmem i)) hmt0
    have hw1 : ∑ i, wv i = 1 := by
      simp_rw [hwv]
      rw [← Finset.sum_div, hsumQ HRec.m]
      exact div_self hpos.ne'
    have hf : ∀ i, ‖Ψ' (g i).u (g i).E (g i).D‖ ≤ β := fun i => hΨ _ (hgmem i)
    have hKf : ∀ i k, |(K i k : ℝ) - ⟪Ψ' (g i).u (g i).E (g i).D, Ψ' (g k).u (g k).E (g k).D⟫|
        ≤ ζ := fun i k => by
      rw [hK]; exact hGr _ (hgmem i) _ (hgmem k)
    set f : Fin l.length → F := fun i => Ψ' (g i).u (g i).E (g i).D with hf_def
    set Dv : F := (Mc : ℝ)⁻¹ • (idx.map f).sum - ∑ i, (wv i : ℝ) • f i with hDv
    have herr : ‖Dv‖ ≤ β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ) :=
      H_herd_approx Mc hMc wv K f β ζ hf hw0 hw1 hKf
    have hD : ⟪Dv, Λ' u⟫ = (Mc : ℝ)⁻¹ * ∑ i, (idx.count i : ℝ) * ⟪f i, Λ' u⟫ -
        ∑ i, (wv i : ℝ) * ⟪f i, Λ' u⟫ := by
      simp only [Dv, inner_sub_left, real_inner_smul_left, sum_inner]
      rw [hrun_error_count idx f, sum_inner]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
    have hmtR' : (mt : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hdiff : ∑ i, (idx.count i : ℝ) * (mt : ℝ) / Mc * ⟪f i, Λ' u⟫ -
        ∑ i, ((g i).m : ℝ) * ⟪f i, Λ' u⟫ = (mt : ℝ) * ⟪Dv, Λ' u⟫ := by
      rw [hD, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hwv]
      push_cast
      field_simp
    rw [hdiff, abs_mul, abs_of_nonneg (by exact_mod_cast hmt0)]
    have hmtR0 : (0 : ℝ) ≤ mt := by exact_mod_cast hmt0
    calc (mt : ℝ) * |⟪Dv, Λ' u⟫| ≤ (mt : ℝ) * (‖Dv‖ * ‖Λ' u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm Dv (Λ' u)) hmtR0
      _ ≤ (mt : ℝ) * ((β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)) * γ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul herr hΛ (norm_nonneg _) ((norm_nonneg _).trans herr)) hmtR0
      _ = (mt : ℝ) * (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) := by ring
  · -- `m_t = 0`: every mass vanishes
    have hm0 : ∀ i, (g i).m = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => (g i).m)
        (fun i _ => hm _ (hgmem i))).1 (by rw [hsumQ HRec.m]; exact hzero.symm)
      exact fun i => h i (Finset.mem_univ i)
    rw [← hzero]
    simp [hm0]

/-- **One pool** (Theorem 2, proof step 3): herding the pool `l` (state `u`) with the Gram `Gr`
changes the potential by at most `m_u γ(β/√M_c + √(16ζ))`, keeps the mass and the triples
`(u, E, D)` of the pool. -/
private theorem hrun_error_pool (H_herd_approx : P_herd_approx.{0})
    (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) (hMc : 1 ≤ Mc)
    (Ψ' : WSt V → List V → List (V × MoveType V d) → F) (Λ' : WSt V → F) (u : WSt V)
    (β γ ζ : ℝ) (l : List (HRec V d))
    (hu : ∀ c ∈ l, c.u = u) (hm : ∀ c ∈ l, 0 ≤ c.m)
    (hΨ : ∀ c ∈ l, ‖Ψ' c.u c.E c.D‖ ≤ β) (hΛ : ‖Λ' u‖ ≤ γ)
    (hGr : ∀ c ∈ l, ∀ c' ∈ l, |(Gr c c' : ℝ) - ⟪Ψ' c.u c.E c.D, Ψ' c'.u c'.E c'.D⟫| ≤ ζ) :
    |((hPool Gr Mc l).map fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫).sum -
        (l.map fun c => (c.m : ℝ) * ⟪Ψ' c.u c.E c.D, Λ' c.u⟫).sum| ≤
      (l.map fun c => (c.m : ℝ)).sum * (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) ∧
    ((hPool Gr Mc l).map fun c => (c.m : ℝ)).sum = (l.map fun c => (c.m : ℝ)).sum ∧
    ∀ c' ∈ hPool Gr Mc l, (∃ c ∈ l, c'.u = c.u ∧ c'.E = c.E ∧ c'.D = c.D) ∧ 0 ≤ c'.m := by
  cases l with
  | nil => simp [hPool]
  | cons c0 cs =>
    exact hrun_error_pool_core H_herd_approx Gr Mc hMc Ψ' Λ' u β γ ζ (c0 :: cs) (by simp) hu hm
      hΨ hΛ hGr (fun i => (c0 :: cs).getD i.val c0) (fun i => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some])
      (fun i => ((c0 :: cs).getD i.val c0).m / ((c0 :: cs).map HRec.m).sum) (fun _ => rfl)
      (fun i k => ((Array.ofFn fun i : Fin (c0 :: cs).length =>
          Array.ofFn fun k : Fin (c0 :: cs).length =>
            Gr ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)).getD i.val #[]).getD
          k.val 0)
      (fun i k => hrun_error_tab
        (fun i k => Gr ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)) i k)

/-! ### One cut (Theorem 2, proof steps 2–4) -/

/-- **One cut of the centre herding**: the potential changes by at most
`m(recs) γ(β/√M_c + √(16ζ))`, the mass does not increase, and the records keep the invariant. -/
private theorem hrun_error_step (H_herd_approx : P_herd_approx.{0}) (P : DirectedProblem V d)
    (θ B : ℚ) (J s MA Mc : ℕ) (hMc : 1 ≤ Mc)
    (Inv : ℕ → WSt V → List V → List (V × MoveType V d) → Prop)
    (Ψ : ℕ → WSt V → List V → List (V × MoveType V d) → F) (Λ : ℕ → WSt V → F)
    (β γ ζ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hIS : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D → ∀ x ∈ hExtend P c,
      Inv (j + 1) x.2.u x.2.E x.2.D)
    (hΨ : ∀ j ≤ s, ∀ u E D, Inv j u E D → ‖Ψ j u E D‖ ≤ β)
    (hΛ : ∀ j ≤ s, ∀ u, ‖Λ j u‖ ≤ γ)
    (hcons : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D →
      ⟪Ψ j c.u c.E c.D, Λ j c.u⟫ =
        ((hExtend P c).map fun x => ⟪Ψ (j + 1) x.2.u x.2.E x.2.D, Λ (j + 1) x.2.u⟫).sum /
          (nL d : ℝ))
    (hGr : ∀ j < s, ∀ c c' : HRec V d, Inv (j + 1) c.u c.E c.D →
      Inv (j + 1) c'.u c'.E c'.D → c.u = c'.u →
      |(hGram P θ B J s MA (s - (j + 1)) c.u c c' : ℝ) -
          ⟪Ψ (j + 1) c.u c.E c.D, Ψ (j + 1) c'.u c'.E c'.D⟫| ≤ ζ)
    (j : ℕ) (hj : j < s) (recs : List (HRec V d))
    (hr : ∀ c ∈ recs, Inv j c.u c.E c.D ∧ 0 ≤ c.m) :
    |((hStep P θ B J s MA Mc j recs).map fun c =>
          (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum -
        (recs.map fun c => (c.m : ℝ) * ⟪Ψ j c.u c.E c.D, Λ j c.u⟫).sum| ≤
      (recs.map fun c => (c.m : ℝ)).sum *
        (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) ∧
    ((hStep P θ B J s MA Mc j recs).map fun c => (c.m : ℝ)).sum ≤
      (recs.map fun c => (c.m : ℝ)).sum ∧
    ∀ c ∈ hStep P θ B J s MA Mc j recs, Inv (j + 1) c.u c.E c.D ∧ 0 ≤ c.m := by
  have hKb0 : 0 ≤ γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)) :=
    mul_nonneg hγ (add_nonneg (div_nonneg hβ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  -- the candidates, keyed by their new state
  have hLcP : ∀ p ∈ recs.flatMap (hExtend P),
      p.1 = p.2.u ∧ Inv (j + 1) p.2.u p.2.E p.2.D ∧ 0 ≤ p.2.m := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
    obtain ⟨h1, h2⟩ := hrun_error_mem_hExtend P c p hpc
    refine ⟨h1, hIS j hj c (hr c hc).1 p hpc, ?_⟩
    rw [h2]
    exact div_nonneg (hr c hc).2 (Nat.cast_nonneg _)
  -- the records of a pool share the pool's state
  have hpoolP : ∀ g ∈ groupK (recs.flatMap (hExtend P)), ∀ c ∈ g.2,
      c.u = g.1 ∧ Inv (j + 1) c.u c.E c.D ∧ 0 ≤ c.m := by
    intro g hg c hc
    obtain ⟨h1, h2, h3⟩ := hLcP (g.1, c) (mem_groupK hg c hc)
    exact ⟨h1.symm, h2, h3⟩
  -- one pool
  have hH : ∀ g ∈ groupK (recs.flatMap (hExtend P)),
      |((hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2).map fun c =>
            (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum -
          (g.2.map fun c => (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum| ≤
        (g.2.map fun c => (c.m : ℝ)).sum *
          (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) ∧
      ((hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2).map fun c => (c.m : ℝ)).sum =
        (g.2.map fun c => (c.m : ℝ)).sum ∧
      ∀ c' ∈ hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2,
        (∃ c ∈ g.2, c'.u = c.u ∧ c'.E = c.E ∧ c'.D = c.D) ∧ 0 ≤ c'.m := by
    intro g hg
    refine hrun_error_pool H_herd_approx (hGram P θ B J s MA (s - (j + 1)) g.1) Mc hMc
      (Ψ (j + 1)) (Λ (j + 1)) g.1 β γ ζ g.2 (fun c hc => (hpoolP g hg c hc).1)
      (fun c hc => (hpoolP g hg c hc).2.2)
      (fun c hc => hΨ (j + 1) hj _ _ _ (hpoolP g hg c hc).2.1) (hΛ (j + 1) hj g.1) ?_
    intro c hc c' hc'
    have e := (hpoolP g hg c hc).1
    rw [← e]
    exact hGr j hj c c' (hpoolP g hg c hc).2.1 (hpoolP g hg c' hc').2.1
      (e.trans (hpoolP g hg c' hc').1.symm)
  have hstep : hStep P θ B J s MA Mc j recs =
      (groupK (recs.flatMap (hExtend P))).flatMap fun g =>
        hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2 := rfl
  -- step 2: the potential of the cut, split by pools
  have hpot1 : ((hStep P θ B J s MA Mc j recs).map fun c =>
        (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum =
      ((groupK (recs.flatMap (hExtend P))).map fun g =>
        ((hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2).map fun c =>
          (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum).sum := by
    rw [hstep]
    exact hrun_error_sum_flatMap _ _ _
  -- steps 1–2: extension preserves the potential, which regroups by pools
  have hpot2 : (recs.map fun c => (c.m : ℝ) * ⟪Ψ j c.u c.E c.D, Λ j c.u⟫).sum =
      ((groupK (recs.flatMap (hExtend P))).map fun g =>
        (g.2.map fun c => (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum).sum := by
    refine Eq.trans ?_ (sum_groupK (M := ℝ) (recs.flatMap (hExtend P))
      (fun _ c => (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫)).symm
    show _ = ((recs.flatMap (hExtend P)).map fun p =>
      (p.2.m : ℝ) * ⟪Ψ (j + 1) p.2.u p.2.E p.2.D, Λ (j + 1) p.2.u⟫).sum
    rw [hrun_error_sum_flatMap]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact hrun_error_cons_eq P c _ (fun x => ⟪Ψ (j + 1) x.2.u x.2.E x.2.D, Λ (j + 1) x.2.u⟫)
      (hcons j hj c (hr c hc).1)
  -- step 4: the pool masses add up to at most the mass of the records
  have hmassG : ((groupK (recs.flatMap (hExtend P))).map fun g =>
      (g.2.map fun c => (c.m : ℝ)).sum).sum ≤ (recs.map fun c => (c.m : ℝ)).sum := by
    have e := sum_groupK (M := ℝ) (recs.flatMap (hExtend P)) (fun _ c => (c.m : ℝ))
    refine (le_of_eq e).trans ?_
    show ((recs.flatMap (hExtend P)).map fun p => (p.2.m : ℝ)).sum ≤ _
    rw [hrun_error_sum_flatMap]
    exact List.sum_le_sum fun c hc => hrun_error_mass_hExtend P c (hr c hc).2
  refine ⟨?_, ?_, ?_⟩
  · -- step 3 summed over the pools (triangle inequality)
    rw [hpot1, hpot2]
    refine (hrun_error_abs_sum_le (groupK (recs.flatMap (hExtend P))) _ _
      (fun g => (g.2.map fun c => (c.m : ℝ)).sum) _ (fun g hg => (hH g hg).1)).trans ?_
    exact mul_le_mul_of_nonneg_right hmassG hKb0
  · -- the mass does not increase
    have e : ((hStep P θ B J s MA Mc j recs).map fun c => (c.m : ℝ)).sum =
        ((groupK (recs.flatMap (hExtend P))).map fun g =>
          (g.2.map fun c => (c.m : ℝ)).sum).sum := by
      rw [hstep, hrun_error_sum_flatMap]
      congr 1
      exact List.map_congr_left fun g hg => (hH g hg).2.1
    rw [e]
    exact hmassG
  · -- the records keep the invariant
    intro c hc
    rw [hstep] at hc
    obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.1 hc
    obtain ⟨⟨c0, hc0, hu, hE, hD⟩, hm⟩ := (hH g hg).2.2 c hcg
    refine ⟨?_, hm⟩
    rw [hu, hE, hD]
    exact (hpoolP g hg c0 hc0).2.1

/-! ### Summing over the cuts (Theorem 2, proof step 5) -/

/-- **The telescope over `hRun`**: from cut `j` with `r` cuts remaining, the potential changes by
at most `r · m(recs) · γ(β/√M_c + √(16ζ))`. -/
private theorem hrun_error_run (H_herd_approx : P_herd_approx.{0}) (P : DirectedProblem V d)
    (θ B : ℚ) (J s MA Mc : ℕ) (hMc : 1 ≤ Mc)
    (Inv : ℕ → WSt V → List V → List (V × MoveType V d) → Prop)
    (Ψ : ℕ → WSt V → List V → List (V × MoveType V d) → F) (Λ : ℕ → WSt V → F)
    (β γ ζ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hIS : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D → ∀ x ∈ hExtend P c,
      Inv (j + 1) x.2.u x.2.E x.2.D)
    (hΨ : ∀ j ≤ s, ∀ u E D, Inv j u E D → ‖Ψ j u E D‖ ≤ β)
    (hΛ : ∀ j ≤ s, ∀ u, ‖Λ j u‖ ≤ γ)
    (hcons : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D →
      ⟪Ψ j c.u c.E c.D, Λ j c.u⟫ =
        ((hExtend P c).map fun x => ⟪Ψ (j + 1) x.2.u x.2.E x.2.D, Λ (j + 1) x.2.u⟫).sum /
          (nL d : ℝ))
    (hGr : ∀ j < s, ∀ c c' : HRec V d, Inv (j + 1) c.u c.E c.D →
      Inv (j + 1) c'.u c'.E c'.D → c.u = c'.u →
      |(hGram P θ B J s MA (s - (j + 1)) c.u c c' : ℝ) -
          ⟪Ψ (j + 1) c.u c.E c.D, Ψ (j + 1) c'.u c'.E c'.D⟫| ≤ ζ) :
    ∀ (r j : ℕ) (recs : List (HRec V d)), j + r ≤ s →
      (∀ c ∈ recs, Inv j c.u c.E c.D ∧ 0 ≤ c.m) →
      |((hRun P θ B J s MA Mc j r recs).map fun c =>
            (c.m : ℝ) * ⟪Ψ (j + r) c.u c.E c.D, Λ (j + r) c.u⟫).sum -
          (recs.map fun c => (c.m : ℝ) * ⟪Ψ j c.u c.E c.D, Λ j c.u⟫).sum| ≤
        (r : ℝ) * ((recs.map fun c => (c.m : ℝ)).sum *
          (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)))) := by
  have hKb0 : 0 ≤ γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)) :=
    mul_nonneg hγ (add_nonneg (div_nonneg hβ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  intro r
  induction r with
  | zero =>
    intro j recs _ _
    simp [hRun]
  | succ r ih =>
    intro j recs hjr hr
    obtain ⟨h1, h2, h3⟩ := hrun_error_step H_herd_approx P θ B J s MA Mc hMc Inv Ψ Λ β γ ζ hβ hγ
      hIS hΨ hΛ hcons hGr j (by omega) recs hr
    have ih' := ih (j + 1) (hStep P θ B J s MA Mc j recs) (by omega) h3
    rw [show j + (r + 1) = j + 1 + r by omega]
    simp only [hRun]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc _ ≤ |((hRun P θ B J s MA Mc (j + 1) r (hStep P θ B J s MA Mc j recs)).map fun c =>
              (c.m : ℝ) * ⟪Ψ (j + 1 + r) c.u c.E c.D, Λ (j + 1 + r) c.u⟫).sum -
            ((hStep P θ B J s MA Mc j recs).map fun c =>
              (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum| +
          |((hStep P θ B J s MA Mc j recs).map fun c =>
              (c.m : ℝ) * ⟪Ψ (j + 1) c.u c.E c.D, Λ (j + 1) c.u⟫).sum -
            (recs.map fun c => (c.m : ℝ) * ⟪Ψ j c.u c.E c.D, Λ j c.u⟫).sum| :=
          abs_sub_le _ _ _
      _ ≤ (r : ℝ) * (((hStep P θ B J s MA Mc j recs).map fun c => (c.m : ℝ)).sum *
              (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)))) +
            (recs.map fun c => (c.m : ℝ)).sum *
              (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) := add_le_add ih' h1
      _ ≤ (r : ℝ) * ((recs.map fun c => (c.m : ℝ)).sum *
              (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)))) +
            (recs.map fun c => (c.m : ℝ)).sum *
              (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))) := by
          gcongr
      _ = ((r + 1 : ℕ) : ℝ) * ((recs.map fun c => (c.m : ℝ)).sum *
              (γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)))) := by
          push_cast; ring

end Herd

/-! ### The node -/

/-- **Node CN-H2 (contact.md Theorem 2 for the centre herding `hRun`)**, from CN-H1
(`herd_approx`).  Source (§5.2): "`|T̂ − T| ≤ s·γ·(β/√M + √(8ζ))`. … 3. Herding at `u` replaces
`Σ_c m_cΦ_j(p_c) = m_u g_u` by `(m_u/M)ΣΦ_j(p_{c_i})`. By Lemma 1 and Cauchy–Schwarz against
`Λ_{j,u}`, this changes `V` by at most `m_u γ(β/√M + √(8ζ))`. 4. Herding preserves the mass at
each state, and extension preserves the total mass. … 5. Sum over `j = 1..s`." (constant `16`). -/
theorem hrun_error (H_herd_approx : P_herd_approx.{0}) : P_hrun_error := by
  intro V _ _ d _hd P θ B J s MA Mc hMc F _ _ Inv Ψ Λ β γ ζ hβ hγ _hζ hI0 hIS hΨ hΛ hcons hGr
  have hroot : ∀ c ∈ [rootRec P], Inv 0 c.u c.E c.D ∧ 0 ≤ c.m := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨hI0, by simp [rootRec]⟩
  have key := hrun_error_run H_herd_approx P θ B J s MA Mc hMc Inv Ψ Λ β γ ζ hβ hγ hIS hΨ hΛ
    hcons hGr s 0 [rootRec P] (by omega) hroot
  have e1 : ([rootRec P].map fun c => (c.m : ℝ) * ⟪Ψ 0 c.u c.E c.D, Λ 0 c.u⟫).sum =
      ⟪Ψ 0 (rootRec P).u (rootRec P).E (rootRec P).D, Λ 0 (rootRec P).u⟫ := by
    simp [rootRec]
  have e2 : ([rootRec P].map fun c => (c.m : ℝ)).sum = 1 := by
    simp [rootRec]
  rw [e1, e2, Nat.zero_add] at key
  show |((hRun P θ B J s MA Mc 0 s [rootRec P]).map fun c =>
      (c.m : ℝ) * ⟪Ψ s c.u c.E c.D, Λ s c.u⟫).sum -
        ⟪Ψ 0 (rootRec P).u (rootRec P).E (rootRec P).D, Λ 0 (rootRec P).u⟫| ≤
      (s : ℝ) * γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ))
  refine key.trans (le_of_eq ?_)
  ring

section Verbatim

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The frozen statement `CritFPTAS.CITN.hrun_error` (`CITNNodes.lean`, v1), restated verbatim with
the assumed frozen node `herd_approx` (`P_herd_approx`) as an explicit hypothesis. -/
theorem hrun_error_proof (H_herd_approx : P_herd_approx.{0}) (hd : 1 ≤ d)
    (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ)
    (hMc : 1 ≤ Mc) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Inv : ℕ → WSt V → List V → List (V × MoveType V d) → Prop)
    (Ψ : ℕ → WSt V → List V → List (V × MoveType V d) → F) (Λ : ℕ → WSt V → F)
    (β γ ζ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hζ : 0 ≤ ζ)
    (hI0 : Inv 0 (rootRec P).u (rootRec P).E (rootRec P).D)
    (hIS : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D → ∀ x ∈ hExtend P c,
      Inv (j + 1) x.2.u x.2.E x.2.D)
    (hΨ : ∀ j ≤ s, ∀ u E D, Inv j u E D → ‖Ψ j u E D‖ ≤ β)
    (hΛ : ∀ j ≤ s, ∀ u, ‖Λ j u‖ ≤ γ)
    (hcons : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D →
      ⟪Ψ j c.u c.E c.D, Λ j c.u⟫ =
        ((hExtend P c).map fun x => ⟪Ψ (j + 1) x.2.u x.2.E x.2.D, Λ (j + 1) x.2.u⟫).sum /
          (nL d : ℝ))
    (hGr : ∀ j < s, ∀ c c' : HRec V d, Inv (j + 1) c.u c.E c.D →
      Inv (j + 1) c'.u c'.E c'.D → c.u = c'.u →
      |(hGram P θ B J s MA (s - (j + 1)) c.u c c' : ℝ) -
          ⟪Ψ (j + 1) c.u c.E c.D, Ψ (j + 1) c'.u c'.E c'.D⟫| ≤ ζ) :
    |((centres P θ B J MA Mc s).map fun c => (c.m : ℝ) * ⟪Ψ s c.u c.E c.D, Λ s c.u⟫).sum -
        ⟪Ψ 0 (rootRec P).u (rootRec P).E (rootRec P).D, Λ 0 (rootRec P).u⟫| ≤
      (s : ℝ) * γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)) :=
  hrun_error H_herd_approx hd P θ B J s MA Mc hMc Inv Ψ Λ β γ ζ hβ hγ hζ hI0 hIS hΨ hΛ hcons hGr

end Verbatim

end CritFPTAS.CITN.N
