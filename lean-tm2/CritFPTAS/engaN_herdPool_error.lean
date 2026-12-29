import CritFPTAS.engaDefsEng

/-!
# enga node `herdPool_error` (Node E-HERD: herding one pool)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.herdPool_error` (v1);
its type is `P_herdPool_error` (`engaDefsEng.lean`; the skeleton checks `example :
P_herdPool_error := @herdPool_error`). Proved here as
`N.herdPool_error : P_exInt_gram_rep → P_herdPool_error`, assuming the node `exInt_gram_rep`
(E-REP), as the plan allows (`reports/ENGA-design.md` §12.5.3).

Source (contact.md §5.2, Theorem 2, proof step 3): "Herding at `u` replaces
`Σ_c m_cΦ_j(p_c) = m_u g_u` by `(m_u/M)ΣΦ_j(p_{c_i})`. By Lemma 1 and Cauchy–Schwarz against
`Λ_{j,u}`, this changes `V` by at most `m_u γ(β/√M + √(8ζ))`" (here `β = γ = 1`, `ζ = 0`); and
"Herding preserves the mass at each state".

## Proof

For the pool `l = c0 :: cs` (the empty pool gives `[]` and `0 ≤ 0`), write `g i = l[i]`,
`m_t = Σ m`, and take `Λ`, `Φ` from `exInt_gram_rep` at `(j, r, u)`. Put
`v_i = w_i • Φ(E_i)` (`‖v_i‖ ≤ 1`) and `a_i = w_i · exInt(E_i) = ⟪v_i, Λ⟫`.

* The table `K` read through `Array.ofFn`/`getD` is `gramE (g i) (g k) = ⟪v_i, v_k⟫`
  (`herdPool_error_tab`, then `avoid (E ++ E') = ⟪Φ E, Φ E'⟫`).
* The records of `herdPool` are the indices of `finRange` occurring in `idx = herd M (m/m_t) K`
  with mass `count_i · m_t / M`; dropping the filter changes no `m`-weighted sum
  (`herdPool_error_sum_filter`), so `pot = Σ_i count_i m_t/M · a_i` and the mass is
  `(Σ_i count_i) m_t/M = |idx| m_t/M = m_t` (`herdPool_error_count`, `herd_length`).
* If `m_t > 0`: with `D = M⁻¹ Σ_{k∈idx} v_k − Σ_i (m_i/m_t) v_i`, `pot − target = m_t ⟪D, Λ⟫`,
  and `|m_t⟪D, Λ⟫| ≤ m_t ‖D‖ ‖Λ‖ ≤ m_t/√M` by Lemma 1.1 (`norm_herd_sub_le`) and `‖Λ‖ ≤ 1`.
* If `m_t = 0`: every `m_i = 0`, so both sides vanish.

## Reuse

`CriticalCounting.Walks.norm_herd_sub_le` (Lemma 1.1; the same lemma as the root wrapper
`CritFPTAS.herd_mean_error`, used directly to avoid importing `IntegScalar`),
`CriticalCounting.Walks.herd_length`; Mathlib `Finset.sum_list_map_count`,
`Fin.sum_univ_fun_getElem`, `Fin.sum_univ_def`, `Finset.sum_subset`, `sum_inner`,
`real_inner_smul_left`, `real_inner_smul_right`, `abs_real_inner_le_norm`,
`Finset.sum_eq_zero_iff_of_nonneg`, `Nat.cast_smul_eq_nsmul`; core `Array.getElem_ofFn`,
`Array.size_ofFn`, `List.getD_eq_getElem?_getD`, `List.getElem?_eq_getElem`.
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA
open scoped RealInnerProductSpace

/-- Reading the `Array.ofFn` Gram table of `herdPool` through `getD`. -/
private theorem herdPool_error_tab {n : ℕ} (f : Fin n → Fin n → ℚ) (i k : Fin n) :
    ((Array.ofFn fun i : Fin n => Array.ofFn fun k : Fin n => f i k).getD i.val #[]).getD
      k.val 0 = f i k := by
  simp

/-- Dropping a filter whose rejected elements contribute zero. -/
private theorem herdPool_error_sum_filter {α β : Type*} [AddCommMonoid β] (L : List α)
    (p : α → Bool) (h : α → β) (hz : ∀ a, p a = false → h a = 0) :
    ((L.filter p).map h).sum = (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hp : p a
    · simp [hp, ih, hz a hp]
    · simp [hp, ih]

/-- Regrouping a sum over a list of indices by multiplicities. -/
private theorem herdPool_error_count {n : ℕ} {β : Type*} [AddCommMonoid β]
    (idx : List (Fin n)) (f : Fin n → β) : (idx.map f).sum = ∑ i, idx.count i • f i := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.2 h)), zero_smul]

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- The node for an abstract nonempty pool `l`, indexed by `g i = l[i]`, with the weights `wv`
and a Gram table `K` given by their values. -/
private theorem herdPool_error_core (I : Inst U X) (M j r : ℕ) (hM : 1 ≤ M) (u : U)
    (l : List (Cand X)) (hl : 0 < l.length) (hcs : CandBd l)
    (Λ : EuclideanSpace ℝ (Fin r → Fin I.L)) (Φ : List X → EuclideanSpace ℝ (Fin r → Fin I.L))
    (hΛ : ‖Λ‖ ≤ 1) (hΦ : ∀ E, ‖Φ E‖ ≤ 1) (hInt : ∀ E, (exInt I j r u E : ℝ) = ⟪Φ E, Λ⟫)
    (hAv : ∀ E E', (avoid I (E ++ E') u r : ℝ) = ⟪Φ E, Φ E'⟫)
    (g : Fin l.length → Cand X) (hg : ∀ i, g i = l[i.1])
    (wv : Fin l.length → ℚ) (hwv : ∀ i, wv i = (g i).m / (l.map Cand.m).sum)
    (K : Fin l.length → Fin l.length → ℚ) (hK : ∀ i k, K i k = gramE I u r (g i) (g k)) :
    let idx := CriticalCounting.Walks.herd M wv K
    let recs : List (Rec U X) :=
      ((List.finRange l.length).filter fun i => decide (i ∈ idx)).map
        fun i => ⟨u, (g i).E, (g i).w, (idx.count i : ℚ) * (l.map Cand.m).sum / M⟩
    |((pot I j r recs : ℚ) : ℝ) - ((l.map fun c => c.m * c.w * exInt I j r u c.E).sum : ℝ)| ≤
      ((l.map Cand.m).sum : ℝ) / Real.sqrt (M : ℝ) ∧
    mass recs = (l.map Cand.m).sum ∧ RecBd recs := by
  intro idx recs
  set mt : ℚ := (l.map Cand.m).sum with hmt
  have hmt0 : 0 ≤ mt := List.sum_nonneg fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hcs c hc).2
  have hgmem : ∀ i, g i ∈ l := fun i => by rw [hg]; exact List.getElem_mem _
  have hsumQ : ∀ f : Cand X → ℚ, ∑ i, f (g i) = (l.map f).sum := fun f => by
    simp_rw [hg]; exact Fin.sum_univ_fun_getElem l f
  have hMQ : (0 : ℚ) < M := by exact_mod_cast hM
  have hlen : idx.length = M := CriticalCounting.Walks.herd_length M wv K hl
  have hcnt : ∑ i, (idx.count i : ℚ) = M := by
    have := herdPool_error_count idx (fun _ => (1 : ℚ))
    simp only [nsmul_eq_mul, mul_one, List.map_const', List.sum_replicate] at this
    rw [← this, hlen]
  -- every `m`-weighted sum over `recs` is a sum over `Fin l.length`
  have hrecs : ∀ F : Rec U X → ℚ, (∀ c : Rec U X, c.m = 0 → F c = 0) →
      (recs.map F).sum = ∑ i, F ⟨u, (g i).E, (g i).w, (idx.count i : ℚ) * mt / M⟩ := by
    intro F hF
    simp only [recs, List.map_map]
    rw [herdPool_error_sum_filter, Fin.sum_univ_def]
    · rfl
    · intro i hi
      apply hF
      have : idx.count i = 0 := List.count_eq_zero_of_not_mem (by simpa using hi)
      simp [this]
  -- mass
  have hmass : mass recs = mt := by
    unfold mass
    rw [hrecs Rec.m (fun c hc => hc)]
    rw [← Finset.sum_div, ← Finset.sum_mul, hcnt]
    field_simp
  -- bounds of the records
  have hrb : RecBd recs := by
    intro c hc
    simp only [recs, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact ⟨(hcs _ (hgmem i)).1,
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hmt0) (Nat.cast_nonneg _)⟩
  refine ⟨?_, hmass, hrb⟩
  -- the potential and the target as sums over `Fin l.length`
  have hpotQ : pot I j r recs =
      ∑ i, (idx.count i : ℚ) * mt / M * ((g i).w * exInt I j r u (g i).E) := by
    unfold pot
    rw [hrecs _ (fun c hc => by simp [hc])]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htgtQ : (l.map fun c => c.m * c.w * exInt I j r u c.E).sum =
      ∑ i, (g i).m * ((g i).w * exInt I j r u (g i).E) := by
    rw [← hsumQ]
    exact Finset.sum_congr rfl fun i _ => by ring
  set a : Fin l.length → ℝ := fun i => (((g i).w * exInt I j r u (g i).E : ℚ) : ℝ) with ha_def
  set v : Fin l.length → EuclideanSpace ℝ (Fin r → Fin I.L) :=
    fun i => ((g i).w : ℝ) • Φ (g i).E with hv_def
  have ha : ∀ i, a i = ⟪v i, Λ⟫ := fun i => by
    simp only [a, v, real_inner_smul_left, ← hInt]; push_cast; rfl
  have hpotR : ((pot I j r recs : ℚ) : ℝ) = ∑ i, (idx.count i : ℝ) * (mt : ℝ) / M * a i := by
    rw [hpotQ, Rat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [a]; push_cast; ring
  have htgtR : (((l.map fun c => c.m * c.w * exInt I j r u c.E).sum : ℚ) : ℝ) =
      ∑ i, ((g i).m : ℝ) * a i := by
    rw [htgtQ, Rat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [a]; push_cast; ring
  have hsqrt : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  rcases hmt0.lt_or_eq with hpos | hzero
  · -- `m_t > 0`: Lemma 1.1 and Cauchy–Schwarz
    have hw0 : ∀ i, 0 ≤ wv i := fun i => by
      rw [hwv]; exact div_nonneg (hcs _ (hgmem i)).2 hmt0
    have hw1 : ∑ i, wv i = 1 := by
      simp_rw [hwv]
      rw [← Finset.sum_div, hsumQ Cand.m]
      exact div_self hpos.ne'
    have hv : ∀ i, ‖v i‖ ≤ 1 := fun i => by
      simp only [v, norm_smul, Real.norm_eq_abs]
      have h1 : |((g i).w : ℝ)| ≤ 1 := by exact_mod_cast (hcs _ (hgmem i)).1
      calc |((g i).w : ℝ)| * ‖Φ (g i).E‖ ≤ 1 * 1 :=
            mul_le_mul h1 (hΦ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hKv : ∀ i k, (K i k : ℝ) = ⟪v i, v k⟫ := fun i k => by
      rw [hK]; unfold gramE; push_cast; rw [hAv]
      simp only [v, real_inner_smul_left, real_inner_smul_right]; ring
    set D : EuclideanSpace ℝ (Fin r → Fin I.L) :=
      (M : ℝ)⁻¹ • (idx.map v).sum - ∑ i, (wv i : ℝ) • v i with hD_def
    have herr : ‖D‖ ≤ 1 / Real.sqrt (M : ℝ) :=
      CriticalCounting.Walks.norm_herd_sub_le M hM wv K v hv hw0 hw1 hKv
    have hD : ⟪D, Λ⟫ = (M : ℝ)⁻¹ * ∑ i, (idx.count i : ℝ) * a i - ∑ i, (wv i : ℝ) * a i := by
      simp only [D, inner_sub_left, real_inner_smul_left, sum_inner, ha]
      rw [herdPool_error_count idx v, sum_inner]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
    have hdiff : ((pot I j r recs : ℚ) : ℝ) -
        (((l.map fun c => c.m * c.w * exInt I j r u c.E).sum : ℚ) : ℝ) = (mt : ℝ) * ⟪D, Λ⟫ := by
      rw [hpotR, htgtR, hD]
      have hmtR : (mt : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hMQ.ne'
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hwv]; push_cast
      field_simp
    rw [hdiff, abs_mul, abs_of_nonneg (by exact_mod_cast hmt0)]
    have hmtR0 : (0 : ℝ) ≤ mt := by exact_mod_cast hmt0
    calc (mt : ℝ) * |⟪D, Λ⟫| ≤ (mt : ℝ) * (‖D‖ * ‖Λ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm D Λ) hmtR0
      _ ≤ (mt : ℝ) * (1 / Real.sqrt (M : ℝ) * 1) := by
          gcongr
      _ = (mt : ℝ) / Real.sqrt (M : ℝ) := by ring
  · -- `m_t = 0`: every mass vanishes
    have hm0 : ∀ i, (g i).m = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => (g i).m)
        (fun i _ => (hcs _ (hgmem i)).2)).1 (by rw [hsumQ Cand.m]; exact hzero.symm)
      exact fun i => h i (Finset.mem_univ i)
    rw [hpotR, htgtR, ← hzero]
    simp [hm0]

/-- **Node E-HERD (Theorem 2, proof step 3)**, from E-REP. contact.md §5.2: "Herding at `u`
replaces `Σ_c m_cΦ_j(p_c) = m_u g_u` by `(m_u/M)ΣΦ_j(p_{c_i})`. By Lemma 1 and Cauchy–Schwarz
against `Λ_{j,u}`, this changes `V` by at most `m_u γ(β/√M + √(8ζ))`" (here `β = γ = 1`,
`ζ = 0`); and "Herding preserves the mass at each state". -/
theorem herdPool_error (H_exInt_gram_rep : P_exInt_gram_rep) : P_herdPool_error := by
  intro U X _ _ I hI M j r hM u cs hcs
  cases cs with
  | nil => simp [herdPool, pot, mass, RecBd]
  | cons c0 cs =>
    obtain ⟨Λ, Φ, hΛ, hΦ, hInt, hAv⟩ := H_exInt_gram_rep I hI j r u
    exact herdPool_error_core I M j r hM u (c0 :: cs) (by simp) hcs Λ Φ hΛ hΦ hInt hAv
      (fun i => (c0 :: cs).getD i.val c0) (fun i => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some])
      (fun i => ((c0 :: cs).getD i.val c0).m / ((c0 :: cs).map Cand.m).sum) (fun _ => rfl)
      (fun i k => ((Array.ofFn fun i : Fin (c0 :: cs).length =>
          Array.ofFn fun k : Fin (c0 :: cs).length =>
            gramE I u r ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)).getD
          i.val #[]).getD k.val 0)
      (fun i k => herdPool_error_tab
        (fun i k => gramE I u r ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)) i k)

/-- The node under the task's name: the implication from the frozen statement of
`exInt_gram_rep` (E-REP) to the frozen statement of `herdPool_error` (E-HERD). -/
theorem herdPool_error_proof (H_exInt_gram_rep : P_exInt_gram_rep) : P_herdPool_error :=
  herdPool_error H_exInt_gram_rep

end CritFPTAS.EngA.N
