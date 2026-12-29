import CritFPTAS.PublicTableLemmas

/-!
# Public tables: non-vacuity of the table gauge (GAPS.md P17)

Source: `proof/algorithm.md` §2 (the contact ball: "One matrix at each departure reads all trials
jointly, also seeing the current raw data. … Each matrix and each of the two endpoint vectors has
operator or Euclidean norm at most one."), and GAPS.md P17 ("A formal non-vacuity lemma is part of
the fix").

`IsTableReading.abs_le` / `InGaugeT.abs_le` give the inclusion of the gauge-`N` ball in the
sup-norm ball of radius `N`.  Here we show that the inclusion is **strict**, on a concrete directed
problem and the empty table (no trials: the matrices see only the time, the incoming dart and the
raw letter).

## The example (`d = 2`, vertices `Fin 5`)

`o = 0` (the root) is adjacent to `x = 1` and `y = 2`; `x` is adjacent to `o`, `b = 3`, `b' = 4`.
Slots list the neighbours other than the arrival vertex in increasing order.  From the root:
* `a₁ = (id, 0)` moves to `x` deleting nothing;
* `a₂ = (swap, 1)` deletes slot `1` (`y`) and moves to `x`.

Both arrive at `x` from `o` (the same dart, at the same time `1`).  At `x`:
* `b₁ = (id, 0)` moves to `b`; `b₂ = (swap, 0)` moves to `b'`.

The four level-2 histories `aᵢ bⱼ` are live (`nv_live`).  `nvH` is the `2 × 2` Hadamard sign
pattern `H(aᵢ, bⱼ) = (+1, +1; +1, −1)` on them and `0` elsewhere; `|nvH| ≤ 1` (`nvH_abs_le`).

## The bound

For a reading `g` of the empty table the step-2 matrix is `M_b = M(1, some o, x, b, ∅)` for both
`a₁, a₂`, and `x_a = M(0, none, o, a, ∅) u` has norm `≤ 1`.  So
`Φ(g) = ∑ H(a,b) g(a b) = ⟪v, M_{b₁}(x₁ + x₂)⟫ + ⟪v, M_{b₂}(x₁ − x₂)⟫`, and
`|Φ(g)| ≤ ‖x₁ + x₂‖ + ‖x₁ − x₂‖ ≤ 2√2` by the parallelogram law (`nvPhi_reading_le`), whereas
`Φ(nvH) = 4`.  Hence `nvH` has no table gauge `N < √2` (`not_inGaugeT_nvH`), in particular not
gauge `1`: the gauge-`1` ball is strictly smaller than the sup-norm unit ball
(`exists_bounded_not_inGaugeT_one`).

**Scope (honest).** This is non-vacuity for the empty table.  For a table whose trials read the
past types of *all* vertices, the reports reconstruct the history and the gauge ball at live
histories is essentially the sup-norm ball; what excludes such tables in the source is the
(A2)/tuple-length budget, which this lemma does not use.  (That remark is not formalized.)
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

namespace NonVac

/-! ## The directed problem -/

/-- The (directed pairs of) edges: `o–x`, `o–y`, `x–b`, `x–b'` with `o, x, y, b, b' = 0, 1, 2, 3, 4`. -/
def edges : List (Fin 5 × Fin 5) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 3), (3, 1), (1, 4), (4, 1)]

/-- The example graph. -/
def G : SimpleGraph (Fin 5) where
  Adj a b := (a, b) ∈ edges
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable ((a, b) ∈ edges))

/-- Slots: the neighbours of `v` other than the arrival vertex `p`, in increasing order. -/
def slots (v : Fin 5) (p : Option (Fin 5)) (j : Fin 2) : Option (Fin 5) :=
  (((List.finRange 5).filter fun u => decide ((v, u) ∈ edges)).filter
    fun u => decide (p ≠ some u))[j.val]?

theorem slot_adj : ∀ v p j u, slots v p j = some u → G.Adj v u ∧ p ≠ some u := by decide

theorem slot_inj : ∀ v p j k u, slots v p j = some u → slots v p k = some u → j = k := by decide

theorem slot_cover : ∀ v p u, u ∈ (Finset.univ : Finset (Fin 5)) → G.Adj v u → p ≠ some u →
    (p = none → v = 0) → (∀ x, p = some x → G.Adj v x) → ∃ j, slots v p j = some u := by decide

/-- The example directed problem (`d = 2`, `S` = all five vertices, root `o = 0`). -/
def P : DirectedProblem (Fin 5) 2 where
  G := G
  decAdj := inferInstance
  S := Finset.univ
  root := 0
  root_mem := Finset.mem_univ _
  slots := slots
  slot_adj := slot_adj
  slot_inj := slot_inj
  slot_cover := slot_cover

/-- From the root: move to `x` (slot `0`), deleting nothing. -/
def a₁ : Letter 2 := (1, 0)
/-- From the root: delete slot `1` (`y`), move to `x` (slot `0`). -/
def a₂ : Letter 2 := (Equiv.swap 0 1, 1)
/-- From `x` (entered from `o`): move to `b` (slot `0`). -/
def b₁ : Letter 2 := (1, 0)
/-- From `x` (entered from `o`): move to `b'` (slot `1`). -/
def b₂ : Letter 2 := (Equiv.swap 0 1, 0)

theorem a₁_ne_a₂ : a₁ ≠ a₂ := by decide
theorem b₁_ne_b₂ : b₁ ≠ b₂ := by decide

/-- The level-2 history "`a`, then `b`". -/
def hist (a b : Letter 2) : Word 2 2 := ext (ext (hroot 2) a) b

/-- After `a₁` or `a₂` the walk is at `x = 1`, entered from `o = 0`. -/
theorem run_a {a : Letter 2} (ha : a = a₁ ∨ a = a₂) :
    ∃ st, P.run (ext (hroot 2) a) = some st ∧ st.pred = some 0 ∧ st.cur = 1 := by
  have h : (P.run (ext (hroot 2) a)).map (fun st => (st.pred, st.cur)) = some (some 0, 1) := by
    rcases ha with rfl | rfl <;> decide
  rcases hr : P.run (ext (hroot 2) a) with _ | st
  · simp [hr] at h
  · simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨st, rfl, h.1, h.2⟩

/-- The four histories are live. -/
theorem nv_live : P.live (hist a₁ b₁) ∧ P.live (hist a₁ b₂) ∧ P.live (hist a₂ b₁) ∧
    P.live (hist a₂ b₂) := by
  unfold DirectedProblem.live
  decide

/-! ## The Hadamard function -/

/-- The `2 × 2` Hadamard sign pattern on `{a₁, a₂} × {b₁, b₂}`, `0` elsewhere. -/
noncomputable def sign (a b : Letter 2) : ℝ :=
  if a = a₁ then (if b = b₁ then 1 else if b = b₂ then 1 else 0)
  else if a = a₂ then (if b = b₁ then 1 else if b = b₂ then -1 else 0) else 0

/-- `nvH`: the Hadamard pattern on the four level-2 histories `aᵢ bⱼ` (`w 1` the first letter,
`w 0` the second), `0` at all other histories. -/
noncomputable def nvH : Fn 2 := fun t w =>
  if h : t = 2 then sign (w ⟨1, by omega⟩) (w ⟨0, by omega⟩) else 0

theorem nvH_hist (a b : Letter 2) : nvH 2 (hist a b) = sign a b := rfl

/-- `nvH` is bounded by `1`. -/
theorem nvH_abs_le (t : ℕ) (w : Word 2 t) : |nvH t w| ≤ 1 := by
  unfold nvH sign
  split_ifs <;> norm_num

/-- The test functional `Φ(f) = ∑_{a,b} H(a,b) f(a b)`. -/
def nvPhi (f : Fn 2) : ℝ :=
  f 2 (hist a₁ b₁) + f 2 (hist a₁ b₂) + f 2 (hist a₂ b₁) - f 2 (hist a₂ b₂)

theorem nvPhi_nvH : nvPhi nvH = 4 := by
  simp only [nvPhi, nvH_hist, sign, if_true, if_neg b₁_ne_b₂.symm, if_neg a₁_ne_a₂.symm]
  norm_num

/-! ## Readings of the empty table -/

/-- At a live departure, the step of a reading of the empty table is its matrix at the empty
report. -/
theorem tableStep_empty {V : Type*} [DecidableEq V] {d : ℕ} (Q : DirectedProblem V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d (PublicTable.empty V d).k E)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) {st : WalkState V} (h : Q.run w = some st) :
    tableStep Q (PublicTable.empty V d) M w ℓ = M t st.pred st.cur ℓ (fun i => i.elim0) := by
  have : IsEmpty (Fin (PublicTable.empty V d).k) := Fin.isEmpty'
  have hall : ∀ T : Fin (PublicTable.empty V d).k → List V, T = fun i => i.elim0 :=
    fun T => funext fun i => i.elim0
  simp only [tableStep, h]
  rw [Finset.sum_eq_single_of_mem (fun i => i.elim0) (Fintype.mem_piFinset.2 fun i => i.elim0)
    (fun b _ hb => absurd (hall b) hb)]
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  congr 1
  funext i
  exact i.elim0

/-- The value of a reading of the empty table at `a b`: `⟪v, M_b x_a⟫` with
`x_a = M(0, none, o, a, ∅) u` and `M_b = M(1, some o, x, b, ∅)` — the second matrix does not depend
on `a ∈ {a₁, a₂}`. -/
theorem tableAgg_hist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E)
    (M : TableMats (Fin 5) 2 (PublicTable.empty (Fin 5) 2).k E) {a : Letter 2} (ha : a = a₁ ∨ a = a₂)
    (b : Letter 2) :
    tableAgg P (PublicTable.empty (Fin 5) 2) u M 2 (hist a b) =
      M 1 (some 0) 1 b (fun i => i.elim0) (M 0 none 0 a (fun i => i.elim0) u) := by
  obtain ⟨st, hst, hp, hc⟩ := run_a ha
  have h0 : P.run (hroot 2) = some ⟨P.S, P.root, none⟩ := P.run_root
  show tableStep P _ M (ext (hroot 2) a) b (tableStep P _ M (hroot 2) a u) = _
  rw [tableStep_empty P M _ _ h0, tableStep_empty P M _ _ hst, hp, hc]
  rfl

/-- `‖x + y‖ + ‖x − y‖ ≤ 2√2` for `‖x‖, ‖y‖ ≤ 1` (parallelogram law). -/
theorem norm_add_add_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ + ‖x - y‖ ≤ 2 * Real.sqrt 2 := by
  have hpar := parallelogram_law_with_norm ℝ x y
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  have hA := norm_nonneg (x + y)
  have hB := norm_nonneg (x - y)
  have h8 : (‖x + y‖ + ‖x - y‖) ^ 2 ≤ 8 := by
    nlinarith [sq_nonneg (‖x + y‖ - ‖x - y‖), mul_le_mul hx hx hx0 zero_le_one,
      mul_le_mul hy hy hy0 zero_le_one]
  calc ‖x + y‖ + ‖x - y‖ = Real.sqrt ((‖x + y‖ + ‖x - y‖) ^ 2) :=
        (Real.sqrt_sq (add_nonneg hA hB)).symm
    _ ≤ Real.sqrt 8 := Real.sqrt_le_sqrt h8
    _ = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]

/-- **The Hadamard test of a reading of the empty table is at most `2√2`.** -/
theorem nvPhi_reading_le {g : Fn 2} (hg : IsTableReading P (PublicTable.empty (Fin 5) 2) g) :
    |nvPhi g| ≤ 2 * Real.sqrt 2 := by
  obtain ⟨E, _, _, u, v, M, hu, hv, hM, hgv⟩ := hg
  set e : Fin (PublicTable.empty (Fin 5) 2).k → TrialReport (Fin 5) 2 := fun i => i.elim0
  set x₁ := M 0 none 0 a₁ e u
  set x₂ := M 0 none 0 a₂ e u
  set M₁ := M 1 (some 0) 1 b₁ e
  set M₂ := M 1 (some 0) 1 b₂ e
  have hx : ∀ a, ‖M 0 none 0 a e u‖ ≤ 1 := fun a =>
    calc ‖M 0 none 0 a e u‖ ≤ ‖M 0 none 0 a e‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := mul_le_mul (hM _ _ _ _ _) hu (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hphi : nvPhi g = ⟪v, M₁ (x₁ + x₂)⟫ + ⟪v, M₂ (x₁ - x₂)⟫ := by
    simp only [nvPhi, hgv, tableAgg_hist u M (Or.inl rfl), tableAgg_hist u M (Or.inr rfl)]
    rw [map_add, map_sub, inner_add_right, inner_sub_right]
    ring
  have hterm : ∀ (A : E →L[ℝ] E) (z : E), ‖A‖ ≤ 1 → |⟪v, A z⟫| ≤ ‖z‖ := fun A z hA =>
    calc |⟪v, A z⟫| ≤ ‖v‖ * ‖A z‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul hv ((A.le_opNorm z).trans (by
          calc ‖A‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
            _ = ‖z‖ := one_mul _)) (norm_nonneg _) zero_le_one
      _ = ‖z‖ := one_mul _
  rw [hphi]
  calc |⟪v, M₁ (x₁ + x₂)⟫ + ⟪v, M₂ (x₁ - x₂)⟫|
      ≤ |⟪v, M₁ (x₁ + x₂)⟫| + |⟪v, M₂ (x₁ - x₂)⟫| := abs_add_le _ _
    _ ≤ ‖x₁ + x₂‖ + ‖x₁ - x₂‖ :=
        add_le_add (hterm _ _ (hM _ _ _ _ _)) (hterm _ _ (hM _ _ _ _ _))
    _ ≤ 2 * Real.sqrt 2 := norm_add_add_norm_sub_le (hx a₁) (hx a₂)

/-- **Non-vacuity (GAPS.md P17).** On the example problem and the empty table, the Hadamard
function `nvH` — bounded by `1` (`nvH_abs_le`) and supported on four live level-2 histories — has
no table gauge `N < √2`. -/
theorem not_inGaugeT_nvH {N : ℝ} (hN : N < Real.sqrt 2) :
    ¬ InGaugeT P (PublicTable.empty (Fin 5) 2) N nvH := by
  rintro ⟨ι, _, c, g, hc, hg, hf⟩
  have hphi : nvPhi nvH = ∑ i, c i * nvPhi (g i) := by
    simp only [nvPhi]
    rw [hf, hf, hf, hf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hle : nvPhi nvH ≤ N * (2 * Real.sqrt 2) := by
    rw [hphi]
    calc ∑ i, c i * nvPhi (g i) ≤ ∑ i, |c i * nvPhi (g i)| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ = ∑ i, |c i| * |nvPhi (g i)| := by simp_rw [abs_mul]
      _ ≤ ∑ i, |c i| * (2 * Real.sqrt 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (nvPhi_reading_le (hg i)) (abs_nonneg _)
      _ = (∑ i, |c i|) * (2 * Real.sqrt 2) := by rw [Finset.sum_mul]
      _ ≤ N * (2 * Real.sqrt 2) := mul_le_mul_of_nonneg_right hc (by positivity)
  rw [nvPhi_nvH] at hle
  nlinarith

/-- In particular `nvH` does not have table gauge `1` (`1 < √2`). -/
theorem not_inGaugeT_one_nvH : ¬ InGaugeT P (PublicTable.empty (Fin 5) 2) 1 nvH :=
  not_inGaugeT_nvH (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- **The gauge-`1` ball of the empty table is strictly smaller than the sup-norm unit ball** (the
converse of `InGaugeT.abs_le` fails). -/
theorem exists_bounded_not_inGaugeT_one :
    ∃ f : Fn 2, (∀ t (w : Word 2 t), |f t w| ≤ 1) ∧
      ¬ InGaugeT P (PublicTable.empty (Fin 5) 2) 1 f :=
  ⟨nvH, nvH_abs_le, not_inGaugeT_one_nvH⟩

end NonVac

end CritFPTAS
