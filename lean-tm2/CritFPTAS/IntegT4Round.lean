import CritFPTAS.IntegT4Contract

/-!
# Satisfiability of `ContactIntSpecT`: real layered objectives and node RND (proved, round 1)

Design: `formalization/reports/I4-design.md`.

* `ObjRealT` — a layered objective with **real** cores (the unrounded signed matrix product of
  integration.md §4), its value `valR` (`GramSDP.mpObjective`), the bound `Bounded B`, key size.
* **RND `round_objReal`** — "Using sufficiently accurate rational entries changes each transition
  against arbitrary contractions by at most the sum over letters of the operator errors. This
  bound is independent of the test dimension. Telescoping from the unrounded contraction estimates
  gives total error at most `η/2` for inverse polynomial precisions."

  Proof: `rnd N x` rounds toward zero to the grid `1/N` (`|rnd − x| ≤ 1/N`, `|rnd| ≤ |x|`,
  `sizeQ ≤ 2 size N + 2`); `roundObj N o` rounds every entry.  With `L = len · r`,
  `agg_round_err` telescopes `‖A_j‖ ≤ L^j`, `‖A_j − B_j‖ ≤ (j+1) L^j / N` layer by layer (this is
  independent of the test space), so `|valT − valR| ≤ r (h+2) L^h / N` (`valT_round_err`).
  `N = (r (h+2) L^h + 1) ⌈1/η⌉` gives error `≤ η` and `size N ≤ 2 Y²`, so the size is `≤ Y^10`
  with `Y = r + len + keySize + h + ⌈1/η⌉ + 2`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ)

variable {d : ℕ}

/-! ## Real layered objectives -/

/-- **A layered objective with real cores** (the unrounded signed matrix product). -/
structure ObjRealT (V : Type) (d : ℕ) where
  /-- width -/
  r : ℕ
  /-- entries: a key and its real core -/
  ent : List (TKey V d × Matrix (Fin r) (Fin r) ℝ)
  /-- initial vector -/
  f : Fin r → ℝ
  /-- final vector -/
  e : Fin r → ℝ

namespace ObjRealT

variable {V : Type} [DecidableEq V]

/-- The cores, layer by layer (as in `ObjRepT.cores`). -/
noncomputable def cores (o : ObjRealT V d) : ℕ → Fin o.ent.length → Matrix (Fin o.r) (Fin o.r) ℝ :=
  fun j i => if (o.ent.get i).1.1 = j then (o.ent.get i).2 else 0

/-- The key operators. -/
def keyOps (o : ObjRealT V d) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TKey V d → E →L[ℝ] E) : ℕ → Fin o.ent.length → E →L[ℝ] E :=
  fun _ i => M (o.ent.get i).1

/-- The value after `t` layers (`GramSDP.mpObjective`). -/
noncomputable def valR (o : ObjRealT V d) (t : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (u v : E) : ℝ :=
  mpObjective o.cores o.f o.e t (o.keyOps M) u v

/-- All core entries and endpoint coordinates have absolute value at most `B`. -/
def Bounded (o : ObjRealT V d) (B : ℝ) : Prop :=
  (∀ e ∈ o.ent, ∀ i j, |e.2 i j| ≤ B) ∧ (∀ i, |o.f i| ≤ B) ∧ ∀ i, |o.e i| ≤ B

/-- The total key size. -/
def keySize (o : ObjRealT V d) : ℕ := (o.ent.map fun e => e.1.size).sum

end ObjRealT

/-! ## Rounding and node RND (proved) -/

section RND

open CriticalCounting.Ising.Cost (sizeQ_neg sizeQ_div_le sizeQ_natCast)


/-- Round toward zero to the grid `1/N`. -/
noncomputable def rnd (N : ℕ) (x : ℝ) : ℚ :=
  if 0 ≤ x then (⌊x * N⌋₊ : ℚ) / N else -((⌊-x * N⌋₊ : ℚ) / N)

theorem rnd_nonneg_aux {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : 0 ≤ y) :
    (((⌊y * N⌋₊ : ℚ) / N : ℚ) : ℝ) ≤ y ∧ y - (((⌊y * N⌋₊ : ℚ) / N : ℚ) : ℝ) ≤ 1 / N ∧
      0 ≤ (((⌊y * N⌋₊ : ℚ) / N : ℚ) : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (⌊y * N⌋₊ : ℝ) ≤ y * N := Nat.floor_le (by positivity)
  have h2 : y * N < ⌊y * N⌋₊ + 1 := Nat.lt_floor_add_one _
  push_cast
  refine ⟨(div_le_iff₀ hN').2 h1, ?_, by positivity⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
  linarith

theorem abs_rnd_sub_le {N : ℕ} (hN : 0 < N) (x : ℝ) : |(rnd N x : ℝ) - x| ≤ 1 / N := by
  unfold rnd
  split_ifs with hx
  · obtain ⟨h1, h2, -⟩ := rnd_nonneg_aux hN hx
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2, -⟩ := rnd_nonneg_aux hN (y := -x) (by linarith)
    rw [Rat.cast_neg]
    rw [show -(((⌊-x * N⌋₊ : ℚ) / N : ℚ) : ℝ) - x = -x - (((⌊-x * N⌋₊ : ℚ) / N : ℚ) : ℝ) by ring]
    rw [abs_of_nonneg (by linarith)]
    exact h2

theorem abs_rnd_le {N : ℕ} (hN : 0 < N) (x : ℝ) : |(rnd N x : ℝ)| ≤ |x| := by
  unfold rnd
  split_ifs with hx
  · obtain ⟨h1, -, h3⟩ := rnd_nonneg_aux hN hx
    rw [abs_of_nonneg h3, abs_of_nonneg hx]
    exact h1
  · obtain ⟨h1, -, h3⟩ := rnd_nonneg_aux hN (y := -x) (by linarith)
    rw [Rat.cast_neg, abs_neg, abs_of_nonneg h3, abs_of_neg (by linarith)]
    exact h1

theorem sizeQ_rnd_le {N : ℕ} (x : ℝ) (hx : |x| ≤ 1) : sizeQ (rnd N x) ≤ 2 * Nat.size N + 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → sizeQ ((⌊y * N⌋₊ : ℚ) / N) ≤ 2 * Nat.size N + 2 := by
    intro y hy0 hy1
    refine (sizeQ_div_le _ _).trans ?_
    rw [sizeQ_natCast, sizeQ_natCast]
    have : ⌊y * N⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have := Nat.size_le_size this
    omega
  unfold rnd
  split_ifs with h
  · exact key x h (le_of_abs_le hx)
  · rw [sizeQ_neg]
    exact key (-x) (by linarith) (by rw [abs_le] at hx; linarith)

variable {V : Type} [DecidableEq V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real core of an entry at layer `j`. -/
noncomputable def coreAtR {r : ℕ} (j : ℕ) (e : TKey V d × Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  if e.1.1 = j then e.2 else 0

theorem ObjRealT.agg_succ_eq (o : ObjRealT V d) (M : TKey V d → E →L[ℝ] E) (u : E) (j : ℕ)
    (p : Fin o.r) :
    agg o.cores o.f (o.keyOps M) u (j + 1) p =
      (o.ent.map fun e => ∑ q, coreAtR j e p q • M e.1 (agg o.cores o.f (o.keyOps M) u j q)).sum := by
  rw [agg, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [ObjRealT.cores, ObjRealT.keyOps, coreAtR, List.get_eq_getElem]

/-- **The rounded objective**: same width, keys and entry list; every real entry rounded toward
zero to the grid `1/N`. -/
noncomputable def roundObj (N : ℕ) (o : ObjRealT V d) : ObjRepT V d :=
  ⟨o.r, o.ent.map (fun e => (e.1, fun i j => rnd N (e.2 i j))), fun i => rnd N (o.f i),
    fun i => rnd N (o.e i)⟩

theorem roundObj_ent (N : ℕ) (o : ObjRealT V d) :
    (roundObj N o).ent = o.ent.map (fun e => (e.1, fun i j => rnd N (e.2 i j))) := rfl

theorem list_sum_norm_le {α : Type*} (l : List α) (F : α → E) (b : ℝ) (h : ∀ a ∈ l, ‖F a‖ ≤ b) :
    ‖(l.map F).sum‖ ≤ l.length * b := by
  rw [← Fin.sum_univ_fun_getElem]
  calc ‖∑ i : Fin l.length, F l[i]‖ ≤ ∑ i : Fin l.length, ‖F l[i]‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin l.length, b := Finset.sum_le_sum fun i _ => h _ (List.getElem_mem _)
    _ = l.length * b := by simp

theorem list_sum_map_sub' {α : Type*} (l : List α) (F G : α → E) :
    (l.map F).sum - (l.map G).sum = (l.map fun a => F a - G a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

/-- **The rounding error of the aggregate**, layer by layer (`L = len · r`):
`‖A_j‖ ≤ L^j` and `‖A_j − B_j‖ ≤ (j+1) L^j / N`. -/
theorem agg_round_err (o : ObjRealT V d) (hB : o.Bounded 1) {N : ℕ} (hN : 0 < N) {u : E}
    (hu : ‖u‖ ≤ 1) {M : TKey V d → E →L[ℝ] E} (hM : ∀ κ, ‖M κ‖ ≤ 1) :
    ∀ j (p : Fin o.r),
      ‖agg (roundObj N o).cores (roundObj N o).fR ((roundObj N o).keyOps M) u j p‖ ≤
          ((o.ent.length * o.r : ℕ) : ℝ) ^ j ∧
      ‖agg (roundObj N o).cores (roundObj N o).fR ((roundObj N o).keyOps M) u j p -
          agg o.cores o.f (o.keyOps M) u j p‖ ≤ (j + 1) * ((o.ent.length * o.r : ℕ) : ℝ) ^ j / N
  | 0, p => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [agg, ObjRepT.fR, roundObj, pow_zero]
    constructor
    · rw [norm_smul, Real.norm_eq_abs]
      calc |(rnd N (o.f p) : ℝ)| * ‖u‖ ≤ 1 * 1 :=
            mul_le_mul ((abs_rnd_le hN _).trans (hB.2.1 p)) hu (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      calc |(rnd N (o.f p) : ℝ) - o.f p| * ‖u‖ ≤ (1 / N) * 1 :=
            mul_le_mul (abs_rnd_sub_le hN _) hu (norm_nonneg _) (by positivity)
        _ = _ := by push_cast; ring
  | j + 1, p => by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have ih := agg_round_err o hB hN hu hM j
    set L : ℝ := ((o.ent.length * o.r : ℕ) : ℝ) with hL
    have hL0 : 0 ≤ L := by positivity
    rw [ObjRealT.agg_succ_eq, ObjRepT.agg_succ_eq (roundObj N o) M u j p]
    generalize hA : agg (roundObj N o).cores (roundObj N o).fR ((roundObj N o).keyOps M) u j = A
      at ih ⊢
    generalize hBB : agg o.cores o.f (o.keyOps M) u j = B at ih ⊢
    rw [roundObj_ent]
    erw [List.map_map]
    have hc : ∀ e ∈ o.ent, ∀ q : Fin o.r,
        |ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
            TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q| ≤ 1 ∧
        |ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
            TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q - coreAtR j e p q| ≤ 1 / N ∧
        |coreAtR j e p q| ≤ 1 := by
      intro e he q
      simp only [ObjRepT.coreAt_apply, coreAtR]
      split_ifs
      · exact ⟨(abs_rnd_le hN _).trans (hB.1 e he p q), abs_rnd_sub_le hN _, hB.1 e he p q⟩
      · simp only [abs_zero, sub_zero, Matrix.zero_apply]
        exact ⟨zero_le_one, by positivity, zero_le_one⟩
    have hMA : ∀ (κ : TKey V d) (q : Fin o.r), ‖M κ (A q)‖ ≤ L ^ j := fun κ q =>
      ((M κ).le_of_opNorm_le (hM κ) _).trans (by rw [one_mul]; exact (ih q).1)
    have hMAB : ∀ (κ : TKey V d) (q : Fin o.r), ‖M κ (A q - B q)‖ ≤ (j + 1) * L ^ j / N := fun κ q =>
      ((M κ).le_of_opNorm_le (hM κ) _).trans (by rw [one_mul]; exact (ih q).2)
    constructor
    · refine (list_sum_norm_le _ _ (o.r * L ^ j) fun e he => ?_).trans (le_of_eq ?_)
      · show ‖∑ q : Fin o.r, ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
            TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q • M e.1 (A q)‖ ≤ _
        calc _ ≤ ∑ q : Fin o.r, ‖ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
              TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q • M e.1 (A q)‖ := norm_sum_le _ _
          _ ≤ ∑ _q : Fin o.r, L ^ j := Finset.sum_le_sum fun q _ => by
              rw [norm_smul, Real.norm_eq_abs]
              calc _ ≤ 1 * L ^ j := mul_le_mul (hc e he q).1 (hMA _ q) (norm_nonneg _) zero_le_one
                _ = L ^ j := one_mul _
          _ = o.r * L ^ j := by simp
      · rw [hL]; push_cast; ring
    · rw [list_sum_map_sub']
      refine (list_sum_norm_le _ _ (o.r * ((j + 2) * L ^ j / N)) fun e he => ?_).trans (le_of_eq ?_)
      · show ‖∑ q : Fin o.r, ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
            TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q • M e.1 (A q) -
            ∑ q, coreAtR j e p q • M e.1 (B q)‖ ≤ _
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _q : Fin o.r, (j + 2) * L ^ j / N := Finset.sum_le_sum fun q _ => by
              have hsplit : ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
                    TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q • M e.1 (A q) -
                  coreAtR j e p q • M e.1 (B q) =
                  (ObjRepT.coreAt j ((e.1, fun i j => rnd N (e.2 i j)) :
                    TKey V d × Matrix (Fin o.r) (Fin o.r) ℚ) p q - coreAtR j e p q) • M e.1 (A q) +
                  coreAtR j e p q • M e.1 (A q - B q) := by
                rw [map_sub, smul_sub, sub_smul]; abel
              rw [hsplit]
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              have e1 := mul_le_mul (hc e he q).2.1 (hMA e.1 q) (norm_nonneg _) (by positivity)
              have e2 := mul_le_mul (hc e he q).2.2 (hMAB e.1 q) (norm_nonneg _) zero_le_one
              calc _ ≤ 1 / N * L ^ j + 1 * ((j + 1) * L ^ j / N) := add_le_add e1 e2
                _ = (j + 2) * L ^ j / N := by field_simp; ring
          _ = o.r * ((j + 2) * L ^ j / N) := by simp
      · rw [hL]; push_cast; field_simp; ring

/-- **The rounding error of the value.** -/
theorem valT_round_err (o : ObjRealT V d) (hB : o.Bounded 1) {N : ℕ} (hN : 0 < N) (h : ℕ)
    {u v : E} {M : TKey V d → E →L[ℝ] E} (hU : UnitData u v M) :
    |(roundObj N o).valT h M u v - o.valR h M u v| ≤
      o.r * ((h + 2) * ((o.ent.length * o.r : ℕ) : ℝ) ^ h / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have herr := agg_round_err o hB hN hU.1 hU.2.2 h
  set L : ℝ := ((o.ent.length * o.r : ℕ) : ℝ) with hL
  unfold ObjRepT.valT ObjRealT.valR mpObjective
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hU.2.1).trans ?_
  show ‖∑ p : Fin o.r, ((rnd N (o.e p) : ℚ) : ℝ) •
      agg (roundObj N o).cores (roundObj N o).fR ((roundObj N o).keyOps M) u h p -
      ∑ p, o.e p • agg o.cores o.f (o.keyOps M) u h p‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _p : Fin o.r, (h + 2) * L ^ h / N := Finset.sum_le_sum fun p _ => by
        obtain ⟨h1, h2⟩ := herr p
        generalize agg (roundObj N o).cores (roundObj N o).fR ((roundObj N o).keyOps M) u h p = A
          at h1 h2 ⊢
        have hsplit : ((rnd N (o.e p) : ℚ) : ℝ) • A - o.e p • agg o.cores o.f (o.keyOps M) u h p =
            (((rnd N (o.e p) : ℚ) : ℝ) - o.e p) • A +
              o.e p • (A - agg o.cores o.f (o.keyOps M) u h p) := by
          rw [smul_sub, sub_smul]; abel
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have e1 := mul_le_mul (abs_rnd_sub_le hN (o.e p)) h1 (norm_nonneg _) (by positivity)
        have e2 := mul_le_mul (hB.2.2 p) h2 (norm_nonneg _) zero_le_one
        calc _ ≤ 1 / N * L ^ h + 1 * ((h + 1) * L ^ h / N) := add_le_add e1 e2
          _ = (h + 2) * L ^ h / N := by field_simp; ring
    _ = o.r * ((h + 2) * L ^ h / N) := by simp

theorem size_roundObj_le (o : ObjRealT V d) (hB : o.Bounded 1) (N : ℕ) :
    (roundObj N o).size ≤ o.r + o.ent.length + o.keySize +
      o.ent.length * (o.r * o.r * (2 * Nat.size N + 2)) + o.r * (2 * (2 * Nat.size N + 2)) := by
  set s := 2 * Nat.size N + 2 with hs
  rw [ObjRepT.size_eq]
  have h1 : (roundObj N o).ent.length = o.ent.length := List.length_map _
  have h2 : ((roundObj N o).ent.map fun e => e.1.size + ObjRepT.msz e.2).sum ≤
      o.keySize + o.ent.length * (o.r * o.r * s) := by
    rw [roundObj_ent]
    erw [List.map_map]
    refine (list_sum_map_le _ _ (fun e => e.1.size + o.r * o.r * s) fun e he => ?_).trans
      (le_of_eq (ObjRepT.list_sum_map_add_const _ _ _))
    show e.1.size + ObjRepT.msz (fun i j => rnd N (e.2 i j)) ≤ _
    refine Nat.add_le_add_left ?_ _
    unfold ObjRepT.msz
    calc ∑ i, ∑ j, sizeQ (rnd N (e.2 i j)) ≤ ∑ _i : Fin o.r, ∑ _j : Fin o.r, s :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sizeQ_rnd_le _ (hB.1 e he i j)
      _ = o.r * o.r * s := by simp [mul_assoc]
  have h3 : ∑ i : Fin o.r, (sizeQ ((roundObj N o).f i) + sizeQ ((roundObj N o).e i)) ≤ o.r * (2 * s) := by
    calc _ ≤ ∑ _i : Fin o.r, 2 * s := Finset.sum_le_sum fun i _ => by
          have e1 := sizeQ_rnd_le (N := N) _ (hB.2.1 i)
          have e2 := sizeQ_rnd_le (N := N) _ (hB.2.2 i)
          show sizeQ (rnd N (o.f i)) + sizeQ (rnd N (o.e i)) ≤ 2 * s
          omega
      _ = o.r * (2 * s) := by simp
  have h0 : (roundObj N o).r = o.r := rfl
  rw [h1]
  have : o.r + o.ent.length + ((roundObj N o).ent.map fun e => e.1.size + ObjRepT.msz e.2).sum +
      ∑ i : Fin o.r, (sizeQ ((roundObj N o).f i) + sizeQ ((roundObj N o).e i)) ≤
      o.r + o.ent.length + o.keySize + o.ent.length * (o.r * o.r * s) + o.r * (2 * s) := by omega
  exact this

/-- **Node RND (proved) — rational rounding of a real objective** (integration.md §4).

Source: "Using sufficiently accurate rational entries changes each transition against arbitrary
contractions by at most the sum over letters of the operator errors. This bound is independent of
the test dimension. Telescoping from the unrounded contraction estimates gives total error at most
`η/2` for inverse polynomial precisions."

Every entry is rounded toward zero to the grid `1/N` with
`N = (r (h+2) (len·r)^h + 1) ⌈1/η⌉` (`agg_round_err`: `‖A_j − B_j‖ ≤ (j+1)(len·r)^j/N`);
`log N` is polynomial, so the size is `≤ Y^10`. -/
theorem round_objReal : ∃ c : ℕ, ∀ {V : Type} [DecidableEq V] (o : ObjRealT V d) (h : ℕ)
    (η : ℚ), 0 < η → o.Bounded 1 →
    ∃ q : ObjRepT V d,
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
          (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |q.valT h M u v - o.valR h M u v| ≤ η) ∧
      q.size ≤ (o.r + o.ent.length + o.keySize + h + ⌈η⁻¹⌉₊ + 2) ^ c := by
  refine ⟨10, fun {V} _ o h η hη hB => ?_⟩
  set L : ℕ := o.ent.length * o.r with hL
  set K : ℕ := o.r * (h + 2) * L ^ h with hK
  set I : ℕ := ⌈η⁻¹⌉₊ with hI
  have hI1 : 1 ≤ I := Nat.one_le_iff_ne_zero.2 (by
    rw [hI]; exact (Nat.ceil_pos.2 (inv_pos.2 hη)).ne')
  set N : ℕ := (K + 1) * I with hN
  have hN0 : 0 < N := Nat.mul_pos (Nat.succ_pos _) hI1
  clear_value N K I L
  refine ⟨roundObj N o, fun E _ _ u v M hU => ?_, ?_⟩
  · refine (valT_round_err o hB hN0 h hU).trans ?_
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hKr : (o.r : ℝ) * ((h + 2) * ((o.ent.length * o.r : ℕ) : ℝ) ^ h / N) = (K : ℝ) / N := by
      rw [hK, hL]; push_cast; ring
    rw [hKr, div_le_iff₀ hN']
    have hηr : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
    have hIr : ((η : ℚ) : ℝ)⁻¹ ≤ (I : ℝ) := by
      have := Nat.le_ceil (η⁻¹)
      rw [hI]
      exact_mod_cast this
    have hNr : (N : ℝ) = ((K : ℝ) + 1) * I := by rw [hN]; push_cast; ring
    rw [hNr]
    have : (1 : ℝ) ≤ (η : ℝ) * I := by
      have := mul_le_mul_of_nonneg_left hIr hηr.le
      rwa [mul_inv_cancel₀ hηr.ne'] at this
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  · refine (size_roundObj_le o hB N).trans ?_
    set Y := o.r + o.ent.length + o.keySize + h + I + 2 with hY
    have hY2 : 2 ≤ Y := by omega
    have hrY : o.r ≤ Y := by omega
    have hlY : o.ent.length ≤ Y := by omega
    have hkY : o.keySize ≤ Y := by omega
    have hIY : I ≤ Y := by omega
    have hhY : h + 2 ≤ Y := by omega
    clear_value Y
    -- the size of `N`
    have hLY : L ≤ Y ^ 2 := by rw [hL, sq]; exact Nat.mul_le_mul hlY hrY
    have hKY : K ≤ Y ^ (2 * h + 2) := by
      rw [hK]
      calc o.r * (h + 2) * L ^ h ≤ Y * Y * (Y ^ 2) ^ h := Nat.mul_le_mul (Nat.mul_le_mul hrY hhY)
            (Nat.pow_le_pow_left hLY h)
        _ = Y ^ (2 * h + 2) := by ring
    have hK1 : K + 1 ≤ Y ^ (2 * h + 3) := by
      have e1 : Y ^ (2 * h + 3) = Y * Y ^ (2 * h + 2) := by ring
      have e2 : 1 ≤ Y ^ (2 * h + 2) := Nat.one_le_pow _ _ (by omega)
      have e3 : 2 * Y ^ (2 * h + 2) ≤ Y * Y ^ (2 * h + 2) := Nat.mul_le_mul_right _ hY2
      omega
    have hNY : N ≤ Y ^ (2 * h + 4) := by
      calc N = (K + 1) * I := hN
        _ ≤ Y ^ (2 * h + 3) * Y := Nat.mul_le_mul hK1 hIY
        _ = Y ^ (2 * h + 4) := by ring
    have hsN : Nat.size N ≤ 2 * Y * Y := by
      refine Nat.size_le.2 (lt_of_le_of_lt hNY ?_)
      calc Y ^ (2 * h + 4) < (2 ^ Y) ^ (2 * h + 4) :=
            Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
        _ = 2 ^ (Y * (2 * h + 4)) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 * Y * Y) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    set s := 2 * Nat.size N + 2 with hs
    have hsY : s ≤ 5 * Y ^ 2 := by
      have : 2 ≤ Y ^ 2 := by nlinarith
      rw [hs, sq]; nlinarith
    -- the polynomial arithmetic
    have k1 : o.ent.length * (o.r * o.r * s) ≤ Y * (Y * Y * (5 * Y ^ 2)) :=
      Nat.mul_le_mul hlY (Nat.mul_le_mul (Nat.mul_le_mul hrY hrY) hsY)
    have k2 : o.r * (2 * s) ≤ Y * (2 * (5 * Y ^ 2)) :=
      Nat.mul_le_mul hrY (Nat.mul_le_mul_left _ hsY)
    have k3 : Y * (Y * Y * (5 * Y ^ 2)) = 5 * Y ^ 5 := by ring
    have k4 : Y * (2 * (5 * Y ^ 2)) = 10 * Y ^ 3 := by ring
    have k5 : Y ≤ Y ^ 5 := Nat.le_self_pow (by norm_num) _
    have k6 : Y ^ 3 ≤ Y ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have k7 : 32 ≤ Y ^ 5 := (Nat.pow_le_pow_left hY2 5).trans_eq' (by norm_num)
    have k8 : Y ^ 10 = Y ^ 5 * Y ^ 5 := by ring
    have k9 : 32 * Y ^ 5 ≤ Y ^ 5 * Y ^ 5 := Nat.mul_le_mul_right _ k7
    omega

end RND

end I4

end CritFPTAS
