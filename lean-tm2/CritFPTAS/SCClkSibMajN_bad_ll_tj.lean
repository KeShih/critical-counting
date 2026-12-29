import CritFPTAS.SCClkSibMajDefs
import CritFPTAS.scclkrowsFinal

/-!
# BAD-L helper (private split of `bad_ll`): the large side of "the remaining case"

pathpairs.tex "A failed test", last case: "The integrated squared row on the large side is bounded
by (intlarge) and hence bounded in both norms." Here:
* `badll_c13`: (C13) for the **positive majorant** `B̃_r F^L_r` of the large-row arm (copy of the
  proof of `SCClkRows.NP.rd_c13`, `SCClkRowsRd.lean:2622`, with `B̃ = rdB M rdAt` in place of `B`
  and the positive large-row kernel `F^L` in place of `R^{l,+}`): `≤ C₁₁(16/c) 𝖳_{j+1}V' + C_n/(j+1)`.
* `badll_Tj_le_mul`: `𝖳_j ≤ 𝖳_{jn}` entrywise (right-endpoint Riemann products of the decreasing
  `Q_u`, and `ε_j ≤ n ε_{jn}`), so `W* = sup_j 𝖳_{j+1}V'` is a grid-independent majorant with
  `‖W*‖_G ≤ C_T C_J` (`badll_Wstar_pot`), as needed for a bound uniform in the grid.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## `𝖳_j ≤ 𝖳_{jn}` -/

section tjmono

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

theorem badll_Qu_anti {α Cq u u' : ℝ} (hα : 0 < α) (hCq : 0 ≤ Cq) (hu : 0 < u) (huu : u ≤ u')
    (x y : V) : Qu G d α Cq u' x y ≤ Qu G d α Cq u x y := by
  unfold Qu
  have hpow : u' ^ (-α) ≤ u ^ (-α) := Real.rpow_le_rpow_of_nonpos hu huu (by linarith)
  have hS : ∑ m ∈ range (⌊u' ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y ≤
      ∑ m ∈ range (⌊u ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y := by
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ?_)
      (fun m _ _ => c12_approx_greenLen_nonneg G d m x y)
    have := Nat.floor_le_floor (R := ℝ) hpow
    omega
  have h0 : 0 ≤ ∑ m ∈ range (⌊u' ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y :=
    sum_nonneg fun m _ => c12_approx_greenLen_nonneg G d m x y
  calc Cq * u' ^ (-α) * ∑ m ∈ range (⌊u' ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y
      ≤ Cq * u ^ (-α) * ∑ m ∈ range (⌊u' ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCq) h0
    _ ≤ Cq * u ^ (-α) * ∑ m ∈ range (⌊u ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg hCq (Real.rpow_nonneg hu.le _))

theorem badll_list_prod_blocks {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    ∀ j : ℕ, ((List.range (j * n)).map f).prod =
      ((List.range j).map (fun k => ((List.range n).map (fun i => f (k * n + i))).prod)).prod
  | 0 => by simp
  | j + 1 => by
    rw [show (j + 1) * n = j * n + n by ring, List.range_add, List.map_append, List.prod_append,
      badll_list_prod_blocks f n j, List.range_succ, List.map_append, List.prod_append,
      List.map_map]
    simp
    rfl

/-- `1 + Σ_{i<n} M_i ≤ ∏_{i<n} (1 + M_i)` entrywise for nonnegative `M_i`. -/
theorem badll_one_add_sum_le_prod {M : ℕ → Matrix V V ℝ} (hM : ∀ k x y, 0 ≤ M k x y) :
    ∀ n x y, ((1 : Matrix V V ℝ) + ∑ i ∈ range n, M i) x y ≤ c12_approx_prod M n x y := by
  intro n
  induction n with
  | zero => intro x y; simp [c12_approx_prod_zero]
  | succ n ih =>
    intro x y
    rw [c12_approx_prod_succ, c12_approx_mul_one_add_apply, sum_range_succ, ← add_assoc,
      Matrix.add_apply]
    have h1 := ih x y
    have h2 : M n x y ≤ (c12_approx_prod M n * M n) x y := by
      have := c12_approx_mul_le (A := (1 : Matrix V V ℝ)) (A' := c12_approx_prod M n) (B := M n)
        (B' := M n) (c := 1) (fun x y => by
          have := ih x y
          rw [Matrix.add_apply] at this
          have h0 : 0 ≤ (∑ i ∈ range n, M i) x y := by
            rw [Matrix.sum_apply]; exact sum_nonneg fun i _ => hM i x y
          linarith)
        (fun x y => by rw [one_mul]) (hM n) (c12_approx_prod_nonneg hM n) x y
      rw [Matrix.one_mul, one_mul] at this
      exact this
    linarith

theorem badll_epsJ_le (δ : ℝ) (hδ : 0 < δ) {j n : ℕ} (hj : 0 < j) (hn : 0 < n) :
    epsJ δ j ≤ n * epsJ δ (j * n) := by
  unfold epsJ
  set y := Real.exp (-(δ / ((j * n : ℕ) : ℝ))) with hy
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hexp : Real.exp (-(δ / (j : ℝ))) = y ^ n := by
    rw [hy, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hexp]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ y - 1 by linarith) n
  rw [add_sub_cancel] at hb
  linarith

/-- **`𝖳_j ≤ 𝖳_{jn}` entrywise.** -/
theorem badll_Tj_le_mul {α δ Cq : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hCq : 0 ≤ Cq) {j n : ℕ}
    (hj : 0 < j) (hn : 0 < n) (x y : V) :
    Tj G d α δ Cq j x y ≤ Tj G d α δ Cq (j * n) x y := by
  rw [c12_approx_Tj_eq, c12_approx_Tj_eq]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  set ε' := epsJ δ (j * n)
  set Mf : ℕ → Matrix V V ℝ := fun m => ε' • Qu G d α Cq (((m : ℝ) + 1) * δ / ((j * n : ℕ) : ℝ))
  have hε'0 : 0 ≤ ε' := by
    unfold ε' epsJ
    have : Real.exp (-(δ / ((j * n : ℕ) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    linarith
  have hMf0 : ∀ m x y, 0 ≤ Mf m x y := fun m x y => by
    simp only [Mf, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hε'0 (c12_approx_Qu_nonneg G d hCq (by positivity) x y)
  set Blk : ℕ → Matrix V V ℝ := fun k => c12_approx_prod (fun i => Mf (k * n + i)) n
  have hrhs : c12_approx_prod Mf (j * n) = c12_approx_prod (fun k => Blk k - 1) j := by
    unfold c12_approx_prod
    rw [badll_list_prod_blocks]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Blk, c12_approx_prod]
    abel
  rw [hrhs]
  have hεj : 0 ≤ epsJ δ j := by
    unfold epsJ
    have : Real.exp (-(δ / (j : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    linarith
  have hblk : ∀ k, k < j → ∀ x y,
      (epsJ δ j • Qu G d α Cq (((k : ℝ) + 1) * δ / (j : ℝ))) x y ≤ (Blk k - 1) x y := by
    intro k hk x y
    have h1 := badll_one_add_sum_le_prod (fun i => hMf0 (k * n + i)) n x y
    rw [Matrix.add_apply] at h1
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : epsJ δ j * Qu G d α Cq (((k : ℝ) + 1) * δ / (j : ℝ)) x y ≤
        (∑ i ∈ range n, Mf (k * n + i)) x y := by
      rw [Matrix.sum_apply]
      have hQ0 : 0 ≤ Qu G d α Cq (((k : ℝ) + 1) * δ / (j : ℝ)) x y :=
        c12_approx_Qu_nonneg G d hCq (by positivity) x y
      calc epsJ δ j * Qu G d α Cq (((k : ℝ) + 1) * δ / (j : ℝ)) x y
          ≤ (n * ε') * Qu G d α Cq (((k : ℝ) + 1) * δ / (j : ℝ)) x y :=
            mul_le_mul_of_nonneg_right (badll_epsJ_le δ hδ hj hn) hQ0
        _ = ∑ i ∈ range n, ε' * Qu G d α Cq (((k : ℝ) + 1) * δ / (j : ℝ)) x y := by
            rw [sum_const, card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ range n, Mf (k * n + i) x y := by
            refine sum_le_sum fun i hi => ?_
            simp only [Mf, Matrix.smul_apply, smul_eq_mul]
            refine mul_le_mul_of_nonneg_left ?_ hε'0
            have hi' : i < n := mem_range.mp hi
            refine badll_Qu_anti G d hα hCq (by positivity) ?_ x y
            have hjn : (0 : ℝ) < ((j * n : ℕ) : ℝ) := by positivity
            rw [div_le_div_iff₀ hjn (by positivity)]
            push_cast
            have : ((k * n + i : ℕ) : ℝ) + 1 ≤ ((k : ℝ) + 1) * n := by
              have : k * n + i + 1 ≤ (k + 1) * n := by nlinarith
              exact_mod_cast this
            push_cast at this
            nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ δ * j by positivity)]
    have h3 : (1 : Matrix V V ℝ) x y ≤ (1 : Matrix V V ℝ) x y := le_rfl
    linarith
  have hsub0 : ∀ k x y, 0 ≤ (Blk k - 1) x y := by
    intro k x y
    have h1 := badll_one_add_sum_le_prod (fun i => hMf0 (k * n + i)) n x y
    rw [Matrix.add_apply] at h1
    rw [Matrix.sub_apply]
    have : 0 ≤ (∑ i ∈ range n, Mf (k * n + i)) x y := by
      rw [Matrix.sum_apply]; exact sum_nonneg fun i _ => hMf0 _ x y
    linarith
  exact c12_approx_prod_mono (N := j)
    (fun k x y => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hεj (c12_approx_Qu_nonneg G d hCq (by positivity) x y))
    hsub0 hblk j le_rfl x y

end tjmono

/-! ## The grid-independent majorant `W* = sup_j 𝖳_{j+1}V'` -/

section wstar

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `W*(x) = sup_j (𝖳_{j+1}V')(x)`. -/
def badllW (α δ Cq A M' : ℝ) (x : V) : ℝ := ⨆ j : ℕ, TV' G d α δ Cq A M' (j + 1) x

variable {G d}

theorem badll_TV'_mono {α δ Cq A M' : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hCq : 0 ≤ Cq)
    (hV0 : ∀ x, 0 ≤ V'fun G d A M' x) {j n : ℕ} (hj : 0 < j) (hn : 0 < n) (x : V) :
    TV' G d α δ Cq A M' j x ≤ TV' G d α δ Cq A M' (j * n) x := by
  unfold TV'
  exact sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (badll_Tj_le_mul G d hα hδ hCq hj hn x y) (hV0 y)

theorem badll_TV'_pot {α δ Cq A M' CT CJ : ℝ} (hV0 : ∀ x, 0 ≤ V'fun G d A M' x)
    (hVpot : PotLe G d (V'fun G d A M') CJ) (hCT : 0 ≤ CT)
    {j : ℕ} (hT0 : ∀ x z, 0 ≤ Tj G d α δ Cq j x z)
    (hTG : ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y z ≤ CT * Walks.greenFn G d x z) :
    (∀ x, 0 ≤ TV' G d α δ Cq A M' j x) ∧ PotLe G d (TV' G d α δ Cq A M' j) (CT * CJ) := by
  refine ⟨fun x => sum_nonneg fun y _ => mul_nonneg (hT0 x y) (hV0 y), fun x => ?_⟩
  unfold TV'
  calc ∑ y, Walks.greenFn G d x y * ∑ w, Tj G d α δ Cq j y w * V'fun G d A M' w
      = ∑ w, (∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y w) * V'fun G d A M' w := by
        simp only [mul_sum, sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by ring
    _ ≤ ∑ w, (CT * Walks.greenFn G d x w) * V'fun G d A M' w :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hTG x w) (hV0 w)
    _ = CT * ∑ w, Walks.greenFn G d x w * V'fun G d A M' w := by
        rw [mul_sum]; exact sum_congr rfl fun w _ => by ring
    _ ≤ CT * CJ := mul_le_mul_of_nonneg_left (hVpot x) hCT

/-- **`W*` dominates every grid and has `‖W*‖_G ≤ C_T C_J`.** -/
theorem badll_Wstar {α δ Cq A M' CT CJ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hCq : 0 ≤ Cq)
    (hV0 : ∀ x, 0 ≤ V'fun G d A M' x) (hVpot : PotLe G d (V'fun G d A M') CJ) (hCT : 0 ≤ CT)
    (hT : ∀ j : ℕ, 0 < j → (∀ x z, 0 ≤ Tj G d α δ Cq j x z) ∧
      ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ Cq j y z ≤ CT * Walks.greenFn G d x z) :
    (∀ x, 0 ≤ badllW G d α δ Cq A M' x) ∧
    (∀ j x, TV' G d α δ Cq A M' (j + 1) x ≤ badllW G d α δ Cq A M' x) ∧
    PotLe G d (badllW G d α δ Cq A M') (CT * CJ) := by
  have hP : ∀ j, 0 < j → (∀ x, 0 ≤ TV' G d α δ Cq A M' j x) ∧
      PotLe G d (TV' G d α δ Cq A M' j) (CT * CJ) := fun j hj =>
    badll_TV'_pot hV0 hVpot hCT (hT j hj).1 (hT j hj).2
  have hbd : ∀ j x, TV' G d α δ Cq A M' (j + 1) x ≤ CT * CJ := fun j x =>
    tlim_approx_le_of_potLe G d (hP (j + 1) (Nat.succ_pos j)).1 (hP (j + 1) (Nat.succ_pos j)).2 x
  have hBdd : ∀ x, BddAbove (Set.range fun j : ℕ => TV' G d α δ Cq A M' (j + 1) x) :=
    fun x => ⟨CT * CJ, by rintro _ ⟨j, rfl⟩; exact hbd j x⟩
  have hle : ∀ j x, TV' G d α δ Cq A M' (j + 1) x ≤ badllW G d α δ Cq A M' x :=
    fun j x => le_ciSup (hBdd x) j
  have h0 : ∀ x, 0 ≤ badllW G d α δ Cq A M' x := fun x =>
    ((hP 1 one_pos).1 x).trans (hle 0 x)
  refine ⟨h0, hle, fun x => ?_⟩
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set Γ := ∑ y, Walks.greenFn G d x y with hΓ
  have hΓ0 : 0 ≤ Γ := sum_nonneg fun y _ => Walks.greenFn_nonneg G d x y
  set θ' := θ / (Γ + 1) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hpick : ∀ y, ∃ j : ℕ, badllW G d α δ Cq A M' y - θ' < TV' G d α δ Cq A M' (j + 1) y :=
    fun y => exists_lt_of_lt_ciSup (show badllW G d α δ Cq A M' y - θ' <
      ⨆ j : ℕ, TV' G d α δ Cq A M' (j + 1) y by unfold badllW; linarith)
  choose J hJ using hpick
  set N := ∏ y, (J y + 1) with hN
  have hN0 : 0 < N := Finset.prod_pos fun y _ => Nat.succ_pos _
  have hmul : ∀ y, ∃ n, 0 < n ∧ N = (J y + 1) * n := by
    intro y
    obtain ⟨n, hn⟩ := Finset.dvd_prod_of_mem (fun y => J y + 1) (mem_univ y)
    refine ⟨n, Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn; omega, hn⟩
  have hy : ∀ y, badllW G d α δ Cq A M' y ≤ TV' G d α δ Cq A M' N y + θ' := by
    intro y
    obtain ⟨n, hn, hNn⟩ := hmul y
    have := badll_TV'_mono hα hδ hCq hV0 (Nat.succ_pos (J y)) hn y
    rw [← hNn] at this
    linarith [hJ y]
  have hpot := (hP N hN0).2 x
  calc ∑ y, Walks.greenFn G d x y * badllW G d α δ Cq A M' y
      ≤ ∑ y, Walks.greenFn G d x y * (TV' G d α δ Cq A M' N y + θ') :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy y) (Walks.greenFn_nonneg G d x y)
    _ = ∑ y, Walks.greenFn G d x y * TV' G d α δ Cq A M' N y + θ' * Γ := by
        rw [hΓ, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun y _ => by ring
    _ ≤ CT * CJ + θ := by
        have : θ' * Γ ≤ θ := by
          rw [hθ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith

end wstar

/-! ## (C13) for the positive majorant of the large-row arm -/

section c13

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The positive large-row main kernel `F^L_r(w,z) = Σ_{m > cutL, large at log m} IW_m(w,z)`. -/
def badllFL (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ)
    (A M' : ℝ) (j : ℕ) (r : List (Finset V)) (w z : V) : ℝ :=
  ∑ m ∈ range (Fintype.card V + 1),
    if cutL α δ (j + 1) r.length < m ∧ IsLargeRow G d A M' (Nat.log 2 m) w then
      rdIntRowT G d (rdKappa G T b δ j (rdOrd G) r) m w z else 0

variable {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} {b : V → ℝ} {δ : ℝ}

theorem badll_FL_nonneg (hb : ∀ v, 0 ≤ b v) {α : ℝ} {d : ℕ} (A M' : ℝ) (j : ℕ)
    (r : List (Finset V)) (w z : V) : 0 ≤ badllFL G T b α δ d A M' j r w z := by
  unfold badllFL
  exact sum_nonneg fun m _ => by
    split_ifs
    · exact rdn_lls_rdIntRowT_nonneg hb _ rfl m w z
    · exact le_rfl

/-- **The rows of `F^L`**: `‖F^L_r(w,·)‖² ≤ (Σ_{i large} √blockInt(κ_r, w, i))²` (as
`SCClkRows.NP.rd_Rlp_row_le`, without the signed comparison). -/
theorem badll_FL_row {α : ℝ} {d : ℕ} (A M' : ℝ) (hb : ∀ v, 0 ≤ b v) (j : ℕ)
    (r : List (Finset V)) (w : V) :
    ∑ z, badllFL G T b α δ d A M' j r w z ^ 2 ≤
      (∑ i ∈ (range (Fintype.card V + 2)).filter (fun i => IsLargeRow G d A M' i w),
        Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i)) ^ 2 := by
  set M := rdM G T b δ j
  set S := M.avail (SCClock.annSet r)
  set k := r.length
  set W := intW G d (bDisc b (SCClock.gridT M.ε k))
  have hbd : ∀ v, 0 ≤ bDisc b (SCClock.gridT M.ε k) v := fun v =>
    mul_nonneg (hb v) (Real.exp_pos _).le
  have hW0 : ∀ Γ, 0 ≤ W Γ := fun Γ => rd_intW_nonneg d hbd Γ
  set s' := (range (Fintype.card V + 2)).filter (fun i => IsLargeRow G d A M' i w)
  set Pb : ℕ → V → ℝ := fun i z => (((SCGen.opaths (rdOrd G) S w z).filter
    (fun Γ => 2 ^ i ≤ Γ.length ∧ Γ.length < 2 ^ (i + 1))).map W).sum
  have hPb0 : ∀ i z, 0 ≤ Pb i z := fun i z =>
    List.sum_nonneg fun y hy => by
      rw [List.mem_map] at hy; obtain ⟨Γ, -, rfl⟩ := hy; exact hW0 Γ
  by_cases hw : w ∈ S
  · have hpt : ∀ z, badllFL G T b α δ d A M' j r w z ≤ ∑ i ∈ s', Pb i z := by
      intro z
      have hR := rdn_lls_paths_to_IRT (G := G) (T := T) (b := b) (δ := δ) (d := d) j r
        (fun m => cutL α δ (j + 1) r.length < m ∧ IsLargeRow G d A M' (Nat.log 2 m) w) hw z
      unfold badllFL
      rw [← hR]
      refine rd_filter_sum_le_family W hW0 _ s'
        (fun i Γ => 2 ^ i ≤ Γ.length ∧ Γ.length < 2 ^ (i + 1)) _ (fun Γ hΓ hP => ?_)
      have hP' : cutL α δ (j + 1) r.length < Γ.length ∧
          IsLargeRow G d A M' (Nat.log 2 Γ.length) w := by simpa using hP
      refine ⟨Nat.log 2 Γ.length, ?_, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        refine ⟨?_, hP'.2⟩
        have hlen := rd_opathsN_len (rdOrd G) z _ S w Γ hΓ
        have hS : S.card ≤ Fintype.card V := card_le_univ S
        have hS' : ((rdM G T b δ j).avail (SCClock.annSet r)).card ≤ Fintype.card V :=
          card_le_univ _
        have := Nat.log_le_self 2 Γ.length
        omega
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hsq : ∀ z, badllFL G T b α δ d A M' j r w z ^ 2 ≤ (∑ i ∈ s', Pb i z) ^ 2 := fun z =>
      pow_le_pow_left₀ (badll_FL_nonneg hb A M' j r w z) (hpt z) 2
    calc ∑ z, badllFL G T b α δ d A M' j r w z ^ 2 ≤ ∑ z, (∑ i ∈ s', Pb i z) ^ 2 :=
          sum_le_sum fun z _ => hsq z
      _ ≤ (∑ i ∈ s', Real.sqrt (∑ z, Pb i z ^ 2)) ^ 2 := rd_minkowski s' Pb
      _ = _ := rfl
  · have h0 : ∀ z, badllFL G T b α δ d A M' j r w z = 0 := by
      intro z
      unfold badllFL
      refine sum_eq_zero fun m _ => ?_
      split_ifs
      · unfold rdIntRowT; rw [if_neg]; exact hw
      · rfl
    simp only [h0]; norm_num; exact sq_nonneg _

/-- **(C13) for the positive majorant of the large-row arm** (copy of the proof of
`SCClkRows.NP.rd_c13` with `B̃ = rdB M rdAt` and `F^L`): for every source `v`,
`Σ_k Σ_r P ε ‖(B̃_r F^L_r)(v,·)‖² ≤ C₁₁(16/c) 𝖳_{j+1}V'(v) + C_n/(j+1)`. -/
theorem badll_c13 {d : ℕ} (hd : 2 ≤ d) (H_c12_act : C12ActStmt d) {cI CI : ℝ} (hcI : 0 < cI)
    (hCI : 0 ≤ CI)
    (hI : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, intRow G d κ x l z * f z) ^ 2 ≤
            CI * Real.exp (-(cI * min κ.τ 1 * l)) * ∑ z, Walks.greenLen G d l x z * f z ^ 2)
    {c A M' C11 CJ J : ℝ} (hc : 0 < c) (hM' : 0 < M') (hC11 : 0 ≤ C11)
    (hblock : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x → ∀ k : ℕ,
        blockInt G d κ x k ≤
          if IsLargeRow G d A M' k x then
            C11 * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * 2 ^ k * V'r G d A M' k x
          else CJ * Real.exp (-(c * min κ.τ 1 * 2 ^ k)) * ((2 : ℝ) ^ k) ^ (-(2 * J)))
    {α : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {CT : ℝ}
    (hTj : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ j : ℕ, 0 < j →
        (∀ x z, 0 ≤ Tj G d α δ (2 * rdCA d ^ 2 * CI) j x z) ∧
        ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α δ (2 * rdCA d ^ 2 * CI) j y z ≤
          CT * Walks.greenFn G d x z)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (v : V) :
    ∃ Cn : ℝ, ∀ j : ℕ,
      ∑ k ∈ range (j + 1), ∑ r ∈ (rdM G T b δ j).recs k,
        (rdM G T b δ j).recordProb r * (rdM G T b δ j).ε *
          ∑ z, (∑ w, sibBt G T b α δ d j r v w * badllFL G T b α δ d A M' j r w z) ^ 2 ≤
        C11 * (16 / c) * TV' G d α δ (2 * rdCA d ^ 2 * CI) A M' (j + 1) v +
          Cn / ((j : ℝ) + 1) := by
  have hd0 : 0 < d := by omega
  set Cq := 2 * rdCA d ^ 2 * CI with hCq_def
  have hCq : 0 ≤ Cq := by positivity
  set s' : V → Finset ℕ := fun w => (range (Fintype.card V + 2)).filter
    (fun i => IsLargeRow G d A M' i w)
  have hs' : ∀ w, s' w ⊆ range (Fintype.card V + 2) := fun w => filter_subset _ _
  set Dw : V → ℝ := fun w => (∑ i ∈ s' w, Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2
  have hDw0 : ∀ w, 0 ≤ Dw w := fun w => sq_nonneg _
  refine ⟨C11 * CT * ∑ w, Walks.greenFn G d v w * Dw w, fun j => ?_⟩
  set M := rdM G T b δ j with hMdef
  have hM : M.Valid := rdM_valid (fun x => (hb x).1) hδ0.le j
  have hε0 : 0 < M.ε := rd_eps_pos hδ0 j
  have hε1 : M.ε < 1 := (rd_eps_facts hδ0.le j).2.2.2
  obtain ⟨hT0, hTG⟩ := hTj V G hdeg (j + 1) (Nat.succ_pos j)
  set Bk : ℕ → V → ℝ := fun k w => C11 *
    (∑ i ∈ s' w, Real.exp (-(c * SCClock.gridT M.ε k * 2 ^ i / 2)) *
      Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2
  have hBk0 : ∀ k w, 0 ≤ Bk k w := fun k w => by positivity
  have hrow : ∀ r : List (Finset V), r.length < j + 1 → ∀ w,
      ∑ z, badllFL G T b α δ d A M' j r w z ^ 2 ≤ Bk r.length w := by
    intro r hr w
    by_cases hw : w ∈ M.avail (SCClock.annSet r)
    · refine (badll_FL_row A M' (fun x => (hb x).1) j r w).trans ?_
      have hτ0 := rd_gridT_nonneg hδ0.le j r.length
      have hτ1 : SCClock.gridT M.ε r.length ≤ 1 := (rd_gridT_le hδ0.le j r.length hr.le).trans hδ1
      have hval : (rdKappa G T b δ j (rdOrd G) r).Valid G d w :=
        ⟨hw, hb, hτ0, rdOrd_isSlotOrder G⟩
      have hblk : ∀ i ∈ s' w, Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i) ≤
          Real.sqrt C11 * (Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i / 2)) *
            Real.sqrt (2 ^ i * V'r G d A M' i w)) := by
        intro i hi
        have hL : IsLargeRow G d A M' i w := (mem_filter.mp hi).2
        have h1 := hblock V G hdeg _ w hval i
        rw [if_pos hL] at h1
        have hmin : min (rdKappa G T b δ j (rdOrd G) r).τ 1 = SCClock.gridT M.ε r.length :=
          min_eq_left hτ1
        rw [hmin] at h1
        refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
        rw [show C11 * Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i)) * 2 ^ i *
            V'r G d A M' i w = C11 * (Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i)) *
              (2 ^ i * V'r G d A M' i w)) by ring,
          Real.sqrt_mul hC11, Real.sqrt_mul (Real.exp_pos _).le, rd_sqrt_exp]
        congr 2; ring
      have hsum : ∑ i ∈ s' w, Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i) ≤
          Real.sqrt C11 * ∑ i ∈ s' w, Real.exp (-(c * SCClock.gridT M.ε r.length * 2 ^ i / 2)) *
            Real.sqrt (2 ^ i * V'r G d A M' i w) := by
        rw [mul_sum]; exact sum_le_sum hblk
      have hs0 : 0 ≤ ∑ i ∈ s' w, Real.sqrt (blockInt G d (rdKappa G T b δ j (rdOrd G) r) w i) :=
        sum_nonneg fun i _ => Real.sqrt_nonneg _
      have hsq := pow_le_pow_left₀ hs0 hsum 2
      rw [mul_pow, Real.sq_sqrt hC11] at hsq
      exact hsq
    · have h0 : ∀ z, badllFL G T b α δ d A M' j r w z = 0 := by
        intro z
        unfold badllFL
        refine sum_eq_zero fun m _ => ?_
        split_ifs
        · unfold rdIntRowT; rw [if_neg]; exact hw
        · rfl
      simp only [h0]; norm_num; exact hBk0 _ _
  have hcol : ∀ r : List (Finset V), r.length < j + 1 →
      ∑ z, (∑ w, sibBt G T b α δ d j r v w * badllFL G T b α δ d A M' j r w z) ^ 2 ≤
        ∑ w, Tj G d α δ Cq (j + 1) v w * ∑ z, badllFL G T b α δ d A M' j r w z ^ 2 := by
    intro r hr
    have hz : ∀ z, (∑ w, sibBt G T b α δ d j r v w * badllFL G T b α δ d A M' j r w z) ^ 2 ≤
        ∑ w, Tj G d α δ Cq (j + 1) v w * badllFL G T b α δ d A M' j r w z ^ 2 := by
      intro z
      exact rd_col_le H_c12_act G hCq hδ0 j (rdAt G T b α δ d j) (rdAt G T b α δ d j)
        (fun r x y => rdAt_nonneg (fun x => (hb x).1) r x y)
        (fun r x y => by rw [abs_of_nonneg (rdAt_nonneg (fun x => (hb x).1) r x y)])
        (fun r hr g x => rdAt_action hcI hCI hI hdeg hb hδ0 hδ1 hα j r hr g x)
        r (by omega) (fun w => badllFL G T b α δ d A M' j r w z) v
    calc _ ≤ ∑ z, ∑ w, Tj G d α δ Cq (j + 1) v w * badllFL G T b α δ d A M' j r w z ^ 2 :=
          sum_le_sum fun z _ => hz z
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun w _ => by rw [mul_sum]
  have hV'0 : ∀ i w, 0 ≤ V'r G d A M' i w := fun i w => rd_V'r_nonneg G d hM' i w
  have hstep : ∀ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * M.ε *
      ∑ z, (∑ w, sibBt G T b α δ d j r v w * badllFL G T b α δ d A M' j r w z) ^ 2 ≤
      M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := by
    intro k hk
    have hk' : k < j + 1 := mem_range.mp hk
    calc ∑ r ∈ M.recs k, M.recordProb r * M.ε *
          ∑ z, (∑ w, sibBt G T b α δ d j r v w * badllFL G T b α δ d A M' j r w z) ^ 2
        ≤ ∑ r ∈ M.recs k, M.recordProb r * M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := by
          refine sum_le_sum fun r hr => ?_
          have hlen : r.length = k := SCClock.ClockData.length_of_mem_recs hr
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
            (SCClock.ClockData.recordProb_nonneg hM r) hε0.le)
          refine (hcol r (by omega)).trans (sum_le_sum fun w _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (hT0 v w)
          rw [← hlen]; exact hrow r (by omega) w
      _ = M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := by
          rw [← sum_mul, ← sum_mul, SCClock.ClockData.sum_recordProb hM k, one_mul]
  have htime : ∀ w, ∑ k ∈ range (j + 1), M.ε * Bk k w ≤
      C11 * (M.ε * Dw w + 16 / c * V'fun G d A M' w) := by
    intro w
    have h1 := rd_time_kernel hc hε0 hε1 (j + 1) (Fintype.card V + 2) (s' w) (hs' w)
      (fun i => V'r G d A M' i w) (fun i => hV'0 i w)
    have h2 : ∑ i ∈ s' w, V'r G d A M' i w ≤ V'fun G d A M' w :=
      sum_le_sum_of_subset_of_nonneg (hs' w) (fun i _ _ => hV'0 i w)
    calc ∑ k ∈ range (j + 1), M.ε * Bk k w
        = C11 * ∑ k ∈ range (j + 1), M.ε *
            (∑ i ∈ s' w, Real.exp (-(c * SCClock.gridT M.ε k * 2 ^ i / 2)) *
              Real.sqrt (2 ^ i * V'r G d A M' i w)) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by simp only [Bk]; ring
      _ ≤ C11 * (M.ε * Dw w + 16 / c * ∑ i ∈ s' w, V'r G d A M' i w) :=
          mul_le_mul_of_nonneg_left h1 hC11
      _ ≤ C11 * (M.ε * Dw w + 16 / c * V'fun G d A M' w) := by
          apply mul_le_mul_of_nonneg_left _ hC11
          have : 0 ≤ 16 / c := by positivity
          nlinarith
  have hTle : ∀ w, Tj G d α δ Cq (j + 1) v w ≤ CT * Walks.greenFn G d v w := by
    intro w
    refine le_trans ?_ (hTG v w)
    rw [← Finset.add_sum_erase _ _ (mem_univ v), Walks.greenFn_self, one_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun y _ =>
      mul_nonneg (Walks.greenFn_nonneg G d v y) (hT0 y w))
  have hεj : M.ε ≤ 1 / ((j : ℝ) + 1) := by
    have h := (rd_eps_facts hδ0.le j).2.2.1
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    exact h.trans (div_le_div_of_nonneg_right hδ1 hj.le)
  calc ∑ k ∈ range (j + 1), ∑ r ∈ M.recs k, M.recordProb r * M.ε *
        ∑ z, (∑ w, sibBt G T b α δ d j r v w * badllFL G T b α δ d A M' j r w z) ^ 2
      ≤ ∑ k ∈ range (j + 1), M.ε * ∑ w, Tj G d α δ Cq (j + 1) v w * Bk k w := sum_le_sum hstep
    _ = ∑ w, Tj G d α δ Cq (j + 1) v w * ∑ k ∈ range (j + 1), M.ε * Bk k w := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun w _ => sum_congr rfl fun k _ => by ring
    _ ≤ ∑ w, Tj G d α δ Cq (j + 1) v w *
          (C11 * (M.ε * Dw w + 16 / c * V'fun G d A M' w)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (htime w) (hT0 v w)
    _ = C11 * (16 / c) * TV' G d α δ Cq A M' (j + 1) v +
          M.ε * (C11 * ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w) := by
        unfold TV'
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun w _ => by ring
    _ ≤ C11 * (16 / c) * TV' G d α δ Cq A M' (j + 1) v +
          C11 * CT * (∑ w, Walks.greenFn G d v w * Dw w) / ((j : ℝ) + 1) := by
        refine add_le_add le_rfl ?_
        have h1 : ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w ≤
            CT * ∑ w, Walks.greenFn G d v w * Dw w := by
          rw [mul_sum]
          exact sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_right (hTle w) (hDw0 w); linarith
        have h2 : 0 ≤ ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w :=
          sum_nonneg fun w _ => mul_nonneg (hT0 v w) (hDw0 w)
        calc M.ε * (C11 * ∑ w, Tj G d α δ Cq (j + 1) v w * Dw w)
            ≤ 1 / ((j : ℝ) + 1) * (C11 * (CT * ∑ w, Walks.greenFn G d v w * Dw w)) :=
              mul_le_mul hεj (mul_le_mul_of_nonneg_left h1 hC11) (mul_nonneg hC11 h2)
                (by positivity)
          _ = _ := by ring

end c13

end SM
end SCClkSib
end CritFPTAS
