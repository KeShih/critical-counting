import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `cov_rowsum_le_opMass`

Proves the frozen node `SCN10Nodes.cov_rowsum_le_opMass` (`proof/levels.md:133`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem occf_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v := by
  rw [SCGen.occf_eq_hcOcc]
  exact hcE_nonneg hb fun J _ => by unfold occ; split_ifs <;> norm_num

private theorem occf_le_one {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    SCGen.occf G b R v ≤ 1 := by
  rw [SCGen.occf_eq_hcOcc]
  have h := hcE_mono (G := G) hb (T := R) (f := occ v) (f' := fun _ => 1)
    (fun J _ => by unfold occ; split_ifs <;> norm_num)
  rwa [hcE_const hb] at h

private theorem varf_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    0 ≤ SCGen.varf G b R v :=
  mul_nonneg (occf_nonneg hb R v) (sub_nonneg.mpr (occf_le_one hb R v))

private theorem list_abs_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map (fun a => |f a|)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private theorem abs_opathW_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (Γ : List (Finset V × V)) :
    |SCGen.opathW G b Γ| = (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod := by
  induction Γ with
  | nil => simp [SCGen.opathW]
  | cons q Γ ih =>
    simp only [SCGen.opathW] at ih ⊢
    simp only [List.map_cons, List.prod_cons, abs_mul, abs_neg,
      abs_of_nonneg (occf_nonneg hb q.1 q.2), ih]

private theorem opathsN_length_lt (ord : Finset V → V → List V) (y : V) :
    ∀ (n : ℕ) (R : Finset V) (i : V) (Γ : List (Finset V × V)),
      Γ ∈ SCGen.opathsN ord n R i y → Γ.length < n
  | 0, _, _, _, hΓ => by simp [SCGen.opathsN] at hΓ
  | n + 1, R, i, Γ, hΓ => by
    unfold SCGen.opathsN at hΓ
    by_cases hiy : i = y
    · rw [if_pos hiy, List.mem_singleton] at hΓ
      subst hΓ
      exact Nat.zero_lt_succ n
    · rw [if_neg hiy, List.mem_flatMap] at hΓ
      rcases hΓ with ⟨p, _, hmem⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨γ, hγ, rfl⟩
      exact Nat.succ_lt_succ (opathsN_length_lt ord y n p.1 p.2 γ hγ)

private theorem list_sum_eq_sum_filter_range {α : Type*} (L : List α) (len : α → ℕ)
    (w : α → ℝ) (N : ℕ) (hL : ∀ a ∈ L, len a < N) :
    (L.map w).sum =
      ∑ l ∈ range N, ((L.filter (fun a => decide (len a = l))).map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : len a < N := hL a List.mem_cons_self
    have ih' := ih fun b hb => hL b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, ih']
    have hstep :
        ∀ l ∈ range N,
          (((a :: L).filter (fun b => decide (len b = l))).map w).sum =
            (if len a = l then w a else 0) +
              ((L.filter (fun b => decide (len b = l))).map w).sum := by
      intro l _
      by_cases h : len a = l
      · simp [h]
      · simp [h]
    rw [sum_congr rfl hstep, sum_add_distrib, sum_ite_eq, if_pos (mem_range.mpr ha)]

/-- `proof/levels.md:133`: absolute covariance row sum bounded by the level sum of `opMass`. -/
theorem cov_rowsum_le_opMass_proof [Fintype V] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {x : V}
    (hx : x ∈ T) :
    ∑ y ∈ T, |hcCov G b T (occ x) (occ y)| ≤
      ∑ l ∈ range (T.card + 1), SCGen.varf G b T x * opMass G b ord T x l := by
  have hZ : ∀ R ⊆ T, SCGen.Zf G b R ≠ 0 :=
    fun R _ => (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb R)).ne'
  have hvar : 0 ≤ SCGen.varf G b T x := varf_nonneg hb T x
  let w : List (Finset V × V) → ℝ := fun Γ => (Γ.map (fun q => SCGen.occf G b q.1 q.2)).prod
  have hterm : ∀ y ∈ T,
      |hcCov G b T (occ x) (occ y)| ≤
        SCGen.varf G b T x *
          ∑ l ∈ range (T.card + 1),
            (((SCGen.opaths ord T x y).filter (fun Γ => decide (Γ.length = l))).map w).sum := by
    intro y _
    rw [← SCGen.covf_eq_hcCov b T x y, SCGen.op_cov b hord hx y hZ, abs_mul, abs_of_nonneg hvar]
    refine mul_le_mul_of_nonneg_left ?_ hvar
    calc |((SCGen.opaths ord T x y).map (SCGen.opathW G b)).sum|
        ≤ ((SCGen.opaths ord T x y).map (fun Γ => |SCGen.opathW G b Γ|)).sum :=
          list_abs_sum_le _ _
      _ = ((SCGen.opaths ord T x y).map w).sum := by
          congr 1
          exact List.map_congr_left fun Γ _ => abs_opathW_eq hb Γ
      _ = ∑ l ∈ range (T.card + 1),
            (((SCGen.opaths ord T x y).filter (fun Γ => decide (Γ.length = l))).map w).sum :=
          list_sum_eq_sum_filter_range (SCGen.opaths ord T x y) List.length w (T.card + 1)
            (fun Γ hΓ => opathsN_length_lt ord y (T.card + 1) T x Γ hΓ)
  calc ∑ y ∈ T, |hcCov G b T (occ x) (occ y)|
      ≤ ∑ y ∈ T, SCGen.varf G b T x *
          ∑ l ∈ range (T.card + 1),
            (((SCGen.opaths ord T x y).filter (fun Γ => decide (Γ.length = l))).map w).sum :=
        sum_le_sum hterm
    _ = SCGen.varf G b T x *
          ∑ y ∈ T, ∑ l ∈ range (T.card + 1),
            (((SCGen.opaths ord T x y).filter (fun Γ => decide (Γ.length = l))).map w).sum := by
        rw [mul_sum]
    _ = SCGen.varf G b T x *
          ∑ l ∈ range (T.card + 1), ∑ y ∈ T,
            (((SCGen.opaths ord T x y).filter (fun Γ => decide (Γ.length = l))).map w).sum := by
        rw [sum_comm]
    _ = ∑ l ∈ range (T.card + 1), SCGen.varf G b T x * opMass G b ord T x l := by
        rw [mul_sum]
        rfl

end Static

end CritFPTAS.SCN10
