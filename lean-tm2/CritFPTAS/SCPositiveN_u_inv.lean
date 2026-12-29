import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[U-INV]` (round 1)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14.1, §14.2 (U-INV). Proves
`u_inv_proof : PosUInvStmt d` (frozen statement `SCPositiveStmts.lean:228`, open node
`SCPositiveNodes.lean:36`). No `may_assume` hypotheses.

Source (positive.md §1, third paragraph): "For edge weights `s_{xy}=r_{xy}e^{-(τ_x+τ_y)/2}` the sum
of walk matrices is the inverse of the symmetric matrix with off-diagonals `−s_{xy}/(1−s_{xy}²)` on
edges and diagonal `1+Σ_{y∼x}s_{xy}²/(1−s_{xy}²)`. To check this for a vector of sources, write
`u_x` for the total and `u_{xy}` for the total from `y` with predecessor `x`. Solve
`u_{xy}=u_y−s_{xy}u_{yx}` and substitute into `u_x=f_x+Σ_y s_{xy}u_{xy}`. Absolute convergence holds
by the preceding bound." (The summability is a hypothesis of `PosUInvStmt`.)

## Proof

Fix the target `z` (a unit source `f = 1_z`).

* `uinvN G d τ l x y z` = `N_l(x→y,z)`: nonbacktracking walks of `l` steps from `y` to `z` whose
  first step is not `y → x` (the walks counted by `u_{xy}` at length `l`); `uinvNt` = `Σ_l N_l`.
* **First step** (`uinv_first_step`, finite length): an NB walk of `l+1` steps from `x` is `x :: w`
  with `w` an NB walk of `l` steps from a neighbour `y` of `x` whose first step is not `y → x`;
  its weight is `s_{xy}·wtW w`. Hence `U_{l+1}(x,z) = Σ_{y∼x} s_{xy} N_l(x→y,z)`
  (`uinv_posUl_succ`) and, splitting off the first step `y → x`,
  `U_{l+1}(y,z) = N_{l+1}(x→y,z) + s_{yx} N_l(y→x,z)` (`uinv_N_succ`); `N_0(x→y,z) = U_0(y,z)`.
* **Sums** (`0 ≤ N_l ≤ U_l`, so all series converge): the dart equation
  `u_{xy} = u_y − s_{yx} u_{yx}` (`uinv_dart`) and the vertex equation
  `u_x = δ_{xz} + Σ_{y∼x} s_{xy} u_{xy}` (`uinv_vertex`).
* **Solve** (`s ≤ 1/d ≤ 1/2`, so `1 − s² ≠ 0`): `u_{xy} = (u_y − s_{xy}u_x)/(1 − s_{xy}²)`
  (`uinv_solve`), and substitute: `(M U)(x,z) = δ_{xz}`.

Sanity check (by hand, `K₂` with weight `s`): `U = [[1,s],[s,1]]`, `M = (1−s²)^{-1}[[1,−s],[−s,1]]`,
`MU = 1`.

Reused (exact names): `SCGen.nbw`, `SCGen.wtW` (equations), `SCGen.wtW_nonneg`,
`SCGen.N.nbJoin_decomp_mem_nbw`, `SCGen.N.nbJoin_decomp_isNBW_cons_cons`,
`CritFPTAS.IntersectionBound.isNBW_tail`, `posS_symm`, `posS_le`, `posS_nonneg`,
`posUl_zero_len` (`SCPositiveBasic`); Mathlib `Finset.sum_image`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.filter_filter`, `Finset.filter_congr`,
`Finset.sum_ite_eq`, `Finset.sum_ite_eq'`, `Finset.sum_filter`, `SimpleGraph.neighborFinset_eq_filter`,
`Summable.tsum_eq_zero_add`, `summable_nat_add_iff`, `Summable.tsum_sub`, `Summable.tsum_mul_left`,
`Summable.tsum_finsetSum`, `Summable.of_nonneg_of_le`, `Matrix.mul_apply`, `Matrix.one_apply`,
`inv_anti₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Matrix CritFPTAS.IntersectionBound

section uinv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-! ### The first-step decomposition of nonbacktracking walks -/

open Classical in
/-- NB walks of `l+1` steps from `x` are the lists `x :: w`, `w` an NB walk of `l` steps with
`x :: w` nonbacktracking. -/
theorem uinv_image_cons (l : ℕ) (x : V) (P : List V → Prop) [DecidablePred P] :
    (SCGen.nbw G (l + 1)).filter (fun w => w.head? = some x ∧ P w) =
      ((SCGen.nbw G l).filter (fun w => IsNBW G (x :: w) ∧ P (x :: w))).image (List.cons x) := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_image, SCGen.N.nbJoin_decomp_mem_nbw]
  constructor
  · rintro ⟨⟨hlen, hnb⟩, hx, hP⟩
    cases w with
    | nil => simp at hlen
    | cons a w' =>
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine ⟨w', ⟨⟨hlen, ?_⟩, hnb, hP⟩, rfl⟩
      cases w' with
      | nil => simp at hlen
      | cons b r => exact isNBW_tail hnb
  · rintro ⟨w', ⟨⟨hlen, -⟩, hnb, hP⟩, rfl⟩
    exact ⟨⟨by simp [hlen], hnb⟩, by simp, hP⟩

/-- **First step** at finite length: the NB walks of `l+1` steps from `x` satisfying `P`, weighted by
`wtW s`, are `Σ_{y∼x} s_{xy}·` the NB walks `w` of `l` steps from `y` whose first step is not
`y → x` and with `P (x :: w)`. -/
theorem uinv_first_step (s : V → V → ℝ) (l : ℕ) (x : V) (P : List V → Prop) [DecidablePred P] :
    ∑ w ∈ (SCGen.nbw G (l + 1)).filter (fun w => w.head? = some x ∧ P w), SCGen.wtW s w =
      ∑ y ∈ G.neighborFinset x, s x y *
        ∑ w ∈ (SCGen.nbw G l).filter
          (fun w => w.head? = some y ∧ w.tail.head? ≠ some x ∧ P (x :: w)), SCGen.wtW s w := by
  classical
  rw [uinv_image_cons G l x P, Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
  have hmap : ∀ w ∈ (SCGen.nbw G l).filter (fun w => IsNBW G (x :: w) ∧ P (x :: w)),
      w.headD x ∈ G.neighborFinset x := by
    intro w hw
    rw [Finset.mem_filter, SCGen.N.nbJoin_decomp_mem_nbw] at hw
    obtain ⟨⟨hlen, -⟩, hnb, -⟩ := hw
    cases w with
    | nil => simp at hlen
    | cons b r =>
      rw [SCGen.N.nbJoin_decomp_isNBW_cons_cons] at hnb
      simpa [SimpleGraph.mem_neighborFinset] using hnb.1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hadj : G.Adj x y := (SimpleGraph.mem_neighborFinset _ _ _).1 hy
  rw [Finset.mul_sum, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun w hw => ?_) fun w hw => ?_
  · rw [SCGen.N.nbJoin_decomp_mem_nbw] at hw
    obtain ⟨hlen, hnbw⟩ := hw
    cases w with
    | nil => simp at hlen
    | cons b r =>
      rw [SCGen.N.nbJoin_decomp_isNBW_cons_cons]
      simp only [List.headD_cons, List.head?_cons, List.tail_cons, Option.some.injEq]
      constructor
      · rintro ⟨⟨⟨-, hr, -⟩, hP⟩, rfl⟩
        exact ⟨rfl, hr, hP⟩
      · rintro ⟨rfl, hr, hP⟩
        exact ⟨⟨⟨hadj, hr, hnbw⟩, hP⟩, rfl⟩
  · rw [Finset.mem_filter, SCGen.N.nbJoin_decomp_mem_nbw] at hw
    obtain ⟨⟨hlen, -⟩, hy', -⟩ := hw
    cases w with
    | nil => simp at hlen
    | cons b r =>
      simp only [List.head?_cons, Option.some.injEq] at hy'
      subst hy'
      simp only [SCGen.wtW]

/-! ### Dart walks `N_l(x→y,z)` -/

/-- `N_l(x→y,z)`: the `wtW s`-weight of the nonbacktracking walks of `l` steps from `y` to `z`
whose first step is not `y → x` ("the total from `y` with predecessor `x`", at length `l`). -/
def uinvN (τ : V → ℝ) (l : ℕ) (x y z : V) : ℝ :=
  ∑ w ∈ (SCGen.nbw G l).filter
      (fun w => w.head? = some y ∧ w.tail.head? ≠ some x ∧ w.getLast? = some z),
    SCGen.wtW (posS G d τ) w

/-- `u_{xy}` for the unit source at `z`: `Σ_l N_l(x→y,z)`. -/
def uinvNt (τ : V → ℝ) (x y z : V) : ℝ := ∑' l : ℕ, uinvN G d τ l x y z

theorem uinv_N_nonneg (τ : V → ℝ) (l : ℕ) (x y z : V) : 0 ≤ uinvN G d τ l x y z :=
  Finset.sum_nonneg fun w _ => SCGen.wtW_nonneg _ (posS_nonneg G d τ) w

theorem uinv_N_le (τ : V → ℝ) (l : ℕ) (x y z : V) : uinvN G d τ l x y z ≤ posUl G d τ l y z := by
  unfold uinvN posUl
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun w _ _ => SCGen.wtW_nonneg _ (posS_nonneg G d τ) w
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.1, hw.2.2.2⟩

/-- `N_0(x→y,z) = U_0(y,z)` (the zero-length walk has no first step). -/
theorem uinv_N_zero (τ : V → ℝ) (x y z : V) : uinvN G d τ 0 x y z = posUl G d τ 0 y z := by
  unfold uinvN posUl
  refine Finset.sum_congr (Finset.filter_congr fun w hw => ?_) fun _ _ => rfl
  rw [SCGen.N.nbJoin_decomp_mem_nbw] at hw
  obtain ⟨hlen, -⟩ := hw
  cases w with
  | nil => simp at hlen
  | cons a r =>
    cases r with
    | nil => simp
    | cons b r => simp at hlen

/-- `U_{l+1}(x,z) = Σ_{y∼x} s_{xy} N_l(x→y,z)` ("`u_x=f_x+Σ_y s_{xy}u_{xy}`" at length `l+1`). -/
theorem uinv_posUl_succ (τ : V → ℝ) (l : ℕ) (x z : V) :
    posUl G d τ (l + 1) x z =
      ∑ y ∈ G.neighborFinset x, posS G d τ x y * uinvN G d τ l x y z := by
  unfold posUl
  rw [uinv_first_step G (posS G d τ) l x (fun w => w.getLast? = some z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold uinvN
  refine Finset.sum_congr (Finset.filter_congr fun w hw => ?_) fun _ _ => rfl
  rw [SCGen.N.nbJoin_decomp_mem_nbw] at hw
  obtain ⟨hlen, -⟩ := hw
  cases w with
  | nil => simp at hlen
  | cons b r => simp only [List.getLast?_cons_cons]

/-- Walks from `y` either start with `y → x` or not:
`U_{l+1}(y,z) = N_{l+1}(x→y,z) + s_{yx} N_l(y→x,z)` for an edge `x ∼ y`. -/
theorem uinv_N_succ (τ : V → ℝ) (l : ℕ) {x y : V} (hxy : G.Adj x y) (z : V) :
    posUl G d τ (l + 1) y z =
      uinvN G d τ (l + 1) x y z + posS G d τ y x * uinvN G d τ l y x z := by
  have h1 := uinv_posUl_succ G d τ l y z
  have h2 : uinvN G d τ (l + 1) x y z = ∑ w ∈ G.neighborFinset y,
      posS G d τ y w * (if w = x then 0 else uinvN G d τ l y w z) := by
    unfold uinvN
    rw [uinv_first_step G (posS G d τ) l y
      (fun w => w.tail.head? ≠ some x ∧ w.getLast? = some z)]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    split_ifs with hwx
    · subst hwx
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_filter] at hu
      simp only [List.tail_cons] at hu
      exact absurd hu.2.1 hu.2.2.2.1
    · refine Finset.sum_congr (Finset.filter_congr fun u hu => ?_) fun _ _ => rfl
      rw [SCGen.N.nbJoin_decomp_mem_nbw] at hu
      obtain ⟨hlen, -⟩ := hu
      cases u with
      | nil => simp at hlen
      | cons b r =>
        simp only [List.head?_cons, List.tail_cons, Option.some.injEq, List.getLast?_cons_cons,
          ne_eq]
        constructor
        · rintro ⟨rfl, hr, -, hl⟩
          exact ⟨rfl, hr, hl⟩
        · rintro ⟨rfl, hr, hl⟩
          exact ⟨rfl, hr, hwx, hl⟩
  have hx : x ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm
  have hsplit : ∀ w, posS G d τ y w * uinvN G d τ l y w z =
      posS G d τ y w * (if w = x then 0 else uinvN G d τ l y w z) +
        (if w = x then posS G d τ y w * uinvN G d τ l y w z else 0) := by
    intro w; split_ifs <;> ring
  rw [h1, h2, Finset.sum_congr rfl (fun w _ => hsplit w), Finset.sum_add_distrib,
    Finset.sum_ite_eq', if_pos hx]

/-! ### Summation over lengths -/

theorem uinv_summable_N (τ : V → ℝ) (hsum : ∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y))
    (x y z : V) : Summable (fun l : ℕ => uinvN G d τ l x y z) :=
  Summable.of_nonneg_of_le (fun l => uinv_N_nonneg G d τ l x y z)
    (fun l => uinv_N_le G d τ l x y z) (hsum y z)

/-- **Dart equation** "`u_{xy}=u_y−s_{xy}u_{yx}`" (unit source at `z`). -/
theorem uinv_dart (τ : V → ℝ) (hsum : ∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y))
    {x y : V} (hxy : G.Adj x y) (z : V) :
    uinvNt G d τ x y z = posU G d τ y z - posS G d τ y x * uinvNt G d τ y x z := by
  have hNs := fun a b => uinv_summable_N G d τ hsum a b z
  have hsU1 : Summable (fun l => posUl G d τ (l + 1) y z) :=
    (summable_nat_add_iff (f := fun l => posUl G d τ l y z) 1).2 (hsum y z)
  have hstep : ∀ l, uinvN G d τ (l + 1) x y z =
      posUl G d τ (l + 1) y z - posS G d τ y x * uinvN G d τ l y x z := fun l => by
    have := uinv_N_succ G d τ l hxy z
    linarith
  have hU : posU G d τ y z = ∑' l : ℕ, posUl G d τ l y z := rfl
  unfold uinvNt
  rw [hU, (hNs x y).tsum_eq_zero_add, tsum_congr hstep,
    hsU1.tsum_sub ((hNs y x).mul_left (posS G d τ y x)), (hNs y x).tsum_mul_left, uinv_N_zero,
    (hsum y z).tsum_eq_zero_add]
  ring

/-- **Vertex equation** "`u_x=f_x+Σ_y s_{xy}u_{xy}`" (unit source `f = 1_z`). -/
theorem uinv_vertex (τ : V → ℝ) (hsum : ∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y))
    (x z : V) :
    posU G d τ x z = (if x = z then 1 else 0) +
      ∑ y ∈ G.neighborFinset x, posS G d τ x y * uinvNt G d τ x y z := by
  have hNs := fun a b => uinv_summable_N G d τ hsum a b z
  have hU : posU G d τ x z = ∑' l : ℕ, posUl G d τ l x z := rfl
  rw [hU, (hsum x z).tsum_eq_zero_add, posUl_zero_len,
    tsum_congr (fun l => uinv_posUl_succ G d τ l x z),
    Summable.tsum_finsetSum (fun y _ => (hNs x y).mul_left _)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(hNs x y).tsum_mul_left]
  rfl

/-- **Solve** the two dart equations of an edge: `u_{xy} = (u_y − s_{xy}u_x)/(1 − s_{xy}²)`. -/
theorem uinv_solve (τ : V → ℝ) (hsum : ∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y))
    {x y : V} (hxy : G.Adj x y) (z : V) (hne : 1 - posS G d τ x y ^ 2 ≠ 0) :
    uinvNt G d τ x y z =
      (posU G d τ y z - posS G d τ x y * posU G d τ x z) / (1 - posS G d τ x y ^ 2) := by
  have e1 := uinv_dart G d τ hsum hxy z
  have e2 := uinv_dart G d τ hsum hxy.symm z
  rw [posS_symm G d τ y x] at e1
  rw [eq_div_iff hne]
  linear_combination e1 - posS G d τ x y * e2

end uinv

/-- **[U-INV]** positive.md §1: "For edge weights `s_{xy}=r_{xy}e^{-(τ_x+τ_y)/2}` the sum of walk
matrices is the inverse of the symmetric matrix with off-diagonals `−s_{xy}/(1−s_{xy}²)` on edges and
diagonal `1+Σ_{y∼x}s_{xy}²/(1−s_{xy}²)`. To check this for a vector of sources, write `u_x` for the
total and `u_{xy}` for the total from `y` with predecessor `x`. Solve `u_{xy}=u_y−s_{xy}u_{yx}` and
substitute into `u_x=f_x+Σ_y s_{xy}u_{xy}`." Statement: `PosUInvStmt` (frozen). -/
theorem u_inv_proof {d : ℕ} (hd : 2 ≤ d) : PosUInvStmt d := by
  intro V _ _ G _ hdeg τ hτ hsum
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hd2
  have hne : ∀ a b : V, 1 - posS G d τ a b ^ 2 ≠ 0 := by
    intro a b
    have h0 := posS_nonneg G d τ a b
    have h1 := posS_le G d hτ a b
    nlinarith
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  set D : ℝ := 1 + ∑ y ∈ G.neighborFinset x, posS G d τ x y ^ 2 / (1 - posS G d τ x y ^ 2)
    with hD
  have hM : ∀ w, posM G d τ x w * posU G d τ w z =
      (if x = w then D * posU G d τ x z else 0) +
        (if G.Adj x w then -(posS G d τ x w / (1 - posS G d τ x w ^ 2)) * posU G d τ w z
          else 0) := by
    intro w
    unfold posM
    by_cases h : x = w
    · subst h
      simp [hD]
    · simp only [if_neg h, zero_add]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun w _ => hM w), Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _), ← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter]
  have hV := uinv_vertex G d τ hsum x z
  have key : D * posU G d τ x z + ∑ y ∈ G.neighborFinset x,
      -(posS G d τ x y / (1 - posS G d τ x y ^ 2)) * posU G d τ y z =
      posU G d τ x z - ∑ y ∈ G.neighborFinset x, posS G d τ x y * uinvNt G d τ x y z := by
    rw [hD, add_mul, one_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [uinv_solve G d τ hsum ((SimpleGraph.mem_neighborFinset _ _ _).1 hy) z (hne x y)]
    ring
  rw [key]
  linarith

end CritFPTAS.SCPositive
