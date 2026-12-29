import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCObsBasic
import CritFPTAS.Walks
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-OBS (obligation `scobs`): node `o2_sel` (node file, sorry-free)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o2_sel).
Frozen statement: `SCObsNodes.lean:165` (`CritFPTAS.SCObs.o2_sel`), may assume: none.

Source (observations.md §1): "At each reachable site select the route in the chosen tree. The
contribution of selected routes to the sum of `(1+b)`-powers of endpoint masses is at most
`C Σ_{z∈B_v} d^{-(1+b)dist_H(v,z)}`, by grouping according to the first visit and counting
subsequent steps. Raise to `2/b`, sum the geometric dyadic factors at the appropriate powers, and
use monotonicity of sequence norms to get the required contribution to (O2)."

Proof (`r = d⁻¹`):
1. `o2_sel_split` (grouping by the first visit): the selected route `l` to `z ∈ D` is a shortest
   path; cut it at its first `D`-vertex `x` (`Walks.first_hit`). The prefix is a shortest path
   from `v` to `x` meeting `D` only at `x`, so `IsFirstVis H D v x`, and the suffix `s` is a
   simple path from `x` to `z`; `wd d l = r^{dist(v,x)} · wd d s`.
2. `o2_sel_point`, `o2_sel_sum` ("counting subsequent steps" via (C1)): `wd d s ≤ 1`, `1 + b ≥ 2`
   and `wd d s ≤ G(x,z)` give `MkSel_k(z)^{1+b} ≤ Σ_{x∈B} r^{(1+b)dist(v,x)} G(x,z)²`; summing
   over `z` and `Walks.green_square_sum`, `Σ_z MkSel_k(z)^{1+b} ≤ C_G Σ_{x∈B} r^{(1+b)dist(v,x)}
   ≤ C_G (Σ_{x∈B} r^{2 dist(v,x)})^{(1+b)/2}` (monotonicity of sequence norms,
   `o2_sel_sum_rpow_le`, exponent `(1+b)/2 ≥ 1`).
3. `o2_sel_dyadic`: `N_k(f)^{1+1/b} = (k^{-1} Σ|f|^{1+b})^{1/b}`, so the scale-`2^j` term is at most
   `q^j T^{1/b}` with `q = (1/2)^{1/b} < 1`; the geometric sum gives `K_sel ≤ (1-q)^{-1} T^{1/b}`.
4. Square: `K_sel² ≤ (1-q)^{-2} C_G^{2/b} L^{1+1/b}` with `L = Σ_{x∈B_v} r^{2dist(v,x)}`, and
   `L ≤ L^0_v` (equal if `v ∉ D`; if `v ∈ D` every first visit is `v` itself, so `L ≤ 1 = L^0_v`).

Main theorem `CritFPTAS.SCObs.N.o2_sel` (§11.2 convention); `N.o2_sel_proof` is the same theorem
under the name requested by the prover task. Both have the frozen type verbatim.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-- Monotonicity of sequence norms (`ℓ¹ ⊂ ℓ^p`, `p ≥ 1`): `Σ a_i^p ≤ (Σ a_i)^p` for `a ≥ 0`. -/
theorem o2_sel_sum_rpow_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {p : ℝ} (hp : 1 ≤ p) : ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  have hS0 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg ha
  have hp0 : (1 : ℝ) + (p - 1) ≠ 0 := by linarith
  have e : ∀ x : ℝ, 0 ≤ x → x ^ p = x * x ^ (p - 1) := by
    intro x hx
    have h := Real.rpow_add' hx hp0
    rw [Real.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at h
    exact h
  calc ∑ i ∈ s, a i ^ p = ∑ i ∈ s, a i * a i ^ (p - 1) :=
        sum_congr rfl fun i hi => e _ (ha i hi)
    _ ≤ ∑ i ∈ s, a i * (∑ i ∈ s, a i) ^ (p - 1) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ha i hi) (single_le_sum ha hi) (by linarith)) (ha i hi)
    _ = (∑ i ∈ s, a i) * (∑ i ∈ s, a i) ^ (p - 1) := by rw [← sum_mul]
    _ = (∑ i ∈ s, a i) ^ p := (e _ hS0).symm

/-- `(a²)^{p/2} = a^p` for `a ≥ 0`. -/
theorem o2_sel_rpow_sq {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : (a ^ 2) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha]
  congr 1
  ring

section graph

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A simple path list bounds the distance: `l ∈ pl H x y` gives `Reachable x y` and
`dist x y ≤ |l| - 1` (`Walk.ofSupport`, `SimpleGraph.dist_le`). -/
theorem o2_sel_dist_le {x y : V} {l : List V} (hl : l ∈ pl H x y) :
    H.Reachable x y ∧ H.dist x y ≤ l.length - 1 := by
  rw [mem_pl] at hl
  obtain ⟨h1, h2, _, h4⟩ := hl
  have hne : l ≠ [] := ne_nil_of_head h1
  have e1 : l.head hne = x := by
    rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = y := by
    rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  let w : H.Walk x y := (Walk.ofSupport l hne h4).copy e1 e2
  have hw : w.length = l.length - 1 := by
    simp only [w, Walk.length_copy, Walk.length_ofSupport]
  exact ⟨⟨w⟩, hw ▸ dist_le w⟩

/-- The selected route, when it is a simple path, is a shortest one. -/
theorem o2_sel_selPath_len {v z : V} (h : selPath H v z ∈ pl H v z) :
    (selPath H v z).length = H.dist v z + 1 := by
  unfold selPath at h ⊢
  split_ifs at h ⊢ with h'
  · exact (Classical.choose_spec h').2
  · exact absurd (mem_pl.1 h).1 (by simp)

/-- **Grouping by the first visit.** A shortest path `l` from `v` to `z ∈ D` passes through a
first visit `x` (`IsFirstVis H D v x`: its first `D`-vertex), and its weight is
`d^{-dist(v,x)}` times the weight of a simple path `s` from `x` to `z`. -/
theorem o2_sel_split (d : ℕ) (D : Finset V) {v z : V} (hz : z ∈ D) {l : List V}
    (hl : l ∈ pl H v z) (hlen : l.length = H.dist v z + 1) :
    ∃ x, IsFirstVis H D v x ∧ ∃ s ∈ pl H x z,
      wd d l = ((d : ℝ)⁻¹) ^ H.dist v x * wd d s := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_pl.1 hl
  have hzl : z ∈ l := List.mem_of_getLast? h2
  obtain ⟨A, x, ρ, hsplit, hxD, hA⟩ := first_hit D.toList ⟨z, hzl, Finset.mem_toList.2 hz⟩
  rw [Finset.mem_toList] at hxD
  have hA' : ∀ a ∈ A, a ∉ D := fun a ha h => hA a ha (Finset.mem_toList.2 h)
  have e1 : l = (A ++ [x]) ++ ρ := by rw [hsplit]; simp
  have hp : A ++ [x] ∈ pl H v x := by
    rw [mem_pl]
    refine ⟨?_, by simp, ?_, ?_⟩
    · rw [hsplit] at h1
      rcases A with _ | ⟨a, A⟩ <;> simpa using h1
    · rw [e1] at h3; exact (List.nodup_append.1 h3).1
    · rw [e1] at h4; exact h4.left_of_append
  have hs : x :: ρ ∈ pl H x z := by
    rw [mem_pl]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h2; exact h2
    · rw [hsplit] at h3; exact (List.nodup_append.1 h3).2.1
    · rw [hsplit] at h4; exact h4.right_of_append
  obtain ⟨hr1, hd1⟩ := o2_sel_dist_le H hp
  obtain ⟨_, hd2⟩ := o2_sel_dist_le H hs
  have htri := hr1.dist_triangle_left z
  have hlen' : l.length = A.length + ρ.length + 1 := by
    rw [hsplit, List.length_append, List.length_cons]; omega
  simp only [List.length_append, List.length_cons, List.length_nil] at hd1 hd2
  have hdx : H.dist v x = A.length := by omega
  have hfv : IsFirstVis H D v x := by
    unfold IsFirstVis
    refine ⟨hxD, A ++ [x], hp, by simp [hdx], ?_⟩
    intro y hy hyD
    rcases List.mem_append.1 hy with hy | hy
    · exact absurd hyD (hA' y hy)
    · simpa using hy
  refine ⟨x, hfv, x :: ρ, hs, ?_⟩
  unfold wd
  rw [hdx, hlen', ← pow_add]
  -- the exponents `A.length + ρ.length + 1 - 1` and `A.length + ((x :: ρ).length - 1)` agree
  congr 1

/-- **Pointwise bound** for the selected route: for `z ∈ D` and any finset `B` containing every
first visit, `|M^sel_k(z)|^{1+b} ≤ Σ_{x∈B} (d^{-dist(v,x)})^{1+b} G(x,z)²` (`b ≥ 1`). -/
theorem o2_sel_point {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 1 ≤ b) (D : Finset V) (v : V) (k : ℕ)
    {z : V} (hz : z ∈ D) (B : Finset V) (hB : ∀ x, IsFirstVis H D v x → x ∈ B) :
    |MkSel H d D v k z| ^ (1 + b) ≤
      ∑ x ∈ B, (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * greenFn H d x z ^ 2 := by
  have hr0 : 0 < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hr1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hf0 : ∀ x, 0 ≤ (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * greenFn H d x z ^ 2 := fun x =>
    mul_nonneg (Real.rpow_nonneg (pow_nonneg hr0.le _) _) (sq_nonneg _)
  unfold MkSel
  split_ifs with hc
  · obtain ⟨-, hl, -⟩ := hc
    obtain ⟨x, hx, s, hs, hw⟩ := o2_sel_split H d D hz hl (o2_sel_selPath_len H hl)
    rw [hw, abs_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (wd_nonneg d s)),
      Real.mul_rpow (pow_nonneg hr0.le _) (wd_nonneg d s)]
    refine le_trans ?_ (single_le_sum (f := fun x =>
      (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * greenFn H d x z ^ 2) (fun x _ => hf0 x) (hB x hx))
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (pow_nonneg hr0.le _) _)
    have hs0 : 0 < wd d s := by unfold wd; exact pow_pos hr0 _
    have hs1 : wd d s ≤ 1 := by unfold wd; exact pow_le_one₀ hr0.le hr1
    have hG : wd d s ≤ greenFn H d x z := by
      rw [greenFn_eq_pl]
      exact single_le_sum (f := fun l => wd d l) (fun l _ => wd_nonneg d l) hs
    calc wd d s ^ (1 + b) ≤ wd d s ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
      _ = wd d s ^ 2 := Real.rpow_two _
      _ ≤ greenFn H d x z ^ 2 := pow_le_pow_left₀ hs0.le hG 2
  · rw [abs_zero, Real.zero_rpow (by linarith)]
    exact sum_nonneg fun x _ => hf0 x

/-- **Sum over endpoints** (grouping by the first visit, (C1), monotonicity of sequence norms):
`Σ_{z∈D} |M^sel_k(z)|^{1+b} ≤ C_G (Σ_{x∈B} d^{-2 dist(v,x)})^{(1+b)/2}`. -/
theorem o2_sel_sum {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 1 ≤ b) {CG : ℝ}
    (hCG : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ CG) (hCG0 : 0 ≤ CG) (D : Finset V) (v : V) (k : ℕ)
    (B : Finset V) (hB : ∀ x, IsFirstVis H D v x → x ∈ B) :
    ∑ z ∈ D, |MkSel H d D v k z| ^ (1 + b) ≤
      CG * (∑ x ∈ B, ((d : ℝ)⁻¹) ^ (2 * H.dist v x)) ^ ((1 + b) / 2) := by
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hf0 : ∀ x z, 0 ≤ (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * greenFn H d x z ^ 2 := fun x z =>
    mul_nonneg (Real.rpow_nonneg (pow_nonneg hr0 _) _) (sq_nonneg _)
  calc ∑ z ∈ D, |MkSel H d D v k z| ^ (1 + b)
      ≤ ∑ z ∈ D, ∑ x ∈ B, (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * greenFn H d x z ^ 2 :=
        sum_le_sum fun z hz => o2_sel_point H hd hb D v k hz B hB
    _ ≤ ∑ z, ∑ x ∈ B, (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * greenFn H d x z ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
          sum_nonneg fun x _ => hf0 x z
    _ = ∑ x ∈ B, (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * ∑ z, greenFn H d x z ^ 2 := by
        rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ x ∈ B, (((d : ℝ)⁻¹) ^ H.dist v x) ^ (1 + b) * CG :=
        sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hCG x) (Real.rpow_nonneg (pow_nonneg hr0 _) _)
    _ = CG * ∑ x ∈ B, (((d : ℝ)⁻¹) ^ (2 * H.dist v x)) ^ ((1 + b) / 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_comm _ CG, pow_mul', o2_sel_rpow_sq (pow_nonneg hr0 _)]
    _ ≤ CG * (∑ x ∈ B, ((d : ℝ)⁻¹) ^ (2 * H.dist v x)) ^ ((1 + b) / 2) :=
        mul_le_mul_of_nonneg_left
          (o2_sel_sum_rpow_le B _ (fun x _ => pow_nonneg hr0 _) (by linarith)) hCG0

/-- **Dyadic sum** ("sum the geometric dyadic factors"): if every scale has
`Σ_{z∈D} |M^sel_k(z)|^{1+b} ≤ T`, then `K_sel ≤ (1 - (1/2)^{1/b})^{-1} T^{1/b}`. -/
theorem o2_sel_dyadic (d : ℕ) {b : ℝ} (hb : 0 < b) (D : Finset V) (v : V) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : ∀ k : ℕ, ∑ z ∈ D, |MkSel H d D v k z| ^ (1 + b) ≤ T) :
    KSel H d D b v ≤ (1 - ((2 : ℝ)⁻¹) ^ (1 / b))⁻¹ * T ^ (1 / b) := by
  set q := ((2 : ℝ)⁻¹) ^ (1 / b) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hb0 : b ≠ 0 := hb.ne'
  have hb1 : 1 + b ≠ 0 := by linarith
  have hexp : 1 / (1 + b) * (1 + 1 / b) = 1 / b := by field_simp; ring
  have hterm : ∀ j : ℕ, Nk D b (2 ^ j) (MkSel H d D v (2 ^ j)) ^ (1 + 1 / b) ≤
      q ^ j * T ^ (1 / b) := by
    intro j
    have hS0 : 0 ≤ ∑ z ∈ D, |MkSel H d D v (2 ^ j) z| ^ (1 + b) :=
      sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _
    have hk0 : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ)⁻¹ := by positivity
    unfold Nk
    rw [← Real.rpow_mul (mul_nonneg hk0 hS0), hexp]
    calc (((2 ^ j : ℕ) : ℝ)⁻¹ * ∑ z ∈ D, |MkSel H d D v (2 ^ j) z| ^ (1 + b)) ^ (1 / b)
        ≤ (((2 ^ j : ℕ) : ℝ)⁻¹ * T) ^ (1 / b) :=
          Real.rpow_le_rpow (mul_nonneg hk0 hS0) (mul_le_mul_of_nonneg_left (hT _) hk0)
            (by positivity)
      _ = q ^ j * T ^ (1 / b) := by
          rw [Real.mul_rpow hk0 hT0, hq, Real.rpow_pow_comm (by norm_num)]
          congr 2
          push_cast
          rw [inv_pow]
  have hg : ∑ j ∈ range (Fintype.card V + 1), q ^ j ≤ (1 - q)⁻¹ := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := Fintype.card V + 1) hq0 hq1
    rwa [← range_eq_Ico, pow_zero, one_div] at h
  unfold KSel
  calc ∑ j ∈ range (Fintype.card V + 1), Nk D b (2 ^ j) (MkSel H d D v (2 ^ j)) ^ (1 + 1 / b)
      ≤ ∑ j ∈ range (Fintype.card V + 1), q ^ j * T ^ (1 / b) :=
        sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ range (Fintype.card V + 1), q ^ j) * T ^ (1 / b) := by rw [sum_mul]
    _ ≤ (1 - q)⁻¹ * T ^ (1 / b) :=
        mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hT0 _)

end graph

/-- **(O2), selected routes** (observations.md §1): "At each reachable site select the route in
the chosen tree. The contribution of selected routes to the sum of `(1+b)`-powers of endpoint
masses is at most `C Σ_{z∈B_v} d^{-(1+b)dist_H(v,z)}`, by grouping according to the first visit and
counting subsequent steps. Raise to `2/b`, sum the geometric dyadic factors at the appropriate
powers, and use monotonicity of sequence norms to get the required contribution to (O2)."
May assume: none. Frozen statement `SCObsNodes.lean:165`, verbatim. -/
theorem o2_sel {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        KSel H d D b v ^ 2 ≤ C * L0 H d D v ^ (1 + 1 / b) := by
  -- constants, chosen before the graph (P16): `C_G` from (C1) and the dyadic factor `q`
  obtain ⟨C0, hC0⟩ := green_square_sum.{0} d hd
  set CG := max C0 0 with hCG
  have hCG0 : 0 ≤ CG := le_max_right _ _
  set q := ((2 : ℝ)⁻¹) ^ (1 / b) with hq
  refine ⟨((1 - q)⁻¹) ^ 2 * CG ^ (2 / b),
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hCG0 _), ?_⟩
  intro V _ _ H _ hdeg D v
  have hb0 : 0 < b := by linarith
  have hd1 : 1 ≤ d := by omega
  have hr0 : 0 ≤ (d : ℝ)⁻¹ := by positivity
  have hCGb : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ CG := fun x =>
    (hC0 V H hdeg x).trans (le_max_left _ _)
  classical
  set B := D.filter (fun x => IsFirstVis H D v x) with hBdef
  set L := ∑ x ∈ B, ((d : ℝ)⁻¹) ^ (2 * H.dist v x) with hL
  have hL0 : 0 ≤ L := sum_nonneg fun x _ => pow_nonneg hr0 _
  have hB : ∀ x, IsFirstVis H D v x → x ∈ B := fun x hx => by
    have hxD : x ∈ D := by unfold IsFirstVis at hx; exact hx.1
    exact mem_filter.2 ⟨hxD, hx⟩
  -- `L ≤ L^0_v`: equality if `v ∉ D`; if `v ∈ D` the only first visit is `v`
  have hLL0 : L ≤ L0 H d D v := by
    unfold L0
    split_ifs with hv
    · have hsub : B ⊆ {v} := by
        intro x hx
        have hfv := (mem_filter.1 hx).2
        unfold IsFirstVis at hfv
        obtain ⟨-, l, hl, -, hall⟩ := hfv
        have hvl : v ∈ l := List.mem_of_mem_head? (mem_pl.1 hl).1
        rw [mem_singleton]
        exact (hall v hvl hv).symm
      calc L ≤ ∑ x ∈ ({v} : Finset V), ((d : ℝ)⁻¹) ^ (2 * H.dist v x) :=
            sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => pow_nonneg hr0 _
        _ = 1 := by simp
    · exact le_rfl
  set T := CG * L ^ ((1 + b) / 2) with hT
  have hT0 : 0 ≤ T := mul_nonneg hCG0 (Real.rpow_nonneg hL0 _)
  have hS : ∀ k : ℕ, ∑ z ∈ D, |MkSel H d D v k z| ^ (1 + b) ≤ T := fun k =>
    o2_sel_sum H hd1 (by linarith) hCGb hCG0 D v k B hB
  have hK := o2_sel_dyadic H d hb0 D v hT0 hS
  have hK0 := KSel_nonneg H d D b v
  have e1 : (1 / b * ((2 : ℕ) : ℝ)) = 2 / b := by push_cast; ring
  have e2 : (1 + b) / 2 * (2 / b) = 1 + 1 / b := by field_simp; ring
  calc KSel H d D b v ^ 2 ≤ ((1 - q)⁻¹ * T ^ (1 / b)) ^ 2 := pow_le_pow_left₀ hK0 hK 2
    _ = ((1 - q)⁻¹) ^ 2 * CG ^ (2 / b) * L ^ (1 + 1 / b) := by
        rw [mul_pow, ← Real.rpow_natCast (T ^ (1 / b)), ← Real.rpow_mul hT0, e1, hT,
          Real.mul_rpow hCG0 (Real.rpow_nonneg hL0 _), ← Real.rpow_mul hL0, e2]
        ring
    _ ≤ ((1 - q)⁻¹) ^ 2 * CG ^ (2 / b) * L0 H d D v ^ (1 + 1 / b) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL0 hLL0 (by positivity))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hCG0 _))

/-- The frozen node `o2_sel` under the name requested by the prover task (same type). -/
theorem o2_sel_proof {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        KSel H d D b v ^ 2 ≤ C * L0 H d D v ^ (1 + 1 / b) :=
  o2_sel hd hb

end CritFPTAS.SCObs.N
