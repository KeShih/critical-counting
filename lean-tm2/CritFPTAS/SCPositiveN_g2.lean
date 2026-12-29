import CritFPTAS.SCPositiveBasic
import CritFPTAS.WalksCycleA
import CritFPTAS.sngenN_nbJoin_decomp
import CritFPTAS.InterWalk

/-!
# [F2] `g2`: the simple-path kernel is dominated by the walk kernel (positive.md (F2))

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table row `[F2] g2`,
statement `SCPositiveStmts.lean:330 PosG2Stmt`, may_assume `PosUStmt`).

Source (`proof/positive.md` §1, (F2) paragraph, verbatim):

> "Write `G^τ` for the simple-path kernel with weight `d^{-l}∏_{x∈π}e^{-τ_x}` and `W^τ` for the
> same kernel with additional weights `∏_{x∈π}a_x`. Thus `W^τ ≤ U^τ` entrywise. For `f≥0`,
> `f^⊤G^τf ≤ C f^⊤U^τf`. (F2) In fact at the first omitted factor `a_x`, use `1−a_x=e(x)a_x` and
> allow separate simple paths before and after the join. The extra copy of the discount at `x`
> costs at most `exp(1)`. This gives `G^τ ≤ W^τ + C W^τ e G^τ`, using diagonal notation.
> Substitute its transpose on the right once and suppress the superscript. The two correction
> terms `W e W, W e G e W` together cost at most `C‖√e U f‖²` in the quadratic form, since
> `√e G √e` has bounded norm by the Schur test and `Ge ≤ C1` even at zero discount. Now use (F1)."

## Proof (all steps proved here; the only hypothesis is the frozen `PosUStmt d`)

* **Path lists.** `g2_sum_path_eq_pl`: sums over `G.Path x y` of any function of the support are
  sums over the vertex lists `Walks.pl G x y` (the bijection of `Walks.sum_path_eq_sum_live`,
  generalized from length weights to list weights). `g2K h x y = Σ_{l∈pl x y} d·Π_{z∈l} h z`;
  with `h = g2p = d⁻¹e^{−τ}` it is `G^τ` (`g2_greenTau_eq`), with `h = g2q = d⁻¹ a e^{−τ}` it is
  `W^τ`. Both are symmetric by reversal (`g2K_symm`).
* **`W^τ ≤ U^τ`** (`g2_W_le_U`): a path list of `k+1` vertices is a nonbacktracking walk of `k`
  steps (`IntersectionBound.isNBW_of_spath`, `SCGen.N.nbJoin_decomp_mem_nbw`), and its `W`-weight
  is its `U`-weight `wtW s` times `√(a_x)e^{−τ_x/2}·√(a_y)e^{−τ_y/2} ≤ 1` (`g2_q_le_wtW`).
* **First omitted factor** (`g2_telescope`, `g2_decomp`): the telescoping identity
  `Πp = Πq + Σ_j Π_{i≤j}q · r(l_j) · Π_{i≥j}p` under `q r p = p − q`, at `p = d⁻¹e^{−τ}`,
  `q = d⁻¹ a e^{−τ}`, `r = d e e^{τ}` (`1 − a = e a`, `SCPos0.one_sub_posA`); `e^{τ} ≤ e^1`; the
  split `l ↦ (l_j, take (j+1) l, drop j l)` is injective into pairs of path lists (separate simple
  paths before and after the join): `G^τ ≤ W + e^1·W e G^τ` entrywise.
* **Algebra** (`g2_core`): with the transpose `G^τ ≤ W + e^1·G^τ e W`, `g = Wf ≤ U^τf`,
  `f^⊤G^τf ≤ f^⊤Wf + e^1 Σ e g² + e² Σ g e G^τ e g`, and the Schur step
  `Σ g e G^τ e g ≤ Σ g e G e g ≤ C_e Σ e g²` (AM–GM, `G^τ ≤ G = greenFn`, `greenFn` symmetric,
  `Ge ≤ C_e` from `SCPos0.pos0_bundle`).
* **(F1)** (`h_U`): `Σ e (U^τf)² ≤ posQ(U^τf) ≤ C_U (U^τf)^⊤M(U^τf) = C_U f^⊤U^τf` (`e ≤ e'`,
  `M U = 1`). Constant `C = 1 + (e + e²C_e)C_U`, chosen before the graph.

## Reused (exact names)

`Walks.pl`, `Walks.mem_pl`, `Walks.pl_reverse`, `Walks.greenFn`, `Walks.greenFn_symm`,
`Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp`, `Walks.sum_le_of_inj`
(WalksCycleA / WalksDefs); the bijection pattern of `Walks.sum_path_eq_sum_live` (WalksModel);
`IntersectionBound.isNBW_of_spath` (InterWalk); `SCGen.N.nbJoin_decomp_mem_nbw`
(sngenN_nbJoin_decomp); `SCGen.wtW`, `SCGen.wtW_nonneg`; `SCPos0.pos0_bundle`, `SCPos0.posA_pos`,
`SCPos0.posA_le_one`, `SCPos0.one_sub_posA`, `SCPos0.posE_nonneg`; `SCPositive.posS_nonneg`,
`posUl_nonneg`, `energyP0_nonneg`, `degDefect_nonneg` (SCPositiveBasic); Mathlib
`Finset.sum_bij`, `Finset.sum_nbij'`, `Finset.sum_fiberwise_of_maps_to`, `Summable.sum_le_tsum`,
`Matrix.mulVec_mulVec`, `Matrix.one_mulVec`, `List.IsChain.take`, `List.IsChain.drop`,
`List.prod_nonneg`, `List.prod_reverse`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCPositive

open Finset Walks

section g2paths

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sums over simple paths are sums over their vertex lists (the bijection of
`Walks.sum_path_eq_sum_live`, for an arbitrary function of the support). -/
lemma g2_sum_path_eq_pl (F : List V → ℝ) (x y : V) :
    ∑ p : G.Path x y, F p.1.support = ∑ l ∈ pl G x y, F l := by
  refine Finset.sum_bij (fun p _ => p.1.support) ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_pl]
    refine ⟨?_, ?_, p.2.support_nodup, p.1.isChain_adj_support⟩
    · rw [List.head?_eq_some_head p.1.support_ne_nil, SimpleGraph.Walk.head_support]
    · rw [List.getLast?_eq_some_getLast p.1.support_ne_nil, SimpleGraph.Walk.getLast_support]
  · intro p _ q _ h
    exact Subtype.ext (SimpleGraph.Walk.support_injective h)
  · intro l hl
    rw [mem_pl] at hl
    obtain ⟨hhead, hlast, hnd, hch⟩ := hl
    have hne : l ≠ [] := by rintro rfl; simp at hhead
    have h1 : l.head hne = x := by
      rw [List.head?_eq_some_head hne] at hhead; simpa using hhead
    have h2 : l.getLast hne = y := by
      rw [List.getLast?_eq_some_getLast hne] at hlast; simpa using hlast
    let w : G.Walk x y := (SimpleGraph.Walk.ofSupport l hne hch).copy h1 h2
    have hw : w.support = l := by
      simp [w, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    exact ⟨⟨w, SimpleGraph.Walk.isPath_def _ |>.2 (hw ▸ hnd)⟩, Finset.mem_univ _, hw⟩
  · intro p _; rfl

lemma g2_ne_nil {x y : V} {l : List V} (hl : l ∈ pl G x y) : ∃ x' t, l = x' :: t := by
  rw [mem_pl] at hl
  cases l with
  | nil => simp at hl
  | cons x' t => exact ⟨x', t, rfl⟩

/-- `take (j+1)` of a path list is a path list ending at its `j`-th vertex. -/
lemma g2_take_mem {x y : V} {l : List V} (hl : l ∈ pl G x y) {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) ∈ pl G x (l.getD j x) := by
  rw [mem_pl] at hl ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨?_, ?_, h3.sublist (List.take_sublist _ _), h4.take _⟩
  · rw [List.head?_take]; simpa using h1
  · rw [List.getLast?_take]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- `drop j` of a path list is a path list starting at its `j`-th vertex. -/
lemma g2_drop_mem {x y : V} {l : List V} (hl : l ∈ pl G x y) {j : ℕ} (hj : j < l.length) :
    l.drop j ∈ pl G (l.getD j x) y := by
  rw [mem_pl] at hl ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨?_, ?_, h3.sublist (List.drop_sublist _ _), h4.drop _⟩
  · rw [List.head?_drop]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rw [List.getLast?_drop, if_neg (by omega)]; exact h2

omit [Fintype V] [DecidableEq V] in
/-- The split `l ↦ (take (j+1) l, drop j l)` is injective. -/
lemma g2_split_inj {l l' : List V} {j j' : ℕ} (hj : j < l.length) (hj' : j' < l'.length)
    (h1 : l.take (j + 1) = l'.take (j' + 1)) (h2 : l.drop j = l'.drop j') : l = l' ∧ j = j' := by
  have hjj : j = j' := by
    have := congrArg List.length h1
    rw [List.length_take, List.length_take, Nat.min_eq_left (by omega),
      Nat.min_eq_left (by omega)] at this
    omega
  subst hjj
  refine ⟨?_, rfl⟩
  have ht : l.take j = l'.take j := by
    have := congrArg (List.take j) h1
    simpa [List.take_take] using this
  rw [← List.take_append_drop j l, ← List.take_append_drop j l', h2, ht]

end g2paths

/-! ### The telescoping identity at the first omitted factor -/

/-- `Πp = Πq + Σ_j (Π_{i≤j} q)·r(l_j)·(Π_{i≥j} p)` whenever `q r p = p − q` pointwise. -/
lemma g2_telescope {α : Type*} (p q r : α → ℝ) (hpqr : ∀ z, q z * r z * p z = p z - q z)
    (z0 : α) : ∀ l : List α, (l.map p).prod = (l.map q).prod +
      ∑ j ∈ range l.length, ((l.take (j + 1)).map q).prod * r (l.getD j z0) *
        ((l.drop j).map p).prod
  | [] => by simp
  | x :: t => by
      have ih := g2_telescope p q r hpqr z0 t
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.take_succ_cons, List.drop_succ_cons, List.getD_cons_succ,
        List.getD_cons_zero, List.take_zero, List.drop_zero, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      have hs : ∑ j ∈ range t.length, q x * ((t.take (j + 1)).map q).prod * r (t.getD j z0) *
            ((t.drop j).map p).prod =
          q x * ∑ j ∈ range t.length, ((t.take (j + 1)).map q).prod * r (t.getD j z0) *
            ((t.drop j).map p).prod := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]
      linear_combination (q x) * ih - ((t.map p).prod) * hpqr x

section g2kernels

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The path-list kernel `Σ_{l∈pl x y} d·Π_{z∈l} h z` (the length discount `d^{-l}` absorbed into
the vertex factors). -/
def g2K (h : V → ℝ) (x y : V) : ℝ := ∑ l ∈ pl G x y, (d : ℝ) * (l.map h).prod

/-- Vertex factor of `G^τ`: `d⁻¹e^{−τ_z}`. -/
def g2p (τ : V → ℝ) (z : V) : ℝ := (d : ℝ)⁻¹ * Real.exp (-τ z)

/-- Vertex factor of `W^τ`: `d⁻¹a_z e^{−τ_z}`. -/
def g2q (τ : V → ℝ) (z : V) : ℝ := (d : ℝ)⁻¹ * (SCPos0.posA G d z * Real.exp (-τ z))

lemma g2p_nonneg (τ : V → ℝ) (z : V) : 0 ≤ g2p d τ z := by
  unfold g2p; positivity

lemma g2q_nonneg (τ : V → ℝ) (z : V) : 0 ≤ g2q G d τ z := by
  unfold g2q; have := SCPos0.posA_pos G d z; positivity

lemma g2K_nonneg {h : V → ℝ} (hh : ∀ z, 0 ≤ h z) (x y : V) : 0 ≤ g2K G d h x y :=
  Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _)
    (List.prod_nonneg fun a ha => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha; exact hh z)

/-- Reversal symmetry of the path-list kernel. -/
lemma g2K_symm (h : V → ℝ) (x y : V) : g2K G d h x y = g2K G d h y x := by
  unfold g2K
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro l hl; exact pl_reverse hl
  · intro l hl; exact pl_reverse hl
  · intro l _; simp
  · intro l _; simp
  · intro l _; simp [List.map_reverse, List.prod_reverse]

/-- The `G^τ` weight of a path list in product form. -/
lemma g2_pow_exp_eq (hd0 : (d : ℝ) ≠ 0) (τ : V → ℝ) : ∀ (x : V) (t : List V),
    ((d : ℝ)⁻¹) ^ t.length * Real.exp (-((x :: t).map τ).sum) =
      (d : ℝ) * ((x :: t).map (g2p d τ)).prod
  | x, [] => by
      simp only [List.length_nil, pow_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, one_mul, List.prod_cons, List.prod_nil, mul_one, g2p]
      field_simp
  | x, y :: t => by
      have ih := g2_pow_exp_eq hd0 τ y t
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons] at ih ⊢
      rw [pow_succ, neg_add, Real.exp_add]
      calc ((d : ℝ)⁻¹) ^ t.length * (d : ℝ)⁻¹ *
            (Real.exp (-τ x) * Real.exp (-(τ y + (List.map τ t).sum)))
          = (d : ℝ)⁻¹ * Real.exp (-τ x) *
              (((d : ℝ)⁻¹) ^ t.length * Real.exp (-(τ y + (List.map τ t).sum))) := by ring
        _ = _ := by rw [ih]; unfold g2p; ring

/-- `G^τ` is the path-list kernel with vertex factors `d⁻¹e^{−τ}`. -/
lemma g2_greenTau_eq (hd0 : (d : ℝ) ≠ 0) (τ : V → ℝ) (x y : V) :
    greenTau G d τ x y = g2K G d (g2p d τ) x y := by
  unfold greenTau g2K
  have hF : ∀ p : G.Path x y, ((d : ℝ)⁻¹) ^ p.1.length * Real.exp (-(p.1.support.map τ).sum) =
      (fun l : List V => ((d : ℝ)⁻¹) ^ (l.length - 1) * Real.exp (-(l.map τ).sum)) p.1.support := by
    intro p; simp [SimpleGraph.Walk.length_support]
  rw [Finset.sum_congr rfl fun p _ => hF p,
    g2_sum_path_eq_pl G (fun l : List V => ((d : ℝ)⁻¹) ^ (l.length - 1) *
      Real.exp (-(l.map τ).sum)) x y]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain ⟨x', t, rfl⟩ := g2_ne_nil G hl
  simpa using g2_pow_exp_eq d hd0 τ x' t

/-- `G^τ ≤ G` (the discount `e^{−Σ_π τ} ≤ 1`). -/
lemma g2_greenTau_le {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) (x y : V) :
    greenTau G d τ x y ≤ greenFn G d x y := by
  unfold greenTau greenFn
  refine Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ (p.1.support.map τ).sum :=
    List.sum_nonneg fun a ha => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha; exact hτ z
  have h1 : Real.exp (-(p.1.support.map τ).sum) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc ((d : ℝ)⁻¹) ^ p.1.length * Real.exp (-(p.1.support.map τ).sum)
      ≤ ((d : ℝ)⁻¹) ^ p.1.length * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

/-- The `W^τ` weight of a path list is at most its `U^τ` weight times `√a_x e^{−τ_x/2}`. -/
lemma g2_q_le_wtW (hd0 : (d : ℝ) ≠ 0) {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) : ∀ (x : V) (t : List V),
    (d : ℝ) * ((x :: t).map (g2q G d τ)).prod ≤
      SCGen.wtW (posS G d τ) (x :: t) * (Real.sqrt (SCPos0.posA G d x) * Real.exp (-τ x / 2))
  | x, [] => by
      have ha := SCPos0.posA_pos G d x
      have ha1 := SCPos0.posA_le_one G d x
      have hs0 : 0 ≤ Real.sqrt (SCPos0.posA G d x) := Real.sqrt_nonneg _
      have hs1 : Real.sqrt (SCPos0.posA G d x) ≤ 1 := Real.sqrt_le_one.mpr ha1
      have he0 : 0 ≤ Real.exp (-τ x / 2) := (Real.exp_pos _).le
      have he1 : Real.exp (-τ x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ x])
      have hφ1 : Real.sqrt (SCPos0.posA G d x) * Real.exp (-τ x / 2) ≤ 1 :=
        mul_le_one₀ hs1 he0 he1
      have hφ0 : 0 ≤ Real.sqrt (SCPos0.posA G d x) * Real.exp (-τ x / 2) := mul_nonneg hs0 he0
      have hsq : (Real.sqrt (SCPos0.posA G d x) * Real.exp (-τ x / 2)) ^ 2 =
          SCPos0.posA G d x * Real.exp (-τ x) := by
        rw [mul_pow, Real.sq_sqrt ha.le, sq, ← Real.exp_add]; ring_nf
      have hL : (d : ℝ) * (([x] : List V).map (g2q G d τ)).prod =
          SCPos0.posA G d x * Real.exp (-τ x) := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, g2q]
        field_simp
      rw [hL, ← hsq]
      simp only [SCGen.wtW, one_mul]
      nlinarith
  | x, y :: t => by
      have ih := g2_q_le_wtW hd0 hτ y t
      have hax := SCPos0.posA_pos G d x
      have hay := SCPos0.posA_pos G d y
      have hq0 : 0 ≤ g2q G d τ x := g2q_nonneg G d τ x
      have hsq : Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x) =
          SCPos0.posA G d x := Real.mul_self_sqrt hax.le
      have hexp : Real.exp (-τ x) * Real.exp (-τ y / 2) =
          Real.exp (-(τ x + τ y) / 2) * Real.exp (-τ x / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have key : g2q G d τ x * (Real.sqrt (SCPos0.posA G d y) * Real.exp (-τ y / 2)) =
          posS G d τ x y * (Real.sqrt (SCPos0.posA G d x) * Real.exp (-τ x / 2)) := by
        calc g2q G d τ x * (Real.sqrt (SCPos0.posA G d y) * Real.exp (-τ y / 2))
            = (d : ℝ)⁻¹ * SCPos0.posA G d x * Real.sqrt (SCPos0.posA G d y) *
                (Real.exp (-τ x) * Real.exp (-τ y / 2)) := by unfold g2q; ring
          _ = (d : ℝ)⁻¹ * (Real.sqrt (SCPos0.posA G d x) * Real.sqrt (SCPos0.posA G d x)) *
                Real.sqrt (SCPos0.posA G d y) *
                (Real.exp (-(τ x + τ y) / 2) * Real.exp (-τ x / 2)) := by rw [hsq, hexp]
          _ = _ := by
              unfold posS SCPos0.posR
              rw [Real.sqrt_mul hax.le]; ring
      have hw0 := SCGen.wtW_nonneg _ (posS_nonneg G d τ) (y :: t)
      calc (d : ℝ) * ((x :: y :: t).map (g2q G d τ)).prod
          = g2q G d τ x * ((d : ℝ) * ((y :: t).map (g2q G d τ)).prod) := by
            simp only [List.map_cons, List.prod_cons]; ring
        _ ≤ g2q G d τ x * (SCGen.wtW (posS G d τ) (y :: t) *
              (Real.sqrt (SCPos0.posA G d y) * Real.exp (-τ y / 2))) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = SCGen.wtW (posS G d τ) (y :: t) *
              (g2q G d τ x * (Real.sqrt (SCPos0.posA G d y) * Real.exp (-τ y / 2))) := by ring
        _ = SCGen.wtW (posS G d τ) (x :: y :: t) *
              (Real.sqrt (SCPos0.posA G d x) * Real.exp (-τ x / 2)) := by
            rw [key]; simp only [SCGen.wtW]; ring

/-- **`W^τ ≤ U^τ` entrywise** ("Thus `W^τ ≤ U^τ` entrywise"). -/
lemma g2_W_le_U (hd0 : (d : ℝ) ≠ 0) {τ : V → ℝ} (hτ : ∀ x, 0 ≤ τ x) {x y : V}
    (hs : Summable (fun l : ℕ => posUl G d τ l x y)) :
    g2K G d (g2q G d τ) x y ≤ posU G d τ x y := by
  calc g2K G d (g2q G d τ) x y ≤ ∑ l ∈ pl G x y, SCGen.wtW (posS G d τ) l := by
        unfold g2K
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨x', t, rfl⟩ := g2_ne_nil G hl
        have h1 := g2_q_le_wtW G d hd0 hτ x' t
        have hs1 : Real.sqrt (SCPos0.posA G d x') ≤ 1 :=
          Real.sqrt_le_one.mpr (SCPos0.posA_le_one G d x')
        have he0 : 0 ≤ Real.exp (-τ x' / 2) := (Real.exp_pos _).le
        have he1 : Real.exp (-τ x' / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ x'])
        have hφ1 : Real.sqrt (SCPos0.posA G d x') * Real.exp (-τ x' / 2) ≤ 1 :=
          mul_le_one₀ hs1 he0 he1
        have hw0 := SCGen.wtW_nonneg _ (posS_nonneg G d τ) (x' :: t)
        calc _ ≤ _ := h1
          _ ≤ SCGen.wtW (posS G d τ) (x' :: t) * 1 := mul_le_mul_of_nonneg_left hφ1 hw0
          _ = _ := mul_one _
    _ = ∑ k ∈ range (Fintype.card V), ∑ l ∈ (pl G x y).filter (fun l => l.length - 1 = k),
          SCGen.wtW (posS G d τ) l := by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun l : List V => l.length - 1)
          (fun l hl => ?_) _).symm
        rw [Finset.mem_range]
        have hl' := (mem_pl.1 hl)
        have hle := hl'.2.2.1.length_le_card
        obtain ⟨x', t, rfl⟩ := g2_ne_nil G hl
        simp only [List.length_cons] at hle ⊢
        omega
    _ ≤ ∑ k ∈ range (Fintype.card V), posUl G d τ k x y := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold posUl
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun w _ _ => SCGen.wtW_nonneg _ (posS_nonneg G d τ) w)
        intro l hl
        rw [Finset.mem_filter] at hl ⊢
        obtain ⟨hl, hk⟩ := hl
        have hl' := mem_pl.1 hl
        obtain ⟨x', t, rfl⟩ := g2_ne_nil G hl
        refine ⟨?_, hl'.1, hl'.2.1⟩
        rw [SCGen.N.nbJoin_decomp_mem_nbw]
        refine ⟨by simp only [List.length_cons] at hk ⊢; omega, ?_⟩
        exact IntersectionBound.isNBW_of_spath (G := G) ⟨by simp, hl'.2.2.1, hl'.2.2.2⟩
    _ ≤ posU G d τ x y := hs.sum_le_tsum _ (fun k _ => posUl_nonneg G d τ k x y)

/-- **First omitted factor** (positive.md (F2) paragraph): `G^τ ≤ W^τ + e^1·W^τ e G^τ`
entrywise ("at the first omitted factor `a_x`, use `1−a_x=e(x)a_x` and allow separate simple paths
before and after the join. The extra copy of the discount at `x` costs at most `exp(1)`"). -/
lemma g2_decomp (hd0 : (d : ℝ) ≠ 0) {τ : V → ℝ} (hτ1 : ∀ x, τ x ≤ 1) (x y : V) :
    g2K G d (g2p d τ) x y ≤ g2K G d (g2q G d τ) x y +
      Real.exp 1 * ∑ z, g2K G d (g2q G d τ) x z * SCPos0.posE G d z * g2K G d (g2p d τ) z y := by
  set p := g2p d τ with hp
  set q := g2q G d τ with hq
  set e := SCPos0.posE G d with he
  set r : V → ℝ := fun z => (d : ℝ) * e z * Real.exp (τ z) with hr
  have he0 : ∀ z, 0 ≤ e z := fun z => SCPos0.posE_nonneg G d z
  have hpqr : ∀ z, q z * r z * p z = p z - q z := by
    intro z
    have h1 : Real.exp (τ z) * Real.exp (-τ z) = 1 := by rw [← Real.exp_add]; simp
    have h2 := SCPos0.one_sub_posA G d z
    have h3 : (d : ℝ)⁻¹ * (d : ℝ) = 1 := inv_mul_cancel₀ hd0
    simp only [hp, hq, hr, he, g2p, g2q]
    linear_combination
      ((Real.exp (τ z) * Real.exp (-τ z)) * ((d : ℝ)⁻¹ * SCPos0.posA G d z *
          SCPos0.posE G d z * Real.exp (-τ z))) * h3 +
        ((d : ℝ)⁻¹ * SCPos0.posA G d z * SCPos0.posE G d z * Real.exp (-τ z)) * h1 -
        ((d : ℝ)⁻¹ * Real.exp (-τ z)) * h2
  -- the summand of the correction, before and after `e^{τ} ≤ e^1`
  set F : List V × ℕ → ℝ := fun lj =>
    ((d : ℝ) * ((lj.1.take (lj.2 + 1)).map q).prod) * (Real.exp 1 * e (lj.1.getD lj.2 x)) *
      ((d : ℝ) * ((lj.1.drop lj.2).map p).prod) with hF
  set g : V × (List V × List V) → ℝ := fun w =>
    ((d : ℝ) * (w.2.1.map q).prod) * (Real.exp 1 * e w.1) * ((d : ℝ) * (w.2.2.map p).prod)
    with hg
  have hq0 : ∀ z, 0 ≤ q z := fun z => g2q_nonneg G d τ z
  have hp0 : ∀ z, 0 ≤ p z := fun z => g2p_nonneg d τ z
  have hprod0 : ∀ (h : V → ℝ), (∀ z, 0 ≤ h z) → ∀ l : List V, 0 ≤ (l.map h).prod :=
    fun h hh l => List.prod_nonneg fun a ha => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha; exact hh z
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  -- step 1: telescoping on every path list
  have hstep1 : ∀ l ∈ pl G x y, (d : ℝ) * (l.map p).prod ≤ (d : ℝ) * (l.map q).prod +
      ∑ j ∈ range l.length, F (l, j) := by
    intro l _
    rw [g2_telescope p q r hpqr x l, mul_add, Finset.mul_sum]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun j _ => ?_)
    have hτj := hτ1 (l.getD j x)
    have hE : Real.exp (τ (l.getD j x)) ≤ Real.exp 1 := Real.exp_le_exp.2 hτj
    have hA := hprod0 q hq0 (l.take (j + 1))
    have hB := hprod0 p hp0 (l.drop j)
    have hej := he0 (l.getD j x)
    simp only [hF, hr]
    have : (d : ℝ) * (((l.take (j + 1)).map q).prod * ((d : ℝ) * e (l.getD j x) *
        Real.exp (τ (l.getD j x))) * ((l.drop j).map p).prod) =
        ((d : ℝ) * ((l.take (j + 1)).map q).prod) * (Real.exp (τ (l.getD j x)) *
          e (l.getD j x)) * ((d : ℝ) * ((l.drop j).map p).prod) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hE hej) (mul_nonneg hdpos hA)) (mul_nonneg hdpos hB)
  -- step 2: the split is injective into pairs of path lists through a common vertex
  have hstep2 : ∑ l ∈ pl G x y, ∑ j ∈ range l.length, F (l, j) ≤
      ∑ w ∈ dp (univ : Finset V) (fun z => pl G x z ×ˢ pl G z y), g w := by
    rw [← sum_dp (pl G x y) (fun l => range l.length) F]
    refine sum_le_of_inj (fun lj => (lj.1.getD lj.2 x, (lj.1.take (lj.2 + 1), lj.1.drop lj.2)))
      ?_ ?_ ?_ ?_
    · intro w _
      exact mul_nonneg (mul_nonneg (mul_nonneg hdpos (hprod0 q hq0 _))
        (mul_nonneg (Real.exp_pos 1).le (he0 _))) (mul_nonneg hdpos (hprod0 p hp0 _))
    · intro lj hlj
      rw [mem_dp] at hlj
      obtain ⟨hl, hj⟩ := hlj
      rw [Finset.mem_range] at hj
      rw [mem_dp, Finset.mem_product]
      exact ⟨Finset.mem_univ _, g2_take_mem G hl hj, g2_drop_mem G hl hj⟩
    · intro lj hlj lj' hlj' h
      rw [mem_dp, Finset.mem_range] at hlj hlj'
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := g2_split_inj hlj.2 hlj'.2 h1 h2
      exact Prod.ext h3 h4
    · intro lj _; exact le_rfl
  -- step 3: factor the pair sum
  have hstep3 : ∑ w ∈ dp (univ : Finset V) (fun z => pl G x z ×ˢ pl G z y), g w =
      Real.exp 1 * ∑ z, g2K G d q x z * e z * g2K G d p z y := by
    rw [sum_dp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product]
    unfold g2K
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hg]; ring
  calc g2K G d p x y = ∑ l ∈ pl G x y, (d : ℝ) * (l.map p).prod := rfl
    _ ≤ ∑ l ∈ pl G x y, ((d : ℝ) * (l.map q).prod + ∑ j ∈ range l.length, F (l, j)) :=
        Finset.sum_le_sum hstep1
    _ = g2K G d q x y + ∑ l ∈ pl G x y, ∑ j ∈ range l.length, F (l, j) := by
        rw [Finset.sum_add_distrib]; rfl
    _ ≤ g2K G d q x y + Real.exp 1 * ∑ z, g2K G d q x z * e z * g2K G d p z y := by
        rw [← hstep3]; exact add_le_add (le_refl _) hstep2

end g2kernels

/-! ### The algebraic core -/

/-- **Algebraic core of (F2).** From `G^τ ≤ W + κ W e G^τ` (entrywise), the symmetries, `W ≤ U`,
`G^τ ≤ G₀` and `G₀ e ≤ C_e`: for `f ≥ 0`,
`f^⊤G^τf ≤ f^⊤Uf + (κ + κ²C_e) Σ_z e_z (Uf)_z²`. -/
lemma g2_core {V : Type*} [Fintype V] (Gt W U G0 : V → V → ℝ) (e f : V → ℝ) (κ Ce : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x, 0 ≤ e x) (hκ : 0 ≤ κ) (hCe : 0 ≤ Ce)
    (hW0 : ∀ x y, 0 ≤ W x y) (hGt0 : ∀ x y, 0 ≤ Gt x y)
    (hWsym : ∀ x y, W x y = W y x) (hGsym : ∀ x y, Gt x y = Gt y x)
    (hG0sym : ∀ x y, G0 x y = G0 y x) (hGtG0 : ∀ x y, Gt x y ≤ G0 x y)
    (hG0e : ∀ x, ∑ y, G0 x y * e y ≤ Ce)
    (hWU : ∀ x y, W x y ≤ U x y)
    (hdec : ∀ x y, Gt x y ≤ W x y + κ * ∑ z, W x z * e z * Gt z y) :
    ∑ x, ∑ y, f x * Gt x y * f y ≤
      ∑ x, ∑ y, f x * U x y * f y + (κ + κ ^ 2 * Ce) * ∑ z, e z * (∑ y, U z y * f y) ^ 2 := by
  set g : V → ℝ := fun z => ∑ y, W z y * f y with hg
  set u : V → ℝ := fun z => ∑ y, U z y * f y with hu
  set h : V → ℝ := fun z => ∑ y, Gt z y * f y with hh
  have hg0 : ∀ z, 0 ≤ g z := fun z => Finset.sum_nonneg fun y _ => mul_nonneg (hW0 z y) (hf y)
  have hgu : ∀ z, g z ≤ u z := fun z =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hWU z y) (hf y)
  have hG00 : ∀ x y, 0 ≤ G0 x y := fun x y => (hGt0 x y).trans (hGtG0 x y)
  -- transposed decomposition
  have hdec' : ∀ z y, Gt z y ≤ W z y + κ * ∑ w, Gt z w * e w * W w y := by
    intro z y
    have := hdec y z
    rw [hGsym z y, hWsym z y]
    have hs : ∑ w, W y w * e w * Gt w z = ∑ w, Gt z w * e w * W w y :=
      Finset.sum_congr rfl fun w _ => by rw [hWsym y w, hGsym w z]; ring
    rw [hs] at this; exact this
  -- (G^τ f)_x ≤ g_x + κ Σ_z W_xz e_z (G^τ f)_z
  have hstep2 : ∀ x, h x ≤ g x + κ * ∑ z, W x z * e z * h z := by
    intro x
    calc h x = ∑ y, Gt x y * f y := rfl
      _ ≤ ∑ y, (W x y + κ * ∑ z, W x z * e z * Gt z y) * f y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdec x y) (hf y)
      _ = g x + κ * ∑ z, W x z * e z * h z := by
          simp only [hg, hh, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
  -- (G^τ f)_z ≤ g_z + κ Σ_w G^τ_zw e_w g_w
  have hstep3 : ∀ z, h z ≤ g z + κ * ∑ w, Gt z w * e w * g w := by
    intro z
    calc h z = ∑ y, Gt z y * f y := rfl
      _ ≤ ∑ y, (W z y + κ * ∑ w, Gt z w * e w * W w y) * f y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdec' z y) (hf y)
      _ = g z + κ * ∑ w, Gt z w * e w * g w := by
          simp only [hg, add_mul, Finset.sum_add_distrib]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring
  -- Schur step
  have hschur : ∑ z, ∑ w, g z * e z * Gt z w * e w * g w ≤ Ce * ∑ z, e z * g z ^ 2 := by
    have hpt : ∀ z w, 2 * (g z * e z * Gt z w * e w * g w) ≤
        g z ^ 2 * e z * (G0 z w * e w) + g w ^ 2 * e w * (G0 w z * e z) := by
      intro z w
      have hK : 0 ≤ e z * G0 z w * e w := mul_nonneg (mul_nonneg (he z) (hG00 z w)) (he w)
      have hc : 0 ≤ g z * e z * (e w * g w) :=
        mul_nonneg (mul_nonneg (hg0 z) (he z)) (mul_nonneg (he w) (hg0 w))
      have h1 : g z * e z * Gt z w * e w * g w ≤ g z * e z * G0 z w * e w * g w := by
        calc g z * e z * Gt z w * e w * g w = (g z * e z * (e w * g w)) * Gt z w := by ring
          _ ≤ (g z * e z * (e w * g w)) * G0 z w := mul_le_mul_of_nonneg_left (hGtG0 z w) hc
          _ = _ := by ring
      have h2 : 2 * (g z * g w) ≤ g z ^ 2 + g w ^ 2 := by nlinarith [sq_nonneg (g z - g w)]
      have h3 := mul_le_mul_of_nonneg_right h2 hK
      rw [hG0sym w z]
      calc 2 * (g z * e z * Gt z w * e w * g w) ≤ 2 * (g z * e z * G0 z w * e w * g w) := by
            linarith
        _ = 2 * (g z * g w) * (e z * G0 z w * e w) := by ring
        _ ≤ (g z ^ 2 + g w ^ 2) * (e z * G0 z w * e w) := h3
        _ = _ := by ring
    have hA : ∑ z, ∑ w, g z ^ 2 * e z * (G0 z w * e w) ≤ Ce * ∑ z, e z * g z ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum]
      calc g z ^ 2 * e z * ∑ w, G0 z w * e w ≤ g z ^ 2 * e z * Ce :=
            mul_le_mul_of_nonneg_left (hG0e z) (mul_nonneg (sq_nonneg _) (he z))
        _ = Ce * (e z * g z ^ 2) := by ring
    have hB : ∑ z, ∑ w, g w ^ 2 * e w * (G0 w z * e z) ≤ Ce * ∑ z, e z * g z ^ 2 := by
      rw [Finset.sum_comm]; exact hA
    have h2 : 2 * ∑ z, ∑ w, g z * e z * Gt z w * e w * g w ≤
        2 * (Ce * ∑ z, e z * g z ^ 2) := by
      calc 2 * ∑ z, ∑ w, g z * e z * Gt z w * e w * g w
          = ∑ z, ∑ w, 2 * (g z * e z * Gt z w * e w * g w) := by simp only [Finset.mul_sum]
        _ ≤ ∑ z, ∑ w, (g z ^ 2 * e z * (G0 z w * e w) + g w ^ 2 * e w * (G0 w z * e z)) :=
            Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hpt z w
        _ = ∑ z, ∑ w, g z ^ 2 * e z * (G0 z w * e w) +
              ∑ z, ∑ w, g w ^ 2 * e w * (G0 w z * e z) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ Ce * ∑ z, e z * g z ^ 2 + Ce * ∑ z, e z * g z ^ 2 := add_le_add hA hB
        _ = 2 * (Ce * ∑ z, e z * g z ^ 2) := by ring
    linarith
  -- assemble
  have hL : ∑ x, ∑ y, f x * Gt x y * f y = ∑ x, f x * h x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hQ : ∑ x, ∑ y, f x * U x y * f y = ∑ x, f x * u x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hA : ∑ x, f x * h x ≤ ∑ x, f x * g x + κ * ∑ z, g z * e z * h z := by
    calc ∑ x, f x * h x ≤ ∑ x, f x * (g x + κ * ∑ z, W x z * e z * h z) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep2 x) (hf x)
      _ = ∑ x, f x * g x + κ * ∑ z, g z * e z * h z := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          simp only [hg, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
          rw [hWsym x z]; ring
  have hB : ∑ z, g z * e z * h z ≤ ∑ z, e z * g z ^ 2 +
      κ * ∑ z, ∑ w, g z * e z * Gt z w * e w * g w := by
    calc ∑ z, g z * e z * h z ≤ ∑ z, g z * e z * (g z + κ * ∑ w, Gt z w * e w * g w) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hstep3 z) (mul_nonneg (hg0 z) (he z))
      _ = ∑ z, e z * g z ^ 2 + κ * ∑ z, ∑ w, g z * e z * Gt z w * e w * g w := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun z _ => by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by ring
  have hfg : ∑ x, f x * g x ≤ ∑ x, f x * u x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgu x) (hf x)
  have heg : ∑ z, e z * g z ^ 2 ≤ ∑ z, e z * u z ^ 2 :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hg0 z) (hgu z) 2) (he z)
  have heg0 : 0 ≤ ∑ z, e z * g z ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (he z) (sq_nonneg _)
  have hcoef : 0 ≤ κ + κ ^ 2 * Ce := by positivity
  rw [hL, hQ]
  calc ∑ x, f x * h x ≤ ∑ x, f x * g x + κ * (∑ z, e z * g z ^ 2 +
        κ * (Ce * ∑ z, e z * g z ^ 2)) := by
        refine hA.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hB.trans ?_) hκ))
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hschur hκ)
    _ = ∑ x, f x * g x + (κ + κ ^ 2 * Ce) * ∑ z, e z * g z ^ 2 := by ring
    _ ≤ ∑ x, f x * u x + (κ + κ ^ 2 * Ce) * ∑ z, e z * u z ^ 2 :=
        add_le_add hfg (mul_le_mul_of_nonneg_left heg hcoef)

/-! ### (F2) -/

/-- **[F2]** (positive.md (F2)): "For `f≥0`, `f^⊤G^τf ≤ C f^⊤U^τf`." Conditional on the frozen
(F1) Prop form `PosUStmt d` (the only `may_assume` of node `g2`, design report §14.1). -/
theorem g2_proof {d : ℕ} (hd : 2 ≤ d) (h_U : PosUStmt d) : PosG2Stmt d := by
  obtain ⟨CU, hCU1, hU⟩ := h_U
  obtain ⟨Ce, hCe0, hE⟩ := SCPos0.pos0_bundle hd
  have hκ0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  refine ⟨1 + (Real.exp 1 + Real.exp 1 ^ 2 * Ce) * CU, by positivity, ?_⟩
  intro V _ _ G _ hdeg τ hτ f hf
  obtain ⟨hsum, -, -, -, hMU, -, hform⟩ := hU V G hdeg τ hτ
  obtain ⟨he, -, hGe, -, -⟩ := hE V G hdeg
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  have hτ1 : ∀ x, τ x ≤ 1 := fun x => (hτ x).2
  have hGt : ∀ x y, greenTau G d τ x y = g2K G d (g2p d τ) x y := g2_greenTau_eq G d hd0 τ
  have hcore := g2_core (greenTau G d τ) (g2K G d (g2q G d τ)) (posU G d τ) (greenFn G d)
    (SCPos0.posE G d) f (Real.exp 1) Ce hf (fun x => (he x).1) hκ0 hCe0
    (fun x y => g2K_nonneg G d (g2q_nonneg G d τ) x y)
    (fun x y => by rw [hGt]; exact g2K_nonneg G d (g2p_nonneg d τ) x y)
    (fun x y => g2K_symm G d _ x y)
    (fun x y => by simp only [hGt]; exact g2K_symm G d _ x y)
    (fun x y => greenFn_symm G d x y)
    (fun x y => g2_greenTau_le G d hτ0 x y)
    hGe
    (fun x y => g2_W_le_U G d hd0 hτ0 (hsum x y))
    (fun x y => by simp only [hGt]; exact g2_decomp G d hd0 hτ1 x y)
  -- (F1): `Σ e (U^τf)² ≤ posQ(U^τf) ≤ C_U f^⊤U^τf`
  set u : V → ℝ := Matrix.mulVec (posU G d τ) f with hu
  have hu_eq : ∀ z, u z = ∑ y, posU G d τ z y * f y := fun z => rfl
  have hQ : ∑ z, SCPos0.posE G d z * u z ^ 2 ≤ posQ G d τ u := by
    unfold posQ
    have hE0 := energyP0_nonneg G d u
    have : ∑ z, SCPos0.posE G d z * u z ^ 2 ≤
        ∑ z, (SCGen.degDefect G d z + SCPos0.posE' G d z + τ z) * u z ^ 2 := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hm := degDefect_nonneg G d hdeg z
      have he' : SCPos0.posE G d z ≤ SCPos0.posE' G d z := by
        unfold SCPos0.posE'
        have : 0 ≤ ∑ y ∈ univ.filter (G.Adj z), SCPos0.posE G d y :=
          Finset.sum_nonneg fun y _ => SCPos0.posE_nonneg G d y
        linarith
      linarith [hτ0 z]
    linarith
  have hMu : Matrix.mulVec (posM G d τ) u = f := by
    rw [hu, Matrix.mulVec_mulVec, hMU, Matrix.one_mulVec]
  have hform_u := (hform u).1
  rw [hMu] at hform_u
  have hdot : dotProduct u f = ∑ x, ∑ y, f x * posU G d τ x y * f y := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hu_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hdot] at hform_u
  have hcoef : 0 ≤ Real.exp 1 + Real.exp 1 ^ 2 * Ce := by positivity
  have hfin : ∑ z, SCPos0.posE G d z * (∑ y, posU G d τ z y * f y) ^ 2 ≤
      CU * ∑ x, ∑ y, f x * posU G d τ x y * f y := by
    have := hQ.trans hform_u
    simpa only [hu_eq] using this
  calc ∑ x, ∑ y, f x * greenTau G d τ x y * f y
      ≤ ∑ x, ∑ y, f x * posU G d τ x y * f y + (Real.exp 1 + Real.exp 1 ^ 2 * Ce) *
          ∑ z, SCPos0.posE G d z * (∑ y, posU G d τ z y * f y) ^ 2 := hcore
    _ ≤ ∑ x, ∑ y, f x * posU G d τ x y * f y + (Real.exp 1 + Real.exp 1 ^ 2 * Ce) *
          (CU * ∑ x, ∑ y, f x * posU G d τ x y * f y) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hfin hcoef)
    _ = (1 + (Real.exp 1 + Real.exp 1 ^ 2 * Ce) * CU) *
          ∑ x, ∑ y, f x * posU G d τ x y * f y := by ring

end CritFPTAS.SCPositive
