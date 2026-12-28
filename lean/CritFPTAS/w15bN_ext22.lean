import CritFPTAS.WalksT2Stmts
import CriticalCounting.HardCore.Geometry.Score

/-!
# WALKS-15 (T2), node `ext22` = walks.md (22) (obligation `w15b`, round 1)

Frozen statement: `Ext22Stmt` (`lean/CritFPTAS/WalksT2Stmts.lean:157`), template `ext22_node`
(`lean/CritFPTAS/WalksT2Sub.lean:73`). Proved here as `ext22_proof` and `ext22_node`, both with the
verbatim template type
`{d : ℕ} (hd : 2 ≤ d) (h21 : Ext21Stmt d) (h24 : Splice24Stmt d) (hsq : OrdSqStmt d) : Ext22Stmt d`.
`may_assume`: `ext21` ((21)), `splice24` ((24)), `ordsq` ((27)); all three are used, as explicit
hypotheses with their frozen types.

Source (walks.md lines 213–216: "If `Q` is a stopped path started outside `S` and killed also on
hitting `S`, then `E Σ_{b∈S,r} (1/r)(Σ_{x∈Q} K_{b,r}(x))² ≤ C_d`"; lines 249–257: "Ordering the two
visits in the square on the left of (22) and using successive conditional visitation bounds gives,
for a start at `z` with or without an incoming dart, `E(Σ_{x∈Q} K_{b,r}(x))² ≤ 2 Σ_x G^S(z,x)
K_{b,r}(x) Σ_y G^S(x,y) K_{b,r}(y) ≤ 4rB Σ_x G^S(z,x) K_{b,r}(x) Π_b(x)`. Divide by `r`, sum over
`r, b` and use (21).").

## Proof

Write `G^S = greenFn (exG G S) d`, `K_{b,r} = kB G d S b r`, `Π_b = piB G d S b`, and let `B` be the
constant of the main-line `green_square_sum` (squared Green rows of `G`; `max B 0` is used so that
`B ≥ 0` before the graph is chosen).

* **Vertex start.** For `b ∈ S` and `r = 2^j`, apply `hsq` (ORDSQ) to the exterior graph `exG G S`
  (degrees `≤ d+1`, `w15bE22_exG_degree`) at the trivial prefix `τ = [z]` with `f = K_{b,r} ≥ 0`
  (`sufCls_start`, `liveWt d [z] = 1`, `l.take |l| = l`):
  `stopE (exG G S) d z ((pathSum K)²) ≤ 2 Σ_x G^S(z,x) K(x) Σ_y G^S(x,y) K(y)`.
  `K_{b,r}` vanishes on `S` for `r ≥ 1` (`w15bE22_kB_of_mem`: a path from `y ∈ S` with at least two
  vertices has `y` in its `dropLast`), so both sums run over `Sᶜ`, and `h24` ((24)) bounds the inner
  sum by `2rB Π_b(x)`. Dividing by `r = 2^j` gives `4B Σ_{x∉S} G^S(z,x) K_{b,2^j}(x) Π_b(x)`.
  Summing over `j < N`, the length windows `[2^j + 1, 2^{j+1}]` (vertex counts) are disjoint, so
  `Σ_{j<N} K_{b,2^j}(x) ≤ Π_b(x)` (`w15bE22_sum_kB_le`); summing over `b` and using `h21` ((21))
  gives `stopE (exG G S) d z (kSq G d S N) ≤ 4B·C₂₁`, uniformly in `N`.
* **Dart starts.** `p` is a `G`-neighbour of `z ∉ S`. If `p ∉ S`, `p` is an `exG G S`-neighbour of
  `z` and the proved `dartStopE_le` gives the factor `(d+1)/d`. If `p ∈ S`, `p` is not adjacent to
  `z` in `exG G S`; then `dartDisp ≤ (d+1)/d · disp` pointwise on the displays
  (`w15bE22_dartDisp_le_of_not_adj`: equality for displays with at least two vertices, as in
  `dartDisp_eq`; at `[z]` the excluded port is already missing, so `dartDisp [z] = 1 − deg/d ≤
  (d+1)/d − deg/d`), whence the same factor (`w15bE22_dartStopE_le_of_not_adj`).

The constant is `C = (d+1)/d · 4 · max B 0 · max C₂₁ 0`, fixed before the graph, `S`, `z`, `N`, `p`.

Reused (exact names): `CriticalCounting.HardCore.Geometry.dyadic_unique` (previous project,
`HardCore/Geometry/Score.lean:92`: at most one dyadic block contains a given length),
`SimpleGraph.degree_le_of_le` (Mathlib), `Walks.green_square_sum` (Walks.lean:36), `Walks.dartStopE_le`,
`Walks.freshNbrs_single`, `Walks.sufCls_start` (Walks15), the `y :: z :: rest` computation of
`Walks.dartDisp_eq` (Walks15:405, copied for the non-adjacent tail), `Walks.disp_nonneg`
(WalksPhiFacts), `Walks.mem_liveSet`, `Walks.liveWt` (WalksModel), `Walks.mem_pl`, `Walks.wd_nonneg`
(WalksCycleA), `Walks.greenFn_nonneg` (WalksDefs); Mathlib `Finset.sum_comm`, `Finset.sum_subset`,
`Finset.card_le_one`, `Finset.erase_eq_of_notMem`, `Finset.filter_filter`, `Finset.sum_filter`.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section ext22

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The exterior graph -/

/-- Degrees in `G − S` are at most those in `G`. -/
lemma w15bE22_exG_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (exG G S).degree v ≤ G.degree v :=
  SimpleGraph.degree_le_of_le fun _ _ h => h.1

/-! ### `K_{b,r}` and `Π_b` -/

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma w15bE22_kB_nonneg (S : Finset V) (b : V) (r : ℕ) (x : V) : 0 ≤ kB G d S b r x :=
  Finset.sum_nonneg fun γ _ => wd_nonneg d γ

lemma w15bE22_piB_nonneg (S : Finset V) (b x : V) : 0 ≤ piB G d S b x :=
  Finset.sum_nonneg fun γ _ => wd_nonneg d γ

/-- `K_{b,r}` vanishes on `S` for `r ≥ 1`: a counted path from `y` has at least two vertices, so
its first vertex `y` lies in its `dropLast`, which avoids `S`. -/
lemma w15bE22_kB_of_mem (S : Finset V) (b : V) {r : ℕ} (hr : 1 ≤ r) {y : V} (hy : y ∈ S) :
    kB G d S b r y = 0 := by
  unfold kB
  refine Finset.sum_eq_zero fun γ hγ => ?_
  exfalso
  obtain ⟨hpl, hS, hlen, -⟩ := Finset.mem_filter.1 hγ
  have hhead := ((mem_pl (G := G)).1 hpl).1
  match γ, hhead, hS, hlen with
  | y' :: γ', hh, hS, hlen =>
    have hy' : y' = y := by simpa using hh
    subst hy'
    have hne : γ' ≠ [] := by
      rintro rfl
      simp only [List.length_singleton] at hlen
      omega
    exact hS y' (by rw [List.dropLast_cons_of_ne_nil hne]; exact List.mem_cons_self) hy

/-- The dyadic windows of path lengths are disjoint: `Σ_{j<N} K_{b,2^j}(x) ≤ Π_b(x)`. -/
lemma w15bE22_sum_kB_le (S : Finset V) (b x : V) (N : ℕ) :
    ∑ j ∈ range N, kB G d S b (2 ^ j) x ≤ piB G d S b x := by
  set A := (pl G x b).filter (fun γ => ∀ z ∈ γ.dropLast, z ∉ S) with hA
  have e : ∀ j : ℕ, kB G d S b (2 ^ j) x =
      ∑ γ ∈ A, if (2 ^ j + 1 ≤ γ.length ∧ γ.length ≤ 2 * 2 ^ j) then wd d γ else 0 := by
    intro j
    unfold kB
    rw [hA, ← Finset.sum_filter, Finset.filter_filter]
  have key : ∀ γ : List V, ∑ j ∈ range N,
      (if (2 ^ j + 1 ≤ γ.length ∧ γ.length ≤ 2 * 2 ^ j) then wd d γ else 0) ≤ wd d γ := by
    intro γ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((range N).filter
        (fun j => 2 ^ j + 1 ≤ γ.length ∧ γ.length ≤ 2 * 2 ^ j)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun j1 h1 j2 h2 => ?_
      obtain ⟨-, a1, b1⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, a2, b2⟩ := Finset.mem_filter.1 h2
      exact CriticalCounting.HardCore.Geometry.dyadic_unique (m := γ.length - 1)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    calc (((range N).filter
          (fun j => 2 ^ j + 1 ≤ γ.length ∧ γ.length ≤ 2 * 2 ^ j)).card : ℝ) * wd d γ
        ≤ 1 * wd d γ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (wd_nonneg d γ)
      _ = wd d γ := one_mul _
  calc ∑ j ∈ range N, kB G d S b (2 ^ j) x
      = ∑ γ ∈ A, ∑ j ∈ range N,
          (if (2 ^ j + 1 ≤ γ.length ∧ γ.length ≤ 2 * 2 ^ j) then wd d γ else 0) := by
        simp_rw [e]; rw [Finset.sum_comm]
    _ ≤ ∑ γ ∈ A, wd d γ := Finset.sum_le_sum fun γ _ => key γ
    _ = piB G d S b x := rfl

/-! ### Dart starts whose tail is not a neighbour -/

section dart

variable {G' : SimpleGraph V} [DecidableRel G'.Adj]

/-- If the incoming tail `p` is not a neighbour of `x`, the stopped dart-start law is at most
`(d+1)/d` times the vertex-start law on every display (equality for displays with at least two
vertices, as in `dartDisp_eq`). -/
lemma w15bE22_dartDisp_le_of_not_adj (hd : 1 ≤ d) {x p : V} (hxp : ¬ G'.Adj x p) {l : List V}
    (hl : l ∈ liveSet G' x) :
    dartDisp G' d p l ≤ ((d : ℝ) + 1) / d * disp G' d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hll := (mem_liveSet G').1 hl
  match l, hll with
  | [], hll => exact absurd hll.1 (by simp)
  | [y], hll =>
    have hy : y = x := by simpa using hll.1
    subst hy
    have h1 : dartFresh G' p [y] = G'.neighborFinset y := by
      simp only [dartFresh, List.length_singleton, if_true, freshNbrs_single]
      exact Finset.erase_eq_of_notMem (by rw [SimpleGraph.mem_neighborFinset]; exact hxp)
    have h2 : dartDisp G' d p [y] = 1 - (G'.degree y : ℝ) * (d : ℝ)⁻¹ := by
      unfold dartDisp; rw [h1]; simp [dartWt, SimpleGraph.card_neighborFinset_eq_degree]
    have h3 : disp G' d [y] = 1 - (G'.degree y : ℝ) * ((d : ℝ) + 1)⁻¹ := by
      unfold disp; rw [freshNbrs_single]
      simp [liveWt, SimpleGraph.card_neighborFinset_eq_degree]
    have h4 : ((d : ℝ) + 1) / d * ((G'.degree y : ℝ) * ((d : ℝ) + 1)⁻¹) =
        (G'.degree y : ℝ) * (d : ℝ)⁻¹ := by
      field_simp
    have h5 : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by
      rw [le_div_iff₀ hd0]; linarith
    rw [h2, h3, mul_sub, mul_one, h4]
    linarith
  | y :: z :: rest, hll =>
    apply le_of_eq
    unfold dartDisp disp dartFresh
    simp only [List.length_cons, show ¬ (rest.length + 1 + 1 = 1) by omega, if_false]
    simp only [dartWt, liveWt, List.length_cons, Finset.sum_const, nsmul_eq_mul]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [show rest.length + 1 + 1 + 1 - 1 = (rest.length + 1 + 1 - 2) + 2 by omega,
      show rest.length + 1 + 1 - 1 = (rest.length + 1 + 1 - 2) + 1 by omega,
      show rest.length + 1 + 1 + 1 - 2 = (rest.length + 1 + 1 - 2) + 1 by omega, pow_succ,
      pow_succ, pow_succ]
    field_simp

/-- **Dart start with a non-neighbouring tail**: `dartStopE ≤ (d+1)/d · stopE` at the same
vertex (the companion of `dartStopE_le`, which needs `G'.Adj x p`). -/
lemma w15bE22_dartStopE_le_of_not_adj (hd : 1 ≤ d) (hdeg : ∀ v, G'.degree v ≤ d + 1) {x p : V}
    (hxp : ¬ G'.Adj x p) (Φ : List V → ℝ) (hΦ0 : ∀ l, 0 ≤ Φ l) :
    dartStopE G' d x p Φ ≤ ((d : ℝ) + 1) / d * stopE G' d x Φ := by
  unfold dartStopE stopE
  rw [Finset.mul_sum]
  have hsub : dartSet G' x p ⊆ liveSet G' x := Finset.filter_subset _ _
  refine le_trans (Finset.sum_le_sum fun l hl => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ =>
      mul_nonneg (by positivity) (mul_nonneg (disp_nonneg x hd hdeg hl) (hΦ0 l)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (w15bE22_dartDisp_le_of_not_adj hd hxp (hsub hl)) (hΦ0 l)

end dart

/-! ### Linearity of `stopE` over the sums of `kSq` -/

lemma w15bE22_stopE_kSq (G' : SimpleGraph V) [DecidableRel G'.Adj] (S : Finset V) (N : ℕ)
    (z : V) :
    stopE G' d z (kSq G d S N) = ∑ b ∈ S, ∑ j ∈ range N,
      stopE G' d z (fun l => (pathSum (kB G d S b (2 ^ j)) l) ^ 2) / (2 : ℝ) ^ j := by
  unfold stopE kSq
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end ext22

/-! ### The node -/

/-- **(22)** (walks.md lines 213–216: "If `Q` is a stopped path started outside `S` and killed
also on hitting `S`, then `E Σ_{b∈S,r} (1/r)(Σ_{x∈Q} K_{b,r}(x))² ≤ C_d`"; lines 249–257:
"Ordering the two visits in the square on the left of (22) and using successive conditional
visitation bounds gives, for a start at `z` with or without an incoming dart, … `≤ 4rB Σ_x
G^S(z,x)K_{b,r}(x)Π_b(x)`. Divide by `r`, sum over `r,b` and use (21)."). Verbatim type of the
frozen template `ext22_node` (`WalksT2Sub.lean:73`); may assume (21), (24), (27). -/
theorem ext22_proof {d : ℕ} (hd : 2 ≤ d) (h21 : Ext21Stmt d) (h24 : Splice24Stmt d)
    (hsq : OrdSqStmt d) : Ext22Stmt d := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨C21, hC21⟩ := h21
  obtain ⟨B0, hB0⟩ := green_square_sum.{0} d hd
  set B : ℝ := max B0 0 with hBdef
  have hB0' : 0 ≤ B := le_max_right _ _
  set C1 : ℝ := max C21 0 with hC1def
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hfac : (1 : ℝ) ≤ ((d : ℝ) + 1) / d := by rw [le_div_iff₀ hd0]; linarith
  refine ⟨((d : ℝ) + 1) / d * (4 * B * C1), fun V _ _ G _ hdeg S z hz N => ?_⟩
  have hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B := fun x => (hB0 V G hdeg x).trans (le_max_left _ _)
  have hdegE : ∀ v, (exG G S).degree v ≤ d + 1 := fun v =>
    (w15bE22_exG_degree G S v).trans (hdeg v)
  set GS := exG G S with hGS
  -- the per-scale bound: OrdSq on the exterior graph, then (24)
  have hscale : ∀ b ∈ S, ∀ j : ℕ,
      stopE GS d z (fun l => (pathSum (kB G d S b (2 ^ j)) l) ^ 2) / (2 : ℝ) ^ j ≤
        4 * B * ∑ x ∈ Sᶜ, greenFn GS d z x * kB G d S b (2 ^ j) x * piB G d S b x := by
    intro b hb j
    set K : V → ℝ := kB G d S b (2 ^ j) with hK
    have hr : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hK0 : ∀ v, 0 ≤ K v := fun v => w15bE22_kB_nonneg S b _ v
    have hKS : ∀ v ∈ S, K v = 0 := fun v hv => w15bE22_kB_of_mem S b hr hv
    have hlive : [z] ∈ liveSet GS z :=
      (mem_liveSet GS).2 ⟨rfl, List.nodup_singleton z, List.isChain_singleton z⟩
    have hO := hsq V GS hdegE z K hK0 [z] hlive
    rw [sufCls_start] at hO
    have hstop : stopE GS d z (fun l => (pathSum K l) ^ 2) ≤
        2 * ∑ x, greenFn GS d z x * K x * ∑ y, greenFn GS d x y * K y := by
      have e1 : ∀ l : List V, l.take (l.length + 1 - [z].length) = l := fun l => by
        simp
      have e2 : liveWt d [z] = 1 := by simp [liveWt]
      simp only [e1, e2, mul_one, List.headD_cons] at hO
      exact hO
    -- restrict both sums to `Sᶜ` and apply (24)
    have hinner : ∀ x, ∑ y, greenFn GS d x y * K y = ∑ y ∈ Sᶜ, greenFn GS d x y * K y := by
      intro x
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
      rw [Finset.mem_compl, not_not] at hy
      rw [hKS y hy, mul_zero]
    have hpt : ∀ x, greenFn GS d z x * K x * ∑ y, greenFn GS d x y * K y ≤
        greenFn GS d z x * K x * (2 * ((2 ^ j : ℕ) : ℝ) * B * piB G d S b x) := by
      intro x
      by_cases hx : x ∈ S
      · rw [hKS x hx]; simp
      · rw [hinner x]
        exact mul_le_mul_of_nonneg_left (h24 V G B hB S b x (2 ^ j) hb hx)
          (mul_nonneg (greenFn_nonneg _ _ _ _) (hK0 x))
    have hcompl : ∑ x, greenFn GS d z x * K x * (2 * ((2 ^ j : ℕ) : ℝ) * B * piB G d S b x) =
        ∑ x ∈ Sᶜ, greenFn GS d z x * K x * (2 * ((2 ^ j : ℕ) : ℝ) * B * piB G d S b x) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      rw [Finset.mem_compl, not_not] at hx
      rw [hKS x hx]; simp
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    rw [div_le_iff₀ h2j]
    calc stopE GS d z (fun l => (pathSum K l) ^ 2)
        ≤ 2 * ∑ x, greenFn GS d z x * K x * ∑ y, greenFn GS d x y * K y := hstop
      _ ≤ 2 * ∑ x, greenFn GS d z x * K x * (2 * ((2 ^ j : ℕ) : ℝ) * B * piB G d S b x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (by norm_num)
      _ = 4 * B * (∑ x ∈ Sᶜ, greenFn GS d z x * K x * piB G d S b x) * (2 : ℝ) ^ j := by
          rw [hcompl, hcast, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
  -- sum over scales and `b`, then (21)
  have hb_sum : ∀ b ∈ S, ∑ j ∈ range N,
      4 * B * ∑ x ∈ Sᶜ, greenFn GS d z x * kB G d S b (2 ^ j) x * piB G d S b x ≤
        4 * B * ∑ x ∈ Sᶜ, greenFn GS d z x * piB G d S b x ^ 2 := by
    intro b _
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have hg : 0 ≤ greenFn GS d z x * piB G d S b x :=
      mul_nonneg (greenFn_nonneg _ _ _ _) (w15bE22_piB_nonneg S b x)
    calc ∑ j ∈ range N, greenFn GS d z x * kB G d S b (2 ^ j) x * piB G d S b x
        = greenFn GS d z x * piB G d S b x * ∑ j ∈ range N, kB G d S b (2 ^ j) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ greenFn GS d z x * piB G d S b x * piB G d S b x :=
          mul_le_mul_of_nonneg_left (w15bE22_sum_kB_le S b x N) hg
      _ = greenFn GS d z x * piB G d S b x ^ 2 := by ring
  have hvert : stopE GS d z (kSq G d S N) ≤ 4 * B * C1 := by
    rw [w15bE22_stopE_kSq]
    calc ∑ b ∈ S, ∑ j ∈ range N,
          stopE GS d z (fun l => (pathSum (kB G d S b (2 ^ j)) l) ^ 2) / (2 : ℝ) ^ j
        ≤ ∑ b ∈ S, ∑ j ∈ range N,
            4 * B * ∑ x ∈ Sᶜ, greenFn GS d z x * kB G d S b (2 ^ j) x * piB G d S b x :=
          Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun j _ => hscale b hb j
      _ ≤ ∑ b ∈ S, 4 * B * ∑ x ∈ Sᶜ, greenFn GS d z x * piB G d S b x ^ 2 :=
          Finset.sum_le_sum fun b hb => hb_sum b hb
      _ = 4 * B * ∑ x ∈ Sᶜ, greenFn GS d z x * ∑ b ∈ S, piB G d S b x ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ ≤ 4 * B * C1 :=
          mul_le_mul_of_nonneg_left ((hC21 V G hdeg S z hz).trans (le_max_left _ _))
            (by positivity)
  have hF0 : ∀ l, 0 ≤ kSq G d S N l := fun l =>
    Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (by positivity)
  have hstop0 : 0 ≤ stopE GS d z (kSq G d S N) := by
    unfold stopE
    exact Finset.sum_nonneg fun l hl => mul_nonneg (disp_nonneg z hd1 hdegE hl) (hF0 l)
  have h4BC : 0 ≤ 4 * B * C1 := by positivity
  refine ⟨?_, fun p hzp => ?_⟩
  · calc stopE GS d z (kSq G d S N) ≤ 4 * B * C1 := hvert
      _ = 1 * (4 * B * C1) := (one_mul _).symm
      _ ≤ ((d : ℝ) + 1) / d * (4 * B * C1) := mul_le_mul_of_nonneg_right hfac h4BC
  · have hdart : dartStopE GS d z p (kSq G d S N) ≤ ((d : ℝ) + 1) / d * stopE GS d z (kSq G d S N) := by
      by_cases hp : p ∈ S
      · have hna : ¬ GS.Adj z p := fun h => h.2.2 hp
        exact w15bE22_dartStopE_le_of_not_adj hd1 hdegE hna _ hF0
      · have ha : GS.Adj z p := ⟨hzp, hz, hp⟩
        exact dartStopE_le hd1 hdegE ha _ hF0
    exact hdart.trans (mul_le_mul_of_nonneg_left hvert (by positivity))

/-- **(22)** under the template name (`WalksT2Sub.lean:73`), for the prover contract of report §8.1
("same name and same type as the template"); never import together with `WalksT2Sub`. -/
theorem ext22_node {d : ℕ} (hd : 2 ≤ d) (h21 : Ext21Stmt d) (h24 : Splice24Stmt d)
    (hsq : OrdSqStmt d) : Ext22Stmt d := ext22_proof hd h21 h24 hsq

end W15b
end Walks
end CritFPTAS
