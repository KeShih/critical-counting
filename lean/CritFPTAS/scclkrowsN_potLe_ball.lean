import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCGreenSplice
import CritFPTAS.SCGenDart
import CritFPTAS.Walks

/-!
# CLOCKS-ROWS node `potLe_ball` (obligation `scclkrows`, round 1)

Node file (report `SCCLKROWS-design.md` §11.2). Frozen statement: `SCClkRowsNodes.lean` v1, line 64
(`N.potLe_ball`); proved here as `NP.potLe_ball` (signature copied verbatim from
`frozen/scclkrows/plan/PlanSigs.lean`; no `may_assume`), with the alias `NP.potLe_ball_proof`.

Source: clocks.md §1 ("also for the sum on a fixed neighborhood with constants depending on its
radius"); exterior.tex (neighbors), the neighbour comparison.

**Proof (induction on the radius, no ball counting).** Every walk of length `≤ r+1` from `x` is
either trivial or starts with an edge `x ~ z` followed by a walk of length `≤ r` from `z`, so
(`f ≥ 0`) `ballSum f (r+1) x ≤ f x + Σ_{z ~ x} ballSum f r z`. The neighbour-sum operator keeps a
bounded potential: `‖Σ_{z∼·} g(z)‖_G ≤ (d+1)(d+√B)‖g‖_G` (the neighbour comparison
`SCGreen.nbr_green_le` with the uniform bubble bound `B` of `Walks.green_square_sum`, and symmetry
`Walks.greenFn_symm`). Hence `C_0 = 1`, `C_{r+1} = 1 + (d+1)(d+√B) C_r`; the constants depend on
`d` and `r` only (fixed before the graph, P16 rule 1).

**Reused (exact names):** `Walks.green_square_sum` (uniform `Σ_y G(x,y)² ≤ B`),
`SCGreen.nbr_green_le` (neighbour comparison of `G`), `Walks.greenFn_symm`, `Walks.greenFn_nonneg`,
`SCGen.sum_nbr_swap` (exchange of neighbour sums), and — adapted, since `SCTransportDefs` is not in
the root — the proofs of `SCTransport.green_nbrSum_le` and `SCTransport.sum_biUnion_le_of_nonneg`
(`lean/CritFPTAS/SCTransportDefs.lean`), copied here as `potLe_ball_nbrSum_le` and
`potLe_ball_sum_biUnion_le`. Mathlib: `SimpleGraph.Walk.eq_of_length_eq_zero`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_union_inter`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section potLe_ball_aux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Monotonicity of `‖·‖_G ≤ K` in the function (the Green function is nonnegative). -/
theorem potLe_ball_mono {f g : V → ℝ} (hfg : ∀ y, f y ≤ g y) {K : ℝ} (hg : PotLe G d g K) :
    PotLe G d f K := fun x =>
  (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hfg y) (Walks.greenFn_nonneg G d x y)).trans (hg x)

/-- Subadditivity of `‖·‖_G`. -/
theorem potLe_ball_add {f g : V → ℝ} {K K' : ℝ} (hf : PotLe G d f K) (hg : PotLe G d g K') :
    PotLe G d (fun y => f y + g y) (K + K') := fun x => by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (hf x) (hg x)

/-- Adapted from `SCTransport.sum_biUnion_le_of_nonneg` (not in the root): a sum of a nonnegative
function over a `biUnion` is at most the sum of the sums. -/
theorem potLe_ball_sum_biUnion_le {ι : Type*} [DecidableEq ι] (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (s : Finset ι) (t : ι → Finset V) :
    ∑ v ∈ s.biUnion t, g v ≤ ∑ i ∈ s, ∑ v ∈ t i, g v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ v ∈ t a ∪ s.biUnion t, g v ≤ ∑ v ∈ t a, g v + ∑ v ∈ s.biUnion t, g v := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ v ∈ t a ∩ s.biUnion t, g v := Finset.sum_nonneg fun v _ => hg v
      linarith
    linarith

/-- **Neighbour sums keep a bounded Green potential** (adapted from `SCTransport.green_nbrSum_le`,
not in the root): with the bubble bound `B`,
`Σ_v G(x,v) Σ_{y ∼ v} g(y) ≤ (d+1)(d+√B) Σ_y G(x,y) g(y)`. -/
theorem potLe_ball_nbrSum_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (x : V) :
    ∑ v, Walks.greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y ≤
      ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * ∑ y, Walks.greenFn G d x y * g y := by
  have hswap : ∑ v, Walks.greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y =
      ∑ y, g y * ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v := by
    simp_rw [Finset.mul_sum]
    rw [SCGen.sum_nbr_swap G (fun v y => Walks.greenFn G d x v * g y)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcmp : ∀ v ∈ G.neighborFinset y,
      Walks.greenFn G d x v ≤ ((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rw [Walks.greenFn_symm G d x v, Walks.greenFn_symm G d x y]
    exact SCGreen.nbr_green_le hd hB hv.symm x
  have hsum : ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v ≤
      (G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y) := by
    have := Finset.sum_le_sum hcmp
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard : ((G.neighborFinset y).card : ℝ) ≤ (d : ℝ) + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hdeg y
  have hG0 : 0 ≤ Walks.greenFn G d x y := Walks.greenFn_nonneg G d x y
  have hc0 : 0 ≤ (d : ℝ) + Real.sqrt B := by positivity
  calc g y * ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v
      ≤ g y * ((G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left hsum (hg y)
    _ ≤ g y * (((d : ℝ) + 1) * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (hg y)
    _ = ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (Walks.greenFn G d x y * g y) := by ring

/-- The neighbour-sum operator in the `PotLe` form. -/
theorem potLe_ball_nbr (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) {K : ℝ}
    (hK : PotLe G d g K) :
    PotLe G d (fun v => ∑ y ∈ G.neighborFinset v, g y)
      (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * K) := fun x =>
  (potLe_ball_nbrSum_le hd hdeg hB g hg x).trans
    (mul_le_mul_of_nonneg_left (hK x) (by positivity))

/-- Radius zero: `ballSum f 0 x ≤ f x` (a walk of length `0` is trivial). -/
theorem potLe_ball_zero_le (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (x : V) :
    ballSum G f 0 x ≤ f x := by
  unfold ballSum
  have hsub : ballG G x 0 ⊆ {x} := by
    intro y hy
    simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨p, hp⟩ := hy
    rw [Finset.mem_singleton]
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)).symm
  calc ∑ y ∈ ballG G x 0, f y ≤ ∑ y ∈ ({x} : Finset V), f y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf y
    _ = f x := Finset.sum_singleton _ _

/-- One more step: `ballSum f (r+1) x ≤ f x + Σ_{z ∼ x} ballSum f r z` (a walk of length `≤ r+1`
from `x` is trivial or an edge `x ∼ z` followed by a walk of length `≤ r` from `z`). -/
theorem potLe_ball_succ_le (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (r : ℕ) (x : V) :
    ballSum G f (r + 1) x ≤ f x + ∑ z ∈ G.neighborFinset x, ballSum G f r z := by
  unfold ballSum
  have hsub : ballG G x (r + 1) ⊆
      insert x ((G.neighborFinset x).biUnion fun z => ballG G z r) := by
    intro y hy
    simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨p, hp⟩ := hy
    rw [Finset.mem_insert, Finset.mem_biUnion]
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ z _ h q =>
      right
      refine ⟨z, (G.mem_neighborFinset x z).2 h, ?_⟩
      simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, ?_⟩
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  have hins : ∀ s : Finset V,
      ∑ y ∈ insert x s, f y ≤ f x + ∑ y ∈ s, f y := by
    intro s
    by_cases hx : x ∈ s
    · rw [Finset.insert_eq_of_mem hx]
      linarith [hf x]
    · rw [Finset.sum_insert hx]
  calc ∑ y ∈ ballG G x (r + 1), f y
      ≤ ∑ y ∈ insert x ((G.neighborFinset x).biUnion fun z => ballG G z r), f y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf y
    _ ≤ f x + ∑ y ∈ (G.neighborFinset x).biUnion (fun z => ballG G z r), f y := hins _
    _ ≤ f x + ∑ z ∈ G.neighborFinset x, ∑ y ∈ ballG G z r, f y := by
        have := potLe_ball_sum_biUnion_le f hf (G.neighborFinset x) (fun z => ballG G z r)
        linarith

end potLe_ball_aux

/-- **[POT-BALL]** (clocks.md §1: "also for the sum on a fixed neighborhood with constants depending
on its radius"; exterior.tex (neighbors), neighbour comparison): `‖Σ_{dist(·,y)≤r} f(y)‖_G ≤ C_r ‖f‖_G`
on graphs of maximum degree `≤ d+1`. -/
theorem potLe_ball {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        PotLe G d (ballSum G f r) (C * K) := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  have hA0 : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) := by positivity
  induction r with
  | zero =>
    refine ⟨1, zero_le_one, fun V _ _ G _ hdeg f hf K hK => ?_⟩
    rw [one_mul]
    exact potLe_ball_mono (fun x => potLe_ball_zero_le f hf x) hK
  | succ r ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * C, by positivity,
      fun V _ _ G _ hdeg f hf K hK => ?_⟩
    have h1 := hC V G hdeg f hf K hK
    have h2 := potLe_ball_nbr (by omega) hdeg (hB V G hdeg) (ballSum G f r)
      (fun y => Finset.sum_nonneg fun z _ => hf z) h1
    have h3 := potLe_ball_add hK h2
    have hK' : (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * C) * K =
        K + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (C * K) := by ring
    rw [hK']
    exact potLe_ball_mono (g := fun x => f x + ∑ z ∈ G.neighborFinset x, ballSum G f r z)
      (fun x => potLe_ball_succ_le f hf r x) h3

/-- Alias of `potLe_ball` under the workflow's name (same type, verbatim the frozen statement). -/
theorem potLe_ball_proof {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        PotLe G d (ballSum G f r) (C * K) :=
  potLe_ball hd r

end NP
end SCClkRows
end CritFPTAS
