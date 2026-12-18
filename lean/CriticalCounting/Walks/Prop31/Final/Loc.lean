import CriticalCounting.Walks.Prop31.WordA.All
import CriticalCounting.Walks.Prop31.Final.Arith

/-!
# Walks Prop 3.1, lane L18 (Final): local costs are polynomially small

Paper (§5, Lemma 5.1 (bubble) and B2 (Std)(P): "`S` dominates `max_v b(N[v])` and every bounded
local deletion cost"). From L3's bubble bound `Σ_y G_{S_*}(x,y)² ≤ K_bub ℓ(n)`, every entry of
the Green function of the current graph is at most `√(K_bub ℓ(n))`, so a closed neighbourhood
costs at most `(d+2)√(K_bub ℓ(n)) ≤ (d+2)√(K_bub) · L`.

## Main statements
* `gr_le_sqrt`: `G_{S_*}(x,z) ≤ √(K_bub ℓ(n))`.
* `accLe_nbW_single`: `b_{S_*}(N[y]) ≤ (d+2)√(K_bub ℓ(n))`.
* `sqrt_bub_ell_le`: `√(K_bub ℓ(n)) ≤ √K_bub · L` when `2 + log(n+2) ≤ L`.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

lemma gr_le_sqrt (hd : 2 ≤ d) (P : PortNumbering G d) (Sst : Finset V) (x z : V) :
    gr G d Sst x z ≤ √(bubbleConst d * Geom.ell (Fintype.card V)) := by
  have hb := Geom.bubble_onSet hd (degree_le_of_portNumbering P) Sst x
  have h1 : gr G d Sst x z ^ 2 ≤ bubbleConst d * Geom.ell (Fintype.card V) :=
    (single_le_sum (f := fun y => green (Geom.onSet G Sst) d x y ^ 2)
      (fun y _ => sq_nonneg _) (mem_univ z)).trans hb
  exact (le_abs_self _).trans (Real.abs_le_sqrt h1)

lemma card_nbhd_le (P : PortNumbering G d) (y : V) :
    (HardCore.Geometry.nbhd G y).card ≤ d + 2 := by
  unfold HardCore.Geometry.nbhd
  refine (card_insert_le _ _).trans ?_
  have := degree_le_of_portNumbering P y
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  omega

/-- **`b_{S_*}(N[y]) ≤ (d+2)√(K_bub ℓ(n))`.** -/
lemma accLe_nbW_single (hd : 2 ≤ d) (P : PortNumbering G d) (Sst : Finset V) (y : V) :
    AccLe G d Sst (Geom.nbW G [y]) ((d + 2) * √(bubbleConst d * Geom.ell (Fintype.card V))) := by
  intro x _
  have hpt := gr_le_sqrt hd P Sst x
  have hnb : ∀ z, Geom.nbW G [y] z = if z ∈ HardCore.Geometry.nbhd G y then 1 else 0 := by
    intro z
    unfold Geom.nbW
    by_cases h : z ∈ HardCore.Geometry.nbhd G y <;> simp [h]
  calc ∑ z, gr G d Sst x z * Geom.nbW G [y] z
      = ∑ z ∈ HardCore.Geometry.nbhd G y, gr G d Sst x z := by
        simp only [hnb, mul_ite, mul_one, mul_zero]
        rw [← sum_filter]
        congr 1; ext z; simp
    _ ≤ ∑ _z ∈ HardCore.Geometry.nbhd G y, √(bubbleConst d * Geom.ell (Fintype.card V)) :=
        sum_le_sum fun z _ => hpt z
    _ = (HardCore.Geometry.nbhd G y).card * √(bubbleConst d * Geom.ell (Fintype.card V)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (d + 2) * √(bubbleConst d * Geom.ell (Fintype.card V)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact_mod_cast card_nbhd_le P y

/-- `√(K_bub ℓ(n)) ≤ √K_bub · L` when `2 + log(n+2) ≤ L`. -/
lemma sqrt_bub_ell_le {n : ℕ} {L : ℝ} (hL : 2 + Real.log ((n : ℝ) + 2) ≤ L) (hd : 0 ≤ bubbleConst d) :
    √(bubbleConst d * Geom.ell n) ≤ √(bubbleConst d) * L := by
  have hell := Geom.ell_le_L hL
  have hL2 := Geom.two_le_L hL
  rw [Real.sqrt_mul hd]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [Geom.ell_pos n]

end CriticalCounting.Walks.Prop31.Final
