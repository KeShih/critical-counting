import CritFPTAS.SCTransportStmts

/-!
# SC-TRANSPORT-A node [SL1] `sop_l1`: proof

`sop_l1_proof hd : SL1Stmt d`, where `SL1Stmt d` is the Prop form of the frozen node
`SCTransport.sop_l1` (`SCTransportNodes.lean:185`; identity checked by `rfl` in `StmtCheck.lean`).
No `may_assume` node. Source: transport.md §2: "`‖𝒮W‖₁ ≤ C‖W‖₁` by reversal." Imports only the
sorry-free `SCTransportStmts`. AI work, not human-reviewed.

**Proof.** `C = 2(d+1)/d`. Exchange the sums: `Σ_x 𝒮W(x) = Σ_{l<n} (1+l)^{-4} Σ_y W(y) Σ_x G_l(x,y)`.
* Column sums (`sl1_colSum`): a simple path `x → y` of length `l` is a live prefix from `y` with
  head `x` (`Walks.sum_path_eq_sum_live`), of probability `π = (d+1)^{-1} d^{-(l-1)}` (`l ≥ 1`) or
  `1` (`l = 0`), so `d^{-l} ≤ ((d+1)/d) π` and `G_l(x,y) ≤ ((d+1)/d) S_l(y,x)`
  (`sl1_greenLen_le_Ssurv`, with `Walks.Ssurv`); summing over `x`,
  `Σ_x S_l(y,x) = survLen y (l+1) ≤ 1` (`Walks.sum_Ssurv`, `Walks.survLen_le_one`). The
  "reversal" of the source is exactly this reading of a path into `y` as a walk started at `y`.
* `Σ_{l<n} (1+l)^{-4} ≤ 2 − 2/(n+1) ≤ 2` by telescoping (`sl1_sum_inv_pow_four_le`).

Reused: `Walks.sum_path_eq_sum_live`, `Walks.Ssurv`, `Walks.sum_Ssurv`, `Walks.survLen_le_one`,
`Walks.liveWt`, `Walks.liveWt_nonneg`, `Walks.mem_liveSet`, `Walks.live_ne_nil`,
`SCPos0.greenLen_nonneg`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks

section sl1

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The live-prefix weight bound `d^{-l} ≤ ((d+1)/d) π(l')` for a live prefix with `l + 1`
vertices. -/
lemma sl1_pow_le_liveWt {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (l' : List V) (hlen : l'.length = l + 1) :
    ((d : ℝ)⁻¹) ^ l ≤ ((d : ℝ) + 1) / d * liveWt d l' := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold liveWt
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hd0]
    linarith
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [show l'.length - 2 = k by omega]
    have hd1' : ((d : ℝ) + 1) ≠ 0 := by positivity
    have e : ((d : ℝ) + 1) / d * (((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ k) =
        ((d : ℝ)⁻¹) ^ k * (((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹) * (d : ℝ)⁻¹ := by ring
    rw [e, mul_inv_cancel₀ hd1', mul_one, pow_succ]

/-- `G_l(x,y) ≤ ((d+1)/d) S_l(y,x)`: a simple path `x → y` of length `l` is a live prefix from
`y` with head `x` and `l + 1` vertices. -/
lemma sl1_greenLen_le_Ssurv {d : ℕ} (hd : 1 ≤ d) (l : ℕ) (x y : V) :
    greenLen G d l x y ≤ ((d : ℝ) + 1) / d * Ssurv G d l y x := by
  have e1 : greenLen G d l x y =
      ∑ p : G.Path x y, (fun n : ℕ => if n = l then ((d : ℝ)⁻¹) ^ n else 0) p.1.length := by
    unfold greenLen
    rw [Finset.sum_filter]
  rw [e1, sum_path_eq_sum_live G (fun n : ℕ => if n = l then ((d : ℝ)⁻¹) ^ n else 0) x y]
  unfold Ssurv
  rw [Finset.mul_sum]
  have hset : (liveSet G y).filter (fun l' => l'.length = l + 1 ∧ l'.head? = some x) =
      ((liveSet G y).filter (fun l' => l'.head? = some x)).filter
        (fun l' => l'.length = l + 1) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun _ _ => and_comm
  rw [hset, Finset.sum_filter (s := (liveSet G y).filter (fun l' => l'.head? = some x))
    (fun l' : List V => l'.length = l + 1)]
  refine Finset.sum_le_sum fun l' hl' => ?_
  have hne : l' ≠ [] := live_ne_nil ((mem_liveSet G).1 (Finset.mem_filter.1 hl').1)
  have hpos : 1 ≤ l'.length := List.length_pos_iff.2 hne
  by_cases h1 : l'.length - 1 = l
  · have h2 : l'.length = l + 1 := by omega
    rw [if_pos h1, if_pos h2, h1]
    exact sl1_pow_le_liveWt hd l l' h2
  · have h2 : ¬ l'.length = l + 1 := by omega
    rw [if_neg h1, if_neg h2]

/-- **Column sums of `G_l`**: `Σ_x G_l(x,y) ≤ (d+1)/d`. -/
lemma sl1_colSum {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ) (y : V) :
    ∑ x, greenLen G d l x y ≤ ((d : ℝ) + 1) / d := by
  calc ∑ x, greenLen G d l x y ≤ ∑ x, ((d : ℝ) + 1) / d * Ssurv G d l y x :=
        Finset.sum_le_sum fun x _ => sl1_greenLen_le_Ssurv G hd l x y
    _ = ((d : ℝ) + 1) / d * survLen G d y (l + 1) := by
        rw [← Finset.mul_sum, sum_Ssurv (G := G) (d := d) l y]
    _ ≤ ((d : ℝ) + 1) / d * 1 :=
        mul_le_mul_of_nonneg_left (survLen_le_one (G := G) hd hdeg y (l + 1)) (by positivity)
    _ = ((d : ℝ) + 1) / d := mul_one _

end sl1

/-- `Σ_{l<n} (1+l)^{-4} ≤ 2 − 2/(n+1)` (telescoping: `(1+l)^{-4} ≤ 2/((l+1)(l+2))`). -/
lemma sl1_sum_inv_pow_four_le (n : ℕ) :
    ∑ l ∈ range n, (((1 : ℝ) + l) ^ 4)⁻¹ ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hstep : (((1 : ℝ) + n) ^ 4)⁻¹ ≤ 2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have e : 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1 + 1) =
          1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) := by
        field_simp
        ring
      rw [e, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [pow_nonneg hx 3, pow_nonneg hx 4, sq_nonneg (n : ℝ)]
    linarith

lemma sl1_sum_inv_pow_four_le_two (n : ℕ) : ∑ l ∈ range n, (((1 : ℝ) + l) ^ 4)⁻¹ ≤ 2 := by
  have h := sl1_sum_inv_pow_four_le n
  have : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **[SL1]** (proof of the frozen node `sop_l1`). transport.md §2: "`‖𝒮W‖₁ ≤ C‖W‖₁` by
reversal." With `C = 2(d+1)/d`. -/
theorem sop_l1_proof {d : ℕ} (hd : 2 ≤ d) : SL1Stmt d := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨2 * (((d : ℝ) + 1) / d), by positivity, fun V _ _ G _ hdeg W hW => ?_⟩
  set c : ℕ → ℝ := fun l => (((1 : ℝ) + l) ^ 4)⁻¹ with hcdef
  have hc0 : ∀ l, 0 ≤ c l := fun l => by rw [hcdef]; positivity
  calc ∑ x, Sop G d W x
      = ∑ l ∈ range (Fintype.card V), c l * ∑ y, (∑ x, greenLen G d l x y) * W y := by
        unfold Sop
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
    _ ≤ ∑ l ∈ range (Fintype.card V), c l * (((d : ℝ) + 1) / d * ∑ y, W y) := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hc0 l)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (sl1_colSum G hd1 hdeg l y) (hW y)
    _ = (∑ l ∈ range (Fintype.card V), c l) * (((d : ℝ) + 1) / d * ∑ y, W y) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (((d : ℝ) + 1) / d * ∑ y, W y) :=
        mul_le_mul_of_nonneg_right (sl1_sum_inv_pow_four_le_two _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hW y))
    _ = 2 * (((d : ℝ) + 1) / d) * ∑ x, W x := by ring

end SCTransport
end CritFPTAS
