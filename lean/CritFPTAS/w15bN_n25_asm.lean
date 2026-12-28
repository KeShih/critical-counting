import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help

/-!
# WALKS-15 (T2), node N25_ASM: (25) from RESTART, JUMP and (29)

Source: `proof/walks.md` line 320 ("The upward jump of `Y` at any arrival `X_j` is bounded by a
constant. … Starting at `Y(P_0)=0`, restart each time the value first exceeds its value at the
previous restart by `2C_d`. … At each restart the conditional probability of another one is at
most `1/2` and the overshoot is bounded. This proves (25)."). Frozen statement: `N25Stmt`
(`WalksT2Stmts.lean`, the frozen type of `t2_n25`), template `n25_asm_node` (`WalksT2Sub.lean`).

## Proof

Put `Y σ := earY G d σ.reverse`. It is a sum of squares over powers of two, hence `Y ≥ 0`
(`w15bN25_earY_nonneg`), and `Y [a] = 0` because the only row of `[a]` asks for an ear ending in
`[a].drop 1 = []` (`w15bN25_earY_singleton`). From JUMP take `J`, from (29) take `C₂₉`; put
`J' = max J 0`, `C' = max C₂₉ 0` (the (29) bound transfers since `liveWt ≥ 0`). RESTART at
`(C', J')` gives `c, K`; instantiated at `d` (`1 ≤ d` from `2 ≤ d`), the graph, the start `a` and
`Y`, its conclusion is literally the body of `N25Stmt`.

## Reused (exact names)

`Walks.liveWt_nonneg` (`WalksModel.lean`); the proof of `Walks.earY_nonneg` (`WalksT2.lean`, not
importable here) is reproduced verbatim as `w15bN25_earY_nonneg`.

No hypotheses beyond the template's (`RestartStmt`, `JumpStmt d`, `Incr29Stmt d`); standard axioms
only.
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

section aux

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `Y(P) ≥ 0`: a sum of squares divided by powers of two (verbatim proof of `Walks.earY_nonneg`
of `WalksT2.lean`). -/
lemma w15bN25_earY_nonneg (P : List V) : 0 ≤ earY G d P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (by positivity)

/-- `Y([a]) = 0`: the one-vertex path has no later sites, so every ear row is empty. -/
lemma w15bN25_earY_singleton (a : V) : earY G d [a] = 0 := by
  unfold earY
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h0 : earFwd G d [a] i ([a].get i) (2 ^ j) = 0 := by
    unfold earFwd
    refine Finset.sum_eq_zero fun γ hγ => ?_
    exfalso
    have hmem := (Finset.mem_filter.1 hγ).2.2.2.2.1
    simp at hmem
  rw [h0]; simp

end aux

/-- **(25) = RESTART(JUMP, (29))** (walks.md line 320: "This proves (25)."). Type: the template
`n25_asm_node` of `WalksT2Sub.lean`, verbatim. -/
theorem n25_asm_proof {d : ℕ} (hd : 2 ≤ d) (hR : RestartStmt) (hJ : JumpStmt d)
    (h29 : Incr29Stmt d) : N25Stmt d := by
  obtain ⟨J, hJ⟩ := hJ
  obtain ⟨C, hC⟩ := h29
  obtain ⟨c, K, hc, hRK⟩ := hR (max C 0) (max J 0) (le_max_right _ _) (le_max_right _ _)
  refine ⟨c, K, hc, ?_⟩
  intro V _ _ G _ hdeg a
  refine hRK d (by omega) V G hdeg a (fun σ => earY G d σ.reverse)
    (fun l => w15bN25_earY_nonneg G d _) ?_ ?_ ?_
  · show earY G d [a].reverse ≤ max J 0
    rw [List.reverse_singleton, w15bN25_earY_singleton]
    exact le_max_right _ _
  · intro τ hτ u hu
    exact (hJ V G hdeg a τ hτ u hu).trans (by linarith [le_max_left J 0])
  · intro τ hτ
    exact (hC V G hdeg a τ hτ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (liveWt_nonneg d τ))

/-- The template `n25_asm_node` of `WalksT2Sub.lean` (same name, same type). -/
theorem n25_asm_node {d : ℕ} (hd : 2 ≤ d) (hR : RestartStmt) (hJ : JumpStmt d)
    (h29 : Incr29Stmt d) : N25Stmt d :=
  n25_asm_proof hd hR hJ h29

end W15b
end Walks
end CritFPTAS

#print axioms CritFPTAS.Walks.W15b.n25_asm_proof
#print axioms CritFPTAS.Walks.W15b.n25_asm_node
