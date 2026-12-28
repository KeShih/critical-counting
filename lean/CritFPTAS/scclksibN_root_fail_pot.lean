import CritFPTAS.SCClkSibBasic
import CritFPTAS.scclkrowsFinal
import CritFPTAS.sngreenFinal

/-!
# scclksib node `root_fail_pot` ([C4A-POT]): proof (sorry-free)

Frozen statement: `SCClkSibNodes.lean` (`N.root_fail_pot`), conclusion `RootFailPotStmt d`
(`SCClkSibDefs.lean` §6). No `may_assume` hypotheses.

Source (exterior.tex Lemma `rootcost`, (rootfailure) "`Σ_{i∈X,x} G_{≤w}(i,x)b_l(x) ≤
C(w+1)(l+1)Z` … For the single pivot or changing exterior of Theorem `covpair`, the left sides so
restricted have the same bounds in `‖·‖_G` or `‖·‖_*` respectively, with `Z` replaced by one";
proof: "`b_l ≤ C Gr_{≤l}(m+c_G)`, `‖Gr m‖_∞ ≤ C` … Thus (splice) and (bubble) give
`‖Gr_{≤w} b_l‖_G ≤ C(w+1)(l+1)`. Neighbor comparison … prove all versions of (rootfailure)";
clocks.md §11 "The first estimate of (C4) holds as stated in this norm").

## Proof

This is the `hpot` step of the root proof of `SCClkRows.NP.rootFailCur_unifRem`
(`scclkrowsN_rootFailCur_unifRem.lean`), with `P.GS` replaced by an arbitrary graph `G` of maximum
degree `≤ d+1` and `P.GS.neighborFinset v` written as `univ.filter (G.Adj v)`
(`root_fail_pot_filter_eq`). With `f(v) = Σ_{i ~ v} g(i)`, `g(i) = Σ_x G_{≤w}(i,x) b_h(x) ≥ 0`, for
every `a`:
* neighbour comparison (`SCGreen.nbr_bound` via `SCClkRows.NP.rootFailCur_unifRem_nbrPot`):
  `Σ_y G(a,y) f(y) ≤ C₁(d+1) Σ_i G(a,i) g(i)`;
* splice (`SCGreen.splice_bound` via `SCClkRows.NP.rootFailCur_unifRem_splicePot`):
  `Σ_i G(a,i) g(i) ≤ C₂(w+1) Σ_x G(a,x) b_h(x)`;
* `SCClkRows.N.bFail_le`: `b_h(x) ≤ C₃ Σ_z G_{≤h}(x,z)(m(z)+D(z))`, the splice again (`C₂(h+1)`),
  `SCGreen.green_miss_le` (`Σ_z G(a,z) m(z) ≤ 2`) and `green_cycle_bound` (`Σ_z G(a,z) D(z) ≤ C₄`).
The constant `C = C₁(d+1) C₂ C₃ C₂ (2 + max C₄ 0)` is chosen before the graph (P16).

Reused (root, exact names): `SCClkRows.NP.rootFailCur_unifRem_splicePot`,
`SCClkRows.NP.rootFailCur_unifRem_nbrPot`, `SCClkRows.NP.rootFailCur_unifRem_bFail_nonneg`,
`SCGreen.nbr_bound`, `SCGreen.splice_bound` (`sngreenFinal`), `SCClkRows.N.bFail_le`
(`scclkrowsFinal`), `green_cycle_bound` (`ScaleLocal`), `SCGreen.green_miss_le`,
`SCGreen.missFrac_nonneg`, `bdc_cycleSum_nonneg`, `SCGreen.greenLe_nonneg`, `Walks.greenFn_nonneg`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph

/-- The neighbour finset written as a filter (the form of `RootFailPotStmt`). -/
theorem root_fail_pot_filter_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : univ.filter (G.Adj v) = G.neighborFinset v := by
  ext i
  simp

/-- **[C4A-POT] (review P2)** the single-pivot potential-norm form of (rootfailure) (exterior.tex
Lemma `rootcost`: "For the single pivot or changing exterior of Theorem `covpair`, the left sides so
restricted have the same bounds in `‖·‖_G` or `‖·‖_*` respectively, with `Z` replaced by one"; proof:
"`b_l ≤ C Gr_{≤l}(m+c_G)`, `‖Gr m‖_∞ ≤ C` … Thus (splice) and (bubble) give
`‖Gr_{≤w} b_l‖_G ≤ C(w+1)(l+1)`. Neighbor comparison … prove all versions of (rootfailure)";
clocks.md §11 "The first estimate of (C4) holds as stated in this norm"). -/
theorem root_fail_pot {d : ℕ} (hd : 2 ≤ d) : RootFailPotStmt d := by
  obtain ⟨C1, hC1, hnbr⟩ := SCGreen.nbr_bound.{0} hd
  obtain ⟨C2, hC2, hspl⟩ := SCGreen.splice_bound.{0} hd
  obtain ⟨C3, hC3, hb⟩ := SCClkRows.N.bFail_le hd
  obtain ⟨C4, hcyc⟩ := green_cycle_bound hd
  have hC4 : 0 ≤ max C4 0 := le_max_right _ _
  have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  refine ⟨C1 * ((d : ℝ) + 1) * C2 * C3 * C2 * (2 + max C4 0), ?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 + max C4 0 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1 hd1) hC2) hC3) hC2) this
  intro V _ _ G _ hdeg w h
  simp_rw [root_fail_pot_filter_eq G]
  have hspl' := hspl V G hdeg
  -- the failure probabilities and their `G_{≤w}`-smoothing from the roots
  have hbF0 : ∀ x, 0 ≤ SCClkRows.bFail G d h x :=
    SCClkRows.NP.rootFailCur_unifRem_bFail_nonneg G (by omega) hdeg h
  have hg0 : ∀ i, 0 ≤ ∑ x, SCGreen.greenLe G d w i x * SCClkRows.bFail G d h x := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) (hbF0 x)
  -- `m + D ≥ 0`
  have hmD0 : ∀ z, 0 ≤ SCGreen.missFrac G d z + cycleSum G d z := fun z =>
    add_nonneg (SCGreen.missFrac_nonneg G d hdeg z) (bdc_cycleSum_nonneg G d z)
  -- potential norm of `b_h`: `Σ_x G(a,x) b_h(x) ≤ C₃ C₂ (h+1) (2 + C₄)`
  have hbpot : ∀ a, ∑ x, Walks.greenFn G d a x * SCClkRows.bFail G d h x ≤
      C3 * (C2 * ((h : ℝ) + 1) * (2 + max C4 0)) := by
    intro a
    have hmD : ∑ z, Walks.greenFn G d a z *
        (SCGreen.missFrac G d z + cycleSum G d z) ≤ 2 + max C4 0 := by
      have e : ∑ z, Walks.greenFn G d a z *
          (SCGreen.missFrac G d z + cycleSum G d z) =
          ∑ z, Walks.greenFn G d a z * SCGreen.missFrac G d z +
            ∑ z, Walks.greenFn G d a z * cycleSum G d z := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e]
      have h1 := SCGreen.green_miss_le (G := G) (d := d) (by omega) hdeg a
      have h2 := hcyc V G hdeg a
      have h3 : C4 ≤ max C4 0 := le_max_left _ _
      linarith
    calc ∑ x, Walks.greenFn G d a x * SCClkRows.bFail G d h x
        ≤ ∑ x, Walks.greenFn G d a x * (C3 * ∑ z, SCGreen.greenLe G d h x z *
            (SCGreen.missFrac G d z + cycleSum G d z)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb V G hdeg h x)
            (Walks.greenFn_nonneg _ _ _ _)
      _ = C3 * ∑ x, Walks.greenFn G d a x * ∑ z, SCGreen.greenLe G d h x z *
            (SCGreen.missFrac G d z + cycleSum G d z) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ C3 * (C2 * ((h : ℝ) + 1) * ∑ z, Walks.greenFn G d a z *
            (SCGreen.missFrac G d z + cycleSum G d z)) :=
          mul_le_mul_of_nonneg_left
            (SCClkRows.NP.rootFailCur_unifRem_splicePot G hC2 hspl' _ hmD0 h a) hC3
      _ ≤ C3 * (C2 * ((h : ℝ) + 1) * (2 + max C4 0)) := by
          have hh1 : (0 : ℝ) ≤ (h : ℝ) + 1 := by positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmD (mul_nonneg hC2 hh1)) hC3
  -- `‖f‖_G ≤ C(w+1)(h+1)`
  intro a
  have hw1 : (0 : ℝ) ≤ (w : ℝ) + 1 := by positivity
  calc ∑ y, Walks.greenFn G d a y * ∑ i ∈ G.neighborFinset y,
        ∑ x, SCGreen.greenLe G d w i x * SCClkRows.bFail G d h x
      ≤ C1 * ((d : ℝ) + 1) * ∑ i, Walks.greenFn G d a i *
          ∑ x, SCGreen.greenLe G d w i x * SCClkRows.bFail G d h x :=
        SCClkRows.NP.rootFailCur_unifRem_nbrPot G hC1 hdeg (hnbr V G hdeg) _ hg0 a
    _ ≤ C1 * ((d : ℝ) + 1) * (C2 * ((w : ℝ) + 1) *
          ∑ x, Walks.greenFn G d a x * SCClkRows.bFail G d h x) :=
        mul_le_mul_of_nonneg_left
          (SCClkRows.NP.rootFailCur_unifRem_splicePot G hC2 hspl' _ hbF0 w a)
          (mul_nonneg hC1 hd1)
    _ ≤ C1 * ((d : ℝ) + 1) * (C2 * ((w : ℝ) + 1) *
          (C3 * (C2 * ((h : ℝ) + 1) * (2 + max C4 0)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbpot a) (mul_nonneg hC2 hw1))
          (mul_nonneg hC1 hd1)
    _ = C1 * ((d : ℝ) + 1) * C2 * C3 * C2 * (2 + max C4 0) * ((w : ℝ) + 1) *
          ((h : ℝ) + 1) := by ring

/-- The node under the name used by the workflow task (same type as `root_fail_pot`). -/
theorem root_fail_pot_proof {d : ℕ} (hd : 2 ≤ d) : RootFailPotStmt d :=
  root_fail_pot hd

end NP
end SCClkSib
end CritFPTAS
