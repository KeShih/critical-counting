import CritFPTAS.SCClkSibDefs
import CritFPTAS.sngreenFinal
import CritFPTAS.ScaleLocal

/-!
# scclksib node `root_contact_pot` ([C4B-POT]): proof (sorry-free)

Frozen statement: `SCClkSibNodes.lean` (`N.root_contact_pot`), conclusion `RootContactPotStmt d`
(`SCClkSibDefs.lean` §6). `may_assume`: `sib_cycle` (`H_cyc : SibCycleStmt d`, taken verbatim as an
explicit hypothesis; only its first conjunct, (rootcycle), is used).

Source (exterior.tex Lemma `rootcost`): "For (rootcontact) splice in `H` first, at cost at most
`C(l+1)`, leaving simple paths between distinct roots of length at most `w+l` … For a single pivot
`v`, adjoining the two edges gives `Gr^{G−v}(i,i') ≤ d²c_G(v)` for distinct neighbors. Use
(bubble)"; clocks.md §11 "For the second, splice and bound every `G^H(i,j)` between distinct roots
by `d²D(v)` after adding the two edges to `v`. This proves that estimate".

Proof. Fix `v`, `H = restr G (univ.erase v)` (degree `≤ d+1` by `restr_le`,
`SimpleGraph.degree_le_of_le`), `F = N(v)`.
* Inner sum: `Σ_x G^H_{≤w}(i,x) G^H_{≤h}(x,y) ≤ C_s(min(w,h)+1) G^H_{≤w+h}(i,y)`
  (`SCGreen.splice_bound` on `H`), then `G^H_{≤w+h} ≤ G^H` (`SCGreen.greenLe_le_greenFn`) and
  (rootcycle) `G^H(i,y) ≤ C_c c_G(v)` for `i ≠ y ∈ N(v)` (`H_cyc.1`).
* At most `|N(v)|² ≤ (d+1)²` pairs (`card_neighborFinset_eq_degree`, `neighborFinset_eq_filter`).
* Potential norm: `Σ_v G(x,v) c_G(v) ≤ C_D` (`green_cycle_bound`, WALKS-14).
* `min(w,h)+1 ≤ (w+h+2)²`.
The constant is `C = (d+1)² · C_s · C_c · max(C_D, 0)`, fixed before the graph and `w, h`.

Reused (root): `SCGreen.splice_bound` (sngreenFinal), `SCGreen.greenLe_le_greenFn` (SCGreenDefs),
`green_cycle_bound` (ScaleLocal), `Walks.greenFn_nonneg`,
`Walks.greenTail_nonneg` (WalksDefs), `restr`, `restr_le`, `PotLe` (SCClkRowsDefs); Mathlib
`SimpleGraph.degree_le_of_le`, `card_neighborFinset_eq_degree`, `neighborFinset_eq_filter`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph SCClkRows

/-- `c_G(v) ≥ 0`. -/
theorem rcp_cycleSum_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (v : V) : 0 ≤ cycleSum G d v := by
  unfold cycleSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => ?_)
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Walks.greenTail_nonneg G d 2 u v)

/-- `|N(v)| ≤ d+1` as a real number. -/
theorem rcp_card_nbr_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (v : V) :
    (((univ.filter (G.Adj v)).card : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
  have h : (univ.filter (G.Adj v)).card = G.degree v := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rw [h]
  exact_mod_cast hdeg v

/-- `min(w,h) + 1 ≤ (w+h+2)²`. -/
theorem rcp_min_le (w h : ℕ) : (((min w h : ℕ) : ℝ) + 1) ≤ ((w : ℝ) + h + 2) ^ 2 := by
  have h1 : ((min w h : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast min_le_left w h
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith

/-- **Pointwise bound** at one pivot `v`: the (rootcontact) sum restricted to the roots adjacent
to `v` is at most `(d+1)² C_s C_c (min(w,h)+1) c_G(v)`. -/
theorem rcp_pointwise {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {Cs Cc : ℝ} (hCs0 : 0 ≤ Cs)
    (hCc0 : 0 ≤ Cc)
    (hCs : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (w h : ℕ) (x y : V),
        ∑ v, SCGreen.greenLe G d w x v * SCGreen.greenLe G d h v y ≤
          Cs * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe G d (w + h) x y)
    (hCc : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v i i' : V), i ≠ i' → G.Adj v i → G.Adj v i' →
        Walks.greenFn (restr G (univ.erase v)) d i i' ≤ Cc * cycleSum G d v)
    (w h : ℕ) (v : V) :
    (∑ i ∈ univ.filter (G.Adj v), ∑ x,
        SCGreen.greenLe (restr G (univ.erase v)) d w i x *
          ∑ y ∈ (univ.filter (G.Adj v)).erase i,
            SCGreen.greenLe (restr G (univ.erase v)) d h x y) ≤
      ((d : ℝ) + 1) ^ 2 * Cs * Cc * (((min w h : ℕ) : ℝ) + 1) * cycleSum G d v := by
  set H := restr G (univ.erase v) with hHdef
  set F := univ.filter (G.Adj v) with hFdef
  set K : ℝ := Cs * (((min w h : ℕ) : ℝ) + 1) * (Cc * cycleSum G d v) with hKdef
  have hc0 : 0 ≤ cycleSum G d v := rcp_cycleSum_nonneg G d v
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hdegH : ∀ u, H.degree u ≤ d + 1 := fun u =>
    le_trans (SimpleGraph.degree_le_of_le (restr_le G _)) (hdeg u)
  have hterm : ∀ i ∈ F, ∀ y ∈ F.erase i,
      ∑ x, SCGreen.greenLe H d w i x * SCGreen.greenLe H d h x y ≤ K := by
    intro i hi y hy
    have hi' : G.Adj v i := (mem_filter.1 hi).2
    have hy' := mem_erase.1 hy
    have hyA : G.Adj v y := (mem_filter.1 hy'.2).2
    refine le_trans (hCs V H hdegH w h i y) ?_
    have hm : 0 ≤ Cs * (((min w h : ℕ) : ℝ) + 1) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hm
    exact le_trans (SCGreen.greenLe_le_greenFn H d _ i y)
      (hCc V G v i y (Ne.symm hy'.1) hi' hyA)
  have hcard := rcp_card_nbr_le hdeg v
  rw [← hFdef] at hcard
  have hcard0 : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
  calc (∑ i ∈ F, ∑ x, SCGreen.greenLe H d w i x * ∑ y ∈ F.erase i, SCGreen.greenLe H d h x y)
      = ∑ i ∈ F, ∑ y ∈ F.erase i, ∑ x, SCGreen.greenLe H d w i x * SCGreen.greenLe H d h x y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ i ∈ F, ∑ _y ∈ F.erase i, K :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun y hy => hterm i hi y hy
    _ ≤ ∑ _i ∈ F, ∑ _y ∈ F, K :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i F) fun _ _ _ => hK0
    _ = (F.card : ℝ) * ((F.card : ℝ) * K) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * K) := by
        have h1 : (F.card : ℝ) * K ≤ ((d : ℝ) + 1) * K := mul_le_mul_of_nonneg_right hcard hK0
        have h2 : 0 ≤ ((d : ℝ) + 1) * K := by positivity
        calc (F.card : ℝ) * ((F.card : ℝ) * K) ≤ (F.card : ℝ) * (((d : ℝ) + 1) * K) :=
              mul_le_mul_of_nonneg_left h1 hcard0
          _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * K) := mul_le_mul_of_nonneg_right hcard h2
    _ = ((d : ℝ) + 1) ^ 2 * Cs * Cc * (((min w h : ℕ) : ℝ) + 1) * cycleSum G d v := by
        rw [hKdef]; ring

/-- **[C4B-POT]** (frozen `N.root_contact_pot`; signature verbatim, `may_assume` `sib_cycle` as the
explicit hypothesis `H_cyc`). -/
theorem root_contact_pot_proof {d : ℕ} (hd : 2 ≤ d) (H_cyc : SibCycleStmt d) :
    RootContactPotStmt d := by
  obtain ⟨Cs, hCs0, hCs⟩ := SCGreen.splice_bound.{0} (d := d) hd
  obtain ⟨⟨Cc, hCc0, hCc⟩, -⟩ := H_cyc
  obtain ⟨CD, hCD⟩ := green_cycle_bound (d := d) hd
  have hCD0 : (0 : ℝ) ≤ max CD 0 := le_max_right _ _
  refine ⟨((d : ℝ) + 1) ^ 2 * Cs * Cc * max CD 0, by positivity, ?_⟩
  intro V _ _ G _ hdeg w h x
  set K : ℝ := ((d : ℝ) + 1) ^ 2 * Cs * Cc * (((min w h : ℕ) : ℝ) + 1) with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hpt := rcp_pointwise hdeg hCs0 hCc0 hCs hCc w h
  calc (∑ y, Walks.greenFn G d x y * (∑ i ∈ univ.filter (G.Adj y), ∑ x,
          SCGreen.greenLe (restr G (univ.erase y)) d w i x *
            ∑ y' ∈ (univ.filter (G.Adj y)).erase i,
              SCGreen.greenLe (restr G (univ.erase y)) d h x y'))
      ≤ ∑ y, Walks.greenFn G d x y * (K * cycleSum G d y) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpt y) (Walks.greenFn_nonneg G d x y)
    _ = K * ∑ y, Walks.greenFn G d x y * cycleSum G d y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ K * max CD 0 :=
        mul_le_mul_of_nonneg_left ((hCD V G hdeg x).trans (le_max_left _ _)) hK0
    _ ≤ ((d : ℝ) + 1) ^ 2 * Cs * Cc * max CD 0 * ((w : ℝ) + h + 2) ^ 2 := by
        have hm := rcp_min_le w h
        have h0 : 0 ≤ ((d : ℝ) + 1) ^ 2 * Cs * Cc * max CD 0 := by positivity
        calc K * max CD 0 = ((d : ℝ) + 1) ^ 2 * Cs * Cc * max CD 0 * (((min w h : ℕ) : ℝ) + 1) := by
              rw [hKdef]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hm h0

/-- **[C4B-POT]** under the plan's node name `NP.root_contact_pot` (report §12.1; same signature as
the frozen `N.root_contact_pot`). -/
theorem root_contact_pot {d : ℕ} (hd : 2 ≤ d) (H_cyc : SibCycleStmt d) :
    RootContactPotStmt d :=
  root_contact_pot_proof hd H_cyc

end NP
end SCClkSib
end CritFPTAS
