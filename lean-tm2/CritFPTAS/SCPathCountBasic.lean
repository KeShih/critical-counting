import CritFPTAS.SCPathCountDefs
import CritFPTAS.SCTransportBasic

/-!
# PATHCOUNT-N1 (obligation `sctransport`): proved helper lemmas in a sorry-free module

Design report: `formalization/reports/SCTRANSPORT-design.md` §13 (statement review, round 1). This
module is **sorry-free**. It holds the proved PATHCOUNT-N1 lemmas that the provers of the open
(N1) nodes may import, moved here verbatim (statements and proofs unchanged) from `SCPathCount.lean`,
which imports the open nodes:

* nonnegativity: `Tlen_nonneg`, `Ttot_nonneg`, `pairLen_nonneg`, `pairDisc_nonneg`, `Lfail_nonneg`,
  `lCharge_nonneg`, `Jalt_nonneg`, `jCharge_nonneg`, and `sum_P_le_setA`;
* `pc_cycle` (`1 + Σ_A D` is a path cost, from `pc_charge` of `SCTransportBasic` and the root
  WALKS-14 bound `green_cycle_bound`);
* `pairLen_eq_zero` (`Σ_{a≠b} T_{ab,l} = 0` for `l ≥ n`).

All of this is AI work; nothing here is human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

section nonneg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma Tlen_nonneg (P : List V) (a b : Label V) (l : ℕ) : 0 ≤ Tlen G d P a b l := by
  unfold Tlen
  split
  · exact Finset.sum_nonneg fun π _ => wd_nonneg d π
  · exact le_rfl

lemma Ttot_nonneg (P : List V) (a b : Label V) : 0 ≤ Ttot G d P a b := by
  unfold Ttot
  split
  · exact Finset.sum_nonneg fun π _ => wd_nonneg d π
  · exact le_rfl

lemma pairLen_nonneg (P : List V) (l : ℕ) : 0 ≤ pairLen G d P l :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Tlen_nonneg P a b l

lemma pairDisc_nonneg (η : ℝ) (P : List V) : 0 ≤ pairDisc G d η P :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (Real.exp_pos _).le (Ttot_nonneg P a b)

lemma Lfail_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (τ : List V) (s : ℕ) :
    0 ≤ Lfail G d τ s := by
  unfold Lfail
  split
  · rename_i a _
    exact Finset.sum_nonneg fun l hl =>
      div_nonneg (disp_nonneg a hd hdeg (mem_sufCls.1 (Finset.mem_filter.1 hl).1).1)
        (liveWt_nonneg d τ)
  · exact le_rfl

lemma lCharge_nonneg (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) :
    0 ≤ lCharge G d P :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (by positivity) (Lfail_nonneg hd hdeg _ s)

lemma Jalt_nonneg (P : List V) (a s : ℕ) : 0 ≤ Jalt G d P a s := by
  unfold Jalt
  split
  · exact Finset.sum_nonneg fun π _ => wd_nonneg d π
  · exact le_rfl

lemma jCharge_nonneg (η : ℝ) (P : List V) : 0 ≤ jCharge G d η P :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun a _ => Jalt_nonneg P a s)

lemma sum_P_le_setA (P : List V) :
    ∑ x ∈ P.toFinset, cycleSum G d x ≤ ∑ x ∈ setA G P, cycleSum G d x :=
  Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun x _ _ => SCPos0.cycleSum_nonneg G d x

end nonneg

/-- The charge path cost `1 + Σ_{v ∈ A} D(v)` (`D = cycleSum`), from `pc_charge` and WALKS-14. -/
theorem pc_cycle {d : ℕ} (hd : 2 ≤ d) :
    IsPathCost d (fun _ _ _ G _ P => 1 + ∑ v ∈ setA G P, cycleSum G d v) := by
  obtain ⟨CD, hCD⟩ := green_cycle_bound hd
  exact pc_charge hd CD (fun _ _ _ G _ => cycleSum G d)
    (fun _ _ _ G _ _ v => SCPos0.cycleSum_nonneg G d v) (fun V _ _ G _ hdeg x => hCD V G hdeg x)

/-- Simple paths have at most `n - 1` edges: `T_{ab,l} = 0`, hence `Σ_{a≠b} T_{ab,l} = 0`, for
`l ≥ n`. -/
lemma pairLen_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (P : List V) {l : ℕ} (hl : Fintype.card V ≤ l) :
    pairLen G d P l = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  unfold Tlen
  split
  · refine Finset.sum_eq_zero fun π hπ => ?_
    exfalso
    obtain ⟨hπ1, hπ2, -⟩ := Finset.mem_filter.1 hπ
    have hnd := (mem_pl.1 hπ1).2.2.1
    have := hnd.length_le_card
    omega
  · rfl

end SCPathCount
end CritFPTAS
