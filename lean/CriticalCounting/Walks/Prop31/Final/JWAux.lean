import CriticalCounting.Walks.Prop31.Final.JCore

/-!
# Walks Prop 3.1, lane L18-J: auxiliary facts for the weighted join (I7(b))

Paper (*Critical Ising and hard-core counting by compressing walks*, §8 "Joining two paths",
tex 690–692, and §9.3 "The two return terms"):

> One may multiply the split sum by any common nonnegative function of the joined word.

## Contents
* `ret_node_le`: at a retained outer prefix the calibrated node is bounded by the multiplier constant
  times L15's concrete `UfC` (L9's `Uf`) with the common prior `V ∖ (S_p ∖ D₀)`.
* `sum_mu_prefTree_le`: `Σ_{p ∈ prefTree} µ(p) ≤ |V|`.
* `bad_goodIC_mass`: `Σ_{p ∈ prefTree, ¬ GoodIC} µ(p) ≤ |V| e^{-L⁴}` (L15 `badP_le`).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **The node at a retained prefix**, multiplier removed, in L15's `UfC` form. -/
lemma ret_node_le (hd : 2 ≤ d) (P : PortNumbering G d) {Sst : Finset V} {m : ℕ}
    {ℓ : Fin m → ℕ} {σw : Fin m → Dart V d} {qw : Fin m → V}
    {ρ : Anova.PW (fun j => Word d (ℓ j))} {α S Vb β : ℝ} {sl : ℕ} (hα : 0 < α)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S sl Vb β) (hS : 0 ≤ S) {st : HState V d} {u₀ : V}
    (hdir : DirStart P Sst st u₀) {D₀ : Finset V} (hqD : ∀ j, qw j ∈ D₀)
    (hD₀ : AccLe G d Sst (indS D₀) (Vb + 2 * S)) {y : V} {ι : Fin (d + 1)} {u : V}
    (hyu : P.nbr y ι = some u) (huD : u ∈ D₀) (hloc : ∀ z, AccLe G d Sst (Geom.nbW G [z]) S)
    (hβ0 : 0 ≤ β) (sg : Sgn) {κ₀ b : ℝ} (hκ : 0 ≤ κ₀) (hκ1 : κ₀ ≤ 1) (hb : 1 ≤ b)
    (hβb : β ≤ 1 / (8 * b)) (u0 : Asg (Supp ρ) → ℂ) {p : Pref d} (hp : p ∈ prefTree P st)
    (hR : RetS P Sst st S p) :
    nrm2 (rhoS ρ) sl (lift (rhoS ρ) α sl sg (nodeW G d κ₀ b (pEnd P st p)
      (fun a => (pSet P st p \ D₀) \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) (some y)) u0) ≤
      calK b * Concrete8.UfC P (sysOf P Sst ℓ σw qw ρ).Dw ⟨Sst.erase u, y, ι⟩ (rhoS ρ) α sl sg
        u0 (univ \ Join.resSet P st D₀ p) (Join.vx P st p) := by
  have hρ := rhoS_pos ρ
  have hl := live_of_mem_prefTree P hp
  have hstS : st.S ⊆ Sst := by rw [hdir.2.2]; exact erase_subset _ _
  set Dw := (sysOf P Sst ℓ σw qw ρ).Dw
  set R := pSet P st p \ D₀ with hRdef
  have hN : NodeIn P Sst qw R (some (y, ι)) (S + (Vb + 2 * S)) := {
    sub := sdiff_subset.trans ((pSet_subset P st p).trans hstS)
    q := fun j hj => (mem_sdiff.1 hj).2 (hqD j)
    pred := fun b' hb' _ => by
      cases hb'
      exact ⟨u, hyu, fun h => (mem_sdiff.1 h).2 huD⟩
    cost := by
      refine (hR.add hD₀).mono (fun z => ?_) le_rfl
      refine (indS_mono (D' := (Sst \ pSet P st p) ∪ D₀) (fun w hw => ?_) z).trans
        (indS_union_le _ _ z)
      simp only [hRdef, mem_sdiff, mem_union] at hw ⊢
      tauto }
  have hv : AccLe G d Sst (indS {pEnd P st p}) S :=
    (hloc (pEnd P st p)).mono (fun z => indS_single_le_nbW _ z) le_rfl
  have hNC := hN.nclose σw ρ hd hT hα hβ0 sg (pEnd P st p) hv hS (by linarith)
  have hmul := nrm2_nodeW_le_mul hρ sl hα sg hd hκ hκ1 hb hβb (pEnd P st p)
    (fun a => R \ Asg.U Dw a) (some y) hNC.1 hNC.2 u0
  refine hmul.trans (le_of_eq ?_)
  congr 1
  have hsub : (Join.stOf P st p.1 p.2).S ⊆ Sst := (Join.stOf_sub hl).trans hstS
  unfold Join.resSet
  rw [Concrete8.UfC_eq_res P Dw (rhoS ρ) α sl sg u0 hsub huD, ← pEnd_eq_vx P hl,
    ← pSet_eq_stOf P hl]
  have e : (fun a => (angO G d ((R \ Asg.U Dw a).erase (pEnd P st p)) (some y) : ℂ) -
      (angO G d (R \ Asg.U Dw a) (some y) : ℂ)) =
      (fun a' => (hcAngle G (lamC d) ((R \ Asg.U Dw a').erase (pEnd P st p)) y : ℂ)) -
      (fun a' => (hcAngle G (lamC d) (R \ Asg.U Dw a') y : ℂ)) := rfl
  rw [e, lift_sub]
  rfl

/-- `Σ_{p ∈ prefTree} µ(p) ≤ |V|`. -/
lemma sum_mu_prefTree_le (P : PortNumbering G d) {st : HState V d} (hst : P.Good st) :
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 ≤ Fintype.card V := by
  have h := Concrete8.sum_prefTree_eq P hst (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  exact Join.sum_tree_wt_le

/-- **Bad outer prefixes** (L15 `badP_le`, `c₀ = 1`) in `prefTree`/`Hist.mu` form. -/
lemma bad_goodIC_mass (hd : 2 ≤ d) (P : PortNumbering G d) (hinj : PortInj P)
    {Sst : Finset V} {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀) {S L : ℝ}
    (hthr : Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) :
    ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
      (if Concrete8.GoodIC G d Sst S (Join.vlist P st p.1 p.2).reverse then 0 else 1) ≤
      Fintype.card V * Real.exp (-(1 * L ^ 4)) := by
  rw [Concrete8.sum_prefTree_eq P hdir.1]
  obtain ⟨S₀, x, ι⟩ := st
  have hSe : S₀ = Sst.erase u₀ := hdir.2.2
  have hx : x ∈ Sst := by
    have := hdir.1.1; simp only [hSe] at this; exact mem_of_mem_erase this
  have hS₀ : S₀ ⊆ Sst := by rw [hSe]; exact erase_subset _ _
  have hqS : u₀ ∉ S₀ := by rw [hSe]; exact notMem_erase _ _
  have hbad := Concrete8.badP_le hd P hinj (S₀ := S₀) (Sst := Sst) (x := x) (ι := ι)
    hdir.2.1 hqS hS₀ hx hthr hL zero_le_one
  refine le_trans (le_of_eq ?_) hbad
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

end CriticalCounting.Walks.Prop31.Final
