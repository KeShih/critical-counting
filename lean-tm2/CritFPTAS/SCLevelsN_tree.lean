import CritFPTAS.SCLevelsStmts
import CritFPTAS.SCCutsPreLemmas
import CritFPTAS.snprobFinal
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCCutsP2Final
import CritFPTAS.SCCutsPreFinal
import CritFPTAS.SCTransportFinal
import CritFPTAS.WalksCycleA

/-!
# SC-LEVELS node `tree`

Residual expansion from `K3Iface` (`proof/levels.md:71–94`).

State (2026-12-25 evening): **proved** (`tree_proof`).

* `(N7)`: the exact identity `tree_cut_repr'` (`S = Σ_z c_z D_z + ξ` on the support, `c_z = treeCz …`
  collected along the parent-first exposure `treeOrd T₂`, `ξ = E[t(T₁) | σ_a, σ_{B₂}] − t(T₂)`), with
  the subtree (K3) coefficients switched off when a frontier child is occupied.
* Coupling (`levels.md:86–92`): `tree_coupling` bounds every Doob coefficient `treeCoef` by
  `treeWt = Σ_{δ ⪰ γ} L(lab δ) ∏_{(γ,δ]} π`, from forced vacancy, the Doob split, the Markov swap
  `tree_condE_markov_swap` and the occupation bound `tree_msg_bound`
  (`π = 1/d + A/√height`, heat sandwich `tree_sand_all`); `tree_route_le` (`SCRP.rp_sqrt`) bounds
  the route products; `L` is the heat Lipschitz profile `treeLipW` (`tree_lip_fc`).
* `ξ`: `tree_xi_bound` (root occupation times root coefficient) and `tree_xi_N8`.
* `(N8)` assembly `tree_cz_N8`: the tree path through the last common ancestor is a simple path
  (`tree_lca_path`), so `nbMat ≥ d/(d+1) d^{-j}` (`tree_nbMat_lca`, `SCTransport.greenLen_le_nbMat`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open Finset Real

namespace CritFPTAS.SCLevels.N

open CritFPTAS CritFPTAS.SCLevels
open CritFPTAS.SCCutsPre (Cut)

/-- Conditioning an occupancy on a set containing its site is deterministic (`SCCutsPreDefs.lean:265`). -/
lemma condE_occ_self {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (B : Finset V) (x : V) (hx : x ∈ B) (σ : V → Bool) (hσ : 0 < μ σ) :
    SCCutsPre.condE μ B (SCCutsPre.occB x) σ = SCCutsPre.occB x σ := by
  let D := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  have hD : 0 < D := by
    calc
      0 < μ σ := hσ
      _ ≤ D := by
        have hs := Finset.single_le_sum
          (f := fun τ => if (∀ z ∈ B, τ z = σ z) then μ τ else 0)
          (s := (univ : Finset (V → Bool))) (fun τ _ => by
            split_ifs
            · exact hμ τ
            · exact le_rfl) (mem_univ σ)
        simpa [D] using hs
  have hnum : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0) =
      SCCutsPre.occB x σ * D := by
    change _ = SCCutsPre.occB x σ * ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro τ _
    split_ifs with hτ
    · have hτx : τ x = σ x := hτ x hx
      simp [SCCutsPre.occB, hτx, mul_comm]
    · simp
  unfold SCCutsPre.condE
  rw [hnum]
  exact mul_div_cancel_right₀ _ hD.ne'

/-- `(K3)` expands a nested change on the vacant fiber; the occupied fiber is carried by `ξ`
(`levels.md:86–94`). -/
lemma tree_residual_expansion {d : ℕ} (hd : 2 ≤ d) {K : ℕ} (hK3 : K3Iface d)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (T₁ T₂ : Cut V d) {ct C0 C1 : ℝ} (r : ℕ)
    (hOK : TreePairOK G d K ct C0 C1 r a T₁ T₂) :
    ∃ (cz : V → (V → Bool) → ℝ) (ξ : (V → Bool) → ℝ),
      (∀ σ, 0 < SCCutsPre.muC G d σ →
        nestS G d a T₁ T₂ σ = ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ) ∧
      (∀ z σ, cz z (SCProb.flipAt σ z) = cz z σ) := by
  rcases hOK with ⟨hadj, hcut1, hcut2, hgeo2, hshort, hbal1, hbal2, hwin1, hwin2⟩
  obtain ⟨C, hC0, hK⟩ := hK3 K 0 zero_lt_one
  obtain ⟨c2, hrep2, homit2, hbound2⟩ :=
    hK V G hdeg a (T₂.lab []) T₂ hadj hcut2 hgeo2 hbal2
  by_cases hc1 : SCCutsPre.IsCut G d (T₂.lab []) (some a) T₁
  · have hc1' : SCCutsPre.IsCut G d (T₁.lab []) (some a) T₁ := by rwa [hc1.root_lab]
    have hadj1 : G.Adj a (T₁.lab []) := hc1.root_lab ▸ hadj
    have hgeo1 : SCCutsPre.IsGeod d G (T₁.lab []) T₁ := by
      rw [hc1.root_lab]
      exact SCCutsPre.isGeod_of_shortening hshort hgeo2
    obtain ⟨c1, hrep1, homit1, hbound1⟩ :=
      hK V G hdeg a (T₁.lab []) T₁ hadj1 hc1' hgeo1 hbal1
    let cz : V → (V → Bool) → ℝ := fun z σ => if z = a then 0 else if σ a then 0 else c1 z σ - c2 z σ
    let ξ : (V → Bool) → ℝ := fun σ => if σ a then nestS G d a T₁ T₂ σ else 0
    refine ⟨cz, ξ, ?_, ?_⟩
    · intro σ hσ
      by_cases ha : σ a = true
      · simp [cz, ξ, ha]
      · have ha' : σ a = false := Bool.eq_false_of_not_eq_true ha
        have h1 := hrep1 σ hσ ha'
        have h2 := hrep2 σ hσ ha'
        have hz1 : c1 a σ = 0 := by
          have hb := hbound1 a σ hσ
          have hf : T₁.S.filter (fun γ => T₁.lab γ = a) = ∅ :=
            filter_eq_empty_iff.2 (fun γ hγ => hc1.pre_out a rfl γ hγ)
          rw [hf, sum_empty, mul_zero] at hb
          exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
        have hz2 : c2 a σ = 0 := by
          have hb := hbound2 a σ hσ
          have hf : T₂.S.filter (fun γ => T₂.lab γ = a) = ∅ :=
            filter_eq_empty_iff.2 (fun γ hγ => hcut2.pre_out a rfl γ hγ)
          rw [hf, sum_empty, mul_zero] at hb
          exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
        calc
          nestS G d a T₁ T₂ σ =
              (fcCut G d a T₁ σ - SCCutsPre.occB (T₁.lab []) σ) -
                (fcCut G d a T₂ σ - SCCutsPre.occB (T₂.lab []) σ) := by
                  unfold nestS
                  rw [hc1.root_lab]
                  ring
          _ = (∑ z, c1 z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) -
                ∑ z, c2 z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ := by rw [h1, h2]
          _ = ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ := by
                simp [ξ, ha]
                rw [← sum_sub_distrib]
                apply sum_congr rfl
                intro z _
                by_cases hza : z = a
                · subst z
                  simp [cz, hz1, hz2]
                · simp [cz, ha, hza, sub_mul]
    · intro z σ
      by_cases hza : z = a
      · subst z
        simp only [cz]
        split_ifs <;> rfl
      · have haflip : (SCProb.flipAt σ z) a = σ a := by
          simp [SCProb.flipAt, Function.update, Ne.symm hza]
        by_cases ha : σ a = true
        · simp [cz, haflip, ha]
        · simp [cz, hza, haflip, ha, homit1, homit2]
  · have hp : T₁.S = ∅ ∧ T₁.P = {[]} ∧ T₁.lab [] = T₂.lab [] := hcut1.resolve_left hc1
    let cz : V → (V → Bool) → ℝ := fun z σ => if z = a then 0 else if σ a then 0 else -c2 z σ
    let ξ : (V → Bool) → ℝ := fun σ => if σ a then nestS G d a T₁ T₂ σ else 0
    refine ⟨cz, ξ, ?_, ?_⟩
    · intro σ hσ
      by_cases ha : σ a = true
      · simp [cz, ξ, ha]
      · have ha' : σ a = false := Bool.eq_false_of_not_eq_true ha
        have h2 := hrep2 σ hσ ha'
        have hz2 : c2 a σ = 0 := by
          have hb := hbound2 a σ hσ
          have hf : T₂.S.filter (fun γ => T₂.lab γ = a) = ∅ :=
            filter_eq_empty_iff.2 (fun γ hγ => hcut2.pre_out a rfl γ hγ)
          rw [hf, sum_empty, mul_zero] at hb
          exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
        have hμ : ∀ η, 0 ≤ SCCutsPre.muC G d η :=
          (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
        have hupd : Function.update σ a false = σ := by
          rw [← ha']
          exact Function.update_eq_self a σ
        have e1 : fcCut G d a T₁ σ = SCCutsPre.occB (T₂.lab []) σ := by
          unfold fcCut
          simp only [SCCutsPre.bdry, hp.2.1, image_singleton, hupd]
          rw [condE_occ_self hμ _ (T₁.lab []) (by simp) σ hσ, hp.2.2]
        unfold nestS
        rw [e1]
        calc
          SCCutsPre.occB (T₂.lab []) σ - fcCut G d a T₂ σ =
              -(fcCut G d a T₂ σ - SCCutsPre.occB (T₂.lab []) σ) := by ring
          _ = -(∑ z, c2 z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) := by rw [h2]
          _ = ∑ z, cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ + ξ σ := by
                simp [ξ, ha]
                rw [← sum_neg_distrib]
                apply sum_congr rfl
                intro z _
                by_cases hza : z = a
                · subst z
                  simp [cz, hz2]
                · simp [cz, ha, hza, neg_mul]
    · intro z σ
      by_cases hza : z = a
      · subst z
        simp only [cz]
        split_ifs <;> rfl
      · have haflip : (SCProb.flipAt σ z) a = σ a := by
          simp [SCProb.flipAt, Function.update, Ne.symm hza]
        by_cases ha : σ a = true
        · simp [cz, haflip, ha]
        · simp [cz, hza, haflip, ha, homit2]

/-- The zero-step nonreversing average embeds `qW` in `lW` (`SCTransportDefs.lean:295`). -/
lemma tree_qW_le_lW {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a : V) (T₁ T₂ : Cut V d) (J z) :
    qW d a T₁ T₂ z ≤ lW G d a T₁ T₂ J z := by
  have hj : 0 ∈ range (J + 1) := mem_range.2 (Nat.zero_lt_succ _)
  have hterm : qW d a T₁ T₂ z = ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d 0 w z| := by
    simp only [SCTransport.nbMat, Matrix.one_apply, abs_ite, abs_one, abs_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  rw [hterm]
  unfold lW
  exact Finset.single_le_sum
    (f := fun j => ∑ w, qW d a T₁ T₂ w * |SCTransport.nbMat G d j w z|)
    (fun j _ => sum_nonneg fun w _ => mul_nonneg (qW_nonneg d a T₁ T₂ w) (abs_nonneg _)) hj

/-- A real pin makes its `qW` entry at least its own depth weight (`SCLevelsDefs.lean:230`). -/
lemma tree_qW_ge_pin_left {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {a z : V} (hza : z ≠ a) (T₁ T₂ : Cut V d) {b : Wd d}
    (hb : b ∈ T₁.P) (hlab : T₁.lab b = z) :
    ((d : ℝ)⁻¹) ^ b.length ≤ qW d a T₁ T₂ z := by
  have hb' : b ∈ T₁.P.filter (fun b => T₁.lab b = z) := mem_filter.2 ⟨hb, hlab⟩
  have hle := Finset.single_le_sum
    (f := fun b => ((d : ℝ)⁻¹) ^ b.length)
    (s := T₁.P.filter (fun b => T₁.lab b = z)) (fun _ _ => by positivity) hb'
  unfold qW
  rw [if_neg hza]
  exact hle.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity))

/-- A real pin in the deeper tree makes its `qW` entry at least its depth weight. -/
lemma tree_qW_ge_pin_right {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {a z : V} (hza : z ≠ a) (T₁ T₂ : Cut V d) {b : Wd d}
    (hb : b ∈ T₂.P) (hlab : T₂.lab b = z) :
    ((d : ℝ)⁻¹) ^ b.length ≤ qW d a T₁ T₂ z := by
  have hb' : b ∈ T₂.P.filter (fun b => T₂.lab b = z) := mem_filter.2 ⟨hb, hlab⟩
  have hle := Finset.single_le_sum
    (f := fun b => ((d : ℝ)⁻¹) ^ b.length)
    (s := T₂.P.filter (fun b => T₂.lab b = z)) (fun _ _ => by positivity) hb'
  unfold qW
  rw [if_neg hza]
  exact hle.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity))

/-- Conditional expectation depends only on the values on its conditioning set. -/
lemma tree_condE_congr {V : Type} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (B : Finset V) (f : (V → Bool) → ℝ) {σ τ : V → Bool}
    (h : ∀ z ∈ B, σ z = τ z) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ B f τ := by
  unfold SCCutsPre.condE
  have heq : ∀ u : V → Bool, (∀ z ∈ B, u z = σ z) ↔ (∀ z ∈ B, u z = τ z) := by
    intro u
    constructor <;> intro hu z hz
    · rw [hu z hz, h z hz]
    · rw [hu z hz, ← h z hz]
  simp_rw [heq]

/-- A forecast is unchanged by flipping a site other than the predecessor and its boundary. -/
lemma tree_fcCut_flip {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a z : V) (T : Cut V d)
    (hza : z ≠ a) (hz : z ∉ SCCutsPre.bdry d T) (σ : V → Bool) :
    fcCut G d a T (SCProb.flipAt σ z) = fcCut G d a T σ := by
  unfold fcCut
  apply tree_condE_congr
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · simp [SCProb.flipAt, Function.update, hza]
  · have hyz : y ≠ z := by
      intro e
      subst y
      exact hz hy
    simp [SCProb.flipAt, Function.update, hza, hyz]

/-- `qW` vanishes exactly away from the predecessor and both real frontiers. -/
lemma tree_qW_eq_zero {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {a z : V}
    (T₁ T₂ : Cut V d) (hza : z ≠ a)
    (hz₁ : z ∉ SCCutsPre.bdry d T₁) (hz₂ : z ∉ SCCutsPre.bdry d T₂) :
    qW d a T₁ T₂ z = 0 := by
  have hf₁ : T₁.P.filter (fun b => T₁.lab b = z) = ∅ := by
    apply filter_eq_empty_iff.2
    intro b hb
    intro hlab
    exact hz₁ (mem_image.2 ⟨b, hb, hlab⟩)
  have hf₂ : T₂.P.filter (fun b => T₂.lab b = z) = ∅ := by
    apply filter_eq_empty_iff.2
    intro b hb
    intro hlab
    exact hz₂ (mem_image.2 ⟨b, hb, hlab⟩)
  simp [qW, hza, hf₁, hf₂]

/-- Off the predecessor and real frontiers, a nested change has zero feasible flip. -/
lemma tree_nestS_flip_of_not_bdry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a z : V) (T₁ T₂ : Cut V d)
    (hza : z ≠ a) (hz₁ : z ∉ SCCutsPre.bdry d T₁) (hz₂ : z ∉ SCCutsPre.bdry d T₂)
    (σ : V → Bool) :
    nestS G d a T₁ T₂ (SCProb.flipAt σ z) = nestS G d a T₁ T₂ σ := by
  unfold nestS
  rw [tree_fcCut_flip G a z T₁ hza hz₁, tree_fcCut_flip G a z T₂ hza hz₂]

open Classical in
/-- One unused child slot at each interior word, if one exists. -/
def treeSkip {d : ℕ} (T : Cut V d) (v : Wd d) : Fin (d + 1) :=
  if h : ∃ i, v ++ [i] ∉ T.S ∪ T.P then Classical.choose h else 0

open Classical in
/-- The real frontier plus all but one formally vacant child at each interior word. -/
def treeFillP {d : ℕ} (T : Cut V d) : Finset (Wd d) :=
  T.P ∪ T.S.biUnion fun v =>
    (univ.filter fun i => v ++ [i] ∉ T.S ∪ T.P ∧ i ≠ treeSkip T v).image fun i => v ++ [i]

open Classical in
/-- Original labels, with each added vacant pin labelled by its parent. -/
def treeFillLab {V : Type} {d : ℕ} (T : Cut V d) (δ : Wd d) : V :=
  if δ ∈ T.S ∪ T.P then T.lab δ else T.lab δ.dropLast

lemma tree_skip_not_mem {V : Type} {d : ℕ} (T : Cut V d) (v : Wd d)
    (h : ∃ i, v ++ [i] ∉ T.S ∪ T.P) :
    v ++ [treeSkip T v] ∉ T.S ∪ T.P := by
  unfold treeSkip
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma tree_mem_fillP {V : Type} {d : ℕ} {T : Cut V d} {δ : Wd d} :
    δ ∈ treeFillP T ↔ δ ∈ T.P ∨ ∃ v ∈ T.S, ∃ i : Fin (d + 1),
      δ = v ++ [i] ∧ δ ∉ T.S ∪ T.P ∧ i ≠ treeSkip T v := by
  classical
  simp only [treeFillP, mem_union, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | ⟨v, hv, i, ⟨hi, his⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, i, rfl, hi, his⟩
  · rintro (h | ⟨v, hv, i, rfl, hi, his⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, i, ⟨hi, his⟩, rfl⟩

lemma tree_fillLab_used {V : Type} {d : ℕ} (T : Cut V d) {δ : Wd d}
    (hδ : δ ∈ T.S ∪ T.P) : treeFillLab T δ = T.lab δ := by
  simp [treeFillLab, hδ]

lemma tree_fillLab_added {V : Type} {d : ℕ} (T : Cut V d) {v : Wd d} (i : Fin (d + 1))
    (h : v ++ [i] ∉ T.S ∪ T.P) : treeFillLab T (v ++ [i]) = T.lab v := by
  simp [treeFillLab, h]

lemma tree_mem_P_ne_nil {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T) {γ : Wd d} (hγ : γ ∈ T.P) : γ ≠ [] := by
  rintro rfl
  exact Finset.disjoint_left.1 hT.disj hT.root_mem hγ

lemma tree_branch_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {v : Wd d} (hv : v ≠ []) :
    (univ.filter fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P).card ≤ d := by
  set U := univ.filter (fun j : Fin (d + 1) => v ++ [j] ∈ T.S ∪ T.P)
  by_cases hvS : v ∈ T.S
  · have hadj_par : G.Adj (T.lab v) (T.lab v.dropLast) :=
      (hT.adj v (mem_union_left _ hvS) hv).symm
    have hpar_mem : T.lab v.dropLast ∈ G.neighborFinset (T.lab v) :=
      (SimpleGraph.mem_neighborFinset G _ _).2 hadj_par
    have hmaps : ∀ j ∈ U, T.lab (v ++ [j]) ∈ (G.neighborFinset (T.lab v)).erase (T.lab v.dropLast) := by
      intro j hj
      have hj' : v ++ [j] ∈ T.S ∪ T.P := (mem_filter.1 hj).2
      refine mem_erase.2 ⟨(hT.no_back v j hj').1 hv, (SimpleGraph.mem_neighborFinset G _ _).2 ?_⟩
      simpa using hT.adj (v ++ [j]) hj' (by simp)
    have hinj : Set.InjOn (fun j : Fin (d + 1) => T.lab (v ++ [j])) (U : Set (Fin (d + 1))) := by
      intro j₁ hj₁ j₂ hj₂ heq
      exact hT.kids_inj v j₁ j₂ (mem_filter.1 hj₁).2 (mem_filter.1 hj₂).2 heq
    have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
    have herase : ((G.neighborFinset (T.lab v)).erase (T.lab v.dropLast)).card =
        G.degree (T.lab v) - 1 := by
      rw [Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree]
    have hd_le := hdeg (T.lab v)
    omega
  · have hU : U = ∅ := by
      ext j
      simp only [U, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hj
      have : v ∈ T.S := by simpa using hT.par_mem (v ++ [j]) hj (by simp)
      exact hvS this
    rw [hU]
    simp

lemma tree_root_branch_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a x) :
    (univ.filter fun i : Fin (d + 1) => [i] ∈ T.S ∪ T.P).card ≤ d := by
  set U := univ.filter (fun j : Fin (d + 1) => [j] ∈ T.S ∪ T.P)
  have ha_mem : a ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G _ _).2 hadj.symm
  have hmaps : ∀ j ∈ U, T.lab [j] ∈ (G.neighborFinset x).erase a := by
    intro j hj
    have hj' : [j] ∈ T.S ∪ T.P := (mem_filter.1 hj).2
    have hne : a ≠ T.lab [j] := by
      intro e
      exact (hT.no_back [] j hj').2 rfl (congrArg some e)
    have hx := hT.adj [j] hj' (by simp)
    have hx' : G.Adj x (T.lab [j]) := by simpa [hT.root_lab] using hx
    exact mem_erase.2 ⟨Ne.symm hne, (SimpleGraph.mem_neighborFinset G _ _).2 hx'⟩
  have hinj : Set.InjOn (fun j : Fin (d + 1) => T.lab [j]) (U : Set (Fin (d + 1))) := by
    intro j₁ hj₁ j₂ hj₂ heq
    exact hT.kids_inj [] j₁ j₂ (mem_filter.1 hj₁).2 (mem_filter.1 hj₂).2 heq
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have herase : ((G.neighborFinset x).erase a).card = G.degree x - 1 := by
    rw [Finset.card_erase_of_mem ha_mem, SimpleGraph.card_neighborFinset_eq_degree]
  have hdle := hdeg x
  omega

lemma tree_fill_slots {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a x) {v : Wd d} (hv : v ∈ T.S) :
    (univ.filter fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ treeFillP T).card = d := by
  classical
  have hex : ∃ i, v ++ [i] ∉ T.S ∪ T.P := by
    by_contra hn
    push Not at hn
    have hall : (univ.filter fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => hn i⟩
    by_cases hv0 : v = []
    · subst v
      have hle := tree_root_branch_le hT hdeg hadj
      have hall' : (univ.filter fun i : Fin (d + 1) => [i] ∈ T.S ∪ T.P) = univ := by
        simpa only [List.nil_append] using hall
      rw [hall'] at hle
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    · have hle := tree_branch_le hT hdeg hv0
      rw [hall] at hle
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
  have hskip := tree_skip_not_mem T v hex
  have hset : (univ.filter fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ treeFillP T) =
      univ.erase (treeSkip T v) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro hi
      refine ⟨?_, trivial⟩
      intro e
      subst i
      rcases mem_union.1 hi with h | h
      · exact hskip (mem_union_left _ h)
      · rcases tree_mem_fillP.1 h with h | ⟨w, hw, j, heq, hnot, hj⟩
        · exact hskip (mem_union_right _ h)
        · have hwv : w = v := by
            have hh := congrArg List.dropLast heq
            simpa using hh.symm
          subst w
          have hj' : j = treeSkip T v := by
            have hh := congrArg (fun l => l.getLastD 0) heq
            simpa using hh.symm
          exact hj hj'
    · rintro ⟨hi, -⟩
      by_cases hold : v ++ [i] ∈ T.S ∪ T.P
      · rcases mem_union.1 hold with hold | hold
        · exact mem_union_left _ hold
        · exact mem_union_right _ (tree_mem_fillP.2 (Or.inl hold))
      · exact mem_union_right _ (tree_mem_fillP.2 (Or.inr ⟨v, hv, i, rfl, hold, hi⟩))
  rw [hset, Finset.card_erase_of_mem (mem_univ _)]
  simp

/-- The completed cut is a pinned tree at the critical activity. -/
lemma tree_fill_pinTree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a x) :
    SCHeat.PinTree d (lamc d) T.S (treeFillP T)
      (fun γ => Function.update (fun _ => lamc d) a 0 (treeFillLab T γ)) := by
  have hlab : ∀ v ∈ T.S, treeFillLab T v = T.lab v :=
    fun v hv => tree_fillLab_used T (mem_union_left _ hv)
  have hne : ∀ v ∈ T.S, T.lab v ≠ a := fun v hv => hT.pre_out a rfl v hv
  refine {
    root_mem := hT.root_mem
    card_le := by simp
    disj := ?_
    pin_par := ?_
    branch := ?_
    lam_lo := ?_
    lam_hi := ?_ }
  · apply Finset.disjoint_left.2
    intro δ hδ hδP
    rcases tree_mem_fillP.1 hδP with hP | ⟨v, hv, i, rfl, hnot, hi⟩
    · exact Finset.disjoint_left.1 hT.disj hδ hP
    · exact hnot (mem_union_left _ hδ)
  · intro γ hγ
    rcases tree_mem_fillP.1 hγ with hP | ⟨v, hv, i, rfl, hnot, hi⟩
    · have hnil := tree_mem_P_ne_nil hT hP
      exact ⟨hnil, hT.par_mem γ (mem_union_right _ hP) hnil⟩
    · simp [hv]
  · intro v hv
    by_cases hvS : v ∈ T.S
    · exact (tree_fill_slots hT hdeg hadj hvS).le
    · have hzero : (univ.filter fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ treeFillP T) = ∅ := by
        apply filter_eq_empty_iff.2
        intro i _ hi
        rcases mem_union.1 hi with h | h
        · exact hvS (by simpa using hT.par_mem (v ++ [i]) (mem_union_left _ h) (by simp [hv]))
        · rcases tree_mem_fillP.1 h with hP | ⟨w, hw, j, heq, hnot, hj⟩
          · exact hvS (by simpa using hT.par_mem (v ++ [i]) (mem_union_right _ hP) (by simp [hv]))
          · have hwv : w = v := by
              have hh := congrArg List.dropLast heq
              simpa using hh.symm
            exact hvS (hwv ▸ hw)
      rw [hzero]
      simp
  · intro v hv
    rw [hlab v hv, Function.update_of_ne (hne v hv)]
  · intro v hv
    rw [hlab v hv, Function.update_of_ne (hne v hv)]

/-- The completed cut is critical regular. -/
lemma tree_fill_isCritReg {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hadj : G.Adj a x) :
    SCHeat.IsCritReg d T.S (treeFillP T)
      (fun γ => Function.update (fun _ => lamc d) a 0 (treeFillLab T γ)) := by
  constructor
  · intro v hv hv0
    change Function.update (fun _ => lamc d) a 0 (treeFillLab T v) = lamc d
    rw [tree_fillLab_used T (mem_union_left _ hv),
      Function.update_of_ne (hT.pre_out a rfl v hv)]
  · intro v hv
    exact (tree_fill_slots hT hdeg hadj hv).ge

open Classical in
/-- An exterior assignment made vacant on every interior label. -/
def treeVac {V : Type} [DecidableEq V] {d : ℕ} (T : Cut V d) (τ : V → Bool) (z : V) : Bool :=
  if z ∈ T.S.image T.lab then false else τ z

lemma treeVac_interior {V : Type} [DecidableEq V] {d : ℕ} (T : Cut V d) (τ : V → Bool)
    {v : Wd d} (hv : v ∈ T.S) : treeVac T τ (T.lab v) = false := by
  simp [treeVac, mem_image.2 ⟨v, hv, rfl⟩]

lemma treeVac_pin {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T) (τ : V → Bool)
    {γ : Wd d} (hγ : γ ∈ T.P) : treeVac T τ (T.lab γ) = τ (T.lab γ) := by
  have hz : T.lab γ ∉ T.S.image T.lab := by
    intro hz
    rcases mem_image.1 hz with ⟨v, hv, heq⟩
    exact hT.bdry_out γ hγ v hv heq.symm
  simp [treeVac, hz]

/-- Added pins are vacant, so completion does not change the pinned free sites. -/
lemma tree_pinS_fill {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T) (τ : V → Bool) :
    SCHeat.pinS T.S (treeFillP T) (treeFillLab T) (treeVac T τ) =
      SCHeat.pinS T.S T.P T.lab τ := by
  ext v
  simp only [SCHeat.pinS, mem_filter]
  constructor
  · rintro ⟨hv, hcond⟩
    refine ⟨hv, ?_⟩
    intro γ hγ hpar
    have h := hcond γ (tree_mem_fillP.2 (Or.inl hγ)) hpar
    rwa [tree_fillLab_used T (mem_union_right _ hγ), treeVac_pin hT τ hγ] at h
  · rintro ⟨hv, hcond⟩
    refine ⟨hv, ?_⟩
    intro γ hγ hpar
    rcases tree_mem_fillP.1 hγ with hP | ⟨w, hw, i, rfl, hnot, hi⟩
    · rw [tree_fillLab_used T (mem_union_right _ hP), treeVac_pin hT τ hP]
      exact hcond γ hP hpar
    · simp only [List.dropLast_concat] at hpar
      subst w
      rw [tree_fillLab_added T i hnot]
      exact treeVac_interior T τ hw

/-- Completion does not change the root/neighbour prediction. -/
lemma tree_predObs_fill {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (lam : Wd d → ℝ) (τ : V → Bool) (a0 : ℝ) (w : Fin (d + 1) → ℝ) :
    SCHeat.predObs T.S (treeFillP T) (treeFillLab T) lam (treeVac T τ) a0 w =
      SCHeat.predObs T.S T.P T.lab lam τ a0 w := by
  unfold SCHeat.predObs
  rw [tree_pinS_fill hT]

/-- Leaf labels of a cut have multiplicity at most `d+1`. -/
lemma tree_multBound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) : SCHeat.MultBound (d + 1) T.P T.lab := by
  intro z
  set Q := T.P.filter (fun γ => T.lab γ = z)
  have hmaps : ∀ γ ∈ Q, T.lab γ.dropLast ∈ G.neighborFinset z := by
    intro γ hγ
    obtain ⟨hγP, hlab⟩ := mem_filter.1 hγ
    have hne := tree_mem_P_ne_nil hT hγP
    have hadj := hT.adj γ (mem_union_right _ hγP) hne
    rw [hlab] at hadj
    exact (SimpleGraph.mem_neighborFinset G _ _).2 hadj.symm
  have hinj : Set.InjOn (fun γ : Wd d => T.lab γ.dropLast) (Q : Set (Wd d)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    obtain ⟨h1P, h1lab⟩ := mem_filter.1 hγ₁
    obtain ⟨h2P, h2lab⟩ := mem_filter.1 hγ₂
    have hne1 := tree_mem_P_ne_nil hT h1P
    have hne2 := tree_mem_P_ne_nil hT h2P
    have hp1 := hT.par_mem γ₁ (mem_union_right _ h1P) hne1
    have hp2 := hT.par_mem γ₂ (mem_union_right _ h2P) hne2
    have hpar : γ₁.dropLast = γ₂.dropLast := hT.inj hp1 hp2 heq
    have hs1 : γ₁.dropLast ++ [γ₁.getLast hne1] = γ₁ := List.dropLast_append_getLast hne1
    have hs2 : γ₂.dropLast ++ [γ₂.getLast hne2] = γ₂ := List.dropLast_append_getLast hne2
    have hmem1 : γ₁.dropLast ++ [γ₁.getLast hne1] ∈ T.S ∪ T.P := by
      rw [hs1]
      exact mem_union_right _ h1P
    have hmem2 : γ₁.dropLast ++ [γ₂.getLast hne2] ∈ T.S ∪ T.P := by
      rw [hpar, hs2]
      exact mem_union_right _ h2P
    have hlast : γ₁.getLast hne1 = γ₂.getLast hne2 := by
      refine hT.kids_inj γ₁.dropLast _ _ hmem1 hmem2 ?_
      rw [hs1, hpar, hs2, h1lab, h2lab]
    rw [← hs1, ← hs2, hpar, hlast]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard.trans (hdeg z)

/-- Added pins with a fixed parent label inject into their final slots. -/
lemma tree_fill_multBound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) : SCHeat.MultBound (2 * (d + 1)) (treeFillP T) (treeFillLab T) := by
  classical
  intro z
  let A := (treeFillP T).filter (fun γ => treeFillLab T γ = z ∧ γ ∉ T.P)
  have hcover : (treeFillP T).filter (fun γ => treeFillLab T γ = z) ⊆
      T.P.filter (fun γ => T.lab γ = z) ∪ A := by
    intro γ hγ
    have hγ' := mem_filter.1 hγ
    by_cases hP : γ ∈ T.P
    · apply mem_union_left
      have hlab := hγ'.2
      rw [tree_fillLab_used T (mem_union_right _ hP)] at hlab
      exact mem_filter.2 ⟨hP, hlab⟩
    · apply mem_union_right
      exact mem_filter.2 ⟨hγ'.1, hγ'.2, hP⟩
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hA : A.card ≤ d + 1 := by
    by_cases hz : ∃ v ∈ T.S, T.lab v = z
    · obtain ⟨v, hv, hvz⟩ := hz
      have hinj : Set.InjOn (fun γ : Wd d => γ.getLastD 0) (A : Set (Wd d)) := by
        intro γ₁ hγ₁ γ₂ hγ₂ heq
        obtain ⟨hγ₁, hlab₁, hnot₁⟩ := mem_filter.1 hγ₁
        obtain ⟨hγ₂, hlab₂, hnot₂⟩ := mem_filter.1 hγ₂
        rcases tree_mem_fillP.1 hγ₁ with hP | ⟨v₁, hv₁, i₁, rfl, hn₁, hi₁⟩
        · exact (hnot₁ hP).elim
        rcases tree_mem_fillP.1 hγ₂ with hP | ⟨v₂, hv₂, i₂, rfl, hn₂, hi₂⟩
        · exact (hnot₂ hP).elim
        have hlab₁' : T.lab v₁ = z := by
          rw [← hlab₁]
          exact (tree_fillLab_added T i₁ hn₁).symm
        have hlab₂' : T.lab v₂ = z := by
          rw [← hlab₂]
          exact (tree_fillLab_added T i₂ hn₂).symm
        have hv' : v₁ = v₂ := hT.inj hv₁ hv₂ (hlab₁'.trans hlab₂'.symm)
        subst v₂
        have hi : i₁ = i₂ := by simpa using heq
        subst i₂
        rfl
      simpa using Finset.card_le_card_of_injOn _ (fun γ _ => mem_univ _) hinj
    · have hA0 : A = ∅ := by
        apply filter_eq_empty_iff.2
        intro γ hγ
        push Not
        intro hlab
        rcases tree_mem_fillP.1 hγ with hP' | ⟨v, hv, i, rfl, hn, hi⟩
        · exact hP'
        · exact (hz ⟨v, hv, (tree_fillLab_added T i hn).symm.trans hlab⟩).elim
      rw [hA0]
      simp
  have horig := tree_multBound hT hdeg z
  calc
    ((treeFillP T).filter (fun γ => treeFillLab T γ = z)).card ≤
        (T.P.filter (fun γ => T.lab γ = z)).card + A.card := hcard
    _ ≤ (d + 1) + (d + 1) := add_le_add horig hA
    _ = 2 * (d + 1) := by ring

/-- An added child certifies a positive formal missing count. -/
lemma tree_missing_pos_of_added {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {v : Wd d} (hv : v ∈ T.S) {i : Fin (d + 1)}
    (hnot : v ++ [i] ∉ T.S ∪ T.P) (hi : i ≠ treeSkip T v) :
    0 < SCCutsPre.missing d (some a) T v := by
  have hex : ∃ j, v ++ [j] ∉ T.S ∪ T.P := ⟨i, hnot⟩
  have hskip := tree_skip_not_mem T v hex
  let U := univ.filter (fun j : Fin (d + 1) => v ++ [j] ∈ T.S ∪ T.P)
  have hsub : U ⊆ (univ.erase (treeSkip T v)).erase i := by
    intro j hj
    have hj' := (mem_filter.1 hj).2
    apply mem_erase.2
    refine ⟨?_, mem_erase.2 ⟨?_, mem_univ _⟩⟩
    · intro e
      subst j
      exact hnot hj'
    · intro e
      subst j
      exact hskip hj'
  have hc := Finset.card_le_card hsub
  have himem : i ∈ univ.erase (treeSkip T v) := mem_erase.2 ⟨hi, mem_univ _⟩
  rw [Finset.card_erase_of_mem himem, Finset.card_erase_of_mem (mem_univ _),
    Finset.card_univ, Fintype.card_fin] at hc
  have hdpos : 0 < d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    subst d
    apply hi
    ext
    simp
  have hle : SCCutsPre.kidCount d T v ≤ d - 1 := hc
  change U.card ≤ d - 1 at hle
  unfold SCCutsPre.missing SCCutsPre.slotCount
  simp only [if_neg (by simp : ¬ (v = [] ∧ (some a : Option V) = none))]
  change 0 < d - U.card
  omega

/-- Balance including formal vacant leaves gives balance of the completed real frontier. -/
lemma tree_fill_isBalanced {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V} {K : ℕ}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (hbal : SCCutsPre.IsBal d (some a) K T) :
    SCHeat.IsBalanced (K : ℝ) T.S (treeFillP T) := by
  intro v hv γ hγ γ' hγ' hpre hpre'
  have hrel : ∀ δ ∈ treeFillP T, v <+: δ →
      δ.length - v.length ∈ SCCutsPre.relDepths d (some a) T v := by
    intro δ hδ hδpre
    rcases tree_mem_fillP.1 hδ with hP | ⟨w, hw, i, rfl, hnot, hi⟩
    · exact mem_union_left _ (mem_image.2 ⟨δ, mem_filter.2 ⟨hP, hδpre⟩, rfl⟩)
    · have hvw : v <+: w := by
        rcases List.prefix_concat_iff.1 hδpre with h | h
        · exact (hnot (h ▸ mem_union_left _ hv)).elim
        · exact h
      have hmiss := tree_missing_pos_of_added hT hdeg hw hnot hi
      exact mem_union_right _ (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hvw, hmiss⟩, by simp⟩)
  exact_mod_cast hbal v hv _ (hrel γ hγ hpre) _ (hrel γ' hγ' hpre')

/-- Conditional expectation is invariant under rescaling on the matching fibre. -/
lemma tree_condE_congr_scale {V : Type} [Fintype V] [DecidableEq V]
    {μ μ' : (V → Bool) → ℝ} {c : ℝ} (hc : c ≠ 0) (B : Finset V) (σ : V → Bool)
    (f : (V → Bool) → ℝ) (h : ∀ τ, (∀ w ∈ B, τ w = σ w) → μ τ = c * μ' τ) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ' B f σ := by
  unfold SCCutsPre.condE
  have hnum : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ * f τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ * f τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]
      ring
    · ring
  have hden : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]
    · ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

lemma tree_hcWeight_bot {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) :
    SCProb.hcWeight G lam (fun _ => false) = 1 := by
  unfold SCProb.hcWeight SCProb.occSet
  have h : (univ.filter (fun z : V => (fun _ : V => (false : Bool)) z = true)) = ∅ := by
    ext z
    simp
  rw [h]
  have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (by simp)
  simp [hind]

lemma tree_hcZ_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h0 : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := by
    intro τ
    unfold SCProb.hcWeight
    split_ifs with h
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_refl 0
  have h1 : SCProb.hcWeight G lam (fun _ => false) = 1 := tree_hcWeight_bot G lam
  calc
    (0 : ℝ) < 1 := one_pos
    _ = SCProb.hcWeight G lam (fun _ => false) := h1.symm
    _ ≤ ∑ τ, SCProb.hcWeight G lam τ :=
      Finset.single_le_sum (fun τ _ => h0 τ) (mem_univ _)

lemma tree_hcWeight_update_of_false {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (z : V) (τ : V → Bool)
    (hτz : τ z = false) :
    SCProb.hcWeight G lam τ = SCProb.hcWeight G (Function.update lam z 0) τ := by
  unfold SCProb.hcWeight
  have hz : z ∉ SCProb.occSet τ := by
    unfold SCProb.occSet
    simp [hτz]
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  have hwz : w ≠ z := by
    rintro rfl
    exact hz hw
  rw [Function.update_of_ne hwz 0 lam]

/-- Conditioning on a vacant site is insensitive to resetting its activity to zero. -/
lemma tree_condE_hcMu_update_vacant {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v)
    (z : V) (B : Finset V) (hz : z ∈ B) (σ : V → Bool) (hσz : σ z = false)
    (f : (V → Bool) → ℝ) :
    SCCutsPre.condE (SCProb.hcMu G lam) B f σ =
      SCCutsPre.condE (SCProb.hcMu G (Function.update lam z 0)) B f σ := by
  set lam' := Function.update lam z 0 with hlam'def
  have hlam'0 : ∀ v, 0 ≤ lam' v := by
    intro v
    rcases eq_or_ne v z with rfl | hv
    · rw [hlam'def]
      simp
    · rw [hlam'def, Function.update_of_ne hv 0 lam]
      exact hlam v
  set Z := ∑ τ, SCProb.hcWeight G lam τ with hZdef
  set Z' := ∑ τ, SCProb.hcWeight G lam' τ with hZ'def
  have hZpos : 0 < Z := tree_hcZ_pos G hlam
  have hZ'pos : 0 < Z' := tree_hcZ_pos G hlam'0
  apply tree_condE_congr_scale (c := Z' / Z) (by positivity) B σ f
  intro τ hτ
  have hτz : τ z = false := by
    rw [← hσz]
    exact hτ z hz
  have hw : SCProb.hcWeight G lam τ = SCProb.hcWeight G lam' τ :=
    tree_hcWeight_update_of_false G lam z τ hτz
  show SCProb.hcMu G lam τ = Z' / Z * SCProb.hcMu G lam' τ
  unfold SCProb.hcMu
  rw [← hZdef, ← hZ'def, hw]
  field_simp

lemma tree_occSet_update_false {V : Type} [Fintype V] [DecidableEq V] (σ : V → Bool) (z : V) :
    SCProb.occSet (Function.update σ z false) = (SCProb.occSet σ).erase z := by
  ext w
  unfold SCProb.occSet
  by_cases hw : w = z
  · subst w
    simp
  · simp [hw]

lemma tree_isIndep_mono {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S S' : Finset V}
    (hsub : S' ⊆ S) (h : IsIndep G S) : IsIndep G S' :=
  fun x hx y hy => h x (hsub hx) y (hsub hy)

lemma tree_hcWeight_update_pos_of_erase {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v)
    (z : V) (τ : V → Bool) (hpos : 0 < SCProb.hcWeight G lam τ) :
    0 < SCProb.hcWeight G (Function.update lam z 0) (Function.update τ z false) := by
  set lam' := Function.update lam z 0 with hlam'def
  have hind : IsIndep G (SCProb.occSet τ) := by
    by_contra h
    unfold SCProb.hcWeight at hpos
    rw [if_neg h] at hpos
    exact lt_irrefl 0 hpos
  have heq : SCProb.occSet (Function.update τ z false) = (SCProb.occSet τ).erase z :=
    tree_occSet_update_false τ z
  have hind' : IsIndep G (SCProb.occSet (Function.update τ z false)) := by
    rw [heq]
    exact tree_isIndep_mono G (Finset.erase_subset z _) hind
  unfold SCProb.hcWeight
  rw [if_pos hind']
  refine Finset.prod_pos fun w hw => ?_
  rw [heq] at hw
  have hwz : w ≠ z := (Finset.mem_erase.1 hw).1
  have hwτ : w ∈ SCProb.occSet τ := (Finset.mem_erase.1 hw).2
  have hlamw : lam' w = lam w := by
    rw [hlam'def, Function.update_of_ne hwz 0 lam]
  rw [hlamw]
  by_contra hle
  push Not at hle
  have hw0 : lam w = 0 := le_antisymm hle (hlam w)
  unfold SCProb.hcWeight at hpos
  rw [if_pos hind] at hpos
  have hz0 : ∏ v ∈ SCProb.occSet τ, lam v = 0 := Finset.prod_eq_zero hwτ hw0
  rw [hz0] at hpos
  exact lt_irrefl 0 hpos

/-- Removing an occupied spin preserves positivity at the critical law. -/
lemma tree_muC_update_false_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (a : V) (σ : V → Bool) (hσ : 0 < SCCutsPre.muC G d σ) :
    0 < SCCutsPre.muC G d (Function.update σ a false) := by
  let lam : V → ℝ := fun _ => lamc d
  have hμσ : 0 < SCProb.hcMu G lam σ := by simpa [lam, SCCutsPre.muC] using hσ
  have hind := (SCProb.hcMu_pos_iff G lam (fun v => lamc_pos hd) σ).1 hμσ
  have heq := tree_occSet_update_false σ a
  have hind' : IsIndep G (SCProb.occSet (Function.update σ a false)) := by
    rw [heq]
    exact tree_isIndep_mono G (Finset.erase_subset a _) hind
  change 0 < SCProb.hcMu G lam (Function.update σ a false)
  unfold SCProb.hcMu SCProb.hcWeight
  rw [if_pos hind']
  exact div_pos (Finset.prod_pos fun z _ => lamc_pos hd) (tree_hcZ_pos G (fun v => (lamc_pos hd).le))

/-- A constraint forced vacant by the law can be removed from the conditioning set. -/
lemma tree_condE_insert_forced_vacant {V : Type} [Fintype V] [DecidableEq V]
    (μ : (V → Bool) → ℝ) (z : V) (B : Finset V)
    (hforce : ∀ τ, μ τ ≠ 0 → τ z = false) (σ : V → Bool) (hσz : σ z = false)
    (f : (V → Bool) → ℝ) :
    SCCutsPre.condE μ (insert z B) f σ = SCCutsPre.condE μ B f σ := by
  unfold SCCutsPre.condE
  have key : ∀ (g : (V → Bool) → ℝ), (∀ τ, μ τ = 0 → g τ = 0) →
      (∑ τ, if (∀ w ∈ insert z B, τ w = σ w) then g τ else 0) =
        ∑ τ, if (∀ w ∈ B, τ w = σ w) then g τ else 0 := by
    intro g hg
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hμ : μ τ = 0
    · by_cases hins : ∀ w ∈ insert z B, τ w = σ w
      · by_cases hB : ∀ w ∈ B, τ w = σ w
        · rw [if_pos hins, if_pos hB]
        · rw [if_pos hins, if_neg hB, hg τ hμ]
      · by_cases hB : ∀ w ∈ B, τ w = σ w
        · rw [if_neg hins, if_pos hB, hg τ hμ]
        · rw [if_neg hins, if_neg hB]
    · have hτz : τ z = false := hforce τ hμ
      by_cases hB : ∀ w ∈ B, τ w = σ w
      · have hins : ∀ w ∈ insert z B, τ w = σ w := by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · rw [hτz, hσz]
          · exact hB w hw'
        rw [if_pos hins, if_pos hB]
      · have hins : ¬ ∀ w ∈ insert z B, τ w = σ w := fun h =>
          hB fun w hw => h w (Finset.mem_insert_of_mem hw)
        rw [if_neg hins, if_neg hB]
  rw [key (fun τ => μ τ * f τ) (fun τ h => by rw [h]; ring), key μ (fun _ h => h)]

/-- The graph forecast is the pinned-tree prediction at the predecessor-deleted activity. -/
lemma tree_fcCut_eq_predObs {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hCM : CutMarkovIface d) {x a : V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x (some a) T) (σ : V → Bool)
    (hσ : 0 < SCCutsPre.muC G d σ) :
    fcCut G d a T σ = SCHeat.predObs T.S T.P T.lab
      (fun γ => Function.update (fun _ => lamc d) a 0 (T.lab γ))
      (Function.update σ a false) 1 (fun _ : Fin (d + 1) => (0 : ℝ)) := by
  let lam : V → ℝ := fun _ => lamc d
  let lam' := Function.update lam a 0
  let μ := SCProb.hcMu G lam
  let μ' := SCProb.hcMu G lam'
  let σ' := Function.update σ a false
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (lamc_pos hd).le
  have hlam'0 : ∀ v, 0 ≤ lam' v := by
    intro v
    rcases eq_or_ne v a with rfl | hv
    · simp [lam']
    · simp only [lam', Function.update_of_ne hv 0 lam]
      exact hlam0 v
  have hσ'a : σ' a = false := by simp [σ']
  have step1 : SCCutsPre.condE μ (insert a (SCCutsPre.bdry d T))
      (SCCutsPre.occB (T.lab [])) σ' =
      SCCutsPre.condE μ' (insert a (SCCutsPre.bdry d T))
        (SCCutsPre.occB (T.lab [])) σ' :=
    tree_condE_hcMu_update_vacant G lam hlam0 a _ (mem_insert_self _ _) σ' hσ'a _
  have hforce : ∀ τ, μ' τ ≠ 0 → τ a = false := by
    intro τ hτ
    by_contra hτa
    push Not at hτa
    apply hτ
    have haocc : a ∈ SCProb.occSet τ := by
      unfold SCProb.occSet
      simpa using hτa
    have hw0 : SCProb.hcWeight G lam' τ = 0 := by
      unfold SCProb.hcWeight
      split_ifs with hind
      · have ha0 : lam' a = 0 := by simp [lam']
        exact Finset.prod_eq_zero haocc ha0
      · rfl
    unfold μ' SCProb.hcMu
    rw [hw0]
    simp
  have step2 : SCCutsPre.condE μ' (insert a (SCCutsPre.bdry d T))
      (SCCutsPre.occB (T.lab [])) σ' =
      SCCutsPre.condE μ' (SCCutsPre.bdry d T) (SCCutsPre.occB (T.lab [])) σ' :=
    tree_condE_insert_forced_vacant μ' a _ hforce σ' hσ'a _
  have hcrit' : ∀ γ ∈ T.S, 0 < lam' (T.lab γ) := by
    intro γ hγ
    have hne := hT.pre_out a rfl γ hγ
    simp only [lam', Function.update_of_ne hne 0 lam]
    exact lamc_pos hd
  have hvac' : ∀ b, (some a : Option V) = some b → lam' b = 0 := by
    intro b hb
    have hbe : a = b := by injection hb
    rw [← hbe]
    simp [lam']
  have hwsupp : ∀ k : Fin (d + 1), (fun _ : Fin (d + 1) => (0 : ℝ)) k ≠ 0 → [k] ∈ T.S := by
    intro k hk
    exact absurd rfl hk
  have hmass' : 0 < ∑ τ, (if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ' z) then μ' τ else 0) := by
    have hμσ : 0 < SCProb.hcMu G lam σ := by simpa [μ, lam, SCCutsPre.muC] using hσ
    have hind := (SCProb.hcMu_pos_iff G lam (fun v => lamc_pos hd) σ).1 hμσ
    have hwtσ : 0 < SCProb.hcWeight G lam σ := by
      unfold SCProb.hcWeight
      rw [if_pos hind]
      exact Finset.prod_pos fun z _ => lamc_pos hd
    have hσ'pos : 0 < SCProb.hcWeight G lam' σ' :=
      tree_hcWeight_update_pos_of_erase G lam hlam0 a σ hwtσ
    have hZ'pos : 0 < ∑ τ, SCProb.hcWeight G lam' τ := tree_hcZ_pos G hlam'0
    have hμ'σ'pos : 0 < μ' σ' := by
      unfold μ' SCProb.hcMu
      positivity
    set g : (V → Bool) → ℝ := fun τ =>
      if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ' z) then μ' τ else 0 with hgdef
    have hg0 : ∀ τ, (0 : ℝ) ≤ g τ := by
      intro τ
      rw [hgdef]
      dsimp only
      by_cases h : ∀ z ∈ SCCutsPre.bdry d T, τ z = σ' z
      · rw [if_pos h]
        exact (SCProb.hcMu_prob G lam' hlam'0).1 τ
      · rw [if_neg h]
    have hgσ' : g σ' = μ' σ' := by rw [hgdef]; simp
    calc
      (0 : ℝ) < μ' σ' := hμ'σ'pos
      _ = g σ' := hgσ'.symm
      _ ≤ ∑ τ, g τ := Finset.single_le_sum (fun τ _ => hg0 τ) (mem_univ _)
  have hCMapp := hCM V G lam' hlam'0 x (some a) T hT hcrit' hvac'
    0 1 (fun _ : Fin (d + 1) => (0 : ℝ)) hwsupp σ' hmass'
  have hrow : SCCutsPre.rowObs T (0 : ℝ) 1 (fun _ : Fin (d + 1) => (0 : ℝ)) =
      SCCutsPre.occB (T.lab []) := by
    funext τ
    unfold SCCutsPre.rowObs
    simp
  unfold SCCutsPre.Mcut at hCMapp
  rw [hrow] at hCMapp
  have step3 : SCCutsPre.condE μ' (SCCutsPre.bdry d T) (SCCutsPre.occB (T.lab [])) σ' =
      SCHeat.predObs T.S T.P T.lab (fun γ => lam' (T.lab γ)) σ' 1
        (fun _ : Fin (d + 1) => (0 : ℝ)) := by
    rw [hCMapp]
    ring
  unfold fcCut
  change SCCutsPre.condE μ (insert a (SCCutsPre.bdry d T))
    (SCCutsPre.occB (T.lab [])) σ' = _
  rw [step1, step2, step3]

/-- Activities on the free interior determine the prediction. -/
lemma tree_predObs_congr_lam {α : Type} [Fintype α] [DecidableEq α]
    {V : Type} [DecidableEq V] (S P : Finset (List α)) (lab : List α → V)
    {lam lam' : List α → ℝ} (h : ∀ v ∈ S, lam v = lam' v)
    (τ : V → Bool) (a0 : ℝ) (w : α → ℝ) :
    SCHeat.predObs S P lab lam τ a0 w = SCHeat.predObs S P lab lam' τ a0 w := by
  have hwt : ∀ I : SCHeat.Cfg (SCHeat.pinS S P lab τ),
      SCHeat.wt (SCHeat.pinS S P lab τ) lam I = SCHeat.wt (SCHeat.pinS S P lab τ) lam' I := by
    intro I
    unfold SCHeat.wt SCAn.Poisson.hcWt
    apply Finset.prod_congr rfl
    intro v hv
    have hsub : I.1 ⊆ SCHeat.pinS S P lab τ :=
      (SCAn.Poisson.mem_indepSets_iff (SCHeat.treeG α)).1 I.2 |>.1
    exact h v (mem_filter.1 (hsub hv)).1
  unfold SCHeat.predObs SCHeat.hcE SCHeat.hcZ
  congr 1 <;> apply Finset.sum_congr rfl <;> intro I _ <;> rw [hwt I]

/-- Heat's flip bound transported from the regular completion to a real cut frontier. -/
lemma tree_fcCut_flip_majorant {d : ℕ} (hd : 2 ≤ d)
    (hCM : CutMarkovIface d) {K : ℕ} {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {x a : V} {T : Cut V d},
      SCCutsPre.IsCut G d x (some a) T → (∀ v, G.degree v ≤ d + 1) → G.Adj a x →
      SCCutsPre.IsBal d (some a) K T → ∀ z ∈ SCCutsPre.bdry d T, ∀ σ : V → Bool, z ≠ a →
      0 < SCCutsPre.muC G d (Function.update σ z true) →
      0 < SCCutsPre.muC G d (Function.update σ z false) →
      |fcCut G d a T (Function.update σ z true) - fcCut G d a T (Function.update σ z false)| ≤
        ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z),
          C * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) := by
  let K' := max K 1
  have hK' : (1 : ℝ) ≤ (K' : ℝ) := by
    exact_mod_cast (show 1 ≤ K' from le_max_right _ _)
  obtain ⟨C, hC, H⟩ := SCHeat.heat_H13_eps hd (lamc_pos hd) (K' : ℝ) hK' (2 * (d + 1)) ζ hζ
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro V _ _ G _ x a T hT hdeg hadj hbal z hz σ hza hσt hσf
  have hbal' : SCCutsPre.IsBal d (some a) K' T :=
    SCCutsPre.isBal_mono hbal (le_max_left _ _)
  have hzS : z ∉ T.S.image T.lab := by
    rcases mem_image.1 hz with ⟨γ, hγ, hlab⟩
    intro hz'
    rcases mem_image.1 hz' with ⟨v, hv, heq⟩
    exact hT.bdry_out γ hγ v hv (hlab.trans heq.symm)
  have hfilter : (treeFillP T).filter (fun γ => treeFillLab T γ = z) =
      T.P.filter (fun γ => T.lab γ = z) := by
    ext γ
    constructor
    · intro hγ
      obtain ⟨hγ, hlab⟩ := mem_filter.1 hγ
      rcases tree_mem_fillP.1 hγ with hP | ⟨v, hv, i, rfl, hn, hi⟩
      · rw [tree_fillLab_used T (mem_union_right _ hP)] at hlab
        exact mem_filter.2 ⟨hP, hlab⟩
      · rw [tree_fillLab_added T i hn] at hlab
        exact (hzS (mem_image.2 ⟨v, hv, hlab⟩)).elim
    · intro hγ
      obtain ⟨hP, hlab⟩ := mem_filter.1 hγ
      exact mem_filter.2 ⟨tree_mem_fillP.2 (Or.inl hP), by
        rw [tree_fillLab_used T (mem_union_right _ hP)]
        exact hlab⟩
  have hheat := H (Fin (d + 1)) V T.S (treeFillP T) (treeFillLab T)
    (fun γ => Function.update (fun _ => lamc d) a 0 (treeFillLab T γ))
    (tree_fill_pinTree hT hdeg hadj) (tree_fill_isBalanced hT hdeg hbal')
    (tree_fill_multBound hT hdeg) (tree_fill_isCritReg hT hdeg hadj)
    1 (fun _ : Fin (d + 1) => (0 : ℝ)) (by norm_num)
    (treeVac T (Function.update σ a false)) z
  rw [hfilter] at hheat
  have hvac (b : Bool) :
      Function.update (treeVac T (Function.update σ a false)) z b =
        treeVac T (Function.update (Function.update σ z b) a false) := by
    funext y
    by_cases hyz : y = z
    · subst y
      simp [treeVac, hzS, hza]
    by_cases hya : y = a
    · subst y
      simp [treeVac, hyz]
    by_cases hyS : y ∈ T.S.image T.lab
    · simp [treeVac, hyS, hyz, hya]
    · simp [treeVac, hyS, hyz, hya]
  have hfill (τ : V → Bool) :
      SCHeat.predObs T.S T.P T.lab
          (fun γ => Function.update (fun _ => lamc d) a 0 (T.lab γ)) τ 1
          (fun _ : Fin (d + 1) => (0 : ℝ)) =
        SCHeat.predObs T.S (treeFillP T) (treeFillLab T)
          (fun γ => Function.update (fun _ => lamc d) a 0 (treeFillLab T γ))
          (treeVac T τ) 1 (fun _ : Fin (d + 1) => (0 : ℝ)) := by
    rw [← tree_predObs_fill hT (fun γ => Function.update (fun _ => lamc d) a 0 (T.lab γ)) τ 1
      (fun _ : Fin (d + 1) => (0 : ℝ))]
    exact tree_predObs_congr_lam T.S (treeFillP T) (treeFillLab T)
      (fun v hv => by rw [tree_fillLab_used T (mem_union_left _ hv)]) (treeVac T τ) 1
      (fun _ : Fin (d + 1) => (0 : ℝ))
  have hfc (b : Bool) :
      fcCut G d a T (Function.update σ z b) =
        SCHeat.predObs T.S (treeFillP T) (treeFillLab T)
          (fun γ => Function.update (fun _ => lamc d) a 0 (treeFillLab T γ))
          (Function.update (treeVac T (Function.update σ a false)) z b) 1
          (fun _ : Fin (d + 1) => (0 : ℝ)) := by
    have hb : 0 < SCCutsPre.muC G d (Function.update σ z b) := by
      cases b <;> assumption
    rw [tree_fcCut_eq_predObs hd hCM hT _ hb, hfill, ← hvac b]
  rw [hfc true, hfc false]
  exact hheat.trans (Finset.sum_le_sum fun γ _ =>
    mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (show 0 ≤ (d : ℝ) by positivity) (-(1 - ζ) * (γ.length : ℝ))))

lemma tree_fcCut_update_eq_of_not_bdry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a z : V) (T : Cut V d)
    (hza : z ≠ a) (hz : z ∉ SCCutsPre.bdry d T) (σ : V → Bool) :
    fcCut G d a T (Function.update σ z true) = fcCut G d a T (Function.update σ z false) := by
  cases hs : σ z
  · have ht : Function.update σ z true = SCProb.flipAt σ z := by simp [SCProb.flipAt, hs]
    have hf : Function.update σ z false = σ := by simp [hs]
    rw [ht, hf]
    exact tree_fcCut_flip G a z T hza hz σ
  · have ht : Function.update σ z true = σ := by simp [hs]
    have hf : Function.update σ z false = SCProb.flipAt σ z := by simp [SCProb.flipAt, hs]
    rw [ht, hf]
    exact (tree_fcCut_flip G a z T hza hz σ).symm

lemma tree_nestS_flip_pred {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a : V) (T₁ T₂ : Cut V d)
    (σ : V → Bool) :
    nestS G d a T₁ T₂ (SCProb.flipAt σ a) = nestS G d a T₁ T₂ σ := by
  have hupd (T : Cut V d) : Function.update (SCProb.flipAt σ a) a false =
      Function.update σ a false := by
    funext y
    by_cases hy : y = a
    · subst y
      simp [SCProb.flipAt]
    · simp [SCProb.flipAt, Function.update, hy]
  unfold nestS fcCut
  simp only [hupd T₁, hupd T₂]

/-- The quantitative `qW` half of `(N8)` (`levels.md:79,84`). -/
lemma tree_qW_majorant {d : ℕ} (hd : 2 ≤ d) (hCM : CutMarkovIface d)
    {K : ℕ} {ε : ℝ} (hε : 0 < ε) {C1 : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (a : V) (T₁ T₂ : Cut V d) (r : ℕ), 1 ≤ r → ∀ {ct C0 : ℝ},
      TreePairOK G d K ct C0 C1 r a T₁ T₂ → ∀ z σ,
      0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
      |nestS G d a T₁ T₂ σ - nestS G d a T₁ T₂ (SCProb.flipAt σ z)| ≤
        C * Real.exp (ε * r) * qW d a T₁ T₂ z := by
  let M := max C1 0 + 1
  let L := Real.log d
  let ζ := min (1 / 2 : ℝ) (ε / (2 * M * L))
  have hM : 0 < M := by dsimp [M]; positivity
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hL : 0 < L := Real.log_pos hd1
  have hζ : 0 < ζ := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨C, hC, H⟩ := tree_fcCut_flip_majorant hd hCM (K := K) hζ
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C, hC0, ?_⟩
  intro V _ _ G _ hdeg a T₁ T₂ r hr ct C0 hOK z σ hσ hσflip
  rcases hOK with ⟨hadj, hcut1, hcut2, hgeo, hshort, hbal1, hbal2, hwin1, hwin2⟩
  have hpos : ∀ b : Bool, 0 < SCCutsPre.muC G d (Function.update σ z b) := by
    intro b
    cases b
    · cases hs : σ z
      · have heq : Function.update σ z false = σ := by
          rw [← hs]
          exact Function.update_eq_self z σ
        rw [heq]
        exact hσ
      · have heq : Function.update σ z false = SCProb.flipAt σ z := by
          simp [SCProb.flipAt, hs]
        rw [heq]
        exact hσflip
    · cases hs : σ z
      · have heq : Function.update σ z true = SCProb.flipAt σ z := by
          simp [SCProb.flipAt, hs]
        rw [heq]
        exact hσflip
      · have heq : Function.update σ z true = σ := by
          rw [← hs]
          exact Function.update_eq_self z σ
        rw [heq]
        exact hσ
  by_cases hza : z = a
  · subst z
    rw [tree_nestS_flip_pred]
    simp [qW]
  have hbound : ∀ (T : Cut V d), SCCutsPre.IsCut G d (T₂.lab []) (some a) T →
      SCCutsPre.IsBal d (some a) K T → LeafWin T (ct * r - C0) (C1 * r) →
      |fcCut G d a T (Function.update σ z true) - fcCut G d a T (Function.update σ z false)| ≤
        C * Real.exp (ε * r) * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z),
          ((d : ℝ)⁻¹) ^ γ.length := by
    intro T hT hbal hwin
    by_cases hz : z ∈ SCCutsPre.bdry d T
    · have hheat := H hT hdeg hadj hbal z hz σ hza (hpos true) (hpos false)
      calc
        |fcCut G d a T (Function.update σ z true) - fcCut G d a T (Function.update σ z false)| ≤
            ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z),
              C * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ)) := hheat
        _ ≤ ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z),
              C * Real.exp (ε * r) * ((d : ℝ)⁻¹) ^ γ.length := by
          apply Finset.sum_le_sum
          intro γ hγ
          have hγP := (mem_filter.1 hγ).1
          have hlen := (hwin.1 γ hγP).2
          have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
          have hC1 : 0 ≤ C1 := by
            have hlen0 : (0 : ℝ) ≤ γ.length := Nat.cast_nonneg _
            nlinarith
          have hC1M : C1 ≤ M := by
            dsimp [M]
            linarith [le_max_left C1 0]
          have hlenM : (γ.length : ℝ) ≤ M * r :=
            hlen.trans (mul_le_mul_of_nonneg_right hC1M hr0.le)
          have hζle : ζ ≤ ε / (2 * M * L) := min_le_right _ _
          have hscaled : ζ * (2 * M * L) ≤ ε := (le_div_iff₀ (by positivity)).1 hζle
          have hprod : ζ * L * M ≤ ε / 2 := by nlinarith
          have hlog : L * (ζ * (γ.length : ℝ)) ≤ ε * r := by
            calc
              L * (ζ * (γ.length : ℝ)) = (ζ * L) * γ.length := by ring
              _ ≤ (ζ * L) * (M * r) :=
                mul_le_mul_of_nonneg_left hlenM (mul_nonneg hζ.le hL.le)
              _ = (ζ * L * M) * r := by ring
              _ ≤ (ε / 2) * r := mul_le_mul_of_nonneg_right hprod hr0.le
              _ ≤ ε * r := by nlinarith
          have hexp : Real.exp (L * (ζ * (γ.length : ℝ))) ≤ Real.exp (ε * r) :=
            Real.exp_le_exp.2 hlog
          rw [show -(1 - ζ) * (γ.length : ℝ) = -(γ.length : ℝ) + ζ * γ.length by ring,
            Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, ← inv_pow,
            Real.rpow_def_of_pos hd0]
          calc
            C * (((d : ℝ)⁻¹) ^ γ.length * Real.exp (L * (ζ * (γ.length : ℝ)))) =
                C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (L * (ζ * (γ.length : ℝ))) := by ring
            _ ≤ C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (ε * r) :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg hC0 (by positivity))
            _ = C * Real.exp (ε * r) * ((d : ℝ)⁻¹) ^ γ.length := by ring
        _ = C * Real.exp (ε * r) * ∑ γ ∈ T.P.filter (fun γ => T.lab γ = z),
              ((d : ℝ)⁻¹) ^ γ.length := by rw [Finset.mul_sum]
    · rw [tree_fcCut_update_eq_of_not_bdry G a z T hza hz]
      simp only [sub_self, abs_zero]
      positivity
  have hCexp : 1 ≤ C * Real.exp (ε * r) := by
    have hexp : 1 ≤ Real.exp (ε * r) :=
      Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg _))
    nlinarith
  have h1 : |fcCut G d a T₁ (Function.update σ z true) -
      fcCut G d a T₁ (Function.update σ z false)| ≤
      C * Real.exp (ε * r) * ∑ γ ∈ T₁.P.filter (fun γ => T₁.lab γ = z),
        ((d : ℝ)⁻¹) ^ γ.length := by
    rcases hcut1 with hc1 | hp1
    · exact hbound T₁ hc1 hbal1 hwin1
    · have hμ : ∀ η, 0 ≤ SCCutsPre.muC G d η :=
        (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
      have hfc (b : Bool) : fcCut G d a T₁ (Function.update σ z b) =
          SCCutsPre.occB (T₁.lab []) (Function.update (Function.update σ z b) a false) := by
        unfold fcCut
        simp only [SCCutsPre.bdry, hp1.2.1, image_singleton]
        rw [condE_occ_self hμ _ (T₁.lab []) (by simp) _
          (tree_muC_update_false_pos G hd a _ (hpos b))]
      by_cases hroot : T₁.lab [] = z
      · have hf : T₁.P.filter (fun γ => T₁.lab γ = z) = {[]} := by
          rw [hp1.2.1]
          simp [hroot]
        have hna : T₁.lab [] ≠ a := hroot ▸ hza
        have hocc (b : Bool) :
            SCCutsPre.occB (T₁.lab []) (Function.update (Function.update σ z b) a false) =
              SCCutsPre.occB (T₁.lab []) (Function.update σ z b) := by
          unfold SCCutsPre.occB
          simp [Function.update, hna]
        rw [hf, hfc true, hfc false, hocc true, hocc false]
        simp only [sum_singleton, List.length_nil, pow_zero]
        calc
          |SCCutsPre.occB (T₁.lab []) (Function.update σ z true) -
              SCCutsPre.occB (T₁.lab []) (Function.update σ z false)| ≤ 1 := by
                unfold SCCutsPre.occB
                split_ifs <;> norm_num
          _ ≤ C * Real.exp (ε * r) := hCexp
          _ = C * Real.exp (ε * r) * 1 := by ring
      · have hf : T₁.P.filter (fun γ => T₁.lab γ = z) = ∅ := by
          rw [hp1.2.1]
          simp [hroot]
        rw [hf, hfc true, hfc false]
        have heq : SCCutsPre.occB (T₁.lab [])
              (Function.update (Function.update σ z true) a false) =
            SCCutsPre.occB (T₁.lab []) (Function.update (Function.update σ z false) a false) := by
          unfold SCCutsPre.occB
          by_cases hna : T₁.lab [] = a
          · simp [Function.update, hna]
          · simp [Function.update, hna, hroot]
        rw [heq]
        simp
  have h2 := hbound T₂ hcut2 hbal2 hwin2
  have hdiff : |nestS G d a T₁ T₂ (Function.update σ z true) -
      nestS G d a T₁ T₂ (Function.update σ z false)| ≤
      C * Real.exp (ε * r) *
        ((∑ γ ∈ T₁.P.filter (fun γ => T₁.lab γ = z), ((d : ℝ)⁻¹) ^ γ.length) +
          ∑ γ ∈ T₂.P.filter (fun γ => T₂.lab γ = z), ((d : ℝ)⁻¹) ^ γ.length) := by
    calc
      |nestS G d a T₁ T₂ (Function.update σ z true) -
          nestS G d a T₁ T₂ (Function.update σ z false)| =
          |(fcCut G d a T₁ (Function.update σ z true) -
              fcCut G d a T₁ (Function.update σ z false)) -
            (fcCut G d a T₂ (Function.update σ z true) -
              fcCut G d a T₂ (Function.update σ z false))| := by
                congr 1
                unfold nestS
                ring
      _ ≤ |fcCut G d a T₁ (Function.update σ z true) -
              fcCut G d a T₁ (Function.update σ z false)| +
            |fcCut G d a T₂ (Function.update σ z true) -
              fcCut G d a T₂ (Function.update σ z false)| := by
                simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
                  (fcCut G d a T₁ (Function.update σ z true) -
                    fcCut G d a T₁ (Function.update σ z false))
                  (-(fcCut G d a T₂ (Function.update σ z true) -
                    fcCut G d a T₂ (Function.update σ z false)))
      _ ≤ C * Real.exp (ε * r) *
              (∑ γ ∈ T₁.P.filter (fun γ => T₁.lab γ = z), ((d : ℝ)⁻¹) ^ γ.length) +
            C * Real.exp (ε * r) *
              (∑ γ ∈ T₂.P.filter (fun γ => T₂.lab γ = z), ((d : ℝ)⁻¹) ^ γ.length) :=
        add_le_add h1 h2
      _ = C * Real.exp (ε * r) *
        ((∑ γ ∈ T₁.P.filter (fun γ => T₁.lab γ = z), ((d : ℝ)⁻¹) ^ γ.length) +
          ∑ γ ∈ T₂.P.filter (fun γ => T₂.lab γ = z), ((d : ℝ)⁻¹) ^ γ.length) := by ring
  cases hs : σ z
  · have heq : Function.update σ z true = SCProb.flipAt σ z := by simp [SCProb.flipAt, hs]
    have heq' : Function.update σ z false = σ := by simp [hs]
    rw [qW, if_neg hza]
    simpa only [heq, heq', abs_sub_comm] using hdiff
  · have heq : Function.update σ z false = SCProb.flipAt σ z := by simp [SCProb.flipAt, hs]
    have heq' : Function.update σ z true = σ := by simp [hs]
    rw [qW, if_neg hza]
    simpa only [heq, heq', abs_sub_comm] using hdiff

/-- A conditioned occupancy is a probability (`SCCutsPreDefs.lean:259,265`). -/
lemma tree_condE_occB_mem_Icc {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) (x : V) (σ : V → Bool) :
    0 ≤ SCCutsPre.condE μ B (SCCutsPre.occB x) σ ∧
      SCCutsPre.condE μ B (SCCutsPre.occB x) σ ≤ 1 := by
  have hocc : ∀ τ : V → Bool, 0 ≤ SCCutsPre.occB x τ ∧ SCCutsPre.occB x τ ≤ 1 := by
    intro τ; unfold SCCutsPre.occB; split_ifs <;> norm_num
  unfold SCCutsPre.condE
  set num := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0
  set den := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  have hnum0 : 0 ≤ num := Finset.sum_nonneg fun τ _ => by
    split_ifs
    · exact mul_nonneg (hμ τ) (hocc τ).1
    · exact le_rfl
  have hden0 : 0 ≤ den := Finset.sum_nonneg fun τ _ => by
    split_ifs
    · exact hμ τ
    · exact le_rfl
  have hle : num ≤ den := Finset.sum_le_sum fun τ _ => by
    split_ifs
    · exact mul_le_of_le_one_right (hμ τ) (hocc τ).2
    · exact le_rfl
  refine ⟨div_nonneg hnum0 hden0, ?_⟩
  rcases hden0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).2 hle

/-- A forecast is a probability (`SCLevelsDefs.lean:196`). -/
lemma tree_fcCut_mem_Icc {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (a : V) (T : Cut V d)
    (σ : V → Bool) : 0 ≤ fcCut G d a T σ ∧ fcCut G d a T σ ≤ 1 := by
  have hμ : ∀ η, 0 ≤ SCCutsPre.muC G d η :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
  unfold fcCut
  exact tree_condE_occB_mem_Icc hμ _ _ _

/-- A nested change is bounded by `1` (`SCLevelsDefs.lean:203`). -/
lemma tree_abs_nestS_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (a : V) (T₁ T₂ : Cut V d)
    (σ : V → Bool) : |nestS G d a T₁ T₂ σ| ≤ 1 := by
  obtain ⟨h10, h11⟩ := tree_fcCut_mem_Icc G hd a T₁ σ
  obtain ⟨h20, h21⟩ := tree_fcCut_mem_Icc G hd a T₂ σ
  unfold nestS
  rw [abs_le]
  constructor <;> linarith

/-- A nested change depends on the configuration only at the two real frontiers. -/
lemma tree_nestS_congr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a : V) (T₁ T₂ : Cut V d) {σ τ : V → Bool}
    (h : ∀ z ∈ SCCutsPre.bdry d T₁ ∪ SCCutsPre.bdry d T₂, σ z = τ z) :
    nestS G d a T₁ T₂ σ = nestS G d a T₁ T₂ τ := by
  have key : ∀ T : Cut V d, (∀ z ∈ SCCutsPre.bdry d T, σ z = τ z) →
      fcCut G d a T σ = fcCut G d a T τ := by
    intro T hT
    unfold fcCut
    refine tree_condE_congr _ _ _ (fun y hy => ?_)
    by_cases hya : y = a
    · subst y; simp
    · simp only [Function.update_of_ne hya false σ, Function.update_of_ne hya false τ]
      exact hT y ((mem_insert.1 hy).resolve_left hya)
  unfold nestS
  rw [key T₁ (fun z hz => h z (mem_union_left _ hz)),
    key T₂ (fun z hz => h z (mem_union_right _ hz))]

/-- A forecast depends on its cut only through the root label and the real frontier
(`SCLevelsDefs.lean:196`). -/
lemma tree_fcCut_of_bdry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a : V) (T T' : Cut V d)
    (hb : SCCutsPre.bdry d T = SCCutsPre.bdry d T') (hroot : T.lab [] = T'.lab [])
    (σ : V → Bool) : fcCut G d a T σ = fcCut G d a T' σ := by
  unfold fcCut
  rw [hb, hroot]

/-- Equal root labels and equal real frontiers give a vanishing nested change. -/
lemma tree_nestS_eq_zero_of_bdry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a : V) (T₁ T₂ : Cut V d)
    (hb : SCCutsPre.bdry d T₁ = SCCutsPre.bdry d T₂) (hroot : T₁.lab [] = T₂.lab [])
    (σ : V → Bool) : nestS G d a T₁ T₂ σ = 0 := by
  unfold nestS
  rw [tree_fcCut_of_bdry G a T₁ T₂ hb hroot]
  ring


/-! ## The exact Doob expansion of the cut branch (2026-12-25 afternoon) -/

/-- Agreement with an update on `insert w B` splits as agreement on `B` and the value at `w`. -/
lemma tree_agree_insert_update {V : Type} [DecidableEq V] {B : Finset V} {w : V} (hw : w ∉ B)
    (σ τ : V → Bool) (s : Bool) :
    (∀ z ∈ insert w B, τ z = Function.update σ w s z) ↔ ((∀ z ∈ B, τ z = σ z) ∧ τ w = s) := by
  constructor
  · intro h
    refine ⟨fun z hz => ?_, by simpa using h w (mem_insert_self _ _)⟩
    have hzw : z ≠ w := fun e => hw (e ▸ hz)
    simpa [Function.update_of_ne hzw] using h z (mem_insert_of_mem hz)
  · rintro ⟨h, hs⟩ z hz
    rcases mem_insert.1 hz with rfl | hz
    · simpa using hs
    · have hzw : z ≠ w := fun e => hw (e ▸ hz)
      simpa [Function.update_of_ne hzw] using h z hz

/-- The `B`-fibre sum splits by the value at `w`. -/
lemma tree_fib_split {V : Type} [Fintype V] [DecidableEq V] (B : Finset V) (w : V)
    (σ : V → Bool) (g : (V → Bool) → ℝ) :
    (∑ τ, if (∀ z ∈ B, τ z = σ z) then g τ else 0) =
      (∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = true) then g τ else 0) +
        ∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = false) then g τ else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun τ _ => ?_
  by_cases h : ∀ z ∈ B, τ z = σ z <;> cases hτ : τ w <;> simp [h]

/-- **Doob increment** of conditioning on one more site (finite law, `0/0 = 0`). -/
lemma tree_condE_doob {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) {B : Finset V} {w : V} (hw : w ∉ B) (f : (V → Bool) → ℝ)
    (σ : V → Bool) (hσ : 0 < μ σ) :
    SCCutsPre.condE μ (insert w B) f σ - SCCutsPre.condE μ B f σ =
      (SCCutsPre.condE μ (insert w B) f (Function.update σ w true) -
          SCCutsPre.condE μ (insert w B) f (Function.update σ w false)) *
        (SCCutsPre.occB w σ - SCCutsPre.condE μ B (SCCutsPre.occB w) σ) := by
  set N : Bool → ℝ := fun s => ∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = s) then μ τ * f τ else 0
    with hN
  set M : Bool → ℝ := fun s => ∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = s) then μ τ else 0
    with hM
  have hupd : ∀ s, SCCutsPre.condE μ (insert w B) f (Function.update σ w s) = N s / M s := by
    intro s
    unfold SCCutsPre.condE
    simp only [tree_agree_insert_update hw, hN, hM]
  have hself : σ = Function.update σ w (σ w) := by simp
  have hB : SCCutsPre.condE μ B f σ = (N true + N false) / (M true + M false) := by
    unfold SCCutsPre.condE
    rw [tree_fib_split B w σ (fun τ => μ τ * f τ), tree_fib_split B w σ μ]
  have hocc : SCCutsPre.condE μ B (SCCutsPre.occB w) σ = M true / (M true + M false) := by
    unfold SCCutsPre.condE
    rw [tree_fib_split B w σ (fun τ => μ τ * SCCutsPre.occB w τ), tree_fib_split B w σ μ]
    congr 1
    have h0 : (∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = false) then
        μ τ * SCCutsPre.occB w τ else 0) = 0 := by
      refine sum_eq_zero fun τ _ => ?_
      split_ifs with h
      · simp [SCCutsPre.occB, h.2]
      · rfl
    rw [h0, add_zero]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · simp [SCCutsPre.occB, h.2]
    · rfl
  have hM0 : ∀ s, 0 ≤ M s := fun s => sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ]
  have hNz : ∀ s, M s = 0 → N s = 0 := by
    intro s hs
    have hall := (sum_eq_zero_iff_of_nonneg (fun τ _ => by
      split_ifs
      · exact hμ τ
      · exact le_rfl)).1 hs
    refine sum_eq_zero fun τ hτ => ?_
    have := hall τ hτ
    split_ifs at this ⊢ with h
    · rw [this, zero_mul]
    · rfl
  have hMσ : 0 < M (σ w) := by
    have hle := single_le_sum (s := univ)
      (f := fun τ => if ((∀ z ∈ B, τ z = σ z) ∧ τ w = σ w) then μ τ else 0)
      (fun τ _ => by split_ifs <;> simp [hμ τ]) (mem_univ σ)
    simp only [and_self, implies_true, if_true] at hle
    exact lt_of_lt_of_le hσ hle
  have hcur : SCCutsPre.condE μ (insert w B) f σ = N (σ w) / M (σ w) := by
    conv_lhs => rw [hself]
    exact hupd (σ w)
  rw [hcur, hB, hocc, hupd true, hupd false]
  cases hs : σ w
  · rw [hs] at hMσ
    have hocc0 : SCCutsPre.occB w σ = 0 := by simp [SCCutsPre.occB, hs]
    rw [hocc0]
    rcases (hM0 true).eq_or_lt with h1 | h1
    · rw [← h1, hNz true h1.symm]; simp
    · field_simp; ring
  · rw [hs] at hMσ
    have hocc1 : SCCutsPre.occB w σ = 1 := by simp [SCCutsPre.occB, hs]
    rw [hocc1]
    rcases (hM0 false).eq_or_lt with h1 | h1
    · rw [← h1, hNz false h1.symm]; simp [div_self hMσ.ne']
    · field_simp; ring

/-- A function constant on the `B`-fibre of `σ` is its own conditional expectation there. -/
lemma tree_condE_of_const {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) (f : (V → Bool) → ℝ) (σ : V → Bool) (hσ : 0 < μ σ)
    (hf : ∀ τ, (∀ z ∈ B, τ z = σ z) → f τ = f σ) :
    SCCutsPre.condE μ B f σ = f σ := by
  unfold SCCutsPre.condE
  have hnum : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) =
      f σ * ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · rw [hf τ h, mul_comm]
    · simp
  have hden : 0 < ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0 := by
    have hle := single_le_sum (s := univ)
      (f := fun τ => if (∀ z ∈ B, τ z = σ z) then μ τ else 0)
      (fun τ _ => by split_ifs <;> simp [hμ τ]) (mem_univ σ)
    simp only [implies_true, if_true] at hle
    exact lt_of_lt_of_le hσ hle
  rw [hnum, mul_div_cancel_right₀ _ hden.ne']

/-- **Tower rule** for nested conditioning sets. -/
lemma tree_condE_tower {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) {B B' : Finset V} (hBB : B ⊆ B') (g : (V → Bool) → ℝ)
    (σ : V → Bool) :
    SCCutsPre.condE μ B (SCCutsPre.condE μ B' g) σ = SCCutsPre.condE μ B g σ := by
  set M' : (V → Bool) → ℝ := fun τ => ∑ ρ, if (∀ z ∈ B', ρ z = τ z) then μ ρ else 0 with hM'
  have hfib : ∀ ρ τ, (∀ z ∈ B', ρ z = τ z) → M' ρ = M' τ := by
    intro ρ τ h
    simp only [hM']
    refine sum_congr rfl fun υ _ => ?_
    have : (∀ z ∈ B', υ z = ρ z) ↔ (∀ z ∈ B', υ z = τ z) :=
      ⟨fun h' z hz => (h' z hz).trans (h z hz), fun h' z hz => (h' z hz).trans (h z hz).symm⟩
    simp only [this]
  have hinner : ∀ τ, μ τ * SCCutsPre.condE μ B' g τ =
      ∑ ρ, if (∀ z ∈ B', ρ z = τ z) then μ τ * (μ ρ * g ρ) / M' ρ else 0 := by
    intro τ
    unfold SCCutsPre.condE
    rw [mul_div_assoc', mul_sum, sum_div]
    refine sum_congr rfl fun ρ _ => ?_
    split_ifs with h
    · rw [hfib ρ τ h]
    · simp
  unfold SCCutsPre.condE
  congr 1
  calc (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.condE μ B' g τ else 0)
      = ∑ τ, ∑ ρ, if ((∀ z ∈ B, τ z = σ z) ∧ ∀ z ∈ B', ρ z = τ z) then
          μ τ * (μ ρ * g ρ) / M' ρ else 0 := by
        refine sum_congr rfl fun τ _ => ?_
        split_ifs with h
        · rw [hinner τ]
          refine sum_congr rfl fun ρ _ => ?_
          by_cases h' : ∀ z ∈ B', ρ z = τ z
          · rw [if_pos h', if_pos ⟨h, h'⟩]
          · rw [if_neg h', if_neg (fun hh => h' hh.2)]
        · refine (sum_eq_zero fun ρ _ => ?_).symm
          rw [if_neg (fun hh => h hh.1)]
    _ = ∑ ρ, ∑ τ, if ((∀ z ∈ B, ρ z = σ z) ∧ ∀ z ∈ B', τ z = ρ z) then
          μ τ * (μ ρ * g ρ) / M' ρ else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => ?_
        have : ((∀ z ∈ B, τ z = σ z) ∧ ∀ z ∈ B', ρ z = τ z) ↔
            ((∀ z ∈ B, ρ z = σ z) ∧ ∀ z ∈ B', τ z = ρ z) := by
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨fun z hz => (h2 z (hBB hz)).trans (h1 z hz), fun z hz => (h2 z hz).symm⟩
          · rintro ⟨h1, h2⟩
            exact ⟨fun z hz => (h2 z (hBB hz)).trans (h1 z hz), fun z hz => (h2 z hz).symm⟩
        simp only [this]
    _ = ∑ ρ, if (∀ z ∈ B, ρ z = σ z) then μ ρ * g ρ else 0 := by
        refine sum_congr rfl fun ρ _ => ?_
        split_ifs with h
        · have hsum : (∑ τ, if ((∀ z ∈ B, ρ z = σ z) ∧ ∀ z ∈ B', τ z = ρ z) then
              μ τ * (μ ρ * g ρ) / M' ρ else 0) = (μ ρ * g ρ) / M' ρ * M' ρ := by
            simp only [hM', mul_sum]
            refine sum_congr rfl fun τ _ => ?_
            by_cases h2 : ∀ z ∈ B', τ z = ρ z
            · rw [if_pos ⟨h, h2⟩, if_pos h2]; ring
            · rw [if_neg (fun hh => h2 hh.2), if_neg h2]; ring
          rw [hsum]
          by_cases hM : M' ρ = 0
          · have hρ : μ ρ = 0 := by
              have hall := (sum_eq_zero_iff_of_nonneg (fun τ _ => by
                split_ifs
                · exact hμ τ
                · exact le_rfl)).1 hM ρ (mem_univ _)
              simpa using hall
            rw [hM, hρ]; simp
          · field_simp
        · exact sum_eq_zero fun τ _ => by rw [if_neg (fun hh => h hh.1)]

/-- Conditional expectations agree when the integrands agree on the charged part of the fibre. -/
lemma tree_condE_congr_fun {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V) {f g : (V → Bool) → ℝ} (σ : V → Bool)
    (h : ∀ τ, (∀ z ∈ B, τ z = σ z) → 0 < μ τ → f τ = g τ) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ B g σ := by
  unfold SCCutsPre.condE
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  split_ifs with hτ
  · rcases (hμ τ).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · rw [h τ hτ h0]
  · rfl

/-- Interior labels of the shallower tree avoid the deeper frontier. -/
lemma tree_S₁_not_bdry₂ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V} {T₁ T₂ : Cut V d}
    (hcut2 : SCCutsPre.IsCut G d x (some a) T₂) (hsh : SCCutsPre.IsShortening d T₁ T₂) :
    ∀ γ ∈ T₁.S, T₁.lab γ ∉ SCCutsPre.bdry d T₂ := by
  intro γ hγ hb
  obtain ⟨β, hβ, hlab⟩ := mem_image.1 hb
  have hγ2 : γ ∈ T₂.S := hsh.1 hγ
  have he : T₁.lab γ = T₂.lab γ := hsh.2.2 γ (mem_union_left _ hγ)
  exact hcut2.bdry_out β hβ γ hγ2 (hlab.trans he)

/-- **Tower + Markov**: on the vacant fibre, the deeper forecast is the conditional mean of the
shallower one given the deeper frontier (`levels.md:86`). -/
lemma tree_condE_fc₁_vacant {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {x a : V} {T₁ T₂ : Cut V d}
    (hcut1 : SCCutsPre.IsCut G d x (some a) T₁) (hcut2 : SCCutsPre.IsCut G d x (some a) T₂)
    (hsh : SCCutsPre.IsShortening d T₁ T₂) (σ : V → Bool) (ha : σ a = false) :
    SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂)) (fcCut G d a T₁) σ =
      fcCut G d a T₂ σ := by
  have hμ : ∀ τ, 0 ≤ SCCutsPre.muC G d τ :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
  have hFF := (CritFPTAS.SCCutsP2.N.frow_eq_fwdPart hd (CritFPTAS.SCCutsP2.N.condE_sep_fwd hd)).1
  have hupd : Function.update σ a false = σ := by rw [← ha]; exact Function.update_eq_self a σ
  have hsub : insert a (SCCutsPre.bdry d T₂) ⊆
      insert a (SCCutsPre.bdry d T₁ ∪ SCCutsPre.bdry d T₂) :=
    insert_subset_insert _ subset_union_right
  rw [tree_condE_congr_fun hμ _ σ (g := SCCutsPre.condE (SCCutsPre.muC G d)
      (insert a (SCCutsPre.bdry d T₁ ∪ SCCutsPre.bdry d T₂)) (SCCutsPre.occB x)) ?_,
    tree_condE_tower hμ hsub]
  · unfold fcCut
    rw [hupd, hcut2.root_lab]
  · intro τ hτ hτμ
    have hτa : τ a = false := by rw [hτ a (mem_insert_self _ _), ha]
    have hτu : Function.update τ a false = τ := by
      rw [← hτa]; exact Function.update_eq_self a τ
    have h := hFF V G (SCCutsPre.bdry d T₂) a x T₁ hcut1
      (tree_S₁_not_bdry₂ hcut2 hsh) τ hτμ
    unfold fcCut
    rw [hcut1.root_lab, ← h, hτu]

/-- The Doob increments of exposing the sites `ws` one at a time after `B`. -/
def treeDoob {V : Type} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) :
    Finset V → List V → (V → Bool) → ℝ
  | _, [], _ => 0
  | B, w :: ws, σ =>
      (SCCutsPre.condE μ (insert w B) f (Function.update σ w true) -
          SCCutsPre.condE μ (insert w B) f (Function.update σ w false)) *
        (SCCutsPre.occB w σ - SCCutsPre.condE μ B (SCCutsPre.occB w) σ) +
      treeDoob μ f (insert w B) ws σ

/-- **Doob telescoping** along an exposure list. -/
lemma treeDoob_eq {V : Type} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ τ, 0 ≤ μ τ) (f : (V → Bool) → ℝ) (σ : V → Bool) (hσ : 0 < μ σ) :
    ∀ (ws : List V) (B : Finset V), ws.Nodup → (∀ w ∈ ws, w ∉ B) →
      SCCutsPre.condE μ (B ∪ ws.toFinset) f σ - SCCutsPre.condE μ B f σ = treeDoob μ f B ws σ := by
  intro ws
  induction ws with
  | nil => intro B _ _; simp [treeDoob]
  | cons w ws ih =>
    intro B hnd hout
    have hw : w ∉ B := hout w (by simp)
    have hnd' := List.nodup_cons.1 hnd
    have hout' : ∀ v ∈ ws, v ∉ insert w B := by
      intro v hv hv'
      rcases mem_insert.1 hv' with rfl | hv'
      · exact hnd'.1 hv
      · exact hout v (by simp [hv]) hv'
    have hset : B ∪ (w :: ws).toFinset = insert w B ∪ ws.toFinset := by
      ext z; simp
    rw [hset, treeDoob, ← ih (insert w B) hnd'.2 hout', ← tree_condE_doob hμ hw f σ hσ]
    ring

/-- A forecast depends on the configuration only on its real frontier. -/
lemma tree_fcCut_congr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (a : V) (T : Cut V d) {σ τ : V → Bool}
    (h : ∀ z ∈ SCCutsPre.bdry d T, σ z = τ z) : fcCut G d a T σ = fcCut G d a T τ := by
  unfold fcCut
  refine tree_condE_congr _ _ _ (fun y hy => ?_)
  by_cases hya : y = a
  · subst y; simp
  · simp only [Function.update_of_ne hya false σ, Function.update_of_ne hya false τ]
    exact h y ((mem_insert.1 hy).resolve_left hya)

/-- **Exact Doob expansion of a nested change** along any enumeration `L` of the deeper interior:
the increments plus the predecessor term `E[f | σ_a, σ_{B₂}] − t(T₂)` (`levels.md:86–94`). -/
lemma tree_nestS_doob {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {x a : V} {T₁ T₂ : Cut V d}
    (hcut2 : SCCutsPre.IsCut G d x (some a) T₂) (hsh : SCCutsPre.IsShortening d T₁ T₂)
    (L : List (Wd d)) (hL : L.Nodup) (hLS : ∀ γ ∈ L, γ ∈ T₂.S) (hcov : ∀ γ ∈ T₂.S, γ ∈ L)
    (σ : V → Bool) (hσ : 0 < SCCutsPre.muC G d σ) :
    nestS G d a T₁ T₂ σ =
      treeDoob (SCCutsPre.muC G d) (fcCut G d a T₁) (insert a (SCCutsPre.bdry d T₂))
          (L.map T₂.lab) σ +
        (SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂))
            (fcCut G d a T₁) σ - fcCut G d a T₂ σ) := by
  have hμ : ∀ τ, 0 ≤ SCCutsPre.muC G d τ :=
    (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
  have hnd : (L.map T₂.lab).Nodup :=
    hL.map_on fun γ hγ γ' hγ' h => hcut2.inj (hLS γ hγ) (hLS γ' hγ') h
  have hout : ∀ w ∈ L.map T₂.lab, w ∉ insert a (SCCutsPre.bdry d T₂) := by
    intro w hw hw'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hw
    rcases mem_insert.1 hw' with h | h
    · exact hcut2.pre_out a rfl γ (hLS γ hγ) h
    · obtain ⟨β, hβ, hlab⟩ := mem_image.1 h
      exact hcut2.bdry_out β hβ γ (hLS γ hγ) hlab
  have htel := treeDoob_eq hμ (fcCut G d a T₁) σ hσ (L.map T₂.lab) _ hnd hout
  have hfin : SCCutsPre.condE (SCCutsPre.muC G d)
      (insert a (SCCutsPre.bdry d T₂) ∪ (L.map T₂.lab).toFinset) (fcCut G d a T₁) σ =
      fcCut G d a T₁ σ := by
    refine tree_condE_of_const hμ _ _ σ hσ fun τ hτ => ?_
    refine tree_fcCut_congr G a T₁ fun z hz => hτ z ?_
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hz
    have he : T₁.lab γ = T₂.lab γ := hsh.2.2 γ (mem_union_right _ hγ)
    rw [he]
    rcases mem_union.1 (hsh.2.1 hγ) with h | h
    · exact mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨γ, hcov γ h, rfl⟩))
    · exact mem_union_left _ (mem_insert_of_mem (mem_image.2 ⟨γ, h, rfl⟩))
  rw [← htel, hfin]
  unfold nestS
  ring

/-! ### Subtrees of a cut (copied from the private lemmas of `SCLevelsN_win.lean:24–767`) -/

lemma tree_mem_sub_S {V : Type} {d : ℕ} {T : Cut V d} {y δ : Wd d} :
    δ ∈ (subCut T y).S ↔ y ++ δ ∈ T.S := by
  constructor
  · intro h
    simp only [subCut, mem_image, mem_filter] at h
    obtain ⟨γ, ⟨hγ, hy⟩, rfl⟩ := h
    rw [List.prefix_append_drop hy] at hγ
    exact hγ
  · intro h
    simp only [subCut, mem_image, mem_filter]
    exact ⟨y ++ δ, ⟨h, List.prefix_append _ _⟩, by simp⟩

lemma tree_mem_sub_P {V : Type} {d : ℕ} {T : Cut V d} {y δ : Wd d} :
    δ ∈ (subCut T y).P ↔ y ++ δ ∈ T.P := by
  constructor
  · intro h
    simp only [subCut, mem_image, mem_filter] at h
    obtain ⟨γ, ⟨hγ, hy⟩, rfl⟩ := h
    rw [List.prefix_append_drop hy] at hγ
    exact hγ
  · intro h
    simp only [subCut, mem_image, mem_filter]
    exact ⟨y ++ δ, ⟨h, List.prefix_append _ _⟩, by simp⟩


def treeSubPre {V : Type} {d : ℕ} (pre : Option V) (T : Cut V d) (y : Wd d) : Option V :=
  if y = [] then pre else some (T.lab y.dropLast)

lemma tree_isCut_sub {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} (hT : SCCutsPre.IsCut G d x pre T) (hy : y ∈ T.S) :
    SCCutsPre.IsCut G d (T.lab y) (treeSubPre pre T y) (subCut T y) := by
  classical
  have hold : ∀ δ ∈ (subCut T y).S ∪ (subCut T y).P, y ++ δ ∈ T.S ∪ T.P := by
    intro δ hδ
    rcases mem_union.1 hδ with h | h
    · exact mem_union_left _ (tree_mem_sub_S.1 h)
    · exact mem_union_right _ (tree_mem_sub_P.1 h)
  refine
    { root_mem := tree_mem_sub_S.2 (by simpa using hy)
      root_lab := by simp [subCut]
      disj := ?_
      par_mem := ?_
      adj := ?_
      inj := ?_
      bdry_out := ?_
      kids_inj := ?_
      complete := ?_
      no_back := ?_
      pre_out := ?_ }
  · rw [Finset.disjoint_left]
    intro δ hS hP
    exact Finset.disjoint_left.1 hT.disj (tree_mem_sub_S.1 hS) (tree_mem_sub_P.1 hP)
  · intro δ hδ hne
    apply tree_mem_sub_S.2
    have hp := hT.par_mem (y ++ δ) (hold δ hδ) (by simp [hne])
    simpa [List.dropLast_append_of_ne_nil hne] using hp
  · intro δ hδ hne
    have ha := hT.adj (y ++ δ) (hold δ hδ) (by simp [hne])
    simpa [subCut, List.dropLast_append_of_ne_nil hne] using ha
  · intro δ₁ hδ₁ δ₂ hδ₂ heq
    have he := hT.inj (tree_mem_sub_S.1 hδ₁) (tree_mem_sub_S.1 hδ₂) heq
    exact List.append_right_injective y he
  · intro δ hδ δ' hδ' heq
    exact hT.bdry_out _ (tree_mem_sub_P.1 hδ) _ (tree_mem_sub_S.1 hδ') heq
  · intro δ i j hi hj heq
    apply hT.kids_inj (y ++ δ) i j
    · simpa [List.append_assoc] using hold (δ ++ [i]) hi
    · simpa [List.append_assoc] using hold (δ ++ [j]) hj
    · simpa [subCut, List.append_assoc] using heq
  · intro δ hδ z hz
    have hδold := tree_mem_sub_S.1 hδ
    rcases hT.complete (y ++ δ) hδold z hz with h | h | ⟨i, hi, hlab⟩
    · by_cases hδnil : δ = []
      · subst δ
        by_cases hy0 : y = []
        · simp [hy0] at h
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          simp only [treeSubPre, if_neg hy0, Option.some.injEq]
          simpa using h.2.symm
      · refine Or.inl ⟨hδnil, ?_⟩
        simpa [subCut, List.dropLast_append_of_ne_nil hδnil] using h.2
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.1
      exact Or.inr (Or.inl ⟨rfl, by simpa [treeSubPre] using h.2⟩)
    · refine Or.inr (Or.inr ⟨i, ?_, ?_⟩)
      · rcases mem_union.1 hi with hiS | hiP
        · exact mem_union_left _ (tree_mem_sub_S.2 (by simpa [List.append_assoc] using hiS))
        · exact mem_union_right _ (tree_mem_sub_P.2 (by simpa [List.append_assoc] using hiP))
      · simpa [subCut, List.append_assoc] using hlab
  · intro δ i hi
    have hn := hT.no_back (y ++ δ) i (by simpa [List.append_assoc] using hold (δ ++ [i]) hi)
    constructor
    · intro hδne
      have h := hn.1 (by simp [hδne])
      simpa [subCut, List.append_assoc, List.dropLast_append_of_ne_nil hδne] using h
    · intro hδnil
      subst δ
      by_cases hy0 : y = []
      · subst y
        simpa [treeSubPre, subCut] using hn.2 (by simp)
      · have h := hn.1 (by simp [hy0])
        simp only [treeSubPre, if_neg hy0, Option.some.injEq]
        simpa [subCut] using h.symm
  · intro a ha δ hδ
    by_cases hy0 : y = []
    · subst y
      exact hT.pre_out a (by simpa [treeSubPre] using ha) δ (tree_mem_sub_S.1 hδ)
    · have ha' : T.lab y.dropLast = a := by simpa [treeSubPre, hy0] using ha
      intro heq
      have hparent := hT.par_mem y (mem_union_left _ hy) hy0
      have he := hT.inj hparent (tree_mem_sub_S.1 hδ) (by
        change T.lab y.dropLast = T.lab (y ++ δ)
        rw [ha']
        exact heq.symm)
      have hl := congrArg List.length he
      have hylen : 0 < y.length := List.length_pos_iff.2 hy0
      simp only [List.length_dropLast, List.length_append] at hl
      omega


lemma tree_kidCount_sub {V : Type} {d : ℕ} (T : Cut V d) (y δ : Wd d) :
    SCCutsPre.kidCount d (subCut T y) δ = SCCutsPre.kidCount d T (y ++ δ) := by
  unfold SCCutsPre.kidCount
  congr 1
  apply Finset.filter_congr
  intro i _
  constructor
  · intro hi
    rcases mem_union.1 hi with h | h
    · simpa [List.append_assoc] using mem_union_left T.P (tree_mem_sub_S.1 h)
    · simpa [List.append_assoc] using mem_union_right T.S (tree_mem_sub_P.1 h)
  · intro hi
    rcases mem_union.1 hi with h | h
    · exact mem_union_left _ (tree_mem_sub_S.2 (by simpa [List.append_assoc] using h))
    · exact mem_union_right _ (tree_mem_sub_P.2 (by simpa [List.append_assoc] using h))

lemma tree_missing_sub {V : Type} {d : ℕ} (pre : Option V) (T : Cut V d) (y δ : Wd d) :
    SCCutsPre.missing d (treeSubPre pre T y) (subCut T y) δ = SCCutsPre.missing d pre T (y ++ δ) := by
  have hs : SCCutsPre.slotCount d (treeSubPre pre T y) δ = SCCutsPre.slotCount d pre (y ++ δ) := by
    unfold SCCutsPre.slotCount treeSubPre
    by_cases hδ : δ = [] <;> by_cases hy : y = [] <;> simp [hδ, hy]
  unfold SCCutsPre.missing
  rw [hs, tree_kidCount_sub]

lemma tree_relDepths_sub {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (pre : Option V) (T : Cut V d) (y δ : Wd d) :
    SCCutsPre.relDepths d (treeSubPre pre T y) (subCut T y) δ =
      SCCutsPre.relDepths d pre T (y ++ δ) := by
  ext n
  rw [SCCutsPre.N.cut_bal_aux.mem_relDepths, SCCutsPre.N.cut_bal_aux.mem_relDepths]
  constructor
  · rintro (⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩)
    · exact Or.inl ⟨y ++ γ, ⟨tree_mem_sub_P.1 hγ, (List.prefix_append_right_inj y).2 hpre⟩,
        by simp [Nat.add_sub_add_left]⟩
    · refine Or.inr ⟨y ++ γ, ⟨tree_mem_sub_S.1 hγ, (List.prefix_append_right_inj y).2 hpre, ?_⟩, ?_⟩
      · rwa [← tree_missing_sub]
      · simp only [List.length_append, Nat.add_assoc, Nat.add_sub_add_left]
  · rintro (⟨γ, ⟨hγ, hpre⟩, rfl⟩ | ⟨γ, ⟨hγ, hpre, hm⟩, rfl⟩)
    · have hyγ : y <+: γ := (List.prefix_append _ _).trans hpre
      obtain ⟨η, rfl⟩ := hyγ
      exact Or.inl ⟨η, ⟨tree_mem_sub_P.2 hγ, (List.prefix_append_right_inj y).1 hpre⟩,
        by simp [Nat.add_sub_add_left]⟩
    · have hyγ : y <+: γ := (List.prefix_append _ _).trans hpre
      obtain ⟨η, rfl⟩ := hyγ
      refine Or.inr ⟨η, ⟨tree_mem_sub_S.2 hγ, (List.prefix_append_right_inj y).1 hpre, ?_⟩, ?_⟩
      · rwa [tree_missing_sub]
      · simp only [List.length_append, Nat.add_assoc, Nat.add_sub_add_left]

lemma tree_isBal_sub {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {pre : Option V} {T : Cut V d} {K : ℕ}
    (hbal : SCCutsPre.IsBal d pre K T) (y : Wd d) :
    SCCutsPre.IsBal d (treeSubPre pre T y) K (subCut T y) := by
  intro δ hδ a ha b hb
  rw [tree_relDepths_sub] at ha hb
  exact hbal (y ++ δ) (tree_mem_sub_S.1 hδ) a ha b hb

lemma tree_isGeod_sub {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : Cut V d} {y : Wd d} (hT : SCCutsPre.IsCut G d x pre T)
    (hgeo : SCCutsPre.IsGeod d G x T) (hy : y ∈ T.S) :
    SCCutsPre.IsGeod d G (T.lab y) (subCut T y) := by
  intro δ hδ
  have hsub := tree_isCut_sub hT hy
  have hold : y ++ δ ∈ T.S ∪ T.P := by
    rcases mem_union.1 hδ with h | h
    · exact mem_union_left _ (tree_mem_sub_S.1 h)
    · exact mem_union_right _ (tree_mem_sub_P.1 h)
  have hpath := SCCutsPre.route_mem_pfrom hsub δ hδ
  obtain ⟨hhead, -, hchain⟩ := Walks.mem_pfrom.1 hpath
  have hlast := SCCutsPre.route_getLast? (subCut T y) δ
  have hupper := SCCutsPre.dist_le_of_chain hhead hlast hchain
  rw [SCCutsPre.length_route] at hupper
  have hrootpath := SCCutsPre.route_mem_pfrom hT y (mem_union_left _ hy)
  obtain ⟨hyhead, -, hychain⟩ := Walks.mem_pfrom.1 hrootpath
  have hylast := SCCutsPre.route_getLast? T y
  obtain ⟨hreach, -⟩ := SCCutsPre.N.cut_raw_geom_aux.reachable_and_dist_le_of_chain
    hyhead hylast hychain
  have htri := hreach.dist_triangle_left (T.lab (y ++ δ))
  have hgeoδ := hgeo (y ++ δ) hold
  have hgeoy := hgeo y (mem_union_left _ hy)
  change G.dist x (T.lab y) = y.length at hgeoy
  change G.dist (T.lab y) (T.lab (y ++ δ)) = δ.length
  change G.dist x (T.lab (y ++ δ)) = (y ++ δ).length at hgeoδ
  simp only [List.length_append] at hgeoδ
  change G.dist (T.lab y) (T.lab (y ++ δ)) ≤ δ.length at hupper
  omega


/-- The parent label of an interior word is adjacent to it. -/
lemma tree_subPre_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x (some a) T) (hadj : G.Adj a x) {γ : Wd d} (hγ : γ ∈ T.S)
    {p : V} (hp : treeSubPre (some a) T γ = some p) : G.Adj p (T.lab γ) := by
  unfold treeSubPre at hp
  by_cases h0 : γ = []
  · subst γ
    simp only [if_true, Option.some.injEq] at hp
    subst p
    rwa [hT.root_lab]
  · rw [if_neg h0, Option.some.injEq] at hp
    subst p
    exact hT.adj γ (mem_union_left _ hγ) h0

/-- **Markov at an exposed site**: given its exposed parent and the frontier of its subtree, the
residual of a site is the vacancy of the parent times its forecast residual (`levels.md:92`). -/
lemma tree_resid_markov {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {x a : V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x (some a) T) (hadj : G.Adj a x) {γ : Wd d} (hγ : γ ∈ T.S)
    {p : V} (hp : treeSubPre (some a) T γ = some p) (B : Finset V) (hpB : p ∈ B)
    (hbB : SCCutsPre.bdry d (subCut T γ) ⊆ B)
    (hout : ∀ δ ∈ (subCut T γ).S, (subCut T γ).lab δ ∉ B)
    (σ : V → Bool) (hσ : 0 < SCCutsPre.muC G d σ) :
    SCCutsPre.occB (T.lab γ) σ - SCCutsPre.condE (SCCutsPre.muC G d) B
        (SCCutsPre.occB (T.lab γ)) σ =
      -((if σ p then 0 else 1) *
        (fcCut G d p (subCut T γ) σ - SCCutsPre.occB (T.lab γ) σ)) := by
  have hpw := tree_subPre_adj hT hadj hγ hp
  have hindep : ∀ τ : V → Bool, 0 < SCCutsPre.muC G d τ → τ p = true →
      τ (T.lab γ) = false := by
    intro τ hτ hτp
    have hI := (SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) τ).1 hτ
    by_contra hw
    have hw' : τ (T.lab γ) = true := by simpa using hw
    exact hI p (by simp [SCProb.occSet, hτp]) (T.lab γ) (by simp [SCProb.occSet, hw']) hpw
  cases hσp : σ p
  · have hsub := tree_isCut_sub hT hγ
    rw [hp] at hsub
    have hFF := (CritFPTAS.SCCutsP2.N.frow_eq_fwdPart hd
      (CritFPTAS.SCCutsP2.N.condE_sep_fwd hd)).1 V G B p (T.lab γ) (subCut T γ) hsub hout σ hσ
    have hset : insert p (SCCutsPre.bdry d (subCut T γ) ∪ B) = B := by
      rw [union_eq_right.2 hbB]; exact insert_eq_of_mem hpB
    have hupd : Function.update σ p false = σ := by
      rw [← hσp]; exact Function.update_eq_self p σ
    rw [hset, hupd] at hFF
    have hroot : (subCut T γ).lab [] = T.lab γ := by simp [subCut]
    unfold fcCut
    rw [hroot, hupd, hFF]
    simp
  · have hw := hindep σ hσ hσp
    have hnum : (∑ τ, if (∀ z ∈ B, τ z = σ z) then
        SCCutsPre.muC G d τ * SCCutsPre.occB (T.lab γ) τ else 0) = 0 := by
      refine sum_eq_zero fun τ _ => ?_
      split_ifs with hτ
      · rcases ((SCProb.hcMu_prob G (fun _ => lamc d)
          (fun _ => (lamc_pos hd).le)).1 τ).eq_or_lt with h0 | h0
        · have h0' : SCCutsPre.muC G d τ = 0 := h0.symm
          rw [h0', zero_mul]
        · have := hindep τ h0 (by rw [hτ p hpB, hσp])
          simp [SCCutsPre.occB, this]
      · rfl
    unfold SCCutsPre.condE
    rw [hnum]
    simp [SCCutsPre.occB, hw]

/-- The Doob coefficient of exposing `w` after `B`. -/
def treeCoef {V : Type} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ)
    (B : Finset V) (w : V) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE μ (insert w B) f (Function.update σ w true) -
    SCCutsPre.condE μ (insert w B) f (Function.update σ w false)

/-- The parent label of a word of a forward cut with predecessor `a`. -/
def treePar {V : Type} {d : ℕ} (a : V) (T : Cut V d) (γ : Wd d) : V :=
  if γ = [] then a else T.lab γ.dropLast

lemma treeSubPre_eq_par {V : Type} {d : ℕ} (a : V) (T : Cut V d) (γ : Wd d) :
    treeSubPre (some a) T γ = some (treePar a T γ) := by
  unfold treeSubPre treePar; split_ifs <;> rfl

/-- Interior labels of the subtree below `γ`. -/
def treeSubLab {V : Type} [DecidableEq V] {d : ℕ} (T : Cut V d) (γ : Wd d) : Finset V :=
  (subCut T γ).S.image (subCut T γ).lab

/-- **Parent-first exposure** of the words `L` after `B`: at each step the parent label and the
subtree frontier are exposed, the subtree interior is not. -/
def TreePF {V : Type} [DecidableEq V] {d : ℕ} (a : V) (T : Cut V d) : Finset V → List (Wd d) → Prop
  | _, [] => True
  | B, γ :: L => (treePar a T γ ∈ B ∧ SCCutsPre.bdry d (subCut T γ) ⊆ B ∧
      ∀ z ∈ treeSubLab T γ, z ∉ B) ∧ TreePF a T (insert (T.lab γ) B) L

/-- The residual coefficients collected along a parent-first exposure. -/
def treeCz {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (μ : (V → Bool) → ℝ)
    (f : (V → Bool) → ℝ) (a : V) (T : Cut V d) (cK : Wd d → V → (V → Bool) → ℝ) :
    Finset V → List (Wd d) → V → (V → Bool) → ℝ
  | _, [], _, _ => 0
  | B, γ :: L, z, σ =>
      (if z ∈ treeSubLab T γ then
        -(treeCoef μ f B (T.lab γ) σ * ((if σ (treePar a T γ) then 0 else 1) * cK γ z σ))
      else 0) + treeCz μ f a T cK (insert (T.lab γ) B) L z σ

/-- The Doob coefficient depends on the configuration only on the exposed set. -/
lemma treeCoef_congr {V : Type} [Fintype V] [DecidableEq V] (μ : (V → Bool) → ℝ)
    (f : (V → Bool) → ℝ) (B : Finset V) (w : V) {σ τ : V → Bool}
    (h : ∀ z ∈ B, σ z = τ z) : treeCoef μ f B w σ = treeCoef μ f B w τ := by
  unfold treeCoef
  have hb : ∀ b : Bool, ∀ z ∈ insert w B, Function.update σ w b z = Function.update τ w b z := by
    intro b z hz
    by_cases hzw : z = w
    · subst z; simp
    · rw [Function.update_of_ne hzw, Function.update_of_ne hzw]
      exact h z ((mem_insert.1 hz).resolve_left hzw)
  rw [tree_condE_congr _ _ _ (hb true), tree_condE_congr _ _ _ (hb false)]

/-- The collected coefficients omit their own spin. -/
lemma treeCz_flip {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (μ : (V → Bool) → ℝ)
    (f : (V → Bool) → ℝ) (a : V) (T : Cut V d) (cK : Wd d → V → (V → Bool) → ℝ)
    (hK : ∀ γ z σ, cK γ z (SCProb.flipAt σ z) = cK γ z σ) :
    ∀ (L : List (Wd d)) (B : Finset V), TreePF a T B L → ∀ z σ,
      treeCz μ f a T cK B L z (SCProb.flipAt σ z) = treeCz μ f a T cK B L z σ := by
  intro L
  induction L with
  | nil => intro B _ z σ; rfl
  | cons γ L ih =>
    intro B hPF z σ
    obtain ⟨⟨hpar, -, hsub⟩, hPF'⟩ := hPF
    simp only [treeCz]
    rw [ih _ hPF' z σ]
    congr 1
    by_cases hz : z ∈ treeSubLab T γ
    · rw [if_pos hz, if_pos hz]
      have hzB : z ∉ B := hsub z hz
      have hfl : ∀ y ∈ B, SCProb.flipAt σ z y = σ y := by
        intro y hy
        have hyz : y ≠ z := fun e => hzB (e ▸ hy)
        simp [SCProb.flipAt, Function.update_of_ne hyz]
      rw [treeCoef_congr μ f B (T.lab γ) hfl, hK, hfl _ hpar]
    · rw [if_neg hz, if_neg hz]

/-- **Residual form of the Doob expansion** (`levels.md:92–94`): along a parent-first exposure,
each increment is `-coef · V_par · Σ_z C_z D_z` by Markov and the (K3) identity of its subtree. -/
lemma treeDoob_eq_cz {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {x a : V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x (some a) T) (hadj : G.Adj a x) (f : (V → Bool) → ℝ)
    (cK : Wd d → V → (V → Bool) → ℝ) (σ : V → Bool) (hσ : 0 < SCCutsPre.muC G d σ) :
    ∀ (L : List (Wd d)) (B : Finset V), (∀ γ ∈ L, γ ∈ T.S) → TreePF a T B L →
      (∀ γ ∈ L, σ (treePar a T γ) = false →
        fcCut G d (treePar a T γ) (subCut T γ) σ - SCCutsPre.occB (T.lab γ) σ =
          ∑ z, cK γ z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) →
      (∀ γ ∈ L, ∀ z ∉ treeSubLab T γ, cK γ z σ = 0) →
      treeDoob (SCCutsPre.muC G d) f B (L.map T.lab) σ =
        ∑ z, treeCz (SCCutsPre.muC G d) f a T cK B L z σ *
          SCProb.hbRes (SCCutsPre.muC G d) z σ := by
  intro L
  induction L with
  | nil => intro B _ _ _ _; simp [treeDoob, treeCz]
  | cons γ L ih =>
    intro B hLS hPF hK3 hzero
    obtain ⟨⟨hpar, hbdry, hsub⟩, hPF'⟩ := hPF
    have hγ : γ ∈ T.S := hLS γ (by simp)
    have hout : ∀ δ ∈ (subCut T γ).S, (subCut T γ).lab δ ∉ B :=
      fun δ hδ => hsub _ (mem_image.2 ⟨δ, hδ, rfl⟩)
    have hres := tree_resid_markov hd hT hadj hγ (treeSubPre_eq_par a T γ) B hpar hbdry hout σ hσ
    have hV : (if σ (treePar a T γ) then (0 : ℝ) else 1) *
        (fcCut G d (treePar a T γ) (subCut T γ) σ - SCCutsPre.occB (T.lab γ) σ) =
        ∑ z, (if σ (treePar a T γ) then (0 : ℝ) else 1) * cK γ z σ *
          SCProb.hbRes (SCCutsPre.muC G d) z σ := by
      cases hp : σ (treePar a T γ)
      · simp only [Bool.false_eq_true, if_false, one_mul]
        exact hK3 γ (by simp) hp
      · simp
    simp only [List.map_cons, treeDoob, treeCz]
    rw [ih (insert (T.lab γ) B) (fun γ' h => hLS γ' (by simp [h])) hPF'
      (fun γ' h => hK3 γ' (by simp [h])) (fun γ' h => hzero γ' (by simp [h]))]
    change treeCoef _ f B (T.lab γ) σ * _ + _ = _
    rw [hres, hV, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ treeSubLab T γ
    · rw [if_pos hz]; ring
    · rw [if_neg hz, hzero γ (by simp) z hz]; ring

/-- The frontier of a subtree is part of the frontier of the cut. -/
lemma tree_bdry_sub_subset {V : Type} [DecidableEq V] {d : ℕ} (T : Cut V d) (γ : Wd d) :
    SCCutsPre.bdry d (subCut T γ) ⊆ SCCutsPre.bdry d T := by
  intro z hz
  obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hz
  exact mem_image.2 ⟨γ ++ δ, tree_mem_sub_P.1 hδ, rfl⟩

/-- A length-sorted enumeration is a parent-first exposure. -/
lemma tree_PF_of_sorted {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x (some a) T) :
    ∀ (L : List (Wd d)) (B : Finset V), (∀ γ ∈ L, γ ∈ T.S) → L.Nodup →
      L.Pairwise (fun u v => u.length ≤ v.length) →
      (∀ γ ∈ L, γ = [] → a ∈ B) →
      (∀ γ ∈ L, γ ≠ [] → γ.dropLast ∈ L ∨ T.lab γ.dropLast ∈ B) →
      SCCutsPre.bdry d T ⊆ B → (∀ γ ∈ L, ∀ δ ∈ T.S, γ <+: δ → T.lab δ ∉ B) →
      TreePF a T B L := by
  intro L
  induction L with
  | nil => intros; trivial
  | cons γ L ih =>
    intro B hS hnd hsort hroot hpar hbd hfree
    have hγ : γ ∈ T.S := hS γ (by simp)
    obtain ⟨hγL, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hlen, hsort'⟩ := List.pairwise_cons.1 hsort
    refine ⟨⟨?_, (tree_bdry_sub_subset T γ).trans hbd, ?_⟩, ?_⟩
    · unfold treePar
      split_ifs with h0
      · exact hroot γ (by simp) h0
      · rcases hpar γ (by simp) h0 with h | h
        · exfalso
          rcases List.mem_cons.1 h with h | h
          · have := congrArg List.length h
            have hpos : 0 < γ.length := List.length_pos_iff.2 h0
            simp only [List.length_dropLast] at this
            omega
          · have := hlen _ h
            have hpos : 0 < γ.length := List.length_pos_iff.2 h0
            simp only [List.length_dropLast] at this
            omega
        · exact h
    · intro z hz
      obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hz
      exact hfree γ (by simp) (γ ++ δ) (tree_mem_sub_S.1 hδ) (List.prefix_append _ _)
    · refine ih _ (fun γ' h => hS γ' (by simp [h])) hnd' hsort'
        (fun γ' h h0 => mem_insert_of_mem (hroot γ' (by simp [h]) h0)) ?_
        (hbd.trans (subset_insert _ _)) ?_
      · intro γ' h h0
        rcases hpar γ' (by simp [h]) h0 with h' | h'
        · rcases List.mem_cons.1 h' with h' | h'
          · exact Or.inr (by rw [h']; exact mem_insert_self _ _)
          · exact Or.inl h'
        · exact Or.inr (mem_insert_of_mem h')
      · intro γ' h δ hδ hpre hmem
        rcases mem_insert.1 hmem with he | he
        · have hδγ : δ = γ := hT.inj hδ hγ he
          subst δ
          have hl := hlen γ' h
          have hl' := hpre.length_le
          have : γ' = γ := hpre.eq_of_length (le_antisymm hl' hl)
          exact hγL (this ▸ h)
        · exact hfree γ' (by simp [h]) δ hδ hpre he

/-- The interior words of a cut, sorted by length (a parent-first order). -/
def treeOrd {V : Type} {d : ℕ} (T : Cut V d) : List (Wd d) :=
  T.S.toList.mergeSort (fun u v => decide (u.length ≤ v.length))

lemma mem_treeOrd {V : Type} {d : ℕ} (T : Cut V d) (γ : Wd d) : γ ∈ treeOrd T ↔ γ ∈ T.S := by
  unfold treeOrd; rw [List.mem_mergeSort, mem_toList]

lemma treeOrd_nodup {V : Type} {d : ℕ} (T : Cut V d) : (treeOrd T).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)

lemma treeOrd_sorted {V : Type} {d : ℕ} (T : Cut V d) :
    (treeOrd T).Pairwise (fun u v => u.length ≤ v.length) := by
  have h := List.pairwise_mergeSort (le := fun u v : Wd d => decide (u.length ≤ v.length))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) T.S.toList
  exact h.imp (fun hh => by simpa using hh)

lemma treePF_treeOrd {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x a : V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x (some a) T) :
    TreePF a T (insert a (SCCutsPre.bdry d T)) (treeOrd T) := by
  refine tree_PF_of_sorted hT _ _ (fun γ h => (mem_treeOrd T γ).1 h) (treeOrd_nodup T)
    (treeOrd_sorted T) (fun _ _ _ => mem_insert_self _ _) ?_ (subset_insert _ _) ?_
  · intro γ hγ h0
    exact Or.inl ((mem_treeOrd T _).2 (hT.par_mem γ (mem_union_left _ ((mem_treeOrd T γ).1 hγ)) h0))
  · intro γ _ δ hδ _ hmem
    rcases mem_insert.1 hmem with h | h
    · exact hT.pre_out a rfl δ hδ h
    · obtain ⟨β, hβ, hlab⟩ := mem_image.1 h
      exact hT.bdry_out β hβ δ hδ hlab

/-- **(N7) in residual form for the cut branch**: the nested change is the collected residual
expansion along the parent-first exposure of the deeper tree plus the predecessor term
`ξ = E[t(T₁) | σ_a, σ_{B₂}] − t(T₂)`, which vanishes when `σ_a = 0` (`levels.md:84–94`).  The
coefficients `cK γ` are the (K3) coefficients of the subtree below `γ`. -/
theorem tree_cut_repr {d : ℕ} (hd : 2 ≤ d) (hK3 : K3Iface d) (K : ℕ) {α : ℝ} (hα : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (T₁ T₂ : Cut V d),
      G.Adj a (T₂.lab []) → SCCutsPre.IsCut G d (T₂.lab []) (some a) T₁ →
      SCCutsPre.IsCut G d (T₂.lab []) (some a) T₂ → SCCutsPre.IsGeod d G (T₂.lab []) T₂ →
      SCCutsPre.IsShortening d T₁ T₂ → SCCutsPre.IsBal d (some a) K T₂ →
      ∃ cK : Wd d → V → (V → Bool) → ℝ,
        (∀ γ z σ, cK γ z (SCProb.flipAt σ z) = cK γ z σ) ∧
        (∀ γ ∈ T₂.S, ∀ z σ, 0 < SCCutsPre.muC G d σ →
          |cK γ z σ| ≤ C * ∑ δ ∈ (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z),
            (d : ℝ) ^ (-(α * (δ.length : ℝ)))) ∧
        (∀ z σ, treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
            (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z (SCProb.flipAt σ z) =
          treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
            (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z σ) ∧
        (∀ σ, 0 < SCCutsPre.muC G d σ →
          nestS G d a T₁ T₂ σ =
            ∑ z, treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
                (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z σ *
                SCProb.hbRes (SCCutsPre.muC G d) z σ +
              (SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂))
                (fcCut G d a T₁) σ - fcCut G d a T₂ σ)) ∧
        (∀ σ, σ a = false →
          SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂))
            (fcCut G d a T₁) σ - fcCut G d a T₂ σ = 0) := by
  obtain ⟨C, hC0, H⟩ := hK3 K α hα
  refine ⟨C, hC0, ?_⟩
  intro V _ _ G _ hdeg a T₁ T₂ hadj hcut1 hcut2 hgeo2 hsh hbal2
  have hloc : ∀ γ ∈ T₂.S, ∃ Cz : V → (V → Bool) → ℝ,
      (∀ σ, 0 < SCCutsPre.muC G d σ → σ (treePar a T₂ γ) = false →
        fcCut G d (treePar a T₂ γ) (subCut T₂ γ) σ - SCCutsPre.occB (T₂.lab γ) σ =
          ∑ z, Cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
      (∀ z σ, Cz z (SCProb.flipAt σ z) = Cz z σ) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ →
        |Cz z σ| ≤ C * ∑ δ ∈ (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z),
          (d : ℝ) ^ (-(α * (δ.length : ℝ)))) := by
    intro γ hγ
    have hsub := tree_isCut_sub hcut2 hγ
    rw [treeSubPre_eq_par] at hsub
    have hbal := tree_isBal_sub hbal2 γ
    rw [treeSubPre_eq_par] at hbal
    have hpadj := tree_subPre_adj hcut2 hadj hγ (treeSubPre_eq_par a T₂ γ)
    have hroot : (subCut T₂ γ).lab [] = T₂.lab γ := by simp [subCut]
    obtain ⟨Cz, h1, h2, h3⟩ := H V G hdeg (treePar a T₂ γ) (T₂.lab γ) (subCut T₂ γ) hpadj hsub
      (tree_isGeod_sub hcut2 hgeo2 hγ) hbal
    exact ⟨Cz, h1, h2, h3⟩
  classical
  choose! cK0 hcK1 hcK2 hcK3 using hloc
  let cK : Wd d → V → (V → Bool) → ℝ := fun γ => if γ ∈ T₂.S then cK0 γ else fun _ _ => 0
  have hflip : ∀ γ z σ, cK γ z (SCProb.flipAt σ z) = cK γ z σ := by
    intro γ z σ
    by_cases hγ : γ ∈ T₂.S
    · simp only [cK, if_pos hγ]; exact hcK2 γ hγ z σ
    · simp only [cK, if_neg hγ]
  have hbound : ∀ γ ∈ T₂.S, ∀ z σ, 0 < SCCutsPre.muC G d σ →
      |cK γ z σ| ≤ C * ∑ δ ∈ (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z),
        (d : ℝ) ^ (-(α * (δ.length : ℝ))) := by
    intro γ hγ z σ hσ
    simp only [cK, if_pos hγ]
    exact hcK3 γ hγ z σ hσ
  have hPF := treePF_treeOrd (a := a) hcut2
  refine ⟨cK, hflip, hbound, treeCz_flip _ _ a T₂ cK hflip _ _ hPF, ?_, ?_⟩
  · intro σ hσ
    rw [tree_nestS_doob hd hcut2 hsh (treeOrd T₂) (treeOrd_nodup T₂)
      (fun γ h => (mem_treeOrd T₂ γ).1 h) (fun γ h => (mem_treeOrd T₂ γ).2 h) σ hσ]
    congr 1
    refine treeDoob_eq_cz hd hcut2 hadj _ cK σ hσ _ _ (fun γ h => (mem_treeOrd T₂ γ).1 h) hPF
      ?_ ?_
    · intro γ hγ hp
      have hγS := (mem_treeOrd T₂ γ).1 hγ
      simp only [cK, if_pos hγS]
      exact hcK1 γ hγS σ hσ hp
    · intro γ hγ z hz
      have hγS := (mem_treeOrd T₂ γ).1 hγ
      have hb := hbound γ hγS z σ hσ
      have hf : (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z) = ∅ :=
        filter_eq_empty_iff.2 fun δ hδ he => hz (mem_image.2 ⟨δ, hδ, he⟩)
      rw [hf, sum_empty, mul_zero] at hb
      exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  · intro σ ha
    rw [tree_condE_fc₁_vacant hd hcut1 hcut2 hsh σ ha, sub_self]


section Markov

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `τ'` on `A`, `τ` elsewhere. -/
def treeMix (A : Finset V) (τ' τ : V → Bool) : V → Bool := fun z => if z ∈ A then τ' z else τ z

lemma treeMix_invol (A : Finset V) (τ τ' : V → Bool) :
    treeMix A (treeMix A τ τ') (treeMix A τ' τ) = τ ∧
      treeMix A (treeMix A τ' τ) (treeMix A τ τ') = τ' := by
  constructor <;> funext z <;> by_cases h : z ∈ A <;> simp [treeMix, h]

lemma tree_mem_occSet {ρ : V → Bool} {z : V} : z ∈ SCProb.occSet ρ ↔ ρ z = true := by
  simp [SCProb.occSet]

lemma tree_indep_mix {G : SimpleGraph V} [DecidableRel G.Adj] {A C : Finset V} {u : V}
    (hA : ∀ v ∈ A, ∀ y, G.Adj v y → y ∈ A ∨ (y ∈ C ∧ y ≠ u))
    {τ τ' : V → Bool} (hagree : ∀ z ∈ C, z ≠ u → τ z = τ' z)
    (h : IsIndep G (SCProb.occSet τ)) (h' : IsIndep G (SCProb.occSet τ')) :
    IsIndep G (SCProb.occSet (treeMix A τ' τ)) := by
  unfold IsIndep at *
  intro v hv y hy hadj
  rw [tree_mem_occSet] at hv hy
  simp only [treeMix] at hv hy
  by_cases hvA : v ∈ A <;> by_cases hyA : y ∈ A
  · rw [if_pos hvA] at hv; rw [if_pos hyA] at hy
    exact h' v (tree_mem_occSet.2 hv) y (tree_mem_occSet.2 hy) hadj
  · rw [if_pos hvA] at hv; rw [if_neg hyA] at hy
    rcases hA v hvA y hadj with h1 | ⟨hyC, hyu⟩
    · exact hyA h1
    · have : τ' y = true := by rw [← hagree y hyC hyu]; exact hy
      exact h' v (tree_mem_occSet.2 hv) y (tree_mem_occSet.2 this) hadj
  · rw [if_neg hvA] at hv; rw [if_pos hyA] at hy
    rcases hA y hyA v hadj.symm with h1 | ⟨hvC, hvu⟩
    · exact hvA h1
    · have : τ' v = true := by rw [← hagree v hvC hvu]; exact hv
      exact h' v (tree_mem_occSet.2 this) y (tree_mem_occSet.2 hy) hadj
  · rw [if_neg hvA] at hv; rw [if_neg hyA] at hy
    exact h v (tree_mem_occSet.2 hv) y (tree_mem_occSet.2 hy) hadj

lemma tree_card_mix (A : Finset V) (τ τ' : V → Bool) :
    (SCProb.occSet (treeMix A τ' τ)).card + (SCProb.occSet (treeMix A τ τ')).card =
      (SCProb.occSet τ).card + (SCProb.occSet τ').card := by
  simp only [SCProb.occSet, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ A <;> simp [treeMix, hz, add_comm]

lemma tree_hcWeight_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (τ : V → Bool) :
    SCProb.hcWeight G (fun _ => c) τ =
      if IsIndep G (SCProb.occSet τ) then c ^ (SCProb.occSet τ).card else 0 := by
  unfold SCProb.hcWeight; simp [prod_const]

lemma tree_weight_mix (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) {A C : Finset V} {u : V}
    (hA : ∀ v ∈ A, ∀ y, G.Adj v y → y ∈ A ∨ (y ∈ C ∧ y ≠ u))
    {τ τ' : V → Bool} (hagree : ∀ z ∈ C, z ≠ u → τ z = τ' z) :
    SCProb.hcWeight G (fun _ => c) (treeMix A τ' τ) * SCProb.hcWeight G (fun _ => c) (treeMix A τ τ') =
      SCProb.hcWeight G (fun _ => c) τ * SCProb.hcWeight G (fun _ => c) τ' := by
  have hagree' : ∀ z ∈ C, z ≠ u → τ' z = τ z := fun z hz hzu => (hagree z hz hzu).symm
  have hagm : ∀ z ∈ C, z ≠ u → treeMix A τ' τ z = treeMix A τ τ' z := by
    intro z hz hzu
    unfold treeMix
    split_ifs
    · exact hagree' z hz hzu
    · exact hagree z hz hzu
  simp only [tree_hcWeight_const]
  by_cases h : IsIndep G (SCProb.occSet τ) ∧ IsIndep G (SCProb.occSet τ')
  · rw [if_pos (tree_indep_mix hA hagree h.1 h.2), if_pos (tree_indep_mix hA hagree' h.2 h.1),
      if_pos h.1, if_pos h.2, ← pow_add, ← pow_add, tree_card_mix]
  · have e := treeMix_invol A τ τ'
    have hn : ¬ (IsIndep G (SCProb.occSet (treeMix A τ' τ)) ∧
        IsIndep G (SCProb.occSet (treeMix A τ τ'))) := by
      rintro ⟨h1, h2⟩
      apply h
      constructor
      · rw [← e.1]; exact tree_indep_mix hA hagm h1 h2
      · rw [← e.2]; exact tree_indep_mix hA (fun z hz hzu => (hagm z hz hzu).symm) h2 h1
    have hl : (if IsIndep G (SCProb.occSet (treeMix A τ' τ)) then
        c ^ (SCProb.occSet (treeMix A τ' τ)).card else 0) *
        (if IsIndep G (SCProb.occSet (treeMix A τ τ')) then
          c ^ (SCProb.occSet (treeMix A τ τ')).card else 0) = 0 := by
      by_cases h1 : IsIndep G (SCProb.occSet (treeMix A τ' τ))
      · rw [if_neg (fun h2 => hn ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
    have hr : (if IsIndep G (SCProb.occSet τ) then c ^ (SCProb.occSet τ).card else 0) *
        (if IsIndep G (SCProb.occSet τ') then c ^ (SCProb.occSet τ').card else 0) = 0 := by
      by_cases h1 : IsIndep G (SCProb.occSet τ)
      · rw [if_neg (fun h2 => h ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
    rw [hl, hr]

/-- **Markov swap**: the conditional law given `C` does not see a conditioned site `u` that is not
adjacent to the region `A`, for functions of `A ∪ (C \ {u})` (hard-core spatial Markov). -/
lemma tree_condE_markov_swap {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {A C : Finset V} {u : V} (hdisj : Disjoint A C)
    (hA : ∀ v ∈ A, ∀ y, G.Adj v y → y ∈ A ∨ (y ∈ C ∧ y ≠ u))
    (g : (V → Bool) → ℝ)
    (hg : ∀ τ τ', (∀ z ∈ A, τ z = τ' z) → (∀ z ∈ C, z ≠ u → τ z = τ' z) → g τ = g τ')
    (σ σ' : V → Bool) (hσσ' : ∀ z ∈ C, z ≠ u → σ z = σ' z)
    (hD : 0 < ∑ τ, if (∀ z ∈ C, τ z = σ z) then SCCutsPre.muC G d τ else 0)
    (hD' : 0 < ∑ τ, if (∀ z ∈ C, τ z = σ' z) then SCCutsPre.muC G d τ else 0) :
    SCCutsPre.condE (SCCutsPre.muC G d) C g σ = SCCutsPre.condE (SCCutsPre.muC G d) C g σ' := by
  set μ := SCCutsPre.muC G d with hμdef
  set F : (V → Bool) → (V → Bool) → Prop := fun ρ τ => ∀ z ∈ C, τ z = ρ z with hF
  have hmixC : ∀ (τ τ' : V → Bool), ∀ z ∈ C, treeMix A τ' τ z = τ z := by
    intro τ τ' z hz
    have : z ∉ A := Finset.disjoint_right.1 hdisj hz
    simp [treeMix, this]
  have hmu : ∀ τ τ', (∀ z ∈ C, z ≠ u → τ z = τ' z) →
      μ (treeMix A τ' τ) * μ (treeMix A τ τ') = μ τ * μ τ' := by
    intro τ τ' hag
    simp only [hμdef, SCCutsPre.muC, SCProb.hcMu]
    rw [div_mul_div_comm, div_mul_div_comm, tree_weight_mix G (lamc d) hA hag]
  let e : (V → Bool) × (V → Bool) ≃ (V → Bool) × (V → Bool) :=
    { toFun := fun p => (treeMix A p.1 p.2, treeMix A p.2 p.1)
      invFun := fun p => (treeMix A p.1 p.2, treeMix A p.2 p.1)
      left_inv := fun p => by
        obtain ⟨h1, h2⟩ := treeMix_invol A p.1 p.2
        simp only [h1, h2]
      right_inv := fun p => by
        obtain ⟨h1, h2⟩ := treeMix_invol A p.1 p.2
        simp only [h1, h2] }
  unfold SCCutsPre.condE
  rw [div_eq_div_iff hD.ne' hD'.ne', Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ]
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  obtain ⟨τ, τ'⟩ := p
  simp only [e, Equiv.coe_fn_mk]
  have h1 : (∀ z ∈ C, treeMix A τ' τ z = σ z) ↔ (∀ z ∈ C, τ z = σ z) := by
    constructor
    · intro h z hz; rw [← hmixC τ τ' z hz]; exact h z hz
    · intro h z hz; rw [hmixC τ τ' z hz]; exact h z hz
  have h2 : (∀ z ∈ C, treeMix A τ τ' z = σ' z) ↔ (∀ z ∈ C, τ' z = σ' z) := by
    constructor
    · intro h z hz; rw [← hmixC τ' τ z hz]; exact h z hz
    · intro h z hz; rw [hmixC τ' τ z hz]; exact h z hz
  by_cases hτ : ∀ z ∈ C, τ z = σ z
  · by_cases hτ' : ∀ z ∈ C, τ' z = σ' z
    · rw [if_pos hτ, if_pos hτ', if_pos (h2.2 hτ'), if_pos (h1.2 hτ)]
      have hag : ∀ z ∈ C, z ≠ u → τ z = τ' z := fun z hz hzu => by
        rw [hτ z hz, hτ' z hz, hσσ' z hz hzu]
      have hgg : g (treeMix A τ τ') = g τ := by
        refine hg _ _ (fun z hz => by simp [treeMix, hz]) (fun z hz hzu => ?_)
        rw [hmixC τ' τ z hz, hag z hz hzu]
      have := hmu τ τ' hag
      rw [hgg]
      linear_combination (-(g τ)) * this
    · rw [if_neg hτ', if_neg (fun h => hτ' (h2.1 h)), mul_zero, zero_mul]
  · rw [if_neg hτ, if_neg (fun h => hτ (h1.1 h)), zero_mul, mul_zero]

/-- A feasible configuration has a charged fibre. -/
lemma tree_fib_pos {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (C : Finset V) {σ : V → Bool}
    (hσ : 0 < μ σ) : 0 < ∑ τ, if (∀ z ∈ C, τ z = σ z) then μ τ else 0 := by
  have hle := single_le_sum (s := univ)
    (f := fun τ => if (∀ z ∈ C, τ z = σ z) then μ τ else 0)
    (fun τ _ => by split_ifs <;> simp [hμ τ]) (mem_univ σ)
  simp only [implies_true, if_true] at hle
  exact lt_of_lt_of_le hσ hle

lemma tree_muC_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (τ : V → Bool) : 0 ≤ SCCutsPre.muC G d τ :=
  (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1 τ

lemma tree_muC_pos_iff {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (τ : V → Bool) : 0 < SCCutsPre.muC G d τ ↔ IsIndep G (SCProb.occSet τ) :=
  SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) τ

/-- Occupying a site whose neighbours are vacant keeps feasibility. -/
lemma tree_muC_update_true_pos {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {w : V} {σ : V → Bool} (hσ : 0 < SCCutsPre.muC G d σ) (hnb : ∀ y, G.Adj w y → σ y = false) :
    0 < SCCutsPre.muC G d (Function.update σ w true) := by
  rw [tree_muC_pos_iff hd] at hσ ⊢
  unfold IsIndep at *
  intro v hv y hy hadj
  simp only [SCProb.occSet, mem_filter, mem_univ, true_and] at hv hy
  by_cases hvw : v = w
  · subst v
    have hyw : y ≠ w := fun e => hadj.ne e.symm
    rw [Function.update_of_ne hyw] at hy
    rw [hnb y hadj] at hy
    exact Bool.false_ne_true hy
  · rw [Function.update_of_ne hvw] at hv
    by_cases hyw : y = w
    · subst y
      rw [hnb v hadj.symm] at hv
      exact Bool.false_ne_true hv
    · rw [Function.update_of_ne hyw] at hy
      exact hσ v (by simp [SCProb.occSet, hv]) y (by simp [SCProb.occSet, hy]) hadj

/-- **Markov at a site with conditioned vacant neighbourhood**: its spin does not affect the
conditional law of the rest. -/
lemma tree_condE_free_site {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {B : Finset V} {w : V} (hwB : w ∈ B) (hnbB : ∀ y, G.Adj w y → y ∈ B)
    (g : (V → Bool) → ℝ) (hg : ∀ τ b, g (Function.update τ w b) = g τ)
    (ρ : V → Bool) (hρ : 0 < SCCutsPre.muC G d ρ) (hvac : ∀ y, G.Adj w y → ρ y = false) :
    SCCutsPre.condE (SCCutsPre.muC G d) B g (Function.update ρ w true) =
      SCCutsPre.condE (SCCutsPre.muC G d) B g (Function.update ρ w false) := by
  have hμ := tree_muC_nonneg (G := G) hd
  refine tree_condE_markov_swap (A := univ.filter (fun z => z ∉ B)) (C := B) (u := w)
    (Finset.disjoint_left.2 fun z hz hzB => (mem_filter.1 hz).2 hzB) ?_ g ?_ _ _ ?_
    (tree_fib_pos hμ B (tree_muC_update_true_pos hd hρ hvac))
    (tree_fib_pos hμ B (tree_muC_update_false_pos G hd w ρ hρ))
  · intro v hv y hy
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    by_cases hyB : y ∈ B
    · refine Or.inr ⟨hyB, fun e => ?_⟩
      subst e
      exact hv (hnbB v hy.symm)
    · exact Or.inl hyB
  · intro τ τ' hA' hC'
    have e : τ' = Function.update τ w (τ' w) := by
      funext z
      by_cases hz : z = w
      · subst hz; simp
      · rw [Function.update_of_ne hz]
        by_cases hzB : z ∈ B
        · exact (hC' z hzB hz).symm
        · exact (hA' z (by simp [hzB])).symm
    rw [e, hg]
  · intro z hz hzw
    simp [Function.update_of_ne hzw]


/-- `E[f | B] − E[h | B] = E[f − h | B]`. -/
lemma tree_condE_sub {μ : (V → Bool) → ℝ} (B : Finset V) (f h : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE μ B f σ - SCCutsPre.condE μ B h σ =
      SCCutsPre.condE μ B (fun τ => f τ - h τ) σ := by
  unfold SCCutsPre.condE
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

/-- A bound on the charged part of the fibre bounds the conditional expectation. -/
lemma tree_abs_condE_le_of_pos {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V)
    (f : (V → Bool) → ℝ) {M : ℝ} (hM : 0 ≤ M) (σ : V → Bool)
    (hf : ∀ τ, (∀ z ∈ B, τ z = σ z) → 0 < μ τ → |f τ| ≤ M) :
    |SCCutsPre.condE μ B f σ| ≤ M := by
  classical
  rw [tree_condE_congr_fun hμ B (g := fun τ => if (∀ z ∈ B, τ z = σ z) ∧ 0 < μ τ then f τ else 0)
    σ (fun τ h1 h2 => by rw [if_pos ⟨h1, h2⟩])]
  refine CritFPTAS.SCCutsPre.N.p8_aux.abs_condE_le hμ B (fun τ => ?_) σ
  split_ifs with h
  · exact hf τ h.1 h.2
  · simpa using hM

/-- **Doob split** at one more site (no positivity needed). -/
lemma tree_condE_split {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) {B : Finset V} {w : V}
    (hw : w ∉ B) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ (insert w B) f (Function.update σ w false) +
      SCCutsPre.condE μ B (SCCutsPre.occB w) σ * treeCoef μ f B w σ := by
  set N : Bool → ℝ := fun s => ∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = s) then μ τ * f τ else 0
    with hN
  set M : Bool → ℝ := fun s => ∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = s) then μ τ else 0
    with hM
  have hupd : ∀ s, SCCutsPre.condE μ (insert w B) f (Function.update σ w s) = N s / M s := by
    intro s
    unfold SCCutsPre.condE
    simp only [tree_agree_insert_update hw, hN, hM]
  have hB : SCCutsPre.condE μ B f σ = (N true + N false) / (M true + M false) := by
    unfold SCCutsPre.condE
    rw [tree_fib_split B w σ (fun τ => μ τ * f τ), tree_fib_split B w σ μ]
  have hocc : SCCutsPre.condE μ B (SCCutsPre.occB w) σ = M true / (M true + M false) := by
    unfold SCCutsPre.condE
    rw [tree_fib_split B w σ (fun τ => μ τ * SCCutsPre.occB w τ), tree_fib_split B w σ μ]
    congr 1
    have h0 : (∑ τ, if ((∀ z ∈ B, τ z = σ z) ∧ τ w = false) then
        μ τ * SCCutsPre.occB w τ else 0) = 0 := by
      refine sum_eq_zero fun τ _ => ?_
      split_ifs with h
      · simp [SCCutsPre.occB, h.2]
      · rfl
    rw [h0, add_zero]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs with h
    · simp [SCCutsPre.occB, h.2]
    · rfl
  have hM0 : ∀ s, 0 ≤ M s := fun s => sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ]
  have hNz : ∀ s, M s = 0 → N s = 0 := by
    intro s hs
    have hall := (sum_eq_zero_iff_of_nonneg (fun τ _ => by
      split_ifs
      · exact hμ τ
      · exact le_rfl)).1 hs
    refine sum_eq_zero fun τ hτ => ?_
    have := hall τ hτ
    split_ifs at this ⊢ with h
    · rw [this, zero_mul]
    · rfl
  unfold treeCoef
  rw [hB, hocc, hupd true, hupd false]
  rcases (hM0 true).eq_or_lt with h1 | h1
  · rw [← h1, hNz true h1.symm]; simp
  · rcases (hM0 false).eq_or_lt with h0 | h0
    · rw [← h0, hNz false h0.symm]; simp [div_self h1.ne']
    · field_simp; ring

/-- Conditioning on a site forced vacant on the fibre changes nothing. -/
lemma tree_condE_insert_fib_forced {μ : (V → Bool) → ℝ} (c : V) (B : Finset V) (σ : V → Bool)
    (hσc : σ c = false) (hforce : ∀ τ, (∀ z ∈ B, τ z = σ z) → μ τ ≠ 0 → τ c = false)
    (f : (V → Bool) → ℝ) :
    SCCutsPre.condE μ (insert c B) f σ = SCCutsPre.condE μ B f σ := by
  unfold SCCutsPre.condE
  have key : ∀ (g : (V → Bool) → ℝ), (∀ τ, μ τ = 0 → g τ = 0) →
      (∑ τ, if (∀ w ∈ insert c B, τ w = σ w) then g τ else 0) =
        ∑ τ, if (∀ w ∈ B, τ w = σ w) then g τ else 0 := by
    intro g hg
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hB : ∀ w ∈ B, τ w = σ w
    · by_cases hμ : μ τ = 0
      · rw [hg τ hμ]; simp
      · have hins : ∀ w ∈ insert c B, τ w = σ w := by
          intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw'
          · rw [hforce τ hB hμ, hσc]
          · exact hB w hw'
        rw [if_pos hins, if_pos hB]
    · have hins : ¬ ∀ w ∈ insert c B, τ w = σ w := fun h =>
        hB fun w hw => h w (Finset.mem_insert_of_mem hw)
      rw [if_neg hins, if_neg hB]
  rw [key (fun τ => μ τ * f τ) (fun τ h => by rw [h]; ring), key μ (fun _ h => h)]

/-- A site forced vacant on the fibre has conditional occupation zero. -/
lemma tree_condE_occB_forced {μ : (V → Bool) → ℝ} (c : V) (B : Finset V) (σ : V → Bool)
    (hforce : ∀ τ, (∀ z ∈ B, τ z = σ z) → μ τ ≠ 0 → τ c = false) :
    SCCutsPre.condE μ B (SCCutsPre.occB c) σ = 0 := by
  unfold SCCutsPre.condE
  have : (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB c τ else 0) = 0 := by
    refine sum_eq_zero fun τ _ => ?_
    split_ifs with h
    · by_cases hμ : μ τ = 0
      · rw [hμ, zero_mul]
      · simp [SCCutsPre.occB, hforce τ h hμ]
    · rfl
  rw [this, zero_div]

/-- An occupied conditioned neighbour forces a site vacant. -/
lemma tree_force_of_nbr {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    {B : Finset V} {σ : V → Bool} {c y : V} (hy : y ∈ B) (hσy : σ y = true) (hadj : G.Adj y c) :
    ∀ τ, (∀ z ∈ B, τ z = σ z) → SCCutsPre.muC G d τ ≠ 0 → τ c = false := by
  intro τ hτ hμ
  have hpos : 0 < SCCutsPre.muC G d τ := lt_of_le_of_ne (tree_muC_nonneg hd τ) (Ne.symm hμ)
  have hI := (tree_muC_pos_iff hd τ).1 hpos
  unfold IsIndep at hI
  by_contra hc
  have hc' : τ c = true := by simpa using hc
  exact hI y (tree_mem_occSet.2 (by rw [hτ y hy, hσy])) c (tree_mem_occSet.2 hc') hadj

end Markov

/-! ### The coupling bound for the Doob coefficients (`levels.md:86–92`) -/

section Coupling

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Valid exposed set for the word `γ`: parent exposed, subtree frontier exposed, subtree interior
not exposed (the per-step condition of `TreePF`). -/
def TreeValid {d : ℕ} (a : V) (T : Cut V d) (γ : Wd d) (B : Finset V) : Prop :=
  treePar a T γ ∈ B ∧ SCCutsPre.bdry d (subCut T γ) ⊆ B ∧ ∀ z ∈ treeSubLab T γ, z ∉ B

/-- **The coupling majorant**: `Σ_{δ ⪰ γ} L(lab δ) ∏_{(γ,δ]} pr`. -/
def treeWt {d : ℕ} (L : V → ℝ) (pr : Wd d → ℝ) (T : Cut V d) (γ : Wd d) : ℝ :=
  ∑ δ ∈ T.S.filter (fun δ => γ <+: δ),
    L (T.lab δ) * SCAng.pathW (fun v i => pr (γ ++ v ++ [i])) (δ.drop γ.length)

lemma treeWt_nonneg {d : ℕ} {L : V → ℝ} {pr : Wd d → ℝ} (hL : ∀ u, 0 ≤ L u) (hpr : ∀ c, 0 ≤ pr c)
    (T : Cut V d) (γ : Wd d) : 0 ≤ treeWt L pr T γ := by
  unfold treeWt
  refine sum_nonneg fun δ _ => mul_nonneg (hL _) ?_
  exact SCAng.pathW_nonneg (fun _ _ => hpr _) _

/-- The majorant splits over the children. -/
lemma treeWt_decomp {d : ℕ} (L : V → ℝ) (pr : Wd d → ℝ) (T : Cut V d) {γ : Wd d} (hγ : γ ∈ T.S) :
    treeWt L pr T γ = L (T.lab γ) + ∑ i : Fin (d + 1), pr (γ ++ [i]) * treeWt L pr T (γ ++ [i]) := by
  classical
  unfold treeWt
  have hmem : γ ∈ T.S.filter (fun δ => γ <+: δ) := mem_filter.2 ⟨hγ, List.prefix_refl γ⟩
  rw [← add_sum_erase _ _ hmem, List.drop_length, SCAng.pathW_nil, mul_one]
  congr 1
  set g : Wd d → Fin (d + 1) := fun δ => (δ.drop γ.length).headD 0 with hg
  rw [← Finset.sum_fiberwise ((T.S.filter (fun δ => γ <+: δ)).erase γ) g]
  refine sum_congr rfl fun i _ => ?_
  have hset : ((T.S.filter (fun δ => γ <+: δ)).erase γ).filter (fun δ => g δ = i) =
      T.S.filter (fun δ => γ ++ [i] <+: δ) := by
    ext δ
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hne, hδ, ⟨t, rfl⟩⟩, hgi⟩
      refine ⟨hδ, ?_⟩
      rcases t with _ | ⟨j, t⟩
      · exact absurd (List.append_nil γ) hne
      · have : j = i := by simpa [hg] using hgi
        subst this
        exact ⟨t, by simp⟩
    · rintro ⟨hδ, ⟨t, rfl⟩⟩
      refine ⟨⟨fun h => ?_, hδ, ⟨[i] ++ t, by simp⟩⟩, by simp [hg]⟩
      have := congrArg List.length h
      simp at this
  rw [hset, mul_sum]
  refine sum_congr rfl fun δ hδ => ?_
  obtain ⟨-, ⟨t, rfl⟩⟩ := mem_filter.1 hδ
  have h1 : (γ ++ [i] ++ t).drop γ.length = i :: t := by simp
  have h2 : (γ ++ [i] ++ t).drop (γ ++ [i]).length = t := by simp
  rw [h1, h2, SCAng.pathW_cons]
  have hsh : SCAng.shift (fun v j => pr (γ ++ v ++ [j])) i = fun v j => pr (γ ++ [i] ++ v ++ [j]) := by
    funext v j; simp [SCAng.shift]
  rw [hsh]
  beta_reduce
  (try simp only [List.append_nil])
  ring

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma tree_kid_adj {x : V} {pre : Option V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {γ : Wd d} {i : Fin (d + 1)} (h : γ ++ [i] ∈ T.S ∪ T.P) : G.Adj (T.lab γ) (T.lab (γ ++ [i])) := by
  have := hT.adj (γ ++ [i]) h (by simp)
  rwa [List.dropLast_concat] at this

lemma tree_treePar_kid (a : V) (T : Cut V d) (γ : Wd d) (i : Fin (d + 1)) :
    treePar a T (γ ++ [i]) = T.lab γ := by
  unfold treePar; simp

lemma tree_bdry_sub_kid (T : Cut V d) (γ : Wd d) (i : Fin (d + 1)) :
    SCCutsPre.bdry d (subCut T (γ ++ [i])) ⊆ SCCutsPre.bdry d (subCut T γ) := by
  intro z hz
  obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hz
  refine mem_image.2 ⟨[i] ++ δ, tree_mem_sub_P.2 ?_, ?_⟩
  · have := tree_mem_sub_P.1 hδ; simpa using this
  · simp [subCut]

lemma tree_subLab_kid (T : Cut V d) (γ : Wd d) (i : Fin (d + 1)) :
    treeSubLab T (γ ++ [i]) ⊆ treeSubLab T γ := by
  intro z hz
  obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hz
  refine mem_image.2 ⟨[i] ++ δ, tree_mem_sub_S.2 ?_, ?_⟩
  · have := tree_mem_sub_S.1 hδ; simpa using this
  · simp [subCut]

lemma tree_mem_subLab {T : Cut V d} {γ : Wd d} {z : V} :
    z ∈ treeSubLab T γ ↔ ∃ δ, γ ++ δ ∈ T.S ∧ T.lab (γ ++ δ) = z := by
  unfold treeSubLab
  simp only [mem_image, tree_mem_sub_S]
  constructor
  · rintro ⟨δ, h, rfl⟩; exact ⟨δ, h, by simp [subCut]⟩
  · rintro ⟨δ, h, rfl⟩; exact ⟨δ, h, by simp [subCut]⟩

lemma tree_lab_not_subLab_kid {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {γ : Wd d} (hγ : γ ∈ T.S) (i : Fin (d + 1)) :
    T.lab γ ∉ treeSubLab T (γ ++ [i]) := by
  intro h
  obtain ⟨δ, hδ, he⟩ := tree_mem_subLab.1 h
  have := hT.inj hδ hγ he
  have := congrArg List.length this
  simp at this

lemma tree_kid_not_subLab_kid {x : V} {pre : Option V} {T : Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {γ : Wd d} {i j : Fin (d + 1)} (hij : i ≠ j)
    (hi : γ ++ [i] ∈ T.S) : T.lab (γ ++ [i]) ∉ treeSubLab T (γ ++ [j]) := by
  intro h
  obtain ⟨δ, hδ, he⟩ := tree_mem_subLab.1 h
  have e := hT.inj hδ hi he
  have e' : [j] ++ δ = [i] := by
    have : γ ++ ([j] ++ δ) = γ ++ [i] := by simpa using e
    exact List.append_cancel_left this
  have : j = i := by
    have := congrArg List.head? e'
    simpa using this
  exact hij this.symm

lemma tree_kidP_bdry (T : Cut V d) {γ : Wd d} {i : Fin (d + 1)} (h : γ ++ [i] ∈ T.P) :
    T.lab (γ ++ [i]) ∈ SCCutsPre.bdry d (subCut T γ) :=
  mem_image.2 ⟨[i], tree_mem_sub_P.2 h, by simp [subCut]⟩

lemma tree_valid_kid {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    {γ : Wd d} (hγ : γ ∈ T.S) {B : Finset V} (hB : TreeValid a T γ B) (i : Fin (d + 1)) :
    TreeValid a T (γ ++ [i]) (insert (T.lab γ) B) := by
  refine ⟨by rw [tree_treePar_kid]; exact mem_insert_self _ _,
    (tree_bdry_sub_kid T γ i).trans (hB.2.1.trans (subset_insert _ _)), fun z hz hzB => ?_⟩
  rcases mem_insert.1 hzB with h | h
  · exact tree_lab_not_subLab_kid hT hγ i (h ▸ hz)
  · exact hB.2.2 z (tree_subLab_kid T γ i hz) h

lemma tree_valid_insert {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    {γ : Wd d} {B : Finset V} {i j : Fin (d + 1)} (hij : i ≠ j) (hi : γ ++ [i] ∈ T.S)
    (hB : TreeValid a T (γ ++ [j]) B) :
    TreeValid a T (γ ++ [j]) (insert (T.lab (γ ++ [i])) B) := by
  refine ⟨mem_insert_of_mem hB.1, hB.2.1.trans (subset_insert _ _), fun z hz hzB => ?_⟩
  rcases mem_insert.1 hzB with h | h
  · exact tree_kid_not_subLab_kid hT hij hi (h ▸ hz)
  · exact hB.2.2 z hz h

/-- The frontier children of `γ` are vacant. -/
def TreeKidsVac (T : Cut V d) (γ : Wd d) (ρ : V → Bool) : Prop :=
  ∀ i : Fin (d + 1), γ ++ [i] ∈ T.P → ρ (T.lab (γ ++ [i])) = false

/-- The Lipschitz profile of an observable (feasible flips only). -/
def TreeLip (μ : (V → Bool) → ℝ) (L : V → ℝ) (g : (V → Bool) → ℝ) : Prop :=
  ∀ u τ, 0 < μ (Function.update τ u true) →
    |g (Function.update τ u true) - g (Function.update τ u false)| ≤ L u


/-- **Exposing the children** (`levels.md:88`): occupying `w` forces its children vacant, and with
all neighbours exposed vacant the spin of `w` decouples; each child contributes its occupation
times its own Doob coefficient. -/
lemma tree_coupling_kids (hd : 2 ≤ d) {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    {L : V → ℝ} {pr : Wd d → ℝ} (hpr0 : ∀ c, 0 ≤ pr c) (hL0 : ∀ u, 0 ≤ L u)
    {γ : Wd d} (hγ : γ ∈ T.S) (g : (V → Bool) → ℝ)
    (hgw : ∀ τ b, g (Function.update τ (T.lab γ) b) = g τ)
    (hkid : ∀ i : Fin (d + 1), γ ++ [i] ∈ T.S → ∀ B, TreeValid a T (γ ++ [i]) B → ∀ ρ,
      0 < SCCutsPre.muC G d ρ → ρ (T.lab γ) = false →
      |SCCutsPre.condE (SCCutsPre.muC G d) B (SCCutsPre.occB (T.lab (γ ++ [i]))) ρ *
          treeCoef (SCCutsPre.muC G d) g B (T.lab (γ ++ [i])) ρ| ≤
        pr (γ ++ [i]) * treeWt L pr T (γ ++ [i])) :
    ∀ (ks : List (Fin (d + 1))) (B : Finset V) (ρ : V → Bool), ks.Nodup → T.lab γ ∈ B →
      (∀ y, G.Adj (T.lab γ) y →
        (y ∈ B ∧ ρ y = false) ∨ ∃ i ∈ ks, γ ++ [i] ∈ T.S ∧ y = T.lab (γ ++ [i])) →
      (∀ i ∈ ks, γ ++ [i] ∈ T.S → TreeValid a T (γ ++ [i]) B) →
      0 < SCCutsPre.muC G d ρ →
      |SCCutsPre.condE (SCCutsPre.muC G d) B g (Function.update ρ (T.lab γ) true) -
          SCCutsPre.condE (SCCutsPre.muC G d) B g (Function.update ρ (T.lab γ) false)| ≤
        (ks.map (fun i => pr (γ ++ [i]) * treeWt L pr T (γ ++ [i]))).sum := by
  have hμ := tree_muC_nonneg (G := G) hd
  intro ks
  induction ks with
  | nil =>
    intro B ρ _ hwB hnb _ hρ
    have hnbB : ∀ y, G.Adj (T.lab γ) y → y ∈ B ∧ ρ y = false := by
      intro y hy
      rcases hnb y hy with h | ⟨i, hi, _⟩
      · exact h
      · simp at hi
    rw [tree_condE_free_site hd hwB (fun y hy => (hnbB y hy).1) g hgw ρ hρ
      (fun y hy => (hnbB y hy).2), sub_self, abs_zero]
    simp
  | cons i ks ih =>
    intro B ρ hnd hwB hnb hval hρ
    have hnd' := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hc : γ ++ [i] ∈ T.S
    · have hcsub : T.lab (γ ++ [i]) ∈ treeSubLab T (γ ++ [i]) :=
        tree_mem_subLab.2 ⟨[], by simpa using hc, by simp⟩
      have huB : T.lab (γ ++ [i]) ∉ B := (hval i (by simp) hc).2.2 _ hcsub
      have huw : T.lab (γ ++ [i]) ≠ T.lab γ := by
        intro e
        have := congrArg List.length (hT.inj hc hγ e)
        simp at this
      have hadj : G.Adj (T.lab γ) (T.lab (γ ++ [i])) := tree_kid_adj hT (mem_union_left _ hc)
      have E1 : SCCutsPre.condE (SCCutsPre.muC G d) B g (Function.update ρ (T.lab γ) true) =
          SCCutsPre.condE (SCCutsPre.muC G d) (insert (T.lab (γ ++ [i])) B) g
            (Function.update (Function.update ρ (T.lab (γ ++ [i])) false) (T.lab γ) true) := by
        rw [tree_condE_insert_fib_forced (T.lab (γ ++ [i])) B _
          (by rw [Function.update_of_ne huw]; simp)
          (tree_force_of_nbr hd hwB (by simp) hadj) g]
        refine tree_condE_congr _ _ _ (fun z hz => ?_)
        have hzu : z ≠ T.lab (γ ++ [i]) := fun e => huB (e ▸ hz)
        by_cases hzw : z = T.lab γ
        · subst hzw; simp
        · simp [Function.update_of_ne hzw, Function.update_of_ne hzu]
      have E3 := tree_condE_split hμ huB g (Function.update ρ (T.lab γ) false)
      have hcomm : Function.update (Function.update ρ (T.lab γ) false) (T.lab (γ ++ [i])) false =
          Function.update (Function.update ρ (T.lab (γ ++ [i])) false) (T.lab γ) false :=
        Function.update_comm huw.symm _ _ _
      have hIH := ih (insert (T.lab (γ ++ [i])) B) (Function.update ρ (T.lab (γ ++ [i])) false)
        hnd'.2 (mem_insert_of_mem hwB) ?_ ?_ (tree_muC_update_false_pos G hd _ ρ hρ)
      · have hk := hkid i hc B (hval i (by simp) hc) (Function.update ρ (T.lab γ) false)
          (tree_muC_update_false_pos G hd _ ρ hρ) (by simp)
        rw [E1, E3, hcomm]
        set X1 := SCCutsPre.condE (SCCutsPre.muC G d) (insert (T.lab (γ ++ [i])) B) g
          (Function.update (Function.update ρ (T.lab (γ ++ [i])) false) (T.lab γ) true)
        set X0 := SCCutsPre.condE (SCCutsPre.muC G d) (insert (T.lab (γ ++ [i])) B) g
          (Function.update (Function.update ρ (T.lab (γ ++ [i])) false) (T.lab γ) false)
        set Y := SCCutsPre.condE (SCCutsPre.muC G d) B (SCCutsPre.occB (T.lab (γ ++ [i])))
            (Function.update ρ (T.lab γ) false) *
          treeCoef (SCCutsPre.muC G d) g B (T.lab (γ ++ [i])) (Function.update ρ (T.lab γ) false)
        calc |X1 - (X0 + Y)| = |(X1 - X0) - Y| := by ring_nf
          _ ≤ |X1 - X0| + |Y| := abs_sub _ _
          _ ≤ _ := add_le_add hIH hk
          _ = _ := add_comm _ _
      · intro y hy
        rcases hnb y hy with ⟨hyB, hρy⟩ | ⟨j, hj, hjS, rfl⟩
        · refine Or.inl ⟨mem_insert_of_mem hyB, ?_⟩
          by_cases hyu : y = T.lab (γ ++ [i])
          · subst hyu; simp
          · rw [Function.update_of_ne hyu]; exact hρy
        · rcases List.mem_cons.1 hj with rfl | hj'
          · exact Or.inl ⟨mem_insert_self _ _, by simp⟩
          · exact Or.inr ⟨j, hj', hjS, rfl⟩
      · intro j hj hjS
        have hij : i ≠ j := fun e => hnd'.1 (e ▸ hj)
        exact tree_valid_insert hT hij hc (hval j (by simp [hj]) hjS)
    · have hIH := ih B ρ hnd'.2 hwB ?_ (fun j hj hjS => hval j (by simp [hj]) hjS) hρ
      · exact hIH.trans (le_add_of_nonneg_left (mul_nonneg (hpr0 _) (treeWt_nonneg hL0 hpr0 _ _)))
      · intro y hy
        rcases hnb y hy with h | ⟨j, hj, hjS, rfl⟩
        · exact Or.inl h
        · rcases List.mem_cons.1 hj with rfl | hj'
          · exact absurd hjS hc
          · exact Or.inr ⟨j, hj', hjS, rfl⟩

/-- **The coupling bound** (`levels.md:92`): the Doob coefficient of exposing `γ` is bounded by the
leaf profile of the observable below `γ`, weighted by the products of occupation bounds. -/
theorem tree_coupling (hd : 2 ≤ d) {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    {L : V → ℝ} {pr : Wd d → ℝ} (hpr0 : ∀ c, 0 ≤ pr c) (hL0 : ∀ u, 0 ≤ L u)
    (hmsg : ∀ c ∈ T.S, ∀ B, TreeValid a T c B → ∀ ρ, 0 < SCCutsPre.muC G d ρ →
      ρ (treePar a T c) = false →
      SCCutsPre.condE (SCCutsPre.muC G d) B (SCCutsPre.occB (T.lab c)) ρ ≤ pr c) :
    ∀ γ ∈ T.S, ∀ B, TreeValid a T γ B → ∀ ρ, 0 < SCCutsPre.muC G d ρ →
      ρ (treePar a T γ) = false → TreeKidsVac T γ ρ → ∀ g, TreeLip (SCCutsPre.muC G d) L g →
      |treeCoef (SCCutsPre.muC G d) g B (T.lab γ) ρ| ≤ treeWt L pr T γ := by
  have hμ := tree_muC_nonneg (G := G) hd
  suffices H : ∀ n : ℕ, ∀ γ ∈ T.S, (∀ δ ∈ T.S, γ <+: δ → δ.length < γ.length + n) →
      ∀ B, TreeValid a T γ B → ∀ ρ, 0 < SCCutsPre.muC G d ρ →
      ρ (treePar a T γ) = false → TreeKidsVac T γ ρ → ∀ g, TreeLip (SCCutsPre.muC G d) L g →
      |treeCoef (SCCutsPre.muC G d) g B (T.lab γ) ρ| ≤ treeWt L pr T γ by
    intro γ hγ
    refine H (T.S.sup List.length + 1) γ hγ (fun δ hδ _ => ?_)
    have := Finset.le_sup (f := List.length) hδ
    omega
  intro n
  induction n with
  | zero =>
    intro γ hγ hn
    have := hn γ hγ (List.prefix_refl γ)
    omega
  | succ n ih =>
    intro γ hγ hn B hB ρ hρ hpar hkv g hg
    set w := T.lab γ with hw
    set g0 : (V → Bool) → ℝ := fun τ => g (Function.update τ w false) with hg0
    set g1 : (V → Bool) → ℝ := fun τ => g (Function.update τ w true) with hg1
    have e1 : SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g (Function.update ρ w true) =
        SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g1 (Function.update ρ w true) := by
      refine tree_condE_congr_fun hμ _ _ (fun τ hτ _ => ?_)
      have : τ w = true := by simpa using hτ w (mem_insert_self _ _)
      simp only [hg1]
      rw [← this, Function.update_eq_self]
    have e0 : SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g (Function.update ρ w false) =
        SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g0 (Function.update ρ w false) := by
      refine tree_condE_congr_fun hμ _ _ (fun τ hτ _ => ?_)
      have : τ w = false := by simpa using hτ w (mem_insert_self _ _)
      simp only [hg0]
      rw [← this, Function.update_eq_self]
    have hfirst : |SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g1 (Function.update ρ w true) -
        SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g0 (Function.update ρ w true)| ≤ L w := by
      rw [tree_condE_sub]
      refine tree_abs_condE_le_of_pos hμ _ _ (hL0 w) _ (fun τ hτ hτμ => ?_)
      have hτw : τ w = true := by simpa using hτ w (mem_insert_self _ _)
      have hu : Function.update τ w true = τ := by rw [← hτw, Function.update_eq_self]
      have := hg w τ (by rw [hu]; exact hτμ)
      simpa [hg0, hg1] using this
    have hgw0 : ∀ τ b, g0 (Function.update τ w b) = g0 τ := by
      intro τ b; simp [hg0]
    have hlip0 : TreeLip (SCCutsPre.muC G d) L g0 := by
      intro u τ hτ
      by_cases huw : u = w
      · subst huw
        simp only [hg0, Function.update_idem, sub_self, abs_zero]
        exact hL0 _
      · have h1 : ∀ b, g0 (Function.update τ u b) =
            g (Function.update (Function.update τ w false) u b) := by
          intro b; simp only [hg0]; rw [Function.update_comm huw]
        rw [h1, h1]
        refine hg u _ ?_
        rw [← Function.update_comm huw]
        exact tree_muC_update_false_pos G hd w _ hτ
    have hkid : ∀ i : Fin (d + 1), γ ++ [i] ∈ T.S → ∀ B', TreeValid a T (γ ++ [i]) B' → ∀ ρ',
        0 < SCCutsPre.muC G d ρ' → ρ' (T.lab γ) = false →
        |SCCutsPre.condE (SCCutsPre.muC G d) B' (SCCutsPre.occB (T.lab (γ ++ [i]))) ρ' *
            treeCoef (SCCutsPre.muC G d) g0 B' (T.lab (γ ++ [i])) ρ'| ≤
          pr (γ ++ [i]) * treeWt L pr T (γ ++ [i]) := by
      intro i hc B' hB' ρ' hρ' hρw
      have hPar : treePar a T (γ ++ [i]) = T.lab γ := tree_treePar_kid a T γ i
      by_cases hkv' : TreeKidsVac T (γ ++ [i]) ρ'
      · have hP0 := (tree_condE_occB_mem_Icc hμ B' (T.lab (γ ++ [i])) ρ').1
        have hP1 := hmsg _ hc B' hB' ρ' hρ' (by rw [hPar]; exact hρw)
        have hn' : ∀ δ ∈ T.S, γ ++ [i] <+: δ → δ.length < (γ ++ [i]).length + n := by
          intro δ hδ hpre
          have := hn δ hδ ((List.prefix_append γ [i]).trans hpre)
          simp only [List.length_append, List.length_singleton]
          omega
        have hD := ih (γ ++ [i]) hc hn' B' hB' ρ' hρ' (by rw [hPar]; exact hρw) hkv' g0 hlip0
        rw [abs_mul, abs_of_nonneg hP0]
        exact mul_le_mul hP1 hD (abs_nonneg _) (hpr0 _)
      · unfold TreeKidsVac at hkv'
        push Not at hkv'
        obtain ⟨j, hjP, hjocc⟩ := hkv'
        have hjB : T.lab (γ ++ [i] ++ [j]) ∈ B' := hB'.2.1 (tree_kidP_bdry T hjP)
        have hjadj : G.Adj (T.lab (γ ++ [i] ++ [j])) (T.lab (γ ++ [i])) :=
          (tree_kid_adj hT (mem_union_right _ hjP)).symm
        have hjocc' : ρ' (T.lab (γ ++ [i] ++ [j])) = true := by simpa using hjocc
        rw [tree_condE_occB_forced _ B' ρ' (tree_force_of_nbr hd hjB hjocc' hjadj), zero_mul,
          abs_zero]
        exact mul_nonneg (hpr0 _) (treeWt_nonneg hL0 hpr0 _ _)
    have hkids := tree_coupling_kids hd hT hpr0 hL0 hγ g0 hgw0 hkid (List.finRange (d + 1))
      (insert w B) ρ (List.nodup_finRange _) (mem_insert_self _ _) ?_
      (fun i _ hiS => tree_valid_kid hT hγ hB i) hρ
    · have hsum : ((List.finRange (d + 1)).map
          (fun i => pr (γ ++ [i]) * treeWt L pr T (γ ++ [i]))).sum =
          ∑ i : Fin (d + 1), pr (γ ++ [i]) * treeWt L pr T (γ ++ [i]) := by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
      rw [hsum] at hkids
      unfold treeCoef
      rw [e1, e0, treeWt_decomp L pr T hγ]
      calc |SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g1 (Function.update ρ w true) -
            SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g0 (Function.update ρ w false)|
          ≤ |SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g1 (Function.update ρ w true) -
              SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g0 (Function.update ρ w true)| +
            |SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g0 (Function.update ρ w true) -
              SCCutsPre.condE (SCCutsPre.muC G d) (insert w B) g0 (Function.update ρ w false)| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add hfirst hkids
    · intro y hy
      rcases hT.complete γ hγ y hy with ⟨hne, rfl⟩ | ⟨h0, hpre⟩ | ⟨i, hi, rfl⟩
      · refine Or.inl ⟨mem_insert_of_mem ?_, ?_⟩
        · have := hB.1; unfold treePar at this; rwa [if_neg hne] at this
        · have := hpar; unfold treePar at this; rwa [if_neg hne] at this
      · have hya : y = a := by injection hpre with h; exact h.symm
        subst hya
        refine Or.inl ⟨mem_insert_of_mem ?_, ?_⟩
        · have := hB.1; unfold treePar at this; rwa [if_pos h0] at this
        · have := hpar; unfold treePar at this; rwa [if_pos h0] at this
      · rcases mem_union.1 hi with hS | hP
        · exact Or.inr ⟨i, List.mem_finRange i, hS, rfl⟩
        · exact Or.inl ⟨mem_insert_of_mem (hB.2.1 (tree_kidP_bdry T hP)), hkv i hP⟩

end Coupling

/-! ### Occupation bounds from the sandwich (`levels.md:84`, heat (H13)) -/

section Msg

open CritFPTAS.SCHeat CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `SCHeatN_h13_route.lean:202` (`h13_route_rec`) at any free site of critical activity. -/
lemma tree_route_rec_all {d : ℕ} {lamLo : ℝ} (hlo : 0 < lamLo) {S P : Finset (List α)}
    {lam : List α → ℝ} (hP : PinTree d lamLo S P lam) {Z : Type*} (lab : List α → Z)
    (τ : Z → Bool) (u : List α) (hu : u ∈ S) (hlam : lam u = lamc d) :
    occMsg (pinS S P lab τ) lam u =
      parOcc (lamc d) (fun i => SCHeat.N.h13_route_Q S P lab lam τ (u ++ [i])) := by
  have hpos : ∀ v ∈ pinS S P lab τ, 0 ≤ lam v := fun v hv =>
    (hlo.trans_le (hP.lam_lo v (mem_filter.1 hv).1)).le
  by_cases hu' : u ∈ pinS S P lab τ
  · rw [SCHeat.tree_rec _ lam hpos u, if_pos hu', hlam]
    congr 1
    funext i
    unfold SCHeat.N.h13_route_Q
    split_ifs with hiP hτ
    · exfalso
      have := (mem_filter.1 hu').2 _ hiP List.dropLast_concat
      rw [this] at hτ
      exact Bool.false_ne_true hτ
    · rw [SCHeat.tree_rec _ lam hpos (u ++ [i]), if_neg]
      intro hmem
      exact Finset.disjoint_left.1 hP.disj (mem_filter.1 hmem).1 hiP
    · rfl
  · rw [SCHeat.tree_rec _ lam hpos u, if_neg hu']
    have hex : ∃ γ ∈ P, γ.dropLast = u ∧ τ (lab γ) = true := by
      by_contra hne
      push Not at hne
      exact hu' (mem_filter.2 ⟨hu, fun γ hγ hγu => by simpa using hne γ hγ hγu⟩)
    obtain ⟨γ, hγP, hγu, hγτ⟩ := hex
    have hγ0 : γ ≠ [] := (hP.pin_par γ hγP).1
    have hγeq : u ++ [γ.getLast hγ0] = γ := by
      rw [← hγu]; exact List.dropLast_append_getLast hγ0
    have hz : ∏ i, (1 - SCHeat.N.h13_route_Q S P lab lam τ (u ++ [i])) = 0 := by
      refine prod_eq_zero (mem_univ (γ.getLast hγ0)) ?_
      unfold SCHeat.N.h13_route_Q
      rw [hγeq, if_pos hγP, if_pos hγτ]
      ring
    unfold parOcc
    rw [hz]
    simp

/-- `SCHeatN_h13_route.lean:137` (`h13_route_sand`) at every free site, the root included. -/
lemma tree_sand_all {d : ℕ} (hd : 2 ≤ d) (S P : Finset (List α)) (p Q : List α → ℝ)
    (hrec : ∀ u ∈ S, p u = parOcc (lamc d) (fun i => Q (u ++ [i])))
    (hQp : ∀ c, c ∉ P → Q c = p c) (hQ : ∀ c, 0 ≤ Q c ∧ Q c ≤ 1)
    (hp0 : ∀ c, c ∉ S → p c = 0)
    (hcard : ∀ u ∈ S, (univ.filter (fun i => u ++ [i] ∈ S ∪ P)).card = d) :
    ∀ k : ℕ, ∀ u ∈ S, (∀ γ' ∈ P, u <+: γ' → u.length + (k + 1) ≤ γ'.length) →
      p u ∈ sandI d (k + 1) := by
  have hoff : ∀ u : List α, ∀ i, i ∉ univ.filter (fun i => u ++ [i] ∈ S ∪ P) →
      (fun i => Q (u ++ [i])) i = 0 := by
    intro u i hi
    simp only [mem_filter, mem_univ, true_and, mem_union, not_or] at hi
    show Q (u ++ [i]) = 0
    rw [hQp _ hi.2, hp0 _ hi.1]
  intro k
  induction k with
  | zero =>
    intro u hu _
    have h := SCHeat.N.h13_route_row_mem hd _ (hcard u hu) (fun i => Q (u ++ [i])) (hoff u)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (fun i _ => by rw [Set.uIcc_of_le zero_le_one]; exact hQ _)
    rw [fwd_one hd] at h
    show p u ∈ sandI d 1
    rw [sandI_one, hrec u hu]
    exact h
  | succ k ih =>
    intro u hu hpin
    have hkid : ∀ i ∈ univ.filter (fun i => u ++ [i] ∈ S ∪ P),
        (fun i => Q (u ++ [i])) i ∈ sandI d (k + 1) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi
      have hnP : u ++ [i] ∉ P := fun hP => by
        have := hpin _ hP (List.prefix_append u [i])
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hS : u ++ [i] ∈ S := hi.resolve_right hnP
      show Q (u ++ [i]) ∈ sandI d (k + 1)
      rw [hQp _ hnP]
      refine ih _ hS (fun γ' hγ' hpre => ?_)
      have := hpin γ' hγ' ((List.prefix_append u [i]).trans hpre)
      simp only [List.length_append, List.length_singleton]
      omega
    have h := SCHeat.N.h13_route_row_mem hd _ (hcard u hu) (fun i => Q (u ++ [i])) (hoff u)
      (iter_mem hd (k + 1)) (iter_mem hd k)
      (fun i hi => by have := hkid i hi; rwa [sandI_succ] at this)
    rw [iter_succ' (k + 1), iter_succ' k] at h
    rw [sandI_succ, hrec u hu]
    exact h

end Msg

section MsgCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The forecast of a deep balanced forward cut is close to `1/d`** (`levels.md:84` "Elsewhere
all child messages are uniformly close to neutrality by the scalar comparison"). -/
lemma tree_fcCut_le_msg {d : ℕ} (hd : 2 ≤ d) (hCM : CutMarkovIface d) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {y p : V} {T : Cut V d}, SCCutsPre.IsCut G d y (some p) T →
      (∀ v, G.degree v ≤ d + 1) → G.Adj p y → SCCutsPre.IsBal d (some p) K T →
      ∀ σ, 0 < SCCutsPre.muC G d σ →
      fcCut G d p T σ ≤ 1 / d + A / Real.sqrt ((T.S.sup List.length + 1 : ℕ) : ℝ) := by
  obtain ⟨Cw, hCw, hw⟩ := SCAng.sand_width hd
  set K' : ℕ := max K 1 with hK'def
  have hK'1 : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast (le_max_right K 1)
  have hK'0 : (0 : ℝ) < (K' : ℝ) := by linarith
  refine ⟨Cw * Real.sqrt K', mul_nonneg hCw (Real.sqrt_nonneg _), ?_⟩
  intro V _ _ G _ y p T hT hdeg hadj hbal σ hσ
  have hbal' : SCCutsPre.IsBal d (some p) K' T := SCCutsPre.isBal_mono hbal (le_max_left _ _)
  set lam' : Wd d → ℝ := fun γ => Function.update (fun _ => lamc d) p 0 (treeFillLab T γ)
    with hlam'
  set τ := treeVac T (Function.update σ p false) with hτ
  have hPT := tree_fill_pinTree hT hdeg hadj
  have hCR := tree_fill_isCritReg hT hdeg hadj
  have hBal := tree_fill_isBalanced hT hdeg hbal'
  have hfill : SCHeat.predObs T.S T.P T.lab
      (fun γ => Function.update (fun _ => lamc d) p 0 (T.lab γ)) (Function.update σ p false) 1
      (fun _ : Fin (d + 1) => (0 : ℝ)) =
      SCHeat.predObs T.S (treeFillP T) (treeFillLab T) lam' τ 1 (fun _ : Fin (d + 1) => (0 : ℝ)) := by
    rw [← tree_predObs_fill hT (fun γ => Function.update (fun _ => lamc d) p 0 (T.lab γ)) _ 1
      (fun _ : Fin (d + 1) => (0 : ℝ))]
    exact tree_predObs_congr_lam T.S (treeFillP T) (treeFillLab T)
      (fun v hv => by simp only [hlam']; rw [tree_fillLab_used T (mem_union_left _ hv)]) _ 1
      (fun _ : Fin (d + 1) => (0 : ℝ))
  have hlin : SCHeat.linObs (1 : ℝ) (fun _ : Fin (d + 1) => (0 : ℝ)) = SCHeat.ind [] := by
    funext J; simp [SCHeat.linObs]
  rw [tree_fcCut_eq_predObs hd hCM hT σ hσ, hfill]
  unfold SCHeat.predObs
  rw [hlin]
  change SCHeat.marg _ lam' [] ≤ _
  rw [← SCHeat.occMsg_nil]
  -- the sandwich on the filled tree
  have hlampos : ∀ v ∈ T.S, 0 < lam' v := by
    intro v hv
    have hne : treeFillLab T v ≠ p := by
      rw [tree_fillLab_used T (mem_union_left _ hv)]; exact hT.pre_out p rfl v hv
    simp only [hlam', Function.update_of_ne hne]
    exact lamc_pos hd
  have hpos' : ∀ v ∈ SCHeat.pinS T.S (treeFillP T) (treeFillLab T) τ, 0 ≤ lam' v :=
    fun v hv => (hlampos v (mem_filter.1 hv).1).le
  have hp0 : ∀ c, c ∉ T.S → SCHeat.occMsg (SCHeat.pinS T.S (treeFillP T) (treeFillLab T) τ) lam' c = 0 :=
    fun c hc => by
      rw [SCHeat.tree_rec _ lam' hpos' c,
        if_neg (show c ∉ SCHeat.pinS T.S (treeFillP T) (treeFillLab T) τ from
          fun h => hc (mem_filter.1 h).1)]
  have hsand := tree_sand_all hd T.S (treeFillP T)
    (SCHeat.occMsg (SCHeat.pinS T.S (treeFillP T) (treeFillLab T) τ) lam')
    (SCHeat.N.h13_route_Q T.S (treeFillP T) (treeFillLab T) lam' τ)
    (fun u hu => tree_route_rec_all (lamc_pos hd) hPT (treeFillLab T) τ u hu (by
      have hne : treeFillLab T u ≠ p := by
        rw [tree_fillLab_used T (mem_union_left _ hu)]; exact hT.pre_out p rfl u hu
      simp only [hlam', Function.update_of_ne hne]))
    (fun c hc => by unfold SCHeat.N.h13_route_Q; rw [if_neg hc])
    (SCHeat.N.h13_route_Q_mem (treeFillLab T) hlampos τ) hp0
    (fun u hu => tree_fill_slots hT hdeg hadj hu)
  -- a deepest interior word and its pin
  set H := T.S.sup List.length with hH
  obtain ⟨δ, hδ, hδmax⟩ := T.S.exists_max_image List.length ⟨[], hT.root_mem⟩
  have hδH : δ.length = H := le_antisymm (Finset.le_sup hδ) (Finset.sup_le hδmax)
  have hslots := tree_fill_slots hT hdeg hadj hδ
  obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), δ ++ [i] ∈ T.S ∪ treeFillP T := by
    by_contra hne
    push Not at hne
    have : (univ.filter fun i : Fin (d + 1) => δ ++ [i] ∈ T.S ∪ treeFillP T) = ∅ :=
      filter_eq_empty_iff.2 fun i _ => hne i
    rw [this, card_empty] at hslots
    omega
  have hiP : δ ++ [i] ∈ treeFillP T := by
    rcases mem_union.1 hi with h | h
    · have := hδmax _ h; simp at this
    · exact h
  have hpinlen : ∀ γ' ∈ treeFillP T, ((H + 1 : ℕ) : ℝ) ≤ (K' : ℝ) * γ'.length := by
    intro γ' hγ'
    have := hBal [] hT.root_mem (δ ++ [i]) hiP γ' hγ' (List.nil_prefix) (List.nil_prefix)
    simpa [hδH] using this
  set r : ℝ := ((H + 1 : ℕ) : ℝ) / K' with hr
  have hr0 : 0 < r := div_pos (by positivity) hK'0
  have hk1 : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.2 hr0
  obtain ⟨k, hk⟩ : ∃ k, ⌈r⌉₊ = k + 1 := ⟨⌈r⌉₊ - 1, by omega⟩
  have hpin : ∀ γ' ∈ treeFillP T, ([] : Wd d) <+: γ' → ([] : Wd d).length + (k + 1) ≤ γ'.length := by
    intro γ' hγ' _
    have hle : r ≤ (γ'.length : ℝ) := by
      rw [hr, div_le_iff₀ hK'0]; linarith [hpinlen γ' hγ', mul_comm (K' : ℝ) γ'.length]
    have := Nat.ceil_le.2 hle
    simp only [List.length_nil, zero_add]
    omega
  have hmem := hsand k [] hT.root_mem hpin
  rw [← hk] at hmem
  have hfix := SCAng.sand_fixed hd hk1 (d := d)
  have hdiam := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hfix hmem)
  have hwk := hw _ hk1
  set q := SCHeat.occMsg (SCHeat.pinS T.S (treeFillP T) (treeFillLab T) τ) lam' []
  have hq : q - 1 / d ≤ Cw / Real.sqrt (⌈r⌉₊ : ℝ) := by
    have h1 := le_abs_self (q - 1 / d)
    have h2 : |q - 1 / d| ≤ |(SCAng.fwd d)^[⌈r⌉₊] 0 - (SCAng.fwd d)^[⌈r⌉₊ - 1] 0| := by
      rw [abs_sub_comm ((SCAng.fwd d)^[⌈r⌉₊ - 1] 0)] at hdiam
      simpa [abs_sub_comm] using hdiam
    linarith
  have hsq : Real.sqrt r ≤ Real.sqrt (⌈r⌉₊ : ℝ) := Real.sqrt_le_sqrt (Nat.le_ceil r)
  have hsr : Real.sqrt r = Real.sqrt ((H + 1 : ℕ) : ℝ) / Real.sqrt K' := Real.sqrt_div' _ hK'0.le
  have h3 : Cw / Real.sqrt (⌈r⌉₊ : ℝ) ≤ Cw * Real.sqrt K' / Real.sqrt ((H + 1 : ℕ) : ℝ) := by
    calc Cw / Real.sqrt (⌈r⌉₊ : ℝ) ≤ Cw / Real.sqrt r :=
          div_le_div_of_nonneg_left hCw (Real.sqrt_pos.2 hr0) hsq
      _ = Cw * Real.sqrt K' / Real.sqrt ((H + 1 : ℕ) : ℝ) := by
          rw [hsr, div_div_eq_mul_div]
  linarith

end MsgCut

section Assemble

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Interior height of the subtree below `c`, plus one. -/
def treeHt (T : Cut V d) (c : Wd d) : ℕ := (subCut T c).S.sup List.length + 1

/-- The occupation majorant at `c`: `1/d + A/√(height)`. -/
def treePr (A : ℝ) (T : Cut V d) (c : Wd d) : ℝ := 1 / d + A / Real.sqrt (treeHt T c)

lemma treePr_nonneg {A : ℝ} (hA : 0 ≤ A) (T : Cut V d) (c : Wd d) : 0 ≤ treePr A T c :=
  add_nonneg (by positivity) (div_nonneg hA (Real.sqrt_nonneg _))

/-- **Occupation bound at an exposed interior word** (`levels.md:84`). -/
lemma tree_msg_bound (hd : 2 ≤ d) (hCM : CutMarkovIface d) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {x a : V} {T : Cut V d}, SCCutsPre.IsCut G d x (some a) T →
      (∀ v, G.degree v ≤ d + 1) → G.Adj a x → SCCutsPre.IsBal d (some a) K T →
      ∀ c ∈ T.S, ∀ B, TreeValid a T c B → ∀ ρ, 0 < SCCutsPre.muC G d ρ →
      ρ (treePar a T c) = false →
      SCCutsPre.condE (SCCutsPre.muC G d) B (SCCutsPre.occB (T.lab c)) ρ ≤ treePr A T c := by
  obtain ⟨A, hA, H⟩ := tree_fcCut_le_msg hd hCM K
  refine ⟨A, hA, ?_⟩
  intro V _ _ G _ x a T hT hdeg hadj hbal c hc B hB ρ hρ hpar
  have hres := tree_resid_markov hd hT hadj hc (treeSubPre_eq_par a T c) B hB.1 hB.2.1
    (fun δ hδ => hB.2.2 _ (mem_image.2 ⟨δ, hδ, rfl⟩)) ρ hρ
  rw [hpar] at hres
  simp only [Bool.false_eq_true, if_false, one_mul] at hres
  have hsub := tree_isCut_sub hT hc
  rw [treeSubPre_eq_par] at hsub
  have hbal' := tree_isBal_sub hbal c
  rw [treeSubPre_eq_par] at hbal'
  have hpadj := tree_subPre_adj hT hadj hc (treeSubPre_eq_par a T c)
  have hf := H hsub hdeg hpadj hbal' ρ hρ
  unfold treePr treeHt
  linarith

/-- **Route products of the occupation majorants** (`levels.md:84`; `SCRP.rp_sqrt`). -/
lemma tree_route_le {A : ℝ} (hA : 0 ≤ A) (hd : 2 ≤ d) {T : Cut V d} {γ b : Wd d}
    (hb : b ∈ T.S) (hγb : γ <+: b) :
    SCAng.pathW (fun v i => treePr A T (γ ++ v ++ [i])) (b.drop γ.length) ≤
      ((d : ℝ)⁻¹) ^ (b.length - γ.length) *
        Real.exp (2 * (d * A) * Real.sqrt ((b.length - γ.length : ℕ) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set δ := b.drop γ.length with hδ
  have hbδ : b = γ ++ δ := (List.prefix_iff_eq_append.1 hγb).symm
  have hlen : δ.length = b.length - γ.length := by rw [hδ, List.length_drop]
  have key := SCRP.rp_sqrt (fun v i => treePr A T (γ ++ v ++ [i]))
    (fun _ _ => treePr_nonneg hA _ _) hd0 (mul_nonneg hd0.le hA) δ (fun t ht => ?_)
  · rw [hlen] at key
    exact key
  · set c := γ ++ δ.take t ++ [δ[t]] with hc
    have hcb : c ++ δ.drop (t + 1) = b := by
      rw [hc, hbδ]
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← List.take_succ_eq_append_getElem ht, List.take_append_drop]
    have hmem : δ.drop (t + 1) ∈ (subCut T c).S := tree_mem_sub_S.2 (by rw [hcb]; exact hb)
    have hsup := Finset.le_sup (f := List.length) hmem
    rw [List.length_drop] at hsup
    have hht : ((δ.length : ℝ) - t) ≤ (treeHt T c : ℝ) := by
      unfold treeHt
      have : δ.length - (t + 1) + 1 ≤ (subCut T c).S.sup List.length + 1 := by omega
      have h2 : ((δ.length - (t + 1) + 1 : ℕ) : ℝ) = (δ.length : ℝ) - t := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h2]; exact_mod_cast this
    have hpos : (0 : ℝ) < (δ.length : ℝ) - t := by
      have : (t : ℝ) < δ.length := by exact_mod_cast ht
      linarith
    show treePr A T c ≤ _
    unfold treePr
    have hsq : Real.sqrt ((δ.length : ℝ) - t) ≤ Real.sqrt (treeHt T c) := Real.sqrt_le_sqrt hht
    have h1 : A / Real.sqrt (treeHt T c) ≤ A / Real.sqrt ((δ.length : ℝ) - t) :=
      div_le_div_of_nonneg_left hA (Real.sqrt_pos.2 hpos) hsq
    have h2 : (d : ℝ)⁻¹ * (1 + d * A / Real.sqrt ((δ.length : ℝ) - t)) =
        1 / d + A / Real.sqrt ((δ.length : ℝ) - t) := by
      field_simp
    rw [h2]
    linarith

/-- The leaf-Lipschitz profile of the shallower forecast (heat (H13) majorant). -/
def treeLipW (C ζ : ℝ) (a : V) (T₁ : Cut V d) (u : V) : ℝ :=
  if u = a then 0 else
    ∑ γ ∈ T₁.P.filter (fun γ => T₁.lab γ = u), C * (d : ℝ) ^ (-(1 - ζ) * (γ.length : ℝ))

lemma treeLipW_nonneg {C ζ : ℝ} (hC : 0 ≤ C) (a : V) (T₁ : Cut V d) (u : V) :
    0 ≤ treeLipW C ζ a T₁ u := by
  unfold treeLipW
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun γ _ => mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The shallower forecast has the heat Lipschitz profile (`tree_fcCut_flip_majorant`). -/
lemma tree_lip_fc (hd : 2 ≤ d) (hCM : CutMarkovIface d) (K : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {x a : V} {T : Cut V d}, SCCutsPre.IsCut G d x (some a) T →
      (∀ v, G.degree v ≤ d + 1) → G.Adj a x → SCCutsPre.IsBal d (some a) K T →
      TreeLip (SCCutsPre.muC G d) (treeLipW C ζ a T) (fcCut G d a T) := by
  obtain ⟨C, hC, H⟩ := tree_fcCut_flip_majorant hd hCM (K := K) hζ
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ x a T hT hdeg hadj hbal u τ hτ
  by_cases hua : u = a
  · subst hua
    have h : ∀ b, fcCut G d u T (Function.update τ u b) = fcCut G d u T τ := by
      intro b; unfold fcCut; rw [Function.update_idem]
    rw [h, h, sub_self, abs_zero]
    exact treeLipW_nonneg (by linarith) _ _ _
  · by_cases hub : u ∈ SCCutsPre.bdry d T
    · have hf : 0 < SCCutsPre.muC G d (Function.update τ u false) := by
        have := tree_muC_update_false_pos G hd u _ hτ
        rwa [Function.update_idem] at this
      have := H hT hdeg hadj hbal u hub τ hua hτ hf
      unfold treeLipW
      rw [if_neg hua]
      exact this
    · rw [tree_fcCut_update_eq_of_not_bdry G a u T hua hub τ, sub_self, abs_zero]
      exact treeLipW_nonneg (by linarith) _ _ _

/-- A real leaf of a geodesic forward cut never carries the predecessor's label. -/
lemma tree_P_lab_ne_pre {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    (hgeo : SCCutsPre.IsGeod d G x T) (hadj : G.Adj a x) {β : Wd d} (hβ : β ∈ T.P) :
    T.lab β ≠ a := by
  intro he
  have hdist := hgeo β (mem_union_right _ hβ)
  rw [he] at hdist
  have h1 : G.dist x a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
  rw [h1] at hdist
  rcases β with _ | ⟨i, β⟩
  · exact tree_mem_P_ne_nil hT hβ rfl
  · rcases β with _ | ⟨j, β⟩
    · have := (hT.no_back [] i (mem_union_right _ (by simpa using hβ))).2 rfl
      exact this (by rw [show [i] = ([] : Wd d) ++ [i] from rfl] at he; simpa using he.symm)
    · simp at hdist

lemma tree_subCut_nil_bdry (T : Cut V d) : SCCutsPre.bdry d (subCut T []) = SCCutsPre.bdry d T := by
  ext z
  simp only [SCCutsPre.bdry, mem_image]
  constructor
  · rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, by simpa using tree_mem_sub_P.1 hδ, by simp [subCut]⟩
  · rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, tree_mem_sub_P.2 (by simpa using hδ), by simp [subCut]⟩

lemma tree_valid_root {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T) :
    TreeValid a T [] (insert a (SCCutsPre.bdry d T)) := by
  refine ⟨by simp [treePar], by rw [tree_subCut_nil_bdry]; exact subset_insert _ _,
    fun z hz hzB => ?_⟩
  obtain ⟨δ, hδ, rfl⟩ := tree_mem_subLab.1 hz
  simp only [List.nil_append] at hδ ⊢
  rcases mem_insert.1 hzB with h | h
  · exact hT.pre_out a rfl δ hδ h
  · obtain ⟨β, hβ, hl⟩ := mem_image.1 h
    exact hT.bdry_out β hβ δ hδ hl


/-- **The predecessor term** (`levels.md:86`): with the predecessor occupied, couple down the
deeper tree; the error is the root occupation times the root Doob coefficient. -/
lemma tree_xi_bound (hd : 2 ≤ d) {a : V} {T₁ T₂ : Cut V d} (hadj : G.Adj a (T₂.lab []))
    (hcut1 : SCCutsPre.IsCut G d (T₂.lab []) (some a) T₁)
    (hcut2 : SCCutsPre.IsCut G d (T₂.lab []) (some a) T₂)
    (hgeo2 : SCCutsPre.IsGeod d G (T₂.lab []) T₂) (hsh : SCCutsPre.IsShortening d T₁ T₂)
    {L : V → ℝ} {pr : Wd d → ℝ} (hpr0 : ∀ c, 0 ≤ pr c) (hL0 : ∀ u, 0 ≤ L u)
    (hmsg : ∀ c ∈ T₂.S, ∀ B, TreeValid a T₂ c B → ∀ ρ, 0 < SCCutsPre.muC G d ρ →
      ρ (treePar a T₂ c) = false →
      SCCutsPre.condE (SCCutsPre.muC G d) B (SCCutsPre.occB (T₂.lab c)) ρ ≤ pr c)
    (hlip : TreeLip (SCCutsPre.muC G d) L (fcCut G d a T₁))
    (σ : V → Bool) (hσ : 0 < SCCutsPre.muC G d σ) :
    |SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂)) (fcCut G d a T₁) σ -
        fcCut G d a T₂ σ| ≤ pr [] * treeWt L pr T₂ [] := by
  have hμ := tree_muC_nonneg (G := G) hd
  set x := T₂.lab [] with hx
  set B₂ := insert a (SCCutsPre.bdry d T₂) with hB₂
  set f := fcCut G d a T₁ with hf
  set σ₀ := Function.update σ a false with hσ₀
  have hσ₀pos : 0 < SCCutsPre.muC G d σ₀ := tree_muC_update_false_pos G hd a σ hσ
  have hT2 : fcCut G d a T₂ σ = SCCutsPre.condE (SCCutsPre.muC G d) B₂ f σ₀ := by
    rw [tree_condE_fc₁_vacant hd hcut1 hcut2 hsh σ₀ (by simp [hσ₀])]
    simp only [fcCut, hσ₀, Function.update_idem]
  have hbound0 : 0 ≤ pr [] * treeWt L pr T₂ [] := mul_nonneg (hpr0 _) (treeWt_nonneg hL0 hpr0 _ _)
  by_cases ha : σ a = true
  swap
  · have ha' : σ a = false := by simpa using ha
    have hσσ : σ₀ = σ := by rw [hσ₀, ← ha']; exact Function.update_eq_self a σ
    rw [hT2, hσσ, sub_self, abs_zero]
    exact hbound0
  have hxa : x ≠ a := fun e => hadj.ne e.symm
  have hxσ : σ x = false :=
    tree_force_of_nbr hd (B := {a}) (mem_singleton_self a) ha hadj σ (fun _ _ => rfl) hσ.ne'
  have hxB : x ∉ B₂ := by
    intro h
    rcases mem_insert.1 h with h | h
    · exact hxa h
    · obtain ⟨β, hβ, hl⟩ := mem_image.1 h
      exact hcut2.bdry_out β hβ [] hcut2.root_mem hl
  have E1 : SCCutsPre.condE (SCCutsPre.muC G d) B₂ f σ =
      SCCutsPre.condE (SCCutsPre.muC G d) (insert x B₂) f σ :=
    (tree_condE_insert_fib_forced x B₂ σ hxσ
      (tree_force_of_nbr hd (mem_insert_self a _) ha hadj) f).symm
  have E3 := tree_condE_split hμ hxB f σ₀
  have hσ₀x : Function.update σ₀ x false = σ₀ := by
    have : σ₀ x = false := by rw [hσ₀, Function.update_of_ne hxa]; exact hxσ
    rw [← this]; exact Function.update_eq_self x σ₀
  rw [hσ₀x] at E3
  set A := (T₂.S.erase []).image T₂.lab with hAdef
  have hdisj : Disjoint A (insert x B₂) := by
    refine Finset.disjoint_left.2 fun z hz hzC => ?_
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hz
    obtain ⟨hγ0, hγS⟩ := mem_erase.1 hγ
    rcases mem_insert.1 hzC with h | h
    · exact hγ0 (hcut2.inj hγS hcut2.root_mem h)
    · rcases mem_insert.1 h with h | h
      · exact hcut2.pre_out a rfl γ hγS h
      · obtain ⟨β, hβ, hl⟩ := mem_image.1 h
        exact hcut2.bdry_out β hβ γ hγS hl
  have hlabne : ∀ β ∈ T₂.S ∪ T₂.P, T₂.lab β ∈ A ∨ (T₂.lab β ∈ insert x B₂ ∧ T₂.lab β ≠ a) := by
    intro β hβ
    rcases mem_union.1 hβ with hS | hP
    · by_cases h0 : β = []
      · subst h0; exact Or.inr ⟨mem_insert_self _ _, hxa⟩
      · exact Or.inl (mem_image.2 ⟨β, mem_erase.2 ⟨h0, hS⟩, rfl⟩)
    · exact Or.inr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨β, hP, rfl⟩)),
        tree_P_lab_ne_pre hcut2 hgeo2 hadj hP⟩
  have hA : ∀ v ∈ A, ∀ y, G.Adj v y → y ∈ A ∨ (y ∈ insert x B₂ ∧ y ≠ a) := by
    intro v hv y hy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hv
    obtain ⟨hγ0, hγS⟩ := mem_erase.1 hγ
    rcases hcut2.complete γ hγS y hy with ⟨hne, rfl⟩ | ⟨h0, _⟩ | ⟨i, hi, rfl⟩
    · exact hlabne _ (mem_union_left _ (hcut2.par_mem γ (mem_union_left _ hγS) hne))
    · exact absurd h0 hγ0
    · exact hlabne _ hi
  have hg : ∀ τ τ', (∀ z ∈ A, τ z = τ' z) → (∀ z ∈ insert x B₂, z ≠ a → τ z = τ' z) →
      f τ = f τ' := by
    intro τ τ' hA' hC'
    refine tree_fcCut_congr G a T₁ fun z hz => ?_
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hz
    rw [hsh.2.2 β (mem_union_right _ hβ)]
    rcases hlabne β (hsh.2.1 hβ) with h | ⟨h1, h2⟩
    · exact hA' _ h
    · exact hC' _ h1 h2
  have SW := tree_condE_markov_swap hdisj hA f hg σ σ₀
    (fun z _ hza => by rw [hσ₀, Function.update_of_ne hza])
    (tree_fib_pos hμ _ hσ) (tree_fib_pos hμ _ hσ₀pos)
  rw [hT2, E1, E3, SW]
  set P := SCCutsPre.condE (SCCutsPre.muC G d) B₂ (SCCutsPre.occB x) σ₀
  set Δ := treeCoef (SCCutsPre.muC G d) f B₂ x σ₀
  have hval := tree_valid_root (G := G) hcut2
  have hpar : σ₀ (treePar a T₂ []) = false := by simp [treePar, hσ₀]
  have : |P * Δ| ≤ pr [] * treeWt L pr T₂ [] := by
    by_cases hkv : TreeKidsVac T₂ [] σ₀
    · have hP0 := (tree_condE_occB_mem_Icc hμ B₂ x σ₀).1
      have hP1 := hmsg [] hcut2.root_mem B₂ hval σ₀ hσ₀pos hpar
      have hD := tree_coupling hd hcut2 hpr0 hL0 hmsg [] hcut2.root_mem B₂ hval σ₀ hσ₀pos hpar
        hkv f hlip
      rw [abs_mul, abs_of_nonneg hP0]
      exact mul_le_mul hP1 hD (abs_nonneg _) (hpr0 _)
    · unfold TreeKidsVac at hkv
      push Not at hkv
      obtain ⟨j, hjP, hjocc⟩ := hkv
      have hjB : T₂.lab ([] ++ [j]) ∈ B₂ := mem_insert_of_mem (mem_image.2 ⟨_, hjP, rfl⟩)
      have hjadj : G.Adj (T₂.lab ([] ++ [j])) x := (tree_kid_adj hcut2 (mem_union_right _ hjP)).symm
      have hjocc' : σ₀ (T₂.lab ([] ++ [j])) = true := by simpa using hjocc
      rw [show P = 0 from tree_condE_occB_forced _ B₂ σ₀ (tree_force_of_nbr hd hjB hjocc' hjadj),
        zero_mul, abs_zero]
      exact hbound0
  calc |SCCutsPre.condE (SCCutsPre.muC G d) (insert x B₂) f σ₀ -
        (SCCutsPre.condE (SCCutsPre.muC G d) (insert x B₂) f σ₀ + P * Δ)| = |P * Δ| := by
        rw [show ∀ u v : ℝ, u - (u + v) = -v from fun u v => by ring, abs_neg]
    _ ≤ _ := this

/-- **The collected coefficients are bounded by the coupling majorants** along a parent-first
exposure. -/
lemma tree_treeCz_le (hd : 2 ≤ d) {a : V} {T : Cut V d} (f : (V → Bool) → ℝ)
    (cK : Wd d → V → (V → Bool) → ℝ) (W : Wd d → ℝ) (hW0 : ∀ γ, 0 ≤ W γ) (z : V)
    (σ : V → Bool)
    (hcoef : ∀ γ ∈ T.S, ∀ B, TreeValid a T γ B → σ (treePar a T γ) = false →
      TreeKidsVac T γ σ → |treeCoef (SCCutsPre.muC G d) f B (T.lab γ) σ| ≤ W γ)
    (hzero : ∀ γ ∈ T.S, ¬ TreeKidsVac T γ σ → cK γ z σ = 0) :
    ∀ (L : List (Wd d)) (B : Finset V), (∀ γ ∈ L, γ ∈ T.S) → TreePF a T B L →
      |treeCz (SCCutsPre.muC G d) f a T cK B L z σ| ≤
        (L.map (fun γ => if z ∈ treeSubLab T γ then W γ * |cK γ z σ| else 0)).sum := by
  intro L
  induction L with
  | nil => intro B _ _; simp [treeCz]
  | cons γ L ih =>
    intro B hLS hPF
    obtain ⟨⟨hpar, hbd, hsub⟩, hPF'⟩ := hPF
    have hγ : γ ∈ T.S := hLS γ (by simp)
    simp only [treeCz, List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _ (fun γ' h => hLS γ' (by simp [h])) hPF'))
    by_cases hz : z ∈ treeSubLab T γ
    · rw [if_pos hz, if_pos hz, abs_neg, abs_mul, abs_mul]
      cases hp : σ (treePar a T γ)
      · simp only [Bool.false_eq_true, if_false, abs_one, one_mul]
        by_cases hkv : TreeKidsVac T γ σ
        · exact mul_le_mul_of_nonneg_right (hcoef γ hγ B ⟨hpar, hbd, hsub⟩ hp hkv)
            (abs_nonneg _)
        · rw [hzero γ hγ hkv]; simp
      · simp only [if_true, abs_zero, zero_mul, mul_zero]
        exact mul_nonneg (hW0 _) (abs_nonneg _)
    · rw [if_neg hz, if_neg hz, abs_zero]

lemma tree_sum_treeOrd {β : Type*} [AddCommMonoid β] (T : Cut V d) (F : Wd d → β) :
    ((treeOrd T).map F).sum = ∑ γ ∈ T.S, F γ := by
  unfold treeOrd
  rw [((List.mergeSort_perm _ _).map F).sum_eq, Finset.sum_map_toList]

end Assemble

/-! ### Tree paths through the last common ancestor (`levels.md:93`) -/

section Lca

/-- Length of the longest common prefix. -/
def treeLcp {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: l, b :: m => if a = b then treeLcp l m + 1 else 0
  | _, _ => 0

variable {α : Type*} [DecidableEq α]

lemma treeLcp_take : ∀ (l m : List α), l.take (treeLcp l m) = m.take (treeLcp l m)
  | [], m => by simp [treeLcp]
  | a :: l, [] => by simp [treeLcp]
  | a :: l, b :: m => by
    unfold treeLcp
    split_ifs with h
    · subst h; simp [List.take_succ_cons, treeLcp_take l m]
    · simp

lemma treeLcp_le_left : ∀ (l m : List α), treeLcp l m ≤ l.length
  | [], m => by simp [treeLcp]
  | a :: l, [] => by simp [treeLcp]
  | a :: l, b :: m => by
    unfold treeLcp
    split_ifs
    · simp only [List.length_cons]; have := treeLcp_le_left l m; omega
    · exact Nat.zero_le _

lemma treeLcp_le_right : ∀ (l m : List α), treeLcp l m ≤ m.length
  | [], m => by simp [treeLcp]
  | a :: l, [] => by simp [treeLcp]
  | a :: l, b :: m => by
    unfold treeLcp
    split_ifs
    · simp only [List.length_cons]; have := treeLcp_le_right l m; omega
    · exact Nat.zero_le _

lemma treeLcp_max : ∀ (l m : List α), treeLcp l m < l.length → treeLcp l m < m.length →
    l.take (treeLcp l m + 1) ≠ m.take (treeLcp l m + 1)
  | [], _ => by simp [treeLcp]
  | _ :: _, [] => by simp [treeLcp]
  | a :: l, b :: m => by
    unfold treeLcp
    split_ifs with h
    · subst h
      intro h1 h2
      simp only [List.length_cons] at h1 h2
      have := treeLcp_max l m (by omega) (by omega)
      simpa [List.take_succ_cons] using this
    · intro _ _; simp [h]

lemma treeLcp_prefix : ∀ {γ l m : List α}, γ <+: l → γ <+: m → γ.length ≤ treeLcp l m
  | [], _, _ => fun _ _ => Nat.zero_le _
  | c :: γ, [], _ => fun h _ => absurd h (by simp)
  | c :: γ, _ :: _, [] => fun _ h => absurd h (by simp)
  | c :: γ, a :: l, b :: m => fun h1 h2 => by
    rw [List.cons_prefix_cons] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    unfold treeLcp
    rw [if_pos rfl]
    simp only [List.length_cons]
    have := treeLcp_prefix h1 h2
    omega

end Lca

section LcaPath

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma tree_mem_route_drop {T : Cut V d} {b : Wd d} {k : ℕ} {y : V} :
    y ∈ (SCCutsPre.route d T b).drop k ↔ ∃ ℓ, k ≤ ℓ ∧ ℓ ≤ b.length ∧ y = T.lab (b.take ℓ) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.length_drop, SCCutsPre.N.cut_raw_geom_aux.length_route] at hi
    refine ⟨k + i, by omega, by omega, ?_⟩
    rw [List.getElem_drop, SCCutsPre.N.cut_raw_geom_aux.route_getElem]
  · rintro ⟨ℓ, h1, h2, rfl⟩
    refine ⟨ℓ - k, by rw [List.length_drop, SCCutsPre.N.cut_raw_geom_aux.length_route]; omega, ?_⟩
    rw [List.getElem_drop, SCCutsPre.N.cut_raw_geom_aux.route_getElem]
    congr 2; omega

lemma tree_take_kid_adj {x : V} {pre : Option V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {ζ : Wd d} (hζ : ζ ∈ T.S) {k : ℕ} (hk : k < ζ.length) :
    G.Adj (T.lab (ζ.take k)) (T.lab (ζ.take (k + 1))) := by
  have hmem : ζ.take (k + 1) ∈ T.S :=
    SCCutsPre.prefix_mem_S hT ζ hζ _ (List.take_prefix _ _)
  rw [List.take_succ_eq_append_getElem hk] at hmem ⊢
  exact tree_kid_adj hT (mem_union_left _ hmem)

/-- **The tree path through the last common ancestor** is a simple path of `G`. -/
lemma tree_lca_path {x : V} {pre : Option V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T)
    {b ζ : Wd d} (hb : b ∈ T.S) (hζ : ζ ∈ T.S) :
    ∃ l ∈ Walks.pl G (T.lab b) (T.lab ζ),
      l.length = b.length + ζ.length - 2 * treeLcp b ζ + 1 := by
  set k := treeLcp b ζ with hk
  have hkb := treeLcp_le_left b ζ
  have hkζ := treeLcp_le_right b ζ
  have htk := treeLcp_take b ζ
  set Rb := SCCutsPre.route d T b with hRb
  set Rz := SCCutsPre.route d T ζ with hRz
  have hRbm := SCCutsPre.route_mem_pfrom hT b (mem_union_left _ hb)
  have hRzm := SCCutsPre.route_mem_pfrom hT ζ (mem_union_left _ hζ)
  rw [Walks.mem_pfrom] at hRbm hRzm
  have hlb : Rb.length = b.length + 1 := SCCutsPre.N.cut_raw_geom_aux.length_route T b
  have hlz : Rz.length = ζ.length + 1 := SCCutsPre.N.cut_raw_geom_aux.length_route T ζ
  have hpre : ∀ ℓ, b.take ℓ ∈ T.S := fun ℓ =>
    SCCutsPre.prefix_mem_S hT b hb _ (List.take_prefix _ _)
  have hpreζ : ∀ ℓ, ζ.take ℓ ∈ T.S := fun ℓ =>
    SCCutsPre.prefix_mem_S hT ζ hζ _ (List.take_prefix _ _)
  refine ⟨(Rb.drop k).reverse ++ Rz.drop (k + 1), ?_, ?_⟩
  swap
  · simp only [List.length_append, List.length_reverse, List.length_drop, hlb, hlz]
    omega
  have hne1 : Rb.drop k ≠ [] := by
    intro h; have := congrArg List.length h; simp [List.length_drop, hlb] at this; omega
  have hhead1 : (Rb.drop k).head? = some (T.lab (b.take k)) := by
    rw [List.head?_drop, List.getElem?_eq_getElem (by omega),
      SCCutsPre.N.cut_raw_geom_aux.route_getElem]
  have hlast1 : (Rb.drop k).getLast? = some (T.lab b) := by
    rw [List.getLast?_drop, if_neg (by omega), SCCutsPre.N.cut_raw_geom_aux.route_getLast?]
  rw [Walks.mem_pl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by simpa using hne1), List.head?_reverse, hlast1]
  · by_cases hkn : k < ζ.length
    · have hne2 : Rz.drop (k + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop, hlz] at this; omega
      rw [List.getLast?_append_of_ne_nil _ hne2, List.getLast?_drop, if_neg (by omega),
        SCCutsPre.N.cut_raw_geom_aux.route_getLast?]
    · have hkz : k = ζ.length := by omega
      have he : Rz.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [he, List.append_nil, List.getLast?_reverse, hhead1, htk,
        show treeLcp b ζ = ζ.length from hkz, List.take_length]
  · rw [List.nodup_append]
    refine ⟨List.nodup_reverse.2 (hRbm.2.1.sublist (List.drop_sublist _ _)),
      hRzm.2.1.sublist (List.drop_sublist _ _), ?_⟩
    intro u hu v hv huv
    rw [List.mem_reverse, tree_mem_route_drop] at hu
    rw [tree_mem_route_drop] at hv
    obtain ⟨ℓ, h1, h2, rfl⟩ := hu
    obtain ⟨ℓ', h1', h2', rfl⟩ := hv
    have he := hT.inj (hpre ℓ) (hpreζ ℓ') huv
    have hl : ℓ = ℓ' := by
      have := congrArg List.length he
      simp only [List.length_take] at this
      omega
    subst hl
    have := congrArg (List.take (k + 1)) he
    simp only [List.take_take] at this
    rw [min_eq_left (show k + 1 ≤ ℓ by omega)] at this
    exact treeLcp_max b ζ (by omega) (by omega) this
  · refine List.IsChain.append ?_ (hRzm.2.2.drop _) ?_
    · rw [List.isChain_reverse]
      exact (hRbm.2.2.drop k).imp fun _ _ h => h.symm
    · intro u hu v hv
      rw [List.getLast?_reverse, hhead1, Option.mem_some_iff] at hu
      rw [List.head?_drop, Option.mem_def] at hv
      subst hu
      have hk1 : k + 1 < Rz.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hv
        exact absurd hv (by simp)
      rw [List.getElem?_eq_getElem hk1, SCCutsPre.N.cut_raw_geom_aux.route_getElem,
        Option.some.injEq] at hv
      subst hv
      rw [htk]
      exact tree_take_kid_adj hT hζ (by omega)

/-- `nbMat ≥ d/(d+1) d^{-j}` along the tree path (`SCTransport.greenLen_le_nbMat`). -/
lemma tree_nbMat_lca (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {x : V} {pre : Option V}
    {T : Cut V d} (hT : SCCutsPre.IsCut G d x pre T) {b ζ : Wd d} (hb : b ∈ T.S) (hζ : ζ ∈ T.S) :
    (d : ℝ) / (d + 1) * ((d : ℝ)⁻¹) ^ (b.length + ζ.length - 2 * treeLcp b ζ) ≤
      SCTransport.nbMat G d (b.length + ζ.length - 2 * treeLcp b ζ) (T.lab b) (T.lab ζ) := by
  set j := b.length + ζ.length - 2 * treeLcp b ζ with hj
  obtain ⟨l, hl, hlen⟩ := tree_lca_path hT hb hζ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hgl : ((d : ℝ)⁻¹) ^ j ≤ Walks.greenLen G d j (T.lab b) (T.lab ζ) := by
    have e : Walks.greenLen G d j (T.lab b) (T.lab ζ) =
        ∑ l ∈ Walks.pl G (T.lab b) (T.lab ζ),
          (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) (l.length - 1) := by
      unfold Walks.greenLen
      rw [Finset.sum_filter]
      exact Walks.sum_path_eq_sum_live G (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) _ _
    rw [e]
    have hle := Finset.single_le_sum (s := Walks.pl G (T.lab b) (T.lab ζ))
      (f := fun l : List V => (fun n => if n = j then ((d : ℝ)⁻¹) ^ n else 0) (l.length - 1))
      (fun l _ => by dsimp only; split_ifs <;> positivity) hl
    have hj' : l.length - 1 = j := by omega
    simpa [hj'] using hle
  have hGN := SCTransport.greenLen_le_nbMat hd G hdeg j (T.lab b) (T.lab ζ)
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  calc (d : ℝ) / (d + 1) * ((d : ℝ)⁻¹) ^ j ≤ (d : ℝ) / (d + 1) * Walks.greenLen G d j (T.lab b) (T.lab ζ) :=
        mul_le_mul_of_nonneg_left hgl (by positivity)
    _ ≤ (d : ℝ) / (d + 1) * (((d : ℝ) + 1) / d * SCTransport.nbMat G d j (T.lab b) (T.lab ζ)) :=
        mul_le_mul_of_nonneg_left hGN (by positivity)
    _ = SCTransport.nbMat G d j (T.lab b) (T.lab ζ) := by field_simp

end LcaPath

section Repr

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma tree_kidP_ne_par {x a : V} {T : Cut V d} (hT : SCCutsPre.IsCut G d x (some a) T)
    {γ : Wd d} (hγ : γ ∈ T.S) {i : Fin (d + 1)} (hP : γ ++ [i] ∈ T.P) :
    T.lab (γ ++ [i]) ≠ treePar a T γ := by
  unfold treePar
  split_ifs with h0
  · subst h0
    intro he
    exact (hT.no_back [] i (mem_union_right _ hP)).2 rfl (by rw [← he]; rfl)
  · exact hT.bdry_out _ hP _ (hT.par_mem γ (mem_union_left _ hγ) h0)

/-- `tree_cut_repr` (`SCLevelsN_tree.lean:2263`) with the subtree coefficients switched off when a
frontier child is occupied (then the subtree residual vanishes identically). -/
theorem tree_cut_repr' {d : ℕ} (hd : 2 ≤ d) (hK3 : K3Iface d) (K : ℕ) {α : ℝ} (hα : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (T₁ T₂ : Cut V d),
      G.Adj a (T₂.lab []) → SCCutsPre.IsCut G d (T₂.lab []) (some a) T₁ →
      SCCutsPre.IsCut G d (T₂.lab []) (some a) T₂ → SCCutsPre.IsGeod d G (T₂.lab []) T₂ →
      SCCutsPre.IsShortening d T₁ T₂ → SCCutsPre.IsBal d (some a) K T₂ →
      ∃ cK : Wd d → V → (V → Bool) → ℝ,
        (∀ γ z σ, cK γ z (SCProb.flipAt σ z) = cK γ z σ) ∧
        (∀ γ ∈ T₂.S, ∀ z σ, 0 < SCCutsPre.muC G d σ →
          |cK γ z σ| ≤ C * ∑ δ ∈ (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z),
            (d : ℝ) ^ (-(α * (δ.length : ℝ)))) ∧
        (∀ γ z σ, ¬ TreeKidsVac T₂ γ σ → cK γ z σ = 0) ∧
        (∀ z σ, treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
            (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z (SCProb.flipAt σ z) =
          treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
            (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z σ) ∧
        (∀ σ, 0 < SCCutsPre.muC G d σ →
          nestS G d a T₁ T₂ σ =
            ∑ z, treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
                (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z σ *
                SCProb.hbRes (SCCutsPre.muC G d) z σ +
              (SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂))
                (fcCut G d a T₁) σ - fcCut G d a T₂ σ)) ∧
        (∀ σ, σ a = false →
          SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂))
            (fcCut G d a T₁) σ - fcCut G d a T₂ σ = 0) := by
  obtain ⟨C, hC0, H⟩ := hK3 K α hα
  refine ⟨C, hC0, ?_⟩
  intro V _ _ G _ hdeg a T₁ T₂ hadj hcut1 hcut2 hgeo2 hsh hbal2
  have hloc : ∀ γ ∈ T₂.S, ∃ Cz : V → (V → Bool) → ℝ,
      (∀ σ, 0 < SCCutsPre.muC G d σ → σ (treePar a T₂ γ) = false →
        fcCut G d (treePar a T₂ γ) (subCut T₂ γ) σ - SCCutsPre.occB (T₂.lab γ) σ =
          ∑ z, Cz z σ * SCProb.hbRes (SCCutsPre.muC G d) z σ) ∧
      (∀ z σ, Cz z (SCProb.flipAt σ z) = Cz z σ) ∧
      (∀ z σ, 0 < SCCutsPre.muC G d σ →
        |Cz z σ| ≤ C * ∑ δ ∈ (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z),
          (d : ℝ) ^ (-(α * (δ.length : ℝ)))) := by
    intro γ hγ
    have hsub := tree_isCut_sub hcut2 hγ
    rw [treeSubPre_eq_par] at hsub
    have hbal := tree_isBal_sub hbal2 γ
    rw [treeSubPre_eq_par] at hbal
    have hpadj := tree_subPre_adj hcut2 hadj hγ (treeSubPre_eq_par a T₂ γ)
    obtain ⟨Cz, h1, h2, h3⟩ := H V G hdeg (treePar a T₂ γ) (T₂.lab γ) (subCut T₂ γ) hpadj hsub
      (tree_isGeod_sub hcut2 hgeo2 hγ) hbal
    exact ⟨Cz, h1, h2, h3⟩
  classical
  choose! cK0 hcK1 hcK2 hcK3 using hloc
  let cK : Wd d → V → (V → Bool) → ℝ := fun γ z σ =>
    if γ ∈ T₂.S ∧ z ∈ treeSubLab T₂ γ ∧ TreeKidsVac T₂ γ σ then cK0 γ z σ else 0
  have hsum0 : ∀ γ ∈ T₂.S, ∀ σ, 0 < SCCutsPre.muC G d σ →
      ∀ z ∉ treeSubLab T₂ γ, cK0 γ z σ = 0 := by
    intro γ hγS σ hσ z hz
    have hb := hcK3 γ hγS z σ hσ
    have hf : (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z) = ∅ :=
      filter_eq_empty_iff.2 fun δ hδ he => hz (mem_image.2 ⟨δ, hδ, he⟩)
    rw [hf, sum_empty, mul_zero] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  have hflip : ∀ γ z σ, cK γ z (SCProb.flipAt σ z) = cK γ z σ := by
    intro γ z σ
    by_cases h : γ ∈ T₂.S ∧ z ∈ treeSubLab T₂ γ
    · have hkv : TreeKidsVac T₂ γ (SCProb.flipAt σ z) ↔ TreeKidsVac T₂ γ σ := by
        have hne : ∀ i : Fin (d + 1), γ ++ [i] ∈ T₂.P → T₂.lab (γ ++ [i]) ≠ z := by
          intro i hP he
          obtain ⟨δ, hδ, hl⟩ := tree_mem_subLab.1 h.2
          exact hcut2.bdry_out _ hP _ hδ (he.trans hl.symm)
        unfold TreeKidsVac
        refine forall_congr' fun i => imp_congr_right fun hP => ?_
        simp [SCProb.flipAt, Function.update_of_ne (hne i hP)]
      simp only [cK, h.1, h.2, true_and, hkv, hcK2 γ h.1 z σ]
    · simp only [cK]
      rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  have hbound : ∀ γ ∈ T₂.S, ∀ z σ, 0 < SCCutsPre.muC G d σ →
      |cK γ z σ| ≤ C * ∑ δ ∈ (subCut T₂ γ).S.filter (fun δ => (subCut T₂ γ).lab δ = z),
        (d : ℝ) ^ (-(α * (δ.length : ℝ))) := by
    intro γ hγ z σ hσ
    simp only [cK]
    split_ifs
    · exact hcK3 γ hγ z σ hσ
    · rw [abs_zero]
      exact mul_nonneg hC0 (sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hvacz : ∀ γ z σ, ¬ TreeKidsVac T₂ γ σ → cK γ z σ = 0 := by
    intro γ z σ h
    simp only [cK]
    rw [if_neg (fun h' => h h'.2.2)]
  have hPF := treePF_treeOrd (a := a) hcut2
  refine ⟨cK, hflip, hbound, hvacz, treeCz_flip _ _ a T₂ cK hflip _ _ hPF, ?_, ?_⟩
  · intro σ hσ
    rw [tree_nestS_doob hd hcut2 hsh (treeOrd T₂) (treeOrd_nodup T₂)
      (fun γ h => (mem_treeOrd T₂ γ).1 h) (fun γ h => (mem_treeOrd T₂ γ).2 h) σ hσ]
    congr 1
    refine treeDoob_eq_cz hd hcut2 hadj _ cK σ hσ _ _ (fun γ h => (mem_treeOrd T₂ γ).1 h) hPF
      ?_ ?_
    · intro γ hγ hp
      have hγS := (mem_treeOrd T₂ γ).1 hγ
      by_cases hkv : TreeKidsVac T₂ γ σ
      · rw [hcK1 γ hγS σ hσ hp]
        refine sum_congr rfl fun z _ => ?_
        simp only [cK]
        by_cases hz : z ∈ treeSubLab T₂ γ
        · rw [if_pos ⟨hγS, hz, hkv⟩]
        · rw [if_neg (fun h => hz h.2.1), hsum0 γ hγS σ hσ z hz]
      · unfold TreeKidsVac at hkv
        push Not at hkv
        obtain ⟨i, hP, hocc⟩ := hkv
        have hocc' : σ (T₂.lab (γ ++ [i])) = true := by simpa using hocc
        have hyadj : G.Adj (T₂.lab (γ ++ [i])) (T₂.lab γ) :=
          (tree_kid_adj hcut2 (mem_union_right _ hP)).symm
        have hyp : T₂.lab (γ ++ [i]) ≠ treePar a T₂ γ := tree_kidP_ne_par hcut2 hγS hP
        have hfc : fcCut G d (treePar a T₂ γ) (subCut T₂ γ) σ = 0 := by
          unfold fcCut
          have hroot : (subCut T₂ γ).lab [] = T₂.lab γ := by simp [subCut]
          rw [hroot]
          refine tree_condE_occB_forced _ _ _ (tree_force_of_nbr hd
            (mem_insert_of_mem (tree_kidP_bdry T₂ hP)) ?_ hyadj)
          rw [Function.update_of_ne hyp]; exact hocc'
        have hoc : SCCutsPre.occB (T₂.lab γ) σ = 0 := by
          have := tree_force_of_nbr hd (B := {T₂.lab (γ ++ [i])}) (mem_singleton_self _) hocc'
            hyadj σ (fun _ _ => rfl) hσ.ne'
          simp [SCCutsPre.occB, this]
        rw [hfc, hoc, sub_zero]
        symm
        refine sum_eq_zero fun z _ => ?_
        rw [hvacz γ z σ (fun h => by
          have := h i hP; rw [this] at hocc'; exact Bool.false_ne_true hocc'), zero_mul]
    · intro γ hγ z hz
      simp only [cK]
      rw [if_neg (fun h => hz h.2.1)]
  · intro σ ha
    rw [tree_condE_fc₁_vacant hd hcut1 hcut2 hsh σ ha, sub_self]

end Repr

/-! ### The `(N8)` assembly (`levels.md:93–94`) -/

section N8

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

lemma tree_inv_pow_eq_rpow (hd : 2 ≤ d) (n : ℕ) : ((d : ℝ)⁻¹) ^ n = (d : ℝ) ^ (-(n : ℝ)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  rw [Real.rpow_neg hd0, Real.rpow_natCast, inv_pow]

/-- The exponent bookkeeping of `(N8)`: the coupling loss and the (K3) loss are paid by
`d^{3ηMr}` (`levels.md:93` "taking `τ` and the loss in (K3) small relative to `ε`"). -/
lemma tree_exp_term (hd : 2 ≤ d) {η M r : ℝ} (hη : 0 ≤ η) {g k bl zl : ℕ} (hgk : g ≤ k)
    (hkb : k ≤ bl) (hkz : k ≤ zl) (hb : (bl : ℝ) ≤ M * r) (hz : (zl : ℝ) ≤ M * r) :
    (d : ℝ) ^ (-(1 - η) * (bl : ℝ)) * ((d : ℝ)⁻¹) ^ (bl - g) *
        (d : ℝ) ^ (η * ((bl - g : ℕ) : ℝ)) * (d : ℝ) ^ (-((1 - η) * ((zl - g : ℕ) : ℝ))) ≤
      (d : ℝ) ^ (3 * η * M * r) * ((d : ℝ)⁻¹) ^ bl * ((d : ℝ)⁻¹) ^ (bl + zl - 2 * k) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rw [tree_inv_pow_eq_rpow hd, tree_inv_pow_eq_rpow hd, tree_inv_pow_eq_rpow hd,
    ← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0,
    ← Real.rpow_add hd0]
  refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
  have e1 : ((bl - g : ℕ) : ℝ) = bl - g := by rw [Nat.cast_sub (by omega)]
  have e2 : ((zl - g : ℕ) : ℝ) = zl - g := by rw [Nat.cast_sub (by omega)]
  have e3 : ((bl + zl - 2 * k : ℕ) : ℝ) = bl + zl - 2 * k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e1, e2, e3]
  have hgk' : (g : ℝ) ≤ k := by exact_mod_cast hgk
  have h1 := mul_le_mul_of_nonneg_left hb hη
  have h2 := mul_le_mul_of_nonneg_left hz hη
  have h3 : 0 ≤ η * (g : ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
  nlinarith

/-- On the deeper interior the Lipschitz profile sits on the shallower leaves only. -/
lemma tree_lipW_S {C ζ : ℝ} {x a : V} {T₁ T₂ : Cut V d} (hcut2 : SCCutsPre.IsCut G d x (some a) T₂)
    (hsh : SCCutsPre.IsShortening d T₁ T₂) {b : Wd d} (hb : b ∈ T₂.S) :
    treeLipW C ζ a T₁ (T₂.lab b) =
      if b ∈ T₁.P then C * (d : ℝ) ^ (-(1 - ζ) * (b.length : ℝ)) else 0 := by
  unfold treeLipW
  rw [if_neg (hcut2.pre_out a rfl b hb)]
  have hset : T₁.P.filter (fun γ => T₁.lab γ = T₂.lab b) = if b ∈ T₁.P then {b} else ∅ := by
    ext β
    simp only [mem_filter]
    constructor
    · rintro ⟨hβ, hl⟩
      rw [hsh.2.2 β (mem_union_right _ hβ)] at hl
      rcases mem_union.1 (hsh.2.1 hβ) with hS | hP
      · have := hcut2.inj hS hb hl
        subst this
        simp [hβ]
      · exact absurd hl (hcut2.bdry_out β hP b hb)
    · intro h
      split_ifs at h with hbP
      · rw [mem_singleton] at h
        subst h
        exact ⟨hbP, hsh.2.2 β (mem_union_right _ hbP)⟩
      · simp at h
  rw [hset]
  split_ifs <;> simp

lemma tree_qW_ge {x a : V} {T₁ T₂ : Cut V d} (hcut2 : SCCutsPre.IsCut G d x (some a) T₂)
    (hsh : SCCutsPre.IsShortening d T₁ T₂) {b : Wd d} (hb : b ∈ T₂.S) (hbP : b ∈ T₁.P) :
    ((d : ℝ)⁻¹) ^ b.length ≤ qW d a T₁ T₂ (T₂.lab b) := by
  unfold qW
  rw [if_neg (hcut2.pre_out a rfl b hb)]
  have hmem : b ∈ T₁.P.filter (fun γ => T₁.lab γ = T₂.lab b) :=
    mem_filter.2 ⟨hbP, hsh.2.2 b (mem_union_right _ hbP)⟩
  have h1 := Finset.single_le_sum (f := fun γ : Wd d => ((d : ℝ)⁻¹) ^ γ.length)
    (fun _ _ => by positivity) hmem
  have h2 : 0 ≤ ∑ γ ∈ T₂.P.filter (fun γ => T₂.lab γ = T₂.lab b), ((d : ℝ)⁻¹) ^ γ.length :=
    sum_nonneg fun _ _ => by positivity
  linarith

lemma tree_card_prefixes (S : Finset (Wd d)) (ζ : Wd d) :
    ((S.filter (fun γ => γ <+: ζ)).card : ℝ) ≤ ζ.length + 1 := by
  have hsub : S.filter (fun γ => γ <+: ζ) ⊆ (range (ζ.length + 1)).image (fun n => ζ.take n) := by
    intro γ hγ
    have hp := (mem_filter.1 hγ).2
    refine mem_image.2 ⟨γ.length, mem_range.2 (by have := hp.length_le; omega), ?_⟩
    exact (List.prefix_iff_eq_take.1 hp).symm
  have := (card_le_card hsub).trans card_image_le
  rw [card_range] at this
  exact_mod_cast this

/-- **(N8) for the coefficients** (`levels.md:93–94`). -/
lemma tree_cz_N8 (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a : V} {T₁ T₂ : Cut V d}
    (hcut2 : SCCutsPre.IsCut G d (T₂.lab []) (some a) T₂) (hsh : SCCutsPre.IsShortening d T₁ T₂)
    {r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hlen2 : ∀ γ ∈ T₂.S, (γ.length : ℝ) ≤ M * r)
    {C2 : ℕ} (hC2 : 2 * M ≤ C2)
    {A CL CK CE η : ℝ} (hA : 0 ≤ A) (hCL : 0 ≤ CL) (hCK : 0 ≤ CK) (hCE : 0 ≤ CE) (hη : 0 ≤ η)
    (hE : ∀ h : ℕ, Real.exp (2 * (d * A) * Real.sqrt h) ≤ CE * (d : ℝ) ^ (η * h))
    (f : (V → Bool) → ℝ) (cK : Wd d → V → (V → Bool) → ℝ) (z : V) (σ : V → Bool)
    (hcK : ∀ γ ∈ T₂.S, |cK γ z σ| ≤ CK * ∑ δ ∈ (subCut T₂ γ).S.filter
      (fun δ => (subCut T₂ γ).lab δ = z), (d : ℝ) ^ (-((1 - η) * (δ.length : ℝ))))
    (hzero : ∀ γ ∈ T₂.S, ¬ TreeKidsVac T₂ γ σ → cK γ z σ = 0)
    (hcoef : ∀ γ ∈ T₂.S, ∀ B, TreeValid a T₂ γ B → σ (treePar a T₂ γ) = false →
      TreeKidsVac T₂ γ σ → |treeCoef (SCCutsPre.muC G d) f B (T₂.lab γ) σ| ≤
        treeWt (treeLipW CL η a T₁) (treePr A T₂) T₂ γ) :
    |treeCz (SCCutsPre.muC G d) f a T₂ cK (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z σ| ≤
      (M * r + 1) * (CK * CL * CE * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * η * M * r)) *
        lW G d a T₁ T₂ (C2 * r) z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set L := treeLipW CL η a T₁ with hLdef
  set pr := treePr A T₂ with hprdef
  set W := treeWt L pr T₂ with hWdef
  have hL0 : ∀ u, 0 ≤ L u := treeLipW_nonneg hCL a T₁
  have hpr0 : ∀ c, 0 ≤ pr c := treePr_nonneg hA T₂
  have hW0 : ∀ γ, 0 ≤ W γ := treeWt_nonneg hL0 hpr0 T₂
  set Kc := CK * CL * CE * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * η * M * r) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hlW0 : 0 ≤ lW G d a T₁ T₂ (C2 * r) z := lW_nonneg G d a T₁ T₂ _ z
  have h1 := tree_treeCz_le hd f cK W hW0 z σ hcoef hzero (treeOrd T₂)
    (insert a (SCCutsPre.bdry d T₂)) (fun γ h => (mem_treeOrd T₂ γ).1 h) (treePF_treeOrd hcut2)
  rw [tree_sum_treeOrd] at h1
  refine h1.trans ?_
  by_cases hzS : ∃ ζ ∈ T₂.S, T₂.lab ζ = z
  swap
  · have : ∀ γ ∈ T₂.S, (if z ∈ treeSubLab T₂ γ then W γ * |cK γ z σ| else 0) = 0 := by
      intro γ _
      rw [if_neg]
      intro hz
      obtain ⟨δ, hδ, hl⟩ := tree_mem_subLab.1 hz
      exact hzS ⟨γ ++ δ, hδ, hl⟩
    rw [sum_congr rfl this, sum_const_zero]
    have : 0 ≤ (M * r + 1) := by positivity
    positivity
  obtain ⟨ζ, hζ, rfl⟩ := hzS
  set s := T₂.S.filter (fun b => b ∈ T₁.P) with hs
  set Φ : Wd d → ℝ := fun b => qW d a T₁ T₂ (T₂.lab b) *
    |SCTransport.nbMat G d (b.length + ζ.length - 2 * treeLcp b ζ) (T₂.lab b) (T₂.lab ζ)| with hΦ
  have hΦ0 : ∀ b, 0 ≤ Φ b := fun b => mul_nonneg (qW_nonneg d a T₁ T₂ _) (abs_nonneg _)
  -- each word above `ζ` contributes at most `Kc Σ_b Φ b`
  have hterm : ∀ γ ∈ T₂.S, (if T₂.lab ζ ∈ treeSubLab T₂ γ then W γ * |cK γ (T₂.lab ζ) σ| else 0) ≤
      if γ <+: ζ then Kc * ∑ b ∈ s, Φ b else 0 := by
    intro γ hγ
    by_cases hz : T₂.lab ζ ∈ treeSubLab T₂ γ
    swap
    · rw [if_neg hz]; split_ifs
      · exact mul_nonneg hKc0 (sum_nonneg fun b _ => hΦ0 b)
      · exact le_rfl
    rw [if_pos hz]
    obtain ⟨δ, hδ, hl⟩ := tree_mem_subLab.1 hz
    have hζeq : γ ++ δ = ζ := hcut2.inj hδ hζ hl
    have hγζ : γ <+: ζ := ⟨δ, hζeq⟩
    rw [if_pos hγζ]
    -- the (K3) factor
    have hcK' : |cK γ (T₂.lab ζ) σ| ≤
        CK * (d : ℝ) ^ (-((1 - η) * ((ζ.length - γ.length : ℕ) : ℝ))) := by
      refine (hcK γ hγ).trans (mul_le_mul_of_nonneg_left ?_ hCK)
      have hsub : (subCut T₂ γ).S.filter (fun δ' => (subCut T₂ γ).lab δ' = T₂.lab ζ) ⊆ {δ} := by
        intro δ' hδ'
        obtain ⟨hδ'S, hδ'l⟩ := mem_filter.1 hδ'
        have hm := tree_mem_sub_S.1 hδ'S
        have : γ ++ δ' = ζ := hcut2.inj hm hζ (by simpa [subCut] using hδ'l)
        rw [mem_singleton]
        exact List.append_cancel_left (this.trans hζeq.symm)
      refine (sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
      rw [sum_singleton]
      have : δ.length = ζ.length - γ.length := by rw [← hζeq]; simp
      rw [this]
    -- the coupling factor
    have hW : W γ ≤ ∑ b ∈ T₂.S.filter (fun b => γ <+: b),
        (if b ∈ T₁.P then CL * (d : ℝ) ^ (-(1 - η) * (b.length : ℝ)) else 0) *
          (((d : ℝ)⁻¹) ^ (b.length - γ.length) *
            (CE * (d : ℝ) ^ (η * ((b.length - γ.length : ℕ) : ℝ)))) := by
      simp only [hWdef, treeWt]
      refine sum_le_sum fun b hb => ?_
      obtain ⟨hbS, hγb⟩ := mem_filter.1 hb
      rw [hLdef, tree_lipW_S hcut2 hsh hbS]
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> positivity)
      refine (tree_route_le hA hd hbS hγb).trans (mul_le_mul_of_nonneg_left (hE _) (by positivity))
    have hstep : W γ * |cK γ (T₂.lab ζ) σ| ≤
        ∑ b ∈ T₂.S.filter (fun b => γ <+: b), (if b ∈ T₁.P then Kc * Φ b else 0) := by
      refine (mul_le_mul hW hcK' (abs_nonneg _) (sum_nonneg fun b _ => by
        split_ifs <;> positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun b hb => ?_
      obtain ⟨hbS, hγb⟩ := mem_filter.1 hb
      split_ifs with hbP
      swap
      · simp
      have hk := treeLcp_prefix hγb hγζ
      have hkb := treeLcp_le_left b ζ
      have hkz := treeLcp_le_right b ζ
      have hex := tree_exp_term hd (M := M) (r := r) hη hk hkb hkz (hlen2 b hbS) (hlen2 ζ hζ)
      have hq := tree_qW_ge hcut2 hsh hbS hbP
      have hn := tree_nbMat_lca hd hdeg hcut2 hbS hζ
      have hnabs := hn.trans (le_abs_self _)
      set j := b.length + ζ.length - 2 * treeLcp b ζ
      have hprod : ((d : ℝ)⁻¹) ^ b.length * ((d : ℝ)⁻¹) ^ j ≤
          ((d : ℝ) + 1) / d * Φ b := by
        simp only [hΦ]
        have hdd : ((d : ℝ) + 1) / d * ((d : ℝ) / (d + 1)) = 1 := by field_simp
        calc ((d : ℝ)⁻¹) ^ b.length * ((d : ℝ)⁻¹) ^ j
            = ((d : ℝ) + 1) / d * (((d : ℝ)⁻¹) ^ b.length * ((d : ℝ) / (d + 1) * ((d : ℝ)⁻¹) ^ j)) := by
              rw [show ((d : ℝ) + 1) / d * (((d : ℝ)⁻¹) ^ b.length * ((d : ℝ) / (d + 1) *
                ((d : ℝ)⁻¹) ^ j)) = (((d : ℝ) + 1) / d * ((d : ℝ) / (d + 1))) *
                (((d : ℝ)⁻¹) ^ b.length * ((d : ℝ)⁻¹) ^ j) by ring, hdd, one_mul]
          _ ≤ ((d : ℝ) + 1) / d * (qW d a T₁ T₂ (T₂.lab b) *
                |SCTransport.nbMat G d j (T₂.lab b) (T₂.lab ζ)|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hq hnabs (by positivity)
                (qW_nonneg d a T₁ T₂ _)) (by positivity)
      calc CL * (d : ℝ) ^ (-(1 - η) * (b.length : ℝ)) *
            (((d : ℝ)⁻¹) ^ (b.length - γ.length) *
              (CE * (d : ℝ) ^ (η * ((b.length - γ.length : ℕ) : ℝ)))) *
            (CK * (d : ℝ) ^ (-((1 - η) * ((ζ.length - γ.length : ℕ) : ℝ))))
          = CK * CL * CE * ((d : ℝ) ^ (-(1 - η) * (b.length : ℝ)) *
              ((d : ℝ)⁻¹) ^ (b.length - γ.length) *
              (d : ℝ) ^ (η * ((b.length - γ.length : ℕ) : ℝ)) *
              (d : ℝ) ^ (-((1 - η) * ((ζ.length - γ.length : ℕ) : ℝ)))) := by ring
        _ ≤ CK * CL * CE * ((d : ℝ) ^ (3 * η * M * r) * ((d : ℝ)⁻¹) ^ b.length *
              ((d : ℝ)⁻¹) ^ j) := mul_le_mul_of_nonneg_left hex (by positivity)
        _ = CK * CL * CE * (d : ℝ) ^ (3 * η * M * r) *
              (((d : ℝ)⁻¹) ^ b.length * ((d : ℝ)⁻¹) ^ j) := by ring
        _ ≤ CK * CL * CE * (d : ℝ) ^ (3 * η * M * r) * (((d : ℝ) + 1) / d * Φ b) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = Kc * Φ b := by rw [hKc]; ring
    refine hstep.trans ?_
    rw [← sum_filter]
    rw [mul_sum]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => mul_nonneg hKc0 (hΦ0 b))
    intro b hb
    rw [hs]
    simp only [mem_filter] at hb ⊢
    exact ⟨hb.1.1, hb.2⟩
  -- the Φ-sum is a sub-sum of `lW`
  have hlW : ∑ b ∈ s, Φ b ≤ lW G d a T₁ T₂ (C2 * r) (T₂.lab ζ) := by
    set φ : Wd d → ℕ × V := fun b => (b.length + ζ.length - 2 * treeLcp b ζ, T₂.lab b)
    have hinj : Set.InjOn φ s := by
      intro b hb b' hb' h
      have := congrArg Prod.snd h
      exact hcut2.inj (mem_filter.1 hb).1 (mem_filter.1 hb').1 this
    set F : ℕ × V → ℝ := fun p => qW d a T₁ T₂ p.2 *
        |(SCTransport.nbMat G d p.1 : Matrix V V ℝ) p.2 (T₂.lab ζ)| with hF
    have hΦφ : ∀ b, Φ b = F (φ b) := fun b => rfl
    rw [sum_congr rfl (fun b _ => hΦφ b), ← sum_image hinj]
    have hprod : ∑ p ∈ range (C2 * r + 1) ×ˢ (univ : Finset V), F p =
        lW G d a T₁ T₂ (C2 * r) (T₂.lab ζ) := by
      rw [Finset.sum_product]; rfl
    rw [← hprod]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mul_nonneg (qW_nonneg d a T₁ T₂ _)
      (abs_nonneg _))
    intro p hp
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
    refine mem_product.2 ⟨mem_range.2 ?_, mem_univ _⟩
    have h1 := hlen2 b (mem_filter.1 hb).1
    have h2 := hlen2 ζ hζ
    have h3 : ((b.length + ζ.length - 2 * treeLcp b ζ : ℕ) : ℝ) ≤ C2 * r := by
      have : ((b.length + ζ.length - 2 * treeLcp b ζ : ℕ) : ℝ) ≤ b.length + ζ.length := by
        exact_mod_cast Nat.sub_le _ _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have : b.length + ζ.length - 2 * treeLcp b ζ ≤ C2 * r := by exact_mod_cast h3
    change b.length + ζ.length - 2 * treeLcp b ζ < C2 * r + 1
    omega
  calc ∑ γ ∈ T₂.S, (if T₂.lab ζ ∈ treeSubLab T₂ γ then W γ * |cK γ (T₂.lab ζ) σ| else 0)
      ≤ ∑ γ ∈ T₂.S, (if γ <+: ζ then Kc * ∑ b ∈ s, Φ b else 0) := sum_le_sum hterm
    _ = ((T₂.S.filter (fun γ => γ <+: ζ)).card : ℝ) * (Kc * ∑ b ∈ s, Φ b) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (M * r + 1) * (Kc * lW G d a T₁ T₂ (C2 * r) (T₂.lab ζ)) := by
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hlW hKc0)
          (mul_nonneg hKc0 (sum_nonneg fun b _ => hΦ0 b)) (by positivity)
        refine (tree_card_prefixes T₂.S ζ).trans ?_
        linarith [hlen2 ζ hζ]
    _ = _ := by ring


/-- **(N8) for the predecessor term** (`levels.md:86`). -/
lemma tree_xi_N8 (hd : 2 ≤ d) {a : V} {T₁ T₂ : Cut V d}
    (hcut2 : SCCutsPre.IsCut G d (T₂.lab []) (some a) T₂) (hsh : SCCutsPre.IsShortening d T₁ T₂)
    {r : ℕ} {M : ℝ} (hlen2 : ∀ γ ∈ T₂.S, (γ.length : ℝ) ≤ M * r)
    {A CL CE η : ℝ} (hA : 0 ≤ A) (hCL : 0 ≤ CL) (hCE : 0 ≤ CE) (hη : 0 ≤ η)
    (hE : ∀ h : ℕ, Real.exp (2 * (d * A) * Real.sqrt h) ≤ CE * (d : ℝ) ^ (η * h)) :
    treePr A T₂ [] * treeWt (treeLipW CL η a T₁) (treePr A T₂) T₂ [] ≤
      (1 / d + A) * (CL * CE * (d : ℝ) ^ (2 * η * M * r) * xiW d T₁) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hpr : treePr A T₂ [] ≤ 1 / d + A := by
    unfold treePr
    have h1 : (1 : ℝ) ≤ Real.sqrt (treeHt T₂ []) := by
      rw [Real.one_le_sqrt]; unfold treeHt; exact_mod_cast Nat.le_add_left 1 _
    have : A / Real.sqrt (treeHt T₂ []) ≤ A := div_le_self hA h1
    linarith
  have hW : treeWt (treeLipW CL η a T₁) (treePr A T₂) T₂ [] ≤
      CL * CE * (d : ℝ) ^ (2 * η * M * r) * xiW d T₁ := by
    unfold treeWt xiW
    have hstep : ∀ b ∈ T₂.S.filter (fun δ => ([] : Wd d) <+: δ),
        treeLipW CL η a T₁ (T₂.lab b) *
          SCAng.pathW (fun v i => treePr A T₂ ([] ++ v ++ [i])) (b.drop ([] : Wd d).length) ≤
        if b ∈ T₁.P then CL * CE * (d : ℝ) ^ (2 * η * M * r) * ((d : ℝ)⁻¹) ^ (2 * b.length)
        else 0 := by
      intro b hb
      obtain ⟨hbS, hγb⟩ := mem_filter.1 hb
      rw [tree_lipW_S hcut2 hsh hbS]
      split_ifs with hbP
      swap
      · simp
      have hr := tree_route_le hA hd hbS hγb
      simp only [List.length_nil, Nat.sub_zero] at hr
      refine (mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left (hE _)
        (by positivity))) (by positivity)).trans ?_
      rw [tree_inv_pow_eq_rpow hd, tree_inv_pow_eq_rpow hd]
      have e : CL * (d : ℝ) ^ (-(1 - η) * (b.length : ℝ)) *
          ((d : ℝ) ^ (-(b.length : ℝ)) * (CE * (d : ℝ) ^ (η * (b.length : ℝ)))) =
          CL * CE * (d : ℝ) ^ (-(1 - η) * (b.length : ℝ) + -(b.length : ℝ) + η * b.length) := by
        rw [Real.rpow_add hd0, Real.rpow_add hd0]; ring
      rw [e, mul_assoc (CL * CE), ← Real.rpow_add hd0]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 ?_) (by positivity)
      have := mul_le_mul_of_nonneg_left (hlen2 b hbS) hη
      push_cast
      nlinarith
    refine (sum_le_sum hstep).trans ?_
    rw [← sum_filter, mul_sum]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    exact (mem_filter.1 hb).2
  exact mul_le_mul hpr hW (treeWt_nonneg (treeLipW_nonneg hCL a T₁) (treePr_nonneg hA T₂) _ _)
    (by positivity)

end N8

/-- **[TREE]**, frozen statement of `SCLevelsNodes.lean:84`: `(N7)` from `tree_cut_repr'`, the
`(N8)` majorants from the coupling bound `tree_coupling`, `tree_cz_N8` and `tree_xi_N8`, the flip
bound from `tree_qW_majorant`. -/
theorem tree_proof {d : ℕ} (hd : 2 ≤ d) (hK3 : K3Iface d) (hCM : CutMarkovIface d) : TreeStmt d := by
  intro K ct C0 C1 hct
  set M := max C1 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨⌈2 * M⌉₊, ?_⟩
  intro ε hε
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 < Real.log d := Real.log_pos hd1
  set η := ε / (6 * (M + 1) * Real.log d) with hηdef
  have hη0 : 0 < η := by positivity
  obtain ⟨Cq, hCq0, Hq⟩ := tree_qW_majorant hd hCM (K := K) hε (C1 := C1)
  obtain ⟨CK, hCK0, HK⟩ := tree_cut_repr' hd hK3 K (α := 1 - η) (by linarith)
  obtain ⟨A, hA0, HA⟩ := tree_msg_bound hd hCM K
  obtain ⟨CL, hCL1, HL⟩ := tree_lip_fc hd hCM K hη0
  obtain ⟨CE, hCE0, HE⟩ := SCRP.rp_eps (d := (d : ℝ)) (c := 2 * (d * A)) hd1 hη0
  have hCL0 : 0 ≤ CL := by linarith
  set Ccz := (2 * M / ε + 1) * (CK * CL * CE * (((d : ℝ) + 1) / d)) with hCcz
  set Cxi := (1 / d + A) * CL * CE with hCxi
  have hCcz0 : 0 ≤ Ccz := by positivity
  have hCxi0 : 0 ≤ Cxi := by positivity
  set Ce := max Cq 1 + Ccz + Cxi with hCe
  have hCe1 : 1 ≤ Ce := by have := le_max_right Cq 1; linarith
  have hCe0 : 0 ≤ Ce := by linarith
  refine ⟨Ce, hCe0, ?_⟩
  intro V _ _ G _ hdeg a T₁ T₂ r hr hOK
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hexp1 : (1 : ℝ) ≤ Real.exp (ε * r) := Real.one_le_exp (mul_nonneg hε.le hr0)
  have hlη : Real.log d * η = ε / (6 * (M + 1)) := by
    rw [hηdef]; field_simp
  have hdpow : ∀ c : ℝ, 0 ≤ c → c ≤ 3 →
      (d : ℝ) ^ (c * η * M * r) ≤ Real.exp ((ε / 2) * r) := by
    intro c hc0 hc3
    rw [Real.rpow_def_of_pos hd0]
    refine Real.exp_le_exp.2 ?_
    have e : Real.log d * (c * η * M * r) = c * (Real.log d * η) * M * r := by ring
    rw [e, hlη]
    have hM1 : 0 < M + 1 := by linarith
    have h1 : c * (ε / (6 * (M + 1))) * M * r ≤ 3 * (ε / (6 * (M + 1))) * M * r := by
      have : 0 ≤ ε / (6 * (M + 1)) * M * r := by positivity
      nlinarith
    have h2 : 3 * (ε / (6 * (M + 1))) * M * r = ε * r / 2 * (M / (M + 1)) := by
      field_simp; ring
    have h3 : M / (M + 1) ≤ 1 := (div_le_one hM1).2 (by linarith)
    have h4 : 0 ≤ ε * r / 2 := by positivity
    nlinarith
  have hcount : M * r + 1 ≤ (2 * M / ε + 1) * Real.exp ((ε / 2) * r) := by
    have h1 := Real.add_one_le_exp ((ε / 2) * r)
    have h2 : (1 : ℝ) ≤ Real.exp ((ε / 2) * r) := Real.one_le_exp (by positivity)
    have h3 : r ≤ 2 / ε * Real.exp ((ε / 2) * r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; nlinarith
    have h4 : M * r ≤ 2 * M / ε * Real.exp ((ε / 2) * r) := by
      have := mul_le_mul_of_nonneg_left h3 hM0
      calc M * r ≤ M * (2 / ε * Real.exp ((ε / 2) * r)) := this
        _ = 2 * M / ε * Real.exp ((ε / 2) * r) := by ring
    nlinarith
  have hexp2 : Real.exp ((ε / 2) * r) * Real.exp ((ε / 2) * r) = Real.exp (ε * r) := by
    rw [← Real.exp_add]; ring_nf
  have hexph : Real.exp ((ε / 2) * r) ≤ Real.exp (ε * r) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hflip : ∀ z σ, 0 < SCCutsPre.muC G d σ → 0 < SCCutsPre.muC G d (SCProb.flipAt σ z) →
      |nestS G d a T₁ T₂ σ - nestS G d a T₁ T₂ (SCProb.flipAt σ z)| ≤
        Ce * Real.exp (ε * r) * qW d a T₁ T₂ z := by
    intro z σ hσ hσf
    refine (Hq G hdeg a T₁ T₂ r hr hOK z σ hσ hσf).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (qW_nonneg d a T₁ T₂ z)
    have := le_max_left Cq 1
    linarith
  rcases hOK.2.1 with hcut1 | hpin
  · obtain ⟨hadj, -, hcut2, hgeo2, hsh, hbal1, hbal2, hwin1, hwin2⟩ := hOK
    obtain ⟨cK, hflipK, hbK, hvacK, hczflip, hrepr, -⟩ :=
      HK G hdeg a T₁ T₂ hadj hcut1 hcut2 hgeo2 hsh hbal2
    have hmsg := HA hcut2 hdeg hadj hbal2
    have hlip := HL hcut1 hdeg hadj hbal1
    have hlen2 : ∀ γ ∈ T₂.S, (γ.length : ℝ) ≤ M * r := fun γ hγ =>
      (hwin2.2 γ hγ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0)
    refine ⟨fun z σ => treeCz (SCCutsPre.muC G d) (fcCut G d a T₁) a T₂ cK
        (insert a (SCCutsPre.bdry d T₂)) (treeOrd T₂) z σ,
      fun σ => SCCutsPre.condE (SCCutsPre.muC G d) (insert a (SCCutsPre.bdry d T₂))
        (fcCut G d a T₁) σ - fcCut G d a T₂ σ, hrepr, hczflip, ?_, ?_, hflip⟩
    · intro z σ hσ
      have hcoef : ∀ γ ∈ T₂.S, ∀ B, TreeValid a T₂ γ B → σ (treePar a T₂ γ) = false →
          TreeKidsVac T₂ γ σ → |treeCoef (SCCutsPre.muC G d) (fcCut G d a T₁) B (T₂.lab γ) σ| ≤
            treeWt (treeLipW CL η a T₁) (treePr A T₂) T₂ γ :=
        fun γ hγ B hB hp hkv => tree_coupling hd hcut2 (treePr_nonneg hA0 T₂)
          (treeLipW_nonneg hCL0 a T₁) hmsg γ hγ B hB σ hσ hp hkv _ hlip
      have h := tree_cz_N8 hd hdeg hcut2 hsh hM0 hlen2 (C2 := ⌈2 * M⌉₊) (Nat.le_ceil _) hA0 hCL0
        hCK0 hCE0.le hη0.le HE (fcCut G d a T₁) cK z σ (fun γ hγ => hbK γ hγ z σ hσ)
        (fun γ _ h => hvacK γ z σ h) hcoef
      refine h.trans ?_
      have hlW0 := lW_nonneg G d a T₁ T₂ (⌈2 * M⌉₊ * r) z
      have hK0 : 0 ≤ CK * CL * CE * (((d : ℝ) + 1) / d) := by positivity
      have hp := hdpow 3 (by norm_num) le_rfl
      have key : (M * r + 1) * (CK * CL * CE * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * η * M * r)) ≤
          Ce * Real.exp (ε * r) := by
        calc (M * r + 1) * (CK * CL * CE * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (3 * η * M * r))
            ≤ ((2 * M / ε + 1) * Real.exp ((ε / 2) * r)) *
                (CK * CL * CE * (((d : ℝ) + 1) / d) * Real.exp ((ε / 2) * r)) :=
              mul_le_mul hcount (mul_le_mul_of_nonneg_left hp hK0) (by positivity) (by positivity)
          _ = Ccz * Real.exp (ε * r) := by rw [hCcz, ← hexp2]; ring
          _ ≤ Ce * Real.exp (ε * r) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              have := le_max_right Cq 1
              linarith
      exact mul_le_mul_of_nonneg_right key hlW0
    · intro σ hσ
      have h1 := tree_xi_bound hd hadj hcut1 hcut2 hgeo2 hsh (treePr_nonneg hA0 T₂)
        (treeLipW_nonneg hCL0 a T₁) hmsg hlip σ hσ
      have h2 := tree_xi_N8 hd hcut2 hsh hlen2 hA0 hCL0 hCE0.le hη0.le HE (a := a) (T₁ := T₁)
      refine h1.trans (h2.trans ?_)
      have hp := hdpow 2 (by norm_num) (by norm_num)
      have hxi0 := xiW_nonneg d T₁
      calc (1 / (d : ℝ) + A) * (CL * CE * (d : ℝ) ^ (2 * η * M * r) * xiW d T₁)
          = Cxi * (d : ℝ) ^ (2 * η * M * r) * xiW d T₁ := by rw [hCxi]; ring
        _ ≤ Ce * Real.exp (ε * r) * xiW d T₁ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (hp.trans hexph) (by positivity)
              hCe0) hxi0
            have := le_max_right Cq 1
            linarith
  · refine ⟨fun _ _ => 0, nestS G d a T₁ T₂, fun σ _ => by simp, fun _ _ => rfl, ?_, ?_, hflip⟩
    · intro z σ hσ
      simp only [abs_zero]
      exact mul_nonneg (mul_nonneg hCe0 (Real.exp_pos _).le) (lW_nonneg G d a T₁ T₂ _ z)
    · intro σ hσ
      have hx : xiW d T₁ = 1 := by
        unfold xiW
        rw [hpin.2.1]
        simp
      rw [hx, mul_one]
      refine (tree_abs_nestS_le_one G hd a T₁ T₂ σ).trans ?_
      nlinarith

end CritFPTAS.SCLevels.N
