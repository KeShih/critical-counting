import CriticalCounting.Walks.Prop31.Final.Defs
import CriticalCounting.Walks.Prop31.Concrete8.Masses
import CriticalCounting.Walks.Prop31.Concrete8.JoinNode

/-!
# Walks Prop 3.1, lane L18 (helper M): the mass of non-retained outer prefixes (`hnr`)

Paper (*Critical Ising and hard-core counting by compressing walks*, §7 "Where the bounds apply",
and §5, Lemma 5.1 (path bound)):

> [...] the raw mass of paths whose neighbourhood list costs more than `S` is `≤ (n+1) e^{-L⁴}`.

Blueprint B4.2.14 (1) / I11: outer prefixes `p` with `b_{S_*}(S_* ∖ S_p) > S` are discarded with the
crude bound; their mass is the mass `ε_P` in L13's `reduction` (`hnr` of L17's `oneWord_wired`).

## What is proved
* `sdiff_stOf_sub_nbhd`: along a live word of a directed start with predecessor `u`
  (`st.S = S_* ∖ {u}`), `S_* ∖ S_w ⊆ ⋃_{v ∈ vlist w} N[v]` (the start erases only `u ∈ N[x_0]`,
  every departure erases only a subset of the closed neighbourhood of the departing vertex).
* `indS_le_nbW`: hence `1_{S_* ∖ S_p} ≤ nbW(vlist p)` pointwise.
* **`nr_mass`** (`hnr`): `Σ_{p ∈ prefTree, ¬ RetS S p} µ(p) ≤ |V| e^{-L⁴}` when
  `pathConst·3·L⁵ + cmax ≤ S` (L15's `badP_le` with `c₀ = 1`, i.e. L3's path bound).
* **`nr_mass_retP`**: the same for L17's `Wire9.RetP` (the exact `hnr` of `oneWord_wired`).

## Deviations
The paper's `(n+1)` is `|V|` (lengths `< |V|`), as in L15's `badP_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V)

/-- Along a live word of a directed start, the erased part of `S_*` is covered by the closed
neighbourhoods of the visited vertices. -/
lemma sdiff_stOf_sub_nbhd {st : HState V d} {u : V} (hst : DirStart P Sst st u) :
    ∀ (t : ℕ) (w : Word d t), Join.Live P st t w →
      Sst \ (Join.stOf P st t w).S ⊆ (Join.vlist P st t w).toFinset.biUnion (nbhd G)
  | 0, w, _ => by
    intro z hz
    rw [Join.stOf_zero, hst.2.2] at hz
    have hzu : z = u := by
      by_contra h
      exact (mem_sdiff.1 hz).2 (mem_erase.2 ⟨h, (mem_sdiff.1 hz).1⟩)
    subst hzu
    refine mem_biUnion.2 ⟨st.x, by simp [Join.vlist], ?_⟩
    have hadj : G.Adj st.x z := (P.adj_iff st.x z).2 ⟨_, hst.2.1⟩
    simp [nbhd, hadj]
  | t + 1, w, h => by
    intro z hz
    have ih := sdiff_stOf_sub_nbhd hst t (Fin.init w) (Join.live_init h)
    have hsub : (Join.vlist P st t (Fin.init w)).toFinset ⊆ (Join.vlist P st (t + 1) w).toFinset := by
      intro a ha
      rw [Join.vlist_succ, List.toFinset_cons]
      exact mem_insert_of_mem ha
    by_cases hz' : z ∈ (Join.stOf P st t (Fin.init w)).S
    · -- erased at the last departure
      have hz2 : z ∈ (Join.stOf P st t (Fin.init w)).S \ (Join.stOf P st (t + 1) w).S :=
        mem_sdiff.2 ⟨hz', (mem_sdiff.1 hz).2⟩
      have h1 := Join.sdiff_stOf_succ_sub h hz2
      have hx : (Join.stOf P st t (Fin.init w)).x ∈ (Join.vlist P st t (Fin.init w)).toFinset := by
        rw [List.mem_toFinset, Join.vlist_tail]
        exact List.mem_cons_self
      refine mem_biUnion.2 ⟨_, hsub hx, ?_⟩
      simpa [nbhd] using h1
    · obtain ⟨a, ha, hza⟩ := mem_biUnion.1 (ih (mem_sdiff.2 ⟨(mem_sdiff.1 hz).1, hz'⟩))
      exact mem_biUnion.2 ⟨a, hsub ha, hza⟩

/-- `1_{S_* ∖ S_w} ≤ nbW(vlist w)` pointwise, along a live word of a directed start. -/
lemma indS_le_nbW {st : HState V d} {u : V} (hst : DirStart P Sst st u) {t : ℕ} {w : Word d t}
    (h : Join.Live P st t w) (z : V) :
    indS (Sst \ (Join.stOf P st t w).S) z ≤ Geom.nbW G (Join.vlist P st t w) z := by
  refine indS_le_of_subset (fun z => by unfold Geom.nbW; positivity) (fun z hz => ?_) z
  obtain ⟨a, ha, hza⟩ := mem_biUnion.1 (sdiff_stOf_sub_nbhd P Sst hst t w h hz)
  unfold Geom.nbW
  have : 0 < (Join.vlist P st t w).countP (fun v => decide (z ∈ nbhd G v)) :=
    List.countP_pos_iff.2 ⟨a, List.mem_toFinset.1 ha, by simpa using hza⟩
  exact_mod_cast this

/-- On live words `pSet` is the alive set of `stOf`. -/
lemma pSet_eq_stOfM {st : HState V d} {p : Pref d} (h : Join.Live P st p.1 p.2) :
    pSet P st p = (Join.stOf P st p.1 p.2).S := by
  unfold pSet
  rw [Join.runF_eq_some_stOf h]
  rfl

/-- A non-retained prefix has a list costing more than `S`. -/
lemma not_good_of_not_ret {st : HState V d} {u : V} (hst : DirStart P Sst st u) {c : ℝ}
    {p : Pref d} (h : Join.Live P st p.1 p.2) (hR : ¬ RetS P Sst st c p) :
    ¬ Concrete8.GoodIC G d Sst c (Join.vlist P st p.1 p.2).reverse := by
  intro hg
  apply hR
  unfold Concrete8.GoodIC at hg
  unfold RetS
  rw [pSet_eq_stOfM P h]
  refine hg.mono (fun z => ?_) le_rfl
  rw [Concrete8.nbW_reverse]
  exact indS_le_nbW P Sst hst h z

/-- **`hnr`: the mass of non-retained outer prefixes** (B4.2.14 (1), I11; L3's path bound through
L15's `badP_le` with `c₀ = 1`). -/
theorem nr_mass (hd : 2 ≤ d) (hinj : PortInj P) {st : HState V d} {u : V}
    (hst : DirStart P Sst st u) {S L : ℝ}
    (hthr : Geom.pathConst d * 3 * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) :
    ∑ p ∈ (prefTree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2 ≤
      (Fintype.card V : ℝ) * Real.exp (-(L ^ 4)) := by
  classical
  have hqS : u ∉ st.S := by rw [hst.2.2]; exact notMem_erase u Sst
  have hS₀ : st.S ⊆ Sst := by rw [hst.2.2]; exact erase_subset _ _
  have hx : st.x ∈ Sst := hS₀ hst.1.1
  have hthr' : Geom.pathConst d * ((1 : ℝ) + 2) * L ^ 5 + Geom.cmax d ≤ S := by
    norm_num; exact hthr
  have hbad := Concrete8.badP_le hd P hinj (S₀ := st.S) (x := st.x) (ι := st.inc) hst.2.1 hqS hS₀
    hx hthr' hL zero_le_one
  simp only [one_mul] at hbad
  refine le_trans ?_ hbad
  rw [Concrete8.prefTree_eq_tree P hst.1]
  calc ∑ p ∈ (Join.tree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2
      = ∑ p ∈ (Join.tree P st).filter (fun p => ¬ RetS P Sst st S p), ((d : ℝ) ^ p.1)⁻¹ := by
        refine sum_congr rfl fun p hp => ?_
        have hl := Join.mem_tree.mp (mem_filter.1 hp).1
        unfold Hist.mu Join.Live at *
        rw [if_pos hl, inv_pow]
    _ ≤ ∑ p ∈ (Join.tree P st).filter
          (fun p => ¬ Concrete8.GoodIC G d Sst S (Join.vlist P st p.1 p.2).reverse),
          ((d : ℝ) ^ p.1)⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => by positivity)
        obtain ⟨hpt, hR⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨hpt, not_good_of_not_ret P Sst hst (Join.mem_tree.mp hpt) hR⟩
    _ = _ := by
        congr 1

/-- **`hnr` in the exact form of L17's `oneWord_wired`** (there `RetP S p` is `b(S_* ∖ S_p) ≤ S`,
definitionally `RetS S p`). -/
theorem nr_mass_retP (hd : 2 ≤ d) (hinj : PortInj P) {m : ℕ} {ℓ : Fin m → ℕ}
    (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ)) {u : V}
    (hst : DirStart P Sst c0.st u) {S L : ℝ}
    (hthr : Geom.pathConst d * 3 * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) :
    ∑ p ∈ (prefTree P c0.st).filter (fun p => ¬ Wire9.RetP P Sst ρ c0 S p),
      Hist.mu P c0.st p.1 p.2 ≤ (Fintype.card V : ℝ) * Real.exp (-(L ^ 4)) :=
  nr_mass P Sst hd hinj hst hthr hL

end CriticalCounting.Walks.Prop31.Final
