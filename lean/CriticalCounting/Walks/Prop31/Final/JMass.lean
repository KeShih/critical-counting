import CriticalCounting.Walks.Prop31.Final.Defs
import CriticalCounting.Walks.Prop31.Concrete8.Final

/-!
# Walks Prop 3.1, lane L18-J: mass of the non-retained outer prefixes

Paper (*Critical Ising and hard-core counting by compressing walks*, §7 "Where the bounds apply",
and §8 proof of (eq:join), B3 S8.29 (i)):

> Bad prefixes: `‖U_p‖ ≤ 2A_0 e^{CL²}` (I-Lift(d)), raw mass of bad prefixes `≤ (n+1)Ce^{-10L⁴}`.

The joins of §9 are applied with the bounded calibration multiplier `e^{h(X)}`; its lifted norm is
bounded (L16 `lift_expH_le`) only at in-range nodes, i.e. for *retained* outer prefixes
(`RetS P Sst st S p`: `b_{S_*}(S_* ∖ S_p) ≤ S`). Here: the other prefixes have small mass.

## Main statements
* `sdiff_stOf_sub`: the erasures of a live tree word lie in the closed neighbourhoods of its
  vertices.
* `retS_of_goodIC`: L15's good prefixes (`b(N_all) ≤ S`) are retained.
* **`nonret_mass_le`**: `Σ_{p ∈ prefTree, ¬ RetS} µ(p) ≤ |V| e^{-L⁴}` (L15 `badP_le`, `c₀ = 1`).

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The erasures of a live tree word lie in the closed neighbourhoods of its vertices. -/
lemma sdiff_stOf_sub (P : PortNumbering G d) (s₀ : HState V d) :
    ∀ (t : ℕ) (w : Word d t), Join.Live P s₀ t w →
      s₀.S \ (Join.stOf P s₀ t w).S ⊆
        (Join.vlist P s₀ t w).toFinset.biUnion (HardCore.Geometry.nbhd G)
  | 0, w, _ => by
    intro a ha
    rw [Join.stOf_zero] at ha
    simp at ha
  | t + 1, w, h => by
    intro a ha
    have hli := Join.live_init h
    have ih := sdiff_stOf_sub P s₀ t (Fin.init w) hli
    rw [Join.vlist_succ]
    obtain ⟨ha0, ha1⟩ := mem_sdiff.1 ha
    have hsub : Join.vlist P s₀ t (Fin.init w) ⊆
        (Join.stOf P s₀ (t + 1) w).x :: Join.vlist P s₀ t (Fin.init w) :=
      List.subset_cons_self _ _
    by_cases hat : a ∈ (Join.stOf P s₀ t (Fin.init w)).S
    · have h1 := Join.sdiff_stOf_succ_sub h (mem_sdiff.2 ⟨hat, ha1⟩)
      rw [mem_biUnion]
      refine ⟨(Join.stOf P s₀ t (Fin.init w)).x, ?_, h1⟩
      rw [List.mem_toFinset]
      refine hsub ?_
      have hh := Join.vlist_head (P := P) (s₀ := s₀) t (Fin.init w)
      exact List.mem_of_mem_head? hh
    · have h2 := ih (mem_sdiff.2 ⟨ha0, hat⟩)
      rw [mem_biUnion] at h2 ⊢
      obtain ⟨v, hv, hav⟩ := h2
      exact ⟨v, List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hv)), hav⟩

/-- `𝟙_{⋃_{v ∈ l} N[v]} ≤ nbW(l)`. -/
lemma indS_biUnion_nbhd_le (l : List V) (z : V) :
    indS (l.toFinset.biUnion (HardCore.Geometry.nbhd G)) z ≤ Geom.nbW G l z := by
  unfold indS Geom.nbW
  split_ifs with h
  · rw [mem_biUnion] at h
    obtain ⟨v, hv, hz⟩ := h
    have : 0 < l.countP (fun v => decide (z ∈ HardCore.Geometry.nbhd G v)) :=
      List.countP_pos_iff.2 ⟨v, List.mem_toFinset.1 hv, by simpa using hz⟩
    exact_mod_cast this
  · positivity

/-- On live words, L13's `pSet`/`pEnd` are L9's `stOf` components. -/
lemma pSet_eq_stOf (P : PortNumbering G d) {st : HState V d} {p : Pref d}
    (h : Join.Live P st p.1 p.2) : pSet P st p = (Join.stOf P st p.1 p.2).S := by
  obtain ⟨s', hs', he⟩ := Concrete8.stOf_eq_of_live P h
  unfold pSet; rw [hs', he]; rfl

lemma pEnd_eq_vx (P : PortNumbering G d) {st : HState V d} {p : Pref d}
    (h : Join.Live P st p.1 p.2) : pEnd P st p = Join.vx P st p := by
  obtain ⟨s', hs', he⟩ := Concrete8.stOf_eq_of_live P h
  unfold pEnd Join.vx; rw [hs', he]; rfl

lemma resSet_eq (P : PortNumbering G d) {st : HState V d} {p : Pref d}
    (h : Join.Live P st p.1 p.2) (D₀ : Finset V) : Join.resSet P st D₀ p = pSet P st p \ D₀ := by
  unfold Join.resSet; rw [pSet_eq_stOf P h]

lemma live_of_mem_prefTree (P : PortNumbering G d) {st : HState V d} {p : Pref d}
    (hp : p ∈ prefTree P st) : Join.Live P st p.1 p.2 := by
  simp only [prefTree, mem_sigma, mem_filter] at hp
  exact hp.2.2

/-- The complement of `S_p` in `S_*` is covered by the closed neighbourhoods of the prefix's
vertices (the start's predecessor is a neighbour of the start). -/
lemma sdiff_pSet_sub (P : PortNumbering G d) {Sst : Finset V} {st : HState V d} {u₀ : V}
    (hdir : DirStart P Sst st u₀) {p : Pref d} (hp : p ∈ prefTree P st) :
    Sst \ pSet P st p ⊆
      (Join.vlist P st p.1 p.2).toFinset.biUnion (HardCore.Geometry.nbhd G) := by
  have hl := live_of_mem_prefTree P hp
  intro a ha
  obtain ⟨haS, hap⟩ := mem_sdiff.1 ha
  rw [pSet_eq_stOf P hl] at hap
  by_cases hst : a ∈ st.S
  · exact sdiff_stOf_sub P st p.1 p.2 hl (mem_sdiff.2 ⟨hst, hap⟩)
  · have hau : a = u₀ := by
      rw [hdir.2.2] at hst
      by_contra hne
      exact hst (mem_erase.2 ⟨hne, haS⟩)
    subst hau
    rw [mem_biUnion]
    refine ⟨st.x, List.mem_toFinset.2 ?_, ?_⟩
    · have := Join.vlist_getLast (P := P) (s₀ := st) p.1 p.2
      exact List.mem_of_getLast? this
    · have hadj : G.Adj st.x a := (P.adj_iff _ _).2 ⟨_, hdir.2.1⟩
      exact mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)

/-- **L15's good prefixes are retained**: `b(N_all(p)) ≤ c ⇒ b(S_* ∖ S_p) ≤ c`. -/
lemma retS_of_goodIC (P : PortNumbering G d) {Sst : Finset V} {st : HState V d} {u₀ : V}
    (hdir : DirStart P Sst st u₀) {p : Pref d} (hp : p ∈ prefTree P st) {c : ℝ}
    (hg : Concrete8.GoodIC G d Sst c (Join.vlist P st p.1 p.2).reverse) :
    RetS P Sst st c p := by
  unfold RetS
  unfold Concrete8.GoodIC at hg
  refine hg.mono (fun z => ?_) le_rfl
  rw [Concrete8.nbW_reverse]
  exact (indS_mono (sdiff_pSet_sub P hdir hp) z).trans (indS_biUnion_nbhd_le _ z)

/-- **Mass of the non-retained outer prefixes** (L15 `badP_le` with `c₀ = 1`). -/
theorem nonret_mass_le (hd : 2 ≤ d) (P : PortNumbering G d) (hinj : PortInj P)
    {Sst : Finset V} {st : HState V d} {u₀ : V} (hdir : DirStart P Sst st u₀) {S L : ℝ}
    (hthr : Geom.pathConst d * (1 + 2) * L ^ 5 + Geom.cmax d ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) :
    ∑ p ∈ (prefTree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2 ≤
      Fintype.card V * Real.exp (-(1 * L ^ 4)) := by
  classical
  have e1 : ∑ p ∈ (prefTree P st).filter (fun p => ¬ RetS P Sst st S p), Hist.mu P st p.1 p.2 =
      ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 * (if ¬ RetS P Sst st S p then 1 else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [e1, Concrete8.sum_prefTree_eq P hdir.1]
  obtain ⟨S₀, x, ι⟩ := st
  have hSe : S₀ = Sst.erase u₀ := hdir.2.2
  have hx : x ∈ Sst := by
    have := hdir.1.1; simp only [hSe] at this; exact mem_of_mem_erase this
  have hS₀ : S₀ ⊆ Sst := by rw [hSe]; exact erase_subset _ _
  have hqS : u₀ ∉ S₀ := by rw [hSe]; exact notMem_erase _ _
  have hbad := Concrete8.badP_le hd P hinj (S₀ := S₀) (Sst := Sst) (x := x) (ι := ι)
    hdir.2.1 hqS hS₀ hx hthr hL zero_le_one
  refine le_trans ?_ hbad
  rw [sum_filter]
  refine sum_le_sum fun p hp => ?_
  have hp' : p ∈ prefTree P ⟨S₀, x, ι⟩ := by
    rw [Concrete8.prefTree_eq_tree P hdir.1]; exact hp
  by_cases hr : RetS P Sst ⟨S₀, x, ι⟩ S p
  · rw [if_neg (not_not.2 hr), mul_zero]
    split_ifs <;> positivity
  · rw [if_pos hr, mul_one, if_pos]
    exact fun hg => hr (retS_of_goodIC P hdir hp' hg)

end CriticalCounting.Walks.Prop31.Final
