import CritFPTAS.SCPositiveSplit
import CritFPTAS.WalksModel

/-!
# [LATE-KER] `late_ker`: the late-time kernel bounds (positive.md §5)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table row `[LATE-KER]
late_ker`, statement `SCPositiveSplit.lean:187 PosLateKerStmt`, no `may_assume`).
AI work, not human-reviewed.

Source (`proof/positive.md` §5, verbatim):

> "With `S=G^{tρ/2}` in the simple path notation … In fact `Sρ ≤ C/t` by summing the per-step
> discount decrements, using `ue^{−u} ≤ 1−e^{−u}`. The same bound holds for the norm of `√ρS√ρ` by
> the Schur test."

## Proof (complete; no hypothesis beyond the frozen statement; constant `C = 6`)

Write `τ = tρ/2`, `D(l) = d^{-(|l|-1)} e^{-Σ_{z∈l} τ_z}` for a simple path list `l`
(`lkD`), and `S_y` for the live prefixes from `y` (`Walks.liveSet G y`: simple paths ending at `y`,
newest vertex first).

* **Path lists** (`lk_sum_path_eq_live`, `lk_greenTau_symm`, `lk_row_eq`): sums over `G.Path v a`
  of any function of the support are sums over the live prefixes from `a` with head `v` (the
  bijection of `Walks.sum_path_eq_sum_live`, generalized from length weights to list weights);
  `G^τ` is symmetric by `SimpleGraph.Path.reverse`; hence `Σ_x G^τ(y,x)ρ_x = Σ_{l∈S_y} D(l) ρ(head l)`.
* **Per-step discount decrement** (`lk_ue_le`, `lk_step`): for `l = x :: l'` with `l' ≠ []`,
  `D(l) = d⁻¹e^{−τ_x}D(l')`, `ρ_x = (2/t)τ_x` and `τe^{−τ} ≤ 1−e^{−τ}` (`Real.add_one_le_exp`) give
  `ρ_x D(l) ≤ (2/t)(d⁻¹D(l') − D(l))`.
* **Children count** (`lk_fiber_card`, `lk_nbr_card`, `lk_nbr_card'`, `lk_count`): the paths `x :: l'`
  extending `l'` inject (by the new head) into the neighbours of `head l'` off `l'`: at most `d+1`
  at the root `l' = [y]` and at most `d` otherwise (the predecessor is a neighbour on `l'`), since
  degrees are `≤ d+1`. Hence `Σ_{|l|≥2} d⁻¹D(tail l) ≤ 2D([y]) + Σ_{|l|≥2} D(l)` (`d ≥ 1`).
* **Telescoping** (`lk_row_bound`): `Σ_{l∈S_y} D(l)ρ(head l) ≤ (2/t)·2D([y]) + ρ_y e^{−τ_y}
  ≤ 4/t + 2/t = 6/t`: this is (a).
* **Schur test** (`lk_schur_pt`, `lk_quad_bound`): for `ρ_y, ρ_z > 0`,
  `h_yh_z ≤ ½(h_y²ρ_z/ρ_y + h_z²ρ_y/ρ_z)` (AM–GM), and both sides vanish when `ρ_y = 0` or `ρ_z = 0`
  (`h` is supported on `{ρ > 0}`); summing with the symmetric kernel and the row bound (a) gives
  `Σ_{y,z} h_y S_{yz} h_z ≤ (6/t) Σ_{ρ_x>0} h_x²/ρ_x`: this is (b).

## Reused (exact names)

`Walks.liveSet`, `Walks.mem_liveSet`, `Walks.IsLive` (WalksModel); the bijection of
`Walks.sum_path_eq_sum_live` (WalksModel), adapted to support functions as in
`SCPositive.g2_sum_path_eq_pl` (SCPositiveN_g2, not imported: sibling node file); the reversal
equivalence of `SCTransport.vb_greenLen_symm` (SCTransportN_v_bundle_node); Mathlib
`SimpleGraph.Path.reverse`, `SimpleGraph.Walk.support_reverse`, `SimpleGraph.Walk.length_reverse`,
`SimpleGraph.Walk.ofSupport`, `SimpleGraph.Walk.support_injective`, `SimpleGraph.mem_neighborFinset`,
`SimpleGraph.card_neighborFinset_eq_degree`, `Fintype.sum_equiv`, `Finset.sum_fiberwise`,
`Finset.sum_fiberwise_of_maps_to'`, `Finset.sum_filter_add_sum_filter_not`,
`Finset.card_le_card_of_injOn`, `Finset.card_erase_of_mem`, `Real.add_one_le_exp`,
`List.isChain_cons_cons`, `List.nodup_cons`, `List.getLast?_cons_cons`, `List.sum_reverse`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks

section latekerpaths

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Sums over simple paths `v → a` are sums over the live prefixes from `a` with head `v`, for any
function of the support (the bijection of `Walks.sum_path_eq_sum_live`, generalized from length
weights to list weights). -/
lemma lk_sum_path_eq_live (F : List V → ℝ) (v a : V) :
    ∑ p : G.Path v a, F p.1.support =
      ∑ l ∈ (liveSet G a).filter (fun l => l.head? = some v), F l := by
  refine Finset.sum_bij (fun p _ => p.1.support) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, mem_liveSet, IsLive]
    refine ⟨⟨?_, p.2.support_nodup, p.1.isChain_adj_support⟩, ?_⟩
    · rw [List.getLast?_eq_some_getLast p.1.support_ne_nil, SimpleGraph.Walk.getLast_support]
    · rw [List.head?_eq_some_head p.1.support_ne_nil, SimpleGraph.Walk.head_support]
  · intro p _ q _ h
    exact Subtype.ext (SimpleGraph.Walk.support_injective h)
  · intro l hl
    simp only [Finset.mem_filter, mem_liveSet, IsLive] at hl
    obtain ⟨⟨hlast, hnd, hch⟩, hhead⟩ := hl
    have hne : l ≠ [] := by rintro rfl; simp at hhead
    have h1 : l.head hne = v := by
      rw [List.head?_eq_some_head hne] at hhead; simpa using hhead
    have h2 : l.getLast hne = a := by
      rw [List.getLast?_eq_some_getLast hne] at hlast; simpa using hlast
    let w : G.Walk v a := (SimpleGraph.Walk.ofSupport l hne hch).copy h1 h2
    have hw : w.support = l := by
      simp [w, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    exact ⟨⟨w, SimpleGraph.Walk.isPath_def _ |>.2 (hw ▸ hnd)⟩, Finset.mem_univ _, hw⟩
  · intro p _; rfl

/-- `G^τ` is symmetric (path reversal). -/
lemma lk_greenTau_symm (τ : V → ℝ) (x y : V) : greenTau G d τ x y = greenTau G d τ y x := by
  unfold greenTau
  refine Fintype.sum_equiv
    ⟨SimpleGraph.Path.reverse, SimpleGraph.Path.reverse, fun p => by ext1; simp,
      fun p => by ext1; simp⟩ _ _ ?_
  intro p
  simp [SimpleGraph.Path.reverse, List.map_reverse, List.sum_reverse]

/-- `G^τ ≥ 0`. -/
lemma lk_greenTau_nonneg (τ : V → ℝ) (x y : V) : 0 ≤ greenTau G d τ x y := by
  unfold greenTau
  exact Finset.sum_nonneg fun p _ => by positivity

/-- The weight `D(l) = d^{-(|l|-1)} e^{-Σ_{z∈l} τ_z}` of a path list. -/
def lkD (τ : V → ℝ) (l : List V) : ℝ :=
  ((d : ℝ)⁻¹) ^ (l.length - 1) * Real.exp (-(l.map τ).sum)

lemma lkD_nonneg (τ : V → ℝ) (l : List V) : 0 ≤ lkD d τ l := by
  unfold lkD; positivity

lemma lkD_cons (τ : V → ℝ) (x : V) {l : List V} (hl : l ≠ []) :
    lkD d τ (x :: l) = (d : ℝ)⁻¹ * Real.exp (-τ x) * lkD d τ l := by
  unfold lkD
  have hlen : (x :: l).length - 1 = (l.length - 1) + 1 := by
    have := List.length_pos_iff.2 hl
    simp only [List.length_cons]
    omega
  rw [hlen, pow_succ, List.map_cons, List.sum_cons, neg_add, Real.exp_add]
  ring

lemma lkD_single (τ : V → ℝ) (y : V) : lkD d τ [y] = Real.exp (-τ y) := by
  simp [lkD]

/-- Row sums of `G^τ` against `ρ` are sums over all live prefixes from `y`, weighted by `ρ` at the
head. -/
lemma lk_row_eq (τ ρ : V → ℝ) (y : V) :
    ∑ x, greenTau G d τ y x * ρ x = ∑ l ∈ liveSet G y, lkD d τ l * ρ (l.headD y) := by
  have h1 : ∀ x, greenTau G d τ y x * ρ x =
      ∑ l ∈ (liveSet G y).filter (fun l => l.headD y = x), lkD d τ l * ρ (l.headD y) := by
    intro x
    rw [lk_greenTau_symm, greenTau, Finset.sum_mul]
    have hF : ∀ p : G.Path x y,
        ((d : ℝ)⁻¹) ^ p.1.length * Real.exp (-(p.1.support.map τ).sum) * ρ x =
          (fun l : List V => lkD d τ l * ρ x) p.1.support := by
      intro p; simp [lkD, SimpleGraph.Walk.length_support]
    rw [Finset.sum_congr rfl fun p _ => hF p, lk_sum_path_eq_live G (fun l => lkD d τ l * ρ x) x y]
    have hfil : (liveSet G y).filter (fun l => l.head? = some x) =
        (liveSet G y).filter (fun l => l.headD y = x) := by
      ext l
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hl, hh⟩
        refine ⟨hl, ?_⟩
        cases l with
        | nil => simp at hh
        | cons a l => simpa using hh
      · rintro ⟨hl, hh⟩
        refine ⟨hl, ?_⟩
        cases l with
        | nil => simp [mem_liveSet, IsLive] at hl
        | cons a l => simpa using hh
    rw [hfil]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2]
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  exact Finset.sum_fiberwise (liveSet G y) (fun l => l.headD y) _

/-! ### Live-prefix facts -/

lemma lk_ne_nil {y : V} {l : List V} (hl : l ∈ liveSet G y) : l ≠ [] := by
  rintro rfl; simp [mem_liveSet, IsLive] at hl

lemma lk_tail_mem {y x : V} {l : List V} (hl : x :: l ∈ liveSet G y) (hne : l ≠ []) :
    l ∈ liveSet G y := by
  rw [mem_liveSet] at hl ⊢
  obtain ⟨h1, h2, h3⟩ := hl
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨?_, (List.nodup_cons.1 h2).2, (List.isChain_cons_cons.1 h3).2⟩
  simpa [List.getLast?_cons_cons] using h1

lemma lk_single_mem (y : V) : [y] ∈ liveSet G y := by
  rw [mem_liveSet]; simp [IsLive]

lemma lk_filter_short (y : V) :
    (liveSet G y).filter (fun l => ¬ 2 ≤ l.length) = {[y]} := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, h2⟩
    have hl' := (mem_liveSet G).1 hl
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · exact absurd rfl (lk_ne_nil G hl)
    · obtain ⟨h1, -, -⟩ := hl'
      simp at h1
      rw [h1]
    · simp at h2
  · rintro rfl
    exact ⟨lk_single_mem G y, by simp⟩

/-! ### Children count -/

/-- The extensions `x :: (a :: r)` of a live prefix `a :: r` inject (by the new head) into the
neighbours of `a` off `r`. -/
lemma lk_fiber_card {y a : V} {r : List V} :
    (((liveSet G y).filter (fun l => 2 ≤ l.length)).filter (fun l => l.tail = a :: r)).card ≤
      ((G.neighborFinset a).filter (fun x => x ∉ r)).card := by
  refine Finset.card_le_card_of_injOn (fun l => l.headD a) ?_ ?_
  · intro l hl
    have hl' := Finset.mem_coe.1 hl
    rw [Finset.mem_filter, Finset.mem_filter] at hl'
    obtain ⟨⟨hlS, -⟩, htl⟩ := hl'
    obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil (lk_ne_nil G hlS)
    simp only [List.tail_cons] at htl
    subst htl
    rw [mem_liveSet] at hlS
    obtain ⟨-, hnd, hch⟩ := hlS
    refine Finset.mem_coe.2 ?_
    simp only [List.headD_cons, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨(List.isChain_cons_cons.1 hch).1.symm, ?_⟩
    intro hx
    exact (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem a hx)
  · intro l₁ hl₁ l₂ hl₂ heq
    have hl₁' := Finset.mem_coe.1 hl₁
    have hl₂' := Finset.mem_coe.1 hl₂
    rw [Finset.mem_filter, Finset.mem_filter] at hl₁' hl₂'
    obtain ⟨⟨hS₁, -⟩, ht₁⟩ := hl₁'
    obtain ⟨⟨hS₂, -⟩, ht₂⟩ := hl₂'
    obtain ⟨x₁, s₁, rfl⟩ := List.exists_cons_of_ne_nil (lk_ne_nil G hS₁)
    obtain ⟨x₂, s₂, rfl⟩ := List.exists_cons_of_ne_nil (lk_ne_nil G hS₂)
    simp only [List.tail_cons] at ht₁ ht₂
    simp only [List.headD_cons] at heq
    rw [heq, ht₁, ht₂]

/-- At most `d+1` children (root). -/
lemma lk_nbr_card (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) (r : List V) :
    ((G.neighborFinset a).filter (fun x => x ∉ r)).card ≤ d + 1 := by
  calc _ ≤ (G.neighborFinset a).card := Finset.card_filter_le _ _
    _ = G.degree a := SimpleGraph.card_neighborFinset_eq_degree G a
    _ ≤ d + 1 := hdeg a

/-- At most `d` children off the root (the predecessor `b` is a neighbour on the path). -/
lemma lk_nbr_card' (hdeg : ∀ v, G.degree v ≤ d + 1) {a b : V} (hab : G.Adj a b) (r' : List V) :
    ((G.neighborFinset a).filter (fun x => x ∉ b :: r')).card ≤ d := by
  have hsub : (G.neighborFinset a).filter (fun x => x ∉ b :: r') ⊆ (G.neighborFinset a).erase b := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase]
    exact ⟨fun h => hx.2 (by simp [h]), hx.1⟩
  have hb : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b).2 hab
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hb, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have := hdeg a
  omega

/-- The children count, summed: `Σ_{|l|≥2} d⁻¹D(tail l) ≤ 2D([y]) + Σ_{|l|≥2} D(l)`. -/
lemma lk_count (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (τ : V → ℝ) (y : V) :
    ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), (d : ℝ)⁻¹ * lkD d τ l.tail ≤
      2 * lkD d τ [y] + ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), lkD d τ l := by
  have hmaps : ∀ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), l.tail ∈ liveSet G y := by
    intro l hl
    obtain ⟨hlS, hl2⟩ := Finset.mem_filter.1 hl
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil (lk_ne_nil G hlS)
    have hr : r ≠ [] := by rintro rfl; simp at hl2
    simpa using lk_tail_mem G hlS hr
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun l' => (d : ℝ)⁻¹ * lkD d τ l')]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hin : ∀ l' ∈ liveSet G y,
      ∑ l ∈ ((liveSet G y).filter (fun l => 2 ≤ l.length)).filter (fun l => l.tail = l'),
          (d : ℝ)⁻¹ * lkD d τ l' ≤
        (if 2 ≤ l'.length then 1 else 2) * lkD d τ l' := by
    intro l' hl'
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (lkD_nonneg d τ l')
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil (lk_ne_nil G hl')
    have hc := lk_fiber_card G (y := y) (a := a) (r := r)
    rw [← div_eq_mul_inv, div_le_iff₀ hdpos]
    split_ifs with h2
    · obtain ⟨b, r', rfl⟩ : ∃ b r', r = b :: r' := by
        cases r with
        | nil => simp at h2
        | cons b r' => exact ⟨b, r', rfl⟩
      have hab : G.Adj a b := (List.isChain_cons_cons.1 ((mem_liveSet G).1 hl').2.2).1
      have h3 := lk_nbr_card' G d hdeg hab r'
      have : ((((liveSet G y).filter (fun l => 2 ≤ l.length)).filter
          (fun l => l.tail = a :: b :: r')).card : ℝ) ≤ d := by exact_mod_cast hc.trans h3
      linarith
    · have h3 := lk_nbr_card G d hdeg a r
      have : ((((liveSet G y).filter (fun l => 2 ≤ l.length)).filter
          (fun l => l.tail = a :: r)).card : ℝ) ≤ d + 1 := by exact_mod_cast hc.trans h3
      linarith
  calc _ ≤ ∑ l' ∈ liveSet G y, (if 2 ≤ l'.length then 1 else 2) * lkD d τ l' :=
        Finset.sum_le_sum hin
    _ = 2 * lkD d τ [y] + ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), lkD d τ l := by
        rw [← Finset.sum_filter_add_sum_filter_not (liveSet G y) (fun l => 2 ≤ l.length),
          lk_filter_short, Finset.sum_singleton]
        have e : ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length),
            (if 2 ≤ l.length then (1 : ℝ) else 2) * lkD d τ l =
              ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), lkD d τ l :=
          Finset.sum_congr rfl fun l hl => by rw [if_pos (Finset.mem_filter.1 hl).2, one_mul]
        rw [e]
        simp only [List.length_singleton]
        norm_num
        ring

/-! ### The per-step discount decrement -/

/-- `u e^{−u} ≤ 1 − e^{−u}`. -/
lemma lk_ue_le (u : ℝ) : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
  have h1 := Real.add_one_le_exp u
  have h2 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 0 < Real.exp (-u) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_right h1 h3.le
  nlinarith

/-- `ρ_x D(x :: l) ≤ (2/t)(d⁻¹D(l) − D(x :: l))` when `ρ_x = (2/t)τ_x`. -/
lemma lk_step {t : ℝ} (ht : 0 < t) (τ ρ : V → ℝ) (x : V) (hρx : ρ x = 2 / t * τ x)
    {l : List V} (hl : l ≠ []) :
    ρ x * lkD d τ (x :: l) ≤ 2 / t * ((d : ℝ)⁻¹ * lkD d τ l - lkD d τ (x :: l)) := by
  rw [lkD_cons d τ x hl]
  have hD : 0 ≤ (d : ℝ)⁻¹ * lkD d τ l := mul_nonneg (by positivity) (lkD_nonneg d τ l)
  have hu := lk_ue_le (τ x)
  have h2t : 0 ≤ 2 / t := by positivity
  calc ρ x * ((d : ℝ)⁻¹ * Real.exp (-τ x) * lkD d τ l)
      = 2 / t * ((d : ℝ)⁻¹ * lkD d τ l) * (τ x * Real.exp (-τ x)) := by rw [hρx]; ring
    _ ≤ 2 / t * ((d : ℝ)⁻¹ * lkD d τ l) * (1 - Real.exp (-τ x)) :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg h2t hD)
    _ = _ := by ring

/-! ### (a): the row bound -/

/-- **(a)** `Σ_x G^{tρ/2}(y,x) ρ_x ≤ 6/t`. -/
lemma lk_row_bound (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (ρ : V → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (t : ℝ) (ht : 0 < t) (y : V) :
    ∑ x, greenTau G d (fun z => t * ρ z / 2) y x * ρ x ≤ 6 / t := by
  set τ : V → ℝ := fun z => t * ρ z / 2 with hτdef
  have hρτ : ∀ x, ρ x = 2 / t * τ x := by
    intro x; simp only [hτdef]; field_simp
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => by simp only [hτdef]; have := hρ x; positivity
  rw [lk_row_eq, ← Finset.sum_filter_add_sum_filter_not (liveSet G y) (fun l => 2 ≤ l.length),
    lk_filter_short, Finset.sum_singleton]
  have hA : ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), lkD d τ l * ρ (l.headD y) ≤
      ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length),
        2 / t * ((d : ℝ)⁻¹ * lkD d τ l.tail - lkD d τ l) := by
    refine Finset.sum_le_sum fun l hl => ?_
    obtain ⟨hlS, hl2⟩ := Finset.mem_filter.1 hl
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil (lk_ne_nil G hlS)
    have hr : r ≠ [] := by rintro rfl; simp at hl2
    simp only [List.headD_cons, List.tail_cons]
    rw [mul_comm]
    exact lk_step d ht τ ρ x (hρτ x) hr
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hA
  have hB := lk_count G d hd hdeg τ y
  have hDy : lkD d τ [y] ≤ 1 := by
    rw [lkD_single]; exact Real.exp_le_one_iff.2 (by linarith [hτ0 y])
  have hy : lkD d τ [y] * ρ ([y].headD y) ≤ 2 / t := by
    rw [lkD_single, List.headD_cons, hρτ y]
    have hu := lk_ue_le (τ y)
    have hpos : 0 < Real.exp (-τ y) := Real.exp_pos _
    have h2t : 0 ≤ 2 / t := by positivity
    calc Real.exp (-τ y) * (2 / t * τ y) = 2 / t * (τ y * Real.exp (-τ y)) := by ring
      _ ≤ 2 / t * 1 := mul_le_mul_of_nonneg_left (by linarith) h2t
      _ = 2 / t := mul_one _
  have h2t : 0 ≤ 2 / t := by positivity
  calc _ ≤ 2 / t * (∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length),
          (d : ℝ)⁻¹ * lkD d τ l.tail -
        ∑ l ∈ (liveSet G y).filter (fun l => 2 ≤ l.length), lkD d τ l) + 2 / t :=
        add_le_add hA hy
    _ ≤ 2 / t * 2 + 2 / t := by
        gcongr
        linarith
    _ = 6 / t := by ring

/-! ### (b): the weighted Schur test -/

/-- Pointwise AM–GM with the weight `√ρ` on `{ρ > 0}`. -/
lemma lk_schur_pt {K a b hy hz : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hya : a = 0 → hy = 0) (hzb : b = 0 → hz = 0) :
    hy * K * hz ≤
      ((if a = 0 then 0 else hy ^ 2 / a) * (K * b) +
        (if b = 0 then 0 else hz ^ 2 / b) * (K * a)) / 2 := by
  by_cases ha0 : a = 0
  · rw [hya ha0]; simp [ha0]
  by_cases hb0 : b = 0
  · rw [hzb hb0]; simp [hb0]
  rw [if_neg ha0, if_neg hb0]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have e1 : hy ^ 2 / a * b + hz ^ 2 / b * a - 2 * (hy * hz) = (hy * b - hz * a) ^ 2 / (a * b) := by
    field_simp; ring
  have e2 : 0 ≤ (hy * b - hz * a) ^ 2 / (a * b) := by positivity
  have key : 2 * (hy * hz) ≤ hy ^ 2 / a * b + hz ^ 2 / b * a := by linarith
  have e3 : (hy ^ 2 / a * (K * b) + hz ^ 2 / b * (K * a)) / 2 =
      K * (hy ^ 2 / a * b + hz ^ 2 / b * a) / 2 := by ring
  rw [e3]
  have := mul_le_mul_of_nonneg_left key hK
  nlinarith

/-- **(b)** from (a): the Schur test for a symmetric nonnegative kernel with row bound `C/t`
against `ρ`. -/
lemma lk_quad_bound (C t : ℝ) (K : V → V → ℝ) (hK0 : ∀ y z, 0 ≤ K y z)
    (hKs : ∀ y z, K y z = K z y) (ρ : V → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (hrow : ∀ y, ∑ x, K y x * ρ x ≤ C / t) (h : V → ℝ) (hh : ∀ x, ρ x = 0 → h x = 0) :
    ∑ y, ∑ z, h y * K y z * h z ≤ C / t * ∑ x, (if ρ x = 0 then 0 else h x ^ 2 / ρ x) := by
  set Q : V → ℝ := fun x => if ρ x = 0 then 0 else h x ^ 2 / ρ x with hQdef
  have hQ : ∀ x, 0 ≤ Q x := fun x => by
    simp only [hQdef]
    split_ifs
    · exact le_refl _
    · exact div_nonneg (sq_nonneg _) (hρ x)
  have hpt : ∀ y z, h y * K y z * h z ≤ (Q y * (K y z * ρ z) + Q z * (K z y * ρ y)) / 2 := by
    intro y z
    rw [hKs z y]
    exact lk_schur_pt (hK0 y z) (hρ y) (hρ z) (hh y) (hh z)
  have h1 : ∑ y, ∑ z, Q y * (K y z * ρ z) ≤ ∑ y, Q y * (C / t) :=
    Finset.sum_le_sum fun y _ => by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow y) (hQ y)
  have h2 : ∑ y, ∑ z, Q z * (K z y * ρ y) ≤ ∑ y, Q y * (C / t) := by
    rw [Finset.sum_comm]; exact h1
  calc ∑ y, ∑ z, h y * K y z * h z
      ≤ ∑ y, ∑ z, (Q y * (K y z * ρ z) + Q z * (K z y * ρ y)) / 2 :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hpt y z
    _ = (∑ y, ∑ z, Q y * (K y z * ρ z) + ∑ y, ∑ z, Q z * (K z y * ρ y)) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (∑ y, Q y * (C / t) + ∑ y, Q y * (C / t)) / 2 := by linarith
    _ = C / t * ∑ x, Q x := by rw [← Finset.sum_mul]; ring

end latekerpaths

/-! ## [LATE-KER] -/

/-- **[LATE-KER]** (positive.md §5: "With `S=G^{tρ/2}` in the simple path notation … In fact
`Sρ ≤ C/t` by summing the per-step discount decrements, using `ue^{−u} ≤ 1−e^{−u}`. The same bound
holds for the norm of `√ρS√ρ` by the Schur test."). Proved with `C = 6`. -/
theorem late_ker_proof {d : ℕ} (hd : 2 ≤ d) : PosLateKerStmt d := by
  refine ⟨6, by norm_num, ?_⟩
  intro V _ _ G _ hdeg ρ hρ t ht
  have hrow : ∀ y : V, ∑ x, greenTau G d (fun z => t * ρ z / 2) y x * ρ x ≤ 6 / t :=
    fun y => lk_row_bound G d (by omega) hdeg ρ hρ t ht y
  refine ⟨hrow, ?_⟩
  intro h hh
  exact lk_quad_bound 6 t _ (lk_greenTau_nonneg G d _) (lk_greenTau_symm G d _) ρ hρ hrow h hh

end CritFPTAS.SCPositive
