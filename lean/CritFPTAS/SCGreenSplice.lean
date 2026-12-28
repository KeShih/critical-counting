import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN, GREEN-AUX part 1: splice, neighbour comparison, subgraphs, `Gm ≤ C`

Design report: `formalization/reports/SCGREEN-design.md` (node ids in brackets).

Sources (quoted in the docstrings):
* `proof/clocks.md` line 14 (splice, neighbour comparison), line 49 (`Gm ≤ C`);
* `proof/transport.md` line 55 ("A retained path of length `k` has at most `j+1` choices of the
  splice along it") and line 120 (second path length at most `C R₀(z)`);
* `proof/energy.md` line 3 (`m(x) = 1 - deg(x)/Δ`).

Formal inputs reused (exact names): `Walks.green_square_sum` (bubble), `Walks.greenFn_symm`,
`Walks.greenFn_self`, `Walks.greenFn_eq_pl`, `Walks.gw`, `Walks.sum_path_eq_sum_live`,
`Walks.splice_sq` (pattern for [GA-SPLICE]), `Walks.visit_eq_green`, `Walks.sum_disp`,
`Walks.disp_ge_backs` (pattern for [GA-MISS-DISP]).

## Faithfulness

* The graph is an arbitrary finite simple graph; `B` is any bound on the squared Green rows
  (`max_x Σ_y G(x,y)² ≤ B`, the bubble (C1)). The uniform forms take `B` from
  `green_square_sum`, so their constants depend only on `d` and are chosen before the graph.
* The splice is stated with **both** length cutoffs (`G_{≤w} G_{≤h} ≤ (min(w,h)+1) B G_{≤w+h}`);
  `GG_{≤h} ≤ (h+1) B G` (clocks.md) is the case `w ≥ |V|` (`splice_green_le`), and the exact-length
  products `G_j G_l` of transport.md are dominated by `G_{≤j} G_{≤l}`.
* Neighbour comparison: `G_{≤h}(x,y) ≤ (d + √B) G_{≤h+1}(x',y)` for adjacent `x, x'` (a bounded
  increase `+1` of the cutoff); both orientations by `greenLe_symm`; iterated along a walk of
  length `r` with factor `(d+√B)^r` and cutoff `+r` ("a fixed neighborhood with constants depending
  on its radius", clocks.md line 36).
* Subgraphs: `G^H ≤ G` termwise for `H ≤ G` (the exterior `H = G - P` of clocks.md §1 is a
  subgraph on the same vertex type), so every bound above holds in `H` with the constant of `G`.

**Layout since the statement review (v2).** This module is sorry-free. The open node [GA-SPLICE]
`splice_le` and its corollaries `splice_green_le`, `splice_bound` moved verbatim (statements
unchanged; `splice_bound` made universe polymorphic) to `SCGreenNodes.lean`, so that provers can
import every proved lemma here without importing a `sorry`.
-/

set_option linter.unusedSectionVars false

universe u

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `G_{≤h}` as a sum over path lists (the list form used by `WalksCycleB`). -/
lemma greenLe_eq_gw (d h : ℕ) (x y : V) : greenLe G d h x y = gw G d (· ≤ h) x y := by
  unfold greenLe gw
  rw [Finset.sum_filter, Finset.sum_filter]
  exact sum_path_eq_sum_live G (fun n => if n ≤ h then ((d : ℝ)⁻¹) ^ n else 0) x y

/-- `G(x,x') ≤ √B`: one entry is at most the Euclidean norm of its row. -/
lemma greenFn_le_sqrt {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (x x' : V) :
    greenFn G d x x' ≤ Real.sqrt B := by
  have h1 : greenFn G d x x' ^ 2 ≤ B :=
    le_trans (Finset.single_le_sum (f := fun y => greenFn G d x y ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ x')) (hB x)
  exact Real.le_sqrt_of_sq_le h1

/-! ### [GA-NBR] -/

/-- **[GA-NBR] Neighbour comparison.**
clocks.md line 14: "The same reasoning gives comparison of Green entries at neighbors, with a
bounded increase of length cutoffs. For example prepend the edge to a path avoiding the new start;
if the path already visits that start, its prefix has bounded total weight by (C1). We will use both
orientations."
Paths `x → y` avoiding `x'` become paths `x' → y` one step longer (factor `d`); a path through `x'`
splits at `x'` into a path `x → x'` (total weight `G(x,x') ≤ √B`) and a path `x' → y`. -/
theorem nbr_le (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) {x x' : V}
    (hxx' : G.Adj x x') (h : ℕ) (y : V) :
    greenLe G d h x y ≤ ((d : ℝ) + Real.sqrt B) * greenLe G d (h + 1) x' y := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [greenLe_eq_gw, greenLe_eq_gw]
  unfold gw
  set S := (pl G x y).filter (fun l => l.length - 1 ≤ h)
  set T := (pl G x' y).filter (fun l => l.length - 1 ≤ h + 1)
  set T0 := (pl G x' y).filter (fun l => l.length - 1 ≤ h)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => x' ∈ l)]
  -- part A: paths avoiding x'
  have hA : ∑ l ∈ S.filter (fun l => ¬ x' ∈ l), wd d l ≤ (d : ℝ) * ∑ m ∈ T, wd d m := by
    rw [Finset.mul_sum]
    refine sum_le_of_inj (fun l => x' :: l) (fun m _ => mul_nonneg hd0.le (wd_nonneg d m)) ?_ ?_ ?_
    · intro l hl
      simp only [S, Finset.mem_filter, mem_pl] at hl
      obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩ := hl
      have hne : l ≠ [] := ne_nil_of_head h1
      simp only [T, Finset.mem_filter, mem_pl]
      refine ⟨⟨rfl, ?_, List.nodup_cons.2 ⟨h6, h3⟩, ?_⟩, ?_⟩
      · cases l with
        | nil => exact absurd rfl hne
        | cons a l' => rw [List.getLast?_cons_cons]; exact h2
      · rw [List.isChain_cons]
        refine ⟨fun z hz => ?_, h4⟩
        rw [h1] at hz
        cases hz
        exact hxx'.symm
      · simp only [List.length_cons]
        have := List.length_pos_iff.2 hne
        omega
    · intro l _ l' _ hll
      exact List.cons_injective hll
    · intro l hl
      simp only [S, Finset.mem_filter, mem_pl] at hl
      have hne : l ≠ [] := ne_nil_of_head hl.1.1.1
      have hlen := List.length_pos_iff.2 hne
      unfold wd
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [show l.length = (l.length - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
      field_simp
      exact le_rfl
  -- part B: paths through x'
  have hB' : ∑ l ∈ S.filter (fun l => x' ∈ l), wd d l ≤
      greenFn G d x x' * ∑ m ∈ T0, wd d m := by
    rw [greenFn_eq_pl, Finset.sum_mul_sum, ← Finset.sum_product']
    refine sum_le_of_inj (fun l => (l.take (l.idxOf x' + 1), l.drop (l.idxOf x')))
      (fun pq _ => mul_nonneg (wd_nonneg d pq.1) (wd_nonneg d pq.2)) ?_ ?_ ?_
    · intro l hl
      simp only [S, Finset.mem_filter, mem_pl] at hl
      obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩ := hl
      have hi : l.idxOf x' < l.length := List.idxOf_lt_length_iff.2 h6
      have hxi : l[l.idxOf x'] = x' := List.getElem_idxOf hi
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [mem_pl]
        refine ⟨by rw [List.head?_take, if_neg (by omega)]; exact h1, ?_,
          h3.sublist (List.take_sublist _ _), h4.take _⟩
        rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
          List.getElem?_eq_getElem hi, hxi]
        rfl
      · simp only [T0, Finset.mem_filter, mem_pl]
        refine ⟨⟨head_drop_idx h6, ?_, h3.sublist (List.drop_sublist _ _), h4.drop _⟩, ?_⟩
        · rw [List.getLast?_drop, if_neg (by omega)]; exact h2
        · rw [List.length_drop]; omega
    · intro l hl l' hl' hll
      simp only [Prod.mk.injEq] at hll
      have e : ∀ m : List V, x' ∈ m →
          m = m.take (m.idxOf x' + 1) ++ (m.drop (m.idxOf x')).tail := by
        intro m hm
        rw [List.tail_drop, List.take_append_drop]
      have hl6 := (Finset.mem_filter.1 hl).2
      have hl6' := (Finset.mem_filter.1 hl').2
      rw [e l hl6, e l' hl6', hll.1, hll.2]
    · intro l hl
      simp only [S, Finset.mem_filter, mem_pl] at hl
      have h6 := hl.2
      have hi : l.idxOf x' < l.length := List.idxOf_lt_length_iff.2 h6
      unfold wd
      rw [List.length_take, List.length_drop, min_eq_left (by omega), ← pow_add]
      apply le_of_eq
      congr 1
      omega
  have hG : greenFn G d x x' ≤ Real.sqrt B := greenFn_le_sqrt hB x x'
  have hT0 : ∑ m ∈ T0, wd d m ≤ ∑ m ∈ T, wd d m :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun _ _ hp => by omega) fun m _ _ => wd_nonneg d m
  have hT0n : 0 ≤ ∑ m ∈ T0, wd d m := Finset.sum_nonneg fun m _ => wd_nonneg d m
  have hTn : 0 ≤ ∑ m ∈ T, wd d m := Finset.sum_nonneg fun m _ => wd_nonneg d m
  have hBn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have h1 : greenFn G d x x' * ∑ m ∈ T0, wd d m ≤ Real.sqrt B * ∑ m ∈ T, wd d m :=
    mul_le_mul hG hT0 hT0n hBn
  nlinarith

/-- Neighbour comparison for the full Green function: `G(x,y) ≤ (d + √B) G(x',y)`. -/
theorem nbr_green_le (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) {x x' : V}
    (hxx' : G.Adj x x') (y : V) :
    greenFn G d x y ≤ ((d : ℝ) + Real.sqrt B) * greenFn G d x' y := by
  have h := nbr_le hd hB hxx' (Fintype.card V) y
  rwa [greenLe_of_card_le G d (le_refl _), greenLe_of_card_le G d (Nat.le_succ _)] at h

/-- Neighbour comparison iterated along a walk of length `r`: factor `(d + √B)^r`, cutoff `+r`. -/
theorem nbr_walk_le (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) :
    ∀ {x x' : V} (p : G.Walk x x') (h : ℕ) (y : V),
      greenLe G d h x y ≤ ((d : ℝ) + Real.sqrt B) ^ p.length * greenLe G d (h + p.length) x' y
  | _, _, .nil, h, y => by simp
  | _, _, .cons hxz p, h, y => by
    have hc0 : 0 ≤ (d : ℝ) + Real.sqrt B := by positivity
    have h1 := nbr_le hd hB hxz h y
    have h2 := nbr_walk_le hd hB p (h + 1) y
    rw [Walk.length_cons, pow_succ, show h + (p.length + 1) = h + 1 + p.length by omega]
    calc greenLe G d h _ y ≤ ((d : ℝ) + Real.sqrt B) * greenLe G d (h + 1) _ y := h1
      _ ≤ ((d : ℝ) + Real.sqrt B) * (((d : ℝ) + Real.sqrt B) ^ p.length *
            greenLe G d (h + 1 + p.length) _ y) := mul_le_mul_of_nonneg_left h2 hc0
      _ = _ := by ring

/-! ### [GA-MONO] -/

/-- **[GA-MONO] Subgraphs.** For `H ≤ G` on the same vertex type, `G^H_{≤h} ≤ G_{≤h}` termwise
(a simple path of `H` is a simple path of `G` of the same length; clocks.md §1 "A superscript
indicates restriction to a subgraph"). -/
theorem greenLe_mono_graph {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (h : ℕ)
    (x y : V) : greenLe H d h x y ≤ greenLe G d h x y := by
  unfold greenLe
  rw [Finset.sum_filter, Finset.sum_filter]
  let f : H.Path x y → G.Path x y := fun p => ⟨p.1.mapLe hHG, (Walk.isPath_mapLe hHG).2 p.2⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have h1 : (p.1.mapLe hHG) = (q.1.mapLe hHG) := congrArg Subtype.val hpq
    exact Subtype.ext (Walk.map_injective_of_injective Function.injective_id _ _ h1)
  calc ∑ p : H.Path x y, (if p.1.length ≤ h then ((d : ℝ)⁻¹) ^ p.1.length else 0)
      = ∑ q ∈ (Finset.univ.image f),
          (if q.1.length ≤ h then ((d : ℝ)⁻¹) ^ q.1.length else 0) := by
        rw [Finset.sum_image (fun p _ q _ hpq => hf hpq)]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [f]
    _ ≤ ∑ q : G.Path x y, (if q.1.length ≤ h then ((d : ℝ)⁻¹) ^ q.1.length else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun q _ _ => by split_ifs <;> positivity

/-- **[GA-MONO]** for the full Green function. -/
theorem greenFn_mono_graph {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (x y : V) :
    greenFn H d x y ≤ greenFn G d x y := by
  have h := greenLe_mono_graph (d := d) hHG (Fintype.card V) x y
  rwa [greenLe_of_card_le H d (le_refl _), greenLe_of_card_le G d (le_refl _)] at h

/-! ### [GA-MISS] -/

/-- **[GA-MISS-DISP] The stopped walk dies at a missing slot with probability `m(x)·(d+1)/d` from
each non-initial live prefix with head `x`.**
A display `l` with head `x` (`|l| ≥ 2`) stops with probability at least `π(l)·(d+1-deg x)/d`: among
the `d` nonreverse slots at `x` at most `deg x - 1` hold a neighbour, so at least
`d + 1 - deg x = (d+1)·m(x)` are missing (clocks.md line 7, "a uniform first slot among `d+1`, with
padding"; the analogue of `disp_ge_backs` for missing slots). -/
theorem disp_ge_miss (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {a x : V} {l : List V}
    (hl : IsLive G a l) (hx : l.head? = some x) (h2 : 2 ≤ l.length) :
    liveWt d l * (((d : ℝ) + 1) * missFrac G d x / d) ≤ disp G d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match l, hl, hx, h2 with
  | [], _, _, h2 => simp at h2
  | [_], _, _, h2 => simp at h2
  | h :: h' :: rest, hl, hx, _ =>
    have hxh : h = x := by simpa using hx
    subst hxh
    have hadj : G.Adj h h' := (List.isChain_cons_cons.1 hl.2.2).1
    have hfr : freshNbrs G (h :: h' :: rest) =
        (G.neighborFinset h).filter (fun u => u ∉ h :: h' :: rest) := rfl
    have hsub : freshNbrs G (h :: h' :: rest) ⊆ (G.neighborFinset h).erase h' := by
      intro u hu
      rw [hfr] at hu
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, List.mem_cons, not_or] at hu
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hu.2.2.1, hu.1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj),
      SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hdeg1 : 1 ≤ G.degree h := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨h', (SimpleGraph.mem_neighborFinset _ _ _).2 hadj⟩
    have hcd : ((freshNbrs G (h :: h' :: rest)).card : ℝ) + 1 ≤ G.degree h := by
      exact_mod_cast (by omega : (freshNbrs G (h :: h' :: rest)).card + 1 ≤ G.degree h)
    have hw : ∀ u, liveWt d (u :: h :: h' :: rest) = liveWt d (h :: h' :: rest) / d :=
      fun u => liveWt_cons_cons_cons d u h h' rest
    unfold disp missFrac
    simp only [hw, Finset.sum_const, nsmul_eq_mul]
    have h0 := liveWt_nonneg d (h :: h' :: rest)
    have e1 : ((d : ℝ) + 1) * (1 - (G.degree h : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) + 1 - G.degree h := by
      field_simp
    rw [e1, show liveWt d (h :: h' :: rest) * (((d : ℝ) + 1 - G.degree h) / d) =
      (liveWt d (h :: h' :: rest) * ((d : ℝ) + 1 - G.degree h)) / d by ring, div_le_iff₀ hd0]
    have e : (liveWt d (h :: h' :: rest) - ((freshNbrs G (h :: h' :: rest)).card : ℝ) *
        (liveWt d (h :: h' :: rest) / d)) * d =
        liveWt d (h :: h' :: rest) * d - (freshNbrs G (h :: h' :: rest)).card *
          liveWt d (h :: h' :: rest) := by field_simp
    rw [e]; nlinarith

/-- **[GA-MISS-OFF]** `Σ_{y ≠ a} G(a,y) m(y) ≤ 1`: the events "stop at a missing slot from the
prefix `l`" are disjoint subevents of `{display = l}` (`disp_ge_miss`, `sum_disp`), and the
visit probabilities are `h_a(y) = d G(a,y)/(d+1)` (`visit_eq_green`). -/
theorem green_miss_off_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∑ y ∈ univ.erase a, greenFn G d a y * missFrac G d y ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set f : V → ℝ := fun y => if y = a then 0 else ((d : ℝ) + 1) * missFrac G d y / d with hf
  have e1 : ∑ y ∈ univ.erase a, greenFn G d a y * missFrac G d y = ∑ y, visit G d a y * f y := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    simp only [hf, if_pos rfl, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hya : y ≠ a := Finset.ne_of_mem_erase hy
    rw [if_neg hya, visit_eq_green G d hd hya]
    field_simp
  rw [e1, ← sum_live_eq_visit]
  calc ∑ l ∈ liveSet G a, liveWt d l * f (l.headD a) ≤ ∑ l ∈ liveSet G a, disp G d l := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' := (mem_liveSet G).1 hl
        match l, hl, hl' with
        | [], _, hl' => exact absurd hl'.1 (by simp)
        | [z], hl, hl' =>
          have hz : z = a := by have := hl'.1; simpa using this
          subst hz
          simp only [List.headD_cons, hf, if_pos rfl, mul_zero]
          exact disp_nonneg z hd hdeg hl
        | x :: y :: rest, _, hl' =>
          have hxa : x ≠ a := by
            intro hxa
            have hlast : (y :: rest).getLast? = some a := by
              have := hl'.1; rwa [List.getLast?_cons_cons] at this
            have hmem : a ∈ y :: rest := List.mem_of_getLast? hlast
            exact (List.nodup_cons.1 hl'.2.1).1 (hxa ▸ hmem)
          simp only [List.headD_cons, hf, if_neg hxa]
          exact disp_ge_miss hd hdeg hl' rfl (by simp)
    _ = 1 := sum_disp a

/-- **[GA-MISS] `Gm ≤ C`** (clocks.md line 49: "a failure is a missing slot or a first return to a
visited site, so `b_h ≤ C G_{≤h}(m+D)` where `m` is the fraction of missing slots. Counting the
first missing step gives `Gm ≤ C`."), with the explicit constant `C = 2` (`G(a,a) = 1`). -/
theorem green_miss_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    ∑ y, greenFn G d a y * missFrac G d y ≤ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), greenFn_self, one_mul]
  have h1 := green_miss_off_le hd hdeg a
  have h2 := missFrac_le_one G d a
  linarith

end

/-! ### Uniform constants (constants chosen before the graph) -/

/-- **[T-NBR]** `∃ C_d`, for every graph of maximum degree `≤ d+1` and adjacent `x, x'`:
`G_{≤h}(x,y) ≤ C G_{≤h+1}(x',y)` (and `G(y,x) ≤ C G(y,x')` by `greenLe_symm`). -/
theorem nbr_bound {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (x x' : V), G.Adj x x' → ∀ (h : ℕ) (y : V),
        greenLe G d h x y ≤ C * greenLe G d (h + 1) x' y := by
  obtain ⟨B, hB⟩ := green_square_sum.{u} d hd
  refine ⟨(d : ℝ) + Real.sqrt B, by positivity, fun V _ _ G _ hdeg x x' hxx' h y => ?_⟩
  exact nbr_le (by omega) (hB V G hdeg) hxx' h y

end SCGreen
end CritFPTAS
