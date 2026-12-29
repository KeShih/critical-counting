import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCPathCountBasic

/-!
# PATHCOUNT-N1, node [N1LB] `n1_leaf_disc`: proof (no node hypotheses)

Design report: `formalization/reports/SCTRANSPORT-design.md` §14 (parallel round 1). Source: W-M
Lemma N1L, third display (`reports/WM-prescribed.md` §6.2): "`Σ_{a≠b, not both core}
e^{-η h(a,b)} T_{ab} ≤ C_{d,η}[|Deg| + Σ_{i≠j} q^{|i-j|} T^{cc}_{ij} + Σ_i D(v_i)]`".

The frozen statement is `N1LBStmt d` (`SCPathCountStmts.lean`, sha256 `301f4dcf…`), equal by `rfl`
to `type_of% (@n1_leaf_disc d hd)` of `SCPathCountNodes.lean:89` (sha256 `80ab0201…`). The node's
`may_assume` list is empty, so `n1_leaf_disc_proof` has no hypothesis besides `2 ≤ d`.

Route (simpler than W-M's; it does not use the degenerate count `|Deg|`, so the `L_{j,1}, L_{j,2}`
terms of the frozen right side enter only as nonnegative extras):
* **One-leaf reduction** `leaf_red`. For a leaf `a = (i, y)` (`y ∼ X_i`, `y ≠ X_{i±1}`) and any
  label `b ≠ a`, `T_{ab} ≤ (d+1) T_{(i,core) b} + 2 G_{[2,∞)}(y, X_i)`. A non-natural simple path
  `π` from `y`:
  - avoids `X_i`: then `X_i :: π` is a non-natural path of `((i,core), b)`, weight factor `d`; the
    natural route is excluded because its second vertex is `X_{i±1}` or `img b`
    (`cons_ne_natRoute`);
  - has `X_i` second: then `π.tail` is a non-natural path of `((i,core), b)`, weight factor `d⁻¹`;
  - meets `X_i` at position `k ≥ 2`: it splits there into a piece `y → X_i` of length `≥ 2` and a
    simple path `X_i → img b`, and `G(X_i, ·) ≤ (d+1)/d ≤ 2` (`green_le_visit`, `visit_le_one`).
  Degenerate leaves (chords, shared images) need no separate count: their coincidences are core
  alternatives of length `≤ 2` with the same lag.
* `T` is symmetric (`Ttot_symm`), so core–leaf weights reduce at the leaf (`wt_core_leaf`); the core
  diagonal vanishes (`Ttot_core_self`).
* Summation: at most `d+1` leaves per attachment (`sum_leaf_fst_le`), the lag discount is summable
  (`Σ_j e^{-η|i-j|} ≤ Q_η := Σ_{k∈ℤ} e^{-η|k|}`, `disc_sum_le`), and
  `Σ_{y∼x} G_{[2,∞)}(y,x) = 2d·D(x)` (definition of `cycleSum`, `sum_gtL_le`).
  With `M = 1 + (d+1)²`: `pairDisc ≤ M² corePairDisc + (4dM + 4d(d+2)) Q_η Σ_P D`, so
  `C = M² + 4dMQ_η + 4d(d+2)Q_η` (depends on `d, η` only).

This module is sorry-free; `#print axioms` gives the standard axioms only. AI work, not
human-reviewed.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

namespace N1LBAux

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### Backbone segments and natural routes -/

omit [Fintype V] [DecidableEq V] in
lemma toList_reverse (o : Option V) : o.toList.reverse = o.toList := by
  cases o <;> rfl

omit [Fintype V] [DecidableEq V] in
lemma reverse_of_length_le_one {l : List V} (h : l.length ≤ 1) : l.reverse = l := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

omit [Fintype V] [DecidableEq V] in
lemma seg_swap (P : List V) (i j : ℕ) : seg P j i = (seg P i j).reverse := by
  unfold seg
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (by omega), if_pos h.le]
  · rw [if_pos le_rfl, reverse_of_length_le_one]
    simp
  · rw [if_pos h.le, if_neg (by omega), List.reverse_reverse]

omit [Fintype V] [DecidableEq V] in
lemma natRoute_swap (P : List V) (a b : Label V) :
    natRoute P b a = (natRoute P a b).reverse := by
  unfold natRoute
  rw [seg_swap P a.1 b.1]
  simp only [List.reverse_append, toList_reverse, List.append_assoc]

omit [Fintype V] [DecidableEq V] in
lemma drop_eq_cons {P : List V} {i : ℕ} {x : V} (hx : P[i]? = some x) :
    P.drop i = x :: P.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact List.drop_eq_getElem_cons hi

omit [Fintype V] [DecidableEq V] in
lemma seg_self {P : List V} {i : ℕ} {x : V} (hx : P[i]? = some x) : seg P i i = [x] := by
  unfold seg
  rw [if_pos le_rfl, show i + 1 - i = 0 + 1 by omega, drop_eq_cons hx, List.take_succ_cons]
  simp

omit [Fintype V] [DecidableEq V] in
lemma seg_cons_lt {P : List V} {i j : ℕ} {x : V} (h : i < j) (hx : P[i]? = some x) :
    seg P i j = x :: seg P (i + 1) j := by
  unfold seg
  rw [if_pos h.le, if_pos (by omega : i + 1 ≤ j), drop_eq_cons hx,
    show j + 1 - i = (j + 1 - (i + 1)) + 1 by omega, List.take_succ_cons]

omit [Fintype V] [DecidableEq V] in
lemma seg_snoc {P : List V} {i j : ℕ} {x : V} (h : j < i) (hx : P[i]? = some x) :
    seg P j i = seg P j (i - 1) ++ [x] := by
  unfold seg
  rw [if_pos h.le, if_pos (by omega : j ≤ i - 1), show i + 1 - j = (i - 1 + 1 - j) + 1 by omega,
    List.take_add_one, List.getElem?_drop, show j + (i - 1 + 1 - j) = i by omega, hx]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma seg_cons_gt {P : List V} {i j : ℕ} {x : V} (h : j < i) (hx : P[i]? = some x) :
    seg P i j = x :: seg P (i - 1) j := by
  rw [seg_swap P j i, seg_snoc h hx, List.reverse_append, seg_swap P (i - 1) j,
    List.reverse_reverse]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma seg_head {P : List V} {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    (seg P i j).head? = P[i]? := by
  have hx : P[i]? = some P[i] := List.getElem?_eq_getElem hi
  rcases lt_trichotomy i j with h | rfl | h
  · rw [seg_cons_lt h hx, hx]; rfl
  · rw [seg_self hx, hx]; rfl
  · rw [seg_cons_gt h hx, hx]; rfl

/-! ### `T_{ab}`: unfolding, symmetry, the core diagonal -/

lemma Ttot_of_img {P : List V} {a b : Label V} {u v : V} (ha : img P a = some u)
    (hb : img P b = some v) :
    Ttot G d P a b = ∑ π ∈ (pl G u v).filter (fun π => π ≠ natRoute P a b), wd d π := by
  unfold Ttot
  rw [ha, hb]

lemma Ttot_of_none_right {P : List V} {a b : Label V} (hb : img P b = none) :
    Ttot G d P a b = 0 := by
  unfold Ttot
  rw [hb]
  rcases img P a <;> rfl

lemma Ttot_of_none_left {P : List V} {a b : Label V} (ha : img P a = none) :
    Ttot G d P a b = 0 := by
  unfold Ttot
  rw [ha]

lemma Ttot_symm (P : List V) (a b : Label V) : Ttot G d P a b = Ttot G d P b a := by
  rcases ha : img P a with _ | u
  · rw [Ttot_of_none_left ha, Ttot_of_none_right ha]
  rcases hb : img P b with _ | v
  · rw [Ttot_of_none_right hb, Ttot_of_none_left hb]
  rw [Ttot_of_img ha hb, Ttot_of_img hb ha]
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter] at hπ ⊢
    refine ⟨pl_reverse hπ.1, ?_⟩
    rw [natRoute_swap]
    exact fun h => hπ.2 (List.reverse_injective h)
  · intro π hπ
    simp only [Finset.mem_filter] at hπ ⊢
    refine ⟨pl_reverse hπ.1, ?_⟩
    rw [natRoute_swap P b a]
    exact fun h => hπ.2 (List.reverse_injective h)
  · intro π _; exact List.reverse_reverse π
  · intro π _; exact List.reverse_reverse π
  · intro π _; simp [wd]

lemma eq_singleton_of_mem_pl_self {x : V} {π : List V} (h : π ∈ pl G x x) : π = [x] := by
  rw [mem_pl] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  rcases π with _ | ⟨z, t⟩
  · simp at h1
  · simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rcases t with _ | ⟨w, s⟩
    · rfl
    · exfalso
      have hlast : (z :: w :: s).getLast (by simp) = z := by
        rw [List.getLast?_eq_some_getLast (by simp)] at h2
        simpa using h2
      have hmem : (z :: w :: s).getLast (by simp) ∈ w :: s := by
        rw [List.getLast_cons (by simp)]
        exact List.getLast_mem _
      rw [hlast] at hmem
      exact (List.nodup_cons.1 h3).1 hmem

lemma Ttot_core_self (P : List V) (i : ℕ) : Ttot G d P (i, none) (i, none) = 0 := by
  rcases hx : img P (i, none) with _ | x
  · exact Ttot_of_none_left hx
  rw [Ttot_of_img hx hx]
  refine Finset.sum_eq_zero fun π hπ => ?_
  exfalso
  obtain ⟨hπ1, hπ2⟩ := Finset.mem_filter.1 hπ
  apply hπ2
  have hx' : P[i]? = some x := hx
  rw [eq_singleton_of_mem_pl_self hπ1]
  simp [natRoute, seg_self hx']

/-! ### Weights and the Green bound -/

omit [Fintype V] [DecidableEq V] in
lemma wd_cons (hd : 1 ≤ d) (x : V) {π : List V} (hπ : π ≠ []) :
    wd d π = (d : ℝ) * wd d (x :: π) := by
  unfold wd
  obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil hπ
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [List.length_cons, Nat.add_sub_cancel]
  rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hd0, mul_one]

omit [Fintype V] [DecidableEq V] in
lemma wd_le_wd_tail (hd : 1 ≤ d) (π : List V) : wd d π ≤ wd d π.tail := by
  unfold wd
  have h0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have h1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  rw [List.length_tail]
  exact pow_le_pow_of_le_one h0 h1 (by omega)

lemma greenFn_le_two (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x v : V) :
    greenFn G d x v ≤ 2 := by
  have h1 := green_le_visit (G := G) hd x v
  have h2 := visit_le_one (G := G) hd hdeg x v
  have h3 := visit_nonneg G d x v
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h5 : 0 ≤ ((d : ℝ) + 1) / d := by positivity
  calc greenFn G d x v ≤ ((d : ℝ) + 1) / d * visit G d x v := h1
    _ ≤ 2 * 1 := mul_le_mul h4 h2 h3 (by norm_num)
    _ = 2 := by norm_num

/-! ### The one-leaf reduction -/

omit [Fintype V] [DecidableEq V] in
lemma natRoute_leaf (P : List V) (i : ℕ) (y : V) (b : Label V) :
    natRoute P (i, some y) b = y :: natRoute P (i, none) b := by
  simp [natRoute]

omit [Fintype V] [DecidableEq V] in
lemma natRoute_core (P : List V) (i : ℕ) (b : Label V) :
    natRoute P (i, none) b = seg P i b.1 ++ b.2.toList := by
  simp [natRoute]

omit [Fintype V] [DecidableEq V] in
/-- Prepending the attachment to a path from a leaf never gives the natural route of the
attachment's core label. -/
lemma cons_ne_natRoute {P : List V} {i : ℕ} {x y : V} (hx : P[i]? = some x)
    (hnb : ¬ IsPathNbr P i y) {b : Label V} (hb : b.1 < P.length) (hab : b ≠ (i, some y))
    {π : List V} (hπ : π.head? = some y) : x :: π ≠ natRoute P (i, none) b := by
  intro heq
  rw [natRoute_core] at heq
  rcases lt_trichotomy i b.1 with h | h | h
  · rw [seg_cons_lt h hx, List.cons_append, List.cons.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    rw [List.head?_append, seg_head (by omega) hb, List.getElem?_eq_getElem (by omega)] at hπ
    apply hnb
    right
    rw [List.getElem?_eq_getElem (by omega)]
    simpa using hπ
  · rw [← h, seg_self hx, List.singleton_append, List.cons.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    apply hab
    rcases hb2 : b.2 with _ | z
    · rw [hb2] at hπ; simp at hπ
    · rw [hb2] at hπ
      simp only [Option.toList_some, List.head?_cons, Option.some.injEq] at hπ
      exact Prod.ext h.symm (by rw [hb2, hπ])
  · rw [seg_cons_gt h hx, List.cons_append, List.cons.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    have hi : i < P.length := (List.getElem?_eq_some_iff.1 hx).1
    rw [List.head?_append, seg_head (by omega) hb, List.getElem?_eq_getElem (by omega)] at hπ
    apply hnb
    left
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega)]
    simpa using hπ

set_option maxHeartbeats 650000 in
/-- **One-leaf reduction.** For a leaf `a = (i, y)` (`y ∼ X_i`, `y ≠ X_{i±1}`) and a label `b ≠ a`
on the backbone: `T_{ab} ≤ (d+1) T_{(i,core), b} + 2 G_{[2,∞)}(y, X_i)`. A non-natural simple path
`π` from `y` either avoids `X_i` (prepend `X_i`), or has `X_i` as second vertex (drop `y`), or
meets `X_i` later, when it splits at `X_i` into a cycle piece `y → X_i` of length `≥ 2` and a simple
path from `X_i` (`G ≤ 2`). -/
lemma leaf_red (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {P : List V} {i : ℕ} {x y : V}
    (hx : P[i]? = some x) (hxy : G.Adj x y) (hnb : ¬ IsPathNbr P i y) (b : Label V)
    (hb : b.1 < P.length) (hab : b ≠ (i, some y)) :
    Ttot G d P (i, some y) b ≤
      ((d : ℝ) + 1) * Ttot G d P (i, none) b + 2 * greenTail G d 2 y x := by
  have hgt : 0 ≤ greenTail G d 2 y x := greenTail_nonneg G d 2 y x
  rcases hv : img P b with _ | v
  · rw [Ttot_of_none_right hv]
    have := Ttot_nonneg (G := G) (d := d) P (i, none) b
    positivity
  have hay : img P (i, some y) = some y := rfl
  have hax : img P (i, none) = some x := hx
  rw [Ttot_of_img hay hv, Ttot_of_img hax hv]
  set S := (pl G y v).filter (fun π => π ≠ natRoute P (i, some y) b) with hS
  set T := (pl G x v).filter (fun π => π ≠ natRoute P (i, none) b) with hT
  have hT0 : 0 ≤ ∑ π ∈ T, wd d π := sum_nonneg fun _ _ => wd_nonneg d _
  have hmemS : ∀ π ∈ S, π.head? = some y ∧ π.getLast? = some v ∧ π.Nodup ∧
      π.IsChain G.Adj ∧ π ≠ natRoute P (i, some y) b := by
    intro π hπ
    rw [hS, Finset.mem_filter, mem_pl] at hπ
    exact ⟨hπ.1.1, hπ.1.2.1, hπ.1.2.2.1, hπ.1.2.2.2, hπ.2⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun π => x ∈ π),
    ← Finset.sum_filter_add_sum_filter_not (S.filter (fun π => x ∈ π)) (fun π => π[1]? = some x)]
  -- (B) paths avoiding `X_i`: prepend `X_i`
  have hB : ∑ π ∈ S.filter (fun π => x ∉ π), wd d π ≤ d * ∑ π ∈ T, wd d π := by
    have hsub : (S.filter (fun π => x ∉ π)).image (fun π => x :: π) ⊆ T := by
      intro ρ hρ
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hρ
      rw [Finset.mem_filter] at hπ
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmemS π hπ.1
      obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_head h1)
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [hT, Finset.mem_filter, mem_pl]
      refine ⟨⟨rfl, ?_, List.nodup_cons.2 ⟨hπ.2, h3⟩, List.isChain_cons_cons.2 ⟨hxy, h4⟩⟩, ?_⟩
      · rw [List.getLast?_cons_cons]; exact h2
      · exact cons_ne_natRoute hx hnb hb hab rfl
    calc ∑ π ∈ S.filter (fun π => x ∉ π), wd d π
        = ∑ π ∈ S.filter (fun π => x ∉ π), (d : ℝ) * wd d (x :: π) := by
          refine Finset.sum_congr rfl fun π hπ => ?_
          exact wd_cons hd x (ne_nil_of_head (hmemS π (Finset.mem_filter.1 hπ).1).1)
      _ = d * ∑ ρ ∈ (S.filter (fun π => x ∉ π)).image (fun π => x :: π), wd d ρ := by
          rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => List.cons_injective h)]
      _ ≤ d * ∑ ρ ∈ T, wd d ρ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => wd_nonneg d _))
            (by positivity)
  -- (A1) paths with `X_i` second: drop `y`
  have hA1 : ∑ π ∈ (S.filter (fun π => x ∈ π)).filter (fun π => π[1]? = some x), wd d π ≤
      ∑ π ∈ T, wd d π := by
    set A1 := (S.filter (fun π => x ∈ π)).filter (fun π => π[1]? = some x) with hA1def
    have hmemA1 : ∀ π ∈ A1, π ∈ S ∧ π[1]? = some x := by
      intro π hπ
      rw [hA1def, Finset.mem_filter, Finset.mem_filter] at hπ
      exact ⟨hπ.1.1, hπ.2⟩
    have hinj : ∀ π ∈ A1, ∀ π' ∈ A1, π.tail = π'.tail → π = π' := by
      intro π hπ π' hπ' h
      have e1 := (hmemS π (hmemA1 π hπ).1).1
      have e2 := (hmemS π' (hmemA1 π' hπ').1).1
      obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_head e1)
      obtain ⟨z', t', rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_head e2)
      simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at e1 e2 h
      rw [e1, e2, h]
    have hsub : A1.image List.tail ⊆ T := by
      intro ρ hρ
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hρ
      obtain ⟨hπS, hπ1⟩ := hmemA1 π hπ
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmemS π hπS
      obtain ⟨z, t, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_head h1)
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      obtain ⟨w, s, rfl⟩ : ∃ w s, t = w :: s := by
        rcases t with _ | ⟨w, s⟩
        · simp at hπ1
        · exact ⟨w, s, rfl⟩
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hπ1
      subst hπ1
      rw [hT, Finset.mem_filter, mem_pl, List.tail_cons]
      refine ⟨⟨rfl, ?_, (List.nodup_cons.1 h3).2, h4.tail⟩, ?_⟩
      · rw [List.getLast?_cons_cons] at h2; exact h2
      · intro heq
        apply h5
        rw [natRoute_leaf, ← heq]
    calc ∑ π ∈ A1, wd d π ≤ ∑ π ∈ A1, wd d π.tail :=
          Finset.sum_le_sum fun π _ => wd_le_wd_tail hd π
      _ = ∑ ρ ∈ A1.image List.tail, wd d ρ := (Finset.sum_image hinj).symm
      _ ≤ ∑ ρ ∈ T, wd d ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => wd_nonneg d _)
  -- (A2) paths meeting `X_i` at position `k ≥ 2`: split at `X_i`
  have hA2 : ∑ π ∈ (S.filter (fun π => x ∈ π)).filter (fun π => ¬ π[1]? = some x), wd d π ≤
      2 * greenTail G d 2 y x := by
    set A2 := (S.filter (fun π => x ∈ π)).filter (fun π => ¬ π[1]? = some x) with hA2def
    set A := (pl G y x).filter (fun l => 2 ≤ l.length - 1) with hAdef
    set B := pl G x v with hBdef
    let φ : List V → List V × List V := fun π => (π.take (π.idxOf x + 1), π.drop (π.idxOf x))
    have hmemA2 : ∀ π ∈ A2, π ∈ S ∧ x ∈ π ∧ ¬ π[1]? = some x := by
      intro π hπ
      rw [hA2def, Finset.mem_filter, Finset.mem_filter] at hπ
      exact ⟨hπ.1.1, hπ.1.2, hπ.2⟩
    have hidx : ∀ π ∈ A2, π.idxOf x < π.length ∧ 2 ≤ π.idxOf x ∧ π[π.idxOf x]? = some x := by
      intro π hπ
      obtain ⟨hπS, hxπ, hπ1⟩ := hmemA2 π hπ
      have h1 := (hmemS π hπS).1
      have hk : π.idxOf x < π.length := List.idxOf_lt_length_of_mem hxπ
      have hkx : π[π.idxOf x]? = some x := by
        rw [List.getElem?_eq_getElem hk, List.getElem_idxOf hk]
      refine ⟨hk, ?_, hkx⟩
      by_contra hlt
      interval_cases hk' : π.idxOf x
      · rw [List.head?_eq_getElem?] at h1
        rw [h1] at hkx
        exact G.ne_of_adj hxy (Option.some.inj hkx).symm
      · exact hπ1 hkx
    have key : ∀ π ∈ A2, φ π ∈ A ×ˢ B ∧ wd d π = wd d (φ π).1 * wd d (φ π).2 := by
      intro π hπ
      obtain ⟨hk, hk2, hkx⟩ := hidx π hπ
      obtain ⟨h1, h2, h3, h4, -⟩ := hmemS π (hmemA2 π hπ).1
      set k := π.idxOf x with hkdef
      refine ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · rw [hAdef, Finset.mem_filter, mem_pl]
        refine ⟨⟨?_, ?_, h3.sublist (List.take_sublist _ _), h4.take _⟩, ?_⟩
        · rw [List.head?_take, if_neg (by omega)]; exact h1
        · rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, hkx]; rfl
        · rw [List.length_take]; omega
      · rw [hBdef, mem_pl]
        refine ⟨?_, ?_, h3.sublist (List.drop_sublist _ _), h4.drop _⟩
        · rw [List.head?_drop]; exact hkx
        · rw [List.getLast?_drop, if_neg (by omega)]; exact h2
      · show wd d π = wd d (π.take (k + 1)) * wd d (π.drop k)
        unfold wd
        rw [← pow_add, List.length_take, List.length_drop]
        congr 1
        omega
    have hinj : ∀ π ∈ A2, ∀ π' ∈ A2, φ π = φ π' → π = π' := by
      intro π hπ π' hπ' h
      obtain ⟨hk, -, -⟩ := hidx π hπ
      obtain ⟨hk', -, -⟩ := hidx π' hπ'
      simp only [φ, Prod.mk.injEq] at h
      obtain ⟨ht, hdr⟩ := h
      have hl := congrArg List.length ht
      rw [List.length_take, List.length_take] at hl
      have hkk : π.idxOf x = π'.idxOf x := by omega
      rw [← List.take_append_drop (π.idxOf x) π, ← List.take_append_drop (π'.idxOf x) π', hdr]
      congr 1
      have e1 : (π.take (π.idxOf x + 1)).take (π.idxOf x) = π.take (π.idxOf x) := by
        rw [List.take_take]; congr 1; omega
      have e2 : (π'.take (π'.idxOf x + 1)).take (π'.idxOf x) = π'.take (π'.idxOf x) := by
        rw [List.take_take]; congr 1; omega
      rw [← e1, ← e2, ht, hkk]
    calc ∑ π ∈ A2, wd d π = ∑ π ∈ A2, wd d (φ π).1 * wd d (φ π).2 :=
          Finset.sum_congr rfl fun π hπ => (key π hπ).2
      _ = ∑ z ∈ A2.image φ, wd d z.1 * wd d z.2 :=
          (Finset.sum_image (s := A2) (f := fun z : List V × List V => wd d z.1 * wd d z.2) hinj).symm
      _ ≤ ∑ z ∈ A ×ˢ B, wd d z.1 * wd d z.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            mul_nonneg (wd_nonneg d _) (wd_nonneg d _)
          intro z hz
          obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.1 hz
          exact (key π hπ).1
      _ = (∑ p ∈ A, wd d p) * (∑ q ∈ B, wd d q) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = greenTail G d 2 y x * greenFn G d x v := by
          rw [greenTail_eq_gw, greenFn_eq_pl]; rfl
      _ ≤ greenTail G d 2 y x * 2 :=
          mul_le_mul_of_nonneg_left (greenFn_le_two hd hdeg x v) hgt
      _ = 2 * greenTail G d 2 y x := mul_comm _ _
  have hdinv : (0 : ℝ) ≤ d := by positivity
  nlinarith [hB, hA1, hA2, hT0]

/-! ### Labels -/

omit [Fintype V] [DecidableEq V] in
lemma hDist_symm (a b : Label V) : hDist a b = hDist b a := by
  unfold hDist
  rw [← Int.natAbs_neg, neg_sub]

lemma leaf_cases {P : List V} {a : Label V} (ha : a ∈ leafLabels G P) :
    ∃ i y x, a = (i, some y) ∧ P[i]? = some x ∧ G.Adj x y ∧ ¬ IsPathNbr P i y := by
  unfold leafLabels at ha
  obtain ⟨⟨i, y⟩, hiy, rfl⟩ := Finset.mem_image.1 ha
  rw [Finset.mem_filter] at hiy
  obtain ⟨-, ⟨x, hx, hxy⟩, hnb⟩ := hiy
  exact ⟨i, y, x, rfl, hx, hxy, hnb⟩

omit [Fintype V] in
lemma core_cases {P : List V} {c : Label V} (hc : c ∈ coreLabels P) :
    ∃ i, i < P.length ∧ c = (i, none) := by
  unfold coreLabels at hc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨i, Finset.mem_range.1 hi, rfl⟩

omit [Fintype V] in
lemma core_mem {P : List V} {i : ℕ} (hi : i < P.length) : ((i, none) : Label V) ∈ coreLabels P :=
  Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩

lemma labels_fst_lt {P : List V} {b : Label V} (hb : b ∈ labels G P) : b.1 < P.length := by
  rcases Finset.mem_union.1 hb with h | h
  · obtain ⟨i, hi, rfl⟩ := core_cases h
    exact hi
  · obtain ⟨i, y, x, rfl, hx, -, -⟩ := leaf_cases h
    exact (List.getElem?_eq_some_iff.1 hx).1

lemma disjoint_core_leaf (P : List V) : Disjoint (coreLabels P) (leafLabels G P) := by
  rw [Finset.disjoint_left]
  intro c hc hl
  obtain ⟨i, -, rfl⟩ := core_cases hc
  obtain ⟨j, y, x, h, -, -, -⟩ := leaf_cases hl
  simp at h

omit [Fintype V] in
lemma sum_core (P : List V) (f : Label V → ℝ) :
    ∑ c ∈ coreLabels P, f c = ∑ i ∈ range P.length, f (i, none) := by
  unfold coreLabels
  rw [Finset.sum_image]
  intro i _ j _ h
  simpa using h

/-- Sum over the leaf labels, by attachment and neighbour. -/
lemma sum_leaf_le (P : List V) (F : Label V → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ a ∈ leafLabels G P, F a ≤
      ∑ i ∈ range P.length, ∑ y ∈ univ.filter (fun y => ∃ x, P[i]? = some x ∧ G.Adj x y),
        F (i, some y) := by
  unfold leafLabels
  rw [Finset.sum_image (fun _ _ _ _ h => by
    simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2)]
  calc _ ≤ ∑ iy ∈ ((range P.length) ×ˢ (univ : Finset V)).filter
          (fun iy => ∃ x, P[iy.1]? = some x ∧ G.Adj x iy.2), F (iy.1, some iy.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hF _
        intro iy hiy
        rw [Finset.mem_filter] at hiy ⊢
        exact ⟨hiy.1, hiy.2.1⟩
    _ = _ := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]

lemma card_nbr_le (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (i : ℕ) :
    (univ.filter (fun y => ∃ x, P[i]? = some x ∧ G.Adj x y)).card ≤ d + 1 := by
  rcases hx : P[i]? with _ | x
  · simp
  · have : univ.filter (fun y => ∃ x', some x = some x' ∧ G.Adj x' y) = G.neighborFinset x := by
      rw [SimpleGraph.neighborFinset_eq_filter]
      ext y
      simp
    rw [this, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg x

lemma sum_leaf_fst_le (hdeg : ∀ v, G.degree v ≤ d + 1) (P : List V) (F : ℕ → ℝ)
    (hF : ∀ i, 0 ≤ F i) :
    ∑ a ∈ leafLabels G P, F a.1 ≤ ((d : ℝ) + 1) * ∑ i ∈ range P.length, F i := by
  calc ∑ a ∈ leafLabels G P, F a.1
      ≤ ∑ i ∈ range P.length, ∑ _y ∈ univ.filter (fun y => ∃ x, P[i]? = some x ∧ G.Adj x y),
          F i := sum_leaf_le P (fun a => F a.1) (fun a => hF a.1)
    _ ≤ ∑ i ∈ range P.length, ((d : ℝ) + 1) * F i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hF i)
        exact_mod_cast card_nbr_le hdeg P i
    _ = ((d : ℝ) + 1) * ∑ i ∈ range P.length, F i := by rw [Finset.mul_sum]

omit [Fintype V] in
lemma sum_range_elim {P : List V} (hP : P.Nodup) (f : V → ℝ) :
    ∑ i ∈ range P.length, P[i]?.elim 0 f = ∑ x ∈ P.toFinset, f x := by
  refine Finset.sum_bij (fun i hi => P[i]'(Finset.mem_range.1 hi)) ?_ ?_ ?_ ?_
  · intro i _
    exact List.mem_toFinset.2 (List.getElem_mem _)
  · intro i _ j _ h
    exact (List.Nodup.getElem_inj_iff hP).1 h
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hx)
    exact ⟨i, Finset.mem_range.2 hi, rfl⟩
  · intro i hi
    rw [List.getElem?_eq_getElem (Finset.mem_range.1 hi)]
    rfl

variable (G d) in
/-- The cycle factor of a leaf: `G_{[2,∞)}(y, X_i)` for `a = (i, y)`. -/
noncomputable def gtL (P : List V) (a : Label V) : ℝ :=
  match P[a.1]?, a.2 with
  | some x, some y => greenTail G d 2 y x
  | _, _ => 0

lemma gtL_nonneg (P : List V) (a : Label V) : 0 ≤ gtL G d P a := by
  unfold gtL
  split
  · exact greenTail_nonneg G d 2 _ _
  · exact le_rfl

lemma sum_gtL_le (hd : 1 ≤ d) {P : List V} (hP : P.Nodup) :
    ∑ a ∈ leafLabels G P, gtL G d P a ≤ 2 * d * ∑ x ∈ P.toFinset, cycleSum G d x := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc ∑ a ∈ leafLabels G P, gtL G d P a
      ≤ ∑ i ∈ range P.length, ∑ y ∈ univ.filter (fun y => ∃ x, P[i]? = some x ∧ G.Adj x y),
          gtL G d P (i, some y) := sum_leaf_le P _ (gtL_nonneg P)
    _ = ∑ i ∈ range P.length, P[i]?.elim 0 (fun x => 2 * d * cycleSum G d x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hx : P[i]? with _ | x
        · simp
        · have hf : univ.filter (fun y => ∃ x', some x = some x' ∧ G.Adj x' y) =
              univ.filter (G.Adj x) := by
            ext y; simp
          simp only [hf, Option.elim]
          have hg : ∀ y, gtL G d P (i, some y) = greenTail G d 2 y x := by
            intro y; simp [gtL, hx]
          simp only [hg]
          unfold cycleSum
          rw [← Finset.mul_sum]
          field_simp
    _ = 2 * d * ∑ x ∈ P.toFinset, cycleSum G d x := by
        rw [sum_range_elim hP, Finset.mul_sum]

/-! ### The lag discount -/

lemma disc_summable {η : ℝ} (hη : 0 < η) :
    Summable (fun k : ℤ => Real.exp (-η * (k.natAbs : ℝ))) := by
  have hq0 : 0 ≤ Real.exp (-η) := (Real.exp_pos _).le
  have hq1 : Real.exp (-η) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hg : Summable (fun n : ℕ => Real.exp (-η) ^ n) := summable_geometric_of_lt_one hq0 hq1
  have e : ∀ n : ℕ, Real.exp (-η * (n : ℝ)) = Real.exp (-η) ^ n := by
    intro n; rw [← Real.exp_nat_mul]; ring_nf
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hg.congr fun n => ?_
    rw [← e n]; simp
  · refine hg.congr fun n => ?_
    rw [← e n]; simp

lemma disc_sum_le {η : ℝ} (hη : 0 < η) (i n : ℕ) :
    ∑ j ∈ range n, Real.exp (-η * (Int.natAbs ((i : ℤ) - j) : ℝ)) ≤
      ∑' k : ℤ, Real.exp (-η * (k.natAbs : ℝ)) := by
  have hinj : ∀ j ∈ range n, ∀ j' ∈ range n, ((i : ℤ) - j) = ((i : ℤ) - j') → j = j' := by
    intro j _ j' _ h; omega
  rw [← Finset.sum_image (f := fun k : ℤ => Real.exp (-η * (k.natAbs : ℝ))) hinj]
  exact (disc_summable hη).sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)

/-! ### Rows of the discounted pair sum -/

variable (G d) in
/-- `w(a,b) = e^{-η h(a,b)} T_{ab}`. -/
noncomputable def wt (η : ℝ) (P : List V) (a b : Label V) : ℝ :=
  Real.exp (-η * hDist a b) * Ttot G d P a b

variable (G d) in
/-- The row `Σ_{b ≠ a} w(a,b)` over all labels. -/
noncomputable def row (η : ℝ) (P : List V) (a : Label V) : ℝ :=
  ∑ b ∈ (labels G P).erase a, wt G d η P a b

lemma wt_nonneg (η : ℝ) (P : List V) (a b : Label V) : 0 ≤ wt G d η P a b :=
  mul_nonneg (Real.exp_pos _).le (Ttot_nonneg P a b)

lemma row_nonneg (η : ℝ) (P : List V) (a : Label V) : 0 ≤ row G d η P a :=
  Finset.sum_nonneg fun b _ => wt_nonneg η P a b

lemma wt_core_self (η : ℝ) (P : List V) (i : ℕ) : wt G d η P (i, none) (i, none) = 0 := by
  unfold wt; rw [Ttot_core_self, mul_zero]

/-- A leaf row is at most `(d+1)` times the row of its attachment's core label plus the cycle
factor times the discount sum. -/
lemma row_leaf (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (η : ℝ) {P : List V}
    {a : Label V} (ha : a ∈ leafLabels G P) :
    row G d η P a ≤ ((d : ℝ) + 1) * row G d η P (a.1, none) +
      2 * gtL G d P a * ∑ b ∈ labels G P, Real.exp (-η * hDist (a.1, none) b) := by
  obtain ⟨i, y, x, rfl, hx, hxy, hnb⟩ := leaf_cases ha
  have hi : i < P.length := (List.getElem?_eq_some_iff.1 hx).1
  have hgt : gtL G d P (i, some y) = greenTail G d 2 y x := by simp [gtL, hx]
  have hgt0 : 0 ≤ greenTail G d 2 y x := greenTail_nonneg G d 2 y x
  have hmem : ((i, none) : Label V) ∈ labels G P := Finset.mem_union_left _ (core_mem hi)
  rw [hgt]
  have step : ∀ b ∈ (labels G P).erase (i, some y), wt G d η P (i, some y) b ≤
      ((d : ℝ) + 1) * wt G d η P (i, none) b +
        2 * greenTail G d 2 y x * Real.exp (-η * hDist (i, none) b) := by
    intro b hb
    obtain ⟨hne, hbL⟩ := Finset.mem_erase.1 hb
    have h := leaf_red hd hdeg hx hxy hnb b (labels_fst_lt hbL) hne
    have he := (Real.exp_pos (-η * hDist (i, none) b)).le
    have hh : hDist (i, some y) b = hDist (i, none) b := rfl
    unfold wt
    rw [hh]
    calc Real.exp (-η * hDist (i, none) b) * Ttot G d P (i, some y) b
        ≤ Real.exp (-η * hDist (i, none) b) *
            (((d : ℝ) + 1) * Ttot G d P (i, none) b + 2 * greenTail G d 2 y x) :=
          mul_le_mul_of_nonneg_left h he
      _ = _ := by ring
  have hK : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  calc row G d η P (i, some y)
      ≤ ∑ b ∈ (labels G P).erase (i, some y), (((d : ℝ) + 1) * wt G d η P (i, none) b +
          2 * greenTail G d 2 y x * Real.exp (-η * hDist (i, none) b)) :=
        Finset.sum_le_sum step
    _ = ((d : ℝ) + 1) * ∑ b ∈ (labels G P).erase (i, some y), wt G d η P (i, none) b +
          2 * greenTail G d 2 y x *
            ∑ b ∈ (labels G P).erase (i, some y), Real.exp (-η * hDist (i, none) b) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ((d : ℝ) + 1) * ∑ b ∈ labels G P, wt G d η P (i, none) b +
          2 * greenTail G d 2 y x * ∑ b ∈ labels G P, Real.exp (-η * hDist (i, none) b) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK)
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun b _ _ => wt_nonneg η P _ b
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun b _ _ => (Real.exp_pos _).le
    _ = ((d : ℝ) + 1) * row G d η P (i, none) +
          2 * greenTail G d 2 y x * ∑ b ∈ labels G P, Real.exp (-η * hDist (i, none) b) := by
        rw [← Finset.add_sum_erase _ _ hmem, wt_core_self, zero_add]
        rfl

/-- A core–leaf weight, by symmetry and the one-leaf reduction at the leaf. -/
lemma wt_core_leaf (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (η : ℝ) {P : List V}
    {c b : Label V} (hc : c ∈ coreLabels P) (hb : b ∈ leafLabels G P) :
    wt G d η P c b ≤ ((d : ℝ) + 1) * wt G d η P (b.1, none) c +
      2 * gtL G d P b * Real.exp (-η * hDist (b.1, none) c) := by
  obtain ⟨j, y, x, rfl, hx, hxy, hnb⟩ := leaf_cases hb
  obtain ⟨i, hi, rfl⟩ := core_cases hc
  have hgt : gtL G d P (j, some y) = greenTail G d 2 y x := by simp [gtL, hx]
  rw [hgt]
  have h := leaf_red hd hdeg hx hxy hnb (i, none) hi (by simp)
  have he := (Real.exp_pos (-η * hDist ((j, none) : Label V) (i, none))).le
  have hh : hDist ((i, none) : Label V) (j, some y) = hDist ((j, none) : Label V) (i, none) :=
    hDist_symm _ _
  unfold wt
  rw [hh, Ttot_symm P (i, none) (j, some y)]
  calc Real.exp (-η * hDist (j, none) (i, none)) * Ttot G d P (j, some y) (i, none)
      ≤ Real.exp (-η * hDist (j, none) (i, none)) *
          (((d : ℝ) + 1) * Ttot G d P (j, none) (i, none) + 2 * greenTail G d 2 y x) :=
        mul_le_mul_of_nonneg_left h he
    _ = _ := by ring

end N1LBAux

open N1LBAux

/-- **[N1LB] Leaf labels, lag-discounted**, proved with no node hypothesis (the node's
`may_assume` list is empty, report §14). -/
theorem n1_leaf_disc_proof {d : ℕ} (hd : 2 ≤ d) : N1LBStmt d := by
  intro η hη
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑' k : ℤ, Real.exp (-η * (k.natAbs : ℝ)) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ tsum_nonneg fun _ => (Real.exp_pos _).le
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ((d : ℝ) + 1) * ((d : ℝ) + 1) := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hMQ : 0 ≤ M * (4 * d * Q) := mul_nonneg hM0 (mul_nonneg (by positivity) hQ0)
  have hdQ : 0 ≤ 4 * (d : ℝ) * (d + 2) * Q := mul_nonneg (by positivity) hQ0
  refine ⟨M ^ 2 + M * (4 * d * Q) + 4 * d * (d + 2) * Q, by nlinarith [sq_nonneg M], ?_⟩
  intro V _ _ G _ hdeg P hP
  have hd1 : 1 ≤ d := by omega
  -- the discount sums
  have hdiscC : ∀ i : ℕ, ∑ c ∈ coreLabels P, Real.exp (-η * hDist ((i, none) : Label V) c) ≤ Q := by
    intro i
    rw [sum_core, hQ]
    exact disc_sum_le hη i P.length
  have hdiscL : ∀ i : ℕ, ∑ b ∈ labels G P, Real.exp (-η * hDist ((i, none) : Label V) b) ≤
      ((d : ℝ) + 2) * Q := by
    intro i
    have hleaf : ∑ b ∈ leafLabels G P, Real.exp (-η * hDist ((i, none) : Label V) b) ≤
        ((d : ℝ) + 1) * Q := by
      have h1 := sum_leaf_fst_le hdeg P (fun j : ℕ => Real.exp (-η * (Int.natAbs ((i : ℤ) - j) : ℝ)))
        (fun _ => (Real.exp_pos _).le)
      have h2 : ∑ j ∈ range P.length, Real.exp (-η * (Int.natAbs ((i : ℤ) - j) : ℝ)) ≤ Q := by
        rw [hQ]; exact disc_sum_le hη i P.length
      calc ∑ b ∈ leafLabels G P, Real.exp (-η * hDist ((i, none) : Label V) b)
          ≤ ((d : ℝ) + 1) * ∑ j ∈ range P.length,
              Real.exp (-η * (Int.natAbs ((i : ℤ) - j) : ℝ)) := h1
        _ ≤ ((d : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsu : ∑ b ∈ labels G P, Real.exp (-η * hDist ((i, none) : Label V) b) =
        ∑ b ∈ coreLabels P, Real.exp (-η * hDist ((i, none) : Label V) b) +
          ∑ b ∈ leafLabels G P, Real.exp (-η * hDist ((i, none) : Label V) b) :=
      Finset.sum_union (disjoint_core_leaf P)
    have := hdiscC i
    linarith
  -- nonnegativity
  have hCR0 : 0 ≤ corePairDisc G d η P := by
    unfold corePairDisc pairDiscOn
    exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (Real.exp_pos _).le (Ttot_nonneg P c b)
  have hGT0 : 0 ≤ ∑ a ∈ leafLabels G P, gtL G d P a :=
    Finset.sum_nonneg fun a _ => gtL_nonneg P a
  have hDD0 : 0 ≤ ∑ x ∈ P.toFinset, cycleSum G d x :=
    Finset.sum_nonneg fun x _ => SCPos0.cycleSum_nonneg G d x
  have hGTDD : ∑ a ∈ leafLabels G P, gtL G d P a ≤ 2 * d * ∑ x ∈ P.toFinset, cycleSum G d x :=
    sum_gtL_le hd1 hP.1
  have hL0 : 0 ≤ ∑ j ∈ range P.length,
      (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) :=
    Finset.sum_nonneg fun j _ =>
      add_nonneg (Lfail_nonneg hd1 hdeg _ 1) (Lfail_nonneg hd1 hdeg _ 2)
  -- the core rows
  have hcrow : ∀ c ∈ coreLabels P, row G d η P c =
      ∑ b ∈ (coreLabels P).erase c, wt G d η P c b + ∑ b ∈ leafLabels G P, wt G d η P c b := by
    intro c hc
    have hcl : c ∉ leafLabels G P := Finset.disjoint_left.1 (disjoint_core_leaf P) hc
    unfold row
    rw [show labels G P = coreLabels P ∪ leafLabels G P from rfl, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem hcl, Finset.sum_union]
    exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (disjoint_core_leaf P)
  have hCRrows : corePairDisc G d η P = ∑ j ∈ range P.length,
      ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c := by
    have : corePairDisc G d η P = ∑ c ∈ coreLabels P,
        ∑ b ∈ (coreLabels P).erase c, wt G d η P c b := rfl
    rw [this, sum_core]
  have hcoreFull : ∀ j : ℕ, j < P.length → ∑ c ∈ coreLabels P, wt G d η P (j, none) c =
      ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c := by
    intro j hj
    rw [← Finset.add_sum_erase _ _ (core_mem hj), wt_core_self, zero_add]
  -- the core–leaf block
  have hCL : ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, wt G d η P c b ≤
      ((d : ℝ) + 1) * ((d : ℝ) + 1) * corePairDisc G d η P +
        2 * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by
    have hK0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    have s1 : ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, wt G d η P c b ≤
        ∑ b ∈ leafLabels G P, ∑ c ∈ coreLabels P, (((d : ℝ) + 1) * wt G d η P (b.1, none) c +
          2 * gtL G d P b * Real.exp (-η * hDist ((b.1, none) : Label V) c)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc =>
        wt_core_leaf hd1 hdeg η hc hb
    have s2 : ∀ b ∈ leafLabels G P, ∑ c ∈ coreLabels P, (((d : ℝ) + 1) * wt G d η P (b.1, none) c +
          2 * gtL G d P b * Real.exp (-η * hDist ((b.1, none) : Label V) c)) ≤
        ((d : ℝ) + 1) * (fun j : ℕ =>
            ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c) b.1 +
          2 * Q * gtL G d P b := by
      intro b hb
      obtain ⟨j, y, x, rfl, hx, -, -⟩ := leaf_cases hb
      have hj : j < P.length := (List.getElem?_eq_some_iff.1 hx).1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcoreFull j hj]
      have hg := gtL_nonneg (G := G) (d := d) P (j, some y)
      have := mul_le_mul_of_nonneg_left (hdiscC j) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg)
      simp only
      linarith
    have s3 : ∑ b ∈ leafLabels G P, (fun j : ℕ =>
            ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c) b.1 ≤
        ((d : ℝ) + 1) * corePairDisc G d η P := by
      rw [hCRrows]
      exact sum_leaf_fst_le hdeg P
        (fun j : ℕ => ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c)
        fun j => Finset.sum_nonneg fun c _ => wt_nonneg η P _ c
    calc ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, wt G d η P c b
        ≤ ∑ b ∈ leafLabels G P, (((d : ℝ) + 1) * (fun j : ℕ =>
            ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c) b.1 +
          2 * Q * gtL G d P b) := s1.trans (Finset.sum_le_sum s2)
      _ = ((d : ℝ) + 1) * ∑ b ∈ leafLabels G P, (fun j : ℕ =>
            ∑ c ∈ (coreLabels P).erase (j, none), wt G d η P (j, none) c) b.1 +
          2 * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * corePairDisc G d η P) +
          2 * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by
        have := mul_le_mul_of_nonneg_left s3 hK0
        linarith
      _ = ((d : ℝ) + 1) * ((d : ℝ) + 1) * corePairDisc G d η P +
          2 * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by ring
  -- all core rows
  have hXC : ∑ c ∈ coreLabels P, row G d η P c = corePairDisc G d η P +
      ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, wt G d η P c b := by
    rw [Finset.sum_congr rfl hcrow, Finset.sum_add_distrib]
    rfl
  -- the leaf rows
  have hLR : ∑ a ∈ leafLabels G P, row G d η P a ≤
      ((d : ℝ) + 1) * ((d : ℝ) + 1) * ∑ c ∈ coreLabels P, row G d η P c +
        2 * ((d : ℝ) + 2) * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by
    have r1 : ∀ a ∈ leafLabels G P, row G d η P a ≤
        ((d : ℝ) + 1) * (fun j : ℕ => row G d η P (j, none)) a.1 +
          2 * ((d : ℝ) + 2) * Q * gtL G d P a := by
      intro a ha
      have h := row_leaf hd1 hdeg η ha
      have hg := gtL_nonneg (G := G) (d := d) P a
      have := mul_le_mul_of_nonneg_left (hdiscL a.1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg)
      simp only
      nlinarith
    have r2 : ∑ a ∈ leafLabels G P, (fun j : ℕ => row G d η P (j, none)) a.1 ≤
        ((d : ℝ) + 1) * ∑ c ∈ coreLabels P, row G d η P c := by
      rw [sum_core]
      exact sum_leaf_fst_le hdeg P (fun j : ℕ => row G d η P (j, none)) fun j => row_nonneg η P _
    calc ∑ a ∈ leafLabels G P, row G d η P a
        ≤ ∑ a ∈ leafLabels G P, (((d : ℝ) + 1) * (fun j : ℕ => row G d η P (j, none)) a.1 +
          2 * ((d : ℝ) + 2) * Q * gtL G d P a) := Finset.sum_le_sum r1
      _ = ((d : ℝ) + 1) * ∑ a ∈ leafLabels G P, (fun j : ℕ => row G d η P (j, none)) a.1 +
          2 * ((d : ℝ) + 2) * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * ∑ c ∈ coreLabels P, row G d η P c) +
          2 * ((d : ℝ) + 2) * Q * ∑ a ∈ leafLabels G P, gtL G d P a := by
        have := mul_le_mul_of_nonneg_left r2 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
        linarith
      _ = _ := by ring
  -- the split of all labels
  have hsplit : pairDisc G d η P = ∑ c ∈ coreLabels P, row G d η P c +
      ∑ a ∈ leafLabels G P, row G d η P a := by
    have : pairDisc G d η P = ∑ a ∈ coreLabels P ∪ leafLabels G P, row G d η P a := rfl
    rw [this, Finset.sum_union (disjoint_core_leaf P)]
  -- assemble: generalize the atoms
  have hXC0 : 0 ≤ ∑ c ∈ coreLabels P, row G d η P c :=
    Finset.sum_nonneg fun c _ => row_nonneg η P c
  generalize pairDisc G d η P = PD at hsplit ⊢
  generalize corePairDisc G d η P = CR at hCR0 hCL hXC ⊢
  generalize ∑ a ∈ leafLabels G P, gtL G d P a = GT at hGT0 hGTDD hCL hLR
  generalize ∑ x ∈ P.toFinset, cycleSum G d x = DD at hDD0 hGTDD ⊢
  generalize ∑ c ∈ coreLabels P, ∑ b ∈ leafLabels G P, wt G d η P c b = CL at hCL hXC
  generalize ∑ c ∈ coreLabels P, row G d η P c = XC at hXC hLR hsplit hXC0
  generalize ∑ a ∈ leafLabels G P, row G d η P a = LR at hLR hsplit
  generalize ∑ j ∈ range P.length,
      (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) = LL at hL0 ⊢
  -- now a linear-arithmetic problem with products by the constants
  have hM' : ((d : ℝ) + 1) * ((d : ℝ) + 1) = M - 1 := by rw [hM]; ring
  rw [hM'] at hCL hLR
  have hXCle : XC ≤ M * CR + 2 * Q * GT := by nlinarith
  have e1 : PD ≤ M * XC + 2 * ((d : ℝ) + 2) * Q * GT := by nlinarith
  have e2 : M * XC ≤ M * (M * CR + 2 * Q * GT) := mul_le_mul_of_nonneg_left hXCle hM0
  have hcoef : 0 ≤ 2 * M * Q + 2 * ((d : ℝ) + 2) * Q :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hQ0) (mul_nonneg (by positivity) hQ0)
  have e3 : (2 * M * Q + 2 * ((d : ℝ) + 2) * Q) * GT ≤
      (2 * M * Q + 2 * ((d : ℝ) + 2) * Q) * (2 * d * DD) :=
    mul_le_mul_of_nonneg_left hGTDD hcoef
  have hPD : PD ≤ M ^ 2 * CR + (M * (4 * d * Q) + 4 * d * (d + 2) * Q) * DD := by nlinarith
  have hC1 : M ^ 2 ≤ M ^ 2 + M * (4 * d * Q) + 4 * d * (d + 2) * Q := by linarith
  have hC2 : M * (4 * d * Q) + 4 * d * (d + 2) * Q ≤
      M ^ 2 + M * (4 * d * Q) + 4 * d * (d + 2) * Q := by nlinarith [sq_nonneg M]
  have hC0 : 0 ≤ M ^ 2 + M * (4 * d * Q) + 4 * d * (d + 2) * Q := by nlinarith [sq_nonneg M]
  have f1 := mul_le_mul_of_nonneg_right hC1 hCR0
  have f2 := mul_le_mul_of_nonneg_right hC2 hDD0
  have f3 := mul_nonneg hC0 hL0
  nlinarith

end SCPathCount
end CritFPTAS

/-! Statement check (report §14, acceptance): `N1LBStmt d` is the frozen statement of
`n1_leaf_disc` (checked by `rfl` against the skeleton in `StmtCheck.lean`; the skeleton is not
imported here, so this file only checks the proof's type). -/
example {d : ℕ} (hd : 2 ≤ d) : CritFPTAS.SCPathCount.N1LBStmt d :=
  CritFPTAS.SCPathCount.n1_leaf_disc_proof hd

#print axioms CritFPTAS.SCPathCount.n1_leaf_disc_proof
