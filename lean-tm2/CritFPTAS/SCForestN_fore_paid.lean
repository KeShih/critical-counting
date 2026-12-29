import CritFPTAS.SCForestForeDefs

/-!
# SC-FOREST node [FD-PAID] `fore_paid` (obligation `scforest`, round 2)

Frozen statement: `ForePaidStmt d` (`SCForestForeDefs.lean`, l. 528); template
`SCForestSubNodes.lean` l. 79, `theorem fore_paid {d : ℕ} (hd : 2 ≤ d) : ForePaidStmt d`. Proved here
as `CritFPTAS.SCForest.N.fore_paid` (no `may_assume` hypotheses); `fore_paid_proof` is the same
theorem under the task name. Design report: `formalization/reports/SCFOREST-design.md` §15.

Source (forest.md §2.3): "On the actual pivot prefix charge each remaining ear to its prescribed
forecast … The mass is `d^{-N}` and the multiplicity is bounded as in §2.1. This pays for those ears
whose success is counted."

## Proof

Both halves inject the counted chords into the index set of the path functional `forePsi`
(`fore_paid_inject`): an oriented chord `(x, y)` (`i = ownIdx x < j = ownIdx y`) goes to the triple
(departure, stopped path, failing vertex), and

1. the stopped path with its failing vertex is a failing extension of the prefix at the departure
   (`foreFE` membership), by the ear lemma `fd_ear_spec` (forward) or its copy
   `fore_paid_ear_spec` (reversed; the assignment hypothesis is needed only at the two roots of the
   chord, because in the reversed problem the roots assigned to `v_t` are not adjacent to their pivot
   in `G[S ∖ {v_t}]`);
2. the repeat index of the failing vertex is the terminal index (`pivIdx (fdEarF …) v_i = i`,
   `pivIdx (fdEarR …) v_j = t - 1 - j`): the failing vertex is not on the arms
   (`fore_paid_pivIdx_append`) and sits at a known position of the base (`fore_paid_pivIdx_getElem`);
3. the test of the functional is the test of the chord: `foreT P … P = foreTest P.GS ∅`
   (`Finset.sdiff_self`) and `foreT P … Q = foreTest P.GS {v_t}` for `Q = revProblem P (v_t, v_{t-1})`
   (`Finset.sdiff_erase_self`, `l.head?.toFinset = {v_t}`);
4. the weight: the trajectory mass is `d^{-N}`, `N = r(x)+r(y)+3 ≤ 2r_e + 4` (`fd_depth_adj_le`),
   so `d^{-2r_e} ≤ d⁴ d^{-N}` (`fore_paid_weight_le`);
5. injectivity: the departure fixes the base, and the ear fixes the chord (`fd_ear_inj`).

The reversed half unfolds `revPsi` on `l = v_t :: v_{t-1} :: rest` (`dif_pos` from the chain); when
`|l| < 2` there is no reversed counted chord and the bound is `0 ≤ d⁴ Ψ_rev`
(`fore_revPsi_nonneg`, `fore_psi_nonneg`).

## Reused

* `SCForestForeDefs`: `fd_ear_spec` (forward), `fd_ear_inj`, `fd_arm_spec`, `fd_arm_cons`,
  `fd_depth_adj_le`, the definitions `fdEar`, `fdArm`, `fdEarF`, `fdEarR`, `FdCntF`, `FdCntR`;
  `fore_paid_ear_spec` is a copy of the proof of `fd_ear_spec` with a generic graph and root and the
  assignment hypothesis at the two roots only.
* `SCForestForeBase`: `forePsi`, `foreFE`, `foreCounted`, `foreT`, `foreTest`, `fore_psi_nonneg`,
  `fore_revPsi_nonneg`.
* `SCForestN_short_charged.lean` (private, copied with the prefix `fore_paid_`): `weight_le`,
  `rooted_not_mem`; the pattern of `per_dep` / `per_prefix` (chords to oriented pairs by
  `Finset.sum_image_le_of_nonneg`, then `Finset.sum_image` along an injective map).
* `Walks.mem_liveSet`; Mathlib `Finset.sum_sigma'`, `Finset.sum_image`,
  `Finset.sum_image_le_of_nonneg`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sdiff_self`,
  `Finset.sdiff_erase_self`, `Option.toFinset_some`, `List.idxOf_append_of_notMem`,
  `List.Nodup.idxOf_getElem`, `List.getElem?_idxOf`, `List.getElem?_reverse`, `List.getElem?_drop`,
  `List.getElem?_dropLast`, `List.head?_drop`, `List.getLast?_drop`, `List.dropLast_reverse`,
  `List.isChain_reverse`, `List.IsChain.drop`, `List.IsChain.imp_of_mem_imp`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

section forePaid

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## 1. Positions in lists -/

/-- The chronological index is unchanged by prepending vertices other than `z`. -/
lemma fore_paid_pivIdx_append {A B : List V} {z : V} (hz : z ∉ A) :
    pivIdx (A ++ B) z = pivIdx B z := by
  unfold pivIdx
  rw [List.idxOf_append_of_notMem hz, List.length_append]
  omega

/-- The chronological index of the vertex at a known position of a nodup list. -/
lemma fore_paid_pivIdx_getElem {L : List V} (hL : L.Nodup) {k : ℕ} {z : V}
    (hk : L[k]? = some z) : pivIdx L z = L.length - 1 - k := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hk
  unfold pivIdx
  rw [← hget, hL.idxOf_getElem k hlt]

/-- A member of `l` sits at its chronological index in `l.reverse`. -/
lemma fore_paid_rev_getElem {l : List V} {z : V} (hz : z ∈ l) :
    l.reverse[pivIdx l z]? = some z := by
  have h1 := List.idxOf_lt_length_of_mem hz
  unfold pivIdx
  rw [List.getElem?_reverse (by omega),
    show l.length - 1 - (l.length - 1 - l.idxOf z) = l.idxOf z by omega]
  exact List.getElem?_idxOf hz

/-- A member of `l` other than its head sits at its chronological index in `l.reverse.dropLast`. -/
lemma fore_paid_pi_getElem {l : List V} {z : V} (hz : z ∈ l) (hlt : pivIdx l z + 1 < l.length) :
    l.reverse.dropLast[pivIdx l z]? = some z := by
  rw [List.getElem?_dropLast, if_pos (by rw [List.length_reverse]; omega)]
  exact fore_paid_rev_getElem hz

/-- The prefix `P_j = l.drop (|l| - 1 - j)` at the index `j` of `z` starts with `z`. -/
lemma fore_paid_drop_head {l : List V} {z : V} (hz : z ∈ l) :
    (l.drop (l.length - 1 - pivIdx l z)).head? = some z := by
  have h1 := List.idxOf_lt_length_of_mem hz
  rw [List.head?_drop]
  unfold pivIdx
  rw [show l.length - 1 - (l.length - 1 - l.idxOf z) = l.idxOf z by omega]
  exact List.getElem?_idxOf hz

/-- An earlier member `z'` of `l` lies in the prefix `P_j` of a later one `z`, with the same
chronological index. -/
lemma fore_paid_drop_mem {l : List V} (hnd : l.Nodup) {z z' : V} (hz : z ∈ l) (hz' : z' ∈ l)
    (hlt : pivIdx l z' ≤ pivIdx l z) :
    z' ∈ l.drop (l.length - 1 - pivIdx l z) ∧
      pivIdx (l.drop (l.length - 1 - pivIdx l z)) z' = pivIdx l z' := by
  have h1 := List.idxOf_lt_length_of_mem hz
  have h2 := List.idxOf_lt_length_of_mem hz'
  have hn : l.length - 1 - pivIdx l z = l.idxOf z := by unfold pivIdx; omega
  have hle : l.idxOf z ≤ l.idxOf z' := by unfold pivIdx at hlt; omega
  rw [hn]
  have hk : (l.drop (l.idxOf z))[l.idxOf z' - l.idxOf z]? = some z' := by
    rw [List.getElem?_drop, show l.idxOf z + (l.idxOf z' - l.idxOf z) = l.idxOf z' by omega]
    exact List.getElem?_idxOf hz'
  refine ⟨List.mem_of_getElem? hk, ?_⟩
  rw [fore_paid_pivIdx_getElem (hnd.sublist (List.drop_sublist _ _)) hk, List.length_drop]
  unfold pivIdx
  omega

/-- A nonempty drop of a live list is live. -/
lemma fore_paid_drop_live {G : SimpleGraph V} {r : V} {l : List V} (hl : IsLive G r l) {n : ℕ}
    (hn : n < l.length) : IsLive G r (l.drop n) := by
  obtain ⟨h1, h2, h3⟩ := hl
  refine ⟨?_, h2.sublist (List.drop_sublist _ _), h3.drop n⟩
  rw [List.getLast?_drop, if_neg (by omega)]
  exact h1

/-- A vertex whose chronological index is not the last one is not the head. -/
lemma fore_paid_ne_head {l : List V} {v z : V} (hhd : l.head? = some v)
    (hlt : pivIdx l z + 1 < l.length) : z ≠ v := by
  rintro rfl
  cases l with
  | nil => simp at hhd
  | cons b l' =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    unfold pivIdx at hlt
    rw [List.idxOf_cons_self] at hlt
    simp only [List.length_cons] at hlt
    omega

/-! ## 2. Weights, the exterior, failing extensions -/

/-- `d^{-2 min(a,b)} ≤ d^4 d^{-(a+b+3)}` when `|a - b| ≤ 1` (copy of the private `weight_le` of
`SCForestN_short_charged.lean`). -/
lemma fore_paid_weight_le (hd : 2 ≤ d) {a b m : ℕ} (hab : a + b + 3 ≤ 2 * min a b + 4)
    (hm : m = a + b + 3) :
    ((d : ℝ)⁻¹) ^ (2 * min a b) ≤ (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ m := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hx0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hx1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
  have h1 : ((d : ℝ)⁻¹) ^ (2 * min a b + 4) ≤ ((d : ℝ)⁻¹) ^ m :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have h2 : ((d : ℝ)⁻¹) ^ (2 * min a b) = (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ (2 * min a b + 4) := by
    rw [pow_add, mul_comm ((d : ℝ) ^ 4), mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow,
      mul_one]
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `x` rooted in `H = G[S] − V(P_t)` from `X = N(P_t) ∖ P_t` lies off the path (copy of the private
`rooted_not_mem` of `SCForestN_short_charged.lean`). -/
lemma fore_paid_rooted_not_mem (P : DirectedProblem V d) (vs : Finset V) {x : V}
    (hx : Rooted (extG P vs) (extRoots P vs) x) : x ∉ vs := by
  obtain ⟨i, hi, ⟨p⟩⟩ := hx
  cases p with
  | nil => exact (Finset.mem_filter.1 hi).2.1
  | cons h _ => exact h.2.1

/-- The facts about a different-owner chord `s(x, y)` used by both orientations. -/
lemma fore_paid_pair (P : DirectedProblem V d) (l : List V) (a : ExtData V)
    (ha : extAdm d V P l a) {x y : V} (hch : s(x, y) ∈ chords (exH P l) (exX P l) a.1)
    (hso : ¬ SameOwner (exH P l) (exX P l) a.1 a.2 s(x, y)) :
    (exH P l).Adj x y ∧ Rooted (exH P l) (exX P l) x ∧ Rooted (exH P l) (exX P l) y ∧
      treeRoot (exH P l) (exX P l) a.1 x ≠ treeRoot (exH P l) (exX P l) a.1 y ∧
      treeRoot (exH P l) (exX P l) a.1 x ∈ exX P l ∧
      treeRoot (exH P l) (exX P l) a.1 y ∈ exX P l ∧
      a.2 (treeRoot (exH P l) (exX P l) a.1 x) ∈ l ∧
      a.2 (treeRoot (exH P l) (exX P l) a.1 y) ∈ l ∧
      depth (exH P l) (exX P l) x ≤ depth (exH P l) (exX P l) y + 1 ∧
      depth (exH P l) (exX P l) y ≤ depth (exH P l) (exX P l) x + 1 := by
  classical
  obtain ⟨hE, hR, -⟩ := (Finset.mem_filter.1 hch).2
  have hadj : (exH P l).Adj x y := (SimpleGraph.mem_edgeSet _).1 hE
  have hx := hR x (Sym2.mem_mk_left x y)
  have hy := hR y (Sym2.mem_mk_right x y)
  have hXx := (fd_arm_spec ha.1 _ x hx rfl).2.2.2.2.1
  have hXy := (fd_arm_spec ha.1 _ y hy rfl).2.2.2.2.1
  exact ⟨hadj, hx, hy, fun e => hso ⟨x, y, rfl, Or.inl e⟩, hXx, hXy,
    List.mem_toFinset.1 (ha.2 _ hXx).1, List.mem_toFinset.1 (ha.2 _ hXy).1,
    fd_depth_adj_le hy hadj, fd_depth_adj_le hx hadj.symm⟩

/-- Membership in `foreFE` from the five conditions. -/
lemma fore_paid_mem_foreFE (Q : DirectedProblem V d) {τ σ : List V} {z : V}
    (h1 : IsLive Q.GS Q.root σ) (h2 : τ <:+ σ) (h3 : z ∈ σ)
    (h4 : ∀ x, σ.head? = some x → Q.GS.Adj x z) (h5 : σ.tail.head? ≠ some z) :
    (σ, z) ∈ foreFE Q τ := by
  unfold foreFE
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨(Walks.mem_liveSet _).2 h1, Finset.mem_univ _⟩, h2, h3, h4, h5⟩

/-! ## 3. The ear as a failing extension (generic graph; assignment at the two roots only) -/

/-- **The ear is a failing extension of `P_j`**, for a generic graph `G` and root `r`. A copy of the
proof of `fd_ear_spec` in which the assignment hypothesis is required only at the two roots
`treeRoot x`, `treeRoot y` of the chord (in the reversed problem the roots assigned to the removed
vertex `v_t` are not adjacent to their pivot in `G[S ∖ {v_t}]`). -/
lemma fore_paid_ear_spec {H : SimpleGraph V} {X : Finset V} {par : V → Option V}
    (G : SimpleGraph V) (r : V) (hpar : IsBFSForest H X par)
    (hHG : ∀ a b, H.Adj a b → G.Adj a b) (vs : List V) (hout : ∀ v, Rooted H X v → v ∉ vs)
    (asg : V → V) {x y : V} (hax : G.Adj (asg (treeRoot H X par x)) (treeRoot H X par x))
    (hay : G.Adj (asg (treeRoot H X par y)) (treeRoot H X par y))
    (hxy : H.Adj x y) (hx : Rooted H X x) (hy : Rooted H X y)
    (hne : treeRoot H X par x ≠ treeRoot H X par y)
    {Pj : List V} (hPj : IsLive G r Pj) (hsub : ∀ v ∈ Pj, v ∈ vs)
    (hhead : Pj.head? = some (asg (treeRoot H X par y)))
    (hz : asg (treeRoot H X par x) ∈ Pj) :
    IsLive G r (fdEar H X par x y Pj) ∧ Pj <:+ fdEar H X par x y Pj ∧
      asg (treeRoot H X par x) ∈ fdEar H X par x y Pj ∧
      (∀ v, (fdEar H X par x y Pj).head? = some v → G.Adj v (asg (treeRoot H X par x))) ∧
      (fdEar H X par x y Pj).tail.head? ≠ some (asg (treeRoot H X par x)) ∧
      (fdEar H X par x y Pj).length = depth H X x + depth H X y + 2 + Pj.length := by
  obtain ⟨lx, cx, nx, gx, Xx, mx⟩ := fd_arm_spec hpar _ x hx rfl
  obtain ⟨ly, cy, ny, gy, Xy, my⟩ := fd_arm_spec hpar _ y hy rfl
  obtain ⟨rx, hrx⟩ := fd_arm_cons par (depth H X x) x
  obtain ⟨ry, hry⟩ := fd_arm_cons par (depth H X y) y
  have hσ : fdEar H X par x y Pj =
      (fdArm par (depth H X x) x).reverse ++ (fdArm par (depth H X y) y ++ Pj) := rfl
  have hA0 : (fdArm par (depth H X x) x).reverse ≠ [] := by simp [hrx]
  have hPj0 : Pj ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  obtain ⟨hPlast, hPnd, hPch⟩ := hPj
  have hAout : ∀ v ∈ fdArm par (depth H X x) x, v ∉ vs := fun v hv => hout v (mx v hv).1
  have hBout : ∀ v ∈ fdArm par (depth H X y) y, v ∉ vs := fun v hv => hout v (my v hv).1
  have hzvs : asg (treeRoot H X par x) ∈ vs := hsub _ hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hσ, List.getLast?_append_of_ne_nil _ (by simp [hPj0]),
        List.getLast?_append_of_ne_nil _ hPj0, hPlast]
    · rw [hσ, List.nodup_append, List.nodup_append]
      refine ⟨List.nodup_reverse.2 nx, ⟨ny, hPnd, ?_⟩, ?_⟩
      · intro a ha b hb hab
        subst hab
        exact hBout a ha (hsub a hb)
      · intro a ha b hb hab
        subst hab
        rw [List.mem_reverse] at ha
        rcases List.mem_append.1 hb with hb | hb
        · exact hne (((mx a ha).2.1).symm.trans ((my a hb).2.1))
        · exact hAout a ha (hsub a hb)
    · rw [hσ, List.isChain_append, List.isChain_append]
      refine ⟨?_, ⟨cy.imp (fun a b h => hHG a b h), hPch, ?_⟩, ?_⟩
      · rw [List.isChain_reverse]
        exact cx.imp (fun a b h => (hHG a b h).symm)
      · intro a ha b hb
        rw [gy] at ha
        rw [hhead] at hb
        simp only [Option.mem_def, Option.some.injEq] at ha hb
        subst ha hb
        exact hay.symm
      · intro a ha b hb
        rw [List.getLast?_reverse, hrx] at ha
        rw [List.head?_append, hry] at hb
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, Option.some_or] at ha hb
        subst ha hb
        exact hHG _ _ hxy
  · rw [hσ, ← List.append_assoc]
    exact List.suffix_append _ _
  · rw [hσ]
    exact List.mem_append_right _ (List.mem_append_right _ hz)
  · intro v hv
    rw [hσ, List.head?_append, List.head?_reverse, gx] at hv
    simp only [Option.some_or, Option.some.injEq] at hv
    subst hv
    exact hax.symm
  · intro hv
    rw [hσ, List.tail_append_of_ne_nil hA0, List.head?_append] at hv
    cases hT : (fdArm par (depth H X x) x).reverse.tail with
    | nil =>
      rw [hT, hry] at hv
      simp only [List.head?_nil, List.cons_append, List.head?_cons, Option.none_or,
        Option.some.injEq] at hv
      exact hBout y (by rw [hry]; exact List.mem_cons_self) (hv ▸ hzvs)
    | cons a rest =>
      rw [hT] at hv
      simp only [List.head?_cons, Option.some_or, Option.some.injEq] at hv
      have ha : a ∈ (fdArm par (depth H X x) x).reverse :=
        List.mem_of_mem_tail (by rw [hT]; exact List.mem_cons_self)
      exact hAout a (List.mem_reverse.1 ha) (hv ▸ hzvs)
  · rw [hσ]
    simp only [List.length_append, List.length_reverse, lx, ly]
    omega

/-! ## 4. The injection into the index set of the path functional -/

open Classical in
/-- **The injection.** A family of oriented chords `D`, each sent to a departure `sd p < |π|` and a
failing extension `(σ p, z p)` of the prefix at that departure whose stopped path passes the counted
test, with weight at most `c` times the trajectory mass `d^{-(|σ p| - sd p)}`, and with
`p ↦ (sd p, σ p)` injective on `D`, has total weight at most `c · forePsi`. -/
lemma fore_paid_inject (T : DirectedProblem V d → List V → ℕ → ℕ → Prop) (W : ℕ)
    (Q : DirectedProblem V d) (π : List V) (D : Finset (V × V)) (w : V × V → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (sd : V × V → ℕ) (σ : V × V → List V) (z : V × V → V)
    (hp : ∀ p ∈ D, sd p < π.length ∧
      (σ p, z p) ∈ foreFE Q (π.drop (π.length - 1 - sd p)) ∧
      foreCounted (T Q) W (σ p) (pivIdx (σ p) (z p)) (sd p) ∧
      w p ≤ c * ((d : ℝ)⁻¹) ^ ((σ p).length - sd p))
    (hinj : ∀ p ∈ D, ∀ p' ∈ D, sd p = sd p' → σ p = σ p' → p = p') :
    ∑ p ∈ D, w p ≤ c * forePsi T W Q π := by
  let g : V × V → (Σ _ : ℕ, List V × V) := fun p => ⟨sd p, (σ p, z p)⟩
  let G : (Σ _ : ℕ, List V × V) → ℝ := fun q =>
    if foreCounted (T Q) W q.2.1 (pivIdx q.2.1 q.2.2) q.1 then ((d : ℝ)⁻¹) ^ (q.2.1.length - q.1)
    else 0
  have hG0 : ∀ q, 0 ≤ G q := fun q => by
    simp only [G]
    split_ifs
    · positivity
    · exact le_rfl
  have hGg : ∀ p ∈ D, G (g p) = ((d : ℝ)⁻¹) ^ ((σ p).length - sd p) := fun p hpD => by
    simp only [G, g]
    rw [if_pos (hp p hpD).2.2.1]
  have hginj : Set.InjOn g D := by
    intro p hpD p' hpD' he
    have h1 : sd p = sd p' := congrArg (fun q : (Σ _ : ℕ, List V × V) => q.1) he
    have h2 : σ p = σ p' := congrArg (fun q : (Σ _ : ℕ, List V × V) => q.2.1) he
    exact hinj p hpD p' hpD' h1 h2
  have hsub : D.image g ⊆
      (range π.length).sigma (fun s => foreFE Q (π.drop (π.length - 1 - s))) := by
    intro q hq
    obtain ⟨p, hpD, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (hp p hpD).1, (hp p hpD).2.1⟩
  calc ∑ p ∈ D, w p ≤ ∑ p ∈ D, c * G (g p) :=
        Finset.sum_le_sum fun p hpD => by rw [hGg p hpD]; exact (hp p hpD).2.2.2
    _ = c * ∑ q ∈ D.image g, G q := by rw [Finset.sum_image hginj, Finset.mul_sum]
    _ ≤ c * ∑ q ∈ (range π.length).sigma (fun s => foreFE Q (π.drop (π.length - 1 - s))), G q :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hG0 q)) hc
    _ = c * forePsi T W Q π := by
        unfold forePsi
        rw [Finset.sum_sigma']

/-! ## 5. The forward orientation -/

open Classical in
/-- **[FD-PAID], forward.** -/
theorem fore_paid_fwd (hd : 2 ≤ d) (C₀ K₁ A : ℕ) (P : DirectedProblem V d) (l : List V)
    (hl : IsLive P.GS P.root l) (a : ExtData V) (ha : extAdm d V P l a) (h : ℕ) :
    ∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdCntF P C₀ K₁ A h l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      (d : ℝ) ^ 4 * forePsi (foreT P C₀ K₁ h) (2 * A * h) P l := by
  have hout : ∀ v, Rooted (exH P l) (exX P l) v → v ∉ l := fun v hv hvl =>
    fore_paid_rooted_not_mem P l.toFinset hv (List.mem_toFinset.2 hvl)
  have hasg' : ∀ i ∈ exX P l, a.2 i ∈ l ∧ P.GS.Adj (a.2 i) i := fun i hi =>
    ⟨List.mem_toFinset.1 (ha.2 i hi).1, (ha.2 i hi).2⟩
  have hHG : ∀ x y, (exH P l).Adj x y → P.GS.Adj x y := fun x y hxy => hxy.1
  set D : Finset (V × V) := univ.filter (fun p : V × V =>
    s(p.1, p.2) ∈ chords (exH P l) (exX P l) a.1 ∧
      ¬ SameOwner (exH P l) (exX P l) a.1 a.2 s(p.1, p.2) ∧
      ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 < ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 ∧
      foreCounted (foreTest P.GS ∅ C₀ K₁ h) (2 * A * h) (fdEarF P l a p.1 p.2)
        (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1) (ownIdx (exH P l) (exX P l) l a.1 a.2 p.2))
    with hD
  -- chords to oriented pairs
  have hA : ∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdCntF P C₀ K₁ A h l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      ∑ p ∈ D, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (Finset.sum_image_le_of_nonneg (s := D) (g := fun p : V × V => s(p.1, p.2))
        (f := fun e => ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e))
        (fun _ _ => by positivity))
    intro e he
    obtain ⟨hch, x, y, rfl, hso, hlt, hc⟩ := Finset.mem_filter.1 he
    exact Finset.mem_image.2
      ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hch, hso, hlt, hc⟩, rfl⟩
  -- one oriented pair
  have hone : ∀ p ∈ D, ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 < l.length ∧
      (fdEarF P l a p.1 p.2, a.2 (treeRoot (exH P l) (exX P l) a.1 p.1)) ∈
        foreFE P (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2)) ∧
      foreCounted (foreT P C₀ K₁ h P) (2 * A * h) (fdEarF P l a p.1 p.2)
        (pivIdx (fdEarF P l a p.1 p.2) (a.2 (treeRoot (exH P l) (exX P l) a.1 p.1)))
        (ownIdx (exH P l) (exX P l) l a.1 a.2 p.2) ∧
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) ≤
        (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ ((fdEarF P l a p.1 p.2).length -
          ownIdx (exH P l) (exX P l) l a.1 a.2 p.2) := by
    intro p hp
    obtain ⟨-, hch, hso, hlt, hc⟩ := Finset.mem_filter.1 hp
    obtain ⟨hadjxy, hx, hy, htr, hXx, hXy, hox, hoy, hd1, hd2⟩ :=
      fore_paid_pair P l a ha hch hso
    have hl0 : 0 < l.length := List.length_pos_of_mem hoy
    have hjl : ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 < l.length := by
      unfold ownIdx pivIdx; omega
    have hdrop := fore_paid_drop_mem hl.2.1 hoy hox hlt.le
    have hPj : IsLive P.GS P.root
        (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2)) :=
      fore_paid_drop_live hl (by omega)
    have hhead : (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2)).head? =
        some (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)) := fore_paid_drop_head hoy
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := fd_ear_spec P ha.1 hHG l hout a.2 hasg' hadjxy hx hy htr
      hPj (fun w hw => List.mem_of_mem_drop hw) hhead hdrop.1
    have hzA : a.2 (treeRoot (exH P l) (exX P l) a.1 p.1) ∉
        (fdArm a.1 (depth (exH P l) (exX P l) p.1) p.1).reverse := fun hm =>
      hout _ ((fd_arm_spec ha.1 _ p.1 hx rfl).2.2.2.2.2 _ (List.mem_reverse.1 hm)).1 hox
    have hzB : a.2 (treeRoot (exH P l) (exX P l) a.1 p.1) ∉
        fdArm a.1 (depth (exH P l) (exX P l) p.2) p.2 := fun hm =>
      hout _ ((fd_arm_spec ha.1 _ p.2 hy rfl).2.2.2.2.2 _ hm).1 hox
    have hpiv : pivIdx (fdEarF P l a p.1 p.2) (a.2 (treeRoot (exH P l) (exX P l) a.1 p.1)) =
        ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 := by
      show pivIdx ((fdArm a.1 (depth (exH P l) (exX P l) p.1) p.1).reverse ++
          (fdArm a.1 (depth (exH P l) (exX P l) p.2) p.2 ++
            l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2)))
          (a.2 (treeRoot (exH P l) (exX P l) a.1 p.1)) = _
      rw [fore_paid_pivIdx_append hzA, fore_paid_pivIdx_append hzB]
      exact hdrop.2
    refine ⟨hjl, fore_paid_mem_foreFE P ((Walks.mem_liveSet _).1 s1) s2 s3 s4 s5, ?_, ?_⟩
    · show foreCounted (foreTest P.GS (P.S \ P.S) C₀ K₁ h) (2 * A * h) _ _ _
      rw [Finset.sdiff_self, hpiv]
      exact hc
    · have hlen' : (fdEarF P l a p.1 p.2).length = depth (exH P l) (exX P l) p.1 +
          depth (exH P l) (exX P l) p.2 + 2 +
          (l.drop (l.length - 1 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2)).length := s6
      simp only [edgeDepth, Sym2.lift_mk]
      exact fore_paid_weight_le hd (by omega) (by rw [hlen', List.length_drop]; omega)
  -- injectivity
  have hinj : ∀ p ∈ D, ∀ p' ∈ D, ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 =
      ownIdx (exH P l) (exX P l) l a.1 a.2 p'.2 →
      fdEarF P l a p.1 p.2 = fdEarF P l a p'.1 p'.2 → p = p' := by
    intro p hp p' hp' hs' hσ'
    obtain ⟨-, hch, hso, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hch', hso', -⟩ := Finset.mem_filter.1 hp'
    obtain ⟨-, hx, hy, htr, -⟩ := fore_paid_pair P l a ha hch hso
    obtain ⟨-, hx', hy', htr', -⟩ := fore_paid_pair P l a ha hch' hso'
    unfold fdEarF at hσ'
    rw [← hs'] at hσ'
    obtain ⟨e1, e2⟩ := fd_ear_inj ha.1 hx hy hx' hy' htr htr' hσ'
    exact Prod.ext e1 e2
  refine le_trans hA ?_
  exact fore_paid_inject (foreT P C₀ K₁ h) (2 * A * h) P l D _ (by positivity)
    (fun p => ownIdx (exH P l) (exX P l) l a.1 a.2 p.2) (fun p => fdEarF P l a p.1 p.2)
    (fun p => a.2 (treeRoot (exH P l) (exX P l) a.1 p.1)) hone hinj

/-! ## 6. The reversed orientation -/

open Classical in
/-- **[FD-PAID], reversed.** -/
theorem fore_paid_rev (hd : 2 ≤ d) (C₀ K₁ A : ℕ) (P : DirectedProblem V d) (l : List V)
    (hl : IsLive P.GS P.root l) (a : ExtData V) (ha : extAdm d V P l a) (h : ℕ) :
    ∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdCntR P C₀ K₁ A h l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      (d : ℝ) ^ 4 * revPsi P (forePsi (foreT P C₀ K₁ h) (2 * A * h)) l := by
  have hout : ∀ v, Rooted (exH P l) (exX P l) v → v ∉ l := fun v hv hvl =>
    fore_paid_rooted_not_mem P l.toFinset hv (List.mem_toFinset.2 hvl)
  have hasg' : ∀ i ∈ exX P l, a.2 i ∈ l ∧ P.GS.Adj (a.2 i) i := fun i hi =>
    ⟨List.mem_toFinset.1 (ha.2 i hi).1, (ha.2 i hi).2⟩
  set D : Finset (V × V) := univ.filter (fun p : V × V =>
    s(p.1, p.2) ∈ chords (exH P l) (exX P l) a.1 ∧
      ¬ SameOwner (exH P l) (exX P l) a.1 a.2 s(p.1, p.2) ∧
      ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 < ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 ∧
      ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 + 1 < l.length ∧
      foreCounted (foreTest P.GS l.head?.toFinset C₀ K₁ h) (2 * A * h) (fdEarR P l a p.1 p.2)
        (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2)
        (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1))
    with hD
  -- chords to oriented pairs
  have hA : ∑ e ∈ (chords (exH P l) (exX P l) a.1).filter (FdCntR P C₀ K₁ A h l a),
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e) ≤
      ∑ p ∈ D, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (Finset.sum_image_le_of_nonneg (s := D) (g := fun p : V × V => s(p.1, p.2))
        (f := fun e => ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) e))
        (fun _ _ => by positivity))
    intro e he
    obtain ⟨hch, x, y, rfl, hso, hlt, hjt, hc⟩ := Finset.mem_filter.1 he
    exact Finset.mem_image.2
      ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hch, hso, hlt, hjt, hc⟩, rfl⟩
  refine le_trans hA ?_
  by_cases hlen : 2 ≤ l.length
  swap
  · have h0 : ∑ p ∈ D, ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        exfalso
        obtain ⟨-, -, -, hlt, hjt, -⟩ := Finset.mem_filter.1 hp
        omega
    rw [h0]
    exact mul_nonneg (by positivity)
      (fore_revPsi_nonneg P _ (fun Q π => fore_psi_nonneg _ _ Q π) l)
  -- `l = v_t :: v_{t-1} :: rest`
  obtain ⟨v, u, rest, hlv⟩ : ∃ v u rest, l = v :: u :: rest := by
    rcases l with _ | ⟨v, _ | ⟨u, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨v, u, rest, rfl⟩
  have hnd : (v :: u :: rest).Nodup := hlv ▸ hl.2.1
  have hchl : (v :: u :: rest).IsChain P.GS.Adj := hlv ▸ hl.2.2
  have hadj : P.GS.Adj v u := (List.isChain_cons_cons.1 hchl).1
  have hvu : v ∉ u :: rest := (List.nodup_cons.1 hnd).1
  have hvl : v ∈ l := by rw [hlv]; exact List.mem_cons_self
  have hhd : l.head? = some v := by rw [hlv]; rfl
  have hvS : v ∈ P.S := hadj.2.1
  have htail : l.tail = u :: rest := by rw [hlv]; rfl
  have hrev : revPsi P (forePsi (foreT P C₀ K₁ h) (2 * A * h)) l =
      forePsi (foreT P C₀ K₁ h) (2 * A * h) (revProblem P ⟨hadj.1, hadj.2.2⟩)
        l.reverse.dropLast := by
    rw [hlv]
    simp only [revPsi]
    rw [dif_pos hadj]
  rw [hrev]
  set Q := revProblem P ⟨hadj.1, hadj.2.2⟩ with hQdef
  -- adjacency in the reversed problem
  have hQ : ∀ x y, P.GS.Adj x y → x ≠ v → y ≠ v → Q.GS.Adj x y := fun x y hxy hxv hyv => by
    show P.G.Adj x y ∧ x ∈ P.S.erase v ∧ y ∈ P.S.erase v
    exact ⟨hxy.1, Finset.mem_erase.2 ⟨hxv, hxy.2.1⟩, Finset.mem_erase.2 ⟨hyv, hxy.2.2⟩⟩
  have hHGQ : ∀ x y, (exH P l).Adj x y → Q.GS.Adj x y := fun x y hxy =>
    hQ x y hxy.1 (fun e => hxy.2.1 (by rw [e]; exact List.mem_toFinset.2 hvl))
      (fun e => hxy.2.2 (by rw [e]; exact List.mem_toFinset.2 hvl))
  -- the reversed path `π = [v_0, …, v_{t-1}]`
  have hπ : l.reverse.dropLast = (u :: rest).reverse := by rw [List.dropLast_reverse, htail]
  have hπlen : l.reverse.dropLast.length = l.length - 1 := by
    rw [List.length_dropLast, List.length_reverse]
  have hπlive : IsLive Q.GS u l.reverse.dropLast := by
    rw [hπ]
    have hnd' : (u :: rest).Nodup := (List.nodup_cons.1 hnd).2
    have hch' : (u :: rest).IsChain P.GS.Adj := (List.isChain_cons_cons.1 hchl).2
    refine ⟨by simp, List.nodup_reverse.2 hnd', ?_⟩
    have hrc : (u :: rest).reverse.IsChain P.GS.Adj :=
      List.isChain_reverse.2 (hch'.imp fun x y hxy => hxy.symm)
    refine hrc.imp_of_mem_imp fun x y hx hy hxy => ?_
    exact hQ x y hxy (fun e => hvu (by rw [← e]; exact List.mem_reverse.1 hx))
      (fun e => hvu (by rw [← e]; exact List.mem_reverse.1 hy))
  have hπnd : l.reverse.dropLast.Nodup := hπlive.2.1
  -- one oriented pair
  have hone : ∀ p ∈ D, l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 <
        l.reverse.dropLast.length ∧
      (fdEarR P l a p.1 p.2, a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)) ∈
        foreFE Q (l.reverse.dropLast.drop (l.reverse.dropLast.length - 1 -
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1))) ∧
      foreCounted (foreT P C₀ K₁ h Q) (2 * A * h) (fdEarR P l a p.1 p.2)
        (pivIdx (fdEarR P l a p.1 p.2) (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)))
        (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1) ∧
      ((d : ℝ)⁻¹) ^ (2 * edgeDepth (exH P l) (exX P l) s(p.1, p.2)) ≤
        (d : ℝ) ^ 4 * ((d : ℝ)⁻¹) ^ ((fdEarR P l a p.1 p.2).length -
          (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1)) := by
    intro p hp
    obtain ⟨-, hch, hso, hlt, hjt, hc⟩ := Finset.mem_filter.1 hp
    obtain ⟨hadjxy, hx, hy, htr, hXx, hXy, hox, hoy, hd1, hd2⟩ :=
      fore_paid_pair P l a ha hch hso
    have hidx : l.reverse.dropLast.length - 1 -
        (l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1) =
        ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 := by
      rw [hπlen]; omega
    rw [hidx]
    have hi1 : ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 + 1 < l.length := by omega
    have hxv : a.2 (treeRoot (exH P l) (exX P l) a.1 p.1) ≠ v := fore_paid_ne_head hhd hi1
    have hyv : a.2 (treeRoot (exH P l) (exX P l) a.1 p.2) ≠ v := fore_paid_ne_head hhd hjt
    have hρx : treeRoot (exH P l) (exX P l) a.1 p.1 ≠ v := fun e =>
      (Finset.mem_filter.1 hXx).2.1 (by rw [e]; exact List.mem_toFinset.2 hvl)
    have hρy : treeRoot (exH P l) (exX P l) a.1 p.2 ≠ v := fun e =>
      (Finset.mem_filter.1 hXy).2.1 (by rw [e]; exact List.mem_toFinset.2 hvl)
    have hax : Q.GS.Adj (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2))
        (treeRoot (exH P l) (exX P l) a.1 p.2) := hQ _ _ (hasg' _ hXy).2 hyv hρy
    have hay : Q.GS.Adj (a.2 (treeRoot (exH P l) (exX P l) a.1 p.1))
        (treeRoot (exH P l) (exX P l) a.1 p.1) := hQ _ _ (hasg' _ hXx).2 hxv hρx
    have hPi : IsLive Q.GS u
        (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1)) :=
      fore_paid_drop_live hπlive (by rw [hπlen]; omega)
    have hhead : (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1)).head? =
        some (a.2 (treeRoot (exH P l) (exX P l) a.1 p.1)) := by
      rw [List.head?_drop]
      exact fore_paid_pi_getElem hox hi1
    have hzj : (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1))[
        ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1]? =
        some (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)) := by
      rw [List.getElem?_drop, show ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 +
        (ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1) =
        ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 by omega]
      exact fore_paid_pi_getElem hoy hjt
    have hpivd : pivIdx (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1))
        (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)) =
        l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 := by
      rw [fore_paid_pivIdx_getElem (hπnd.sublist (List.drop_sublist _ _)) hzj, List.length_drop,
        hπlen]
      omega
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := fore_paid_ear_spec Q.GS u ha.1 hHGQ l hout a.2 hax hay
      hadjxy.symm hy hx htr.symm hPi
      (fun w hw => List.mem_reverse.1 (List.mem_of_mem_dropLast (List.mem_of_mem_drop hw)))
      hhead (List.mem_of_getElem? hzj)
    have hzA : a.2 (treeRoot (exH P l) (exX P l) a.1 p.2) ∉
        (fdArm a.1 (depth (exH P l) (exX P l) p.2) p.2).reverse := fun hm =>
      hout _ ((fd_arm_spec ha.1 _ p.2 hy rfl).2.2.2.2.2 _ (List.mem_reverse.1 hm)).1 hoy
    have hzB : a.2 (treeRoot (exH P l) (exX P l) a.1 p.2) ∉
        fdArm a.1 (depth (exH P l) (exX P l) p.1) p.1 := fun hm =>
      hout _ ((fd_arm_spec ha.1 _ p.1 hx rfl).2.2.2.2.2 _ hm).1 hoy
    have hpiv : pivIdx (fdEarR P l a p.1 p.2) (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)) =
        l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.2 := by
      show pivIdx ((fdArm a.1 (depth (exH P l) (exX P l) p.2) p.2).reverse ++
          (fdArm a.1 (depth (exH P l) (exX P l) p.1) p.1 ++
            l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1)))
          (a.2 (treeRoot (exH P l) (exX P l) a.1 p.2)) = _
      rw [fore_paid_pivIdx_append hzA, fore_paid_pivIdx_append hzB, hpivd]
    refine ⟨by rw [hπlen]; omega, fore_paid_mem_foreFE Q s1 s2 s3 s4 s5, ?_, ?_⟩
    · show foreCounted (foreTest P.GS (P.S \ P.S.erase v) C₀ K₁ h) (2 * A * h) _ _ _
      rw [Finset.sdiff_erase_self hvS, hpiv]
      rw [hhd, Option.toFinset_some] at hc
      exact hc
    · have hlen' : (fdEarR P l a p.1 p.2).length = depth (exH P l) (exX P l) p.2 +
          depth (exH P l) (exX P l) p.1 + 2 +
          (l.reverse.dropLast.drop (ownIdx (exH P l) (exX P l) l a.1 a.2 p.1)).length := s6
      simp only [edgeDepth, Sym2.lift_mk]
      exact fore_paid_weight_le hd (by omega)
        (by rw [hlen', List.length_drop, hπlen]; omega)
  -- injectivity
  have hinj : ∀ p ∈ D, ∀ p' ∈ D, l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 =
      l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p'.1 →
      fdEarR P l a p.1 p.2 = fdEarR P l a p'.1 p'.2 → p = p' := by
    intro p hp p' hp' hs' hσ'
    obtain ⟨-, hch, hso, hlt, hjt, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hch', hso', hlt', hjt', -⟩ := Finset.mem_filter.1 hp'
    obtain ⟨-, hx, hy, htr, -⟩ := fore_paid_pair P l a ha hch hso
    obtain ⟨-, hx', hy', htr', -⟩ := fore_paid_pair P l a ha hch' hso'
    have hii : ownIdx (exH P l) (exX P l) l a.1 a.2 p.1 =
        ownIdx (exH P l) (exX P l) l a.1 a.2 p'.1 := by omega
    unfold fdEarR at hσ'
    rw [← hii] at hσ'
    obtain ⟨e1, e2⟩ := fd_ear_inj ha.1 hy hx hy' hx' htr.symm htr'.symm hσ'
    exact Prod.ext e2 e1
  exact fore_paid_inject (foreT P C₀ K₁ h) (2 * A * h) Q l.reverse.dropLast D _ (by positivity)
    (fun p => l.length - 2 - ownIdx (exH P l) (exX P l) l a.1 a.2 p.1)
    (fun p => fdEarR P l a p.1 p.2) (fun p => a.2 (treeRoot (exH P l) (exX P l) a.1 p.2))
    hone hinj

end forePaid

/-! ## 7. The node -/

/-- **[FD-PAID] Counted successes are paid by the path functionals** (forest.md §2.3: "On the actual
pivot prefix charge each remaining ear to its prescribed forecast … The mass is `d^{-N}` and the
multiplicity is bounded as in §2.1. This pays for those ears whose success is counted"). -/
theorem fore_paid {d : ℕ} (hd : 2 ≤ d) : ForePaidStmt d := by
  intro C₀ K₁ A V _ _ P l hl a ha h hh
  exact ⟨fore_paid_fwd hd C₀ K₁ A P l hl a ha h, fore_paid_rev hd C₀ K₁ A P l hl a ha h⟩

/-- The same theorem under the task name (`fore_paid_proof`): the frozen statement of `fore_paid`
(`SCForestSubNodes.lean` l. 79, proposition `ForePaidStmt d` of `SCForestForeDefs.lean` l. 528). -/
theorem fore_paid_proof {d : ℕ} (hd : 2 ≤ d) : ForePaidStmt d :=
  fore_paid hd

end N
end SCForest
end CritFPTAS
