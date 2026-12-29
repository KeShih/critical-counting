import CritFPTAS.SCForestCoreBase

/-!
# SC-FOREST node [SAME] `samebound` (obligation `scforest`, round 2)

Frozen statement: `core_of_f10_aux.SameBoundStmt d` (`lean/CritFPTAS/SCForestCoreBase.lean:244`,
sha256 `f376dfac6bc8310b0b4ca0d0b91d13ad3a3a2d5aa776f7114b7cd9d13888269e`); template
`lean/CritFPTAS/SCForestSubNodes.lean:108` (sha256
`ac747d4fbbfc063a11bbe95ee6d9942e58638e28529c6d425ef6a3fedb24cd8b`); plan signature
(`scratch/scforest/plan2/PlanSigs2.lean:36`)
`theorem samebound {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) :
core_of_f10_aux.SameBoundStmt d`. Proved here as `N.samebound` and `N.samebound_proof` (same
type), with the one `may_assume` hypothesis `H_ear_traj` ([EAR-TRAJ], `EarTrajStmt`,
`SCForestDefsNodes.lean:231`).

Source (forest.md §4): "For all the same-owner terms, the weighted repeat argument preceding (F9)
works without summing over depths"; §1: "The mass `d^{-m}` times `d^{-a}` therefore pays a fixed
multiple of the desired `d^{-2min(r(x),r(y))}`".

## Proof

Fix a bare-live word `w` of length `t`, its path `L = v_t :: l` (`|l| = t`) and the own forest
`F = oforest L` with parent step `f`.

* **Route (deterministic, `samebound_route_spec`).** For a chord `e = s(x, y)` of `F` owned by
  `v_t` at both ends, oriented `r(y) ≤ r(x)` (`samebound_ori`), both arms end at `v_t`
  (`arm_own`, `own_mem_head`). Let `k` (`samebound_k`) be the first index with `f^k y` in the base
  `B = armList x r(x) ++ L` (the arm of `x`, then the path); `k ≤ r(y)` since `f^{r(y)} y = v_t`, and
  `k ≥ 1` because `y` on the arm of `x` would make `e` a forest edge (or a loop). The route is
  `σ = (armList y k).reverse ++ B` (`hRoute F L x y r(x) k`) and the failing vertex is the meeting
  point `m = f^k y = f^i x`, of depth `a = r(y) − k`. Then `σ` is a live list extending `L`, its head
  `f^{k−1} y` is adjacent to `m`, its second vertex is not `m`, `|σ| = k + r(x) + t + 1` and
  `pivIdx σ m = t + a`. Hence `|w(e)| = d^{-(r(x)+r(y)+1)} = d^{-(|σ|−t)} · d^{-a}`.
* **Injectivity (`samebound_route_inj`).** `|σ|` and `pivIdx σ m` give `k + r(x)` and `r(y) − k`;
  with `r(y) ≤ r(x) ≤ r(y) + 1` this fixes `k`, `r(x)`, `r(y)`, hence the two blocks of `σ`
  (`List.append_inj`) and their heads `x`, `y`.
* **Forecasts (`samebound_perj`).** [EAR-TRAJ] (ii) at horizon `n = |V|` and every lag `a < |V|`
  bounds the route masses with `pivIdx = t + a` by `fcast |V| (lagIInd P a) t w`; linearity of
  `condE` (`s1_condE_sum`, `s1_condE_smul`) turns the `d^{-a}`-weighted sum into
  `Yf P t w = fcast |V| (Ylag P) t w`. The factor `2` of the statement is slack (`Yf ≥ 0`).

`hd` is not used (the statement holds for every `d`).

Reused (exact names): `core_of_f10_aux.oforest_spec`, `.arm_spec`, `.arm_step`, `.arm_end`,
`.arm_own`, `.arm_iter`, `.arm_iter_adj`, `.armList`, `.armList_length`, `.mem_armList`,
`.armList_head`, `.armList_getLast`, `.armList_chain`, `.armList_nodup`, `.armList_spec`,
`.own_mem_head`, `.hRoute`, `.depth_adj`, `.live_lt_card`, `.Yf_nonneg`, `.sameSum`, `.Yf`,
`.Ylag`; `SCGreen.bare_path_mass_spec`, `SCGreen.fcast`, `SCGreen.lagIInd`; `s1_condE_sum`,
`s1_condE_smul` (ScaleLemma1); `Walks.mem_liveSet`; the proof patterns of
`core_of_f10_aux.hbound` / `hRoute_spec` / `hRoute_inj` and of `N.same_charged_perj` /
`N.same_charged_fcast_Y` (node file `SCForestN_same_charged.lean`, copied, since node files do not
import each other). Mathlib/core: `Nat.sInf_mem`, `Nat.sInf_le`, `Nat.notMem_of_lt_sInf`,
`List.idxOf_append_of_notMem`, `List.idxOf_cons_self`, `List.append_inj`,
`List.append_cancel_right`, `List.reverse_inj`, `List.nodup_append`, `List.isChain_append`,
`List.isChain_reverse`, `Finset.sum_image`, `Finset.sum_fiberwise_of_maps_to`, `Sym2.ind`,
`Sym2.eq_swap`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen core_of_f10_aux

/-! ## List bookkeeping -/

section lists

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `armList` splits at any index. -/
lemma samebound_armList_split (par : V → Option V) : ∀ (x : V) (i m : ℕ),
    armList par x (i + m) = armList par x i ++ armList par ((fun y => (par y).getD y)^[i] x) m
  | x, 0, m => by simp [armList]
  | x, i + 1, m => by
    have e1 : armList par x (i + 1 + m) = x :: armList par ((par x).getD x) (i + m) := by
      rw [show i + 1 + m = (i + m) + 1 by omega]; rfl
    have e2 : armList par x (i + 1) = x :: armList par ((par x).getD x) i := rfl
    rw [e1, e2, samebound_armList_split par ((par x).getD x) i m, Function.iterate_succ_apply]
    rfl

/-- The vertex `f^i x` (`i ≤ n`) splits `armList x n ++ M` when `M` starts at `f^n x`. -/
lemma samebound_split_at (par : V → Option V) (x : V) {M : List V} {n i : ℕ} (hi : i ≤ n)
    (hend : M.head? = some ((fun y => (par y).getD y)^[n] x)) :
    ∃ B', armList par x n ++ M = armList par x i ++ ((fun y => (par y).getD y)^[i] x) :: B' := by
  rcases Nat.lt_or_ge i n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - i - 1, by omega⟩
    rw [samebound_armList_split par x i (m + 1)]
    refine ⟨armList par ((par ((fun y => (par y).getD y)^[i] x)).getD
      ((fun y => (par y).getD y)^[i] x)) m ++ M, ?_⟩
    rw [List.append_assoc]
    try rfl
  · obtain rfl : i = n := le_antisymm hi h
    cases M with
    | nil => simp at hend
    | cons a M =>
      simp only [List.head?_cons, Option.some.injEq] at hend
      exact ⟨M, by rw [hend]⟩

/-- The second vertex of `P ++ Q` lies in `P` when `|P| ≥ 2`. -/
lemma samebound_tail_head {α : Type*} (P Q : List α) (h : 2 ≤ P.length) :
    ∃ a ∈ P, (P ++ Q).tail.head? = some a := by
  rcases P with _ | ⟨a, _ | ⟨b, P⟩⟩
  · simp at h
  · simp at h
  · exact ⟨b, by simp, rfl⟩

end lists

/-! ## The route of a same-owner chord -/

section route

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The first index `k` at which the arm of `y` meets the base `armList x r(x) ++ L` (the arm of
`x`, then the path); `0` if it never does. -/
noncomputable def samebound_k (G : SimpleGraph V) (L : List V) (x y : V) : ℕ :=
  sInf {j : ℕ | (fun z => (oforest G L z).getD z)^[j] y ∈
    armList (oforest G L) x (depth G L.toFinset x) ++ L}

/-- **The route of a same-owner chord `s(x, y)`**, `r(y) ≤ r(x)` (forest.md §1: "follow a route
from its assigned pivot to an endpoint `x`, cross to `y` and follow the parents back to the first
repeat"): from `v_t` up the arm of `x` to `x`, across to `y`, down the arm of `y` to just above the
meeting point, which is the failing vertex. -/
noncomputable def samebound_route (G : SimpleGraph V) (L : List V) (x y : V) : List V × V :=
  hRoute (oforest G L) L x y (depth G L.toFinset x) (samebound_k G L x y)

/-- **The route is a failing extension** with `|σ| = k + r(x) + |L|` and
`pivIdx σ m + k = r(y) + |L| − 1`. -/
lemma samebound_route_spec {v : V} {l : List V} (hN : (v :: l).Nodup)
    (hC : (v :: l).IsChain G.Adj) {x y : V}
    (he : s(x, y) ∈ fullChords G (v :: l) (oforest G (v :: l)))
    (hx : Own G (v :: l) x) (hy : Own G (v :: l) y)
    (hxy : depth G (v :: l).toFinset y ≤ depth G (v :: l).toFinset x) :
    1 ≤ samebound_k G (v :: l) x y ∧
    samebound_k G (v :: l) x y ≤ depth G (v :: l).toFinset y ∧
    depth G (v :: l).toFinset x ≤ depth G (v :: l).toFinset y + 1 ∧
    (samebound_route G (v :: l) x y).1 =
      (armList (oforest G (v :: l)) y (samebound_k G (v :: l) x y)).reverse ++
        (armList (oforest G (v :: l)) x (depth G (v :: l).toFinset x) ++ v :: l) ∧
    (samebound_route G (v :: l) x y).1.Nodup ∧
    (samebound_route G (v :: l) x y).1.IsChain G.Adj ∧
    (samebound_route G (v :: l) x y).1.getLast? = (v :: l).getLast? ∧
    (v :: l) <:+ (samebound_route G (v :: l) x y).1 ∧
    (samebound_route G (v :: l) x y).2 ∈ (samebound_route G (v :: l) x y).1 ∧
    (∀ a, (samebound_route G (v :: l) x y).1.head? = some a →
      G.Adj a (samebound_route G (v :: l) x y).2) ∧
    (samebound_route G (v :: l) x y).1.tail.head? ≠ some (samebound_route G (v :: l) x y).2 ∧
    (samebound_route G (v :: l) x y).1.length =
      samebound_k G (v :: l) x y + depth G (v :: l).toFinset x + (v :: l).length ∧
    pivIdx (samebound_route G (v :: l) x y).1 (samebound_route G (v :: l) x y).2 +
      samebound_k G (v :: l) x y = depth G (v :: l).toFinset y + l.length := by
  classical
  have hF := oforest_spec (G := G) hC
  have hσ1 : (samebound_route G (v :: l) x y).1 =
      (armList (oforest G (v :: l)) y (samebound_k G (v :: l) x y)).reverse ++
        (armList (oforest G (v :: l)) x (depth G (v :: l).toFinset x) ++ v :: l) := by
    simp only [samebound_route, hRoute, List.append_assoc]
  have hσ2 : (samebound_route G (v :: l) x y).2 =
      (fun z => (oforest G (v :: l) z).getD z)^[samebound_k G (v :: l) x y] y := rfl
  rw [hσ2, hσ1]
  set L := v :: l with hL
  set F := oforest G L with hFdef
  set k := samebound_k G L x y with hk
  -- the chord
  obtain ⟨hch, -⟩ := Finset.mem_filter.1 he
  obtain ⟨-, hadj, hrt, hnf⟩ : s(x, y) ∈ (univ : Finset (Sym2 V)) ∧ s(x, y) ∈ G.edgeSet ∧
      (∀ z ∈ s(x, y), Rooted G L.toFinset z) ∧ ¬ IsForestEdge F s(x, y) :=
    Finset.mem_filter.1 hch
  have hxy' : G.Adj x y := hadj
  have hxr : Rooted G L.toFinset x := hrt x (Sym2.mem_mk_left x y)
  have hyr : Rooted G L.toFinset y := hrt y (Sym2.mem_mk_right x y)
  have hrxle : depth G L.toFinset x ≤ depth G L.toFinset y + 1 := depth_adj hxy' hyr
  -- the arms
  have hyit : ∀ j, j ≤ depth G L.toFinset y →
      depth G L.toFinset ((fun z => (F z).getD z)^[j] y) + j = depth G L.toFinset y :=
    fun j hj => (arm_iter hF.1 hyr hj).2
  have hxit : ∀ i, i ≤ depth G L.toFinset x →
      depth G L.toFinset ((fun z => (F z).getD z)^[i] x) + i = depth G L.toFinset x :=
    fun i hi => (arm_iter hF.1 hxr hi).2
  have hyown : ∀ j, j ≤ depth G L.toFinset y → Own G L ((fun z => (F z).getD z)^[j] y) := by
    intro j hj
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hyr j hj
    have := (arm_own hF hyr j hj).2 hy
    rwa [e] at this
  have hxend : (fun z => (F z).getD z)^[depth G L.toFinset x] x = v := by
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hxr (depth G L.toFinset x) le_rfl
    have hm := arm_end hF.1 hxr
    have ho := (arm_own hF hxr (depth G L.toFinset x) le_rfl).2 hx
    rw [← e]; exact own_mem_head hN ho hm
  have hyend : (fun z => (F z).getD z)^[depth G L.toFinset y] y = v := by
    obtain ⟨e, -, -⟩ := arm_spec hF.1 hyr (depth G L.toFinset y) le_rfl
    have hm := arm_end hF.1 hyr
    have ho := (arm_own hF hyr (depth G L.toFinset y) le_rfl).2 hy
    rw [← e]; exact own_mem_head hN ho hm
  -- owned vertices of the base lie on the arm of `x`
  have honB : ∀ z ∈ armList F x (depth G L.toFinset x) ++ L, Own G L z →
      ∃ i ≤ depth G L.toFinset x, (fun z => (F z).getD z)^[i] x = z := by
    intro z hz ho
    rcases List.mem_append.1 hz with h | h
    · obtain ⟨i, hi, hiz⟩ := (mem_armList F x _ z).1 h
      exact ⟨i, hi.le, hiz⟩
    · refine ⟨depth G L.toFinset x, le_rfl, ?_⟩
      rw [hxend]; exact (own_mem_head hN ho (List.mem_toFinset.2 h)).symm
  -- the first meeting index `k`
  have hkdef : k = sInf {j : ℕ | (fun z => (F z).getD z)^[j] y ∈
      armList F x (depth G L.toFinset x) ++ L} := rfl
  have hS : depth G L.toFinset y ∈ {j : ℕ | (fun z => (F z).getD z)^[j] y ∈
      armList F x (depth G L.toFinset x) ++ L} := by
    show (fun z => (F z).getD z)^[depth G L.toFinset y] y ∈ armList F x (depth G L.toFinset x) ++ L
    rw [hyend]; exact List.mem_append_right _ (by simp [hL])
  have hkB : (fun z => (F z).getD z)^[k] y ∈ armList F x (depth G L.toFinset x) ++ L := by
    rw [hkdef]; exact Nat.sInf_mem ⟨_, hS⟩
  have hkle : k ≤ depth G L.toFinset y := by rw [hkdef]; exact Nat.sInf_le hS
  have hkmin : ∀ j < k, (fun z => (F z).getD z)^[j] y ∉ armList F x (depth G L.toFinset x) ++ L := by
    intro j hj; rw [hkdef] at hj; exact Nat.notMem_of_lt_sInf hj
  -- `k ≥ 1`: `y` is not on the arm of `x`
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hyB : y ∈ armList F x (depth G L.toFinset x) ++ L := by
      have := hkB; rw [hk0'] at this; exact this
    obtain ⟨i, hi, hiy⟩ := honB y hyB hy
    have h1 := hxit i hi
    rw [hiy] at h1
    rcases Nat.lt_or_ge i 1 with hi0 | hi1
    · obtain rfl : i = 0 := by omega
      exact hxy'.ne hiy
    · obtain rfl : i = 1 := by omega
      apply hnf
      refine ⟨x, y, rfl, ?_⟩
      have hstep := (arm_step hF.1 hxr (k := 0) (by omega)).1
      have e0 : armAt G L.toFinset F x 0 = x := by simp [armAt]
      have e1 : armAt G L.toFinset F x 1 = y := by rw [(arm_spec hF.1 hxr 1 hi).1]; exact hiy
      rw [e0, e1] at hstep
      exact hstep
  -- the meeting point `m = f^k y = f^i x`
  have hzown := hyown k hkle
  obtain ⟨i, hi, hiz⟩ := honB _ hkB hzown
  have hdz1 := hyit k hkle
  have hdz2 := hxit i hi
  rw [hiz] at hdz2
  have hrx1 : 1 ≤ depth G L.toFinset x := by omega
  -- the two blocks
  have hAlen : (armList F y k).length = k := armList_length F y k
  have hAn : (armList F y k).Nodup := armList_nodup F y k fun i j hi hj hij => by
    have h1 := hyit i (by omega)
    have h2 := hyit j (by omega)
    rw [hij] at h1; omega
  have hAc : (armList F y k).IsChain G.Adj :=
    armList_chain F y k fun j hj => arm_iter_adj hF.1 hyr (by omega)
  have hAB : ∀ a ∈ armList F y k, a ∉ armList F x (depth G L.toFinset x) ++ L := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := (mem_armList F y k a).1 ha
    exact hkmin j hj
  obtain ⟨hXc, hXn, hXo⟩ := armList_spec hF.1 hxr
  have hXL : ∀ z ∈ armList F x (depth G L.toFinset x), z ∉ L :=
    fun z hz h => hXo z hz (List.mem_toFinset.2 h)
  have hBn : (armList F x (depth G L.toFinset x) ++ L).Nodup :=
    List.nodup_append.2 ⟨hXn, hN, fun a ha b hb hab => hXL a ha (hab ▸ hb)⟩
  have hBhead : (armList F x (depth G L.toFinset x) ++ L).head? = some x := by
    rw [List.head?_append, armList_head F x hrx1]; rfl
  have hBc : (armList F x (depth G L.toFinset x) ++ L).IsChain G.Adj := by
    refine List.isChain_append.2 ⟨hXc, hC, fun a ha b hb => ?_⟩
    rw [armList_getLast F x _ hrx1] at ha
    cases ha
    simp only [hL, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    have := arm_iter_adj hF.1 hxr (i := depth G L.toFinset x - 1) (by omega)
    rwa [show depth G L.toFinset x - 1 + 1 = depth G L.toFinset x by omega, hxend] at this
  refine ⟨hk1, hkle, hrxle, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nodup
    refine List.nodup_append.2 ⟨List.nodup_reverse.2 hAn, hBn, fun a ha b hb hab => ?_⟩
    subst hab
    exact hAB a (List.mem_reverse.1 ha) hb
  · -- chain
    refine List.isChain_append.2 ⟨List.isChain_reverse.2 (hAc.imp fun a b h => h.symm), hBc,
      fun a ha b hb => ?_⟩
    rw [List.getLast?_reverse, armList_head F y (by omega)] at ha
    rw [hBhead] at hb
    cases ha; cases hb
    exact hxy'.symm
  · -- last element
    rw [List.getLast?_append, List.getLast?_append]
    have : L.getLast? ≠ none := by simp [hL]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 this
    rw [ha]; rfl
  · exact ⟨(armList F y k).reverse ++ armList F x (depth G L.toFinset x), by
      simp [List.append_assoc]⟩
  · exact List.mem_append_right _ hkB
  · -- the head is adjacent to the failing vertex
    intro a ha
    rw [List.head?_append, List.head?_reverse, armList_getLast F y k (by omega)] at ha
    cases ha
    have := arm_iter_adj hF.1 hyr (i := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  · -- the predecessor of the head is not the failing vertex
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1' : k = 1 := by omega
      have hA1 : armList F y k = [y] := by rw [hk1']; rfl
      rw [hA1]
      show (armList F x (depth G L.toFinset x) ++ L).head? ≠
        some ((fun z => (F z).getD z)^[k] y)
      rw [hBhead]
      intro h
      have hxz : x = (fun z => (F z).getD z)^[k] y := Option.some.inj h
      rw [← hxz] at hdz1
      omega
    · obtain ⟨a, ha, hh⟩ := samebound_tail_head (armList F y k).reverse
        (armList F x (depth G L.toFinset x) ++ L) (by rw [List.length_reverse, hAlen]; omega)
      rw [hh]
      intro h
      have hza : a = (fun z => (F z).getD z)^[k] y := Option.some.inj h
      rw [hza] at ha
      exact hAB _ (List.mem_reverse.1 ha) hkB
  · -- length
    simp only [List.length_append, List.length_reverse, armList_length]
    omega
  · -- the index of the failing vertex
    have hend : L.head? = some ((fun z => (F z).getD z)^[depth G L.toFinset x] x) := by
      rw [hxend]; rfl
    obtain ⟨B', hB'⟩ := samebound_split_at F x hi hend
    have hσ' : (armList F y k).reverse ++ (armList F x (depth G L.toFinset x) ++ L) =
        ((armList F y k).reverse ++ armList F x i) ++ ((fun z => (F z).getD z)^[k] y) :: B' := by
      rw [hB', hiz, List.append_assoc]
    have hnotin : (fun z => (F z).getD z)^[k] y ∉ (armList F y k).reverse ++ armList F x i := by
      intro h
      rcases List.mem_append.1 h with h | h
      · exact hAB _ (List.mem_reverse.1 h) hkB
      · obtain ⟨j, hj, hjz⟩ := (mem_armList F x i _).1 h
        have h1 := hxit j (by omega)
        rw [hjz] at h1
        omega
    have hidx : ((armList F y k).reverse ++ (armList F x (depth G L.toFinset x) ++ L)).idxOf
        ((fun z => (F z).getD z)^[k] y) = k + i := by
      rw [hσ', List.idxOf_append_of_notMem hnotin, List.idxOf_cons_self]
      simp only [List.length_append, List.length_reverse, armList_length]
      omega
    have hLlen : L.length = l.length + 1 := rfl
    unfold pivIdx
    rw [hidx]
    simp only [List.length_append, List.length_reverse, armList_length, hLlen]
    omega

/-- **Routes are injective** (forest.md §1: "summation with `d^{-a}`"): `|σ|` and the failing index
determine `k`, `r(x)`, `r(y)`, hence the two blocks of `σ` and their heads `x`, `y`. -/
lemma samebound_route_inj {v : V} {l : List V} (hN : (v :: l).Nodup)
    (hC : (v :: l).IsChain G.Adj) {x y x' y' : V}
    (he : s(x, y) ∈ fullChords G (v :: l) (oforest G (v :: l)))
    (hx : Own G (v :: l) x) (hy : Own G (v :: l) y)
    (hxy : depth G (v :: l).toFinset y ≤ depth G (v :: l).toFinset x)
    (he' : s(x', y') ∈ fullChords G (v :: l) (oforest G (v :: l)))
    (hx' : Own G (v :: l) x') (hy' : Own G (v :: l) y')
    (hxy' : depth G (v :: l).toFinset y' ≤ depth G (v :: l).toFinset x')
    (h : samebound_route G (v :: l) x y = samebound_route G (v :: l) x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨k1, k2, k3, k4, -, -, -, -, -, -, -, k12, k13⟩ :=
    samebound_route_spec hN hC he hx hy hxy
  obtain ⟨m1, m2, m3, m4, -, -, -, -, -, -, -, m12, m13⟩ :=
    samebound_route_spec hN hC he' hx' hy' hxy'
  have hl1 : (samebound_route G (v :: l) x y).1.length =
      (samebound_route G (v :: l) x' y').1.length := by rw [h]
  have hp : pivIdx (samebound_route G (v :: l) x y).1 (samebound_route G (v :: l) x y).2 =
      pivIdx (samebound_route G (v :: l) x' y').1 (samebound_route G (v :: l) x' y').2 := by
    rw [h]
  have hkk : samebound_k G (v :: l) x y = samebound_k G (v :: l) x' y' := by omega
  have hrr : depth G (v :: l).toFinset x = depth G (v :: l).toFinset x' := by omega
  have h1 := congrArg Prod.fst h
  rw [k4, m4, hkk, hrr] at h1
  obtain ⟨hA, hB⟩ := List.append_inj h1 (by simp [armList_length])
  have hX := List.append_cancel_right hB
  have hY := List.reverse_inj.1 hA
  constructor
  · have := congrArg List.head? hX
    rwa [armList_head _ x (by omega), armList_head _ x' (by omega), Option.some.injEq] at this
  · have := congrArg List.head? hY
    rwa [armList_head _ y (by omega), armList_head _ y' (by omega), Option.some.injEq] at this

/-! ## The same-owner chords and their orientation -/

open Classical in
/-- The chords of `oforest l` owned at both ends by the newest pivot (the index set of
`sameSum`). -/
noncomputable def samebound_SS (G : SimpleGraph V) (l : List V) : Finset (Sym2 V) :=
  (fullChords G l (oforest G l)).filter (fun e => ∀ x ∈ e, Own G l x)

lemma samebound_sameSum_eq (d : ℕ) (l : List V) :
    sameSum G d l = ∑ e ∈ samebound_SS G l, |edgeSign G l.toFinset d e| := rfl

open Classical in
/-- An orientation `e = s(x, y)` with `r(y) ≤ r(x)`. -/
noncomputable def samebound_ori (G : SimpleGraph V) (X : Finset V) (v : V) (e : Sym2 V) :
    V × V :=
  if h : ∃ p : V × V, e = s(p.1, p.2) ∧ depth G X p.2 ≤ depth G X p.1 then h.choose else (v, v)

lemma samebound_ori_spec (X : Finset V) (v : V) (e : Sym2 V) :
    e = s((samebound_ori G X v e).1, (samebound_ori G X v e).2) ∧
      depth G X (samebound_ori G X v e).2 ≤ depth G X (samebound_ori G X v e).1 := by
  have hex : ∃ p : V × V, e = s(p.1, p.2) ∧ depth G X p.2 ≤ depth G X p.1 := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases le_total (depth G X b) (depth G X a) with h | h
      · exact ⟨(a, b), rfl, h⟩
      · exact ⟨(b, a), Sym2.eq_swap, h⟩
  unfold samebound_ori
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The route of an (oriented) same-owner chord. -/
noncomputable def samebound_rt (G : SimpleGraph V) (l : List V) (v : V) (e : Sym2 V) :
    List V × V :=
  samebound_route G l (samebound_ori G l.toFinset v e).1 (samebound_ori G l.toFinset v e).2

lemma samebound_mem {v : V} {l : List V} {e : Sym2 V} (he : e ∈ samebound_SS G (v :: l)) :
    s((samebound_ori G (v :: l).toFinset v e).1, (samebound_ori G (v :: l).toFinset v e).2) ∈
        fullChords G (v :: l) (oforest G (v :: l)) ∧
      Own G (v :: l) (samebound_ori G (v :: l).toFinset v e).1 ∧
      Own G (v :: l) (samebound_ori G (v :: l).toFinset v e).2 ∧
      depth G (v :: l).toFinset (samebound_ori G (v :: l).toFinset v e).2 ≤
        depth G (v :: l).toFinset (samebound_ori G (v :: l).toFinset v e).1 ∧
      e = s((samebound_ori G (v :: l).toFinset v e).1, (samebound_ori G (v :: l).toFinset v e).2) := by
  classical
  obtain ⟨h1, h2⟩ := samebound_ori_spec (G := G) (v :: l).toFinset v e
  unfold samebound_SS at he
  rw [Finset.mem_filter] at he
  refine ⟨by rw [← h1]; exact he.1, he.2 _ ?_, he.2 _ ?_, h2, h1⟩
  · have := Sym2.mem_mk_left (samebound_ori G (v :: l).toFinset v e).1
      (samebound_ori G (v :: l).toFinset v e).2
    rwa [← h1] at this
  · have := Sym2.mem_mk_right (samebound_ori G (v :: l).toFinset v e).1
      (samebound_ori G (v :: l).toFinset v e).2
    rwa [← h1] at this

lemma samebound_rt_injOn {v : V} {l : List V} (hN : (v :: l).Nodup)
    (hC : (v :: l).IsChain G.Adj) :
    Set.InjOn (samebound_rt G (v :: l) v) (samebound_SS G (v :: l)) := by
  intro e he e' he' hee
  obtain ⟨a1, a2, a3, a4, a5⟩ := samebound_mem (Finset.mem_coe.1 he)
  obtain ⟨b1, b2, b3, b4, b5⟩ := samebound_mem (Finset.mem_coe.1 he')
  obtain ⟨hx, hy⟩ := samebound_route_inj hN hC a1 a2 a3 a4 b1 b2 b3 b4 hee
  rw [a5, b5, hx, hy]

/-- **[SAME], deterministic half**: the same-owner chord sum is a sum of route masses
`d^{-(|σ|−t)} d^{-(pivIdx σ m − t)}` over distinct failing extensions of `L = v :: l` (`t = |l|`). -/
theorem samebound_det {v : V} {l : List V} (hN : (v :: l).Nodup) (hC : (v :: l).IsChain G.Adj)
    (d : ℕ) :
    ∃ R : Finset (List V × V),
      (∀ σz ∈ R, σz.1.getLast? = (v :: l).getLast? ∧ σz.1.Nodup ∧ σz.1.IsChain G.Adj ∧
        (v :: l) <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧ (∀ a, σz.1.head? = some a → G.Adj a σz.2) ∧
        σz.1.tail.head? ≠ some σz.2 ∧ l.length ≤ pivIdx σz.1 σz.2) ∧
      sameSum G d (v :: l) = ∑ σz ∈ R, ((d : ℝ)⁻¹) ^ (σz.1.length - l.length) *
        ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - l.length) := by
  refine ⟨(samebound_SS G (v :: l)).image (samebound_rt G (v :: l) v), ?_, ?_⟩
  · intro σz hσz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hσz
    obtain ⟨a1, a2, a3, a4, -⟩ := samebound_mem he
    obtain ⟨k1, k2, -, -, h5, h6, h7, h8, h9, h10, h11, -, h13⟩ :=
      samebound_route_spec hN hC a1 a2 a3 a4
    exact ⟨h7, h5, h6, h8, h9, h10, h11, by unfold samebound_rt; omega⟩
  · rw [samebound_sameSum_eq, Finset.sum_image (samebound_rt_injOn hN hC)]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨a1, a2, a3, a4, a5⟩ := samebound_mem he
    obtain ⟨k1, k2, -, -, -, -, -, -, -, -, -, k12, k13⟩ :=
      samebound_route_spec hN hC a1 a2 a3 a4
    rw [← pow_add]
    conv_lhs => rw [a5]
    simp only [edgeSign, Sym2.lift_mk, abs_pow, abs_neg, abs_inv, Nat.abs_cast]
    congr 1
    unfold samebound_rt
    simp only [List.length_cons] at k12
    omega

end route

/-! ## The weighted first-repeat forecasts -/

section forecast

/-- `Yf` is the `d^{-a}`-weighted sum of the lag forecasts (linearity of `condE`; the pattern of
`N.same_charged_fcast_Y`). -/
lemma samebound_fcast_Ylag {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {j : ℕ} (hj : j < Fintype.card V) (u : Word d j) :
    Yf P j u = ∑ a ∈ range (Fintype.card V),
      ((d : ℝ)⁻¹) ^ a * fcast (Fintype.card V) (lagIInd P a) j u := by
  unfold Yf fcast
  simp only [if_pos hj]
  calc condE (Ylag P j) (Fintype.card V - j) j u
      = ∑ a ∈ range (Fintype.card V),
          condE (fun t w => ((d : ℝ)⁻¹) ^ a * lagIInd P a j t w) (Fintype.card V - j) j u :=
        s1_condE_sum _ _ _ _ _
    _ = _ := Finset.sum_congr rfl fun a _ => s1_condE_smul _ _ _ _ _

/-- **[EAR-TRAJ] (ii) summed with `d^{-a}`** (the pattern of `N.same_charged_perj`): distinct
failing extensions of a bare-live history `u` of length `j`, of lengths `≤ |V|`, have
`Σ d^{-(|σ|−j)} d^{-(pivIdx σ z − j)} ≤ Yf P j u`. -/
lemma samebound_perj {d : ℕ} (H_ear_traj : EarTrajStmt d) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {j : ℕ} (u : Word d j)
    (hu : (P.bareRun u).isSome = true) (R : Finset (List V × V))
    (hR : ∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P u <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
        (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2)
    (hj : j < Fintype.card V)
    (hR2 : ∀ σz ∈ R, j ≤ pivIdx σz.1 σz.2 ∧ pivIdx σz.1 σz.2 < Fintype.card V ∧
      σz.1.length ≤ Fintype.card V) :
    ∑ σz ∈ R, ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j) ≤
      Yf P j u := by
  have E := (H_ear_traj P u hu R hR).2
  rw [samebound_fcast_Ylag P hj u]
  refine le_of_eq_of_le (Finset.sum_fiberwise_of_maps_to
    (g := fun σz : List V × V => pivIdx σz.1 σz.2 - j) (t := range (Fintype.card V))
    (fun σz hσz => Finset.mem_range.2 (by have := hR2 σz hσz; omega))
    (fun σz => ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j))).symm ?_
  refine Finset.sum_le_sum fun a _ => ?_
  have hfil : R.filter (fun σz => pivIdx σz.1 σz.2 - j = a) =
      R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ Fintype.card V) := by
    refine Finset.filter_congr fun σz hσz => ?_
    have := hR2 σz hσz
    constructor
    · intro h; exact ⟨by omega, this.2.2⟩
    · intro h; omega
  rw [hfil]
  calc ∑ σz ∈ R.filter (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ Fintype.card V),
        ((d : ℝ)⁻¹) ^ (σz.1.length - j) * ((d : ℝ)⁻¹) ^ (pivIdx σz.1 σz.2 - j)
      = ((d : ℝ)⁻¹) ^ a * ∑ σz ∈ R.filter
          (fun σz => pivIdx σz.1 σz.2 = j + a ∧ σz.1.length ≤ Fintype.card V),
          ((d : ℝ)⁻¹) ^ (σz.1.length - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σz hσz => ?_
        have := (Finset.mem_filter.1 hσz).2.1
        rw [show pivIdx σz.1 σz.2 - j = a by omega]; ring
    _ ≤ ((d : ℝ)⁻¹) ^ a * fcast (Fintype.card V) (lagIInd P a) j u :=
        mul_le_mul_of_nonneg_left (E a (Fintype.card V)) (by positivity)

end forecast

/-! ## [SAME] -/

/-- **[SAME]** forest.md §4: "For all the same-owner terms, the weighted repeat argument preceding
(F9) works without summing over depths"; §1: "The mass `d^{-m}` times `d^{-a}` therefore pays a fixed
multiple of the desired `d^{-2min(r(x),r(y))}`". -/
theorem samebound {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) :
    core_of_f10_aux.SameBoundStmt d := by
  intro V _ _ P t w hw
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hlv, hlen, hhead, -, -, -⟩ := bare_path_mass_spec P w bs hbs
  obtain ⟨l', hl'⟩ : ∃ l', barePath P w = bs.cur :: l' := by
    cases h : barePath P w with
    | nil => rw [h] at hhead; simp at hhead
    | cons a l' => rw [h] at hhead; simp at hhead; exact ⟨l', by rw [hhead]⟩
  have hN : (bs.cur :: l').Nodup := hl' ▸ hlv.2.1
  have hC : (bs.cur :: l').IsChain P.GS.Adj := hl' ▸ hlv.2.2
  have hlast : (bs.cur :: l').getLast? = some P.root := hl' ▸ hlv.1
  have hlt : l'.length = t := by
    have := hl' ▸ hlen
    simpa using this
  have htV : t < Fintype.card V :=
    lt_of_lt_of_le (live_lt_card P w hw) (Finset.card_le_univ _)
  obtain ⟨R, hR, hsum⟩ := samebound_det hN hC d
  have hR' : ∀ σz ∈ R, σz.1 ∈ liveSet P.GS P.root ∧ barePath P w <:+ σz.1 ∧ σz.2 ∈ σz.1 ∧
      (∀ x, σz.1.head? = some x → P.GS.Adj x σz.2) ∧ σz.1.tail.head? ≠ some σz.2 := by
    intro σz hσz
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hR σz hσz
    exact ⟨(Walks.mem_liveSet P.GS).2 ⟨h1.trans hlast, h2, h3⟩, hl' ▸ h4, h5, h6, h7⟩
  have hR2 : ∀ σz ∈ R, t ≤ pivIdx σz.1 σz.2 ∧ pivIdx σz.1 σz.2 < Fintype.card V ∧
      σz.1.length ≤ Fintype.card V := by
    intro σz hσz
    obtain ⟨-, h2, -, -, h5, -, -, h8⟩ := hR σz hσz
    have hlenV := h2.length_le_card
    have hpos := List.length_pos_of_mem h5
    refine ⟨hlt ▸ h8, ?_, hlenV⟩
    unfold pivIdx
    omega
  have hmain := samebound_perj H_ear_traj P w hw R hR' htV hR2
  rw [hl', hsum, hlt]
  have := Yf_nonneg P t w
  linarith

/-- The frozen statement under the name requested by the prover task. -/
theorem samebound_proof {d : ℕ} (hd : 2 ≤ d) (H_ear_traj : EarTrajStmt d) :
    core_of_f10_aux.SameBoundStmt d :=
  samebound hd H_ear_traj

end N
end SCForest
end CritFPTAS
