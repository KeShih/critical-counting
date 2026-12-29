import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCCutsPreN_p9_norm
import CritFPTAS.SCCutsPreN_p1_profile
import CritFPTAS.scclkrowsN_c8

/-!
# SC-OVERLAP node `N.cut_count`: proof of frozen `CutCountStmt` (`overlap.md:66,121–123`)

Purely combinatorial on `TRow` (no upstream hypotheses).
Reused: `SCCutsPre.N.p9_norm_aux.{isCut_multBound,mem_P_ne_nil,prefix_mem_S,route_spec,route_injOn,
route_getLast?,route_concat,length_route}`, `SCCutsPre.N.rIdx_upper`,
`SCTransport.vb_greenLen_symm`, `SCClkRows.NP.c8_sum_greenLen_le`, `SCPos0.greenLen_nonneg`,
`Walks.sum_biUnion_le_of_nonneg`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

open CritFPTAS

section helpers

/-! ### 1. Per-scale test count (`≤ d + 1`) -/

private lemma cutTstList_filter_sc_length_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (Kb : ℕ) (T : SCCutsPre.Cut V d) (lf : List (Fin (d + 1))) (s : ℕ) :
    ((cutTstList Kb T lf).filter (fun t => decide (t.sc = s))).length ≤ d + 1 := by
  let f : ℕ → List (Tst V d) := fun j =>
    if 1 ≤ j ∧ 2 * Kb ≤ lf.length - j then
      let u := lf.take j
      (List.finRange (d + 1)).filterMap fun c =>
        if u ++ [c] ∈ T.S then
          some ⟨T.lab u, T.lab (u ++ [c]), cutBranch T (u ++ [c]), lf.length - j⟩
        else none
    else []
  have hflen : ∀ j, (f j).length ≤ d + 1 := fun j => by
    dsimp only [f]
    split_ifs
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · simp
  have hfsc : ∀ j t, t ∈ f j → t.sc = lf.length - j := by
    intro j t ht
    dsimp only [f] at ht
    split_ifs at ht with h
    · rw [List.mem_filterMap] at ht
      rcases ht with ⟨c, _, hc⟩
      by_cases hcS : lf.take j ++ [c] ∈ T.S
      · rw [if_pos hcS] at hc; cases hc; rfl
      · rw [if_neg hcS] at hc; cases hc
    · simp at ht
  let g : ℕ → List (Tst V d) := fun j => (f j).filter (fun t => decide (t.sc = s))
  have hrew : ((cutTstList Kb T lf).filter (fun t => decide (t.sc = s))).length =
      ∑ j ∈ Finset.range lf.length, (g j).length := by
    change (((List.range lf.length).flatMap f).filter (fun t => decide (t.sc = s))).length = _
    rw [List.filter_flatMap, List.length_flatMap]
    change ((List.range lf.length).map (fun j => (g j).length)).sum =
      (Multiset.map (fun j => (g j).length) (↑(List.range lf.length) : Multiset ℕ)).sum
    simp
  rw [hrew]
  have hzero : ∀ j ∈ Finset.range lf.length, j ≠ lf.length - s → (g j).length = 0 := by
    intro j hj hne
    rw [Finset.mem_range] at hj
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t ht
    simp only [decide_eq_true_eq]
    rw [hfsc j t ht]
    omega
  by_cases hmem : lf.length - s ∈ Finset.range lf.length
  · rw [Finset.sum_eq_single (lf.length - s) hzero (fun h => absurd hmem h)]
    exact (List.length_filter_le _ _).trans (hflen _)
  · rw [Finset.sum_eq_zero fun j hj => hzero j hj (fun h => hmem (h ▸ hj))]
    exact Nat.zero_le _

/-! ### 2. Per-label leaf mass (`≤ (d + 1) √(Ccut · d) d^{-r/2}`) -/

private lemma cut_label_leaf_mass_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Kb Ccut : ℕ} {δ : ℝ} {O : Finset V} {W : V → ℝ} {Gm : SimpleGraph V}
    {a x : V} {pre : Option V} {n : ℕ} {Vi : ℝ} {T : SCCutsPre.Cut V d}
    (hTR : TRow G d Kb Ccut δ O W Gm a x pre n Vi T) (z : V) :
    ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length ≤
      ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Ccut : ℝ) * d) *
        (d : ℝ) ^ (-((SCCutsPre.rx G d W x : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set r := SCCutsPre.rx G d W x with hr
  have hVc_pos : 0 < SCCutsPre.Vc G d W x := lt_of_lt_of_le hTR.vi_pos hTR.vi_le
  have hVc_le1 : SCCutsPre.Vc G d W x ≤ 1 := min_le_left _ _
  have hVc_up : SCCutsPre.Vc G d W x ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ r :=
    SCCutsPre.N.rIdx_upper hd hVc_pos hVc_le1
  set B : ℝ := Real.sqrt ((Ccut : ℝ) * d) * (d : ℝ) ^ (-((r : ℝ) / 2)) with hBdef
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hd0.le _)
  have hBsq : B ^ 2 = ((Ccut : ℝ) * d) * ((d : ℝ)⁻¹) ^ r := by
    rw [hBdef, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Ccut : ℝ) * d)]
    congr 1
    rw [sq, ← Real.rpow_add hd0]
    have h1 : -((r : ℝ) / 2) + -((r : ℝ) / 2) = -(r : ℝ) := by ring
    rw [h1, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
  have hterm : ∀ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length ≤ B := by
    intro lf hlf
    have hlfP : lf ∈ T.P := (Finset.mem_filter.1 hlf).1
    have hsingle : ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤
        ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
      Finset.single_le_sum (f := fun γ : List (Fin (d + 1)) => ((d : ℝ)⁻¹) ^ (2 * γ.length))
        (fun _ _ => by positivity) hlfP
    have hmiss : 0 ≤ ∑ γ ∈ T.S, (SCCutsPre.missing d pre T γ : ℝ) *
        ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have hlm : ((d : ℝ)⁻¹) ^ (2 * lf.length) ≤ SCCutsPre.leafMass d pre T := by
      unfold SCCutsPre.leafMass; linarith
    have hsq : (((d : ℝ)⁻¹) ^ lf.length) ^ 2 ≤ B ^ 2 := by
      rw [hBsq]
      calc (((d : ℝ)⁻¹) ^ lf.length) ^ 2
          = ((d : ℝ)⁻¹) ^ (2 * lf.length) := by rw [← pow_mul, mul_comm]
        _ ≤ SCCutsPre.leafMass d pre T := hlm
        _ ≤ (Ccut : ℝ) * Vi := hTR.adm.mass
        _ ≤ (Ccut : ℝ) * SCCutsPre.Vc G d W x :=
            mul_le_mul_of_nonneg_left hTR.vi_le (Nat.cast_nonneg _)
        _ ≤ (Ccut : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ r) :=
            mul_le_mul_of_nonneg_left hVc_up (Nat.cast_nonneg _)
        _ = ((Ccut : ℝ) * d) * ((d : ℝ)⁻¹) ^ r := by ring
    have := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq hB0] at this
  have hmult : (T.P.filter (fun lf => T.lab lf = z)).card ≤ d + 1 :=
    SCCutsPre.N.p9_norm_aux.isCut_multBound hdeg hTR.adm.cut z
  calc ∑ lf ∈ T.P.filter (fun lf => T.lab lf = z), ((d : ℝ)⁻¹) ^ lf.length
      ≤ ∑ _lf ∈ T.P.filter (fun lf => T.lab lf = z), B := Finset.sum_le_sum hterm
    _ = ((T.P.filter (fun lf => T.lab lf = z)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d + 1 : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hmult) hB0
    _ = ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Ccut : ℝ) * d) * (d : ℝ) ^ (-((r : ℝ) / 2)) := by
        rw [hBdef]; ring

/-! ### 3. Route prefix/drop helpers and cut-side reversal count -/

private lemma route_getElem {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (T : SCCutsPre.Cut V d)
    (γ : List (Fin (d + 1))) (j : ℕ) (hj : j ≤ γ.length) :
    (SCCutsPre.route d T γ)[j]'(by rw [SCCutsPre.N.p9_norm_aux.length_route]; omega) =
      T.lab (γ.take j) := by
  induction γ using List.reverseRecOn generalizing j with
  | nil =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [SCCutsPre.route]
  | append_singleton δ a ih =>
    simp only [SCCutsPre.N.p9_norm_aux.route_concat]
    have hδlen : (SCCutsPre.route d T δ).length = δ.length + 1 :=
      SCCutsPre.N.p9_norm_aux.length_route T δ
    by_cases hlt : j ≤ δ.length
    · rw [List.getElem_append_left (by omega)]
      rw [ih j hlt, List.take_append_of_le_length hlt]
    · have hj_eq : j = δ.length + 1 := by
        simp only [List.length_append, List.length_singleton] at hj; omega
      subst hj_eq
      rw [List.getElem_append_right (by omega)]
      have hidx : δ.length + 1 - (SCCutsPre.route d T δ).length = 0 := by omega
      simp [hidx, List.take_of_length_le (show (δ ++ [a]).length ≤ δ.length + 1 by simp)]

private lemma route_take_eq {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (T : SCCutsPre.Cut V d)
    (γ : List (Fin (d + 1))) (j : ℕ) (hj : j ≤ γ.length) :
    (SCCutsPre.route d T γ).take j = (SCCutsPre.route d T (γ.take j)).take j := by
  have h1 : (SCCutsPre.route d T γ).length = γ.length + 1 :=
    SCCutsPre.N.p9_norm_aux.length_route T γ
  have h2 : (SCCutsPre.route d T (γ.take j)).length = (γ.take j).length + 1 :=
    SCCutsPre.N.p9_norm_aux.length_route T (γ.take j)
  have h3 : (γ.take j).length = j := List.length_take_of_le hj
  refine List.ext_getElem (by simp [h1, h2, h3, Nat.min_eq_left (by omega : j ≤ γ.length + 1)])
    fun m hm1 hm2 => ?_
  have hmj : m < j := by simp only [List.length_take, h1] at hm1; omega
  rw [List.getElem_take, List.getElem_take]
  rw [route_getElem T γ m (by omega), route_getElem T (γ.take j) m (by omega)]
  rw [List.take_take, Nat.min_eq_left (by omega)]

private lemma mem_cutTstList_props {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {Kb s : ℕ} {lf : List (Fin (d + 1))} {v : V} {t : Tst V d}
    (ht : t ∈ cutTstList Kb T lf) (hsc : t.sc = s) (hhd : t.hd = v) :
    1 ≤ s ∧ s < lf.length ∧ T.lab (lf.take (lf.length - s)) ∈ G.neighborFinset v := by
  unfold cutTstList at ht
  rw [List.mem_flatMap] at ht
  rcases ht with ⟨j, hj, htf⟩
  rw [List.mem_range] at hj
  split_ifs at htf with hcond
  · rw [List.mem_filterMap] at htf
    rcases htf with ⟨c, _, hc⟩
    by_cases hcS : lf.take j ++ [c] ∈ T.S
    · rw [if_pos hcS] at hc
      cases hc
      simp only at hsc hhd
      have hs1 : 1 ≤ s := by omega
      have hslt : s < lf.length := by omega
      have hjeq : j = lf.length - s := by omega
      refine ⟨hs1, hslt, ?_⟩
      have hadj := hT.adj (lf.take j ++ [c]) (Finset.mem_union_left _ hcS) (by simp)
      simp only [List.dropLast_concat] at hadj
      rw [hhd, hjeq] at hadj
      exact (SimpleGraph.mem_neighborFinset G v _).2 hadj.symm
    · rw [if_neg hcS] at hc; cases hc
  · simp at htf

private lemma take_mem_S_of_mem_P {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {lf : List (Fin (d + 1))} (hlf : lf ∈ T.P)
    {j : ℕ} (hj : j < lf.length) : lf.take j ∈ T.S := by
  have hne : lf ≠ [] := SCCutsPre.N.p9_norm_aux.mem_P_ne_nil hT hlf
  have hpar : lf.dropLast ∈ T.S := hT.par_mem lf (Finset.mem_union_right _ hlf) hne
  have hpre : lf.take j <+: lf.dropLast := by
    rw [List.dropLast_eq_take]
    have : lf.take j = (lf.take (lf.length - 1)).take j := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [this]
    exact List.take_prefix _ _
  exact SCCutsPre.N.p9_norm_aux.prefix_mem_S hT lf.dropLast hpar (lf.take j) hpre

private lemma prefix_greenLen_ge {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {u : List (Fin (d + 1))} (hu : u ∈ T.S)
    {j : ℕ} (hulen : u.length = j) (hulab : T.lab u = y) :
    ((d : ℝ)⁻¹) ^ j ≤ Walks.greenLen G d j x y := by
  have hspec := SCCutsPre.N.p9_norm_aux.route_spec hT u (Finset.mem_union_left _ hu)
  have hlen := SCCutsPre.N.p9_norm_aux.length_route T u
  have hne : SCCutsPre.route d T u ≠ [] := fun h => by rw [h] at hlen; simp at hlen
  have hh : (SCCutsPre.route d T u).head hne = x := by
    have := hspec.1; rw [List.head?_eq_some_head hne] at this; simpa using this
  have hl : (SCCutsPre.route d T u).getLast hne = y := by
    have := SCCutsPre.N.p9_norm_aux.route_getLast? T u
    rw [List.getLast?_eq_some_getLast hne, hulab] at this; simpa using this
  let w : G.Walk x y := (SimpleGraph.Walk.ofSupport (SCCutsPre.route d T u) hne hspec.2.2).copy hh hl
  let p : G.Path x y := ⟨w, (SimpleGraph.Walk.isPath_def w).2 (by simp [w, hspec.2.1])⟩
  have hplen : p.1.length = j := by simp [p, w, hlen, hulen]
  unfold Walks.greenLen
  have hmem : p ∈ (univ : Finset (G.Path x y)).filter (fun q => q.1.length = j) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hplen⟩
  have hle := Finset.single_le_sum (f := fun q : G.Path x y => ((d : ℝ)⁻¹) ^ q.1.length)
    (fun _ _ => by positivity) hmem
  simpa [hplen] using hle

private lemma cut_slice_sum_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {pre : Option V} {T : SCCutsPre.Cut V d}
    (hT : SCCutsPre.IsCut G d x pre T) {k s : ℕ} (h1s : 1 ≤ s) (hsk : s < k) :
    ∑ lf ∈ T.P.filter (fun lf => lf.length = k ∧ T.lab (lf.take (k - s)) = y),
        ((d : ℝ)⁻¹) ^ k ≤
      Walks.greenLen G d (k - s) x y * ∑ z : V, Walks.greenLen G d s y z := by
  set j := k - s with hjdef
  have hjk : j < k := by omega
  have hjs : j + s = k := by omega
  set Q := T.P.filter (fun lf => lf.length = k ∧ T.lab (lf.take j) = y) with hQdef
  rcases Q.eq_empty_or_nonempty with hQ | ⟨lf0, hlf0⟩
  · rw [hQ, Finset.sum_empty]
    exact mul_nonneg (SCPos0.greenLen_nonneg G d j x y)
      (Finset.sum_nonneg fun z _ => SCPos0.greenLen_nonneg G d s y z)
  · have hlf0_mem := Finset.mem_filter.1 hlf0
    have hu0S : lf0.take j ∈ T.S :=
      take_mem_S_of_mem_P hT hlf0_mem.1 (by omega)
    have hpre_le : ((d : ℝ)⁻¹) ^ j ≤ Walks.greenLen G d j x y :=
      prefix_greenLen_ge hT hu0S (List.length_take_of_le (by omega)) hlf0_mem.2.2
    set Sy := (univ : Finset (Σ z : V, G.Path y z)).filter (fun qp => qp.2.1.length = s)
    let toPath2 : ↥Q → ↥Sy := fun ⟨lf, hlf⟩ =>
      let hmem := Finset.mem_filter.1 hlf
      let hlfP : lf ∈ T.P := hmem.1
      let hlen : lf.length = k := hmem.2.1
      let hlab : T.lab (lf.take j) = y := hmem.2.2
      let hspec := SCCutsPre.N.p9_norm_aux.route_spec hT lf (Finset.mem_union_right _ hlfP)
      let hLlen : (SCCutsPre.route d T lf).length = k + 1 := by
        rw [SCCutsPre.N.p9_norm_aux.length_route, hlen]
      let L2 := (SCCutsPre.route d T lf).drop j
      have hL2len : L2.length = s + 1 := by
        simp only [L2, List.length_drop, hLlen]; omega
      have hL2ne : L2 ≠ [] := fun h => by rw [h] at hL2len; simp at hL2len
      have hLne : SCCutsPre.route d T lf ≠ [] := fun h => by rw [h] at hLlen; simp at hLlen
      have hL2head : L2.head hL2ne = y := by
        rw [List.head_eq_getElem_zero]
        simp only [L2, List.getElem_drop, Nat.add_zero]
        rw [route_getElem T lf j (by omega), hlab]
      have hL2last : L2.getLast hL2ne = T.lab lf := by
        have h1 : L2.getLast hL2ne = (SCCutsPre.route d T lf).getLast hLne := by
          simp only [L2]; exact List.getLast_drop hL2ne
        rw [h1]
        have h2 := SCCutsPre.N.p9_norm_aux.route_getLast? T lf
        rw [List.getLast?_eq_some_getLast hLne] at h2; simpa using h2
      have hL2nd : L2.Nodup := hspec.2.1.sublist (List.drop_sublist j _)
      have hL2ch : L2.IsChain G.Adj := hspec.2.2.suffix (List.drop_suffix j _)
      let w : G.Walk y (T.lab lf) := (SimpleGraph.Walk.ofSupport L2 hL2ne hL2ch).copy hL2head hL2last
      let p : G.Path y (T.lab lf) := ⟨w, (SimpleGraph.Walk.isPath_def w).2 (by simp [w, hL2nd])⟩
      ⟨⟨T.lab lf, p⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [p, w, hL2len]⟩⟩
    have hinj : Function.Injective toPath2 := by
      intro ⟨lf1, h1⟩ ⟨lf2, h2⟩ heq
      have hsupp : (toPath2 ⟨lf1, h1⟩).1.2.1.support = (toPath2 ⟨lf2, h2⟩).1.2.1.support :=
        congrArg (fun q : ↥Sy => q.1.2.1.support) heq
      have hdrop : (SCCutsPre.route d T lf1).drop j = (SCCutsPre.route d T lf2).drop j := by
        simpa [toPath2] using hsupp
      have hm1 := Finset.mem_filter.1 h1
      have hm2 := Finset.mem_filter.1 h2
      have hu1S : lf1.take j ∈ T.S := take_mem_S_of_mem_P hT hm1.1 (by omega)
      have hu2S : lf2.take j ∈ T.S := take_mem_S_of_mem_P hT hm2.1 (by omega)
      have hutake : lf1.take j = lf2.take j :=
        hT.inj hu1S hu2S (hm1.2.2.trans hm2.2.2.symm)
      have htake : (SCCutsPre.route d T lf1).take j = (SCCutsPre.route d T lf2).take j := by
        rw [route_take_eq T lf1 j (by omega), route_take_eq T lf2 j (by omega), hutake]
      have hreq : SCCutsPre.route d T lf1 = SCCutsPre.route d T lf2 := by
        rw [← List.take_append_drop j (SCCutsPre.route d T lf1), htake, hdrop,
          List.take_append_drop]
      exact Subtype.ext (SCCutsPre.N.p9_norm_aux.route_injOn hT
        (Finset.mem_union_right _ hm1.1) (Finset.mem_union_right _ hm2.1) hreq)
    have hcard : Q.card ≤ Sy.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toPath2 hinj
    have hSy_eq : (Sy.card : ℝ) * ((d : ℝ)⁻¹) ^ s = ∑ z : V, Walks.greenLen G d s y z := by
      have hsum : ∑ qp ∈ Sy, ((d : ℝ)⁻¹) ^ s = (Sy.card : ℝ) * ((d : ℝ)⁻¹) ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hsum]
      unfold Walks.greenLen
      have h1 : ∀ z : V, ∑ p ∈ (univ : Finset (G.Path y z)).filter (fun p => p.1.length = s),
          ((d : ℝ)⁻¹) ^ p.1.length =
          ∑ p ∈ (univ : Finset (G.Path y z)).filter (fun p => p.1.length = s),
            ((d : ℝ)⁻¹) ^ s := fun z =>
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
      simp_rw [h1]
      rw [Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      exact Fintype.sum_sigma (fun qp : Σ z : V, G.Path y z =>
        if qp.2.1.length = s then ((d : ℝ)⁻¹) ^ s else 0)
    have hQ_le : (Q.card : ℝ) * ((d : ℝ)⁻¹) ^ s ≤ ∑ z : V, Walks.greenLen G d s y z := by
      rw [← hSy_eq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    calc ∑ _lf ∈ Q, ((d : ℝ)⁻¹) ^ k
        = (Q.card : ℝ) * ((d : ℝ)⁻¹) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((d : ℝ)⁻¹) ^ j * ((Q.card : ℝ) * ((d : ℝ)⁻¹) ^ s) := by
          rw [← hjs, pow_add]; ring
      _ ≤ Walks.greenLen G d j x y * ∑ z : V, Walks.greenLen G d s y z :=
          mul_le_mul hpre_le hQ_le (by positivity) (SCPos0.greenLen_nonneg G d j x y)

private lemma cut_reversal_count_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {δ : ℝ} (hδ : 0 < δ) {Kb Ccut mult : ℕ} {O : Finset V} {W : V → ℝ} {Gm : SimpleGraph V}
    {ι : Type} [Fintype ι] [DecidableEq ι] {a x : ι → V} {pre : ι → Option V} {n : ι → ℕ}
    {Vi : ι → ℝ} {T : ι → SCCutsPre.Cut V d}
    (hmult : ∀ z, (univ.filter (fun i => x i = z)).card ≤ mult)
    (hTR : ∀ i, TRow G d Kb Ccut δ O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i))
    (v : V) (s r : ℕ) :
    ∑ i ∈ univ.filter (fun i => SCCutsPre.rx G d W (x i) = r),
      ∑ lf ∈ (T i).P.filter (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
        ((d : ℝ)⁻¹) ^ lf.length ≤
      ((⌈1 / δ⌉₊ + Ccut + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (mult : ℝ) *
        (((d : ℝ) + 1) / d) ^ 2 * (1 + (r : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  set Mδ : ℕ := ⌈1 / δ⌉₊ with hMδdef
  set Kmax : ℕ := Mδ * r + Ccut + 1 with hKmaxdef
  set Ir := univ.filter (fun i => SCCutsPre.rx G d W (x i) = r) with hIrdef
  -- length bound for rows with `rx = r`
  have hlen_lt : ∀ i ∈ Ir, ∀ lf ∈ (T i).P, lf.length < Kmax := by
    intro i hi lf hlf
    have hrx : SCCutsPre.rx G d W (x i) = r := (Finset.mem_filter.1 hi).2
    have hcomp : δ * (n i : ℝ) ≤ (r : ℝ) := by
      have := (hTR i).comp; unfold SCCutsPre.Comparable at this; rwa [hrx] at this
    have h1δ : 1 / δ ≤ (Mδ : ℝ) := Nat.le_ceil _
    have hni_real : (n i : ℝ) ≤ ((Mδ * r : ℕ) : ℝ) := by
      have h1 : (n i : ℝ) ≤ (1 / δ) * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 1 / δ)
        have hl : 1 / δ * (δ * (n i : ℝ)) = (n i : ℝ) := by field_simp
        rwa [hl] at this
      have h2 : (1 / δ) * (r : ℝ) ≤ (Mδ : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right h1δ (Nat.cast_nonneg _)
      push_cast; linarith
    have hni : n i ≤ Mδ * r := by exact_mod_cast hni_real
    have hdep : lf.length ≤ n i + Ccut := (hTR i).adm.depth.1 lf hlf
    omega
  -- decompose each row's sum by `(k, y)`
  have hrow : ∀ i ∈ Ir,
      ∑ lf ∈ (T i).P.filter (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
        ((d : ℝ)⁻¹) ^ lf.length ≤
      ∑ k ∈ Finset.range Kmax, ∑ y ∈ G.neighborFinset v,
        if 1 ≤ s ∧ s < k then
          ∑ lf ∈ (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y),
            ((d : ℝ)⁻¹) ^ k
        else 0 := by
    intro i hi
    let F := (T i).P.filter (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v)
    let U := (Finset.range Kmax).biUnion fun k =>
      (G.neighborFinset v).biUnion fun y =>
        if 1 ≤ s ∧ s < k then
          (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y)
        else ∅
    have hsub : F ⊆ U := by
      intro lf hlf
      obtain ⟨hlfP, t, ht, hsc, hhd⟩ := Finset.mem_filter.1 hlf
      obtain ⟨hs1, hslt, hy⟩ := mem_cutTstList_props (hTR i).adm.cut ht hsc hhd
      refine Finset.mem_biUnion.2 ⟨lf.length, Finset.mem_range.2 (hlen_lt i hi lf hlfP), ?_⟩
      refine Finset.mem_biUnion.2 ⟨(T i).lab (lf.take (lf.length - s)), hy, ?_⟩
      rw [if_pos ⟨hs1, hslt⟩]
      exact Finset.mem_filter.2 ⟨hlfP, rfl, rfl⟩
    calc ∑ lf ∈ F, ((d : ℝ)⁻¹) ^ lf.length
        ≤ ∑ lf ∈ U, ((d : ℝ)⁻¹) ^ lf.length :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.range Kmax,
            ∑ lf ∈ (G.neighborFinset v).biUnion (fun y =>
              if 1 ≤ s ∧ s < k then
                (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y)
              else ∅), ((d : ℝ)⁻¹) ^ lf.length :=
          Walks.sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ Finset.range Kmax, ∑ y ∈ G.neighborFinset v,
            ∑ lf ∈ (if 1 ≤ s ∧ s < k then
              (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y)
              else ∅), ((d : ℝ)⁻¹) ^ lf.length :=
          Finset.sum_le_sum fun k _ =>
            Walks.sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ = ∑ k ∈ Finset.range Kmax, ∑ y ∈ G.neighborFinset v,
            if 1 ≤ s ∧ s < k then
              ∑ lf ∈ (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y),
                ((d : ℝ)⁻¹) ^ k
            else 0 := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs
          · exact Finset.sum_congr rfl fun lf hlf => by rw [(Finset.mem_filter.1 hlf).2.1]
          · simp
  -- fixed `(k, y)` sum over `i ∈ Ir`
  have hky : ∀ k y,
      ∑ i ∈ Ir,
        (if 1 ≤ s ∧ s < k then
          ∑ lf ∈ (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y),
            ((d : ℝ)⁻¹) ^ k
        else 0) ≤
      (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2 := by
    intro k y
    split_ifs with hks
    · have hsum_s : ∑ z : V, Walks.greenLen G d s y z ≤ ((d : ℝ) + 1) / d :=
        SCClkRows.NP.c8_sum_greenLen_le G d hd1 hdeg s y
      have hsum_j : ∑ z : V, Walks.greenLen G d (k - s) y z ≤ ((d : ℝ) + 1) / d :=
        SCClkRows.NP.c8_sum_greenLen_le G d hd1 hdeg (k - s) y
      have hrow_i : ∑ i ∈ Ir,
          ∑ lf ∈ (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y),
            ((d : ℝ)⁻¹) ^ k ≤
          (∑ i ∈ Ir, Walks.greenLen G d (k - s) (x i) y) *
            ∑ z : V, Walks.greenLen G d s y z := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => cut_slice_sum_le (hTR i).adm.cut hks.1 hks.2
      have hfib : ∑ i ∈ Ir, Walks.greenLen G d (k - s) (x i) y ≤
          (mult : ℝ) * ∑ z : V, Walks.greenLen G d (k - s) y z := by
        calc ∑ i ∈ Ir, Walks.greenLen G d (k - s) (x i) y
            ≤ ∑ i : ι, Walks.greenLen G d (k - s) (x i) y :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => SCPos0.greenLen_nonneg G d _ _ _)
          _ = ∑ z : V, ∑ i ∈ univ.filter (fun i => x i = z),
                Walks.greenLen G d (k - s) (x i) y := by
              rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset V))
                (g := x) (fun _ _ => Finset.mem_univ _)]
          _ ≤ ∑ z : V, (mult : ℝ) * Walks.greenLen G d (k - s) z y := by
              refine Finset.sum_le_sum fun z _ => ?_
              have e : ∑ i ∈ univ.filter (fun i => x i = z),
                  Walks.greenLen G d (k - s) (x i) y =
                  ((univ.filter (fun i => x i = z)).card : ℝ) *
                    Walks.greenLen G d (k - s) z y := by
                rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
                  Finset.sum_const, nsmul_eq_mul]
              rw [e]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult z)
                (SCPos0.greenLen_nonneg G d _ _ _)
          _ = (mult : ℝ) * ∑ z : V, Walks.greenLen G d (k - s) y z := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun z _ => SCTransport.vb_greenLen_symm G d (k - s) z y
      have hIr_nn : 0 ≤ ∑ z : V, Walks.greenLen G d s y z :=
        Finset.sum_nonneg fun z _ => SCPos0.greenLen_nonneg G d s y z
      have hprod : (∑ i ∈ Ir, Walks.greenLen G d (k - s) (x i) y) *
          ∑ z : V, Walks.greenLen G d s y z ≤ (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2 := by
        have h1 : ∑ i ∈ Ir, Walks.greenLen G d (k - s) (x i) y ≤
            (mult : ℝ) * (((d : ℝ) + 1) / d) :=
          hfib.trans (mul_le_mul_of_nonneg_left hsum_j (Nat.cast_nonneg _))
        calc _ ≤ ((mult : ℝ) * (((d : ℝ) + 1) / d)) * (((d : ℝ) + 1) / d) :=
              mul_le_mul h1 hsum_s hIr_nn (by positivity)
          _ = (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2 := by ring
      exact hrow_i.trans hprod
    · simp only [Finset.sum_const_zero]
      positivity
  -- swap sums and sum over `y` and `k`
  have hKmax_le : (Kmax : ℝ) ≤ ((Mδ + Ccut + 1 : ℕ) : ℝ) * (1 + (r : ℝ)) := by
    have hnat : Kmax ≤ (Mδ + Ccut + 1) * (1 + r) := by
      simp only [hKmaxdef]
      nlinarith
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this ⊢
    linarith
  have hdegv : ((G.neighborFinset v).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast hdeg v
  calc ∑ i ∈ Ir,
        ∑ lf ∈ (T i).P.filter (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
          ((d : ℝ)⁻¹) ^ lf.length
      ≤ ∑ i ∈ Ir, ∑ k ∈ Finset.range Kmax, ∑ y ∈ G.neighborFinset v,
          if 1 ≤ s ∧ s < k then
            ∑ lf ∈ (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y),
              ((d : ℝ)⁻¹) ^ k
          else 0 := Finset.sum_le_sum hrow
    _ = ∑ k ∈ Finset.range Kmax, ∑ y ∈ G.neighborFinset v, ∑ i ∈ Ir,
          if 1 ≤ s ∧ s < k then
            ∑ lf ∈ (T i).P.filter (fun lf => lf.length = k ∧ (T i).lab (lf.take (k - s)) = y),
              ((d : ℝ)⁻¹) ^ k
          else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range Kmax, ∑ _y ∈ G.neighborFinset v,
          (mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ => hky k y
    _ = (Kmax : ℝ) * ((G.neighborFinset v).card : ℝ) *
          ((mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (((Mδ + Ccut + 1 : ℕ) : ℝ) * (1 + (r : ℝ))) * ((d + 1 : ℕ) : ℝ) *
          ((mult : ℝ) * (((d : ℝ) + 1) / d) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hKmax_le hdegv (Nat.cast_nonneg _) (by positivity)
    _ = ((Mδ + Ccut + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (mult : ℝ) *
          (((d : ℝ) + 1) / d) ^ 2 * (1 + (r : ℝ)) := by ring

end helpers

/-- **[CUT-COUNT]** (`N.cut_count`, `overlap.md:66,121–123`). -/
theorem N.cut_count_proof {d : ℕ} (hd : 2 ≤ d) : CutCountStmt d := by
  intro δ Kb Ccut mult hδ _hKb
  set C1 : ℝ := ((⌈1 / δ⌉₊ + Ccut + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (mult : ℝ) *
    (((d : ℝ) + 1) / d) ^ 2
  set C2 : ℝ := ((d + 1 : ℕ) : ℝ) * Real.sqrt ((Ccut : ℝ) * d)
  refine ⟨max C1 C2, d + 1, le_max_of_le_left (by positivity), ?_⟩
  intro V _ _ G _ hdeg O W Gm ι _ _ a x pre n Vi T _hW hmult hTR
  refine ⟨?_, ?_, ?_⟩
  · -- (1) per-scale test count
    intro i lf s
    simpa using cutTstList_filter_sc_length_le Kb (T i) lf s
  · -- (2) cut-side reversal count
    intro v s r
    have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _; linarith
    have hpow : 1 + (r : ℝ) ≤ (1 + (r : ℝ)) ^ (d + 1) := by
      simpa using pow_le_pow_right₀ h1r (show 1 ≤ d + 1 by omega)
    calc ∑ i ∈ univ.filter (fun i => SCCutsPre.rx G d W (x i) = r),
          ∑ lf ∈ (T i).P.filter (fun lf => ∃ t ∈ cutTstList Kb (T i) lf, t.sc = s ∧ t.hd = v),
            ((d : ℝ)⁻¹) ^ lf.length
        ≤ C1 * (1 + (r : ℝ)) := cut_reversal_count_le hd hdeg hδ hmult hTR v s r
      _ ≤ max C1 C2 * (1 + (r : ℝ)) ^ (d + 1) :=
          mul_le_mul (le_max_left C1 C2) hpow (by positivity) (le_max_of_le_left (by positivity))
  · -- (3) per-label leaf mass
    intro i z
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact (cut_label_leaf_mass_le hd hdeg (hTR i) z).trans
      (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Real.rpow_nonneg hd0.le _))

end CritFPTAS.SCOverlap
