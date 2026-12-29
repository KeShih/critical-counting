import CritFPTAS.GeomG2Defs
import CritFPTAS.SCShortN_cancel_join
import CritFPTAS.WalksCycleA
import CritFPTAS.SCCutsPreN_p15_large
import CritFPTAS.SCCutsPreN_cut_raw
import CritFPTAS.CycleSumBound

/-!
# GEOM-G2: proof of the node `first_loop` (`GeomG2N_first_loop`, sorry-free)

Source `proof/geometry.md:25` (`COMP-T12.md` §4.3): nonsimple reduced walks split at their first
repeat into a stem of length `p < r` and an oriented simple cycle `cyc ∈ Walks.OC`, with at most
`2 d^j` cancelled arm tails and `3 d^{D - idx}` targets `o`; summing over `j` (`≤ 2`), cycles
(`2 cycleSum`), stems (`greenLen`), and `p < r` bounds the mass by `48 d^{C0} (1+r)^6 d^{δr} Z`.

Reused: `SCShort.cancel_join_proof`, `Walks.{OC, mem_OC, cw, cycD, cycD_eq, pfrom, mem_pfrom, wd,
dp, mem_dp, sum_dp, sum_le_of_inj}`, `SCCutsPre.N.p15_large_aux.sum_pfrom_len_eq_greenLen`,
`SCCutsPre.N.cut_raw_aux.cycleSum_le_cutCharge`, `SCCutsPre.N.{cutCharge_nonneg, sop_nonneg}`,
`SCTransport.v0b_rowSum`, `CritFPTAS.cycleSum_le_three_quarters`, `SCPos0.{posE_nonneg,
greenLen_nonneg, cycleSum_nonneg}`, `SC.Hrel.N.pcN1a_nonneg`, `GeomG2.{mem_witArms,
card_pivots_near, pathOfList, pathOfList_support}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2.N

open Finset
open CritFPTAS.SCShort CritFPTAS.GeomG2

/-! ## Join-cancellation structure -/

private lemma cancelJoinAux_parts {V : Type*} [DecidableEq V] :
    ∀ (ar κ : List V), ar ≠ [] → κ ≠ [] → ar.head? = κ.head? →
      let res := cancelJoinAux ar κ
      res.1 < ar.length ∧ res.1 < κ.length ∧
      res.2 = (ar.drop res.1).reverse ++ κ.drop (res.1 + 1) ∧
      res.2 = (ar.drop (res.1 + 1)).reverse ++ κ.drop res.1
  | [], _, hne, _, _ => absurd rfl hne
  | [x], κ, _, hk, hhd => by
    rcases κ with _ | ⟨y, kr⟩
    · exact absurd rfl hk
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      simp [cancelJoinAux]
  | x :: x' :: ar'', κ, _, hk, hhd => by
    rcases κ with _ | ⟨y, kr⟩
    · exact absurd rfl hk
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases kr with
      | nil =>
        simp [cancelJoinAux, List.reverse_cons]
      | cons y' kr' =>
        by_cases hxy' : x' = y'
        · subst hxy'
          simp only [cancelJoinAux, true_and, if_true]
          have ih := cancelJoinAux_parts (x' :: ar'') (x' :: kr')
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl
          obtain ⟨h1, h2, h3, h4⟩ := ih
          refine ⟨by simp at h1 ⊢; omega, by simp at h2 ⊢; omega, ?_, ?_⟩
          · simpa [List.drop_succ_cons] using h3
          · simpa [List.drop_succ_cons] using h4
        · simp only [cancelJoinAux, hxy', and_false, if_false, List.drop_zero,
            List.drop_succ_cons, List.length_cons]
          refine ⟨by omega, by omega, trivial, ?_⟩
          simp [List.reverse_cons, List.append_assoc]

private lemma reverse_drop_reverse {α : Type*} (L : List α) (k : ℕ) (hk : k ≤ L.length) :
    (L.reverse.drop k).reverse = L.take (L.length - k) := by
  have h1 : (L.drop (L.length - k)).reverse ++ (L.take (L.length - k)).reverse = L.reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hlen : (L.drop (L.length - k)).reverse.length = k := by
    rw [List.length_reverse, List.length_drop]; omega
  have h2 := List.drop_left (l₁ := (L.drop (L.length - k)).reverse)
    (l₂ := (L.take (L.length - k)).reverse)
  rw [hlen, h1] at h2
  rw [h2, List.reverse_reverse]

private lemma cancelJoin_parts {V : Type*} [DecidableEq V] {A κ : List V}
    (hA : A ≠ []) (hκ : κ ≠ []) (hjoin : A.getLast? = κ.head?) :
    let j := (cancelJoin A κ).1
    let W := (cancelJoin A κ).2
    j < A.length ∧ j < κ.length ∧
    W = A.take (A.length - j) ++ κ.drop (j + 1) ∧
    W = A.take (A.length - 1 - j) ++ κ.drop j := by
  have hrev_ne : A.reverse ≠ [] := by simp [hA]
  have hrev_hd : A.reverse.head? = κ.head? := by rw [List.head?_reverse]; exact hjoin
  have h := cancelJoinAux_parts A.reverse κ hrev_ne hκ hrev_hd
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [List.length_reverse] at h1
  have hr1 := reverse_drop_reverse A (cancelJoinAux A.reverse κ).1 (by omega)
  have hr2 := reverse_drop_reverse A ((cancelJoinAux A.reverse κ).1 + 1) (by omega)
  refine ⟨h1, h2, ?_, ?_⟩
  · simpa [cancelJoin, hr1] using h3
  · have h5 : A.length - ((cancelJoinAux A.reverse κ).1 + 1) =
        A.length - 1 - (cancelJoinAux A.reverse κ).1 := by omega
    simpa [cancelJoin, hr2, h5] using h4

/-! ## First-repeat lollipop decomposition of a nonsimple reduced walk -/

private lemma exists_repeat_of_not_nodup {α : Type*} {L : List α} (h : ¬ L.Nodup) :
    ∃ q, q < L.length ∧ ∃ p < q, L[p]? = L[q]? := by
  rw [List.nodup_iff_injective_getElem] at h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · refine ⟨j.1, j.2, i.1, hlt, ?_⟩
    rw [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2, hij]
  · refine ⟨i.1, i.2, j.1, hgt, ?_⟩
    rw [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem i.2, hij]

private lemma edist_le_of_path_list {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {a b : V} (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    G.edist a b ≤ ((L.length - 1 : ℕ) : ℕ∞) := by
  let p := pathOfList hnd hch ha hb
  have hlen : p.1.length = L.length - 1 := by
    have h1 := p.1.length_support
    rw [pathOfList_support] at h1
    omega
  rw [← hlen]
  exact SimpleGraph.edist_le p.1

/-- Decomposition of a witness `(o, A)` with nonsimple reduced walk into `(stem, cyc, j, tailA)`. -/
private lemma wit_loop_decomp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : ℕ → V} {C0 r : ℕ} {geo : V → V → List V}
    (hgeo : IsGeoMap G geo) {δ : ℝ} {i o : ℕ} {A : List V}
    (hA : A ∈ witArms G v geo δ C0 i o r) (hns : ¬ (redWalk v geo o A).Nodup) :
    let D := ⌊δ * r + C0⌋₊
    ∃ (stem cyc : List V) (j : ℕ) (tailA : List V),
      stem ∈ Walks.pfrom G (v i) ∧ 1 ≤ stem.length ∧ stem.length ≤ r ∧
      cyc ∈ Walks.OC G (stem.getLastD (v i)) ∧
      j ≤ r ∧ j ≤ D ∧
      r - j < (stem ++ cyc).length ∧
      j + ((stem ++ cyc).length - (r - j)) ≤ D ∧
      tailA ∈ (Walks.pfrom G ((stem ++ cyc).getD (r - j) (v i))).filter
        (fun γ => γ.length = j + 1) ∧
      G.edist (stem.getLastD (v i)) (v o) ≤
        ((D - (j + ((stem ++ cyc).length - (r - j))) : ℕ) : ℕ∞) ∧
      A = (stem ++ cyc).take (r - j) ++ tailA := by
  classical
  dsimp only
  set D := ⌊δ * r + C0⌋₊ with hDdef
  obtain ⟨hAlen, hnn⟩ := (mem_witArms G).mp hA
  obtain ⟨_, hAwk, hAnd, hAhd, _, _, w, dg, hAlast, hed, hdgle, _⟩ := hnn
  have hreach : G.Reachable w (v o) :=
    SimpleGraph.reachable_of_edist_ne_top (by rw [hed]; exact ENat.natCast_ne_top dg)
  obtain ⟨hκwk, hκhd, hκlast, hκlen_enat, hκnd⟩ := hgeo w (v o) hreach
  set κ := geo w (v o) with hκdef
  have hκlen : κ.length = dg + 1 := by
    rw [hed] at hκlen_enat
    have h1 : κ.length - 1 = dg := by exact_mod_cast hκlen_enat
    have h2 : 1 ≤ κ.length := List.length_pos_iff.mpr hκwk.1
    omega
  have hdgD : dg ≤ D := by
    apply Nat.le_floor
    rw [hAlen] at hdgle
    simpa using hdgle
  set j := (cancelJoin A κ).1 with hjdef
  set W := (cancelJoin A κ).2 with hWdef
  have hred : redWalk v geo o A = W := by simp [redWalk, hAlast, hκdef, hWdef]
  rw [hred] at hns
  have hcj := cancel_join_proof G A κ (v i) w (v o) hAwk hAnd hAhd hAlast hκwk hκnd hκhd hκlast
  obtain ⟨hjA, hjκ, hWlen_eq, hWwk, hWhd, _, hWpref, _, hWno2⟩ := hcj
  change j ≤ A.length - 1 at hjA
  change j ≤ κ.length - 1 at hjκ
  change W.length + 2 * j = A.length + κ.length - 1 at hWlen_eq
  change SC.Phi.Filter.IsWalk G W at hWwk
  change W.head? = some (v i) at hWhd
  change ∀ k, k + j < A.length → W[k]? = A[k]? at hWpref
  change ∀ k, k + 2 < W.length → W[k]? ≠ W[k + 2]? at hWno2
  have hjr : j ≤ r := by omega
  have hjdg : j ≤ dg := by omega
  have hjD : j ≤ D := le_trans hjdg hdgD
  have hparts := cancelJoin_parts hAwk.1 hκwk.1 (by rw [hAlast, hκhd])
  obtain ⟨_, _, hW1, hW2⟩ := hparts
  change W = A.take (A.length - j) ++ κ.drop (j + 1) at hW1
  change W = A.take (A.length - 1 - j) ++ κ.drop j at hW2
  have hsub1 : A.length - 1 - j = r - j := by omega
  have hsub2 : A.length - j = r - j + 1 := by omega
  rw [hsub1] at hW2
  rw [hsub2] at hW1
  have hWlen : W.length = r + dg + 1 - 2 * j := by omega
  have hdr : W.drop (r - j) = κ.drop j := by
    have hl : (A.take (r - j)).length = r - j := by rw [List.length_take]; omega
    have hdl := List.drop_left (l₁ := A.take (r - j)) (l₂ := κ.drop j)
    rwa [hl, ← hW2] at hdl
  -- Take the minimal index `q` of a repeat in `W`.
  have hex := exists_repeat_of_not_nodup hns
  set q := Nat.find hex with hqdef
  have hqspec := Nat.find_spec hex
  have hqmin : ∀ q' < q, ∀ p' < q', W[p']? ≠ W[q']? := by
    intro q' hq' p' hp' heq
    exact Nat.find_min hex hq' ⟨by omega, p', hp', heq⟩
  obtain ⟨hqlt, p, hpq, hWpq⟩ := hqspec
  change q < W.length at hqlt
  change p < q at hpq
  change W[p]? = W[q]? at hWpq
  -- `W.take q` is `Nodup`.
  have hLnd : (W.take q).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    have hlt_a : a.1 < q := lt_of_lt_of_le a.2 (by rw [List.length_take]; omega)
    have hlt_b : b.1 < q := lt_of_lt_of_le b.2 (by rw [List.length_take]; omega)
    have hget : W[a.1]? = W[b.1]? := by
      simp only [List.getElem_take] at hab
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hab]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hqmin b.1 hlt_b a.1 hlt hget
    · exact hqmin a.1 hlt_a b.1 hgt hget.symm
  -- `r - j < q` since `W.take (r - j + 1) = A.take (r - j + 1)` is `Nodup`.
  have hrj_lt_q : r - j < q := by
    by_contra hle
    push Not at hle
    have htk : W.take (r - j + 1) = A.take (r - j + 1) := by
      rw [hW1, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
        min_self]
    have hnd1 : (W.take (r - j + 1)).Nodup := by
      rw [htk]; exact hAnd.sublist (List.take_sublist _ _)
    have hp1 : p < (W.take (r - j + 1)).length := by rw [List.length_take]; omega
    have hq1 : q < (W.take (r - j + 1)).length := by rw [List.length_take]; omega
    have heq : (W.take (r - j + 1))[p] = (W.take (r - j + 1))[q] := by
      simp only [List.getElem_take]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hqlt] at hWpq
      exact Option.some.inj hWpq
    have := (List.Nodup.getElem_inj_iff hnd1).mp heq
    omega
  -- `p < r - j` since `W.drop (r - j) = κ.drop j` is `Nodup`.
  have hp_lt_rj : p < r - j := by
    by_contra hle
    push Not at hle
    have hnd2 : (W.drop (r - j)).Nodup := by
      rw [hdr]; exact hκnd.sublist (List.drop_sublist _ _)
    have hp2 : p - (r - j) < (W.drop (r - j)).length := by rw [List.length_drop]; omega
    have hq2 : q - (r - j) < (W.drop (r - j)).length := by rw [List.length_drop]; omega
    have heq : (W.drop (r - j))[p - (r - j)] = (W.drop (r - j))[q - (r - j)] := by
      simp only [List.getElem_drop]
      have e1 : r - j + (p - (r - j)) = p := by omega
      have e2 : r - j + (q - (r - j)) = q := by omega
      simp only [e1, e2]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hqlt] at hWpq
      exact Option.some.inj hWpq
    have := (List.Nodup.getElem_inj_iff hnd2).mp heq
    omega
  -- `p + 3 ≤ q` (no self-loop and no immediate reversal).
  have hq_ge_p3 : p + 3 ≤ q := by
    have hne1 : q ≠ p + 1 := by
      intro h1
      have hadj : G.Adj W[p] W[p + 1] :=
        (List.isChain_iff_getElem.mp hWwk.2) p (by omega)
      have hWpq' : W[p]? = W[p + 1]? := by rwa [h1] at hWpq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hWpq'
      exact G.ne_of_adj hadj (Option.some.inj hWpq')
    have hne2 : q ≠ p + 2 := by
      intro h2
      have := hWno2 p (by omega)
      rw [← h2] at this
      exact this hWpq
    omega
  -- Split `Lpre := W.take q` into `stem` and `cyc`.
  set Lpre := W.take q with hLpredef
  have hLlen : Lpre.length = q := by rw [hLpredef, List.length_take]; omega
  have hLch : Lpre.IsChain G.Adj := hWwk.2.take q
  have hLhd : Lpre.head? = some (v i) := by
    rw [hLpredef, List.head?_take, if_neg (by omega)]; exact hWhd
  set stem := Lpre.take (p + 1) with hstemdef
  set cyc := Lpre.drop (p + 1) with hcycdef
  have hsc : stem ++ cyc = Lpre := List.take_append_drop (p + 1) Lpre
  have hstem_len : stem.length = p + 1 := by rw [hstemdef, List.length_take]; omega
  have hstem_hd : stem.head? = some (v i) := by
    rw [hstemdef, List.head?_take, if_neg (by omega)]; exact hLhd
  have hstem_mem : stem ∈ Walks.pfrom G (v i) :=
    Walks.mem_pfrom.mpr ⟨hstem_hd, hLnd.sublist (List.take_sublist _ _), hLch.take _⟩
  have hWp_eq_Wq : W[p]'(by omega) = W[q]'hqlt := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hqlt] at hWpq
    exact Option.some.inj hWpq
  set x := W[p]'(by omega) with hxdef
  have hstem_last : stem.getLastD (v i) = x := by
    have htake : stem = Lpre.take p ++ [Lpre[p]'(by omega)] := by
      rw [hstemdef, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    rw [htake, List.getLastD_eq_getLast?, List.getLast?_append]
    simp [Lpre, hxdef]
  have hcyc_mem : cyc ∈ Walks.OC G (stem.getLastD (v i)) := by
    rw [hstem_last, Walks.mem_OC]
    have hdrop_p : Lpre.drop p = x :: cyc := by
      have := List.drop_eq_getElem_cons (l := Lpre) (i := p) (by omega)
      simpa [Lpre, hcycdef, hxdef] using this
    have hch_p : (x :: cyc).IsChain G.Adj := hdrop_p ▸ hLch.drop p
    rw [List.isChain_cons] at hch_p
    refine ⟨by rw [hcycdef, List.length_drop]; omega,
      hdrop_p ▸ hLnd.sublist (List.drop_sublist _ _), hch_p.2, hch_p.1, ?_⟩
    intro u hu
    rw [hcycdef, List.getLast?_drop, if_neg (by omega)] at hu
    have hLne : Lpre ≠ [] := by intro h; rw [h] at hLlen; simp at hLlen; omega
    rw [List.getLast?_eq_some_getLast hLne, Option.mem_def, Option.some.injEq] at hu
    have hlast_val : Lpre.getLast hLne = W[q - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp [Lpre, hLlen]
    rw [← hu, hlast_val, hWp_eq_Wq]
    have hadj := (List.isChain_iff_getElem.mp hWwk.2) (q - 1) (by omega)
    simpa [show q - 1 + 1 = q by omega] using hadj
  -- Distance from `x = W[q]` to `v o` along `κ`.
  set idx := j + (q - (r - j)) with hidxdef
  have hidx_lt : idx < κ.length := by omega
  have hidx_le_dg : idx ≤ dg := by omega
  have hidx_le_D : idx ≤ D := le_trans hidx_le_dg hdgD
  have hκ_idx : κ[idx]? = some x := by
    have h1 : W[q]? = (W.drop (r - j))[q - (r - j)]? := by
      rw [List.getElem?_drop, show r - j + (q - (r - j)) = q by omega]
    rw [hdr, List.getElem?_drop] at h1
    rw [← h1, List.getElem?_eq_getElem hqlt, ← hWp_eq_Wq]
  have hed_x : G.edist (stem.getLastD (v i)) (v o) ≤ ((D - idx : ℕ) : ℕ∞) := by
    rw [hstem_last]
    set τ := κ.drop idx with hτdef
    have hτ_hd : τ.head? = some x := by rw [hτdef, List.head?_drop]; exact hκ_idx
    have hτ_last : τ.getLast? = some (v o) := by
      rw [hτdef, List.getLast?_drop, if_neg (by omega)]; exact hκlast
    have h1 := edist_le_of_path_list (hκnd.sublist (List.drop_sublist _ _))
      (hκwk.2.drop idx) hτ_hd hτ_last
    have hτlen : τ.length - 1 = dg - idx := by rw [hτdef, List.length_drop]; omega
    rw [hτlen] at h1
    exact h1.trans (by exact_mod_cast Nat.sub_le_sub_right hdgD idx)
  -- Tail of `A` from index `r - j`.
  set tailA := A.drop (r - j) with htaildef
  have htail_len : tailA.length = j + 1 := by rw [htaildef, List.length_drop]; omega
  have htail_hd : tailA.head? = some (Lpre.getD (r - j) (v i)) := by
    rw [htaildef, List.head?_drop]
    have h1 : W[r - j]? = A[r - j]? := hWpref (r - j) (by omega)
    have h2 : Lpre[r - j]? = W[r - j]? := by
      rw [hLpredef, List.getElem?_take, if_pos hrj_lt_q]
    rw [← h1, ← h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have htail_mem : tailA ∈ (Walks.pfrom G (Lpre.getD (r - j) (v i))).filter
      (fun γ => γ.length = j + 1) := by
    rw [mem_filter, Walks.mem_pfrom]
    exact ⟨⟨htail_hd, hAnd.sublist (List.drop_sublist _ _), hAwk.2.drop _⟩, htail_len⟩
  have hA_rec : A = Lpre.take (r - j) ++ tailA := by
    have h1 : Lpre.take (r - j) = A.take (r - j) := by
      rw [hLpredef, List.take_take, min_eq_left (by omega), hW2,
        List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, min_self]
    rw [h1, htaildef, List.take_append_drop]
  refine ⟨stem, cyc, j, tailA, hstem_mem, by omega, by omega, hcyc_mem, hjr, hjD, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [hsc, hLlen]; exact hrj_lt_q
  · rw [hsc, hLlen]; exact hidx_le_D
  · rw [hsc]; exact htail_mem
  · rw [hsc, hLlen]; exact hed_x
  · rw [hsc]; exact hA_rec

/-! ## Counting and `V₀` helpers -/

/-- Simple paths of length `j` from `u` number at most `2 d^j` (`v0b_rowSum`). -/
private lemma card_pfrom_len_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (u : V) (j : ℕ) :
    (((Walks.pfrom G u).filter (fun γ => γ.length = j + 1)).card : ℝ) ≤ 2 * (d : ℝ) ^ j := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 := SCCutsPre.N.p15_large_aux.sum_pfrom_len_eq_greenLen G d j u (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, nsmul_eq_mul] at h1
  have hrow : ∑ z, Walks.greenLen G d j u z ≤ ((d : ℝ) + 1) / d :=
    SCTransport.v0b_rowSum G (by omega) hdeg j u
  have hq : ((d : ℝ) + 1) / d ≤ 2 := by
    rw [div_le_iff₀ hd0]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : (((Walks.pfrom G u).filter (fun γ => γ.length = j + 1)).card : ℝ) *
      ((d : ℝ)⁻¹) ^ j ≤ 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hd0.le j)
  have hcancel : ((d : ℝ)⁻¹) ^ j * (d : ℝ) ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
  calc (((Walks.pfrom G u).filter (fun γ => γ.length = j + 1)).card : ℝ)
      = (((Walks.pfrom G u).filter (fun γ => γ.length = j + 1)).card : ℝ) *
          (((d : ℝ)⁻¹) ^ j * (d : ℝ) ^ j) := by rw [hcancel, mul_one]
    _ = (((Walks.pfrom G u).filter (fun γ => γ.length = j + 1)).card : ℝ) *
          ((d : ℝ)⁻¹) ^ j * (d : ℝ) ^ j := by ring
    _ ≤ 2 * (d : ℝ) ^ j := h3

/-- `Σ_{j < M} d^{-j} ≤ 2` for `d ≥ 2`. -/
private lemma sum_inv_pow_le_two {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ∑ j ∈ range M, ((d : ℝ)⁻¹) ^ j ≤ 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hinv : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hd2
  calc ∑ j ∈ range M, ((d : ℝ)⁻¹) ^ j
      ≤ ∑ j ∈ range M, (1 / 2 : ℝ) ^ j :=
        sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv j
    _ = ((1 / 2 : ℝ) ^ M - 1) / ((1 / 2 : ℝ) - 1) := geom_sum_eq (by norm_num) M
    _ = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
    _ ≤ 2 := by
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
        linarith

/-- `Σ_x G_p(u, x) D(x) ≤ 2 (1 + p)^4 V₀(u)` directly from the definition of `V₀`. -/
private lemma sum_greenLen_cycleSum_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1) (p : ℕ) (u : V) :
    ∑ x, Walks.greenLen G d p u x * cycleSum G d x ≤
      2 * (1 + (p : ℝ)) ^ 4 * SCCutsPre.V0c G d u := by
  set f : V → ℝ := fun y =>
    SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y with hfdef
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (SCCutsPre.N.cutCharge_nonneg hd G hdeg y)
  have hV0_nn : 0 ≤ SCCutsPre.V0c G d u :=
    le_min zero_le_one (SCCutsPre.N.sop_nonneg G d hf0 u)
  by_cases hp : p < Fintype.card V
  · have hcf : ∀ y, cycleSum G d y ≤ f y := fun y => by
      have h1 := SCCutsPre.N.cut_raw_aux.cycleSum_le_cutCharge G hd hdeg y
      have h2 := SCPos0.posE_nonneg G d y
      have h3 : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
      simp only [hfdef]; linarith
    have hSop_ge : (((1 : ℝ) + p) ^ 4)⁻¹ * ∑ x, Walks.greenLen G d p u x * cycleSum G d x ≤
        SCTransport.Sop G d f u := by
      have hle : ∑ x, Walks.greenLen G d p u x * cycleSum G d x ≤
          ∑ x, Walks.greenLen G d p u x * f x :=
        sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hcf x) (SCPos0.greenLen_nonneg G d p u x)
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
      unfold SCTransport.Sop
      exact Finset.single_le_sum
        (f := fun l : ℕ => (((1 : ℝ) + l) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d l u y * f y)
        (fun l _ => mul_nonneg (by positivity)
          (sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l u y) (hf0 y)))
        (mem_range.mpr hp)
    have hB1 : ∑ x, Walks.greenLen G d p u x * cycleSum G d x ≤
        (1 + (p : ℝ)) ^ 4 * SCTransport.Sop G d f u := by
      have hpos : (0 : ℝ) < (1 + (p : ℝ)) ^ 4 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hSop_ge hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    have hB2 : ∑ x, Walks.greenLen G d p u x * cycleSum G d x ≤ 2 := by
      have hrow : ∑ x, Walks.greenLen G d p u x ≤ ((d : ℝ) + 1) / d :=
        SCTransport.v0b_rowSum G (by omega) hdeg p u
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hq : ((d : ℝ) + 1) / d ≤ 2 := by
        rw [div_le_iff₀ hd0]
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      calc ∑ x, Walks.greenLen G d p u x * cycleSum G d x
          ≤ ∑ x, Walks.greenLen G d p u x * 1 :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              ((CritFPTAS.cycleSum_le_three_quarters d hd G hdeg x).trans (by norm_num))
              (SCPos0.greenLen_nonneg G d p u x)
        _ = ∑ x, Walks.greenLen G d p u x := by simp
        _ ≤ 2 := hrow.trans hq
    have hp4 : (1 : ℝ) ≤ (1 + (p : ℝ)) ^ 4 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
    have hS0 : 0 ≤ SCTransport.Sop G d f u := SCCutsPre.N.sop_nonneg G d hf0 u
    change _ ≤ 2 * (1 + (p : ℝ)) ^ 4 * min 1 (SCTransport.Sop G d f u)
    rcases le_total 1 (SCTransport.Sop G d f u) with h | h
    · rw [min_eq_left h, mul_one]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · have hzero : ∀ x, Walks.greenLen G d p u x = 0 := fun x => by
      unfold Walks.greenLen
      apply Finset.sum_eq_zero
      intro q hq
      rw [mem_filter] at hq
      have h1 : q.1.support.length ≤ Fintype.card V := q.2.support_nodup.length_le_card
      have h2 := q.1.length_support
      omega
    simp only [hzero, zero_mul, sum_const_zero]
    positivity

/-- Backbone sum of `V₀` is at most `Z` (`geometry.md:25`). -/
private lemma sum_V0c_backbone_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (v : ℕ → V) (N : ℕ)
    (hbb : SCLevels.IsBackbone G v N) :
    ∑ i ∈ range (N + 1), SCCutsPre.V0c G d (v i) ≤ zG G d v N := by
  have hinj : Set.InjOn v (range (N + 1) : Set ℕ) := by
    intro i hi j hj hij
    exact hbb.2 i j (Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hi)))
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hj))) hij
  have himg : (range (N + 1)).image v = (SCLevels.bbList v N).toFinset := by
    ext x
    simp [SCLevels.bbList]
  rw [← Finset.sum_image (f := fun x => SCCutsPre.V0c G d x) hinj, himg]
  unfold zG SCLevels.zN5
  linarith [SC.Hrel.N.pcN1a_nonneg hd G (SCLevels.bbList v N)]

/-- Exponent cancellation identity for fixed `(stem, cyc, j)`. -/
private lemma loop_exp_eq {d : ℕ} (hd : 2 ≤ d) {r D j q : ℕ}
    (hjr : j ≤ r) (hrjq : r - j < q) (hidx : j + (q - (r - j)) ≤ D) :
    ((d : ℝ)⁻¹) ^ r * (2 * (d : ℝ) ^ j * (3 * (d : ℝ) ^ (D - (j + (q - (r - j)))))) =
      6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * ((d : ℝ)⁻¹) ^ q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hexp : D - (j + (q - (r - j))) + q + j + j = D + r := by omega
  have hmul : (d : ℝ) ^ (r + j + q) ≠ 0 := (pow_pos hd0 _).ne'
  apply mul_right_cancel₀ hmul
  have h1 : ∀ a b : ℕ, ((d : ℝ)⁻¹) ^ a * (d : ℝ) ^ a = 1 := fun a _ => by
    rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
  calc ((d : ℝ)⁻¹) ^ r * (2 * (d : ℝ) ^ j * (3 * (d : ℝ) ^ (D - (j + (q - (r - j)))))) *
        (d : ℝ) ^ (r + j + q)
      = 6 * (((d : ℝ)⁻¹) ^ r * (d : ℝ) ^ r) *
          ((d : ℝ) ^ (D - (j + (q - (r - j)))) * (d : ℝ) ^ q * (d : ℝ) ^ j * (d : ℝ) ^ j) := by
          rw [pow_add, pow_add]; ring
    _ = 6 * (d : ℝ) ^ (D - (j + (q - (r - j))) + q + j + j) := by
          rw [h1 r 0, mul_one, ← pow_add, ← pow_add, ← pow_add]
    _ = 6 * (d : ℝ) ^ (D + r) := by rw [hexp]
    _ = 6 * (d : ℝ) ^ D * (((d : ℝ)⁻¹) ^ j * (d : ℝ) ^ j) *
          (((d : ℝ)⁻¹) ^ q * (d : ℝ) ^ q) * (d : ℝ) ^ r := by
          rw [h1 j 0, h1 q 0, mul_one, mul_one, pow_add]; ring
    _ = 6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * ((d : ℝ)⁻¹) ^ q * (d : ℝ) ^ (r + j + q) := by
          rw [pow_add, pow_add]; ring

/-! ## Per-pivot bound and main node proof -/

private lemma first_loop_row {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, G.degree u ≤ d + 1)
    (v : ℕ → V) (N Cm Cdisp C0 : ℕ) (hbb : SCLevels.IsBackbone G v N)
    (geo : V → V → List V) (hgeo : IsGeoMap G geo) (δ : ℝ) (i r : ℕ) (hr : 1 ≤ r) :
    ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r ≤
      48 * (d : ℝ) ^ ⌊δ * r + C0⌋₊ * (1 + (r : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) := by
  classical
  set D := ⌊δ * r + C0⌋₊ with hDdef
  set Src := Walks.dp (range (N + 1))
    (fun o => (witArms G v geo δ C0 i o r).filter (fun A => ¬ (redWalk v geo o A).Nodup)) with hSrc
  have h1 : ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r ≤
      ∑ _e ∈ Src, ((d : ℝ)⁻¹) ^ r := by
    rw [hSrc, Walks.sum_dp]
    refine sum_le_sum fun o _ => ?_
    simp only [sum_const, nsmul_eq_mul, mul_comm]
    unfold witMassL
    split_ifs
    · exact le_rfl
    · positivity
  -- Build the nested `dp` target finset for `(stem, cyc, j, tailA, o)`.
  set T_stem := (Walks.pfrom G (v i)).filter (fun s => 1 ≤ s.length ∧ s.length ≤ r)
  set P1 := Walks.dp T_stem (fun s => Walks.OC G (s.getLastD (v i)))
  set P2 := Walks.dp P1 (fun sc => (range (min r D + 1)).filter
    (fun j => r - j < (sc.1 ++ sc.2).length ∧ j + ((sc.1 ++ sc.2).length - (r - j)) ≤ D))
  set P3 := Walks.dp P2 (fun scj =>
    (Walks.pfrom G ((scj.1.1 ++ scj.1.2).getD (r - scj.2) (v i))).filter
      (fun γ => γ.length = scj.2 + 1))
  set Tgt := Walks.dp P3 (fun scjt => (range (N + 1)).filter (fun o =>
    G.edist (scjt.1.1.1.getLastD (v i)) (v o) ≤
      ((D - (scjt.1.2 + ((scjt.1.1.1 ++ scjt.1.1.2).length - (r - scjt.1.2))) : ℕ) : ℕ∞)))
  -- Injection `φ : Src → Tgt` from `wit_loop_decomp`.
  let φ : ℕ × List V → ((((List V × List V) × ℕ) × List V) × ℕ) := fun e =>
    if he : e ∈ Src then
      let hex := wit_loop_decomp G hgeo
        (mem_filter.mp (Walks.mem_dp.mp he).2).1
        (mem_filter.mp (Walks.mem_dp.mp he).2).2
      let stem := Classical.choose hex
      let h1 := Classical.choose_spec hex
      let cyc := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let j := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let tailA := Classical.choose h3
      ((((stem, cyc), j), tailA), e.1)
    else (((([], []), 0), []), 0)
  have hφ_spec : ∀ e (he : e ∈ Src),
      φ e ∈ Tgt ∧ (φ e).2 = e.1 ∧
      e.2 = ((φ e).1.1.1.1 ++ (φ e).1.1.1.2).take (r - (φ e).1.1.2) ++ (φ e).1.2 := by
    intro e he
    simp only [φ, dif_pos he]
    set hex := wit_loop_decomp G hgeo
      (mem_filter.mp (Walks.mem_dp.mp he).2).1
      (mem_filter.mp (Walks.mem_dp.mp he).2).2
    set stem := Classical.choose hex
    set h1 := Classical.choose_spec hex
    set cyc := Classical.choose h1
    set h2 := Classical.choose_spec h1
    set j := Classical.choose h2
    set h3 := Classical.choose_spec h2
    set tailA := Classical.choose h3
    obtain ⟨hs_pf, hs1, hsr, hc_oc, hjr, hjD, hrjq, hidx, htail, hed, hArec⟩ :=
      Classical.choose_spec h3
    refine ⟨?_, trivial, hArec⟩
    simp only [Tgt, P3, P2, P1, Walks.mem_dp]
    exact ⟨⟨⟨⟨mem_filter.mpr ⟨hs_pf, hs1, hsr⟩, hc_oc⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), hrjq, hidx⟩⟩, htail⟩,
      mem_filter.mpr ⟨(Walks.mem_dp.mp he).1, hed⟩⟩
  have h2 : ∑ _e ∈ Src, ((d : ℝ)⁻¹) ^ r ≤ ∑ _t ∈ Tgt, ((d : ℝ)⁻¹) ^ r :=
    Walks.sum_le_of_inj φ (fun _ _ => by positivity)
      (fun e he => (hφ_spec e he).1)
      (fun e₁ he₁ e₂ he₂ heq => by
        obtain ⟨_, ho₁, hA₁⟩ := hφ_spec e₁ he₁
        obtain ⟨_, ho₂, hA₂⟩ := hφ_spec e₂ he₂
        exact Prod.ext (by rw [← ho₁, ← ho₂, heq]) (by rw [hA₁, hA₂, heq]))
      (fun _ _ => le_rfl)
  -- Expand and bound the target sum from the inside out.
  have h3 : ∑ _t ∈ Tgt, ((d : ℝ)⁻¹) ^ r ≤
      12 * (d : ℝ) ^ D * ∑ stem ∈ T_stem,
        Walks.wd d stem * ∑ cyc ∈ Walks.OC G (stem.getLastD (v i)), Walks.cw d cyc := by
    simp only [Tgt, P3, P2, P1, Walks.sum_dp]
    rw [mul_sum]
    refine sum_le_sum fun stem hstem => ?_
    rw [← mul_assoc, mul_sum]
    refine sum_le_sum fun cyc hcyc => ?_
    set q := (stem ++ cyc).length with hqdef
    have hq_eq : q = (stem.length - 1) + (cyc.length + 1) := by
      have hs1 := (mem_filter.mp hstem).2.1
      rw [hqdef, List.length_append]; omega
    have hwdcw : ((d : ℝ)⁻¹) ^ q = Walks.wd d stem * Walks.cw d cyc := by
      unfold Walks.wd Walks.cw
      rw [hq_eq, pow_add]
    have hinner : ∀ j ∈ (range (min r D + 1)).filter
        (fun j => r - j < q ∧ j + (q - (r - j)) ≤ D),
        ∑ _tailA ∈ (Walks.pfrom G ((stem ++ cyc).getD (r - j) (v i))).filter
            (fun γ => γ.length = j + 1),
          ∑ _o ∈ (range (N + 1)).filter (fun o => G.edist (stem.getLastD (v i)) (v o) ≤
              ((D - (j + (q - (r - j))) : ℕ) : ℕ∞)), ((d : ℝ)⁻¹) ^ r ≤
        6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * (Walks.wd d stem * Walks.cw d cyc) := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      obtain ⟨hjmin, hrjq, hidx⟩ := hj
      have hjr : j ≤ r := by omega
      simp only [sum_const, nsmul_eq_mul]
      have ho_le : (((range (N + 1)).filter (fun o => G.edist (stem.getLastD (v i)) (v o) ≤
            ((D - (j + (q - (r - j))) : ℕ) : ℕ∞))).card : ℝ) ≤
          3 * (d : ℝ) ^ (D - (j + (q - (r - j)))) := by
        exact_mod_cast card_pivots_near G hd hdeg hbb (stem.getLastD (v i))
          (D - (j + (q - (r - j))))
      have ht_le := card_pfrom_len_le G hd hdeg ((stem ++ cyc).getD (r - j) (v i)) j
      calc (((Walks.pfrom G ((stem ++ cyc).getD (r - j) (v i))).filter
              (fun γ => γ.length = j + 1)).card : ℝ) *
            ((((range (N + 1)).filter (fun o => G.edist (stem.getLastD (v i)) (v o) ≤
                ((D - (j + (q - (r - j))) : ℕ) : ℕ∞))).card : ℝ) * ((d : ℝ)⁻¹) ^ r)
          ≤ (2 * (d : ℝ) ^ j) * ((3 * (d : ℝ) ^ (D - (j + (q - (r - j))))) * ((d : ℝ)⁻¹) ^ r) :=
            mul_le_mul ht_le (mul_le_mul_of_nonneg_right ho_le (by positivity))
              (by positivity) (by positivity)
        _ = ((d : ℝ)⁻¹) ^ r *
              (2 * (d : ℝ) ^ j * (3 * (d : ℝ) ^ (D - (j + (q - (r - j)))))) := by ring
        _ = 6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * ((d : ℝ)⁻¹) ^ q :=
              loop_exp_eq hd hjr hrjq hidx
        _ = 6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * (Walks.wd d stem * Walks.cw d cyc) := by
              rw [hwdcw]
    calc ∑ j ∈ (range (min r D + 1)).filter
            (fun j => r - j < q ∧ j + (q - (r - j)) ≤ D),
          ∑ _tailA ∈ (Walks.pfrom G ((stem ++ cyc).getD (r - j) (v i))).filter
              (fun γ => γ.length = j + 1),
            ∑ _o ∈ (range (N + 1)).filter (fun o => G.edist (stem.getLastD (v i)) (v o) ≤
                ((D - (j + (q - (r - j))) : ℕ) : ℕ∞)), ((d : ℝ)⁻¹) ^ r
        ≤ ∑ j ∈ (range (min r D + 1)).filter
              (fun j => r - j < q ∧ j + (q - (r - j)) ≤ D),
            6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * (Walks.wd d stem * Walks.cw d cyc) :=
          sum_le_sum hinner
      _ ≤ ∑ j ∈ range (min r D + 1),
            6 * (d : ℝ) ^ D * ((d : ℝ)⁻¹) ^ j * (Walks.wd d stem * Walks.cw d cyc) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (Walks.wd_nonneg d _) (Walks.cw_nonneg d _)))
      _ = 6 * (d : ℝ) ^ D * (Walks.wd d stem * Walks.cw d cyc) *
            ∑ j ∈ range (min r D + 1), ((d : ℝ)⁻¹) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ 6 * (d : ℝ) ^ D * (Walks.wd d stem * Walks.cw d cyc) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_le_two hd _)
            (mul_nonneg (by positivity) (mul_nonneg (Walks.wd_nonneg d _) (Walks.cw_nonneg d _)))
      _ = 12 * (d : ℝ) ^ D * Walks.wd d stem * Walks.cw d cyc := by ring
  -- Sum cycles (`2 cycleSum`), group stems by length `p < r`, and bound by `V₀`.
  have h4 : ∑ stem ∈ T_stem,
        Walks.wd d stem * ∑ cyc ∈ Walks.OC G (stem.getLastD (v i)), Walks.cw d cyc ≤
      4 * (1 + (r : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) := by
    have hcyc_eq : ∀ stem : List V,
        ∑ cyc ∈ Walks.OC G (stem.getLastD (v i)), Walks.cw d cyc =
          2 * cycleSum G d (stem.getLastD (v i)) := fun stem => by
      have h := Walks.cycD_eq (G := G) d (stem.getLastD (v i))
      change cycleSum G d (stem.getLastD (v i)) = _ at h
      linarith
    simp_rw [hcyc_eq]
    have hmaps : ∀ stem ∈ T_stem, stem.length - 1 ∈ range r := by
      intro stem hstem
      simp only [T_stem, mem_filter] at hstem
      rw [mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ p ∈ range r,
        ∑ stem ∈ T_stem.filter (fun s => s.length - 1 = p),
          Walks.wd d stem * (2 * cycleSum G d (stem.getLastD (v i))) =
        2 * ∑ x, Walks.greenLen G d p (v i) x * cycleSum G d x := by
      intro p hp
      have hpr := mem_range.mp hp
      have hfilt : T_stem.filter (fun s => s.length - 1 = p) =
          (Walks.pfrom G (v i)).filter (fun s => s.length = p + 1) := by
        ext s; simp only [T_stem, mem_filter]; constructor
        · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, by omega⟩
      rw [hfilt, ← SCCutsPre.N.p15_large_aux.sum_pfrom_len_eq_greenLen G d p (v i) (cycleSum G d),
        mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have hsl := (mem_filter.mp hs).2
      unfold Walks.wd
      rw [show s.length - 1 = p by omega]; ring
    have hV0_nn : 0 ≤ SCCutsPre.V0c G d (v i) := by
      unfold SCCutsPre.V0c
      exact SCLarge.V0_nonneg' G d (SCCutsPre.N.cutCharge_nonneg hd G hdeg) (v i)
    calc ∑ p ∈ range r, ∑ stem ∈ T_stem.filter (fun s => s.length - 1 = p),
            Walks.wd d stem * (2 * cycleSum G d (stem.getLastD (v i)))
        = ∑ p ∈ range r, 2 * ∑ x, Walks.greenLen G d p (v i) x * cycleSum G d x :=
          sum_congr rfl hfib
      _ ≤ ∑ p ∈ range r, 2 * (2 * (1 + (p : ℝ)) ^ 4 * SCCutsPre.V0c G d (v i)) :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (sum_greenLen_cycleSum_le G hd hdeg p (v i)) (by norm_num)
      _ ≤ ∑ _p ∈ range r, 4 * (1 + (r : ℝ)) ^ 4 * SCCutsPre.V0c G d (v i) := by
          refine sum_le_sum fun p hp => ?_
          have hpr : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast (mem_range.mp hp).le
          have hp4 : (1 + (p : ℝ)) ^ 4 ≤ (1 + (r : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
          have : 2 * (2 * (1 + (p : ℝ)) ^ 4 * SCCutsPre.V0c G d (v i)) =
              4 * (1 + (p : ℝ)) ^ 4 * SCCutsPre.V0c G d (v i) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 (by norm_num)) hV0_nn
      _ = 4 * (r : ℝ) * (1 + (r : ℝ)) ^ 4 * SCCutsPre.V0c G d (v i) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ 4 * (1 + (r : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) := by
          have hr1 : (r : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) r]
          have hpow : (r : ℝ) * (1 + (r : ℝ)) ^ 4 ≤ (1 + (r : ℝ)) ^ 6 := by
            calc (r : ℝ) * (1 + (r : ℝ)) ^ 4
                ≤ (1 + (r : ℝ)) ^ 2 * (1 + (r : ℝ)) ^ 4 :=
                  mul_le_mul_of_nonneg_right hr1 (by positivity)
              _ = (1 + (r : ℝ)) ^ 6 := by ring
          exact mul_le_mul_of_nonneg_right (by linarith) hV0_nn
  calc ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r
      ≤ ∑ _e ∈ Src, ((d : ℝ)⁻¹) ^ r := h1
    _ ≤ ∑ _t ∈ Tgt, ((d : ℝ)⁻¹) ^ r := h2
    _ ≤ 12 * (d : ℝ) ^ D * ∑ stem ∈ T_stem,
          Walks.wd d stem * ∑ cyc ∈ Walks.OC G (stem.getLastD (v i)), Walks.cw d cyc := h3
    _ ≤ 12 * (d : ℝ) ^ D * (4 * (1 + (r : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 48 * (d : ℝ) ^ D * (1 + (r : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) := by ring

/-- Proof of the node `first_loop` (`geometry.md:25`). -/
theorem first_loop_proof {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (r : ℕ), 1 ≤ r →
          ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨48 * (d : ℝ) ^ C0, by positivity,
    fun V _ _ G _ hdeg v N hbb geo hgeo δ hδ _ r hr => ?_⟩
  have hDle : (d : ℝ) ^ ⌊δ * r + C0⌋₊ ≤ (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (d : ℝ) C0, ← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    have h0 : (0 : ℝ) ≤ δ * r + C0 := by positivity
    linarith [Nat.floor_le h0]
  have hz0 : 0 ≤ zG G d v N := zG_nonneg G hd hdeg v N
  calc ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassL G v N d Cm Cdisp C0 geo δ i o r
      ≤ ∑ i ∈ range (N + 1),
          48 * (d : ℝ) ^ ⌊δ * r + C0⌋₊ * (1 + (r : ℝ)) ^ 6 * SCCutsPre.V0c G d (v i) :=
        sum_le_sum fun i _ => first_loop_row G hd hdeg v N Cm Cdisp C0 hbb geo hgeo δ i r hr
    _ = 48 * (d : ℝ) ^ ⌊δ * r + C0⌋₊ * (1 + (r : ℝ)) ^ 6 *
          ∑ i ∈ range (N + 1), SCCutsPre.V0c G d (v i) := by rw [mul_sum]
    _ ≤ 48 * (d : ℝ) ^ ⌊δ * r + C0⌋₊ * (1 + (r : ℝ)) ^ 6 * zG G d v N :=
        mul_le_mul_of_nonneg_left (sum_V0c_backbone_le G hd v N hbb) (by positivity)
    _ ≤ 48 * ((d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r)) * (1 + (r : ℝ)) ^ 6 * zG G d v N := by gcongr
    _ = 48 * (d : ℝ) ^ C0 * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (δ * r) * zG G d v N := by ring

end CritFPTAS.GeomG2.N
