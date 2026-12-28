import CritFPTAS.SCShortDefs

/-!
# Proof of `witness_cap` (`SCShortN_witness_cap`, sorry-free)

Source: `proof/geometry.md:22`, `proof/shortening.md:17, 161`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open SimpleGraph
open CritFPTAS.SC.Phi.Filter (IsWalk)
open CritFPTAS.SC.Phi.Geo3 (ballLv capTestP aOf aPlus capFi)

/-- A walk in `G` built from a vertex list satisfies `edist u x ≤ length` for every vertex `x`. -/
private lemma edist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∀ x ∈ p.support, G.edist u x ≤ (p.length : ℕ∞) := by
  induction p with
  | nil =>
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    simp
  | @cons a b c hab q ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · simp
    · calc
        G.edist a x ≤ G.edist a b + G.edist b x := G.edist_triangle
        _ ≤ (hab.toWalk.length : ℕ∞) + (q.length : ℕ∞) :=
          add_le_add (G.edist_le hab.toWalk) (ih x hx')
        _ = ((Walk.cons hab q).length : ℕ∞) := by
          simp [add_comm]

/-- A non-backtracking walk has consecutive edges distinct (`List.IsChain (· ≠ ·) p.edges`). -/
private lemma isChain_ne_edges_of_nonback {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v),
      (∀ k, k + 2 < p.support.length → p.support[k]? ≠ p.support[k + 2]?) →
      List.IsChain (· ≠ ·) p.edges
  | _, _, .nil, _ => List.IsChain.nil
  | _, _, .cons _ .nil, _ => List.IsChain.singleton _
  | a, _, .cons (v := b) h1 (.cons (v := c) h2 q), hnb => by
    have hac : a ≠ c := by
      have h0 := hnb 0 (by simp)
      simp only [Walk.support_cons, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0
      rw [List.getElem?_eq_getElem (by simp), Walk.support_getElem_zero] at h0
      intro heq
      exact h0 (congrArg some heq)
    have hedge : s(a, b) ≠ s(b, c) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hab, _⟩ | ⟨rfl, _⟩
      · exact h1.ne hab
      · exact hac rfl
    have htail : List.IsChain (· ≠ ·) (Walk.cons h2 q).edges := by
      apply isChain_ne_edges_of_nonback (Walk.cons h2 q)
      intro k hk
      have hk' := hnb (k + 1) (by simpa using hk)
      simpa [Walk.support_cons] using hk'
    rw [Walk.edges_cons, Walk.edges_cons]
    rw [Walk.edges_cons] at htail
    exact List.IsChain.cons_cons hedge htail

/-- Properties of the backbone segment `bbSeg v i o` on a simple backbone (`geometry.md:14`). -/
private lemma bbSeg_spec {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : ℕ → V} {N i o : ℕ}
    (hbb : SCLevels.IsBackbone G v N) (hi : i ≤ N) (ho : o ≤ N) :
    IsWalk G (bbSeg v i o) ∧ (bbSeg v i o).Nodup ∧
      (bbSeg v i o).head? = some (v i) ∧ (bbSeg v i o).getLast? = some (v o) ∧
      (bbSeg v i o).length = (if i ≤ o then o - i else i - o) + 1 := by
  unfold bbSeg
  split_ifs with hio
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, by simp⟩
    · simp
    · rw [List.isChain_iff_getElem]
      intro k hk
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range]
      have hlt : i + k < N := by omega
      have hadd : i + (k + 1) = (i + k) + 1 := by omega
      rw [hadd]
      exact hbb.1 (i + k) hlt
    · refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
      simp only [List.mem_range] at ha hb
      have heq := hbb.2 (i + a) (i + b) (by omega) (by omega) hab
      omega
    · rw [List.head?_eq_getElem?]
      simp
    · rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [List.getLast?_singleton, Option.some.injEq]
      congr 1
      omega
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, by simp⟩
    · simp
    · rw [List.isChain_iff_getElem]
      intro k hk
      simp only [List.length_map, List.length_range] at hk
      simp only [List.getElem_map, List.getElem_range]
      have hlt : i - (k + 1) < N := by omega
      have hstep : i - (k + 1) + 1 = i - k := by omega
      have hadj := hbb.1 (i - (k + 1)) hlt
      rw [hstep] at hadj
      exact hadj.symm
    · refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
      simp only [List.mem_range] at ha hb
      have heq := hbb.2 (i - a) (i - b) (by omega) (by omega) hab
      omega
    · rw [List.head?_eq_getElem?]
      simp
    · rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
      simp only [List.getLast?_singleton, Option.some.injEq]
      congr 1
      omega

/-- Build a `G.Walk u v` whose `support` equals a given `IsWalk` vertex list. -/
private def listToWalk {V : Type*} {G : SimpleGraph V} {u v : V} (L : List V)
    (hwk : IsWalk G L) (hhd : L.head? = some u) (hlt : L.getLast? = some v) : G.Walk u v :=
  (Walk.ofSupport L hwk.1 hwk.2).copy
    (Option.some.inj (by rw [← List.head?_eq_some_head hwk.1, hhd]))
    (Option.some.inj (by rw [← List.getLast?_eq_some_getLast hwk.1, hlt]))

private lemma listToWalk_support {V : Type*} {G : SimpleGraph V} {u v : V} (L : List V)
    (hwk : IsWalk G L) (hhd : L.head? = some u) (hlt : L.getLast? = some v) :
    (listToWalk L hwk hhd hlt).support = L := by
  simp [listToWalk, Walk.support_copy, Walk.support_ofSupport]

private lemma listToWalk_length {V : Type*} {G : SimpleGraph V} {u v : V} (L : List V)
    (hwk : IsWalk G L) (hhd : L.head? = some u) (hlt : L.getLast? = some v) :
    (listToWalk L hwk hhd hlt).length = L.length - 1 := by
  simp [listToWalk, Walk.length_copy, Walk.length_ofSupport]

open Classical in
private lemma aOf_le {p : ℕ → Prop} {h : ℕ} (hh1 : 1 ≤ h) (hp : p h) :
    aOf p ≤ (h : ℕ∞) := by
  unfold aOf
  have hex : ∃ r, 1 ≤ r ∧ p r := ⟨h, hh1, hp⟩
  rw [dif_pos hex]
  exact Nat.cast_le.mpr (Nat.find_min' hex ⟨hh1, hp⟩)

/-- Proof of node `witness_cap` (`proof/geometry.md:22`, `proof/shortening.md:17, 161`). -/
theorem witness_cap_proof : CancelJoinStmt → WitnessCapStmt := by
  intro hCJ V _ _ G _ v N hbb geo hgeo δ C0 i o r A hδpos hδle hiN hoN hr1 hAlen hnonnat
  obtain ⟨ho_ne, hAwk, hAnd, hAhd, _, _, w, dg, hAlt, hed, hdg_real, hne_bb⟩ := hnonnat
  have hdg_le : dg ≤ r + C0 := by
    have hdg_r : (dg : ℝ) ≤ ((r + C0 : ℕ) : ℝ) := by
      have hsub : A.length - 1 = r := by omega
      rw [hsub] at hdg_real
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      push_cast
      nlinarith
    exact_mod_cast hdg_r
  have hreach : G.Reachable w (v o) :=
    G.reachable_of_edist_ne_top (by rw [hed]; exact ENat.natCast_ne_top dg)
  obtain ⟨hKwk, hKhd, hKlt, hKlen_ed, hKnd⟩ := hgeo w (v o) hreach
  have hKlen : (geo w (v o)).length = dg + 1 := by
    rw [hed] at hKlen_ed
    have hsub : (geo w (v o)).length - 1 = dg := by exact_mod_cast hKlen_ed
    have hne0 : (geo w (v o)).length ≠ 0 :=
      fun h0 => hKwk.1 (List.eq_nil_of_length_eq_zero h0)
    omega
  have hcj := hCJ G A (geo w (v o)) (v i) w (v o)
    hAwk hAnd hAhd hAlt hKwk hKnd hKhd hKlt
  obtain ⟨_, _, hWlen_eq, hWwk, hWhd, hWlt, _, _, hWnb⟩ := hcj
  set W : List V := (cancelJoin A (geo w (v o))).2
  set h : ℕ := 2 * r + C0
  have hh1 : 1 ≤ h := by omega
  have hWlen_le : W.length - 1 ≤ h := by
    have hne0 : W.length ≠ 0 := fun h0 => hWwk.1 (List.eq_nil_of_length_eq_zero h0)
    change W.length + 2 * (cancelJoin A (geo w (v o))).1 =
      A.length + (geo w (v o)).length - 1 at hWlen_eq
    omega
  let pW : G.Walk (v i) (v o) := listToWalk W hWwk hWhd hWlt
  have hpW_supp : pW.support = W := listToWalk_support W hWwk hWhd hWlt
  have hpW_len : pW.length ≤ h := by
    rw [listToWalk_length]
    exact hWlen_le
  have hW_in_ball : ∀ x ∈ pW.support, x ∈ ballLv G (v i) h := by
    intro x hx
    exact (edist_le_length_of_mem_support pW x hx).trans (by exact_mod_cast hpW_len)
  have hvo_ball : v o ∈ ballLv G (v i) h := hW_in_ball (v o) pW.end_mem_support
  have hcap : capTestP G v N i h := by
    by_cases hlag : o + h < i ∨ i + h < o
    · exact Or.inr ⟨o, hoN, hlag, hvo_ball⟩
    · left
      intro hacyc
      obtain ⟨hBwk, hBnd, hBhd, hBlt, hBlen⟩ := bbSeg_spec G hbb hiN hoN
      let pB : G.Walk (v i) (v o) := listToWalk (bbSeg v i o) hBwk hBhd hBlt
      have hpB_supp : pB.support = bbSeg v i o := listToWalk_support _ hBwk hBhd hBlt
      have hpB_len : pB.length ≤ h := by
        rw [listToWalk_length, hBlen]
        split_ifs <;> omega
      have hB_in_ball : ∀ x ∈ pB.support, x ∈ ballLv G (v i) h := by
        intro x hx
        exact (edist_le_length_of_mem_support pB x hx).trans (by exact_mod_cast hpB_len)
      let S := ballLv G (v i) h
      let qW := pW.induce S hW_in_ball
      let qB := pB.induce S hB_in_ball
      have hqW_map : qW.support.map Subtype.val = W := by
        rw [Walk.support_induce, List.map_attachWith_eq_pmap]
        simp [hpW_supp]
      have hqB_map : qB.support.map Subtype.val = bbSeg v i o := by
        rw [Walk.support_induce, List.map_attachWith_eq_pmap]
        simp [hpB_supp]
      have hqW_path : qW.IsPath := by
        rw [hacyc.isPath_iff_isChain]
        apply isChain_ne_edges_of_nonback qW
        intro k hk heq
        have hkW : k + 2 < W.length := by
          rw [← hqW_map, List.length_map]
          exact hk
        have hmapk : W[k]? = (qW.support[k]?).map Subtype.val := by
          rw [← hqW_map, List.getElem?_map]
        have hmapk2 : W[k + 2]? = (qW.support[k + 2]?).map Subtype.val := by
          rw [← hqW_map, List.getElem?_map]
        exact hWnb k hkW (by rw [hmapk, hmapk2, heq])
      have hqB_path : qB.IsPath := by
        rw [Walk.isPath_def]
        exact List.Nodup.of_map Subtype.val (by rwa [hqB_map])
      have hq_eq : qW = qB :=
        congrArg Subtype.val ((hacyc.subsingleton_path _ _).elim ⟨qW, hqW_path⟩ ⟨qB, hqB_path⟩)
      have hW_eq_B : W = bbSeg v i o := by
        rw [← hqW_map, ← hqB_map, hq_eq]
      exact hne_bb hW_eq_B
  have haPlus_h : aPlus G v N i ≤ (h : ℕ∞) := aOf_le hh1 hcap
  have haPlus : aPlus G v N i ≤ ((2 * r + C0 + 1 : ℕ) : ℕ∞) :=
    haPlus_h.trans (by exact_mod_cast (by omega : h ≤ 2 * r + C0 + 1))
  refine ⟨haPlus, ?_⟩
  intro Cp _
  unfold capFi Probe3LEVELS.capH
  calc
    (Cp : ℕ∞) * (1 + aPlus G v N i)
        ≤ (Cp : ℕ∞) * (1 + ((2 * r + C0 + 1 : ℕ) : ℕ∞)) := by gcongr
    _ = ((Cp * (2 * r + C0 + 2) : ℕ) : ℕ∞) := by
        norm_cast
        ring

end CritFPTAS.SCShort
