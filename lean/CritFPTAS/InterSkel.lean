import CritFPTAS.InterDefs

/-!
# The skeleton of a path pair read off positions along `P`

Part of the identification needed by `walk_lemma2` and `few_changes`: in a valid decomposition
`dp` of `(P, Q)` (`P = dp.join false`), the order `π` of the marks along `P` is the order of the
positions (`List.idxOf`) of their vertices in `P`:

* `glue_idx_lt`: in a vertex-simple glued walk (interior segments with `≥ 2` vertices), every
  vertex of a segment precedes every vertex of a segment two or more places later;
* `mrk_idx_lt`, `pi_lt_iff`: `π i < π j` iff some (equivalently every) vertex of mark `i` precedes
  some (every) vertex of mark `j` in `P`.

In particular the comparison `π_i < π_{i+1}` of successive marks (in `Q`-order) is the comparison of
the exit vertex of mark `i` with the entry vertex of mark `i+1` along `P`
(`intersection.md` §4: "on simple trajectories … this comparison is precisely their order on `P`").
-/

namespace CritFPTAS.IntersectionBound

open CritFPTAS.Intersection Finset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem glue_cons_eq_dropLast (w : List V) (rest : List (List V)) (hw : w ≠ [])
    (hr : glue rest ≠ []) (hj : w.getLast? = (glue rest).head?) :
    glue (w :: rest) = w.dropLast ++ glue rest := by
  obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil hr
  rw [glue, hxt, List.tail_cons]
  rw [hxt, List.head?_cons] at hj
  conv_lhs => rw [← List.dropLast_append_getLast hw]
  rw [List.getLast?_eq_some_getLast hw, Option.some.injEq] at hj
  rw [hj, List.append_assoc, List.singleton_append]

/-- In a vertex-simple glued walk, vertices of a segment precede those of any segment at distance
at least two. -/
theorem glue_idx_lt : ∀ (ws : List (List V)), (∀ u ∈ ws, u ≠ []) → Consec ws →
    (glue ws).Nodup →
    (∀ m (h : m < ws.length), 0 < m → m + 1 < ws.length → 2 ≤ ws[m].length) →
    ∀ a b (ha : a < ws.length) (hb : b < ws.length), a + 2 ≤ b → ∀ v ∈ ws[a], ∀ x ∈ ws[b],
      (glue ws).idxOf v < (glue ws).idxOf x
  | [], _, _, _, _, a, b, ha, _, _, _, _, _, _ => by simp at ha
  | w0 :: rest, hne, hc, hnd, hint, a, b, ha, hb, hab, v, hv, x, hx => by
    have hrest : rest ≠ [] := by rintro rfl; simp at hb; omega
    have hne' : ∀ u ∈ rest, u ≠ [] := fun u hu => hne u (List.mem_cons_of_mem _ hu)
    have hw0 : w0 ≠ [] := hne w0 List.mem_cons_self
    have hgr : glue rest ≠ [] := glue_ne_nil _ hrest hne'
    have hcr : Consec rest := hc.tail
    have hj : w0.getLast? = (glue rest).head? := by
      obtain ⟨r0, rest', hr0⟩ := List.exists_cons_of_ne_nil hrest
      rw [hr0] at hc ⊢
      rw [head?_glue_cons _ _ (hne' r0 (by simp [hr0]))]
      exact (List.isChain_cons_cons.1 hc).1
    have hg := glue_cons_eq_dropLast w0 rest hw0 hgr hj
    have hndr : (glue rest).Nodup := glue_tail_nodup hrest hne' hc hnd
    have hnd2 : (w0.dropLast ++ glue rest).Nodup := hg ▸ hnd
    have hdisj : ∀ y ∈ glue rest, y ∉ w0.dropLast := fun y hy hy' =>
      (List.nodup_append.1 hnd2).2.2 y hy' y hy rfl
    have hxr : x ∈ glue rest := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      exact (mem_glue rest hne' hcr x).2 ⟨_, List.getElem_mem (by simpa using hb), by
        simpa using hx⟩
    rw [hg, List.idxOf_append_of_notMem (hdisj x hxr)]
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · -- `v` in the first segment, `x` not in it
      simp only [List.getElem_cons_zero] at hv
      have hx0 : x ∉ w0 := by
        have := glue_disjoint (w0 :: rest) hne hc hnd hint 0 b (by simp) hb hab x
        intro hxw; exact this (by simpa using hxw) hx
      have hxh : (glue rest).idxOf x ≠ 0 := by
        intro h0
        obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil hgr
        rw [hyt] at h0 hxr
        have hxy : x = y := by
          by_contra hne2
          rw [List.idxOf_cons_ne _ (Ne.symm hne2)] at h0
          omega
        subst hxy
        apply hx0
        have : w0.getLast? = some x := by rw [hj, hyt]; rfl
        exact List.mem_of_getLast? this
      by_cases hvd : v ∈ w0.dropLast
      · rw [List.idxOf_append_of_mem hvd]
        have := List.idxOf_lt_length_of_mem hvd
        omega
      · rw [List.idxOf_append_of_notMem hvd]
        have hvr : v = (glue rest).head hgr := by
          have hlast : v = w0.getLast hw0 := by
            have h1 := List.dropLast_append_getLast hw0
            rw [← h1] at hv
            rcases List.mem_append.1 hv with h | h
            · exact absurd h hvd
            · simpa using h
          rw [hlast]
          have := hj
          rw [List.getLast?_eq_some_getLast hw0, List.head?_eq_some_head hgr,
            Option.some.injEq] at this
          exact this
        have : (glue rest).idxOf v = 0 := by
          obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil hgr
          rw [hvr]; simp [hyt]
        omega
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp only [List.getElem_cons_succ] at hv hx
      have hvr : v ∈ glue rest :=
        (mem_glue rest hne' hcr v).2 ⟨_, List.getElem_mem (by simpa using ha), hv⟩
      rw [List.idxOf_append_of_notMem (hdisj v hvr)]
      have ih := glue_idx_lt rest hne' hcr hndr (fun m h h0 h1 => by
        have := hint (m + 1) (by simp; omega) (by omega) (by simp; omega)
        simpa only [List.getElem_cons_succ] using this) a' b' (by simpa using ha)
        (by simpa using hb) (by omega) v hv x hx
      omega

/-- Vertices of a mark earlier along `P` precede those of a later mark. -/
theorem mrk_idx_lt {dp : DPair V} (hv : dp.Valid) {i j : Fin dp.k}
    (hij : dp.sk.π i < dp.sk.π j) : ∀ v ∈ dp.mrk i, ∀ x ∈ dp.mrk j,
      (dp.join false).idxOf v < (dp.join false).idxOf x := by
  intro v hvi x hxj
  have hpi := (dp.sk.π i).isLt
  have hpj := (dp.sk.π j).isLt
  have hlt : (dp.sk.π i).val < (dp.sk.π j).val := hij
  have e1 : (dp.segs false)[2 * (dp.sk.π i).val + 1]'(by rw [DPair.segs_length]; omega) =
      dp.mrk i := by rw [DPair.segs_getElem, DPair.seg_mark_P]
  have e2 : (dp.segs false)[2 * (dp.sk.π j).val + 1]'(by rw [DPair.segs_length]; omega) =
      dp.mrk j := by rw [DPair.segs_getElem, DPair.seg_mark_P]
  exact glue_idx_lt (dp.segs false) (hv.segs_ne_nil false) (hv.segs_consec false)
    (hv.nodup false) (hv.segs_interior false) (2 * (dp.sk.π i).val + 1) (2 * (dp.sk.π j).val + 1)
    (by rw [DPair.segs_length]; omega)
    (by rw [DPair.segs_length]; omega) (by omega) v (by rw [e1]; exact hvi) x
    (by rw [e2]; exact hxj)

/-- **`π` read off positions along `P`**: for distinct marks `i ≠ j` and vertices `v` of mark `i`,
`x` of mark `j`, `π i < π j ↔ idx_P v < idx_P x`. -/
theorem pi_lt_iff {dp : DPair V} (hv : dp.Valid) {i j : Fin dp.k} (hij : i ≠ j) {v x : V}
    (hvi : v ∈ dp.mrk i) (hxj : x ∈ dp.mrk j) :
    dp.sk.π i < dp.sk.π j ↔ (dp.join false).idxOf v < (dp.join false).idxOf x := by
  constructor
  · intro h; exact mrk_idx_lt hv h v hvi x hxj
  · intro h
    rcases lt_or_gt_of_ne (fun e => hij (dp.sk.π.injective e)) with h' | h'
    · exact h'
    · have := mrk_idx_lt hv h' x hxj v hvi
      omega

theorem mem_mkAlong_true {dp : DPair V} (i : Fin dp.k) (v : V) :
    v ∈ dp.mkAlong true i ↔ v ∈ dp.mrk i := by
  rw [DPair.mkAlong_Q]; unfold DPair.markFrom; split_ifs <;> simp

omit [DecidableEq V] in
/-- Every segment of a glued walk is an infix of it. -/
theorem infix_glue : ∀ (ws : List (List V)), (∀ u ∈ ws, u ≠ []) → Consec ws →
    ∀ a (ha : a < ws.length), ws[a] <:+: glue ws
  | [], _, _, a, ha => by simp at ha
  | [w], _, _, a, ha => by
    obtain rfl : a = 0 := by simp at ha; omega
    simp [glue_single]
  | w :: r0 :: rest, hne, hc, a, ha => by
    have hne' : ∀ u ∈ r0 :: rest, u ≠ [] := fun u hu => hne u (List.mem_cons_of_mem _ hu)
    rcases a with _ | a
    · simp only [List.getElem_cons_zero]
      rw [glue]; exact (List.prefix_append _ _).isInfix
    · have hgr : glue (r0 :: rest) ≠ [] := glue_ne_nil _ (by simp) hne'
      have hj : w.getLast? = (glue (r0 :: rest)).head? := by
        rw [head?_glue_cons _ _ (hne' r0 (by simp))]
        exact (List.isChain_cons_cons.1 hc).1
      rw [glue_cons_eq_dropLast w _ (hne w List.mem_cons_self) hgr hj, List.getElem_cons_succ]
      exact (infix_glue (r0 :: rest) hne' hc.tail a (by simpa using ha)).trans
        (List.suffix_append _ _).isInfix

/-- Positions of the vertices of an infix of a vertex-simple list are consecutive. -/
theorem idxOf_infix {L S : List V} (hL : L.Nodup) (h : S <:+: L) :
    ∃ c, ∀ t (ht : t < S.length), L.idxOf S[t] = c + t := by
  obtain ⟨A, B, rfl⟩ := h
  refine ⟨A.length, fun t ht => ?_⟩
  have hL' : (A ++ (S ++ B)).Nodup := by simpa [List.append_assoc] using hL
  have hS : (S ++ B).Nodup := (List.nodup_append.1 hL').2.1
  have hS' : S.Nodup := (List.nodup_append.1 hS).1
  have hmem : S[t] ∈ S ++ B := List.mem_append_left _ (List.getElem_mem ht)
  have hA : S[t] ∉ A := fun hA => (List.nodup_append.1 hL').2.2 _ hA _ hmem rfl
  rw [List.append_assoc, List.idxOf_append_of_notMem hA,
    List.idxOf_append_of_mem (List.getElem_mem ht), hS'.idxOf_getElem]

/-- Consecutive vertices of a mark have consecutive positions along `P`. -/
theorem mrk_idx_succ {dp : DPair V} (hv : dp.Valid) (i : Fin dp.k) :
    ∃ c, ∀ t (ht : t < (dp.mrk i).length), (dp.join false).idxOf (dp.mrk i)[t] = c + t := by
  have hpi := (dp.sk.π i).isLt
  have e1 : (dp.segs false)[2 * (dp.sk.π i).val + 1]'(by rw [DPair.segs_length]; omega) =
      dp.mrk i := by rw [DPair.segs_getElem, DPair.seg_mark_P]
  have := infix_glue (dp.segs false) (hv.segs_ne_nil false) (hv.segs_consec false)
    (2 * (dp.sk.π i).val + 1) (by rw [DPair.segs_length]; omega)
  rw [e1] at this
  exact idxOf_infix (hv.nodup false) this

/-- **`opp` read off positions along `P`**: `Q` traverses mark `i` against `P` iff the second
vertex of the traversal precedes the first along `P`. -/
theorem opp_iff {dp : DPair V} (hv : dp.Valid) (i : Fin dp.k)
    (h0 : 0 < (dp.mkAlong true i).length) (h1 : 1 < (dp.mkAlong true i).length) :
    dp.sk.opp i = true ↔
      (dp.join false).idxOf (dp.mkAlong true i)[1] < (dp.join false).idxOf (dp.mkAlong true i)[0] := by
  obtain ⟨c, hc⟩ := mrk_idx_succ hv i
  have hlen := hv.mk_len i
  generalize hL : dp.mkAlong true i = L at h0 h1 ⊢
  rw [DPair.mkAlong_Q] at hL
  unfold DPair.markFrom at hL
  cases ho : dp.sk.opp i
  · rw [ho] at hL
    simp only [Bool.false_eq_true, if_false] at hL
    subst hL
    rw [hc 1 (by omega), hc 0 (by omega)]
    simp
  · rw [ho] at hL
    simp only [if_true] at hL
    subst hL
    simp only [List.getElem_reverse]
    rw [hc _ (by omega), hc _ (by omega)]
    simp only [List.length_reverse] at h1
    simp
    omega

end CritFPTAS.IntersectionBound
