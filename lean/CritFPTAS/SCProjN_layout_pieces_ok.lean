import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjLayout

noncomputable section

namespace CritFPTAS.SC.Proj

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson

variable {n : ℕ}

private lemma mem_pathsLen_scproj :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen_scproj k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (mem_pathsLen_scproj k p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_dvd_length_scproj (L b : ℕ) :
    ∀ (f : ℕ) (t : PTree n) (p : Pos n) (pk : PieceKind),
      (p, pk) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ p.length
  | 0, t, p, pk, hp => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, -⟩
      exact dvd_zero L
  | f + 1, t, p, pk, hp => by
      unfold SC.Phi.Layout2.layoutAux at hp
      split_ifs at hp with hc
      · rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          exact dvd_zero L
        · rw [List.mem_flatMap] at h
          rcases h with ⟨q, hq, hmem⟩
          cases hsq : t.sub q with
          | none => rw [hsq] at hmem; simp at hmem
          | some s =>
              rw [hsq] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q', k'⟩, hq', rfl, rfl⟩
              rw [List.length_append, (mem_pathsLen_scproj L q).mp hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length_scproj L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma layoutAux_regular_spec_scproj {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f → ∀ (p : Pos n),
      (p, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
      (∃ s, t.sub p = some s ∧ L + b + 2 ≤ s.mn) ∧
        (∀ k : ℕ, k * L ≤ p.length →
          (p.take (k * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t)
  | 0, t, hmx, p, hp => by
      have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
      have hbk : SC.Phi.Layout2.blockKind L b t = .last := by
        unfold SC.Phi.Layout2.blockKind
        rw [if_neg (by omega)]
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq, hbk] at hp
      exact PieceKind.noConfusion hp.2
  | f + 1, t, hmx, p, hp => by
      unfold SC.Phi.Layout2.layoutAux at hp ⊢
      split_ifs at hp with hc
      · rw [if_pos hc]
        rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          refine ⟨⟨t, sub_nil t, hc.2⟩, fun k hk => ?_⟩
          simp only [List.take_nil]
          exact List.mem_cons_self ..
        · rw [List.mem_flatMap] at h
          rcases h with ⟨r, hr, hmem⟩
          have hrlen : r.length = L := (mem_pathsLen_scproj L r).mp hr
          cases hsr : t.sub r with
          | none => rw [hsr] at hmem; simp at hmem
          | some sr =>
              rw [hsr] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q, pk'⟩, hq, rfl, rfl⟩
              have hsrmx : sr.mx ≤ f := by
                have := length_add_mx_sub_le r hsr
                omega
              obtain ⟨⟨s, hs, hsmn⟩, hanc⟩ :=
                layoutAux_regular_spec_scproj hL f sr hsrmx q hq
              refine ⟨⟨s, by rw [sub_append r q hsr]; exact hs, hsmn⟩, fun k hk => ?_⟩
              cases k with
              | zero =>
                  simp only [Nat.zero_mul, List.take_zero]
                  exact List.mem_cons_self ..
              | succ k' =>
                  have hmul : (k' + 1) * L = L + k' * L := by ring
                  have hk' : k' * L ≤ q.length := by
                    simp only [List.length_append, hrlen] at hk
                    omega
                  have htake : (r ++ q).take ((k' + 1) * L) = r ++ q.take (k' * L) := by
                    rw [hmul, ← hrlen, List.take_append]
                    simp
                  rw [htake]
                  refine List.mem_cons_of_mem _ ?_
                  rw [List.mem_flatMap]
                  refine ⟨r, hr, ?_⟩
                  rw [hsr, List.mem_map]
                  exact ⟨(q.take (k' * L), .regular), hanc k' hk', rfl⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        exact PieceKind.noConfusion hp.2

private lemma prom_promAt_scproj : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      simp only [promAt]
      split_ifs with h
      · rcases h with ⟨i, hi, -⟩
        have hci : c i = .leaf := by
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hi
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt_scproj (c i) (fun δ => st (i :: δ)))

private lemma mn_shortAt_ge_scproj (b : ℕ) :
    ∀ (T : PTree n) (st : Pos n → Bool), min T.mn (b + 1) ≤ (shortAt b T st).mn
  | .leaf, _ => by simp [shortAt]
  | .node c, st => by
      simp only [shortAt]
      split_ifs
      · rw [mn_cap, min_comm]
      · set k := min (node c).mn (b + 1)
        have hpos : 1 ≤ (node c).mn := one_le_mn_node c
        have hk : 1 ≤ k := by omega
        have hchild : ∀ i : Fin (n + 1), k - 1 ≤ (shortAt b (c i) (fun δ => st (i :: δ))).mn := by
          intro i
          have h1 := mn_node_le c i
          have h2 := mn_shortAt_ge_scproj b (c i) (fun δ => st (i :: δ))
          omega
        have := le_mn_node hchild
        omega

private lemma mn_shortAt_of_no_stop_lt_scproj (b : ℕ) :
    ∀ (L : ℕ) (T : PTree n) (st : Pos n → Bool),
      (∀ p : Pos n, p.length < L → st p = false) →
      min T.mn (L + b + 1) ≤ (shortAt b T st).mn
  | 0, T, st, _ => by simpa using mn_shortAt_ge_scproj b T st
  | L + 1, .leaf, _, _ => by simp [shortAt]
  | L + 1, .node c, st, hno => by
      have h0 : st [] = false := hno [] (by simp)
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte]
      set k := min (node c).mn (L + 1 + b + 1)
      have hpos : 1 ≤ (node c).mn := one_le_mn_node c
      have hk : 1 ≤ k := by omega
      have hchild : ∀ i : Fin (n + 1), k - 1 ≤ (shortAt b (c i) (fun δ => st (i :: δ))).mn := by
        intro i
        have h1 := mn_node_le c i
        have h2 := mn_shortAt_of_no_stop_lt_scproj b L (c i) (fun δ => st (i :: δ))
          (fun p hp => hno (i :: p) (by simp; omega))
        omega
      have := le_mn_node hchild
      omega

private lemma sub_shortAt_of_no_strict_stop_scproj (b : ℕ) :
    ∀ (v : Pos n) (T : PTree n) (st : Pos n → Bool) {sv : PTree n},
      T.sub v = some sv →
      (∀ u : Pos n, u <+: v → u ≠ v → st u = false) →
      (shortAt b T st).sub v = some (shortAt b sv (fun δ => st (v ++ δ)))
  | [], T, st, sv, hsub, _ => by
      rw [sub_nil] at hsub
      cases hsub
      simp
  | i :: v', .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: v', .node c, st, sv, hsub, hno => by
      have h0 : st [] = false := hno [] List.nil_prefix (List.cons_ne_nil i v').symm
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, PTree.sub] at hsub ⊢
      have ih := sub_shortAt_of_no_strict_stop_scproj b v' (c i) (fun δ => st (i :: δ)) hsub
        (fun u hu hne => hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          (fun hEq => hne (List.cons.inj hEq).2))
      simpa only [List.cons_append] using ih

private lemma isRegOf_spec_scproj {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) {r : Pos n} (hreg : isRegOf L b T0 stopped r = true) :
    (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 ∧ stopped r = false ∧
      ∀ u : Pos n, u <+: r → u ≠ r → stopped u = false := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at hreg
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at hreg
  rcases hreg with ⟨⟨q, pk⟩, ⟨hq, hfilt⟩, hmap⟩
  by_cases hst : stopped q = true
  · rw [if_pos hst] at hmap
    simp at hmap
  · rw [if_neg hst] at hmap
    simp only [Prod.mk.injEq] at hmap
    rcases hmap with ⟨rfl, rfl⟩
    refine ⟨hq, Bool.eq_false_iff.mpr hst, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false] at hfilt
    intro u hu hne
    cases hs : stopped u
    · rfl
    · exfalso
      have hbad := hfilt (u, PieceKind.regular) (hstop u hs).2
      simp [hs, hu, hne] at hbad

/-- Post-shortening regular pieces retain the required complete block (`SCProjNodes.lean:237`). -/
theorem layout_pieces_ok_proof {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) :
    PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped) := by
  intro r hr
  obtain ⟨hrmem, hrstop, hns⟩ := isRegOf_spec_scproj hstop hr
  obtain ⟨⟨s, hs, hsmn⟩, hanc⟩ :=
    layoutAux_regular_spec_scproj (n := n) hL T0.mx T0 le_rfl r hrmem
  have hrdvd : L ∣ r.length :=
    layoutAux_dvd_length_scproj L b T0.mx T0 r .regular hrmem
  have hsubshort : (shortAt b T0 stopped).sub r =
      some (shortAt b s (fun δ => stopped (r ++ δ))) :=
    sub_shortAt_of_no_strict_stop_scproj b r T0 stopped hs hns
  have hshortmn : L + b + 1 ≤ (shortAt b s (fun δ => stopped (r ++ δ))).mn := by
    have hno : ∀ p : Pos n, p.length < L → stopped (r ++ p) = false := by
      intro p hp
      cases hstp : stopped (r ++ p)
      · rfl
      · exfalso
        by_cases hp0 : p = []
        · subst p
          simp only [List.append_nil, hrstop, Bool.false_eq_true] at hstp
        · have hqmem := (hstop (r ++ p) hstp).2
          have hqdvd := layoutAux_dvd_length_scproj L b T0.mx T0 (r ++ p) .regular hqmem
          rw [List.length_append] at hqdvd
          have hpdvd : L ∣ p.length := (Nat.dvd_add_right hrdvd).mp hqdvd
          have hppos : 0 < p.length := List.length_pos_of_ne_nil hp0
          have := Nat.le_of_dvd hppos hpdvd
          omega
    have h := mn_shortAt_of_no_stop_lt_scproj b L s (fun δ => stopped (r ++ δ)) hno
    omega
  have hprefix_T0 : ∀ k ≤ r.length,
      ∃ sw, T0.sub (r.take k) = some sw ∧ b + 2 ≤ sw.mn := by
    intro k hk
    set j := k / L
    have hjL : j * L ≤ r.length := by
      have : j * L ≤ k := Nat.div_mul_le_self k L
      omega
    obtain ⟨⟨sr, hsr, hsrmn⟩, -⟩ :=
      layoutAux_regular_spec_scproj (n := n) hL T0.mx T0 le_rfl _ (hanc j hjL)
    set p := (r.take k).drop (j * L)
    have hplen : p.length ≤ L := by
      have hmod : k % L < L := Nat.mod_lt k (by omega)
      have hdm : L * j + k % L = k := Nat.div_add_mod k L
      have hjk : j * L ≤ k := Nat.div_mul_le_self k L
      simp only [p, List.length_drop, List.length_take, min_eq_left hk]
      have heq : k - j * L = k % L := (Nat.sub_eq_iff_eq_add hjk).2 (by
        simpa [Nat.add_comm, Nat.mul_comm] using hdm.symm)
      rw [heq]
      exact hmod.le
    obtain ⟨sw, hsw, hswmn⟩ := sub_of_le_mn (t := sr) p (by omega)
    have hconcat : r.take (j * L) ++ p = r.take k := by
      have htake_j : (r.take k).take (j * L) = r.take (j * L) := by
        rw [List.take_take, min_eq_left (Nat.div_mul_le_self k L)]
      dsimp only [p]
      rw [← htake_j, List.take_append_drop]
    refine ⟨sw, ?_, by omega⟩
    rw [← hconcat, sub_append _ _ hsr]
    exact hsw
  have hprefix_short : ∀ k ≤ r.length, ∀ s',
      (shortAt b T0 stopped).sub (r.take k) = some s' → 2 ≤ s'.mn := by
    intro k hk s' hs'
    obtain ⟨sw, hsw, hswmn⟩ := hprefix_T0 k hk
    have hno : ∀ u : Pos n, u <+: r.take k → u ≠ r.take k → stopped u = false := by
      intro u hu hne
      apply hns u (hu.trans (List.take_prefix _ _))
      intro hur
      subst u
      apply hne
      have hlen := hu.length_le
      rw [List.length_take, min_eq_left hk] at hlen
      have hkr : k = r.length := by omega
      rw [hkr, List.take_length]
    have hsub := sub_shortAt_of_no_strict_stop_scproj b (r.take k) T0 stopped hsw hno
    rw [hsub] at hs'
    cases hs'
    have := mn_shortAt_ge_scproj b sw (fun δ => stopped (r.take k ++ δ))
    omega
  obtain ⟨s₂, hs₂, hp₂⟩ := Bridge.prom_sub r (prom_promAt_scproj (shortAt b T0 stopped) st)
    hsubshort (fun k hk s' hs' => hprefix_short k hk s' hs')
  refine ⟨s₂, hs₂, ?_⟩
  have := mn_le_prom hp₂
  omega

end CritFPTAS.SC.Proj
